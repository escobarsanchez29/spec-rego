// L014-collections: array, object and set terms: `[…]`, `{k: v}`, `{a, b}`, `set()`, any value as a key, their
// elements evaluated. Its row is in DESIGN.md "Leaves".
//
// Parsing follows OPA v1.23.0's parseArray/parseSetOrObject (v1/parser/parser.go), including its ambiguities: the
// first element is read as a bare term (no infix operator: `parseTerm(TERM_POWER)`), and a `|` after it first tries
// the `comprehension` table's `array`/`set`/`object` entry (L026-L028; `first` is the first element read, for
// objects the `[key, value]` pair). When no entry is registered, or the attempt fails with a parse error and the next
// token is a comma, the parse falls back to a plain collection whose elements are full infix terms, so `|` is the
// union there (`[1 | 2, 3]`, `[{1} | {2}, 3]`); a failed attempt followed by anything else is a parse error. A
// leading comma is skipped and disables the comprehension (`[, 1, 2]`, as OPA does for backwards compatibility).
// `{}` is the empty object; `set()` is the empty set. Trailing commas are accepted; `{1, "a": 2}` and `[1 2]` are
// parse errors. A collection term takes a ref continuation (`.name`, `[term]`, `(args)`) like any other term.
//
// Evaluation is in source order: arrayOf of the items, setOf of the items (the first spelling of equal elements
// stands), and objectOf of the entries with the first key's spelling and the last value (objectOf itself keeps the
// later pair whole, so the entries are deduplicated first). Matching an ArrayTerm or ObjectTerm is L013-unify's:
// the core falls back to evaluate-and-compare, so this leaf defines no match.

import { CODES } from '../core/errors.js';
import { intercept } from '../core/eval.js';
import { defineNode, defineSyntax, syntaxOf } from '../core/registry.js';
import { TERM_POWER } from '../core/syntax.js';
import { arrayOf, keyOf, objectOf, setOf } from '../core/value.js';
import { evalArgs } from '../eval/eval/builtins.js';

/** The source text of a term from its first token to the closing bracket cur() is on. */
function closeText(p, open) {
  return p.text(open);
}

/**
 * The term finished, with its text: a ref continuation (`.name`, `[term]`, `(args)`) when adjacent, else the term
 * itself. cur() must be on the closing bracket: the parser's own finish advances past it, so consuming it first
 * would skip the next token.
 */
function finishTerm(p, term, open, close) {
  p.expect(close);
  term.text = closeText(p, open);
  return term;
}

/**
 * The comprehension of `kind` for `first` (the first element read), or null when it is not one: the entry is not
 * registered, it declined, or it failed with a parse error. Any other throw (an unlanded construct inside the body,
 * an internal error) is the entry's own and propagates.
 */
function tryComprehension(p, kind, first, open) {
  const entry = syntaxOf('comprehension', kind);
  try {
    return entry(p, first, open);
  } catch (e) {
    if (e !== null && typeof e === 'object' && e.code === CODES.parse) return null;
    throw e;
  }
}

/** The items after the first of a collection: `,` items then `close`, a trailing comma allowed. */
function parseTailItems(p, close, read) {
  const items = [];
  for (;;) {
    if (p.at(close)) break;
    if (!p.at(',')) p.fail('unexpected token in collection');
    p.next();
    if (p.at(close)) break;
    const item = read(p);
    if (item === null) p.fail('unexpected token in collection');
    items.push(item);
  }
  return items;
}

/** One `[key, value]` pair of an object tail, or null when the text is not one. */
function readPair(p) {
  const key = p.parseTerm(0, false);
  if (key === null || !p.at(':')) return null;
  p.next();
  const value = p.parseTerm(0, false);
  if (value === null) return null;
  return [key, value];
}

/** The rest of an array after its first element. */
function parseArrayTail(p, open, items) {
  items.push(...parseTailItems(p, ']', (q) => q.parseTerm(0, false)));
  return finishTerm(p, { kind: 'ArrayTerm', text: '', items }, open, ']');
}

/** An array as a plain list: its elements are full infix terms. */
function parseArrayList(p, open) {
  const first = p.parseTerm(0, false);
  if (first === null) p.fail('unexpected token in collection');
  return parseArrayTail(p, open, [first]);
}

/**
 * The opening of a `[`/`{` term: the bracket consumed, a leading comma skipped (which disables the comprehension),
 * and the first element read bare. Either `{done}` with the empty term finished, or `{potential, mark, first}`.
 */
function parseCollectionHead(p, open, close, emptyNode) {
  if (p.at(close)) return { done: finishTerm(p, emptyNode, open, close) };
  let potential = true;
  if (p.at(',')) {
    potential = false;
    p.next();
  }
  const mark = p.mark();
  const first = p.parseTerm(TERM_POWER, false);
  if (first === null) p.fail('unexpected token in collection');
  return { potential, mark, first };
}

/**
 * The `|` after a collection's first element: the comprehension when its entry is here and takes it, else the plain
 * collection (`fallback` rebuilds it from the mark, so the `|` is a union there). A failed attempt followed by
 * anything but a comma is a parse error.
 */
function parseBar(p, open, kind, first, potential, mark, fallback) {
  if (potential && syntaxOf('comprehension', kind) !== undefined) {
    const term = tryComprehension(p, kind, first, open);
    if (term !== null) return term;
    if (!p.at(',')) p.fail('unexpected token in collection');
  }
  p.reset(mark);
  return fallback();
}

/** The `[` term: an empty array, a one-element array, a list, or (through the comprehension table) a comprehension. */
function parseArray(p, open) {
  const h = parseCollectionHead(p, open, ']', { kind: 'ArrayTerm', text: '', items: [] });
  if (h.done !== undefined) return h.done;
  if (p.at(']') || p.at(',')) return parseArrayTail(p, open, [h.first]);
  if (p.at('|')) return parseBar(p, open, 'array', h.first, h.potential, h.mark, () => parseArrayList(p, open));
  p.reset(h.mark);
  return parseArrayList(p, open);
}

/** The rest of a set after its first element. */
function parseSetTail(p, open, items) {
  items.push(...parseTailItems(p, '}', (q) => q.parseTerm(0, false)));
  return finishTerm(p, { kind: 'SetTerm', text: '', items }, open, '}');
}

/** The rest of an object after its first pair. */
function parseObjectTail(p, open, entries) {
  entries.push(...parseTailItems(p, '}', readPair));
  return finishTerm(p, { kind: 'ObjectTerm', text: '', entries }, open, '}');
}

/** The value of an object's first pair, then its tail: a bare value first (a comprehension may follow), else full. */
function parseObjectHead(p, open, key, potential) {
  p.next();
  if (potential) {
    const mark = p.mark();
    const value = p.parseTerm(TERM_POWER, false);
    if (value === null) p.fail('unexpected token in collection');
    if (p.at('}') || p.at(',')) return parseObjectTail(p, open, [[key, value]]);
    if (p.at('|') && syntaxOf('comprehension', 'object') !== undefined) {
      const term = tryComprehension(p, 'object', [key, value], open);
      if (term !== null) return term;
    }
    p.reset(mark);
  }
  const value = p.parseTerm(0, false);
  if (value === null) p.fail('unexpected token in collection');
  if (p.at('}') || p.at(',')) return parseObjectTail(p, open, [[key, value]]);
  p.fail('unexpected token in collection');
  return null;
}

/** An object or set as a plain collection: its first element is a full infix term. */
function parseBraceList(p, open, potential) {
  const head = p.parseTerm(0, false);
  if (head === null) p.fail('unexpected token in collection');
  if (p.at('}') || p.at(',')) return parseSetTail(p, open, [head]);
  if (p.at(':')) return parseObjectHead(p, open, head, potential);
  p.fail('unexpected token in collection');
  return null;
}

/** The `{` term: an empty object, a set, an object, or (through the comprehension table) a comprehension. */
function parseBrace(p, open) {
  const h = parseCollectionHead(p, open, '}', { kind: 'ObjectTerm', text: '', entries: [] });
  if (h.done !== undefined) return h.done;
  if (p.at('|')) return parseBar(p, open, 'set', h.first, h.potential, h.mark, () => parseBraceList(p, open, h.potential));
  if (p.at('}') || p.at(',')) return parseSetTail(p, open, [h.first]);
  if (p.at(':')) return parseObjectHead(p, open, h.first, h.potential);
  p.reset(h.mark);
  return parseBraceList(p, open, h.potential);
}

/** `set()`: the empty set. The call that found it handles any ref continuation after it. */
function parseSetEmpty(p) {
  p.expect('(');
  p.expect(')');
  return { kind: 'SetTerm', text: 'set()', items: [] };
}

defineSyntax('term', '[', parseArray);
defineSyntax('term', '{', parseBrace);
defineSyntax('term', 'set()', parseSetEmpty);

/** The object of `pairs`, keeping the first key's spelling with the last value. */
function dedupeObject(pairs) {
  const entries = new Map();
  for (const [k, v] of pairs) {
    const found = entries.get(keyOf(k));
    if (found === undefined) entries.set(keyOf(k), [k, v]);
    else entries.set(keyOf(k), [found[0], v]);
  }
  return [...entries.values()];
}

defineNode('ArrayTerm', function* evalArrayTerm(term, env) {
  for (const [values, env2] of evalArgs(term.items, env)) yield [arrayOf(values), env2];
});

// The core evaluates collection terms itself and its SetTerm arm is the stub: a set holding an array, object or
// set element is undefined there. This leaf takes SetTerm evaluation over through the core's intercept, so every
// element value stands, composite or not.
intercept('node', 'SetTerm', function* evalSetTerm(term, env) {
  for (const [values, env2] of evalArgs(term.items, env)) yield [setOf(values), env2];
});

defineNode('ObjectTerm', function* evalObjectTerm(term, env) {
  const terms = term.entries.flatMap(([k, v]) => [k, v]);
  for (const [values, env2] of evalArgs(terms, env)) {
    const pairs = [];
    for (let i = 0; i < values.length; i += 2) pairs.push([values[i], values[i + 1]]);
    yield [objectOf(dedupeObject(pairs)), env2];
  }
});
