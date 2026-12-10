// L007-complete: Complete rules: `p := v`, `p = v`, `p if {…}`, `p := v if …`, ground multi-key heads, several
// definitions, the conflict error. Its row is in DESIGN.md "Leaves". A rule set's value is the one value every
// definition gives; two different values are `eval_conflict_error`, naming each value and the rule that gave it
// (`rule data.test.p produced conflicting values:\n  1 at module-0.rego:3\n  2 at module-0.rego:4`). The value is
// cached in `ctx.cache`, keyed by the rule set: a rule body reads only the context, never a caller's env. When no
// definition gives a value, the default rule answers (L008-default) and an `else` chain is tried per rule
// (L017-else); both are called, never reimplemented here. A rule's line is read off its module's text: the module
// node keeps the whole source, and the rules run in source order, so each rule's text is found after the last.

import { CODES, regoError } from '../core/errors.js';
import { Env } from '../core/env.js';
import { evalBody, evaluate } from '../core/eval.js';
import { defineRule, ruleOf } from '../core/registry.js';
import { textOf } from '../core/text.js';
import { equal } from '../core/value.js';

/** A Scalar node for `true`, for a rule whose head carries no value term. */
const TRUE_TERM = { kind: 'Scalar', text: 'true', value: true };

/** The Rego text of the rule path `data` + `path`, as a conflict message prints it. */
function refText(path) {
  let out = 'data';
  for (const seg of path) {
    if (typeof seg === 'string' && /^[A-Za-z_][A-Za-z0-9_]*$/.test(seg)) out += `.${seg}`;
    else out += `[${textOf(seg)}]`;
  }
  return out;
}

/** The line of the character at `at`: 1 + the newlines before it. */
function lineAt(text, at) {
  let line = 1;
  for (let i = 0; i < at; i++) if (text[i] === '\n') line += 1;
  return line;
}

/** Whether a rule's text may start at `at`: never inside a word or a string. */
function startsRule(text, at) {
  if (at === 0) return true;
  const before = text[at - 1];
  if (before === '"' || before === '`') return false;
  return !/[A-Za-z0-9_]/.test(before);
}

/** Whether a rule's text may end at `at + len`: never inside a word or a number. */
function endsRule(text, at, len) {
  const after = text[at + len];
  return after === undefined || !/[A-Za-z0-9_]/.test(after);
}

/** The offset of `needle` at or after `from` (a whole rule text), or -1. */
function findText(text, needle, from) {
  if (needle === '') return -1;
  let at = text.indexOf(needle, from);
  while (at !== -1 && (!startsRule(text, at) || !endsRule(text, at, needle.length))) at = text.indexOf(needle, at + 1);
  return at;
}

/** The line of the first non-blank character at or after `from`, and where the search continues. */
function nextBodyLine(text, from) {
  let at = from;
  while (at < text.length && (text[at] === ' ' || text[at] === '\t' || text[at] === '\n' || text[at] === '\r')) at += 1;
  return { line: lineAt(text, at), next: at + 1, at };
}

/**
 * The line of the rule text at or after `from`, and where the search continues. `prev` is the previous rule's
 * text and offset, or null. Two shapes defeat a plain search from `from`: a chained `{body}` rule shares its
 * head's text, so its own text starts before `from` (its line is the line its `{body}` opens on), and a rule the
 * parser turned from a body statement carries the rest of the module in its text, so a later rule's text hides
 * inside it (search again from just after the previous rule's first line).
 */
function findRuleLine(text, ruleText, from, prev) {
  if (ruleText === '') return { line: 1, next: from, at: from };
  const at = findText(text, ruleText, from);
  if (at !== -1) return { line: lineAt(text, at), next: at + ruleText.length, at };
  if (prev !== null && ruleText.startsWith(prev.text)) return nextBodyLine(text, from);
  if (prev !== null) {
    const firstLen = prev.text.indexOf('\n');
    const restart = prev.at + (firstLen === -1 ? prev.text.length : firstLen);
    const at2 = findText(text, ruleText, restart);
    if (at2 !== -1) return { line: lineAt(text, at2), next: at2 + ruleText.length, at: at2 };
  }
  return { line: 1, next: from, at: from };
}

/** The line of each rule of the module at `index` (its `else` chains included), in source order. */
function moduleRuleLines(program, index) {
  const module = program.modules[index];
  const text = typeof module.text === 'string' ? module.text : '';
  const lines = new Map();
  let cursor = 0;
  let prev = null;
  for (const rule of module.rules) {
    for (let chain = rule; chain !== null; chain = chain.else) {
      const found = findRuleLine(text, chain.text, cursor, prev);
      lines.set(chain, found.line);
      prev = { text: chain.text, at: found.at };
      cursor = found.next;
    }
  }
  return lines;
}

/** The [value, rule] pairs of one rule: its body's values, or its `else` chain's when the body gives none. */
function* ruleValues(rule, ctx) {
  let found = false;
  for (const env of evalBody(rule.body, Env.of(ctx))) {
    for (const [value] of evaluate(rule.value ?? TRUE_TERM, env)) {
      found = true;
      yield [value, rule];
    }
  }
  if (!found && rule.else !== null) {
    for (const value of ruleOf('else')(rule, Env.of(ctx), null)) yield [value, rule];
  }
}

/** The conflict error for `lines` ([value, rule] pairs, the first the baseline) over `ruleSet`. */
function conflictError(ruleSet, lines, program) {
  const path = refText(ruleSet.path);
  const byModule = new Map();
  const parts = lines.map(([value, rule]) => {
    if (!byModule.has(rule.module)) byModule.set(rule.module, moduleRuleLines(program, rule.module));
    const line = byModule.get(rule.module).get(rule) ?? 1;
    return `  ${textOf(value)} at module-${rule.module}.rego:${line}`;
  });
  return regoError(CODES.evalConflict, `rule ${path} produced conflicting values:\n${parts.join('\n')}`);
}

/** The value of the complete rule set `ruleSet` under `ctx`, or undefined when no definition gives one. */
function completeValue(ruleSet, ctx) {
  if (ctx.cache.has(ruleSet)) return ctx.cache.get(ruleSet);
  const lines = [];
  const contributed = new Set();
  let baseline;
  for (const rule of ruleSet.rules) {
    if (rule.default) continue;
    for (const [value, atRule] of ruleValues(rule, ctx)) {
      if (lines.length === 0) {
        baseline = value;
        lines.push([value, atRule]);
        continue;
      }
      if (!equal(value, baseline) && !contributed.has(atRule)) {
        lines.push([value, atRule]);
        contributed.add(atRule);
      }
    }
  }
  let result;
  if (lines.length > 1) throw conflictError(ruleSet, lines, ctx.program);
  if (lines.length === 1) result = lines[0][0];
  else if (ruleSet.default !== null) result = ruleOf('default')(ruleSet, ctx);
  else result = undefined;
  ctx.cache.set(ruleSet, result);
  return result;
}

defineRule('complete', completeValue);
