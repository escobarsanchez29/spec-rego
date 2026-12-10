// L012-assign: `:=` in bodies and queries: local declaration, destructuring, shadowing in nested bodies. Its row is
// in DESIGN.md "Leaves". OPA v1.23.0's `rewriteLocalVars` is the model: a rule's arguments are renamed apart first,
// then the head's comprehensions (each in its own empty scope), then the body (a use only counts after its
// declaration point), then the head through the whole scope (arguments, key, value, ref segments, a call's fn too).
// A query keeps its names: only a bare `input`/`data` ref after a shadowing declaration becomes the local Var.
// Errors are collected in source order, which is OPA's order (it sorts its own by location). Declaration errors
// (assigned twice, referenced before its `:=`, declared twice) are L032-declarations': a second declaration in one
// scope shadows instead of erroring. `with` is not rewritten here (evaluation ignores it until L029-with lands,
// which extends this stage); `some`/`every`/`and`/`or` literals are not parsed yet, and their leaves add their
// declaration handling here when they land (L022/L024/L025/L037).

import { evaluate } from '../core/eval.js';
import { CODES, compileErrors, notImplemented } from '../core/errors.js';
import { RegoNumber } from '../core/number.js';
import { defineSpecial, defineStage } from '../core/registry.js';

/** The name a Ref-root left side binds (`input`, `data`), or null when it is no root ref. */
function rootName(term) {
  if (term.kind !== 'Ref' || term.path.length > 0 || term.head.kind !== 'Var') return null;
  return term.head.name === 'input' || term.head.name === 'data' ? term.head.name : null;
}

/** The `:=` special: bind the left side's name to the right side's value, or L013-unify's for a pattern. */
function* evalAssign(term, env) {
  const lhs = term.args[0];
  const name = lhs.kind === 'Var' ? lhs.name : rootName(lhs);
  if (name === null) notImplemented('L013-unify');
  for (const [value, env2] of evaluate(term.args[1], env)) yield env2.bind(name, value);
}

defineSpecial('assign', evalAssign);

/** One compile error: `{code, message}`, in the shape `compileErrors` takes. */
function compileErr(message) {
  return { code: CODES.compile, message };
}

/** The `cannot assign to <type>` of a non-Var, non-ArrayTerm, non-ObjectTerm left-side term. */
const CANNOT_ASSIGN = { Ref: 'ref', SetTerm: 'set', Call: 'call', ArrayCompr: 'arraycomprehension',
  SetCompr: 'setcomprehension', ObjectCompr: 'objectcomprehension', Template: 'templatestring' };

/** The `cannot assign to <type>` errors of a `:=` left side, in source order (object patterns by their values). */
function validateLhs(term, errors) {
  if (term.kind === 'Var') return;
  if (term.kind === 'ArrayTerm') {
    for (const item of term.items) validateLhs(item, errors);
    return;
  }
  if (term.kind === 'ObjectTerm') {
    for (const [, value] of term.entries) validateLhs(value, errors);
    return;
  }
  if (term.kind === 'Scalar') {
    const v = term.value;
    errors.push(compileErr(`cannot assign to ${v === null ? 'null' : v instanceof RegoNumber ? 'number' : typeof v}`));
  } else if (term.kind === 'Ref' && rootName(term) !== null) return;
  else if (CANNOT_ASSIGN[term.kind] !== undefined) errors.push(compileErr(`cannot assign to ${CANNOT_ASSIGN[term.kind]}`));
}

/** The renamed name of `name` in the scope, or undefined when it is not declared (module: a Map frame, query: a Set). */
function scopeLookup(ctx, name) {
  for (let i = ctx.scope.length - 1; i >= 0; i -= 1) {
    const frame = ctx.scope[i];
    if (ctx.inModule) {
      const renamed = frame.get(name);
      if (renamed !== undefined) return renamed;
    } else if (frame.has(name)) return name;
  }
  return undefined;
}

/** Declare `name` in the top frame: a fresh name in a module, the name itself in a query. */
function scopeDeclare(ctx, name) {
  if (ctx.inModule) {
    const renamed = ctx.fresh();
    ctx.scope[ctx.scope.length - 1].set(name, renamed);
    return renamed;
  }
  ctx.scope[ctx.scope.length - 1].add(name);
  return name;
}

/** Rename the declared vars of a `:=` left side: a Var in place, a root ref replaced by a Var. */
function renameLhs(term, ctx) {
  if (term.kind === 'Var') {
    term.name = scopeDeclare(ctx, term.name);
    return term;
  }
  if (term.kind === 'Ref' && rootName(term) !== null) {
    return { kind: 'Var', text: term.text, name: scopeDeclare(ctx, term.head.name) };
  }
  if (term.kind === 'ArrayTerm') term.items = term.items.map((item) => renameLhs(item, ctx));
  else if (term.kind === 'ObjectTerm') term.entries = term.entries.map(([k, v]) => [k, renameLhs(v, ctx)]);
  return term;
}

/** The `:=` left side of a call: the shadow error, the `cannot assign to` errors, the renaming. */
function rewriteAssignLhs(call, ctx) {
  const lhs = call.args[0];
  const shadow = lhs.kind === 'Var' ? lhs.name : rootName(lhs);
  if (ctx.inModule && (shadow === 'input' || shadow === 'data')) {
    ctx.errors.push(compileErr(`variables must not shadow ${shadow} (use a different variable name)`));
  }
  validateLhs(lhs, ctx.errors);
  call.args[0] = renameLhs(lhs, ctx);
}

/** A call whose fn a module local shadows: `called function <name> shadowed` (a module rule only). */
function checkCall(term, ctx) {
  if (!ctx.inModule) return;
  const fn = term.fn;
  const head = fn.kind === 'Var' ? fn : fn.kind === 'Ref' ? fn.head : null;
  if (head === null || head.kind !== 'Var' || scopeLookup(ctx, head.name) === undefined) return;
  const text = fn.text !== undefined && fn.text !== '' ? fn.text : fn.kind === 'Var' ? fn.name : fn.head.name;
  ctx.errors.push(compileErr(`called function ${text} shadowed`));
}

/** Every Var node of a value graph, in order: arrays and objects recursed, `kind`/`text`/`target`/`infix` skipped. */
function eachVar(value, fn) {
  if (Array.isArray(value)) {
    for (const item of value) eachVar(item, fn);
    return;
  }
  if (typeof value !== 'object' || value === null) return;
  if (value.kind === 'Var') {
    fn(value);
    return;
  }
  for (const key of Object.keys(value)) {
    if (key === 'kind' || key === 'text' || key === 'target' || key === 'infix') continue;
    eachVar(value[key], fn);
  }
}

/** Rename every Var of a head term through the scope: uses, and a call's fn too. */
function renameUses(value, ctx) {
  eachVar(value, (v) => {
    const renamed = scopeLookup(ctx, v.name);
    if (renamed !== undefined) v.name = renamed;
  });
}

/** A value of an unknown kind: literals as literals, terms as uses, arrays and objects recursed. */
function walkAny(value, ctx) {
  if (Array.isArray(value)) return value.map((item) => walkAny(item, ctx));
  if (typeof value !== 'object' || value === null || typeof value.kind !== 'string') return value;
  if (value.kind === 'Expr' || value.kind === 'Some' || value.kind === 'SomeIn' || value.kind === 'Every' || value.kind === 'And' || value.kind === 'Or') rewriteLiteral(value, ctx);
  else return rewriteTerm(value, ctx);
  return value;
}

/** A term as a use, returned rewritten: a declared Var renamed, a shadowed root ref in a query its Var. */
function rewriteTerm(term, ctx) {
  const rewrite = TERM_REWRITERS[term.kind];
  return rewrite !== undefined ? rewrite(term, ctx) : walkTerm(term, ctx);
}

const TERM_REWRITERS = {
  Scalar: (term) => term,
  Var(term, ctx) { const r = scopeLookup(ctx, term.name); if (r !== undefined) term.name = r; return term; },
  Ref(term, ctx) {
    if (!ctx.inModule && term.path.length === 0 && term.head.kind === 'Var' && scopeLookup(ctx, term.head.name) !== undefined) return { kind: 'Var', text: term.text, name: term.head.name };
    term.head = rewriteTerm(term.head, ctx); term.path = term.path.map((seg) => rewriteTerm(seg, ctx));
    return term;
  },
  Call(term, ctx) { if (term.infix !== '=' && term.infix !== ':=') checkCall(term, ctx); term.args = term.args.map((arg) => rewriteTerm(arg, ctx)); return term; },
  ArrayTerm(term, ctx) { term.items = term.items.map((item) => rewriteTerm(item, ctx)); return term; },
  SetTerm(term, ctx) { term.items = term.items.map((item) => rewriteTerm(item, ctx)); return term; },
  ObjectTerm(term, ctx) { term.entries = term.entries.map(([k, v]) => [rewriteTerm(k, ctx), rewriteTerm(v, ctx)]); return term; },
  ArrayCompr(term, ctx) { return rewriteCompr(term, ctx); },
  SetCompr(term, ctx) { return rewriteCompr(term, ctx); },
  ObjectCompr(term, ctx) { return rewriteCompr(term, ctx); },
};

/** A comprehension: its body first, then its head term(s), in a fresh scope. */
function rewriteCompr(term, ctx) {
  ctx.scope.push(ctx.inModule ? new Map() : new Set(ctx.scope[ctx.scope.length - 1]));
  rewriteBody(term.body, ctx);
  if (term.kind === 'ObjectCompr') { term.key = rewriteTerm(term.key, ctx); term.value = rewriteTerm(term.value, ctx); }
  else term.term = rewriteTerm(term.term, ctx);
  ctx.scope.pop(); return term;
}

/** A term kind with no dedicated handler: recurse into every field but `kind`/`text`/`target`/`infix`. */
function walkTerm(term, ctx) {
  for (const key of Object.keys(term)) {
    if (key === 'kind' || key === 'text' || key === 'target' || key === 'infix') continue;
    term[key] = walkAny(term[key], ctx);
  }
  return term;
}

/** A body literal: an assignment (right side first, then the left side), or any other literal. */
function rewriteLiteral(literal, ctx) {
  if (literal.kind === 'Expr') {
    const term = literal.term;
    if (term.kind === 'Call' && term.infix === ':=') {
      term.args[1] = rewriteTerm(term.args[1], ctx);
      rewriteAssignLhs(term, ctx);
    } else literal.term = rewriteTerm(term, ctx);
    return;
  }
  for (const key of Object.keys(literal)) {
    if (key === 'kind' || key === 'text' || key === 'negated') continue;
    literal[key] = walkAny(literal[key], ctx);
  }
}

/** A body, literal by literal, in source order. */
function rewriteBody(body, ctx) {
  for (const literal of body) rewriteLiteral(literal, ctx);
}

/** A rule argument: its Vars apart (a call in one is an error, a set's Vars are not declared). */
function rewriteArg(arg, ctx) {
  switch (arg.kind) {
    case 'Var': {
      const frame = ctx.scope[ctx.scope.length - 1];
      if (frame.get(arg.name) === undefined) frame.set(arg.name, ctx.fresh());
      arg.name = frame.get(arg.name);
      return arg;
    }
    case 'Call':
      ctx.errors.push(compileErr('rule arguments cannot contain calls'));
      return arg;
    case 'SetTerm': case 'ArrayCompr': case 'SetCompr': case 'ObjectCompr': case 'Template': case 'Scalar': return arg;
    case 'Ref':
      arg.head = rewriteArg(arg.head, ctx);
      arg.path = arg.path.map((seg) => rewriteArg(seg, ctx));
      return arg;
    case 'ArrayTerm':
      arg.items = arg.items.map((item) => rewriteArg(item, ctx));
      return arg;
    case 'ObjectTerm':
      arg.entries = arg.entries.map(([k, v]) => [k, rewriteArg(v, ctx)]);
      return arg;
    default: return arg;
  }
}

/** The head's comprehensions first, each in its own empty scope, so a body local of the same name stays apart. */
function rewriteHeadComprehensions(rule, ctx) {
  const saved = ctx.scope;
  ctx.scope = [new Map()];
  const terms = [...(rule.args ?? []), ...rule.ref.path, rule.key, rule.value];
  for (const term of terms) if (term !== null && typeof term === 'object') rewriteTerm(term, ctx);
  ctx.scope = saved;
}

/** One rule and its `else` chain: the arguments once, each body over the same arguments' frame. */
function rewriteRule(rule, ctx) {
  const args = new Map();
  ctx.scope = [args];
  if (rule.args !== null) for (const arg of rule.args) rewriteArg(arg, ctx);
  for (let next = rule; next !== null; next = next.else) {
    rewriteHeadComprehensions(next, ctx);
    ctx.scope = [args, new Map()];
    rewriteBody(next.body, ctx);
    if (next.args !== null) for (const arg of next.args) renameUses(arg, ctx);
    for (const seg of next.ref.path) renameUses(seg, ctx);
    if (next.key !== null) renameUses(next.key, ctx);
    if (next.value !== null) renameUses(next.value, ctx);
  }
}

/** The `locals` stage: each declared local renamed apart, source names kept for messages. */
export function rewriteLocals(program) {
  const errors = [];
  const used = new Set();
  eachVar(program.modules, (v) => used.add(v.name));
  eachVar(program.query, (v) => used.add(v.name));
  let counter = 0;
  const fresh = () => {
    let name;
    do {
      name = `__local${counter}__`;
      counter += 1;
    } while (used.has(name));
    used.add(name);
    return name;
  };
  const ctx = { inModule: true, scope: [], fresh, errors };
  const indices = program.modules.map((_, i) => i);
  indices.sort((a, b) => (`module-${a}.rego` < `module-${b}.rego` ? -1 : `module-${a}.rego` > `module-${b}.rego` ? 1 : 0));
  for (const i of indices) {
    for (const rule of program.modules[i].rules) rewriteRule(rule, ctx);
  }
  if (errors.length > 0) throw compileErrors(errors);
  ctx.inModule = false;
  ctx.scope = [new Set()];
  rewriteBody(program.query, ctx);
  if (errors.length > 0) throw compileErrors(errors);
}

defineStage('locals', rewriteLocals);
