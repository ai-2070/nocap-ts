// The normalizer: evaluates terms that may contain free variables.
//
// A call to a definition unfolds only when every condition on its path is
// decided. Otherwise the call stays folded. Structural recursion therefore
// stops by itself on open terms, and normal forms stay readable.
//
// Evaluation is bounded by fuel, never by time, so the result depends on the
// input alone.

import { FALSE, LIST_DECL, TRUE, childrenOf, contains, isValue, sortFields, termKey, v, type PrimOp, type Program, type Term } from "./term.ts";

/** Steps allowed for checking one law. Part of the calculus. */
export const FUEL = 2_000_000;

export class Stuck {
  constructor(readonly blocker: Term) {}
}
export class OutOfFuel {}

/**
 * Did evaluation give up, rather than fail? The limits below are meant to be
 * reached first, so that the answer is the same on every machine. Should the
 * host's stack end before them, that is a `RangeError`, and giving up is right.
 */
export const gaveUp = (e: unknown): boolean => e instanceof OutOfFuel || e instanceof RangeError;

/** How many steps may wait for each other: the depth of recursion, counted in steps. */
const MAX_DEPTH = 8_000;

/**
 * The largest bigint (by absolute value) and the longest string evaluation
 * builds. Steps alone do not bound the work: squaring doubles the length of a
 * number each time.
 */
const MAX_INT = 1n << 65_536n;
const MAX_TEXT = 65_536;

/**
 * The largest term evaluation builds, counted as it would be printed, and how
 * deep it may be nested. A name used twice shares its value, so `{ l: a, r: a }`
 * again and again is cheap to build, but comparing it takes as long as printing
 * it. What compares and prints a term calls itself once per level.
 */
const MAX_SIZE = 100_000;
const MAX_NESTING = 4_000;

type Measure = { readonly size: number; readonly depth: number };
const LEAF: Measure = { size: 1, depth: 1 };
/** Terms never change, so each is measured once, when it is built out of measured ones. */
const measures = new WeakMap<Term, Measure>();
const measure = (t: Term): Measure => {
  const known = measures.get(t);
  if (known) return known;
  const children = childrenOf(t);
  if (children.length === 0) return LEAF;
  let size = 1;
  let depth = 0;
  for (const child of children) {
    const m = measure(child);
    size += m.size;
    if (m.depth > depth) depth = m.depth;
  }
  const own = { size, depth: depth + 1 };
  measures.set(t, own);
  return own;
};
/** A term that evaluation has just built. */
const built = (t: Term): Term => {
  const m = measure(t);
  if (m.size > MAX_SIZE || m.depth > MAX_NESTING) throw new OutOfFuel();
  return t;
};

const int = (value: bigint): Term => {
  if (value > MAX_INT || value < -MAX_INT) throw new OutOfFuel();
  return { k: "int", v: value };
};

export type Rules = ReadonlyMap<string, Term>;
export type Budget = { fuel: number };

const EMPTY: ReadonlyMap<string, Term> = new Map();

const isLit = (t: Term): boolean => t.k === "int" || t.k === "bool" || t.k === "str" || t.k === "num";

/**
 * Arithmetic on numbers, computed by the host exactly as the program would
 * compute it. Only literals are computed; nothing is simplified symbolically,
 * because the usual algebra does not hold for floats.
 */
const numeric = (op: PrimOp, x: number, y: number | undefined): Term | undefined => {
  const num = (v: number): Term => ({ k: "num", v });
  switch (op) {
    case "fneg":
      return num(-x);
    case "ffloor":
      return num(Math.floor(x));
    case "fceil":
      return num(Math.ceil(x));
    case "ftrunc":
      return num(Math.trunc(x));
    case "fround":
      return num(Math.round(x));
    case "fabs":
      return num(Math.abs(x));
    case "fsign":
      return num(Math.sign(x));
    case "fsqrt":
      return num(Math.sqrt(x));
    default:
      break;
  }
  if (y === undefined) return undefined;
  switch (op) {
    case "fadd":
      return num(x + y);
    case "fsub":
      return num(x - y);
    case "fmul":
      return num(x * y);
    case "fdiv":
      return num(x / y);
    case "fmod":
      return num(x % y);
    case "fmin":
      return num(Math.min(x, y));
    case "fmax":
      return num(Math.max(x, y));
    case "flt":
      return x < y ? TRUE : FALSE;
    case "fle":
      return x <= y ? TRUE : FALSE;
    case "feq":
      return x === y ? TRUE : FALSE;
    case "fsafe":
      return Number.isSafeInteger(x) && Number.isSafeInteger(y) ? TRUE : FALSE;
    default:
      return undefined;
  }
};

export const mkAnd = (a: Term, b: Term): Term => ({ k: "if", cond: a, then: b, else: FALSE });

/** The conjuncts of a boolean term built with `&&`. */
export const conjuncts = (t: Term): readonly Term[] =>
  t.k === "if" && t.else.k === "bool" && !t.else.v ? [...conjuncts(t.cond), ...conjuncts(t.then)] : [t];

/**
 * What a true fact lets evaluation replace: an equation with a value on one
 * side rewrites the other side to it; any other fact rewrites to `true`.
 */
export const rulesFromFact = (fact: Term): readonly (readonly [string, Term])[] => {
  const out: (readonly [string, Term])[] = [];
  for (const c of conjuncts(fact)) {
    if (c.k === "prim" && c.op === "eq") {
      const [l, r] = c.args as [Term, Term];
      if (isValue(r) && !isValue(l) && !contains(r, l)) out.push([termKey(l), r]);
      else if (isValue(l) && !isValue(r) && !contains(l, r)) out.push([termKey(r), l]);
      else out.push([termKey(c), TRUE]);
    } else if (c.k === "prim" && c.op === "not") out.push([termKey(c.args[0]!), FALSE]);
    else if (c.k !== "bool") out.push([termKey(c), TRUE]);
  }
  return out;
};

/** What a false condition lets evaluation replace. */
const rulesFromFalse = (c: Term): readonly (readonly [string, Term])[] =>
  c.k === "prim" && c.op === "not" ? rulesFromFact(c.args[0]!) : [[termKey(c), FALSE]];

export type Normalizer = {
  readonly norm: (t: Term, env?: ReadonlyMap<string, Term>) => Term;
  /** Why a folded call did not unfold: the condition that was not decided. */
  readonly blockerOf: (call: Term) => Term | null;
};

/**
 * `scope` holds the names that may be free in the terms and rules given to
 * this normalizer. Binders are never renamed to one of them.
 */
export const normalizer = (prog: Program, initial: Rules, budget: Budget, scope: { has(name: string): boolean } = new Set<string>()): Normalizer => {
  let fresh = 0;
  let rules = initial;
  /** Runs `run` with extra rules in force: inside a branch, its condition is known. */
  const assuming = (extra: readonly (readonly [string, Term])[], run: () => Term): Term => {
    const saved = rules;
    const next = new Map(saved);
    for (const [key, to] of extra) next.set(key, to);
    rules = next;
    try {
      return run();
    } finally {
      rules = saved;
    }
  };
  const freshName = (name: string): string => {
    const base = name.split("'")[0];
    let out: string;
    do out = `${base}'${++fresh}`;
    while (scope.has(out));
    return out;
  };

  /** Is a constructor with this tag certain to have exactly these fields? */
  let shapes: Map<string, Set<string>> | null = null;
  const shapeKnown = (tag: string, fields: readonly string[]): boolean => {
    if (shapes === null) {
      shapes = new Map();
      for (const decl of [LIST_DECL, ...prog.datas.values()])
        for (const ctor of decl.ctors) {
          const set = shapes.get(ctor.tag) ?? new Set<string>();
          set.add(ctor.fields.map((f) => f.name).sort().join(","));
          shapes.set(ctor.tag, set);
        }
    }
    const known = shapes.get(tag);
    return known !== undefined && known.size === 1 && known.has([...fields].sort().join(","));
  };

  const rule = (t: Term): Term => (rules.size === 0 ? t : (rules.get(termKey(t)) ?? t));

  const not = (a: Term): Term => {
    if (a.k === "bool") return a.v ? FALSE : TRUE;
    if (a.k === "prim" && a.op === "not") return a.args[0]!;
    return rule({ k: "prim", op: "not", args: [a] });
  };

  const eq = (a: Term, b: Term): Term => {
    if (termKey(a) === termKey(b)) return TRUE;
    if (isLit(a) && isLit(b)) return a.k === b.k ? FALSE : rule({ k: "prim", op: "eq", args: [a, b] });
    if (a.k === "ctor" && b.k === "ctor") {
      if (a.tag !== b.tag || a.fields.length !== b.fields.length) return FALSE;
      const parts: Term[] = [];
      for (let i = 0; i < a.fields.length; i++) {
        const r = eq(a.fields[i]![1], b.fields[i]![1]);
        if (r.k === "bool") {
          if (!r.v) return FALSE;
        } else parts.push(r);
      }
      if (parts.length === 0) return TRUE;
      return parts.slice(0, -1).reduceRight((acc, p) => mkAnd(p, acc), parts[parts.length - 1]!);
    }
    if (a.k === "bool") return a.v ? b : not(b);
    if (b.k === "bool") return b.v ? a : not(a);
    if (rules.size) {
      const hit = rules.get(termKey({ k: "prim", op: "eq", args: [a, b] })) ?? rules.get(termKey({ k: "prim", op: "eq", args: [b, a] }));
      if (hit) return hit;
    }
    return { k: "prim", op: "eq", args: [a, b] };
  };

  const primitive = (op: PrimOp, args: readonly Term[]): Term => {
    const [a, b] = args;
    const ints = a?.k === "int" && (b === undefined || b.k === "int");
    switch (op) {
      case "add":
        if (ints) return int((a as { v: bigint }).v + (b as { v: bigint }).v);
        break;
      case "sub":
        if (ints) return int((a as { v: bigint }).v - (b as { v: bigint }).v);
        break;
      case "mul":
        if (ints) return int((a as { v: bigint }).v * (b as { v: bigint }).v);
        break;
      case "neg":
        if (ints) return { k: "int", v: -(a as { v: bigint }).v };
        break;
      case "lt":
        if (ints) return (a as { v: bigint }).v < (b as { v: bigint }).v ? TRUE : FALSE;
        break;
      case "le":
        if (ints) return (a as { v: bigint }).v <= (b as { v: bigint }).v ? TRUE : FALSE;
        break;
      case "concat":
        if (a?.k === "str" && b?.k === "str") {
          if (a.v.length + b.v.length > MAX_TEXT) throw new OutOfFuel();
          return { k: "str", v: a.v + b.v };
        }
        break;
      case "not":
        return not(a!);
      case "eq":
      case "eqPrim":
        return eq(a!, b!);
      default: {
        // Number operations: computed on literals, left alone otherwise.
        if (a?.k !== "num" || (b !== undefined && b.k !== "num")) break;
        const result = numeric(op, a.v, b?.k === "num" ? b.v : undefined);
        if (result) return result;
      }
    }
    return rule(built({ k: "prim", op, args }));
  };

  const apply = (fn: Term, args: readonly Term[], unfolding: boolean, depth: number): Term => {
    if (fn.k === "lam" && fn.params.length === args.length) {
      const env = new Map<string, Term>();
      fn.params.forEach((p, i) => env.set(p.name, args[i]!));
      return norm(fn.body, env, unfolding, depth + 1);
    }
    if (fn.k === "ref") {
      const def = prog.defs.get(fn.name);
      if (def && def.params !== null && def.params.length === args.length) {
        const env = new Map<string, Term>();
        def.params.forEach((p, i) => env.set(p.name, args[i]!));
        try {
          return norm(def.body, env, true, depth + 1);
        } catch (e) {
          if (!(e instanceof Stuck)) throw e;
        }
      }
    }
    return rule(built({ k: "app", fn, args }));
  };

  const norm = (t: Term, env: ReadonlyMap<string, Term>, unfolding: boolean, depth: number): Term => {
    if (--budget.fuel < 0 || depth > MAX_DEPTH) throw new OutOfFuel();
    switch (t.k) {
      case "var":
        return env.get(t.name) ?? rule(t);
      case "ref": {
        const def = prog.defs.get(t.name);
        return def && def.params === null ? norm(def.body, EMPTY, unfolding, depth + 1) : { k: "ref", name: t.name };
      }
      case "int":
        return { k: "int", v: t.v };
      case "bool":
        return t.v ? TRUE : FALSE;
      case "str":
        return { k: "str", v: t.v };
      case "num":
        return { k: "num", v: t.v };
      case "ctor":
        return built({ k: "ctor", tag: t.tag, fields: sortFields(t.fields.map(([n, f]) => [n, norm(f, env, unfolding, depth + 1)] as const)) });
      case "lam": {
        const inner = new Map(env);
        const params = t.params.map((p) => {
          const name = freshName(p.name);
          inner.set(p.name, v(name));
          return { name, type: p.type };
        });
        return built({ k: "lam", params, body: norm(t.body, inner, false, depth + 1) });
      }
      case "let": {
        const inner = new Map(env);
        inner.set(t.name, norm(t.value, env, unfolding, depth + 1));
        return norm(t.body, inner, unfolding, depth + 1);
      }
      case "if": {
        const c = norm(t.cond, env, unfolding, depth + 1);
        if (c.k === "bool") return norm(c.v ? t.then : t.else, env, unfolding, depth + 1);
        if (unfolding) throw new Stuck(c);
        const a = assuming(rulesFromFact(c), () => norm(t.then, env, false, depth + 1));
        const b = assuming(rulesFromFalse(c), () => norm(t.else, env, false, depth + 1));
        if (termKey(a) === termKey(b)) return a;
        if (a.k === "bool" && b.k === "bool") return a.v ? c : not(c);
        return rule(built({ k: "if", cond: c, then: a, else: b }));
      }
      case "match": {
        const s = norm(t.scrut, env, unfolding, depth + 1);
        if (s.k === "ctor") {
          const arm = t.arms.find((a) => a.tag === s.tag);
          if (arm) {
            const inner = new Map(env);
            for (const [field, name] of arm.binders) {
              const f = s.fields.find(([n]) => n === field);
              if (f) inner.set(name, f[1]);
            }
            return norm(arm.body, inner, unfolding, depth + 1);
          }
        }
        if (unfolding) throw new Stuck(s);
        const arms = t.arms.map((arm) => {
          const inner = new Map(env);
          const binders = arm.binders.map(([field, name]) => {
            const renamed = freshName(name);
            inner.set(name, v(renamed));
            return [field, renamed] as const;
          });
          const shape: Term = { k: "ctor", tag: arm.tag, fields: sortFields(binders.map(([field, name]) => [field, v(name)] as const)) };
          // Inside the arm the scrutinee is this case, provided the arm names every field of it.
          const known = !isValue(s) && shapeKnown(arm.tag, binders.map(([field]) => field)) ? [[termKey(s), shape] as const] : [];
          return { tag: arm.tag, binders, body: assuming(known, () => norm(arm.body, inner, false, depth + 1)) };
        });
        return rule(built({ k: "match", scrut: s, arms }));
      }
      case "app":
        return apply(
          norm(t.fn, env, unfolding, depth + 1),
          t.args.map((a) => norm(a, env, unfolding, depth + 1)),
          unfolding,
          depth + 1,
        );
      case "prim":
        return primitive(
          t.op,
          t.args.map((a) => norm(a, env, unfolding, depth + 1)),
        );
    }
  };

  const blockerOf = (call: Term): Term | null => {
    if (call.k !== "app" || call.fn.k !== "ref") return null;
    const def = prog.defs.get(call.fn.name);
    if (!def || def.params === null || def.params.length !== call.args.length) return null;
    const env = new Map<string, Term>();
    def.params.forEach((p, i) => env.set(p.name, call.args[i]!));
    try {
      norm(def.body, env, true, 0);
      return null;
    } catch (e) {
      if (e instanceof Stuck) return e.blocker;
      throw e;
    }
  };

  return { norm: (t, env = EMPTY) => norm(t, env, false, 0), blockerOf };
};

/**
 * The condition that keeps a normal term from evaluating further: follows
 * folded calls down to the first thing that is not itself a folded call.
 */
export const rootBlocker = (n: Normalizer, term: Term): Term | null => {
  const find = (t: Term): Term | null => {
    switch (t.k) {
      case "app": {
        const b = n.blockerOf(t);
        if (b) return find(b) ?? b;
        for (const a of t.args) {
          const r = find(a);
          if (r) return r;
        }
        return null;
      }
      case "prim":
        for (const a of t.args) {
          const r = find(a);
          if (r) return r;
        }
        return null;
      case "if":
        return find(t.cond) ?? (isValue(t.cond) ? null : t.cond);
      case "match":
        return find(t.scrut) ?? t.scrut;
      case "ctor":
        for (const [, f] of t.fields) {
          const r = find(f);
          if (r) return r;
        }
        return null;
      default:
        return null;
    }
  };
  return find(term);
};
