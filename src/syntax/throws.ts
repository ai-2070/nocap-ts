// What may throw, and what a throw comes to.
//
// The front end reads a function as if nothing threw, and marks where something
// may: a call of a JavaScript function that throws for some arguments, and, in a
// `try`, the call of the function that its block becomes. This pass then works
// out, over all definitions, which ones may throw. Each of those gives `?Throws<R>`
// instead of `R`: `?Ok` with the value, or `?Thrown`. Every call of one becomes a
// match that passes `?Thrown` on, in the order JavaScript evaluates, and only on
// the side of `&&`, `||` and `?:` that is taken. A `catch` is a match on the
// call of its block. A law that throws does not return `true`, so it is read as
// `false` there.
//
// The kernel and its model do not change: this is all ordinary data.

import { KernelFail } from "../kernel/fail.ts";
import { ctorFields, synth, type TypeEnv } from "../kernel/types.ts";
import { dataOf, typeKey, type Arm, type DataDecl, type Def, type Program, type Span, type Term, type Type } from "../kernel/term.ts";
import type { FnType } from "./lift.ts";

export const THROWS = "?Throws";
export const OK = "?Ok";
export const THROWN = "?Thrown";
const R: Type = { k: "tvar", name: "R" };
export const THROWS_DECL: DataDecl = { name: THROWS, tparams: ["R"], ctors: [{ tag: OK, fields: [{ name: "value", type: R }] }, { tag: THROWN, fields: [] }] };
export const throwsOf = (t: Type): Type & { k: "data" } => ({ k: "data", name: THROWS, args: [t] });

/** Where `throw` is, until this pass. No definition has the name. */
export const THROW = "'throw";

// ---- JavaScript functions that throw for some arguments -----------------

const fn = (params: readonly Type[], result: Type): FnType => ({ k: "fn", params, result });
const tStr: Type = { k: "str" };

/** `new URL(...)`, read as its parts. Only these are kept, and each is a string. */
export const URL_TYPE = "?URL";
export const URL_PARTS = ["href", "origin", "protocol", "username", "password", "host", "hostname", "port", "pathname", "search", "hash"] as const;
export const URL_DECL: DataDecl = { name: URL_TYPE, tparams: [], ctors: [{ tag: URL_TYPE, fields: URL_PARTS.map((p) => ({ name: `'${p}`, type: tStr })) }] };
const tUrl: Type = { k: "data", name: URL_TYPE, args: [] };

/**
 * Opaque, as `trim` is: a proof holds whatever they give, also where they throw.
 * Here they are typed as what they give when they do not throw; the pass makes
 * the result `?Throws`.
 */
export const THROWING: Readonly<Record<string, FnType>> = {
  "=decodeURIComponent": fn([tStr], tStr),
  "=encodeURIComponent": fn([tStr], tStr),
  "=decodeURI": fn([tStr], tStr),
  "=encodeURI": fn([tStr], tStr),
  "=URL": fn([tStr], tUrl),
  "=URL#2": fn([tStr, tStr], tUrl),
};
export const isThrowing = (name: string): boolean => Object.hasOwn(THROWING, name);
/** The type an opaque function has once this pass has run. */
export const thrownType = (name: string, t: FnType): FnType => (isThrowing(name) ? { ...t, result: throwsOf(t.result) } : t);

// ---- the pass -------------------------------------------------------------

export type Refusal = { readonly at: Span | undefined; readonly title: string; readonly label: string; readonly help: string };
class Refused extends Error {
  constructor(readonly refusal: Refusal) {
    super(refusal.title);
  }
}

/**
 * A `catch`: until this pass, a match on the call of the function that the
 * `try` block is, with an arm for `?Thrown` and one for `?Ok`.
 */
const isCatch = (t: Term): t is Term & { k: "match"; scrut: Term & { k: "app"; fn: Term & { k: "ref" } } } =>
  t.k === "match" && t.arms.length === 2 && t.arms.some((a) => a.tag === THROWN) && t.arms.some((a) => a.tag === OK) && t.scrut.k === "app" && t.scrut.fn.k === "ref";

const children = (t: Term): readonly Term[] => {
  switch (t.k) {
    case "app":
      return [t.fn, ...t.args];
    case "prim":
      return t.args;
    case "ctor":
      return t.fields.map(([, f]) => f);
    case "if":
      return [t.cond, t.then, t.else];
    case "match":
      return [t.scrut, ...t.arms.map((a) => a.body)];
    case "let":
      return [t.value, t.body];
    case "lam":
      return [t.body];
    default:
      return [];
  }
};

export type Thrown = {
  /** The definitions that may throw. */
  readonly may: ReadonlySet<string>;
  readonly defs: ReadonlyMap<string, Def>;
  /** Definitions that cannot be read this way, with why. */
  readonly refused: ReadonlyMap<string, Refusal>;
  /** A law's statement, or a claim of a proof: `?Thrown` is `false`. */
  readonly statement: (body: Term, vars: ReadonlyMap<string, Type>, tvars?: ReadonlySet<string>) => Term;
};

/** `typing` has every definition as the front end made it, and a signature for each opaque function. */
export const thrown = (typing: Program, defs: ReadonlyMap<string, Def>): Thrown => {
  const may = new Set<string>();
  const callThrows = (name: string): boolean => isThrowing(name) || may.has(name);
  const throws = (t: Term): boolean => {
    if (t.k === "ref") return t.name === THROW;
    if (t.k === "lam") return false;
    // The handler runs only if the block may throw.
    if (isCatch(t)) return t.scrut.args.some(throws) || t.arms.some((a) => (a.tag === OK || may.has(t.scrut.fn.name)) && throws(a.body));
    if (t.k === "app" && t.fn.k === "ref" && callThrows(t.fn.name)) return true;
    return children(t).some(throws);
  };

  // Which definitions may throw: those that throw, and those that call one, to a fixed point.
  for (let changed = true; changed; ) {
    changed = false;
    for (const def of defs.values())
      if (!may.has(def.name) && throws(def.body)) {
        may.add(def.name);
        changed = true;
      }
  }

  let fresh = 0;
  const typed = (value: Term, type: Type): Term => ({ k: "let", name: "'typed", type, value, body: { k: "var", name: "'typed" } });
  const ok = (t: Term, type: Type): Term => typed({ k: "ctor", tag: OK, fields: [["value", t]] }, throwsOf(type));
  const fail = (type: Type): Term => typed({ k: "ctor", tag: THROWN, fields: [] }, throwsOf(type));

  type Env = TypeEnv;
  const withVar = (env: Env, name: string, type: Type): Env => ({ ...env, vars: new Map(env.vars).set(name, type) });
  const armEnv = (env: Env, scrut: Type, arm: Arm): Env => {
    const decl = scrut.k === "data" ? dataOf(typing, scrut.name) : undefined;
    const ctor = decl?.ctors.find((c) => c.tag === arm.tag);
    if (!decl || !ctor || scrut.k !== "data") return env;
    const fields = ctorFields(decl, ctor, scrut.args);
    const vars = new Map(env.vars);
    for (const [field, name] of arm.binders) vars.set(name, fields.find((f) => f.name === field)!.type);
    return { ...env, vars };
  };

  /** A function that may throw, used as a value: what it gives could not be passed on. */
  const loose = (t: Term, head: boolean): void => {
    if (t.k === "ref" && !head && may.has(t.name)) throw new Refused({ at: t.at, title: "a function that may throw is only read where it is called", label: "it may throw here", help: "call it: `(x) => f(x)` passes on what it throws as a value would not" });
    if (t.k === "lam" && throws(t.body)) throw new Refused({ at: t.at ?? t.body.at, title: "an arrow function that may throw is outside the verifiable subset", label: "something in it may throw", help: "move the call out of the arrow function, or catch it inside: `try { ... } catch { ... }`" });
    if (t.k === "app") {
      loose(t.fn, true);
      t.args.forEach((a) => loose(a, false));
      return;
    }
    children(t).forEach((c) => loose(c, false));
  };

  /** Terms that cannot throw, with the `catch`es inside them made matches on `?Throws`. */
  const plain = (t: Term): Term => {
    if (isCatch(t)) return caught(t, (body) => plain(body));
    switch (t.k) {
      case "app":
        return { ...t, fn: plain(t.fn), args: t.args.map(plain) };
      case "prim":
        return { ...t, args: t.args.map(plain) };
      case "ctor":
        return { ...t, fields: t.fields.map(([n, f]) => [n, plain(f)] as const) };
      case "if":
        return { ...t, cond: plain(t.cond), then: plain(t.then), else: plain(t.else) };
      case "match":
        return { ...t, scrut: plain(t.scrut), arms: t.arms.map((a) => ({ ...a, body: plain(a.body) })) };
      case "let":
        return { ...t, value: plain(t.value), body: plain(t.body) };
      case "lam":
        return { ...t, body: plain(t.body) };
      default:
        return t;
    }
  };

  /** A `catch`. When its block cannot throw, it is the block alone. */
  const caught = (t: Term & { k: "match" }, arm: (body: Term, binder: string | null) => Term): Term => {
    const handler = t.arms.find((a) => a.tag === THROWN)!;
    const done = t.arms.find((a) => a.tag === OK)!;
    const name = done.binders[0]?.[1] ?? "'ignored";
    const call = t.scrut as Term & { k: "app"; fn: Term & { k: "ref" } };
    if (!may.has(call.fn.name)) return { k: "let", name, type: defs.get(call.fn.name)!.result, value: call, body: arm(done.body, name), ...(t.at ? { at: t.at } : {}) };
    return { ...t, arms: [{ ...handler, body: arm(handler.body, null) }, { ...done, body: arm(done.body, name) }] };
  };

  /** `t`, of type `type`, as a term of type `?Throws<type>`. */
  const lift = (t: Term, env: Env, type: Type): Term => {
    if (!throws(t)) return ok(plain(t), type);
    const again = (x: Term): Term => lift(x, env, type);
    switch (t.k) {
      case "ref":
        return fail(type);
      case "app": {
        const head = t.fn;
        if (head.k === "ref" && callThrows(head.name))
          return all(t.args, env, type, (args) => {
            const call: Term = { ...t, args };
            // What the callee gives is the type here, but for a value that is converted on the way.
            const gives = synth(env, t);
            if (typeKey(gives) === typeKey(type)) return call;
            const v = `'v${fresh++}`;
            return { k: "match", scrut: call, arms: [{ tag: THROWN, binders: [], body: fail(type) }, { tag: OK, binders: [["value", v]], body: ok({ k: "var", name: v }, type) }] };
          });
        return all([head, ...t.args], env, type, ([fn, ...args]) => ok({ ...t, fn: fn!, args }, type));
      }
      case "prim":
        return all(t.args, env, type, (args) => ok({ ...t, args }, type));
      case "ctor":
        return all(
          t.fields.map(([, f]) => f),
          env,
          type,
          (fs) => ok({ ...t, fields: t.fields.map(([n], i) => [n, fs[i]!] as const) }, type),
        );
      case "if":
        return one(t.cond, env, type, (cond) => ({ ...t, cond, then: again(t.then), else: again(t.else) }));
      case "let": {
        const known = t.type ?? synth(env, t.value);
        return one(t.value, env, type, (value) => ({ ...t, value, body: lift(t.body, withVar(env, t.name, known), type) }));
      }
      case "match": {
        if (isCatch(t)) {
          const result = defs.get(t.scrut.fn.name)!.result;
          return caught(t, (body, binder) => lift(body, binder === null ? env : withVar(env, binder, result), type));
        }
        const scrutType = synth(env, t.scrut);
        return one(t.scrut, env, type, (scrut) => ({ ...t, scrut, arms: t.arms.map((a) => ({ ...a, body: lift(a.body, armEnv(env, scrutType, a), type) })) }));
      }
      default:
        return ok(plain(t), type);
    }
  };

  /** Goes on with the value of `s`, or passes `?Thrown` on. */
  const one = (s: Term, env: Env, type: Type, then: (value: Term) => Term): Term => {
    if (!throws(s)) return then(plain(s));
    const known = synth(env, s);
    const v = `'v${fresh++}`;
    return { k: "match", scrut: lift(s, env, known), arms: [{ tag: THROWN, binders: [], body: fail(type) }, { tag: OK, binders: [["value", v]], body: then({ k: "var", name: v }) }] };
  };
  const all = (ss: readonly Term[], env: Env, type: Type, then: (values: readonly Term[]) => Term): Term => {
    const go = (i: number, done: readonly Term[]): Term => (i === ss.length ? then(done) : one(ss[i]!, env, type, (v) => go(i + 1, [...done, v])));
    return go(0, []);
  };

  const out = new Map<string, Def>();
  const refused = new Map<string, Refusal>();
  for (const def of defs.values()) {
    try {
      loose(def.body, false);
      if (!may.has(def.name)) {
        out.set(def.name, { ...def, body: plain(def.body) });
        continue;
      }
      if (def.params === null) throw new Refused({ at: def.at, title: "a constant whose value may throw is outside the verifiable subset", label: "it would throw when the module is loaded", help: "make it a function, or catch what it throws: `try { ... } catch { ... }`" });
      const env: Env = { prog: typing, vars: new Map(def.params.map((p) => [p.name, p.type] as const)), tvars: new Set(def.tparams), compares: true };
      out.set(def.name, { ...def, result: throwsOf(def.result), body: lift(def.body, env, def.result) });
    } catch (e) {
      // What does not type here is rejected by the kernel, as it stands.
      if (e instanceof KernelFail) out.set(def.name, def);
      else if (e instanceof Refused) refused.set(def.name, e.refusal);
      else throw e;
    }
  }

  const statement = (body: Term, vars: ReadonlyMap<string, Type>, tvars: ReadonlySet<string> = new Set()): Term => {
    loose(body, false);
    if (!throws(body)) return plain(body);
    const b = `'v${fresh++}`;
    let lifted: Term;
    try {
      lifted = lift(body, { prog: typing, vars, tvars, compares: true }, { k: "bool" });
    } catch (e) {
      if (e instanceof KernelFail) return body;
      throw e;
    }
    return { k: "match", scrut: lifted, arms: [{ tag: THROWN, binders: [], body: { k: "bool", v: false } }, { tag: OK, binders: [["value", b]], body: { k: "var", name: b } }], ...(body.at ? { at: body.at } : {}) };
  };

  return { may, defs: out, refused, statement };
};

export const refusalOf = (e: unknown): Refusal | null => (e instanceof Refused ? e.refusal : null);
