// Opaque functions: those whose result is not looked into, such as `s.trim()`.
//
// To the kernel there is no such thing. A definition that reaches an opaque
// function gets it as one more parameter, and so does a law, which then says
// that it holds whatever that function gives. The function that is really
// called is one of those. So nothing is taken on trust but that it is a function
// at all: that it always returns, and gives the same answer to the same arguments.

import { isOpaque, refsOf, type Def, type LawDecl, type Param, type Program, type Term, type Type } from "../kernel/term.ts";
import type { Proof } from "../kernel/proof.ts";

export type FnType = Type & { readonly k: "fn" };

export type Lifted = {
  readonly prog: Program;
  readonly law: (law: LawDecl) => LawDecl;
  /** The opaque functions that a law reaches. */
  readonly reached: (law: LawDecl) => readonly string[];
  /**
   * A proof of a law that has been lifted. It may use laws about opaque functions
   * that its own law knows nothing of. Those hold for every function, so any will do.
   */
  readonly proof: (law: LawDecl, proof: Proof, laws: ReadonlyMap<string, LawDecl>, any: (t: FnType, name: string) => Term) => Proof;
};

const mapped = (t: Term, f: (t: Term) => Term): Term => {
  switch (t.k) {
    case "ctor":
      return { ...t, fields: t.fields.map(([n, x]) => [n, f(x)] as const) };
    case "lam":
      return { ...t, body: f(t.body) };
    case "app":
      return { ...t, fn: f(t.fn), args: t.args.map(f) };
    case "prim":
      return { ...t, args: t.args.map(f) };
    case "if":
      return { ...t, cond: f(t.cond), then: f(t.then), else: f(t.else) };
    case "match":
      return { ...t, scrut: f(t.scrut), arms: t.arms.map((a) => ({ ...a, body: f(a.body) })) };
    case "let":
      return { ...t, value: f(t.value), body: f(t.body) };
    default:
      return t;
  }
};

/** `nameOf` gives the name of the opaque function that a reference means, if it means one. */
export const lift = (prog: Program, types: ReadonlyMap<string, FnType>, nameOf: (ref: string) => string | null): Lifted => {
  const direct = new Map<string, ReadonlySet<string>>();
  const callers = new Map<string, string[]>();
  const opaqueIn = (body: Term): Set<string> => new Set([...refsOf(body)].flatMap((r) => nameOf(r) ?? []));
  for (const def of prog.defs.values()) {
    direct.set(def.name, opaqueIn(def.body));
    for (const r of refsOf(def.body)) if (nameOf(r) === null && prog.defs.has(r)) callers.set(r, [...(callers.get(r) ?? []), def.name]);
  }
  // What a definition reaches, its callers reach.
  const all = new Map([...direct].map(([k, names]) => [k, new Set(names)] as const));
  const queue = [...direct].filter(([, names]) => names.size > 0).map(([k]) => k);
  while (queue.length) {
    const name = queue.pop()!;
    for (const caller of callers.get(name) ?? []) {
      const mine = all.get(caller)!;
      const before = mine.size;
      for (const o of all.get(name)!) mine.add(o);
      if (mine.size > before) queue.push(caller);
    }
  }
  const reachedBy = (def: string): readonly string[] => [...(all.get(def) ?? [])].sort();
  const param = (name: string): Param => ({ name, type: types.get(name)! });

  const go = (t: Term, give: (name: string) => Term): Term => {
    const self = (x: Term): Term => go(x, give);
    const extra = (name: string): readonly Term[] => reachedBy(name).map(give);
    if (t.k === "app" && t.fn.k === "ref" && nameOf(t.fn.name) === null) {
      const more = extra(t.fn.name);
      if (more.length && prog.defs.get(t.fn.name)!.params !== null) return { ...t, args: [...t.args.map(self), ...more] };
    }
    if (t.k !== "ref") return mapped(t, self);
    const name = nameOf(t.name);
    if (name !== null) return give(name);
    const more = extra(t.name);
    if (more.length === 0) return t;
    const { params } = prog.defs.get(t.name)!;
    if (params === null) return { k: "app", fn: t, args: more };
    // The function as a value: the caller passes only the parameters that it knows of.
    const own = params.map((p, i) => ({ name: `'x${i}`, type: p.type }));
    return { k: "lam", params: own, body: { k: "app", fn: t, args: [...own.map((p): Term => ({ k: "var", name: p.name })), ...more] } };
  };
  const asVar = (name: string): Term => ({ k: "var", name });

  const defs = new Map<string, Def>();
  for (const def of prog.defs.values()) {
    const names = reachedBy(def.name);
    defs.set(def.name, names.length === 0 ? def : { ...def, params: [...(def.params ?? []), ...names.map(param)], body: go(def.body, asVar) });
  }

  const reached = (law: LawDecl): readonly string[] => {
    const own = law.params.filter((p) => isOpaque(p.name)).map((p) => p.name);
    return own.length ? own : [...new Set([...refsOf(law.body)].flatMap((r) => nameOf(r) ?? reachedBy(r)))].sort();
  };

  return {
    prog: { datas: prog.datas, defs },
    reached,
    law: (law) => {
      const names = reached(law);
      return names.length === 0 ? law : { ...law, params: [...law.params, ...names.map(param)], body: go(law.body, asVar) };
    },
    proof: (law, proof, laws, any) => {
      const mine = new Set(reached(law));
      const give = (name: string): Term => (mine.has(name) ? asVar(name) : any(types.get(name)!, name));
      const term = (t: Term): Term => go(t, give);
      const step = (p: Proof): Proof => {
        switch (p.k) {
          case "rewrite": {
            const fact = p.fact;
            return { ...p, fact: fact.k === "hyp" ? fact : { ...fact, args: [...fact.args.map(term), ...(laws.has(fact.name) ? reached(laws.get(fact.name)!).map(give) : [])] }, then: step(p.then) };
          }
          case "have":
            return { ...p, claim: term(p.claim), by: step(p.by), then: step(p.then) };
          case "cases":
            return { ...p, scrut: term(p.scrut), arms: p.arms.map((a) => ({ ...a, body: step(a.body) })) };
          default:
            return p;
        }
      };
      return step(proof);
    },
  };
};
