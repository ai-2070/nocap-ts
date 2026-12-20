// Claim identity. A claim hash names exactly what was proved and under which
// rules: the calculus, the statement with everything it mentions, and the
// axioms used. It does not cover the proof.

import { dataOf, refsOf, termKey, typeKey, type KeyOpts, type LawDecl, type Program, type Term, type Type } from "../kernel/term.ts";
import { sha256Hex } from "./sha256.ts";

export const CLAIM_DOMAIN = "nocap-ts-claim-v1";

const dataNamesIn = (t: Type, out: Set<string>): void => {
  if (t.k === "data") {
    out.add(t.name);
    t.args.forEach((a) => dataNamesIn(a, out));
  } else if (t.k === "fn") {
    t.params.forEach((p) => dataNamesIn(p, out));
    dataNamesIn(t.result, out);
  }
};

/**
 * Content hashes of declarations: names do not matter, meaning does.
 *
 * Declarations that refer to each other in a circle are hashed as a group.
 * Each member starts from its own text with the group's members left blank,
 * and is then re-hashed as many times as the group is large, each time with
 * the previous hashes of the members it mentions. The result depends neither
 * on names nor on which member is asked for first.
 */
export const hasher = (prog: Program) => {
  const defMemo = new Map<string, string>();
  const dataMemo = new Map<string, string>();

  const reach = (start: string, next: (name: string) => readonly string[]): ReadonlySet<string> => {
    const seen = new Set<string>();
    const stack = [...next(start)];
    while (stack.length) {
      const name = stack.pop()!;
      if (seen.has(name)) continue;
      seen.add(name);
      stack.push(...next(name));
    }
    return seen;
  };

  const grouped = (
    kind: string,
    name: string,
    memo: Map<string, string>,
    next: (name: string) => readonly string[],
    text: (name: string, ref: (other: string) => string) => string | null,
  ): string => {
    const done = memo.get(name);
    if (done) return done;
    if (text(name, () => "") === null) return `missing:${name}`;
    const group = [name, ...[...reach(name, next)].filter((other) => other !== name && reach(other, next).has(name))];
    const inGroup = new Set(group);
    const outside = (other: string): string => grouped(kind, other, memo, next, text);
    let prev = new Map<string, string>(group.map((m) => [m, "rec"]));
    for (let round = 0; round <= group.length; round++) {
      const before = prev;
      prev = new Map(group.map((m) => [m, sha256Hex(text(m, (other) => (inGroup.has(other) ? before.get(other)! : outside(other))) ?? "")]));
    }
    for (const m of group) memo.set(m, sha256Hex(`${kind}|${group.length}|${prev.get(m)}`));
    return memo.get(name)!;
  };

  const dataNext = (name: string): readonly string[] => {
    const out = new Set<string>();
    for (const c of dataOf(prog, name)?.ctors ?? []) for (const f of c.fields) dataNamesIn(f.type, out);
    return [...out];
  };
  const dataText = (name: string, ref: (other: string) => string): string | null => {
    const decl = dataOf(prog, name);
    if (!decl) return null;
    const opts: KeyOpts = { data: ref };
    return `data|${decl.tparams.join(",")}|${decl.ctors.map((c) => `${JSON.stringify(c.tag)}{${c.fields.map((f) => `${f.name}:${typeKey(f.type, opts)}`).join(",")}}`).join("|")}`;
  };
  const dataHash = (name: string): string => grouped("data", name, dataMemo, dataNext, dataText);

  const defNext = (name: string): readonly string[] => {
    const def = prog.defs.get(name);
    return def ? [...refsOf(def.body)].filter((other) => prog.defs.has(other)) : [];
  };
  const defText = (name: string, ref: (other: string) => string): string | null => {
    const def = prog.defs.get(name);
    if (!def) return null;
    const opts: KeyOpts = { ref: (other) => (prog.defs.has(other) ? ref(other) : `missing:${other}`), data: dataHash };
    const params = def.params === null ? "const" : def.params.map((p) => typeKey(p.type, opts)).join(",");
    const body: Term = def.params === null ? def.body : { k: "lam", params: def.params, body: def.body };
    return `def|${def.tparams.join(",")}|${params}|${typeKey(def.result, opts)}|${termKey(body, opts)}`;
  };
  const defHash = (name: string): string => grouped("def", name, defMemo, defNext, defText);

  const statementHash = (law: LawDecl): string => {
    const opts: KeyOpts = { ref: defHash, data: dataHash };
    return sha256Hex(`law|${termKey({ k: "lam", params: law.params, body: law.body }, opts)}`);
  };

  return { defHash, dataHash, statementHash };
};

export const claimHash = (calculusId: string, statement: string, axioms: readonly string[]): string =>
  sha256Hex([CLAIM_DOMAIN, calculusId, statement, [...axioms].sort().join(",")].join("\n"));

/** Everything a statement mentions, for reports. */
export const mentions = (prog: Program, law: LawDecl): readonly string[] => {
  const seen = new Set<string>();
  const stack = [...refsOf(law.body)];
  while (stack.length) {
    const name = stack.pop()!;
    if (seen.has(name)) continue;
    seen.add(name);
    const def = prog.defs.get(name);
    if (def) for (const next of refsOf(def.body)) stack.push(next);
  }
  return [...seen].sort();
};
