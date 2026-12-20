// Claim identity. A claim hash names exactly what was proved and under which
// rules: the calculus, the statement with everything it mentions, and the
// axioms used. It does not cover the proof.

import { LIST, dataOf, refsOf, termKey, typeKey, type KeyOpts, type LawDecl, type Program, type Term, type Type } from "../kernel/term.ts";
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
 * The groups of names that mention each other in a circle, a name that is in
 * no circle being a group of its own. A group comes after every group it
 * mentions. (Tarjan's algorithm, with its own stack: chains can be long.)
 */
const groupsOf = (names: Iterable<string>, next: (name: string) => readonly string[]): readonly (readonly string[])[] => {
  const groups: string[][] = [];
  const index = new Map<string, number>();
  const low = new Map<string, number>();
  const open: string[] = [];
  const isOpen = new Set<string>();
  const enter = (name: string): { name: string; next: readonly string[]; at: number } => {
    index.set(name, index.size);
    low.set(name, index.get(name)!);
    open.push(name);
    isOpen.add(name);
    return { name, next: next(name), at: 0 };
  };
  for (const start of names) {
    if (index.has(start)) continue;
    const path = [enter(start)];
    while (path.length) {
      const top = path[path.length - 1]!;
      const other = top.next[top.at++];
      if (other !== undefined) {
        if (!index.has(other)) path.push(enter(other));
        else if (isOpen.has(other)) low.set(top.name, Math.min(low.get(top.name)!, index.get(other)!));
        continue;
      }
      path.pop();
      const caller = path[path.length - 1];
      if (caller) low.set(caller.name, Math.min(low.get(caller.name)!, low.get(top.name)!));
      if (low.get(top.name) !== index.get(top.name)) continue;
      const group = open.splice(open.indexOf(top.name));
      group.forEach((member) => isOpen.delete(member));
      groups.push(group);
    }
  }
  return groups;
};

/**
 * Content hashes of declarations: names do not matter, meaning does.
 *
 * Declarations that refer to each other in a circle are hashed as a group.
 * Each member starts from its own text with the group's members left blank,
 * and is then re-hashed, each time with the previous hashes of the members it
 * mentions. After k rounds two hashes are equal when the members look the same
 * to a depth of k steps. Two groups of n members that are not the same differ
 * within 2n steps, as two automata with n states each do; n are not enough.
 * The result depends neither on names nor on which member is asked for first.
 */
export const hasher = (prog: Program) => {
  const hashesOf = (
    kind: string,
    names: Iterable<string>,
    next: (name: string) => readonly string[],
    text: (name: string, ref: (other: string) => string) => string,
  ): ReadonlyMap<string, string> => {
    const out = new Map<string, string>();
    for (const group of groupsOf(names, next)) {
      const inGroup = new Set(group);
      const circular = group.length > 1 || next(group[0]!).includes(group[0]!);
      let prev = new Map<string, string>(group.map((m) => [m, "rec"]));
      for (let round = 0; round <= (circular ? 2 * group.length : 0); round++) {
        const before = prev;
        prev = new Map(group.map((m) => [m, sha256Hex(text(m, (other) => (inGroup.has(other) ? before.get(other)! : (out.get(other) ?? `missing:${other}`))))]));
      }
      for (const m of group) out.set(m, sha256Hex(`${kind}|${group.length}|${prev.get(m)}`));
    }
    return out;
  };

  const dataNext = (name: string): readonly string[] => {
    const out = new Set<string>();
    for (const c of dataOf(prog, name)?.ctors ?? []) for (const f of c.fields) dataNamesIn(f.type, out);
    return [...out].filter((other) => dataOf(prog, other));
  };
  const dataText = (name: string, ref: (other: string) => string): string => {
    const decl = dataOf(prog, name)!;
    const opts: KeyOpts = { data: ref };
    return `data|${decl.tparams.join(",")}|${decl.ctors.map((c) => `${JSON.stringify(c.tag)}{${c.fields.map((f) => `${f.name}:${typeKey(f.type, opts)}`).join(",")}}`).join("|")}`;
  };
  const datas = hashesOf("data", [LIST, ...prog.datas.keys()], dataNext, dataText);
  const dataHash = (name: string): string => datas.get(name) ?? `missing:${name}`;

  const defNext = (name: string): readonly string[] => {
    const def = prog.defs.get(name);
    return def ? [...refsOf(def.body)].filter((other) => prog.defs.has(other)) : [];
  };
  const defText = (name: string, ref: (other: string) => string): string => {
    const def = prog.defs.get(name)!;
    const opts: KeyOpts = { ref: (other) => (prog.defs.has(other) ? ref(other) : `missing:${other}`), data: dataHash };
    const params = def.params === null ? "const" : def.params.map((p) => typeKey(p.type, opts)).join(",");
    const body: Term = def.params === null ? def.body : { k: "lam", params: def.params, body: def.body };
    return `def|${def.tparams.join(",")}|${params}|${typeKey(def.result, opts)}|${termKey(body, opts)}`;
  };
  const defs = hashesOf("def", prog.defs.keys(), defNext, defText);
  const defHash = (name: string): string => defs.get(name) ?? `missing:${name}`;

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
