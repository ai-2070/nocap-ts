// Claim identity. A claim hash names exactly what was proved and under which
// rules: the calculus, the statement with everything it mentions, and the
// axioms used. It does not cover the proof.

import { dataOf, refsOf, termKey, typeKey, type KeyOpts, type LawDecl, type Program, type Term } from "../kernel/term.ts";
import { sha256Hex } from "./sha256.ts";

export const CLAIM_DOMAIN = "tsproof-claim-v1";

/** Content hashes of declarations: names do not matter, meaning does. */
export const hasher = (prog: Program) => {
  const defMemo = new Map<string, string>();
  const dataMemo = new Map<string, string>();
  const defStack = new Set<string>();
  const dataStack: string[] = [];

  // A recursive type refers to itself by how far up the stack it sits, so the
  // hash of a type does not depend on where it was first reached from.
  const dataGo = (name: string): { hash: string; low: number } => {
    const done = dataMemo.get(name);
    if (done) return { hash: done, low: Infinity };
    const decl = dataOf(prog, name);
    if (!decl) return { hash: `missing:${name}`, low: Infinity };
    const pos = dataStack.lastIndexOf(name);
    if (pos >= 0) return { hash: `rec:${dataStack.length - 1 - pos}`, low: pos };
    const mine = dataStack.length;
    dataStack.push(name);
    let low = Infinity;
    const opts: KeyOpts = {
      data: (n) => {
        const r = dataGo(n);
        low = Math.min(low, r.low);
        return r.hash;
      },
    };
    const text = `data|${decl.tparams.join(",")}|${decl.ctors.map((c) => `${JSON.stringify(c.tag)}{${c.fields.map((f) => `${f.name}:${typeKey(f.type, opts)}`).join(",")}}`).join("|")}`;
    dataStack.pop();
    const hash = sha256Hex(text);
    if (low >= mine) dataMemo.set(name, hash);
    return { hash, low: low >= mine ? Infinity : low };
  };
  const dataHash = (name: string): string => dataGo(name).hash;

  const defHash = (name: string): string => {
    const done = defMemo.get(name);
    if (done) return done;
    const def = prog.defs.get(name);
    if (!def) return `missing:${name}`;
    if (defStack.has(name)) return "self";
    defStack.add(name);
    const opts: KeyOpts = { ref: defHash, data: dataHash };
    const params = def.params === null ? "const" : def.params.map((p) => typeKey(p.type, opts)).join(",");
    const body: Term = def.params === null ? def.body : { k: "lam", params: def.params, body: def.body };
    const text = `def|${def.tparams.join(",")}|${params}|${typeKey(def.result, opts)}|${termKey(body, opts)}`;
    defStack.delete(name);
    const hash = sha256Hex(text);
    defMemo.set(name, hash);
    return hash;
  };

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
