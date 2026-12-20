// Hand-built core terms for kernel tests: no parser involved.
import { TRUE, tBool, type DataDecl, type Def, type LawDecl, type Program, type Term, type Type } from "../../src/kernel/term.ts";

export const nat: Type = { k: "data", name: "Nat", args: [] };
export const zero: Term = { k: "ctor", tag: "zero", fields: [] };
export const succ = (pred: Term): Term => ({ k: "ctor", tag: "succ", fields: [["pred", pred]] });
export const x = (name: string): Term => ({ k: "var", name });
export const call = (name: string, ...args: Term[]): Term => ({ k: "app", fn: { k: "ref", name }, args });
export const eq = (a: Term, b: Term): Term => ({ k: "prim", op: "eq", args: [a, b] });

const natDecl: DataDecl = {
  name: "Nat",
  tparams: [],
  ctors: [
    { tag: "zero", fields: [] },
    { tag: "succ", fields: [{ name: "pred", type: nat }] },
  ],
};

// add(a, b) = match a { zero => b, succ(p) => succ(add(p, b)) }
const add: Def = {
  name: "add",
  tparams: [],
  params: [
    { name: "a", type: nat },
    { name: "b", type: nat },
  ],
  result: nat,
  body: {
    k: "match",
    scrut: x("a"),
    arms: [
      { tag: "zero", binders: [], body: x("b") },
      { tag: "succ", binders: [["pred", "p"]], body: succ(call("add", x("p"), x("b"))) },
    ],
  },
};

// isZero(a) = match a { zero => true, succ(p) => false }
const isZero: Def = {
  name: "isZero",
  tparams: [],
  params: [{ name: "a", type: nat }],
  result: tBool,
  body: {
    k: "match",
    scrut: x("a"),
    arms: [
      { tag: "zero", binders: [], body: TRUE },
      { tag: "succ", binders: [["pred", "p"]], body: { k: "bool", v: false } },
    ],
  },
};

export const program = (extra: Def[] = []): Program => ({
  datas: new Map([["Nat", natDecl]]),
  defs: new Map([add, isZero, ...extra].map((d) => [d.name, d] as const)),
});

export const law = (name: string, params: [string, Type][], body: Term): LawDecl => ({
  name,
  params: params.map(([n, type]) => ({ name: n, type })),
  body,
});

export const addZero = law("addZero", [["x", nat]], eq(call("add", x("x"), zero), x("x")));
export const addSucc = law("addSucc", [["x", nat], ["y", nat]], eq(call("add", x("x"), succ(x("y"))), succ(call("add", x("x"), x("y")))));
export const addComm = law("addComm", [["x", nat], ["y", nat]], eq(call("add", x("x"), x("y")), call("add", x("y"), x("x"))));
export const laws = new Map([addZero, addSucc, addComm].map((l) => [l.name, l] as const));
