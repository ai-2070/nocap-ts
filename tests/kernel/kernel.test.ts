import { expect, test } from "bun:test";
import { checkLawProof, checkProgram, checkStatement } from "../../src/kernel/check.ts";
import { render, fromFailure } from "../../src/diag/diagnostic.ts";
import type { Failure } from "../../src/kernel/fail.ts";
import type { Proof } from "../../src/kernel/proof.ts";
import { tBool, type Def } from "../../src/kernel/term.ts";
import { addComm, addSucc, addZero, call, eq, law, laws, nat, program, succ, x, zero } from "./build.ts";

const refl: Proof = { k: "refl" };
const prog = program();
const text = (f: readonly Failure[]) => f.map((d) => render(fromFailure(d), new Map())).join("\n\n");

const addZeroProof: Proof = {
  k: "cases",
  scrut: x("n"),
  arms: [
    { tag: "zero", binders: [], body: refl },
    { tag: "succ", binders: [["pred", "p"]], body: { k: "rewrite", fact: { k: "law", name: "addZero", args: [x("p")] }, back: false, then: refl } },
  ],
};

test("the program type-checks and terminates", () => {
  expect([...checkProgram(prog)]).toEqual([]);
  expect(checkStatement(prog, new Map(), addZero)).toBeNull();
});

test("addZero is proved by induction", () => {
  const r = checkLawProof(prog, laws, addZero, ["n"], addZeroProof, undefined);
  expect(r).toEqual({ errors: [], holes: [], deps: [] });
});

test("addSucc and addComm are proved, and addComm depends on the other two", () => {
  const succProof: Proof = {
    k: "cases",
    scrut: x("a"),
    arms: [
      { tag: "zero", binders: [], body: refl },
      { tag: "succ", binders: [["pred", "p"]], body: { k: "rewrite", fact: { k: "law", name: "addSucc", args: [x("p"), x("b")] }, back: false, then: refl } },
    ],
  };
  expect(checkLawProof(prog, laws, addSucc, ["a", "b"], succProof, undefined).errors).toEqual([]);

  const commProof: Proof = {
    k: "cases",
    scrut: x("a"),
    arms: [
      { tag: "zero", binders: [], body: { k: "rewrite", fact: { k: "law", name: "addZero", args: [x("b")] }, back: false, then: refl } },
      {
        tag: "succ",
        binders: [["pred", "p"]],
        body: {
          k: "rewrite",
          fact: { k: "law", name: "addComm", args: [x("p"), x("b")] },
          back: false,
          then: { k: "rewrite", fact: { k: "law", name: "addSucc", args: [x("b"), x("p")] }, back: false, then: refl },
        },
      },
    ],
  };
  const r = checkLawProof(prog, laws, addComm, ["a", "b"], commProof, undefined);
  expect(r.errors).toEqual([]);
  expect(r.deps).toEqual(["addSucc", "addZero"]);
});

test("refl alone is rejected, and the message shows the smallest difference", () => {
  const bad: Proof = {
    k: "cases",
    scrut: x("n"),
    arms: [
      { tag: "zero", binders: [], body: refl },
      { tag: "succ", binders: [["pred", "p"]], body: refl },
    ],
  };
  const r = checkLawProof(prog, laws, addZero, ["n"], bad, undefined);
  expect(text(r.errors)).toBe(
    [
      "error[P0201]: `refl` needs both sides to be identical after evaluation",
      "  = sides differ",
      "  = goal:     add(succ(p), zero) === succ(p)",
      "  = left:     succ(add(p, zero))",
      "  = right:    succ(p)",
      "  = differ:   add(p, zero)  vs  p",
      "  = in scope: p: Nat",
    ].join("\n"),
  );
});

test("a false law cannot be proved: the failing case evaluates to false", () => {
  const wrong = law("wrong", [["n", nat]], eq(call("add", x("n"), zero), zero));
  const proof: Proof = {
    k: "cases",
    scrut: x("n"),
    arms: [
      { tag: "zero", binders: [], body: refl },
      { tag: "succ", binders: [["pred", "p"]], body: refl },
    ],
  };
  const r = checkLawProof(prog, new Map([...laws, ["wrong", wrong]]), wrong, ["n"], proof, undefined);
  expect(r.errors.map((e) => e.code)).toEqual(["P0202"]);
});

test("a law may not be used on itself without getting smaller", () => {
  const circular: Proof = { k: "rewrite", fact: { k: "law", name: "addZero", args: [x("n")] }, back: false, then: refl };
  const r = checkLawProof(prog, laws, addZero, ["n"], circular, undefined);
  expect(r.errors.map((e) => e.code)).toEqual(["P0401"]);
});

test("a hole reports the goal and leaves the law open", () => {
  const partial: Proof = {
    k: "cases",
    scrut: x("n"),
    arms: [
      { tag: "zero", binders: [], body: refl },
      { tag: "succ", binders: [["pred", "p"]], body: { k: "hole" } },
    ],
  };
  const r = checkLawProof(prog, laws, addZero, ["n"], partial, undefined);
  expect(r.errors).toEqual([]);
  expect(text(r.holes)).toBe(
    ["error[P0001]: open goal", "  = this hole is not proved yet", "  = goal:     add(p, zero) === p", "  = in scope: p: Nat"].join("\n"),
  );
});

test("missing and unknown cases are rejected with a skeleton", () => {
  const missing: Proof = { k: "cases", scrut: x("n"), arms: [{ tag: "zero", binders: [], body: refl }] };
  const r = checkLawProof(prog, laws, addZero, ["n"], missing, undefined);
  expect(r.errors[0]!.code).toBe("P0502");
  expect(r.errors[0]!.help[0]).toBe("cover every case: `cases(n, { zero: () => hole(), succ: ({ pred }) => hole() })`");
});

test("splitting on a term adds a hypothesis that rewrites the goal", () => {
  // isZero(n) === true  implies  n === zero, stated as a boolean.
  const stmt = law("zeroOnly", [["n", nat]], { k: "if", cond: call("isZero", x("n")), then: eq(x("n"), zero), else: { k: "bool", v: true } });
  const proof: Proof = {
    k: "cases",
    scrut: x("n"),
    arms: [
      { tag: "zero", binders: [], body: refl },
      { tag: "succ", binders: [["pred", "p"]], body: refl },
    ],
  };
  expect(checkLawProof(prog, laws, stmt, ["n"], proof, undefined).errors).toEqual([]);

  const viaTerm: Proof = {
    k: "cases",
    scrut: call("isZero", x("n")),
    arms: [
      { tag: "true", binders: [], hyp: "h", body: { k: "cases", scrut: x("n"), arms: [{ tag: "zero", binders: [], body: refl }, { tag: "succ", binders: [["pred", "p"]], body: { k: "absurd" } }] } },
      { tag: "false", binders: [], hyp: "h", body: refl },
    ],
  };
  expect(checkLawProof(prog, laws, stmt, ["n"], viaTerm, undefined).errors).toEqual([]);
});

test("absurd is rejected when nothing contradicts", () => {
  const r = checkLawProof(prog, laws, addZero, ["n"], { k: "absurd" }, undefined);
  expect(r.errors.map((e) => e.code)).toEqual(["P0601"]);
});

test("non-terminating and ill-typed definitions are rejected", () => {
  const loop: Def = { name: "loop", tparams: [], params: [{ name: "a", type: nat }], result: nat, body: call("loop", x("a")) };
  const illTyped: Def = { name: "bad", tparams: [], params: [{ name: "a", type: nat }], result: tBool, body: succ(x("a")) };
  const broken = checkProgram(program([loop, illTyped]));
  expect(broken.get("loop")!.code).toBe("T0301");
  expect(broken.get("bad")!.code).toBe("T0100");
  const usesLoop = law("usesLoop", [["n", nat]], eq(call("loop", x("n")), zero));
  expect(checkStatement(program([loop, illTyped]), broken, usesLoop)!.code).toBe("L0201");
});

test("a reused name does not inherit the standing of the variable it replaced", () => {
  // x is split away; the name x is then given to a part of add(y, y), which is no part of the law's x.
  const stale: Proof = {
    k: "cases",
    scrut: x("x"),
    arms: [
      { tag: "zero", binders: [], body: { k: "hole" } },
      {
        tag: "succ",
        binders: [["pred", "p"]],
        body: {
          k: "cases",
          scrut: call("add", x("y"), x("y")),
          arms: [
            { tag: "zero", binders: [], body: { k: "hole" } },
            {
              tag: "succ",
              binders: [["pred", "x"]],
              body: {
                k: "cases",
                scrut: x("x"),
                arms: [
                  { tag: "zero", binders: [], body: { k: "hole" } },
                  {
                    tag: "succ",
                    binders: [["pred", "q"]],
                    // Uses the law on q as if q were smaller than the law's first parameter.
                    body: {
                      k: "have",
                      claim: eq(call("add", x("q"), x("y")), call("add", x("y"), x("q"))),
                      by: { k: "rewrite", fact: { k: "law", name: "addComm", args: [x("q"), x("y")] }, back: false, then: refl },
                      hyp: "h",
                      then: { k: "hole" },
                    },
                  },
                ],
              },
            },
          ],
        },
      },
    ],
  };
  const r = checkLawProof(prog, laws, addComm, ["x", "y"], stale, undefined);
  expect(r.errors.map((e) => e.code)).toEqual(["P0401"]);
});
