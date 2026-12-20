import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { LAWS, disk, project, proofs } from "../check/files.ts";

test("a false law is refuted with the smallest counterexample", () => {
  const laws = LAWS.replace("eq(add(x, zero), x)", "eq(add(x, zero), zero)");
  const r = check(project({ "laws.ts": laws, "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => hole() }));") }));
  const x = r.verdicts[0]!;
  expect(x.status).toBe("refuted");
  expect(x.counterexample).toEqual({ x: "succ(zero)" });
  expect(x.diagnostics.map((d) => d.rendered)).toEqual([
    [
      "error[R0001]: law `addZero` is false",
      " --> laws.ts:3:14",
      "  |",
      "3 | export const addZero = law((x: Nat): boolean => eq(add(x, zero), zero));",
      "  |              ^^^^^^^ the statement evaluates to `false` for the values below",
      "  |",
      "  = statement: (x: Nat) => add(x, zero) === zero",
      "  = x:         succ(zero)",
      "  = help: no proof exists: fix the definitions the law mentions, or correct the law",
    ].join("\n"),
  ]);
  expect(r.ok).toBe(false);
});

test("a bug in the code under a true-looking law is found", () => {
  const sort = `export const insert = (x: bigint, xs: readonly bigint[]): readonly bigint[] => {
  if (xs.length === 0) return [x];
  return x <= xs[0] ? [x, ...xs] : [xs[0], ...insert(x, xs.slice(1))];
};
// Bug: drops the head instead of inserting it.
export const sort = (xs: readonly bigint[]): readonly bigint[] => xs.length === 0 ? [] : sort(xs.slice(1));
export const size = (xs: readonly bigint[]): bigint => xs.length === 0 ? 0n : 1n + size(xs.slice(1));
`;
  const laws = `import { law } from "./nocap-ts.ts";\nimport { size, sort } from "./sort.ts";\nexport const sortKeepsSize = law((xs: readonly bigint[]): boolean => size(sort(xs)) === size(xs));\n`;
  const r = check(project({ "sort.ts": sort, "laws.ts": laws, "proofs.ts": proofs("") }));
  expect(r.verdicts[0]!.status).toBe("refuted");
  expect(r.verdicts[0]!.counterexample).toEqual({ xs: "[0n]" });
});

test("true laws are not refuted, proved or not", () => {
  const r = check(disk("examples/nat/laws.ts", "examples/nat/nat.ts", "lib/nocap-ts.ts"));
  expect(r.verdicts.map((x) => x.status)).toEqual(["open", "open", "open", "open", "open", "open"]);
  expect(r.diagnostics).toEqual([]);
});

test("the search tries NaN, -0 and Infinity as values of their own", () => {
  const laws = `import { axiom, eq, implies, law } from "./nocap-ts.ts";
export const notInfinite = law((x: number): boolean => x !== Infinity);
export const oneZero = law((x: number): boolean => implies(x === 0, eq(x, 0)));
export const reflexive = law((x: number): boolean => x === x);
export const finite = axiom((x: number): boolean => x !== Infinity);
`;
  const r = check(project({ "laws.ts": laws, "proofs.ts": "" }));
  expect(r.verdicts.map((x) => x.counterexample)).toEqual([{ x: "Infinity" }, { x: "-0" }, { x: "NaN" }]);
  expect(r.diagnostics.map((d) => d.code)).toEqual(["A0002"]);
});
