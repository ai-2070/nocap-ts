// Input that is too large to check is reported, quickly. It never takes the
// whole run down.
import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { project } from "./files.ts";

const run = (source: string) => {
  const laws = `import { cases, eq, law, prove, refl } from "./nocap-ts.ts";
export const fine = law((b: boolean): boolean => b || !b);
export const fineP = prove(fine, (b) => cases(b, { true: () => refl, false: () => refl }));
${source}`;
  const r = check(project({ "laws.ts": laws, "proofs.ts": "" }));
  expect(r.ok).toBe(false);
  expect(r.verdicts.find((x) => x.law === "fine")!.status).toBe("proved");
  return r;
};
const codes = (source: string): string[] => run(source).verdicts.find((x) => x.law === "target")!.diagnostics.map((d) => d.code);
const deep = (n: number): string => "(".repeat(n) + "1n" + ")".repeat(n);

test("recursion deeper than the stack ends in a diagnostic", () => {
  const source = `export const count = (n: bigint): bigint => n <= 0n ? 0n : 1n + count(n - 1n);
export const target = law((): boolean => count(1000000n) === 1000000n);
export const p = prove(target, () => refl);`;
  expect(codes(source)).toEqual(["P0900"]);
});

test("values that double in size at each step end in a diagnostic", () => {
  const number = `export const sq = (n: bigint, x: bigint): bigint => n <= 0n ? x : sq(n - 1n, x * x);
export const target = law((): boolean => 0n < sq(60n, 3n));
export const p = prove(target, () => refl);`;
  const text = `import { concat } from "./nocap-ts.ts";
export const dbl = (n: bigint, s: string): string => n <= 0n ? s : dbl(n - 1n, concat(s, s));
export const target = law((): boolean => dbl(60n, "ab") !== "");
export const p = prove(target, () => refl);`;
  // Each name is used twice, so the value is small to build and huge to compare.
  const tree = `export type Tree = { readonly tag: "leaf" } | { readonly tag: "node"; readonly l: Tree; readonly r: Tree };
export const grow = (n: bigint, t: Tree): Tree => n <= 0n ? t : grow(n - 1n, { tag: "node", l: t, r: t });
export const target = law((): boolean => eq(grow(40n, { tag: "leaf" }), grow(40n, { tag: "leaf" })));
export const p = prove(target, () => refl);`;
  const consts = `export type Tree = { readonly tag: "leaf" } | { readonly tag: "node"; readonly l: Tree; readonly r: Tree };
export const same = (a0: Tree): boolean => { ${Array.from({ length: 40 }, (_, i) => `const a${i + 1}: Tree = { tag: "node", l: a${i}, r: a${i} };`).join(" ")} return eq(a40, a40); };
export const target = law((t: Tree): boolean => same(t));
export const p = prove(target, (t) => refl);`;
  expect([number, text, tree, consts].map(codes)).toEqual([["P0900"], ["P0900"], ["P0900"], ["P0900"]]);
});

test("source nested too deeply is refused, declaration by declaration", () => {
  const list = (n: number): string => `[${Array.from({ length: n }, () => "1n").join(", ")}]`;
  const about = (value: string, type: string): string => `export const big: ${type} = ${value};
export const same = (x: ${type}): boolean => eq(x, x);
export const target = law((): boolean => same(big));
export const p = prove(target, () => refl);`;
  expect(codes(about(list(20_000), "readonly bigint[]"))).toContain("S0003");
  expect(codes(about(Array.from({ length: 6000 }, () => "1n").join(" + "), "bigint"))).toContain("S0003");
  expect(codes(about(deep(50_000), "bigint"))).toContain("S0003");
  expect(codes(`export const target = law((): boolean => ${deep(50_000)} === 1n);`)).toContain("S0003");
  // Large, but within the limit.
  const r = check(project({ "laws.ts": `import { eq, law, prove, refl } from "./nocap-ts.ts";\n${about(list(1500), "readonly bigint[]")}`, "proofs.ts": "" }));
  expect(r.verdicts.map((x) => x.status)).toEqual(["proved"]);
});
