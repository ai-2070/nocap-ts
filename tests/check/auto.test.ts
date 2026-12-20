// `auto` finds a tree of cases, and the kernel checks it like any other proof.
import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { LAWS, project, proofs } from "./files.ts";

const HEAD = `import { absurd, arith, auto, cases, eq, hole, implies, law, prove, refl, rewrite } from "./nocap-ts.ts";\n`;
const run = (source: string) => check(project({ "m.ts": HEAD + source, "laws.ts": LAWS, "proofs.ts": proofs("") })).verdicts.filter((v) => v.file === "m.ts");

test("auto closes a goal that only needs its cases, and says where it ends when it does not", () => {
  const [max, wrong, odd] = run(`
export const max = (a: bigint, b: bigint): bigint => (a > b ? a : b);
export const bigger = law((a: bigint, b: bigint): boolean => max(a, b) >= a && max(a, b) >= b);
export const p = prove(bigger, () => auto);
export const same = law((n: number, b: boolean): boolean => b || n + 1 - 1 < n + 1);
export const q = prove(same, () => auto);
export const double = (n: bigint): bigint => n <= 0n ? 0n : 2n + double(n - 1n);
export const grows = law((n: bigint): boolean => double(n) >= 0n);
export const r = prove(grows, (n) => auto);
`);
  expect(max!.status).toBe("proved");
  expect(wrong!.status).toBe("refuted");
  // True, but only by induction, which `auto` does not do.
  expect(odd!.status).toBe("open");
  expect(odd!.diagnostics.map((d) => d.code)).toEqual(["P0801"]);
  expect(odd!.diagnostics[0]!.notes.some((n) => n.label === "goal")).toBe(true);
});

test("auto uses no laws, so a proof that needs one stays open", () => {
  const r = check(project({ "laws.ts": LAWS, "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => auto);").replace("absurd", "absurd, auto") }));
  expect(r.verdicts[0]!.status).toBe("open");
  expect(r.verdicts[0]!.dependsOn).toEqual([]);
});

test("auto is not a function, and has to be imported", () => {
  const codes = (source: string): string[] => run(source).flatMap((v) => v.diagnostics.map((d) => d.code));
  expect(codes("export const t = law((b: boolean): boolean => b || !b);\nexport const p = prove(t, (b) => auto());\n")).toEqual(["L0303"]);
  const bare = check(project({ "m.ts": `import { law, prove } from "./nocap-ts.ts";\nexport const t = law((b: boolean): boolean => b || !b);\nexport const p = prove(t, (b) => auto);\n`, "laws.ts": LAWS, "proofs.ts": proofs("") }));
  expect(bare.verdicts.find((v) => v.file === "m.ts")!.diagnostics.map((d) => d.code)).toEqual(["L0304"]);
});

test("a hole next to an auto is still a hole", () => {
  const [v] = run("export const t = law((a: boolean, b: boolean): boolean => a || !a || b);\nexport const p = prove(t, (a, b) => cases(a, { true: () => auto, false: () => hole() }));\n");
  expect([v!.status, v!.diagnostics.map((d) => d.code)]).toEqual(["open", ["P0001"]]);
});

test("where one split is not enough, auto is suggested instead of a long list of cases", () => {
  const [v] = run("export const t = law((a: boolean, b: boolean): boolean => (a ? (b ? 1n : 2n) : b ? 3n : 4n) >= 1n);\nexport const p = prove(t, (a, b) => hole());\n");
  expect(v!.diagnostics[0]!.help).toEqual(["verified: fill this hole with `auto`"]);
});

test("a law that is not proved is not suggested, however well it fits", () => {
  const laws = `${LAWS}export const anything = law((x: Nat): boolean => eq(add(x, zero), zero));\n`;
  const r = check(project({ "laws.ts": laws, "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => hole());") }));
  expect(r.verdicts[0]!.diagnostics.flatMap((d) => d.help).join("\n")).not.toContain("anything");
});

test("a false law over a record with many fields is refuted by looking only at what decides", () => {
  const [v] = run(`
export type Big = { readonly a: string; readonly b: string; readonly c: string; readonly d: bigint; readonly e: bigint; readonly f: boolean; readonly g: string | null; readonly mode: "x" | "y" | "z"; readonly h: string; readonly on: boolean };
export const f = (trim: (s: string) => string, r: Big): boolean => r.mode !== "z" || trim(r.h) === "" || r.on || r.d < 2n || r.g !== null;
export const t = law((trim: (s: string) => string, r: Big): boolean => f(trim, r));
`);
  expect(v!.status).toBe("refuted");
  expect(v!.counterexample!["r"]).toContain('mode: "z"');
});
