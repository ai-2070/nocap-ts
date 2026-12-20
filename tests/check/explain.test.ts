import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";
import { LAWS, project, proofs } from "./files.ts";

const helpFor = (body: string, laws = LAWS): string[] => {
  const r = check(project({ "laws.ts": laws, "proofs.ts": proofs(body) }));
  return r.verdicts[0]!.diagnostics.flatMap((d) => d.help);
};

const MORE = LAWS + `export const addSucc = law((x: Nat, y: Nat): boolean => eq(add(x, { tag: "succ", pred: y }), { tag: "succ", pred: add(x, y) }));
export const addComm = law((x: Nat, y: Nat): boolean => eq(add(x, y), add(y, x)));
`;
const LEMMAS = `export const z = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(laws.addZero(pred), refl) }));
export const s = prove(laws.addSucc, (x, y) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(laws.addSucc(pred, y), refl) }));
`;

test("a bare hole is told what evaluation is waiting on, with the easy case closed", () => {
  expect(helpFor("export const p = prove(laws.addZero, (x) => hole());")).toEqual([
    "verified: evaluation is waiting on `x`: fill this hole with `cases(x, { zero: () => refl, succ: ({ pred }) => hole() })`",
  ]);
});

test("a failing refl is told the inductive step that closes it", () => {
  expect(helpFor("export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));")).toEqual([
    "verified: replace this step with `rewrite(laws.addZero(pred), refl)`",
  ]);
});

test("two-step suggestions are found and use other laws", () => {
  const body = LEMMAS + "export const c = prove(laws.addComm, (x, y) => cases(x, { zero: () => hole(), succ: ({ pred }) => hole() }));";
  const r = check(project({ "laws.ts": MORE, "proofs.ts": proofs(body) }));
  const comm = r.verdicts.find((x) => x.law === "addComm")!;
  expect(comm.diagnostics.map((d) => d.help)).toEqual([
    ["verified: fill this hole with `rewrite(laws.addZero(y), refl)`"],
    ["verified: fill this hole with `rewrite(laws.addComm(pred, y), rewrite(laws.addSucc(y, pred), refl))`"],
  ]);
});

test("every verified suggestion really works when applied as written", () => {
  const start = LEMMAS + "export const c = prove(laws.addComm, (x, y) => hole());";
  let body = start;
  for (let round = 0; round < 6; round++) {
    const r = check(project({ "laws.ts": MORE, "proofs.ts": proofs(body) }));
    const comm = r.verdicts.find((x) => x.law === "addComm")!;
    if (comm.status === "proved") {
      expect(round).toBeGreaterThan(0);
      return;
    }
    const d = comm.diagnostics[0]!;
    const suggestion = /`([^`]*)`$/.exec(d.help.find((h) => h.startsWith("verified"))!)![1]!;
    // Apply the first suggestion to the first hole, exactly as printed.
    body = body.replace("hole()", suggestion);
  }
  throw new Error("following the verified suggestions did not prove the law");
});

test("a rewrite in the wrong direction is told to flip", () => {
  const body = LEMMAS + "export const c = prove(laws.addComm, (x, y) => cases(x, { zero: () => hole(), succ: ({ pred }) => rewriteBack(laws.addSucc(y, pred), hole()) }));";
  const r = check(project({ "laws.ts": MORE, "proofs.ts": proofs(body) }));
  const d = r.verdicts.find((x) => x.law === "addComm")!.diagnostics[0]!;
  expect(d.code).toBe("P0312");
  expect(d.help).toEqual(["verified: the fact applies in the other direction; use `rewrite` here"]);
});

test("a law is not suggested where it cannot be used", () => {
  // `main` is proved with `addZero`, so a proof of `addZero` cannot use it.
  const laws = `${LAWS}export const main = law((x: Nat): boolean => eq(add(x, zero), x));\n`;
  const circle = proofs(`export const z = prove(laws.addZero, (x) => hole());
export const m = prove(laws.main, (x) => rewrite(laws.addZero(x), refl));`);
  // `helper` would do, but the proof file has no name for it.
  const helper = `import { cases, eq, law, prove, refl, rewrite } from "./nocap-ts.ts";
import { add, zero, type Nat } from "./nat.ts";
export const helper = law((x: Nat): boolean => eq(add(x, zero), x));
export const h = prove(helper, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(helper(pred), refl) }));
`;
  const hints = (files: Record<string, string>): string => check(project(files)).verdicts.find((x) => x.law === "addZero")!.diagnostics.flatMap((d) => d.help).join("\n");
  const own = "verified: evaluation is waiting on `x`";
  expect(hints({ "laws.ts": laws, "proofs.ts": circle })).toContain(own);
  expect(hints({ "proofs.ts": proofs("export const z = prove(laws.addZero, (x) => hole());"), "helper.ts": helper })).toContain(own);
  expect(hints({ "proofs.ts": `import { helper } from "./helper.ts";\n${proofs("export const z = prove(laws.addZero, (x) => hole());")}`, "helper.ts": helper })).toContain("rewrite(helper(x), refl)");
});

// Either parameter can shrink, but every inductive use must shrink the same one.
const twoWays = (step: string, zero: string): string => `import { absurd, cases, eq, hole, law, prove, refl, rewrite } from "./nocap-ts.ts";
import type { Nat } from "./nat.ts";
export const left = (a: Nat): boolean => a.tag === "zero" ? true : left(a.pred);
export const t = law((x: Nat, y: Nat): boolean => left(x) || left(y));
export const p = prove(t, (x, y) => cases(eq(x, y), {
  true: (h) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(t(pred, y), refl) }),
  false: (h) => cases(y, { succ: ({ pred }) => ${step}, zero: () => ${zero} }),
}));
`;

test("another error in the proof does not hide that a suggestion shrinks the wrong parameter", () => {
  const help = (source: string): string => check(project({ "laws.ts": source, "proofs.ts": "" })).verdicts[0]!.diagnostics.flatMap((d) => d.help).join("\n");
  const wrong = "rewrite(t(x, pred), refl)";
  expect(check(project({ "laws.ts": twoWays(wrong, "refl"), "proofs.ts": "" })).verdicts[0]!.diagnostics.map((d) => d.code)).toEqual(["P0401"]);
  for (const [step, zero] of [["hole()", "refl"], ["hole()", "absurd"], ["refl", "absurd"]]) expect(help(twoWays(step!, zero!))).not.toContain(wrong);
  // The same error does not stop a suggestion that is right.
  const right = twoWays("absurd", "absurd").replace("rewrite(t(pred, y), refl)", "hole()");
  expect(help(right)).toContain("verified: fill this hole with `rewrite(t(pred, y), refl)`");
});

test("a suggestion says what it needs imported", () => {
  const source = 'import { hole, law, prove } from "./nocap-ts.ts";\nexport const t = law((x: bigint): boolean => x < x + 1n);\nexport const p = prove(t, (x) => hole());\n';
  expect(check(project({ "laws.ts": source, "proofs.ts": "" })).verdicts[0]!.diagnostics[0]!.help).toEqual(["verified: fill this hole with `arith`", "this needs `arith` in the import from nocap-ts"]);
});

test("a law without a proof is told how to start, with a name that is in scope", () => {
  const lemma = `import { law, prove, refl } from "./nocap-ts.ts";\nexport const lemma = law((b: boolean): boolean => b || !b);\n`;
  const r = check(project({ "proofs.ts": proofs(""), "lemma.ts": lemma }));
  expect(r.verdicts.map((x) => x.diagnostics[0]!.help[0])).toEqual([
    "start with: `export const addZeroProof = prove(laws.addZero, (x) => hole());`",
    "start with: `export const lemmaProof = prove(lemma, (b) => hole());`",
  ]);
});

test("nothing is suggested when nothing was verified", () => {
  const laws = LAWS.replace("eq(add(x, zero), x)", "eq(add(x, zero), zero)");
  const help = helpFor("export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => refl }));", laws);
  expect(help.some((h) => h.startsWith("verified"))).toBe(false);
});
