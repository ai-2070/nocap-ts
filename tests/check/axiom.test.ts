import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { against, check, renderReport } from "../../src/check.ts";

const api = readFileSync("lib/nocap-ts.ts", "utf8");
const source = readFileSync("tests/valid/axioms.ts", "utf8").replace("../../lib/nocap-ts.ts", "./nocap-ts.ts");
const project = (text = source) => new Map([["a.ts", text], ["nocap-ts.ts", api]]);
const by = (r: ReturnType<typeof check>) => Object.fromEntries(r.verdicts.map((x) => [x.law, x]));

test("a law lists the axioms its proof rests on, directly or through other laws", () => {
  const r = check(project());
  expect(r.ok).toBe(true);
  const v = by(r);
  expect(v.addZeroTwice!.axioms.map((a) => `${a.kind} ${a.name}`)).toEqual(["axiom addZero"]);
  expect(v.thrice!.axioms.map((a) => `${a.kind} ${a.name}`)).toEqual(["axiom addZero"]);
  expect(v.thrice!.dependsOn).toEqual(["addZeroTwice"]);
  expect(v.zeroLeft!.axioms).toEqual([]);
  expect(r.axioms).toEqual([
    { name: "addZero", file: "a.ts", statement: "(x: Nat) => add(x, zero) === x", hash: v.addZeroTwice!.axioms[0]!.hash, status: "assumed", usedBy: ["addZeroTwice", "thrice"] },
  ]);
});

test("the text report shows what is assumed and counts it apart", () => {
  const lines = renderReport(check(project())).split("\n");
  expect(lines[0]).toMatch(/^proved  addZeroTwice  a\.ts  claim [0-9a-f]{16}  assumes addZero$/);
  expect(lines[2]).toMatch(/^proved  zeroLeft      a\.ts  claim [0-9a-f]{16}$/);
  expect(lines[3]).toBe("axiom  addZero  a.ts  used by addZeroTwice, thrice");
  expect(lines.at(-1)).toStartWith("ok: 3 proved, 2 of them under assumptions; 1 file read (calculus");
});

test("--allow-opaque does not let an axiom through, also by its name", () => {
  const r = check(project(), { denyAxioms: true, allowOpaque: ["addZero"] });
  expect(r.ok).toBe(false);
  expect(by(r).addZeroTwice!.diagnostics[0]!.code).toBe("A0001");
  expect(r.diagnostics.map((d) => d.code)).toContain("A0005");
});

test("--deny-axioms makes any use of an axiom an error", () => {
  const r = check(project(), { denyAxioms: true });
  expect(r.ok).toBe(false);
  const v = by(r);
  expect(v.addZeroTwice!.status).toBe("invalid-proof");
  expect(v.addZeroTwice!.diagnostics[0]!.code).toBe("A0001");
  expect(v.addZeroTwice!.diagnostics[0]!.title).toBe("the proof of `addZeroTwice` uses the axiom `addZero`, and this run allows none");
  // A law that rests on it through another law is not proved either.
  expect(v.thrice!.status).not.toBe("proved");
  expect(v.zeroLeft!.status).toBe("proved");
});

test("the same law proved with and without an axiom is two different claims", () => {
  const proved = source.replace("export const addZero = axiom(", "export const addZero = law(") +
    "export const addZeroProof = prove(addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(addZero(pred), refl) }));\n";
  const withAxiom = by(check(project()));
  const without = check(project(proved));
  expect(without.ok).toBe(true);
  expect(by(without).addZeroTwice!.axioms).toEqual([]);
  expect(by(without).addZeroTwice!.claim).not.toBe(withAxiom.addZeroTwice!.claim);
  expect(by(without).zeroLeft!.claim).toBe(withAxiom.zeroLeft!.claim);
  // A law that was proved outright and now needs an axiom no longer matches the saved report.
  const drift = against(check(project()), JSON.stringify(without));
  expect(drift.ok).toBe(false);
  expect(drift.diagnostics.map((d) => d.title)).toContain("`addZeroTwice` is proved, but it is no longer the claim that was saved");
});

test("a false axiom is refuted, and nothing that rests on it is proved", () => {
  const text = readFileSync("tests/invalid/false-axiom.ts", "utf8").replace("../../lib/nocap-ts.ts", "./nocap-ts.ts");
  const r = check(project(text));
  expect(r.ok).toBe(false);
  expect(r.axioms[0]!.status).toBe("refuted");
  const d = r.diagnostics.find((x) => x.code === "A0002")!;
  expect(d.title).toBe("axiom `collapse` is false");
  expect(d.notes).toEqual([{ label: "statement", text: "(x: Nat) => x === zero" }, { label: "x", text: "succ(zero)" }]);
  expect(by(r).target!.status).not.toBe("proved");
});

test("an axiom cannot be given a proof, and must be in the subset", () => {
  const proved = source + "export const bogus = prove(addZero, (x) => refl);\n";
  expect(check(project(proved)).diagnostics.map((d) => d.code)).toEqual(["L0122"]);
  const outside = source.replace("eq(add(x, zero), x));\n\n// Rests on the axiom directly.", "Date.now() > 0);\n\n// Rests on the axiom directly.");
  const r = check(project(outside));
  expect(r.axioms[0]!.status).toBe("unsupported");
  expect(r.diagnostics.map((d) => d.code)).toEqual(["S0111"]);
  expect(by(r).addZeroTwice!.status).not.toBe("proved");
});
