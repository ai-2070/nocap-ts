import { expect, test } from "bun:test";
import { against, check } from "../../src/check.ts";
import { LAWS, NAT, project, proofs } from "./files.ts";

const saved = JSON.stringify(check(project()));

test("an unchanged project matches its saved report", () => {
  const r = against(check(project()), saved);
  expect(r.ok).toBe(true);
  expect(r.diagnostics).toEqual([]);
});

test("reformatting matches; a law that stops being proved does not", () => {
  expect(against(check(project({ "laws.ts": LAWS.replace("eq(add(x, zero), x)", "eq(add(x,zero),x)") })), saved).ok).toBe(true);
  const r = against(check(project({ "proofs.ts": proofs("") })), saved);
  expect(r.ok).toBe(false);
  expect(r.diagnostics.map((d) => `${d.code}: ${d.title}`)).toEqual(["K0002: `addZero` was proved in the saved report and is open now"]);
});

test("a statement that changes under the same name is not the saved claim", () => {
  const laws = LAWS.replace("eq(add(x, zero), x)", "eq(add(zero, x), x)");
  const r = against(check(project({ "laws.ts": laws, "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => refl);") })), saved);
  expect(r.verdicts[0]!.status).toBe("proved");
  expect(r.ok).toBe(false);
  expect(r.diagnostics.map((d) => d.code)).toEqual(["K0002"]);
  expect(r.diagnostics[0]!.title).toBe("`addZero` is proved, but it is no longer the claim that was saved");
});

test("a report made under another calculus is refused", () => {
  const old = JSON.stringify(check(project(), { calculusId: "an-older-calculus" }));
  const r = against(check(project()), old);
  expect(r.ok).toBe(false);
  expect(r.diagnostics.map((d) => d.code)).toEqual(["K0001"]);
  expect(against(check(project()), "not json").diagnostics.map((d) => d.code)).toEqual(["K0003"]);
  expect(against(check(project()), saved.replace(/"claim":"[^"]*"/, '"claim":{"toString":null}')).diagnostics.map((d) => d.code)).toEqual(["K0003"]);
  expect(NAT.length).toBeGreaterThan(0);
});
