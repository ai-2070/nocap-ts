// The regression corpus. Every file in tests/valid must be fully proved, and
// in every file of tests/invalid the law named `target` must never be proved.
// A kernel change that breaks either direction fails here.
import { expect, test } from "bun:test";
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { check } from "../src/check.ts";

const api = readFileSync("lib/nocap-ts.ts", "utf8");
const run = (path: string) => check(new Map([[path, readFileSync(path, "utf8")], ["lib/nocap-ts.ts", api]]));
const files = (dir: string): string[] => [...new Glob(`${dir}/*.ts`).scanSync(".")].sort();

test("valid proofs are accepted", () => {
  const paths = files("tests/valid");
  expect(paths.length).toBeGreaterThanOrEqual(4);
  for (const path of paths) {
    const r = run(path);
    const bad = r.verdicts.filter((x) => x.status !== "proved").map((x) => `${path} ${x.law}: ${x.status}\n${x.diagnostics.map((d) => d.rendered).join("\n")}`);
    expect(bad).toEqual([]);
    expect([path, r.ok, r.diagnostics.map((d) => d.rendered)]).toEqual([path, true, []]);
  }
});

test("invalid proofs are rejected", () => {
  const paths = files("tests/invalid");
  expect(paths.length).toBeGreaterThanOrEqual(12);
  for (const path of paths) {
    const r = run(path);
    const target = r.verdicts.find((x) => x.law === "target");
    expect([path, target !== undefined]).toEqual([path, true]);
    expect([path, target!.status === "proved"]).toEqual([path, false]);
    expect([path, r.ok]).toEqual([path, false]);
    // The kernel must never be caught accepting a false law.
    expect([path, r.diagnostics.some((d) => d.code === "K0900")]).toEqual([path, false]);
  }
});
