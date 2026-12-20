import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { check } from "../../src/check.ts";
import { disk } from "./files.ts";

const FILES = ["examples/sort/laws.ts", "examples/sort/proofs.ts", "examples/sort/sort.ts", "prelude/list.ts", "lib/nocap-ts.ts"];

test("insertion sort: sortedness and length are proved", () => {
  const r = check(disk(...FILES));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual([
    "insertSorted: proved",
    "sortSorted: proved",
    "insertLength: proved",
    "sortLength: proved",
    "appendLength: proved",
  ]);
  expect(r.ok).toBe(true);
});

test("the proofs do not survive a bug in the code", () => {
  const files = disk(...FILES);
  const sort = readFileSync("examples/sort/sort.ts", "utf8");
  // Flip the comparison: the result is no longer sorted, and the existing proof must not pass.
  const broken = sort.replace("x <= xs[0] ? [x, ...xs] : [xs[0], ...insert(x, xs.slice(1))]", "xs[0] <= x ? [x, ...xs] : [xs[0], ...insert(x, xs.slice(1))]");
  expect(broken).not.toBe(sort);
  const r = check(new Map([...files, ["examples/sort/sort.ts", broken]]));
  const by = Object.fromEntries(r.verdicts.map((x) => [x.law, x]));
  expect(by.insertSorted!.status).toBe("refuted");
  expect(by.insertSorted!.counterexample).toEqual({ x: "0n", xs: "[1n]" });
  expect(by.sortSorted!.status).toBe("refuted");
  // These two laws are still true, but their proofs were written for the old code.
  expect(by.insertLength!.status).toBe("invalid-proof");
  expect(by.sortLength!.status).toBe("open");
  expect(r.ok).toBe(false);
});

test("a hidden comparison is found by the explainer and closed with arith", () => {
  const files = disk(...FILES);
  const proofs = readFileSync("examples/sort/proofs.ts", "utf8");
  const missing = proofs.replace("nil: () => have(head <= x, arith, () => refl),", "nil: () => hole(),");
  expect(missing).not.toBe(proofs);
  const unimported = check(new Map([...files, ["examples/sort/proofs.ts", missing]]));
  expect(unimported.verdicts.find((x) => x.law === "insertSorted")!.diagnostics[0]!.title).toBe("`hole` is not imported");
  const edited = missing.replace("import { arith,", "import { hole, arith,");
  const r = check(new Map([...files, ["examples/sort/proofs.ts", edited]]));
  const d = r.verdicts.find((x) => x.law === "insertSorted")!.diagnostics[0]!;
  expect(d.code).toBe("P0001");
  expect(d.help).toEqual(["verified: fill this hole with `cases(head <= x, { true: (h) => refl, false: (h) => arith })`"]);
});
