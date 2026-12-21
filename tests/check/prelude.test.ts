// Laws in the prelude are proved there once, and a proof elsewhere can cite them.
import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { check } from "../../src/check.ts";

const read = (path: string): readonly [string, string] => [path, readFileSync(path, "utf8")];

test("the laws about filter are proved, and a proof can cite them instead of doing the induction", () => {
  const r = check(new Map([read("tests/prelude/uses-filter.ts"), read("prelude/filter.ts"), read("lib/nocap-ts.ts")]));
  expect(r.verdicts.map((v) => [v.law, v.status])).toEqual([
    ["onlyAllowed", "proved"],
    ["nothingAdded", "proved"],
    ["allowedKept", "proved"],
    ["filteredPassed", "proved"],
    ["passedKept", "proved"],
    ["filteredFrom", "proved"],
  ]);
  expect(r.ok).toBe(true);
});
