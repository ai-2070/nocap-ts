// What earlier runs searched may save time. It must never change a report, and
// wrong keys must never make a law proved.
import { expect, test } from "bun:test";
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { dirname, relative, resolve } from "node:path";
import { SEARCH_ID } from "../../src/calculus-id.ts";
import { check, checkKnowing } from "../../src/check.ts";
import { parseSearched, remembered, renderSearched } from "../../src/searched.ts";
import { calculusIdOf, searchFiles } from "../../scripts/calculus-files.ts";

const api = readFileSync("lib/nocap-ts.ts", "utf8");
/** Claims that everything was searched, as a spoiled cache would. */
const ALL = { has: () => true } as unknown as ReadonlySet<string>;
const NONE: ReadonlySet<string> = new Set();

const load = (entries: readonly string[]): Map<string, string> => {
  const files = new Map<string, string>();
  const queue = [...entries];
  while (queue.length) {
    const path = queue.shift()!;
    if (files.has(path)) continue;
    files.set(path, readFileSync(path, "utf8"));
    for (const [, spec] of files.get(path)!.matchAll(/from "(\.[^"]+\.ts)"/g)) queue.push(relative(".", resolve(dirname(path), spec!)));
  }
  return files;
};
const scan = (glob: string): string[] => [...new Glob(glob).scanSync(".")].sort();
const keysOf = (files: ReadonlyMap<string, string>): ReadonlySet<string> => checkKnowing(files, NONE).searched;

// Three full checks of every file here: slower on CI runners than the default 5 s allows.
test("the report is the same whatever was searched before", () => {
  const sets = [...scan("tests/{valid,invalid}/*.ts").map((p) => [p]), ...["nat", "number", "retry", "review", "sort"].map((d) => scan(`examples/${d}/{laws,proofs}.ts`))];
  expect(sets.length).toBeGreaterThan(20);
  let hits = 0;
  for (const entries of sets) {
    const files = load(entries);
    const first = checkKnowing(files, NONE);
    const second = checkKnowing(files, first.searched);
    expect([entries, JSON.stringify(second.report)]).toEqual([entries, JSON.stringify(first.report)]);
    expect(JSON.stringify(first.report)).toBe(JSON.stringify(check(files)));
    expect([...second.searched]).toEqual([...first.searched]);
    hits += first.searched.size;
  }
  expect(hits).toBeGreaterThan(50);
}, 30_000);

test("keys that claim too much never make a law proved", () => {
  for (const path of scan("tests/invalid/*.ts")) {
    const r = checkKnowing(load([path]), ALL).report;
    expect([path, r.verdicts.find((v) => v.law === "target")!.status === "proved", r.ok]).toEqual([path, false, false]);
  }
  const bad = `import { law, prove, refl, hole } from "./nocap-ts.ts";\nexport const t = law((n: bigint): boolean => n <= 2n);\nexport const p = prove(t, (n) => hole());\n`;
  const files = new Map([["m.ts", bad], ["nocap-ts.ts", api]]);
  expect(check(files).verdicts[0]!.status).toBe("refuted");
  expect(checkKnowing(files, ALL).report.verdicts[0]!.status).toBe("open");
});

test("axioms, and what rests on them, are searched every time", () => {
  const files = new Map([
    ["m.ts", `import { absurd, axiom, law, prove, refl, rewrite } from "./nocap-ts.ts";
export const small = axiom((n: bigint): boolean => n <= 2n);
export const t = law((n: bigint): boolean => (n <= 2n) === true);
export const p = prove(t, (n) => rewrite(small(n), refl));
`],
    ["nocap-ts.ts", api],
  ]);
  const fresh = checkKnowing(files, NONE);
  expect(fresh.report.axioms[0]!.status).toBe("refuted");
  expect(fresh.searched.size).toBe(0);
  expect(JSON.stringify(checkKnowing(files, ALL).report)).toBe(JSON.stringify(fresh.report));
});

const LAWS = `import { hole, law, prove, refl } from "./nocap-ts.ts";
import { cap, other } from "./code.ts";
export const capped = law((n: bigint): boolean => cap(n) <= 500n);
export const cappedProof = prove(capped, (n) => hole());
export const same = law((n: bigint): boolean => other(n) === n);
export const sameProof = prove(same, (n) => refl);
`;
const CODE = `const LIMIT: bigint = 500n;
export const cap = (n: bigint): bigint => (n > LIMIT ? LIMIT : n);
export const other = (n: bigint): bigint => n;
`;
const project = (code: string, laws = LAWS): Map<string, string> => new Map([["laws.ts", laws], ["code.ts", code], ["nocap-ts.ts", api]]);

test("a change in another file is searched again, for the laws that it reaches", () => {
  const before = keysOf(project(CODE));
  expect(before.size).toBe(2);
  const broken = project(CODE.replace("= 500n", "= 501n"));
  const r = checkKnowing(broken, before);
  expect(r.report.verdicts.map((v) => [v.law, v.status])).toEqual([["capped", "refuted"], ["same", "proved"]]);
  expect(JSON.stringify(r.report)).toBe(JSON.stringify(check(broken)));
  // Only the law that does not use it has its old key. One that is false gives none.
  expect([...r.searched].map((key) => before.has(key))).toEqual([true]);
  // Comments, layout and names decide nothing.
  const renamed = project(`// new\n${CODE.replaceAll("LIMIT", "MOST").replace("(n: bigint): bigint => (n > MOST ? MOST : n)", "(k: bigint): bigint =>\n  k > MOST ? MOST : k")}`);
  expect([...keysOf(renamed)]).toEqual([...before]);
});

test("the key sees the order in which literals are tried, the calculus and the search", async () => {
  const law = (fields: string): Map<string, string> =>
    new Map([["m.ts", `import { eq, law, prove, refl } from "./nocap-ts.ts";\nexport type P = { readonly a: bigint; readonly b: bigint };\nexport const f = (p: P): P => p;\nexport const t = law((): boolean => eq(f(${fields}), { a: 70n, b: 90n }));\nexport const p = prove(t, () => refl);\n`], ["nocap-ts.ts", api]]);
  const [one, two] = [checkKnowing(law("{ a: 70n, b: 90n }"), NONE), checkKnowing(law("{ b: 90n, a: 70n }"), NONE)];
  expect(one.report.verdicts[0]!.claim).toBe(two.report.verdicts[0]!.claim!);
  expect([...one.searched]).not.toEqual([...two.searched]);
  expect([...checkKnowing(law("{ a: 70n, b: 90n }"), NONE, { calculusId: "other" }).searched]).not.toEqual([...one.searched]);
  expect(calculusIdOf(await searchFiles())).toBe(SEARCH_ID);
});

test("a law outside the focus is not counted as searched", () => {
  expect(checkKnowing(project(CODE), NONE, { focus: "laws.ts:same" }).searched.size).toBe(1);
});

test("what was used last is kept longest", () => {
  const set = (...keys: string[]): ReadonlySet<string> => new Set(keys);
  expect([...remembered(set("a", "b", "c"), set("a", "d"), 3)]).toEqual(["c", "a", "d"]);
  expect([...remembered(set(), set("a"))]).toEqual(["a"]);
});

test("only whole keys are taken from a file", () => {
  const keys: ReadonlySet<string> = new Set(["a".repeat(64), "0".repeat(64)]);
  expect([...parseSearched(renderSearched(keys))]).toEqual([...keys]);
  expect(parseSearched(null).size).toBe(0);
  expect(parseSearched(`other\n${"a".repeat(64)}\n`).size).toBe(0);
  expect([...parseSearched(`${renderSearched(keys)}${"b".repeat(40)}`)]).toEqual([...keys]);
});
