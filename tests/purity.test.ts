// The verifier is pure outside its command line: this runs the purity scan
// over the project's own source.
import { expect, test } from "bun:test";
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { effectsIn } from "../src/syntax/purity.ts";

const scan = (path: string) => effectsIn(path, readFileSync(path, "utf8")).map((d) => `${path}: ${d.title}`);

// The only places where something happens: the command line, the shell loop, and the interpreters.
const IMPURE = (path: string): boolean => path === "src/main.ts" || path === "lib/shell.ts" || path.endsWith(".run.ts");

test("nothing but the command line, the shell and the interpreters touches files, time, the process or the network", () => {
  const paths = [...new Glob("{src,lib,prelude,effects}/**/*.ts").scanSync(".")].filter((p) => !IMPURE(p)).sort();
  expect(paths.length).toBeGreaterThan(25);
  expect(paths).toContain("effects/http.ts");
  expect(paths).toContain("effects/log.ts");
  expect(paths.flatMap(scan)).toEqual([]);
});

test("the interpreters and the shell are where the effects are", () => {
  expect(scan("effects/log.run.ts").length).toBeGreaterThan(0);
  expect(scan("lib/shell.ts").length).toBeGreaterThan(0);
  // No interpreter in this repository reaches the network.
  const all = [...new Glob("{src,lib,prelude,effects}/**/*.ts").scanSync(".")].flatMap(scan);
  expect(all.filter((line) => line.includes("`fetch`"))).toEqual([]);
});

test("the scan does find effects where they are", () => {
  expect(scan("src/main.ts").length).toBeGreaterThan(3);
  expect(effectsIn("x.ts", 'import { readFileSync } from "node:fs";\nconst t = Date.now() + Math.random();\nconst p = { process: 1 }; p.process;').map((d) => d.title)).toEqual([
    "the module `node:fs` has effects",
    "`Date` has effects",
    "`Math.random` has effects",
  ]);
  for (const source of [
    "const s = `${Date.now()}`;", 'const r = Math["random"]();', "const { random } = Math;", 'import fs from "fs";', 'import "node:fs";', 'export * from "node:fs";',
    'eval("1");', 'new Function("return 1");', "const u = import.meta.url;", "new Intl.NumberFormat();", "(1).toLocaleString();", 'const m = import("./x.ts");',
  ])
    expect([source, effectsIn("x.ts", source).length]).toEqual([source, 1]);
  expect(effectsIn("x.ts", 'import { a } from "./a.ts";\nconst b = Math.floor(a.random);\nconst from = "fs";')).toEqual([]);
});
