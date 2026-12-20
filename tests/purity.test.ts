// The verifier is pure outside its command line: this runs the purity scan
// over the project's own source.
import { expect, test } from "bun:test";
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { effectsIn } from "../src/syntax/purity.ts";

const scan = (path: string) => effectsIn(path, readFileSync(path, "utf8")).map((d) => `${path}: ${d.title}`);

test("no module but the command line touches files, time, the process or the network", () => {
  const paths = [...new Glob("{src,lib,prelude}/**/*.ts").scanSync(".")].filter((p) => p !== "src/main.ts").sort();
  expect(paths.length).toBeGreaterThan(20);
  expect(paths.flatMap(scan)).toEqual([]);
});

test("the scan does find effects where they are", () => {
  expect(scan("src/main.ts").length).toBeGreaterThan(3);
  expect(effectsIn("x.ts", 'import { readFileSync } from "node:fs";\nconst t = Date.now() + Math.random();\nconst p = { process: 1 }; p.process;').map((d) => d.title)).toEqual([
    "the module `node:fs` has effects",
    "`Date` has effects",
    "`Math.random` has effects",
  ]);
});
