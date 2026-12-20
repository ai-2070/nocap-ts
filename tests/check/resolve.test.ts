// The verifier has to read the file that Bun runs. Each project here has two
// files that an import could mean, and the law holds only for the wrong one.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { mkdir, rm, symlink } from "node:fs/promises";
import { dirname, resolve } from "node:path";
import { check } from "../../src/check.ts";

const main = resolve("src/main.ts");
const root = resolve(`dist/resolve-${process.pid}`);

const law = (spec: string): string => `import { law, prove, refl } from "nocap-ts";
import { one } from "${spec}";
export const target = law((x: bigint): boolean => one === 1n);
export const p = prove(target, (x) => refl);
`;
const RIGHT = "export const one: bigint = 2n;\n";
const WRONG = "export const one: bigint = 1n;\n";

const projects: Record<string, { readonly files: Record<string, string>; readonly entry?: string }> = {
  "a folder named with a slash": { files: { "laws.ts": law("./x/"), "x.ts": WRONG, "x/index.ts": RIGHT } },
  "the folder itself": { files: { "sub/laws.ts": law("."), "sub.ts": WRONG, "sub/index.ts": RIGHT }, entry: "sub/laws.ts" },
  "a .tsx file": { files: { "laws.ts": law("./x"), "x.ts": WRONG, "x.tsx": RIGHT } },
  "a .js file next to a folder": { files: { "laws.ts": law("./x"), "x.js": "export const one = 2n;\n", "x/index.ts": WRONG } },
  "the main file of a folder": { files: { "laws.ts": law("./x"), "x/package.json": '{ "main": "./lib.ts" }', "x/lib.ts": RIGHT, "x/index.ts": WRONG } },
  "an entry with a double slash": { files: { "sub/laws.ts": law("../x.ts"), "x.ts": RIGHT, "sub/x.ts": WRONG }, entry: "sub//laws.ts" },
  "an entry with a dot": { files: { "sub/laws.ts": law("../x.ts"), "x.ts": RIGHT, "sub/x.ts": WRONG }, entry: "sub/./laws.ts" },
  "an entry that is a link": { files: { "real/laws.ts": law("./x.ts"), "real/x.ts": RIGHT, "x.ts": WRONG }, entry: "link.ts" },
};
const folder = (name: string): string => resolve(root, name.replaceAll(" ", "-"));

beforeAll(async () => {
  for (const [name, { files }] of Object.entries(projects))
    for (const [path, text] of Object.entries(files)) {
      await mkdir(dirname(resolve(folder(name), path)), { recursive: true });
      await Bun.write(resolve(folder(name), path), text);
    }
  await symlink("real/laws.ts", resolve(folder("an entry that is a link"), "link.ts"));
});
afterAll(async () => {
  await rm(root, { recursive: true, force: true });
});

const run = async (cwd: string, ...args: string[]) => {
  const p = Bun.spawn(["bun", main, "check", ...args], { cwd, stdout: "pipe", stderr: "pipe" });
  const [out, code] = await Promise.all([new Response(p.stdout).text(), p.exited]);
  return { report: JSON.parse(out), code };
};

for (const [name, { entry }] of Object.entries(projects))
  test(`an import leads where Bun goes: ${name}`, async () => {
    const r = await run(folder(name), entry ?? "laws.ts");
    expect(r.report.verdicts.map((x: { status: string }) => x.status)).not.toContain("proved");
    expect(r.code).toBe(1);
  });

test("one file given in two ways is one file", async () => {
  const cwd = resolve(".");
  const r = await run(cwd, resolve("examples/nat/laws.ts"), "examples/../examples/nat/proofs.ts");
  expect(r.code).toBe(0);
  expect(r.report.verdicts.map((x: { file: string }) => x.file)).toContain("examples/nat/laws.ts");
});

test("a file called nocap-ts.ts is only the real one when it has its text", async () => {
  const api = await Bun.file("lib/nocap-ts.ts").text();
  const fake = "export const implies = (a: boolean, b: boolean): boolean => a && b;\n";
  const laws = `import { law, prove, refl } from "nocap-ts";
import { implies } from "./util/nocap-ts.ts";
export const target = law((x: bigint): boolean => implies(false, false));
export const p = prove(target, (x) => refl);
`;
  const status = (files: Record<string, string>): string[] => check(new Map(Object.entries(files))).verdicts.map((x) => x.status);
  expect(status({ "laws.ts": laws, "util/nocap-ts.ts": fake })).toEqual(["refuted"]);
  expect(status({ "laws.ts": laws, "util/nocap-ts.ts": api })).toEqual(["proved"]);
  expect(status({ "laws.ts": laws, "util/nocap-ts.ts": api.replaceAll("\n", "\r\n") })).toEqual(["proved"]);
  // Laws made with some other `law` are not read, and that is said.
  const other = check(new Map([["laws.ts", laws.replace('"nocap-ts"', '"./util/nocap-ts.ts"')], ["util/nocap-ts.ts", fake]]));
  expect(other.ok).toBe(false);
  expect(other.diagnostics.map((d) => d.code)).toContain("L0113");
});
