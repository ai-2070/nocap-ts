import { afterAll, expect, test } from "bun:test";
import { mkdir, rm } from "node:fs/promises";
import { resolve } from "node:path";
import { check } from "../../src/check.ts";
import { fix, withImports, type Fixed } from "../../src/fix.ts";

const CODE = `export type Role = "admin" | "member" | "viewer";
export const can = (role: Role, action: "read" | "write"): boolean => role === "viewer" ? action === "read" : true;
export const max = (a: bigint, b: bigint): bigint => (a > b ? a : b);
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });
`;
const LAWS = `import { eq, implies, law } from "nocap-ts";
import { add, can, max, type Nat, type Role } from "./code.ts";
export const writersRead = law((role: Role): boolean => implies(can(role, "write"), can(role, "read")));
export const maxBigger = law((a: bigint, b: bigint): boolean => max(a, b) >= a && max(a, b) >= b);
export const addZero = law((x: Nat): boolean => eq(add(x, { tag: "zero" }), x));
export const addComm = law((x: Nat, y: Nat): boolean => eq(add(x, y), add(y, x)));
export const wrong = law((role: Role): boolean => can(role, "write"));
`;
const PROOFS = `import { prove } from "nocap-ts";\nimport * as laws from "./laws.ts";\n`;
const project = (proofs: string, laws = LAWS): Map<string, string> => new Map([["code.ts", CODE], ["laws.ts", laws], ["proofs.ts", proofs]]);
const run = (files: Map<string, string>, mayEdit = (_: string): boolean => true): Fixed => fix(files, mayEdit, (now, focus) => check(now, focus === undefined ? {} : { focus }));
const proved = (files: ReadonlyMap<string, string>): string[] => check(files).verdicts.filter((v) => v.status === "proved").map((v) => v.law);

test("--fix writes whole proofs, only for laws that end up proved, and changes no law", () => {
  const files = project(PROOFS);
  const done = run(files);
  expect(done.laws.map((l) => l.law)).toEqual(["writersRead", "maxBigger", "addZero"]);
  expect([...done.files.keys()]).toEqual(["proofs.ts"]);
  const text = done.files.get("proofs.ts")!;
  // Nothing half done is left, and no import that nothing uses.
  expect(text).not.toContain("hole");
  expect(text).not.toContain("addComm");
  expect(text).not.toContain("wrong");
  expect(proved(new Map([...files, ...done.files]))).toEqual(["writersRead", "maxBigger", "addZero"]);
  // A second run finds nothing more to do.
  expect(run(new Map([...files, ...done.files])).files.size).toBe(0);
});

test("--fix replaces a step that fails, and leaves the rest of the file as it is", () => {
  const head = `import {\n  hole, // not yet\n  prove,\n  refl,\n} from "nocap-ts";\nimport { addZero, maxBigger } from "./laws.ts";\n// keep me\n`;
  const done = run(project(`${head}export const a = prove(maxBigger, (a, b) => refl);\nexport const b = prove(addZero, (x) => hole());\n`));
  const text = done.files.get("proofs.ts")!;
  expect(done.laws.map((l) => l.law)).toEqual(["maxBigger", "addZero"]);
  expect(text).toContain("// keep me\nexport const a = prove(maxBigger, (a, b) => cases(");
  expect(text).toContain("hole, // not yet\n");
  expect(text).not.toContain("\r");
});

test("--fix keeps line ends, and skips files that it may not write", () => {
  const text = run(project(PROOFS.replaceAll("\n", "\r\n"))).files.get("proofs.ts")!;
  expect(text.replaceAll("\r\n", "")).not.toContain("\n");
  expect(run(project(PROOFS), (file) => file !== "proofs.ts")).toEqual({ files: new Map(), laws: [] });
});

test("a fix that would break the proof of another law is not made", () => {
  // `cases` is a function of this file, so importing the name would break it.
  const proofs = `import { prove, refl } from "nocap-ts";\nimport { maxBigger, ok } from "./laws.ts";\nexport const cases = (x: bigint): bigint => x;\nexport const a = prove(ok, (x) => refl);\nexport const b = prove(maxBigger, (a, b) => refl);\n`;
  const laws = `${LAWS}export const ok = law((x: bigint): boolean => x === x);\n`;
  const files = project(proofs, laws);
  expect(proved(files)).toEqual(["ok"]);
  const done = run(files);
  expect(proved(new Map([...files, ...done.files]))).toContain("ok");
  expect(done.files.get("proofs.ts") ?? proofs).toContain("export const cases = (x: bigint): bigint => x;");
});

test("names are added to the import that is there, or to a new one", () => {
  const add = (text: string): string => withImports("p.ts", text, ["cases", "refl"]);
  expect(add('import { prove } from "nocap-ts";\n')).toBe('import { prove, cases, refl } from "nocap-ts";\n');
  expect(add('import { prove, } from "nocap-ts";\n')).toBe('import { prove, cases, refl } from "nocap-ts";\n');
  expect(add('import {\n  law,\n  prove,\n} from "../lib/nocap-ts.ts";\n')).toBe('import {\n  law,\n  prove, cases, refl\n} from "../lib/nocap-ts.ts";\n');
  expect(add('import * as n from "nocap-ts";\n')).toBe('import { cases, refl } from "nocap-ts";\nimport * as n from "nocap-ts";\n');
  expect(add('import { type Proof, prove /* } */ } from "nocap-ts";\n')).toStartWith("import { cases, refl, type Proof");
});

const folder = resolve(`dist/fix-${process.pid}`);
afterAll(async () => {
  await rm(folder, { recursive: true, force: true });
});

test("nocap-ts check --fix writes the file", async () => {
  await mkdir(folder, { recursive: true });
  const cli = async (...args: string[]): Promise<{ code: number; out: string; err: string }> => {
    const p = Bun.spawn(["bun", resolve("src/main.ts"), "check", ...args], { cwd: folder, stdout: "pipe", stderr: "pipe" });
    const [out, err] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text()]);
    return { code: await p.exited, out, err };
  };
  const path = resolve(folder, "proofs.ts");
  for (const [name, text] of project(`\ufeff${PROOFS}`)) await Bun.write(resolve(folder, name), text);
  const first = await cli("--fix", "--text");
  expect(first.err).toBe("proved writersRead, maxBigger, addZero; wrote proofs.ts\n\n");
  expect(first.out).toContain("proved   maxBigger");
  const bytes = new Uint8Array(await Bun.file(path).arrayBuffer());
  expect([...bytes.slice(0, 4)]).toEqual([0xef, 0xbb, 0xbf, "i".charCodeAt(0)]);
  expect(await Bun.file(resolve(folder, "laws.ts")).text()).toBe(LAWS);
  expect((await cli("--fix", "--text")).err).toBe("nothing to fix\n\n");
  expect((await cli("--fix", "--watch")).code).toBe(2);

  // Bytes that are not UTF-8 would be lost by writing the text back.
  const odd = Buffer.concat([Buffer.from(`${PROOFS}// `), Buffer.from([0xff, 0x0a])]);
  await Bun.write(path, odd);
  const refused = await cli("--fix", "--text");
  expect([refused.code, refused.err.includes("not UTF-8")]).toEqual([2, true]);
  expect(Buffer.from(await Bun.file(path).arrayBuffer()).equals(odd)).toBe(true);
}, 30_000);
