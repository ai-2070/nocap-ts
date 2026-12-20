// nocap-ts on Node: it has to give the report that Bun gives, read the file
// that Node runs, and work as an installed package. Needs Node 24 or later as
// `node`, or as NOCAP_NODE; without one these tests are skipped, unless
// NOCAP_NODE is set.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { existsSync, readFileSync, realpathSync, statSync } from "node:fs";
import { cp, mkdir, rm, symlink } from "node:fs/promises";
import { isBuiltin } from "node:module";
import { dirname, resolve } from "node:path";
import { Glob } from "bun";
import { resolveForNode, type Disk } from "../../src/node-resolve.ts";

const NODE = process.env["NOCAP_NODE"] ?? "node";
const found = Bun.which(NODE) ? Bun.spawnSync([NODE, "--version"]).stdout.toString() : "";
const usable = Number(/^v(\d+)/.exec(found)?.[1] ?? 0) >= 24;
if (!usable && process.env["NOCAP_NODE"]) throw new Error(`NOCAP_NODE is not Node 24 or later: ${found || "not found"}`);
const onNode = test.skipIf(!usable);

const repo = resolve(".");
const root = resolve(`dist/node-${process.pid}`);
const app = resolve(root, "app");
const cli = resolve(app, "node_modules/nocap-ts/build/nocap-ts.js");

const write = async (files: Record<string, string>, base = app): Promise<void> => {
  for (const [path, text] of Object.entries(files)) {
    await mkdir(dirname(resolve(base, path)), { recursive: true });
    await Bun.write(resolve(base, path), text);
  }
};
/** The environment without what `bun test` adds to it: nocap-ts looks at who started it. */
const env = (more: Record<string, string> = {}) => ({ ...Object.fromEntries(Object.entries(process.env).filter(([k]) => !k.startsWith("npm_"))), ...more }) as Record<string, string>;
const run = async (command: string[], cwd = app, more: Record<string, string> = {}) => {
  const p = Bun.spawn(command, { cwd, stdout: "pipe", stderr: "pipe", env: env(more) });
  const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
  return { out, err, code };
};

beforeAll(async () => {
  if (!usable) return;
  await write({ "package.json": '{ "name": "app", "type": "module" }' });
  const pack = await run(["npm", "pack", "--silent", "--pack-destination", root], repo);
  expect([pack.err, pack.code]).toEqual(["", 0]);
  const install = await run(["npm", "install", "--offline", "--ignore-scripts", "--no-audit", "--no-fund", "--silent", resolve(root, pack.out.trim().split("\n").at(-1)!)]);
  expect([install.err, install.code]).toEqual(["", 0]);
}, 60_000);
afterAll(async () => {
  await rm(root, { recursive: true, force: true });
});

onNode("Node gives the same report as Bun, byte for byte", async () => {
  const examples = ["nat", "sort", "number", "retry", "review"].map((e) => [`examples/${e}/laws.ts`, `examples/${e}/proofs.ts`]);
  const corpus = [...new Glob("tests/{valid,invalid}/*.ts").scanSync(repo)].sort().map((f) => [f]);
  expect(corpus.length).toBeGreaterThan(30);
  for (const files of [...examples, ...corpus, ["examples/nat/laws.ts"]])
    for (const flags of [[], ["--text", "--deny-axioms"]]) {
      const args = ["check", ...files, ...flags];
      const [node, bun] = await Promise.all([run([NODE, cli, ...args], repo), run(["bun", "src/main.ts", ...args], repo)]);
      expect([args, node]).toEqual([args, bun]);
    }
}, 120_000);

onNode("laws are run as tests on Node as on Bun", async () => {
  for (const example of ["review", "sort"]) {
    const args = ["test", `examples/${example}`];
    const [node, bun] = await Promise.all([run([NODE, cli, ...args], repo), run(["bun", "src/main.ts", ...args], repo)]);
    expect([args, node]).toEqual([args, bun]);
    expect(JSON.parse(node.out).ok).toBe(true);
  }
}, 60_000);

onNode("the limits are the same on Node", async () => {
  const laws = (n: number, list: number): string => `import { eq, law, prove, refl } from "nocap-ts";
export const count = (n: bigint): bigint => n <= 0n ? 0n : 1n + count(n - 1n);
export const big: readonly bigint[] = [${Array.from({ length: list }, () => "1n").join(", ")}];
export const same = (xs: readonly bigint[]): boolean => eq(xs, xs);
export const counts = law((): boolean => count(${n}n) === ${n}n);
export const countsProof = prove(counts, () => refl);
export const lists = law((): boolean => same(big));
export const listsProof = prove(lists, () => refl);
`;
  for (const [n, list, ok] of [[1998, 1900, true], [1999, 1900, false], [1_000_000, 50_000, false]] as const) {
    await write({ "deep.ts": laws(n, list) });
    const [node, bun] = await Promise.all([run([NODE, cli, "check", "deep.ts"]), run(["bun", resolve(repo, "src/main.ts"), "check", "deep.ts"])]);
    expect(node).toEqual(bun);
    expect(JSON.parse(node.out).ok).toBe(ok);
  }
}, 60_000);

onNode("an installed package checks laws, and the same modules run", async () => {
  await write({
    "total.ts": `import { length, sum } from "nocap-ts/prelude/list.ts";
import { effectsOf, run, type Step } from "nocap-ts/prelude/effects.ts";
import { httpGet, type Http } from "nocap-ts/effects/http.ts";
export const total = (xs: readonly bigint[]): bigint => sum(xs) + length(xs);
export const step = (n: bigint, e: string): Step<bigint, Http> => ({ state: n + 1n, effects: [httpGet(e)] });
export const asked = (events: readonly string[]): bigint => length(effectsOf(run(step, 0n, events)));
`,
    "laws.ts": `import { law, prove, refl } from "nocap-ts";
import { asked, total } from "./total.ts";
export const empty = law((): boolean => total([]) === 0n && asked(["a", "b"]) === 2n);
export const emptyProof = prove(empty, () => refl);
`,
    "main.ts": `import { runShell } from "nocap-ts/shell";
import { assertSame, bigints, lists } from "nocap-ts/compare";
import { empty } from "./laws.ts";
import { step, total } from "./total.ts";
const r = await runShell({ step, initial: 0n, events: ["a"], handlers: { "http/get": () => {} } });
const { tried } = assertSame(total, (xs) => xs.reduce((a, b) => a + b, BigInt(xs.length)), [lists(bigints(), 1)]);
console.log(total([1n, 2n]), empty.holds(), r.steps, tried);
`,
  });
  const checked = await run([NODE, cli, "check", "laws.ts"]);
  expect([checked.err, checked.code]).toEqual(["", 0]);
  expect((await run([NODE, "main.ts"])).out).toBe("5n true 1 10\n");
  expect((await run(["bun", "main.ts"])).out).toBe("5n true 1 10\n");
  expect((await run(["npx", "--no-install", "nocap-ts", "version"], app, { PATH: `${dirname(Bun.which(NODE)!)}:${process.env["PATH"]}` })).out).toStartWith("nocap-ts ");
});

onNode("finding files, `doctor` and `--fix` work on Node as they do on Bun", async () => {
  const proofs = 'import { prove } from "nocap-ts";\nimport * as laws from "./laws.ts";\n';
  const files = (dir: string): Record<string, string> => ({
    [`${dir}/roles.ts`]: 'export type Role = "admin" | "member";\nexport const rank = (r: Role | null): bigint => (r === null ? 0n : r === "admin" ? 2n : 1n);\nexport const bad = (x?: string) => x!;\n',
    [`${dir}/laws.ts`]: 'import { law } from "nocap-ts";\nimport { rank, type Role } from "./roles.ts";\nexport const ranked = law((r: Role | null): boolean => rank(r) >= 0n);\n',
    [`${dir}/proofs.ts`]: proofs,
  });
  await write({ ...files("onnode"), ...files("onbun") });
  const main = resolve(repo, "src/main.ts");
  for (const args of [["check"], ["check", "--text"], ["doctor", "--text"], ["doctor"], ["check", "--fix"], ["check", "--fix"], ["check", "--cache"], ["check", "--cache", "--text"], ["check", "--text"]]) {
    const [node, bun] = await Promise.all([run([NODE, cli, ...args], resolve(app, "onnode")), run(["bun", main, ...args], resolve(app, "onbun"))]);
    expect([args, node]).toEqual([args, bun]);
  }
  const fixed = readFileSync(resolve(app, "onnode/proofs.ts"), "utf8");
  expect(fixed).toContain("prove(laws.ranked");
  expect(fixed).toBe(readFileSync(resolve(app, "onbun/proofs.ts"), "utf8"));
});

onNode("an import that Node cannot load is not guessed at, and Bun still follows its own rules", async () => {
  await write({
    "short/x.ts": "export const one: bigint = 1n;\n",
    "short/laws.ts": 'import { law, prove, refl } from "nocap-ts";\nimport { one } from "./x";\nexport const t = law((): boolean => one === 1n);\nexport const p = prove(t, () => refl);\n',
  });
  const node = await run([NODE, cli, "check", "short/laws.ts", "--text"]);
  expect(node.code).toBe(1);
  expect(node.out).toContain("help: name the file in full, as in `./name.ts`");
  expect((await run([NODE, "short/laws.ts"])).err).toContain("ERR_MODULE_NOT_FOUND");
  // `bunx` starts the same file, on Node if there is one.
  const bunx = await run([NODE, cli, "check", "short/laws.ts", "--text"], app, { npm_config_user_agent: "bun/1.5.0 npm/? node/v24.3.0" });
  expect([bunx.err, bunx.code]).toEqual(["", 0]);
});

onNode("usage errors and a missing file end with 2, output to a slow pipe is whole", async () => {
  expect((await run([NODE, cli])).code).toBe(2);
  expect((await run([NODE, cli, "check", "no-such-file.ts"])).code).toBe(2);
  const slow = await run(["sh", "-c", `"${NODE}" "${cli}" guide | (sleep 1; cat)`]);
  expect(slow.out.trimEnd()).toBe(readFileSync("docs/GUIDE.md", "utf8").trimEnd());
});

const disk: Disk = {
  isFile: (p) => statSync(p, { throwIfNoEntry: false })?.isFile() === true,
  isFolder: (p) => statSync(p, { throwIfNoEntry: false })?.isDirectory() === true,
  read: (p) => readFileSync(p, "utf8"),
  real: (p) => realpathSync(p),
  isBuiltin,
};

onNode("the resolver goes where Node goes", async () => {
  const file = "export const here = import.meta.url;\n";
  const pkg = (exports: unknown, main?: string): string => JSON.stringify({ name: "ignored", type: "module", ...(exports === undefined ? {} : { exports }), ...(main ? { main } : {}) });
  const base = resolve(root, "where");
  await write(
    {
      "package.json": JSON.stringify({ name: "where", type: "module", exports: { ".": "./self.js", "./deep/*": "./src/*.js" }, imports: { "#x": "./self.js" } }),
      "self.js": file, "src/a.js": file, "src/b.ts": file, "src/index.js": file, "src/sub/c.js": file, "src/b c.js": file, "src/b%20c.js": file, "src/ask.mjs": "export const ask = (s) => import.meta.resolve(s);\n", "src/sub/ask.mjs": "export const ask = (s) => import.meta.resolve(s);\n",
      "node_modules/plain/package.json": pkg(undefined, "./main.js"), "node_modules/plain/main.js": file, "node_modules/plain/lib/x.js": file,
      "node_modules/noname/index.js": file,
      "node_modules/fs/package.json": pkg("./i.js"), "node_modules/fs/i.js": file,
      "node_modules/one/package.json": pkg("./i.js"), "node_modules/one/i.js": file, "node_modules/one/other.js": file,
      "node_modules/@scope/two/package.json": pkg({ ".": { browser: "./no.js", node: { require: "./cjs.js", import: "./esm.js" }, default: "./no.js" }, "./x": null, "./y": { default: "./esm.js" }, "./bun": { bun: "./b.js", default: "./esm.js" }, "./out": "../one/i.js", "./gone": "./gone.js" }),
      "node_modules/@scope/two/esm.js": file, "node_modules/@scope/two/cjs.js": file, "node_modules/@scope/two/b.js": file,
      "node_modules/star/package.json": pkg({ "./*": "./all/*.js", "./in/*": "./in/*.js", "./in/private/*": null, "./*.ts": "./ts/*.js", "./t*l": "./all/*.js" }),
      "node_modules/star/all/a.js": file, "node_modules/star/all/in/a.js": file, "node_modules/star/in/a.js": file, "node_modules/star/in/private/a.js": file, "node_modules/star/ts/a.js": file, "node_modules/star/all/l.js": file, "node_modules/star/all/tl.js": file, "node_modules/star/all/ai.js": file,
      "src/node_modules/one/package.json": pkg("./near.js"), "src/node_modules/one/near.js": file,
    },
    base,
  );
  await cp(resolve(base, "src/a.js"), resolve(base, "real.js"));
  await symlink("../real.js", resolve(base, "src/link.js"));
  const specs = [
    "./a.js", "./a", "./b.ts", "./b", "./index.js", ".", "./", "..", "../", "./sub", "./sub/", "./sub/c.js", "../self.js", "./../src/a.js", "./sub/../a.js", ".//a.js", "./link.js", "./b%20c.js", "./b c.js", "./a.js?x", "./a.js#x", "./missing.js",
    "plain", "plain/", "plain/lib/x.js", "plain/lib/x", "plain/lib", "noname", "noname/index.js", "fs", "fs/promises", "node:fs", "fs/", "one", "one/other.js", "one/i.js",
    "@scope/two", "@scope/two/x", "@scope/two/y", "@scope/two/bun", "@scope/two/out", "@scope/two/gone", "@scope/two/cjs.js", "@scope", "@scope/",
    "star/a", "star/in/a", "star/in/private/a", "star/a.ts", "star/tail", "star/tl", "star/in/", "star/../one/i.js", "star/in/../a",
    "where", "where/deep/a", "where/deep/sub/c", "where/src/a.js", "#x", "nothing", "", "/", ".a", "a.js",
  ];
  await write({ "oracle.mjs": `import { statSync, realpathSync } from "node:fs"; import { fileURLToPath } from "node:url";
const specs = ${JSON.stringify(specs)}; const out = {};
for (const from of ["src", "src/sub"]) { const { ask } = await import("./" + from + "/ask.mjs"); out[from] = specs.map((s) => { try { const u = new URL(ask(s)); if (u.protocol !== "file:" || u.search || u.hash) return null; const p = fileURLToPath(u); return statSync(p).isFile() ? realpathSync(p) : null; } catch { return null; } }); }
console.log(JSON.stringify(out));` }, base);
  const asked = await run([NODE, "--no-deprecation", "oracle.mjs"], base);
  expect(asked.err).toBe("");
  const oracle = JSON.parse(asked.out) as Record<string, (string | null)[]>;
  // Refused on purpose: an escaped character, and `#` imports.
  const refused = new Set(["./b%20c.js", "#x"]);
  for (const from of ["src", "src/sub"])
    expect(specs.map((s) => [s, resolveForNode(disk, s, resolve(base, from, "m.ts"))])).toEqual(specs.map((s, i) => [s, refused.has(s) ? null : oracle[from]![i]!]));
  expect(oracle["src"]!.filter((x) => x !== null).length).toBeGreaterThan(20);
});

test("TypeScript in a package is read only where the package says it is the source", () => {
  const files: Record<string, string> = {
    "/app/node_modules/ts/package.json": '{ "exports": "./index.ts" }',
    "/app/node_modules/ts/index.ts": "",
    "/app/node_modules/both/package.json": '{ "exports": { "./*.ts": { "nocap-ts": "./src/*.ts", "default": "./out/*.js" } } }',
    "/app/node_modules/both/src/a.ts": "",
    "/app/node_modules/both/src/b.ts": "",
    "/app/node_modules/both/out/a.js": "",
  };
  const fake: Disk = { isFile: (p) => p in files, isFolder: (p) => Object.keys(files).some((f) => f.startsWith(`${p}/`)), read: (p) => files[p]!, real: (p) => p, isBuiltin: () => false };
  const go = (spec: string, from: string): string | null => resolveForNode(fake, spec, from);
  expect(go("ts", "/app/m.ts")).toBe(null);
  expect(go("both/a.ts", "/app/m.ts")).toBe("/app/node_modules/both/src/a.ts");
  expect(go("./b.ts", "/app/node_modules/both/src/a.ts")).toBe("/app/node_modules/both/src/b.ts");
  expect(existsSync("src/node-resolve.ts")).toBe(true);
});
