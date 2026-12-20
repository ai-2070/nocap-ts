// An effect library that comes from a package, and nocap-ts itself used as a
// package. The project is written to a scratch folder and checked from there.
import { afterAll, beforeAll, expect, test } from "bun:test";
import { mkdir, rm, symlink } from "node:fs/promises";
import { resolve } from "node:path";
import { check } from "../../src/check.ts";
import { resolutionKey } from "../../src/syntax/elaborate.ts";

const repo = resolve(".");
const root = resolve(`dist/packages-${process.pid}`);

const FILES: Record<string, string> = {
  "package.json": '{ "name": "app", "type": "module" }',
  "node_modules/fx-clock/package.json": '{ "name": "fx-clock", "version": "1.0.0", "type": "module", "exports": { ".": "./index.ts", "./types.ts": "./types.ts" } }',
  "node_modules/fx-clock/index.ts": `import type { Sleep } from "./types.ts";
export const sleep = (ms: bigint): Sleep => ({ tag: "clock/sleep", ms });
`,
  "node_modules/fx-clock/types.ts": 'export type Sleep = { readonly tag: "clock/sleep"; readonly ms: bigint };\n',
  "node_modules/compiled-only/package.json": '{ "name": "compiled-only", "version": "1.0.0", "main": "./index.js" }',
  "node_modules/compiled-only/index.js": "export const opaque = (n) => n;\n",
  "app.ts": `import { sleep } from "fx-clock";
import type { Sleep } from "fx-clock/types.ts";
import { effectsOf, run, type Step } from "nocap-ts/prelude/effects.ts";
import { all } from "nocap-ts/prelude/list.ts";
export type Tick = { readonly tag: "tick" };
export const step = (n: bigint, e: Tick): Step<bigint, Sleep> => ({ state: n + 1n, effects: [sleep(10n)] });
export const short = (s: Sleep): boolean => s.ms <= 10n;
export const everySleepIsShort = (events: readonly Tick[]): boolean => all(short, effectsOf(run(step, 0n, events)));
`,
  "laws.ts": `import { cases, law, prove, refl, rewrite } from "nocap-ts";
import { all, append } from "nocap-ts/prelude/list.ts";
import { effectsOf, run, stateOf } from "nocap-ts/prelude/effects.ts";
import type { Sleep } from "fx-clock/types.ts";
import { short, step, type Tick } from "./app.ts";
export const allAppend = law((xs: readonly Sleep[], ys: readonly Sleep[]): boolean => all(short, append(xs, ys)) === (all(short, xs) && all(short, ys)));
export const allAppendProof = prove(allAppend, (xs, ys) =>
  cases(xs, { nil: () => refl, cons: ({ head, tail }) => cases(short(head), { true: () => rewrite(allAppend(tail, ys), refl), false: () => refl }) }));
export const shortSleeps = law((n: bigint, events: readonly Tick[]): boolean => all(short, effectsOf(run(step, n, events))));
export const shortSleepsProof = prove(shortSleeps, (n, events) =>
  cases(events, {
    nil: () => refl,
    cons: ({ head, tail }) => rewrite(shortSleeps(stateOf(step(n, head)), tail), refl),
  }));
`,
  "uses-compiled.ts": `import { law, prove, refl } from "nocap-ts";
import { opaque } from "compiled-only";
export const target = law((n: bigint): boolean => opaque(n) === n);
export const p = prove(target, (n) => refl);
`,
};

beforeAll(async () => {
  for (const [path, text] of Object.entries(FILES)) {
    await mkdir(resolve(root, path, ".."), { recursive: true });
    await Bun.write(resolve(root, path), text);
  }
  // nocap-ts as an installed package: a link to this repository.
  await symlink(repo, resolve(root, "node_modules/nocap-ts"), "dir");
});

afterAll(async () => {
  await rm(root, { recursive: true, force: true });
});

const run = async (...args: string[]) => {
  const p = Bun.spawn(["bun", resolve(repo, "src/main.ts"), ...args], { cwd: root, stdout: "pipe", stderr: "pipe" });
  const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
  return { out, err, code };
};

test("a law over an effect library from a package, with the prelude from the nocap-ts package, is proved", async () => {
  const r = await run("check", "laws.ts");
  expect(r.err).toBe("");
  const report = JSON.parse(r.out);
  expect(report.verdicts.map((x: { law: string; status: string }) => `${x.law}: ${x.status}`)).toEqual(["allAppend: proved", "shortSleeps: proved"]);
  expect(r.code).toBe(0);
});

test("a package that ships no TypeScript source is not loaded, and the law says so", async () => {
  const r = await run("check", "uses-compiled.ts", "--text");
  expect(r.code).toBe(1);
  expect(r.out).toContain("unsupported  target");
  expect(r.out).toContain("error[S0202]: `opaque` comes from `compiled-only`, which is not a loaded module");
  expect(r.out).toContain("help: import from a relative path, or from a package that ships its TypeScript source");
});

test("the checker itself looks nothing up: it uses only the resolutions it is given", () => {
  const files = new Map([
    ["laws.ts", 'import { law, prove, refl } from "nocap-ts";\nimport { one } from "pkg";\nexport const target = law((): boolean => one === 1n);\nexport const p = prove(target, () => refl);\n'],
    ["vendor/pkg.ts", "export const one: bigint = 1n;\n"],
  ]);
  expect(check(files).verdicts[0]!.status).toBe("unsupported");
  expect(check(files, { resolutions: new Map([[resolutionKey("laws.ts", "pkg"), "vendor/pkg.ts"]]) }).verdicts[0]!.status).toBe("proved");
  // A resolution that points at a file that was not loaded is ignored.
  expect(check(files, { resolutions: new Map([[resolutionKey("laws.ts", "pkg"), "elsewhere.ts"]]) }).verdicts[0]!.status).toBe("unsupported");
});
