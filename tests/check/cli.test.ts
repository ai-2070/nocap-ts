import { afterAll, expect, test } from "bun:test";
import { mkdir, rm } from "node:fs/promises";
import { dirname, resolve } from "node:path";
import pkg from "../../package.json" with { type: "json" };

const run = async (...args: string[]) => {
  const p = Bun.spawn(["bun", "src/main.ts", ...args], { stdout: "pipe", stderr: "pipe" });
  const [out, err, code] = await Promise.all([new Response(p.stdout).text(), new Response(p.stderr).text(), p.exited]);
  return { out, err, code };
};

test("check prints JSON and exits 0 when every law is proved", async () => {
  const r = await run("check", "examples/nat/laws.ts", "./examples/nat/proofs.ts");
  expect(r.code).toBe(0);
  const report = JSON.parse(r.out);
  expect(report.ok).toBe(true);
  expect(report.verdicts.length).toBe(6);
});

test("laws without proofs exit 1", async () => {
  const r = await run("check", "examples/nat/laws.ts", "--text");
  expect(r.code).toBe(1);
  expect(r.out).toContain("error[L0101]: law `addZero` has no proof");
  expect(r.out.trimEnd().split("\n").at(-1)).toStartWith("not ok: 6 open");
});

test("usage errors exit 2; guide and version print", async () => {
  expect((await run("check", "no-such-file.ts")).code).toBe(2);
  expect((await run("check", "scripts")).err).toBe("nocap-ts: no files called laws.ts, proofs.ts, *.laws.ts or *.proofs.ts in scripts\n");
  expect((await run("check", "--text", "--json")).code).toBe(2);
  expect((await run("frobnicate")).code).toBe(2);
  expect((await run("guide")).out).toStartWith("# nocap-ts guide");
  const [name, calculus] = (await run("version")).out.split("\n");
  expect(name).toBe(`nocap-ts ${pkg.version}`);
  expect(calculus).toMatch(/^calculus 1 [0-9a-f]{64}$/);
});

test("the compiled executable gives the same report as the source", async () => {
  const build = Bun.spawn(["bun", "build", "--compile", "--trim", "src/main.ts", "--outfile", "dist/nocap-ts"], { stdout: "pipe", stderr: "pipe" });
  expect(await build.exited).toBe(0);
  const args = ["check", "examples/sort/laws.ts", "examples/sort/proofs.ts"];
  const bin = Bun.spawn(["./dist/nocap-ts", ...args], { stdout: "pipe" });
  const [fromBinary, code] = await Promise.all([new Response(bin.stdout).text(), bin.exited]);
  expect(code).toBe(0);
  expect(fromBinary).toBe((await run(...args)).out);
}, 30_000);

test("--against refuses a report from another calculus", async () => {
  const good = await run("check", "examples/nat/laws.ts", "examples/nat/proofs.ts");
  const path = `dist/report-${process.pid}.json`;
  await Bun.write(path, good.out);
  expect((await run("check", "examples/nat/laws.ts", "examples/nat/proofs.ts", "--against", path)).code).toBe(0);
  await Bun.write(path, good.out.replace(/"id": "[0-9a-f]{8}/, '"id": "00000000'));
  const r = await run("check", "examples/nat/laws.ts", "examples/nat/proofs.ts", "--against", path, "--text");
  expect(r.code).toBe(1);
  expect(r.out).toContain("error[K0001]: the saved report was made under another calculus");
  await Bun.file(path).delete();
});

const folder = resolve(`dist/cli-${process.pid}`);
const put = async (files: Record<string, string>): Promise<void> => {
  for (const [path, text] of Object.entries(files)) {
    await mkdir(dirname(resolve(folder, path)), { recursive: true });
    await Bun.write(resolve(folder, path), text);
  }
};
const LAW = (name: string, statement: string): string => `import { law, prove, refl } from "nocap-ts";
export const ${name} = law((): boolean => ${statement});
export const ${name}Proof = prove(${name}, () => refl);
`;
afterAll(async () => {
  await rm(folder, { recursive: true, force: true });
});

test("check finds the files with laws by itself, and leaves out other people's", async () => {
  await put({
    "laws.ts": LAW("a", "true"), "src/money.laws.ts": LAW("b", "1n < 2n"), "src/deep/proofs.ts": LAW("c", "true"),
    "src/mylaws.ts": LAW("no1", "true"), "node_modules/x/laws.ts": LAW("no2", "false"), ".cache/laws.ts": LAW("no3", "false"), "dist/laws.ts": LAW("no4", "false"),
  });
  const laws = async (...args: string[]): Promise<string[]> => {
    const p = Bun.spawn(["bun", resolve("src/main.ts"), "check", ...args], { cwd: folder, stdout: "pipe" });
    return JSON.parse(await new Response(p.stdout).text()).verdicts.map((x: { law: string; file: string }) => `${x.file} ${x.law}`);
  };
  expect(await laws()).toEqual(["laws.ts a", "src/deep/proofs.ts c", "src/money.laws.ts b"]);
  expect(await laws("src/")).toEqual(["src/deep/proofs.ts c", "src/money.laws.ts b"]);
  expect(await laws("src/deep", "laws.ts")).toEqual(["src/deep/proofs.ts c", "laws.ts a"]);
});

test("--watch checks again when a file changes, also after it could not be read", async () => {
  await put({ "watch/laws.ts": LAW("w", "true") });
  const p = Bun.spawn(["bun", resolve("src/main.ts"), "check", "watch", "--text", "--watch"], { cwd: folder, stdout: "pipe", stderr: "pipe" });
  try {
    const reader = p.stdout.getReader();
    const decoder = new TextDecoder();
    let seen = "";
    const until = async (text: string): Promise<void> => {
      while (!seen.includes(text)) {
        const { value, done } = await reader.read();
        if (done) throw new Error(`ended before ${text}: ${seen}`);
        seen += decoder.decode(value);
      }
      seen = "";
    };
    await until("\nok: 1 proved; 1 file read");
    await Bun.sleep(200);
    await put({ "watch/laws.ts": LAW("w", "false") });
    await until("\nnot ok: 1 refuted");
    await Bun.sleep(200);
    await rm(resolve(folder, "watch/laws.ts"));
    await Bun.sleep(200);
    await put({ "watch/laws.ts": LAW("w", "true") });
    await until("\nok: 1 proved");
  } finally {
    p.kill();
  }
}, 20_000);
