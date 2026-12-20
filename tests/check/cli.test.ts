import { expect, test } from "bun:test";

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
  expect((await run("check")).code).toBe(2);
  expect((await run("check", "no-such-file.ts")).code).toBe(2);
  expect((await run("frobnicate")).code).toBe(2);
  expect((await run("guide")).out).toStartWith("# tsproof guide");
  expect((await run("version")).out).toMatch(/^tsproof 0\.1\.0\ncalculus 1 [0-9a-f]{64}\n$/);
});
