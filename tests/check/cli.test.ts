import { expect, test } from "bun:test";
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
  expect((await run("check")).code).toBe(2);
  expect((await run("check", "no-such-file.ts")).code).toBe(2);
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
