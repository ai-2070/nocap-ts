import { expect, test } from "bun:test";
import { check } from "../../src/check.ts";

const run = (source: string) => check(new Map([["m.ts", `import { auto, law, prove } from "nocap-ts";\n${source}`]])).verdicts;

test("a law over a URL is refused, not refuted: no record that a search makes is a URL", () => {
  const [v] = run(`export const t = law((u: URL): boolean => u.href !== u.hostname);\nexport const p = prove(t, () => auto);\n`);
  expect(v!.status).toBe("unsupported");
  expect(v!.diagnostics.map((d) => d.code)).toContain("L0110");
});

test("a law that throws for some input is false there, and is shown as it is written", () => {
  const [v] = run(`export const t = law((s: string): boolean => decodeURIComponent(s) === decodeURIComponent(s));\n`);
  expect(v!.status).toBe("refuted");
  const found = v!.diagnostics.find((d) => d.code === "R0001")!;
  expect(found.label).toBe("the statement throws for the values below, so it does not return `true`");
  const notes = found.notes;
  expect(notes).toEqual([
    { label: "statement", text: "(s: string) => decodeURIComponent(s) === decodeURIComponent(s)" },
    { label: "s", text: '"%"' },
  ]);
});
