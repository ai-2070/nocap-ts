import { expect, test } from "bun:test";
import { apiIdOf } from "../../src/syntax/api.ts";
import { API_ID, CALCULUS_ID } from "../../src/calculus-id.ts";
import { check, renderReport } from "../../src/check.ts";
import { sha256Hex } from "../../src/claim/sha256.ts";
import { calculusFiles, calculusIdOf } from "../../scripts/calculus-files.ts";
import { LAWS, NAT, disk, project, proofs } from "./files.ts";

const only = (files: Map<string, string>) => {
  const r = check(files);
  expect(r.verdicts.length).toBe(1);
  return r.verdicts[0]!;
};

test("the Nat example: every law is proved", () => {
  const r = check(disk("examples/nat/laws.ts", "examples/nat/proofs.ts", "examples/nat/nat.ts", "lib/nocap-ts.ts"));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual(["addZero: proved", "addSucc: proved", "addComm: proved", "addAssoc: proved", "mulZero: proved", "doubleIsEven: proved"]);
  expect(r.ok).toBe(true);
  expect(r.verdicts.find((x) => x.law === "addComm")!.dependsOn).toEqual(["addSucc", "addZero"]);
});

test("a good proof is proved; the same input gives the same bytes", () => {
  const a = check(project());
  expect(a.ok).toBe(true);
  expect(a.summary).toEqual({ proved: 1, refuted: 0, open: 0, unsupported: 0, "invalid-proof": 0 });
  expect(JSON.stringify(check(project()))).toBe(JSON.stringify(a));
});

test("a law without a proof is open, with a starting point", () => {
  const x = only(project({ "proofs.ts": proofs("") }));
  expect(x.status).toBe("open");
  expect(x.diagnostics[0]!.code).toBe("L0101");
  expect(x.diagnostics[0]!.help[0]).toBe("start with: `export const addZeroProof = prove(laws.addZero, (x) => hole());`");
});

test("a hole is open and shows the goal at the hole", () => {
  const x = only(project({ "proofs.ts": proofs("export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => hole() }));") }));
  expect(x.status).toBe("open");
  expect(x.diagnostics[0]!.rendered).toBe(
    [
      "error[P0001]: open goal",
      " --> proofs.ts:3:94",
      "  |",
      "3 | export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => hole() }));",
      "  |                                                                                              ^^^^^^ this hole is not proved yet",
      "  |",
      "  = goal:     add(pred, zero) === pred",
      "  = in scope: pred: Nat",
      "  = help: verified: fill this hole with `rewrite(laws.addZero(pred), refl)`",
    ].join("\n"),
  );
});

test("a wrong proof is invalid, and the message points at the step", () => {
  const x = only(project({ "proofs.ts": proofs("export const p = prove(laws.addZero, (x) =>\n  cases(x, { zero: () => refl, succ: ({ pred }) => refl }));") }));
  expect(x.status).toBe("invalid-proof");
  expect(x.diagnostics[0]!.rendered).toBe(
    [
      "error[P0201]: `refl` needs both sides to be identical after evaluation",
      " --> proofs.ts:4:52",
      "  |",
      "4 |   cases(x, { zero: () => refl, succ: ({ pred }) => refl }));",
      "  |                                                    ^^^^ sides differ",
      "  |",
      "  = goal:     add(succ(pred), zero) === succ(pred)",
      "  = left:     succ(add(pred, zero))",
      "  = right:    succ(pred)",
      "  = differ:   add(pred, zero)  vs  pred",
      "  = in scope: pred: Nat",
      "  = help: verified: replace this step with `rewrite(laws.addZero(pred), refl)`",
    ].join("\n"),
  );
});

test("proof files are data: malformed proofs are reported, never run", () => {
  const cases: [string, string][] = [
    // Read as a statement, and still no proof: it is never run.
    ["export const p = prove(laws.addZero, (x) => { throw new Error('boom'); });", "L0301"],
    ["export const p = prove(laws.addZero, (x) => process.exit(0));", "L0301"],
    ["export const p = prove(laws.addZero, (x) => refl());", "L0303"],
    ["export const p = prove(laws.addZero, (x) => rewrite(x, refl));", "L0302"],
    ["export const p = prove(laws.addZero, (x) => rewrite(laws.addZero, refl));", "L0302"],
    ["export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: (p) => refl }));", "P0509"],
    ["export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl }));", "P0502"],
    ["export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => refl, more: () => refl }));", "P0503"],
    ["export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(laws.addZero(x), refl) }));", "T0101"],
    ["export const p = prove(laws.addZero, (x) => rewrite(laws.addZero(x), refl));", "P0401"],
    ["export const p = prove(laws.addZero, (x, y) => refl);", "P0101"],
    ["export const p = prove(laws.addZero, (x) => absurd);", "P0601"],
    ["export const p = prove(laws.addZero, (x) => cases(x, { zero: () => refl, succ: ({ pred }) => rewriteBack(laws.addZero(pred), hole()) }));", "P0001"],
  ];
  const got = cases.map(([body]) => {
    const r = check(project({ "proofs.ts": proofs(body) }));
    expect(r.ok).toBe(false);
    return [...r.diagnostics, ...r.verdicts[0]!.diagnostics][0]!.code;
  });
  expect(got).toEqual(cases.map(([, code]) => code));
});

test("a law over code outside the subset is unsupported, with the reason", () => {
  const nat = NAT + "export const bad = (a: Nat): Nat => { var n = a; return n; };\n";
  const laws = `import { eq, law } from "./nocap-ts.ts";\nimport { bad, type Nat } from "./nat.ts";\nexport const usesBad = law((x: Nat): boolean => eq(bad(x), x));\n`;
  const x = only(project({ "nat.ts": nat, "laws.ts": laws, "proofs.ts": proofs("") }));
  expect(x.status).toBe("unsupported");
  expect(x.diagnostics.map((d) => d.code)).toEqual(["L0201", "S0101"]);
});

test("a proof is only as good as the laws it uses", () => {
  const laws = LAWS + "export const lemma = law((x: Nat): boolean => eq(add(x, zero), x));\n";
  const open = ["export const a = prove(laws.addZero, (x) => rewrite(laws.lemma(x), refl));", "export const l = prove(laws.lemma, (x) => hole());"].join("\n");
  const r = check(project({ "laws.ts": laws, "proofs.ts": proofs(open) }));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual(["addZero: open", "lemma: open"]);
  expect(r.verdicts[0]!.diagnostics[0]!.title).toBe("the proof of `addZero` relies on `lemma`, which is open");

  const circle = ["export const a = prove(laws.addZero, (x) => rewrite(laws.lemma(x), refl));", "export const l = prove(laws.lemma, (x) => rewrite(laws.addZero(x), refl));"].join("\n");
  const r2 = check(project({ "laws.ts": laws, "proofs.ts": proofs(circle) }));
  expect(r2.ok).toBe(false);
  expect(r2.verdicts.map((x) => x.status)).not.toContain("proved");
  expect(r2.verdicts.flatMap((x) => x.diagnostics.map((d) => d.code))).toContain("P0402");
});

test("claims: formatting and names do not move them, meaning and rules do", () => {
  const base = only(project()).claim!;
  expect(base).toMatch(/^[0-9a-f]{64}$/);
  const reformatted = LAWS.replace("eq(add(x, zero), x)", "eq(\n    add( x , zero ),\n    x, // same thing\n  )");
  expect(only(project({ "laws.ts": reformatted })).claim).toBe(base);
  const renamed = { "nat.ts": NAT.replaceAll("add", "plus"), "laws.ts": LAWS.replaceAll("add(", "plus(").replace("{ add,", "{ plus,") };
  expect(only(project(renamed)).claim).toBe(base);
  const changed = NAT.replace('a.tag === "zero" ? b :', 'a.tag === "zero" ? zero :');
  expect(only(project({ "nat.ts": changed })).claim).not.toBe(base);
  expect(check(project(), { calculusId: "another-calculus" }).verdicts[0]!.claim).not.toBe(base);
});

test("no law goes unnoticed, however it is written", () => {
  const FALSE = "((x: bigint): boolean => x === x + 1n)";
  const sources: Record<string, string> = {
    "after a type on a line without a semicolon": `type Ys = Array<bigint>\nexport const bad = law${FALSE}`,
    "after an annotated name": `declare const ys: Array<bigint>\nexport const bad = law${FALSE}`,
    let: `export let bad = law${FALSE};`,
    default: `export default law${FALSE};`,
    "in an object": `export const all = { bad: law${FALSE} };`,
    "with type arguments": `export const bad = law<[bigint]>${FALSE};`,
    "through the namespace": `export const bad = api.law${FALSE};`,
    "from a function": `const make = () => law${FALSE};\nexport const bad = make();`,
    "as a statement": `law${FALSE};`,
  };
  for (const [name, source] of Object.entries(sources)) {
    const r = check(project({ "laws.ts": `import * as api from "./nocap-ts.ts";\n${LAWS}${source}\n` }));
    expect([name, r.ok, r.verdicts.map((x) => x.status)]).toEqual([name, false, ["proved", name === "through the namespace" || name.startsWith("after") ? "refuted" : "unsupported"]]);
  }
});

test("laws and proofs can be written through the namespace", () => {
  const src = `import * as n from "./nocap-ts.ts";
export const l = n.law((b: boolean): boolean => n.implies(b, b));
export const p = n.prove(l, (b) => n.cases(b, { true: () => n.refl, false: () => n.refl }));
`;
  expect(only(project({ "laws.ts": src, "proofs.ts": "" })).status).toBe("proved");
});

test("a proof that is not read is reported", () => {
  const r = check(project({ "laws.ts": LAWS, "more.ts": 'import { prove } from "./nocap-ts.ts";\nexport let p = prove(1, 2);\n' }));
  expect(r.ok).toBe(false);
  expect(r.diagnostics.map((d) => d.code)).toEqual(["L0114"]);
});

test("the calculus id is the content hash of the calculus", async () => {
  expect(calculusIdOf(await calculusFiles())).toBe(CALCULUS_ID);
  expect(apiIdOf(await Bun.file("lib/nocap-ts.ts").text())).toBe(API_ID);
});

test("sha256 matches Bun's", () => {
  for (const text of ["", "abc", "x".repeat(55), "y".repeat(56), "z".repeat(1000), "ünï©ødé"]) {
    expect(sha256Hex(text)).toBe(new Bun.CryptoHasher("sha256").update(new TextEncoder().encode(text)).digest("hex"));
  }
});

test("the text report lists each law and ends with a summary", () => {
  const text = renderReport(check(project()));
  expect(text.split("\n")[0]).toMatch(/^proved  addZero  laws\.ts  claim [0-9a-f]{16}$/);
  expect(text.split("\n").at(-1)).toMatch(/^ok: 1 proved; 3 files read \(calculus 1, [0-9a-f]{16}\)$/);
});
