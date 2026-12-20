import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { against, check, renderReport } from "../../src/check.ts";

const api = readFileSync("lib/nocap-ts.ts", "utf8");

const KV = `import { model } from "./nocap-ts.ts";
export type KvGet = { readonly tag: "kv/get"; readonly key: string };
export type KvReply = { readonly tag: "kv/found"; readonly value: bigint } | { readonly tag: "kv/missing" };
// The model: a store that holds 7 under "seven" and nothing else.
export const kvModel = model((req: KvGet): KvReply => (req.key === "seven" ? { tag: "kv/found", value: 7n } : { tag: "kv/missing" }));
export const orZero = (r: KvReply): bigint => (r.tag === "kv/found" ? r.value : 0n);
`;
const LAWS = `import { law, prove, refl, cases } from "./nocap-ts.ts";
import { kvModel, orZero, type KvReply } from "./kv.ts";
export const sevenIsThere = law((): boolean => orZero(kvModel({ tag: "kv/get", key: "seven" })) === 7n);
export const sevenProof = prove(sevenIsThere, () => refl);
export const neverNegativeHere = law((r: KvReply): boolean => orZero(r) === orZero(r));
export const anyProof = prove(neverNegativeHere, (r) => refl);
`;
const project = (over: Record<string, string> = {}) => new Map(Object.entries({ "nocap-ts.ts": api, "kv.ts": KV, "laws.ts": LAWS, ...over }));
const by = (files: Map<string, string>) => Object.fromEntries(check(files).verdicts.map((x) => [x.law, x]));

test("a law that mentions a model lists it; a law over every response does not", () => {
  const r = check(project());
  expect(r.ok).toBe(true);
  const v = by(project());
  expect(v.sevenIsThere!.axioms.map((a) => `${a.kind} ${a.name} ${a.file}`)).toEqual(["model kvModel kv.ts"]);
  expect(v.sevenIsThere!.axioms[0]!.hash).toMatch(/^[0-9a-f]{64}$/);
  expect(v.neverNegativeHere!.axioms).toEqual([]);
  const text = renderReport(r).split("\n");
  expect(text[0]).toMatch(/^proved  sevenIsThere {7}laws\.ts  claim [0-9a-f]{16}  assumes kvModel$/);
  expect(text.at(-1)).toStartWith("ok: 2 proved, 1 of them under assumptions; 2 files read (calculus");
});

test("a model reached through other definitions is still listed", () => {
  const kv = KV + "export const lookup = (key: string): bigint => orZero(kvModel({ tag: \"kv/get\", key }));\n";
  const laws = LAWS.replace("orZero(kvModel({ tag: \"kv/get\", key: \"seven\" })) === 7n", "lookup(\"seven\") === 7n").replace("{ kvModel, orZero,", "{ lookup, orZero,");
  expect(by(project({ "kv.ts": kv, "laws.ts": laws })).sevenIsThere!.axioms.map((a) => a.name)).toEqual(["kvModel"]);
});

test("editing the model changes the claim of the law that mentions it, and no other", () => {
  const before = by(project());
  const after = by(project({ "kv.ts": KV.replace('{ tag: "kv/missing" }));', '{ tag: "kv/found", value: 0n }));') }));
  expect(after.sevenIsThere!.status).toBe("proved");
  expect(after.sevenIsThere!.claim).not.toBe(before.sevenIsThere!.claim);
  expect(after.neverNegativeHere!.claim).toBe(before.neverNegativeHere!.claim);
});

test("the same function is a different claim when it is not marked as a model", () => {
  const plain = KV.replace("model((req: KvGet): KvReply => (req.key", "((req: KvGet): KvReply => (req.key").replace('import { model } from "./nocap-ts.ts";\n', "");
  const before = by(project());
  const after = by(project({ "kv.ts": plain }));
  expect(after.sevenIsThere!.status).toBe("proved");
  expect(after.sevenIsThere!.axioms).toEqual([]);
  expect(after.sevenIsThere!.claim).not.toBe(before.sevenIsThere!.claim);
});

test("a law that starts to rely on a model no longer matches a saved report", () => {
  const plain = KV.replace("model((req: KvGet): KvReply => (req.key", "((req: KvGet): KvReply => (req.key").replace('import { model } from "./nocap-ts.ts";\n', "");
  const saved = JSON.stringify(check(project({ "kv.ts": plain })));
  const r = against(check(project()), saved);
  expect(r.ok).toBe(false);
  expect(r.diagnostics.map((d) => d.title)).toEqual(["`sevenIsThere` is proved, but it is no longer the claim that was saved"]);
});

test("a model is checked like any function", () => {
  const outside = KV.replace("(req: KvGet): KvReply =>", "(req: KvGet): KvReply => Date.now() > 0 ? { tag: \"kv/missing\" } :");
  const v = by(project({ "kv.ts": outside }));
  expect(v.sevenIsThere!.status).toBe("unsupported");
  expect(v.sevenIsThere!.diagnostics.map((d) => d.code)).toEqual(["L0201", "S0111"]);
  const notAFunction = KV.replace(/model\(\(req[\s\S]*?\)\);\n/, "model(7n);\n");
  expect(by(project({ "kv.ts": notAFunction })).sevenIsThere!.diagnostics.map((d) => d.code)).toEqual(["L0201", "L0130"]);
});
