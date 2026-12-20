import { expect, test } from "bun:test";
import { checkProgram } from "../../src/kernel/check.ts";
import { check } from "../../src/check.ts";
import { showType } from "../../src/kernel/show.ts";
import { assignable } from "../../src/kernel/types.ts";
import type { Type } from "../../src/kernel/term.ts";
import { fromText } from "./load.ts";
import { readFileSync } from "node:fs";

const HTTP = `export type Http = { readonly tag: "http/get"; readonly url: string };\nexport const httpGet = (url: string): Http => ({ tag: "http/get", url });\n`;
const LOG = `export type Log = { readonly tag: "log/info"; readonly message: string };\n`;
const APP = `import { httpGet, type Http } from "./http.ts";\nimport type { Log } from "./log.ts";\nexport type Effect = Http | Log;\nexport type All = Effect | { readonly tag: "app/stop" };\n`;
const data = (name: string): Type => ({ k: "data", name, args: [] });

test("a union of unions has the cases of its members and accepts their values", () => {
  const e = fromText({ "http.ts": HTTP, "log.ts": LOG, "app.ts": APP + "export const first = (u: string): All => httpGet(u);\n" });
  expect([...e.rejected]).toEqual([]);
  expect([...checkProgram(e.prog)]).toEqual([]);
  const all = e.prog.datas.get("app.ts:All")!;
  expect(all.ctors.map((c) => `${c.tag} from ${c.from ?? "here"}`)).toEqual(["http/get from http.ts:Http", "log/info from log.ts:Log", "app/stop from here"]);
  expect(all.includes).toEqual(["app.ts:Effect", "http.ts:Http", "log.ts:Log"]);
  expect(assignable(e.prog, data("http.ts:Http"), data("app.ts:All"))).toBe(true);
  expect(assignable(e.prog, data("app.ts:Effect"), data("app.ts:All"))).toBe(true);
  expect(assignable(e.prog, data("app.ts:All"), data("app.ts:Effect"))).toBe(false);
  expect(assignable(e.prog, data("log.ts:Log"), data("http.ts:Http"))).toBe(false);
  expect(showType(data("app.ts:All"))).toBe("All");
});

test("a value of the union is not a value of a member", () => {
  const e = fromText({ "http.ts": HTTP, "log.ts": LOG, "app.ts": APP + "export const narrow = (x: Effect): Http => x;\n" });
  expect(checkProgram(e.prog).get("app.ts:narrow")!.code).toBe("T0100");
});

test("the kernel does not take a union's word for what it contains", () => {
  const e = fromText({ "http.ts": HTTP, "log.ts": LOG, "app.ts": APP });
  const forged = new Map(e.prog.datas);
  // Claims to contain Log, but has none of its cases.
  forged.set("app.ts:Fake", { name: "app.ts:Fake", tparams: [], ctors: [{ tag: "x", fields: [] }], includes: ["log.ts:Log"] });
  expect(checkProgram({ datas: forged, defs: e.prog.defs }).get("app.ts:Fake")!.code).toBe("T0162");
});

test("unions of unions with namespaced tags are proved end to end", () => {
  const r = check(new Map([["tests/valid/unions.ts", readFileSync("tests/valid/unions.ts", "utf8")], ["lib/nocap-ts.ts", readFileSync("lib/nocap-ts.ts", "utf8")]]));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual(["getTarget: proved", "widenKeeps: proved", "requestsHaveTargets: proved"]);
});

test("a missing case is suggested with a quoted key", () => {
  const src = readFileSync("tests/valid/unions.ts", "utf8").replace('cases(h, { "http/get": () => refl, "http/post": () => refl })', 'cases(h, { "http/get": () => refl })');
  const r = check(new Map([["u.ts", src.replace("../../lib/nocap-ts.ts", "./nocap-ts.ts")], ["nocap-ts.ts", readFileSync("lib/nocap-ts.ts", "utf8")]]));
  const d = r.verdicts.find((x) => x.law === "widenKeeps")!.diagnostics[0]!;
  expect(d.code).toBe("P0502");
  expect(d.help[0]).toBe('cover every case: `cases(h, { "http/get": ({ url }) => hole(), "http/post": ({ url, body }) => hole() })`');
});

test("two members with the same tag: the error names both sources and how to fix it", () => {
  const other = `export type Queue = { readonly tag: "http/get"; readonly id: bigint };\n`;
  const app = `import type { Http } from "./http.ts";\nimport type { Queue } from "./queue.ts";\nexport type Effect = Http | Queue;\nexport const f = (e: Effect): bigint => 0n;\n`;
  const e = fromText({ "http.ts": HTTP, "queue.ts": other, "app.ts": app });
  const d = e.rejected.get("app.ts:f")!;
  expect(d.code).toBe("S0132");
  expect(d.title).toBe('the tag "http/get" is declared by both `Http` (http.ts) and `Queue` (queue.ts)');
  expect(d.help).toEqual(['rename one of them; by convention a library\'s tags start with its name, as in "http/get"']);
});

test("a case reached through two unions is one case, not a collision", () => {
  const app = `import type { Http } from "./http.ts";\nimport type { Log } from "./log.ts";\nexport type A = Http | Log;\nexport type B = Http | { readonly tag: "b/only" };\nexport type Both = A | B;\nexport const f = (e: Both): bigint => 0n;\n`;
  const e = fromText({ "http.ts": HTTP, "log.ts": LOG, "app.ts": app });
  expect([...e.rejected]).toEqual([]);
  expect([...checkProgram(e.prog)]).toEqual([]);
  expect(e.prog.datas.get("app.ts:Both")!.ctors.map((c) => c.tag)).toEqual(["http/get", "log/info", "b/only"]);
});

test("what cannot be a member is said plainly", () => {
  const cases: [string, string][] = [
    ['export type P = { readonly x: bigint };\nexport type U = P | { readonly tag: "a" };', "`P` has no `tag`, so it cannot be a member of a union"],
    ['export type G<T> = { readonly tag: "g"; readonly v: T };\nexport type U = G<bigint> | { readonly tag: "a" };', "`G` takes type arguments, which a member of a union cannot yet"],
    ['export type U = { readonly tag: "bad tag" };', 'the tag "bad tag" is not a name'],
  ];
  for (const [types, title] of cases) {
    const e = fromText({ "m.ts": `${types}\nexport const f = (u: U): bigint => 0n;\n` });
    expect(e.rejected.get("m.ts:f")!.title).toBe(title);
  }
});
