// Random programs over string unions, `null`, `undefined` and optional fields.
// The front end gives these a meaning of its own, as data, so whatever it and the
// kernel accept has to compute what Bun computes. An optional field that is
// missing is passed in some runs, and one that is `undefined` in others.
import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { concat, eq, implies } from "../../lib/nocap-ts.ts";
import { admit } from "../../src/kernel/check.ts";
import { normalizer } from "../../src/kernel/norm.ts";
import { show } from "../../src/kernel/show.ts";
import { isLiteralTag, isSome, type Term } from "../../src/kernel/term.ts";
import { valuesOf } from "../../src/refute/refute.ts";
import { elaborate } from "../../src/syntax/elaborate.ts";
import { parseModule } from "../../src/syntax/parser.ts";

let seed = 1;
const ri = (n: number): number => {
  seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff;
  return (seed >>> 8) % n;
};
const pick = <T>(xs: readonly T[]): T => xs[ri(xs.length)]!;

const HEAD = `import { concat, eq, implies } from "./nocap-ts.ts";
export type Role = "a" | "b" | "c"
export type Staff = "a" | "b"
export type Other = "c" | "d";
export type Shape = { readonly tag: "a"; readonly role: Role | null } | { readonly tag: "b"; readonly n?: bigint };
export type Rec = { readonly role: Role; readonly boss: Staff | null; readonly note?: string; readonly both?: bigint | null; readonly shape: Shape | null };
`;
const T = ["Role", "Staff", "Other", "string", "bigint", "boolean", "Role | null", "Staff | null", "string | null", "bigint | null", "bigint | undefined", "Role | undefined", "bigint | null | undefined", "Shape", "Shape | null", "Rec", "Rec | null", "boolean | null", '"a" | "d"', "number | null"];
type V = { n: string; t: string };
const lits = ['"a"', '"b"', '"c"', '"d"', '"x"'];
const path = (vs: V[]): string => { const v = pick(vs); const f = v.t.startsWith("Rec") ? pick(["role", "boss", "note", "both", "shape", "shape.tag", "shape.role", "shape.n", "boss", "shape.role"]) : v.t.startsWith("Shape") ? pick(["tag", "role", "n"]) : ""; return f && ri(4) ? `${v.n}.${f}` : v.n; };
const boolE = (d: number, vs: V[]): string => { switch (ri(d <= 0 ? 5 : 11)) {
  case 0: return `${path(vs)} === ${pick([...lits, "null", "undefined"])}`; case 1: return `${path(vs)} !== ${pick([...lits, "null", "undefined"])}`; case 2: return `${path(vs)} === ${path(vs)}`; case 3: return pick(["true", "false"]); case 4: return `eq(${path(vs)}, ${pick([path(vs), ...lits, "null", "undefined"])})`;
  case 5: return `(${boolE(d - 1, vs)} && ${boolE(d - 1, vs)})`; case 6: return `(${boolE(d - 1, vs)} || ${boolE(d - 1, vs)})`; case 7: return `!(${boolE(d - 1, vs)})`; case 8: return `implies(${boolE(d - 1, vs)}, ${boolE(d - 1, vs)})`; case 9: return `eq(${val(d - 1, pick(T), vs)}, ${path(vs)})`; default: return `${val(d - 1, pick(T), vs)} === ${val(d - 1, pick(T), vs)}`; } };
const val = (d: number, t: string, vs: V[]): string => {
  const r = ri(10); const same = vs.filter((v) => v.t === t);
  if (d > 0 && r < 3) return `(${boolE(d - 1, vs)} ? ${val(d - 1, t, vs)} : ${val(d - 1, t, vs)})`;
  if (d > 0 && r === 3) return `(${path(vs)} ?? ${val(d - 1, t, vs)})`;
  if (same.length && r < 7) return pick(same).n; if (r === 7) return path(vs);
  if (t.includes("null") && ri(3) === 0) return "null"; if (t.includes("undefined") && ri(3) === 0) return "undefined";
  if (/Rec/.test(t)) return `{ role: ${val(d - 1, "Role", vs)}, boss: ${val(d - 1, "Staff | null", vs)}${ri(2) ? `, note: ${val(d - 1, "string", vs)}` : ""}${ri(2) ? `, both: ${val(d - 1, "bigint | null | undefined", vs)}` : ""}, shape: ${val(d - 1, "Shape | null", vs)} }`;
  if (/Shape/.test(t)) return ri(2) ? `{ tag: "a", role: ${val(d - 1, "Role | null", vs)} }` : `{ tag: "b"${ri(2) ? `, n: ${val(d - 1, "bigint | undefined", vs)}` : ""} }`;
  if (/Role|Staff|Other|"/.test(t)) return pick(lits); if (/bigint/.test(t)) return pick(["0n", "1n", "2n"]); if (/number/.test(t)) return pick(["0", "-0", "NaN", "1"]); if (/boolean/.test(t)) return boolE(d - 1, vs); return ri(3) ? pick(lits) : `concat(${val(d - 1, "string", vs)}, ${val(d - 1, "string", vs)})`; };
const stmt = (d: number, t: string, vs: V[]): string => { switch (ri(d <= 0 ? 1 : 5)) { case 0: return `return ${val(2, t, vs)};`; case 1: return `if (${boolE(1, vs)}) { ${stmt(d - 1, t, vs)} } ${stmt(d - 1, t, vs)}`; case 2: return `if (${boolE(1, vs)}) { ${stmt(d - 1, t, vs)} } else { ${stmt(d - 1, t, vs)} }`;
  case 3: { const n = `k${d}${ri(1000)}`; const u = pick(T); return `const ${n}${ri(2) ? `: ${u}` : ""} = ${val(2, u, vs)}; ${stmt(d - 1, t, [...vs, { n, t: u }])}`; }
  default: return `switch (${path(vs)}) { ${[...new Set([pick(lits), pick(lits)])].map((l) => `case ${l}: ${stmt(d - 1, t, vs)}`).join(" ")} default: ${stmt(d - 1, t, vs)} }`; } };

const toJs = (t: Term): unknown => {
  if (t.k === "int" || t.k === "bool" || t.k === "str" || t.k === "num") return t.v;
  if (t.k !== "ctor") throw new Error(`not a value: ${show(t)}`);
  if (isLiteralTag(t.tag)) return JSON.parse(t.tag);
  if (t.tag === "?null") return null;
  if (t.tag === "?undefined") return undefined;
  if (isSome(t.tag)) return toJs(t.fields[0]![1]);
  return { ...(t.tag === "" ? {} : { tag: t.tag }), ...Object.fromEntries(t.fields.map(([n, f]) => [n, toJs(f)])) };
};
/** Leaves out some of the fields that are `undefined`. */
const thin = (x: unknown): unknown =>
  x && typeof x === "object" ? Object.fromEntries(Object.entries(x).filter(([, v]) => v !== undefined || ri(2) === 0).map(([k, v]) => [k, thin(v)])) : x;

const api = readFileSync("lib/nocap-ts.ts", "utf8");
const strip = new Bun.Transpiler({ loader: "ts", deadCodeElimination: false, inline: false });

test("what is accepted over string unions and missing values computes what Bun computes", () => {
  let kept = 0;
  for (const start of [1, 2, 3]) {
    seed = start;
    for (let round = 0; round < 60; round++) {
      const fns = Array.from({ length: 20 }, (_, i) => {
        const ps = Array.from({ length: 1 + ri(3) }, (_, j) => ({ n: "pqr"[j]!, t: pick(T) }));
        const t = pick(T);
        return { name: `f${i}`, src: `export const f${i} = (${ps.map((p) => `${p.n}: ${p.t}`).join(", ")}): ${t} => { ${stmt(2, t, ps)} };` };
      });
      const { prog } = admit(elaborate([parseModule("m.ts", HEAD + fns.map((f) => f.src).join("\n")), parseModule("nocap-ts.ts", api)]).prog);
      const good = fns.filter((f) => prog.defs.has(`m.ts:${f.name}`));
      kept += good.length;
      const js = strip.transformSync(good.map((f) => f.src.replace("export const", "const")).join("\n"));
      const mod = new Function("concat", "eq", "implies", `${js}\nreturn { ${good.map((f) => f.name).join(", ")} };`)(concat, eq, implies) as Record<string, (...args: unknown[]) => unknown>;
      for (const f of good) {
        const def = prog.defs.get(`m.ts:${f.name}`)!;
        const lists = def.params!.map((p) => valuesOf(prog, p.type, 4, 40));
        for (let k = 0; k < 20; k++) {
          const args = lists.map(pick);
          const core = toJs(normalizer(prog, new Map(), { fuel: 100_000 }).norm({ k: "app", fn: { k: "ref", name: def.name }, args }));
          const given = args.map((a) => thin(toJs(a)));
          const real = mod[f.name]!(...given);
          if (typeof core !== typeof real || !eq(core, real)) throw new Error(`${f.src}\nfor ${JSON.stringify(given, (_, x) => (typeof x === "bigint" ? `${x}n` : x))}: core gives ${String(core)}, Bun gives ${String(real)}`);
        }
      }
    }
  }
  // Most random programs are ill-typed. Enough must be left for this to mean something.
  expect(kept).toBeGreaterThan(300);
}, 30_000);
