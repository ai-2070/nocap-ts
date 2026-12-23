// Random programs in ordinary TypeScript: cases told apart by any field, `?.`,
// `||`, conditions that are not booleans, spread, defaults, destructuring,
// template literals, array methods, sets and maps. The front end gives each a meaning of its
// own, so whatever it and the kernel accept has to compute what Bun computes.
import { expect, test } from "bun:test";
import { eq } from "../../lib/nocap-ts.ts";
import { admit } from "../../src/kernel/check.ts";
import { show } from "../../src/kernel/show.ts";
import { CONS, MAP, NIL, SET, caseOf, isLiteralTag, isTupleName, isOpaque, isSome, type Term } from "../../src/kernel/term.ts";
import { canonical } from "../../src/refute/canonical.ts";
import { OK, THROWN } from "../../src/syntax/throws.ts";
import { evaluated, valuesOf } from "../../src/refute/refute.ts";
import { elaborate } from "../../src/syntax/elaborate.ts";
import { parseModule } from "../../src/syntax/parser.ts";

let seed = 1;
const ri = (n: number): number => {
  seed = (Math.imul(seed, 1103515245) + 12345) & 0x7fffffff;
  return (seed >>> 8) % n;
};
const pick = <T>(xs: readonly T[]): T => xs[ri(xs.length)]!;

const HEAD = `import { eq } from "nocap-ts";
export const ROLES = ["a", "b", "c"] as const;
export type Role = (typeof ROLES)[number];
export type Shape = { kind: "box"; size: number; note?: string; label: string } | { kind: "dot"; role: Role; label: string };
export type Result = { ok: true; value: string } | { ok: false; error: Role | null };
export interface Base { id: string; role: Role }
export interface User extends Base { nick?: string; boss: Base | null; tags: string[] }
export type Slim = Pick<User, "id" | "nick">;
export type Loose = Partial<Base>;
export type Both = Shape & { extra: boolean };
export type Release = { tag: string; role: Role };
export type Box = Exclude<Shape, { kind: "dot" }>;
const WORD = /b$/i;
export const NAMES: Readonly<Record<Role, string>> = { a: "Ann", b: "", c: "Cy" };
export const SEEN: ReadonlySet<string> = new Set(["a", "", "b", "a"]);
export const NUMS: ReadonlySet<number> = new Set([0, -0, NaN, 1, 1.0]);
export const SCORE: ReadonlyMap<string, number> = new Map([["a", 1], ["b", -0], ["a", NaN]]);
`;
const FIELDS: Readonly<Record<string, readonly [string, string][]>> = {
  Shape: [["kind", "string"], ["label", "string"], ["size", "number"], ["role", "Role"], ["note", "string | undefined"]],
  Result: [["ok", "boolean"], ["value", "string"], ["error", "Role | null"]],
  Base: [["id", "string"], ["role", "Role"]],
  User: [["id", "string"], ["role", "Role"], ["nick", "string | undefined"], ["boss", "Base | null"], ["tags", "string[]"]],
  Release: [["tag", "string"], ["role", "Role"]],
  Slim: [["id", "string"], ["nick", "string | undefined"]],
  Loose: [["id", "string | undefined"], ["role", "Role | undefined"]],
  Both: [["kind", "string"], ["label", "string"], ["extra", "boolean"]],
  Box: [["kind", "string"], ["label", "string"], ["size", "number"], ["note", "string | undefined"]],
  "{ id: string; n: number }": [["id", "string"], ["n", "number"]],
};
const OBJECTS = Object.keys(FIELDS);
const T = [...OBJECTS, "Role", "string", "number", "boolean", "string | null", "Role | undefined", "User | null", "Base | undefined", "Shape | null", "number | null", "string[]", "Role[]", "User[]", "Base | null | undefined", "string | null | undefined", "ReadonlySet<string>", "ReadonlyMap<string, number>", "readonly [string, number]", "number | undefined"];
/** What functions give: the types with the most ways to be made are in it more often. */
const RESULTS = [...T, "string[]", "string[]", "number", "number", "number", "boolean", "string", "Box", "Box"];
type V = { readonly n: string; readonly t: string };
const base = (t: string): string => t.replace(/ \| (null|undefined)/g, "");
const maybe = (t: string): boolean => t !== base(t);

/** A name, or a field reached from one, with the type that it is meant to have. */
const path = (vs: readonly V[]): V => {
  let v = pick(vs);
  for (let i = 0; i < 2; i++) {
    const fields = FIELDS[base(v.t)];
    if (!fields || ri(4) === 0) break;
    const [f, t] = pick(fields);
    const link = maybe(v.t) ? (ri(6) ? "?." : ".") : ri(12) ? "." : "?.";
    v = { n: `${v.n}${link}${f}`, t: maybe(v.t) && !t.includes("undefined") ? `${t} | undefined` : t };
  }
  return v;
};
const lits = ['"a"', '"b"', '"c"', '""', '"box"', '"d"', '"%"', '"http://x/"'];
const test1 = (d: number, vs: readonly V[]): string => {
  // A number that may be missing, compared as JavaScript compares `undefined`.
  const loose = vs.filter((v) => v.t === "number | undefined" && !v.n.includes("?."));
  if (d > 0 && loose.length && ri(6) === 0) return `${pick(loose).n}! ${pick([">", "<", ">=", "<="])} ${val(d - 1, "number", vs)}`;
  const p = path(vs);
  switch (d > 0 && ri(3) === 0 ? 10 + ri(6) : ri(d <= 0 ? 7 : 19)) {
    case 0: return p.n;
    case 1: return `!${p.n}`;
    case 2: return `${p.n} ${pick(["===", "!=="])} ${pick(lits)}`;
    case 3: return `${p.n} ${pick(["==", "!="])} ${pick(["null", "undefined"])}`;
    case 4: return `${p.n} ${pick(["===", "!=="])} ${pick(["null", "undefined", "true", "false", path(vs).n])}`;
    case 5: return `${p.n}.length ${pick(["===", "!==", ">"])} 0`;
    case 6: return `${p.n} ${pick(["<", ">=", "==="])} ${pick(["0", "1", "0.5"])}`;
    case 7: return `(${test1(d - 1, vs)} && ${test1(d - 1, vs)})`;
    case 8: return `(${test1(d - 1, vs)} || ${test1(d - 1, vs)})`;
    case 9: return `!(${test1(d - 1, vs)})`;
    case 10: return `(ROLES as readonly string[]).includes(${val(d - 1, "string", vs)})`;
    case 11: return `${val(d - 1, "string[]", vs)}.${pick(["some", "every"])}((s) => ${test1(d - 1, [...vs, { n: "s", t: "string" }])})`;
    case 12: return `eq(${val(d - 1, p.t, vs)}, ${p.n})`;
    case 14: return `${val(d - 1, "string", vs)} ${pick(["<", ">", "<=", ">="])} ${val(d - 1, "string", vs)}`;
    case 15: return pick([`/^[a-c]x?/.test(${val(d - 1, "string", vs)})`, `WORD.test(${val(d - 1, "string", vs)})`, `${val(d - 1, "string", vs)}.${pick(["startsWith", "endsWith", "includes"])}(${pick(lits)})`, `${val(d - 1, "string", vs)}.startsWith(${val(d - 1, "string", vs)})`, `Number.${pick(["isInteger", "isFinite", "isNaN", "isSafeInteger"])}(${val(d - 1, "number", vs)})`]);
    case 17:
    case 18: {
      const maybe = vs.filter((v) => v.t === "number | undefined" && !v.n.includes("?."));
      return maybe.length ? `${pick(maybe).n}! ${pick(["<", ">=", ">", "<=", ">", "<"])} ${val(d - 1, "number", vs)}` : `${val(d - 1, "number | undefined", vs)} ${pick(["===", "!=="])} ${val(d - 1, "number | undefined", vs)}`;
    }
    case 16: return pick([`${val(d - 1, "ReadonlySet<string>", vs)}.has(${val(d - 1, "string", vs)})`, `${val(d - 1, "ReadonlyMap<string, number>", vs)}.has(${val(d - 1, "string", vs)})`, `NUMS.has(${val(d - 1, "number", vs)})`, `new Set([${val(d - 1, "number", vs)}, ${val(d - 1, "number", vs)}]).has(${val(d - 1, "number", vs)})`, `eq(${val(d - 1, "ReadonlySet<string>", vs)}, ${val(d - 1, "ReadonlySet<string>", vs)})`]);
    case 13: return `${val(d - 1, "User[]", vs)}.some(({ role, nick = "z" }) => ${test1(d - 1, [...vs.filter((v) => v.n !== "role" && v.n !== "nick"), { n: "role", t: "Role" }, { n: "nick", t: "string" }])})`;
    default: return `(${p.n}) ${pick(["===", "!=="])} ${val(d - 1, p.t, vs)}`;
  }
};
const val = (d: number, t: string, vs: readonly V[]): string => {
  const same = vs.filter((v) => v.t === t);
  const r = ri(14);
  const AT: readonly V[] = [...vs, { n: "s", t: "string" }, { n: "i", t: "number" }];
  const go2 = (u: string): string => val(d - 1, u, vs);
  if (d > 0 && r < 2) return `(${test1(d - 1, vs)} ? ${val(d - 1, t, vs)} : ${val(d - 1, t, vs)})`;
  if (d > 0 && r === 2) return `(${path(vs).n} ?? ${val(d - 1, t, vs)})`;
  if (d > 0 && r === 3) return `(${path(vs).n} || ${val(d - 1, t, vs)})`;
  if (same.length && r < 8) return pick(same).n;
  if (base(t) === "readonly [string, number]" && (t === base(t) || ri(2))) return d <= 0 ? '["a", -0]' : pick([`[${go2("string")}, ${go2("number")}]`, `[${go2("string")}, ${go2("number")}] as readonly [string, number]`]);
  if (base(t) === "ReadonlySet<string>" && (t === base(t) || ri(2))) return d <= 0 ? pick(["SEEN", "new Set<string>()"]) : pick([`new Set(${val(d - 1, "string[]", vs)})`, `new Set([...${val(d - 1, t, vs)}, ${val(d - 1, "string", vs)}])`, `new Set(${val(d - 1, t, vs)})`, "SEEN"]);
  if (base(t) === "ReadonlyMap<string, number>" && (t === base(t) || ri(2))) return d <= 0 ? pick(["SCORE", "new Map<string, number>()"]) : pick([`new Map(${val(d - 1, "string[]", vs)}.map((s) => [s, ${val(d - 1, "number", [...vs, { n: "s", t: "string" }])}]))`, `new Map([[${val(d - 1, "string", vs)}, ${val(d - 1, "number", vs)}], ["a", 2]])`, "SCORE"]);
  if (r === 8) return path(vs).n;
  if (/^readonly \[|^Readonly/.test(base(t))) return t.includes("null") ? "null" : "undefined";
  if (t.includes("null") && ri(3) === 0) return "null";
  if (t.includes("undefined") && ri(3) === 0) return "undefined";
  const b = base(t);
  const go = (u: string): string => val(d - 1, u, vs);
  switch (b) {
    case "Role": return pick(['"a"', '"b"', '"c"', '("b" as const)', "ROLES[0]"]);
    case "number": return pick([pick(["0", "1", "-0", "NaN", "2.5"]), d > 0 ? pick([`${go("string[]")}.indexOf(${go("string")})`, `${go("string[]")}.findIndex((s) => ${test1(d - 1, [...vs, { n: "s", t: "string" }])})`, `${go("string[]")}.findIndex((s, i) => ${test1(d - 1, AT)})`, `(${go("string[]")}.some((s, i) => i === 1 ${pick(["||", "&&"])} ${test1(d - 1, AT)}) ? 1 : 0)`, `(${go("string[]")}.every((s, i) => i === 1 ${pick(["||", "&&"])} ${test1(d - 1, AT)}) ? 1 : 0)`, `(${go("string[]")}.find((s, i) => i > 0 && ${test1(d - 1, AT)}) ?? "").length`, `${go("string[]")}.map((s, i) => i).${pick(["length", "indexOf(1)"])}`, `[0, NaN, ${go("number")}, 1].indexOf(${go("number")})`]) : "3", d > 0 ? `${go("readonly [string, number]")}[1]` : "9", d > 0 ? pick([`${go("readonly [string, number]")}[1]`, `${go("readonly [string, number]")}[1]`, `${go("readonly [string, number]")}.length`]) : "8", d > 0 ? pick([`${go("ReadonlySet<string>")}.size`, `${go("ReadonlyMap<string, number>")}.size`, `(${go("ReadonlyMap<string, number>")}.get(${go("string")}) ?? ${go("number")})`, `[...${go("ReadonlyMap<string, number>")}.values()].length`]) : "6", d > 0 ? pick([`${go("string")}.length`, `${go("string")}.indexOf("b")`, `Number(${go("string")})`, `parseInt(${go("string")}, 10)`]) : "7", d > 0 ? `${go("string[]")}.length` : "3", d > 0 ? `${go("string[]")}.reduce((n: number, s) => ${val(d - 1, "number", [...vs.filter((v) => v.n !== "n" && v.n !== "s"), { n: "n", t: "number" }, { n: "s", t: "string" }])}, ${go("number")})` : "4", d > 0 ? `${go("Role[]")}.reduce((n, s) => (s === "a" ? n + 1 : n), ${go("number")})` : "5", d > 0 ? `(${go("number")} + ${go("number")})` : "1"]);
    case "boolean": return d > 0 ? pick([test1(d - 1, vs), "true", "false"]) : "true";
    case "string":
      if (d <= 0) return pick(lits);
      return pick([pick(lits), `(${go("string[]")}.find((s, i) => ${test1(d - 1, AT)}) ?? "z")`, `${go("readonly [string, number]")}[0]`, `("a" as Role)`, `\`x\${${go(pick(["string", "Role", "boolean", "string | null"]))}}\\n\${${go("string")}}\``, `(${go("string")} + ${go(pick(["string", "Role", "boolean", "number", "number | null"]))})`, `${go("string")}.${pick(["trim()", "toUpperCase()", "slice(1)", "slice(-1)", "slice(0, 2)", "replace(\"a\", \"$&!\")", "replace(/[ab]/g, \"-\")", "padStart(3, \"0\")", "charAt(0)"])}`, `\`n\${${go("number")}}\``, `(${go("number")}).toFixed(1)`, `NAMES[${go("Role")}]`, `NAMES[${go("Role")}]`, `${go("string[]")}.join(${pick(lits)})`, ri(3) ? pick(lits) : pick([`${pick(["decodeURIComponent", "encodeURIComponent"])}(${go("string")})`, `new URL(${go("string")}).${pick(["hostname", "pathname", "href", "protocol"])}`])]);
    case "string[]":
      if (d <= 0) return pick(["[]", '["a"]', '["", "b"]']);
      return pick([`[...${go("ReadonlySet<string>")}]`, `[...${go("ReadonlyMap<string, number>")}.keys()]`, `[${go("string")}, ...${go("string[]")}]`, `[...${go("string[]")}, ${go("string")}]`, `${go("string[]")}.map((s) => ${val(d - 1, "string", [...vs, { n: "s", t: "string" }])})`, `${go("string[]")}.filter((s) => ${test1(d - 1, [...vs, { n: "s", t: "string" }])})`, `${go("User[]")}.map((u) => ${val(d - 1, "string", [...vs, { n: "u", t: "User" }])})`, `${go("string[]")}.concat(${go("string[]")})`, `${go("string[]")}.slice(1)`, `${go("string[]")}.map((s, i) => ${val(d - 1, "string", AT)})`, `${go("string[]")}.filter((s, i) => ${test1(d - 1, AT)})`, `${go("string[]")}.flatMap((s, i) => i > ${pick(["0", "1"])} ? [] : [${val(d - 1, "string", AT)}])`, `${go("string[]")}.slice(${pick(["", "0", "2", "2", "2", "0, 2", "1, 2", "1, 3", "2, 1", "0, 0"])})`, `${go("string[]")}.filter(Boolean)`, `${go("string")}.split(${pick(['"a"', '""', "/x|b/"])})`, `${go("string[]")}.flatMap((s) => [s, ${go("string")}])`]);
    case "Role[]": return pick(["[]", '["a", "b"]', `[${val(d - 1, "Role", vs)}]`]);
    case "User[]": return pick(["[]", `[${val(d - 1, "User", vs)}]`, `[${val(d - 1, "User", vs)}, ${val(d - 1, "User", vs)}]`]);
    default:
  }
  // An object, now and then out of another one.
  const whole = vs.filter((v) => v.t === b);
  const given = (fields: readonly [string, string][]): string => fields.filter(([, u]) => !u.includes("undefined") || ri(2)).map(([f, u]) => `${f}: ${val(d - 1, u, vs)}`).join(", ");
  if (whole.length && ri(2)) {
    const some = given([pick(FIELDS[b]!.filter(([f]) => f !== "kind" && f !== "ok"))]);
    return ri(2) ? `{ ...${pick(whole).n}, ${some} }` : `{ ${some}${some ? ", " : ""}...${pick(whole).n} }`;
  }
  if (b === "Shape" || b === "Both") {
    const extra = b === "Both" ? `, extra: ${val(d - 1, "boolean", vs)}` : "";
    return ri(2) ? `{ kind: "box", size: ${val(d - 1, "number", vs)}, label: ${val(d - 1, "string", vs)}${ri(2) ? `, note: ${val(d - 1, "string | undefined", vs)}` : ""}${extra} }` : `{ kind: "dot", role: ${val(d - 1, "Role", vs)}, label: ${val(d - 1, "string", vs)}${extra} }`;
  }
  if (b === "Box") {
    // A shape that a test has narrowed to a box is one.
    const shapes = vs.filter((v) => v.t === "Shape" && !v.n.includes("?."));
    const made = `{ kind: "box", size: ${val(d - 1, "number", vs)}, label: ${val(d - 1, "string", vs)} }`;
    const shape = shapes.length ? pick(shapes).n : null;
    return shape ? `(${shape}.kind === "box" ? ${shape} : ${made})` : made;
  }
  if (b === "Result") return ri(2) ? `{ ok: true, value: ${val(d - 1, "string", vs)} }` : `{ ok: false, error: ${val(d - 1, "Role | null", vs)} }`;
  if (b === "Base" && ri(3) === 0) return `{ ${ri(2) ? `id: ${val(d - 1, "string", vs)}, ` : ""}...${val(d - 1, "Loose", vs)}, role: ${val(d - 1, "Role", vs)} }`;
  if (b === "User" && ri(3) === 0) return `{ ...${val(d - 1, "Base", vs)}, boss: ${val(d - 1, "Base | null", vs)}, tags: ${val(d - 1, "string[]", vs)} }`;
  return `{ ${given(FIELDS[b]!)} }`;
};
let names = 0;
const stmt = (d: number, t: string, vs: readonly V[]): string => {
  const p = path(vs);
  switch (ri(d <= 0 ? 1 : 12)) {
    case 1: return `if (${test1(1, vs)}) { ${stmt(d - 1, t, vs)} } ${stmt(d - 1, t, vs)}`;
    case 2: {
      // A name that may be missing, ruled out on one of two ways only: what follows is read on both.
      const maybes = vs.filter((v) => maybe(v.t) && !v.n.includes("."));
      if (maybes.length && ri(3) === 0) {
        const m = pick(maybes);
        const gone = m.t.includes("undefined") ? "undefined" : "null";
        return `if (${test1(0, vs)} && ${m.n} ${pick(["===", "=="])} ${gone}) return ${val(1, t, vs)}; ${stmt(d - 1, t, vs)}`;
      }
      return `if (${test1(1, vs)}) ${ri(3) ? `return ${val(1, t, vs)}` : `throw new ${pick(["Error", "RangeError"])}(${val(0, "string", vs)})`}; ${stmt(d - 1, t, vs)}`;
    }
    case 3: {
      const n = `k${names++}`;
      const u = pick(T);
      return `const ${n}${ri(2) ? `: ${u}` : ""} = ${val(2, u, vs)}; ${stmt(d - 1, t, [...vs, { n, t: u }])}`;
    }
    case 4: {
      const objects = vs.filter((v) => FIELDS[v.t] && !["Shape", "Result"].includes(v.t));
      if (!objects.length) return `return ${val(2, t, vs)};`;
      const o = pick(objects);
      const [f, u] = pick(FIELDS[o.t]!);
      const n = `k${names++}`;
      return `const { ${f}: ${n}${u.includes("undefined") && ri(2) ? ` = ${val(0, base(u), vs)}` : ""} } = ${o.n}; ${stmt(d - 1, t, [...vs, { n, t: u }])}`;
    }
    case 8: {
      // A loop that may leave early.
      const x = `k${names++}`;
      if (ri(2)) {
        // One that counts, through a name.
        const xs = `k${names++}`;
        const n = `k${names++}`;
        const inner = [...vs, { n: x, t: "number" }, { n: `${xs}[${x}]`, t: "string" }, { n: `${xs}[${x}]`, t: "string" }, { n: xs, t: "string[]" }, { n, t: "number" }];
        const body = pick([`if (${test1(1, inner)}) continue; ${n} += ${x};`, `if (${test1(1, inner)}) break; ${n} = ${x};`, `${n} += (${xs}[${x} + 1] ?? "none").length;`, `if (${xs}.some((${pick(["s", xs])}) => ${xs}[${x}] === ${pick(lits)})) ${n} += 1;`, `if (${test1(1, inner)}) return ${val(1, t, inner)};`]);
        return `const ${xs} = ${val(1, "string[]", vs)}; let ${n} = 0; for (let ${x} = 0; ${x} < ${xs}.length; ${pick([`${x}++`, `++${x}`, `${x} += 1`])}) { ${body} } ${stmt(d - 1, t, [...vs, { n, t: "number" }, { n: xs, t: "string[]" }])}`;
      }
      const inner = [...vs, { n: x, t: "string" }];
      const exit = pick([`if (${test1(1, inner)}) continue;`, `if (${test1(1, inner)}) break;`, ""]);
      return `for (const ${x} of ${val(1, "string[]", vs)}) { ${exit} if (${test1(1, inner)}) return ${val(1, t, inner)}; } ${stmt(d - 1, t, vs)}`;
    }
    case 9: {
      // A set and a map filled in by a loop, read through their methods.
      const [acc, m, x] = [`k${names++}`, `k${names++}`, `k${names++}`];
      const inner = [...vs, { n: x, t: "string" }];
      const body = pick([`if (${test1(1, inner)}) ${acc}.add(${val(1, "string", inner)});`, `${acc}.add(${x}); ${m}.set(${x}, (${m}.get(${x}) ?? 0) + ${val(1, "number", inner)});`, `if (${test1(1, inner)}) break; ${acc}.delete(${x}); ${acc}.add(${val(1, "string", inner)});`]);
      const seen = [{ n: `[...${acc}]`, t: "string[]" }, { n: `${acc}.size`, t: "number" }, { n: `[...${m}.keys()]`, t: "string[]" }, { n: `${m}.size`, t: "number" }, { n: `${acc}.has("a")`, t: "boolean" }];
      return `const ${acc} = new Set<string>(); const ${m} = new Map<string, number>(); for (const ${x} of ${val(1, "string[]", vs)}) { ${body} } ${stmt(d - 1, t, [...vs, ...seen])}`;
    }
    case 6: {
      const n = `k${names++}`;
      const m = `k${names++}`;
      // Past the end of an array there is `undefined`: a number that may be missing.
      if (ri(3) === 0) return `const [${n}] = ${val(1, "string[]", vs)}.map((s) => s.length); ${stmt(d - 1, t, [...vs, { n, t: "number | undefined" }])}`;
      return ri(2)
        ? `const [${n}, ${m}] = ${val(2, "readonly [string, number]", vs)}; ${stmt(d - 1, t, [...vs, { n, t: "string" }, { n: m, t: "number" }])}`
        : `const [${n} = ${pick(lits)}, , ...${m}] = ${val(2, "string[]", vs)}; ${stmt(d - 1, t, [...vs, { n, t: "string" }, { n: m, t: "string[]" }])}`;
    }
    case 5: {
      const shapes = vs.filter((v) => v.t === "Shape");
      const s = shapes.length ? `${pick(shapes).n}.kind` : p.n;
      return `switch (${s}) { case ${shapes.length ? '"box"' : pick(lits)}: ${stmt(d - 1, t, vs)} ${ri(2) && shapes.length ? `case "dot":` : "default:"} ${stmt(d - 1, t, vs)} }`;
    }
    case 10: {
      // A `let` that a `try` may give a value, and a `catch` another.
      const n = `k${names++}`;
      if (ri(4) === 0) return `try { return ${val(1, t, vs)}; } catch { ${stmt(d - 1, t, vs)} }`;
      const into = pick([`${n} = ${val(0, "string", vs)};`, `${n} = decodeURIComponent(${val(0, "string", vs)});`, `${n} += new URL(${val(0, "string", vs)}).hostname;`]);
      const out = pick([`${n} = ${pick(lits)};`, `return ${val(0, t, vs)};`]);
      return `let ${n}${ri(2) ? ": string" : ""} = ${pick(lits)}; try { ${into} ${ri(3) ? "" : `if (${n} === ${pick(lits)}) return ${val(0, t, vs)};`} } catch { ${out} } ${stmt(d - 1, t, [...vs, { n, t: "string" }])}`;
    }
    case 11: {
      // A `let` that a loop changes.
      const [n, x] = [`k${names++}`, `k${names++}`];
      const inner = [...vs, { n: x, t: "string" }, { n, t: "number" }];
      const body = pick([`${n} += ${x}.length;`, `if (${x} === ${pick(lits)}) ${n} = ${val(0, "number", inner)};`, `${n} = ${n} + 1; if (${x} === ${pick(lits)}) break;`, `try { ${n} += decodeURIComponent(${x}).length; } catch { continue; }`, `if (${x} === ${pick(lits)}) throw new Error(${x}); ${n} += 1;`]);
      return `let ${n} = ${pick(["0", "1", "-0"])}; for (const ${x} of ${pick(['["a", "%", "b"]', "[]", '["%41", ""]', ...vs.filter((v) => v.t === "string[]").map((v) => v.n)])}) { ${body} } ${stmt(d - 1, t, [...vs, { n, t: "number" }])}`;
    }
    default: return `return ${val(2, t, vs)};`;
  }
};
/** What a function comes to that throws: never a value. */
const THREW = Symbol("threw");

const toJs = (t: Term): unknown => {
  if (t.k === "int" || t.k === "bool" || t.k === "str" || t.k === "num") return t.v;
  if (t.k !== "ctor") throw new Error(`not a value: ${show(t)}`);
  if (t.tag === OK) return toJs(t.fields[0]![1]);
  if (t.tag === THROWN) return THREW;
  if (isLiteralTag(t.tag)) return JSON.parse(t.tag);
  if (t.tag === "?null") return null;
  if (t.tag === "?undefined") return undefined;
  if (isSome(t.tag)) return toJs(t.fields[0]![1]);
  if (t.tag === NIL) return [];
  if (isTupleName(t.tag)) return t.fields.map(([, f]) => toJs(f));
  if (t.tag === SET) return new Set(toJs(t.fields[0]![1]) as unknown[]);
  if (t.tag === MAP) {
    const values = toJs(t.fields[1]![1]) as unknown[];
    return new Map((toJs(t.fields[0]![1]) as unknown[]).map((k, i) => [k, values[i]]));
  }
  if (t.tag === CONS) return [toJs(t.fields.find(([n]) => n === "head")![1]), ...(toJs(t.fields.find(([n]) => n === "tail")![1]) as unknown[])];
  const { field, value } = caseOf(t.tag);
  return { ...(t.tag === "" ? {} : { [field]: value }), ...Object.fromEntries(t.fields.map(([n, f]) => [n, toJs(f)])) };
};
/** Leaves out some of the fields that are `undefined`. */
const thin = (x: unknown): unknown =>
  Array.isArray(x) ? x.map(thin) : x instanceof Set || x instanceof Map ? x : x && typeof x === "object" ? Object.fromEntries(Object.entries(x).filter(([, v]) => v !== undefined || ri(2) === 0).map(([k, v]) => [k, thin(v)])) : x;

const strip = new Bun.Transpiler({ loader: "ts", deadCodeElimination: false, inline: false });

const SEEDS = (process.env["ORDINARY_SEEDS"] ?? "1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16").split(",").map(Number);

test("what is accepted of ordinary TypeScript computes what Bun computes", () => {
  let kept = 0;
  const used = new Map<string, number>();
  for (const start of SEEDS) {
    seed = start;
    for (let round = 0; round < 40; round++) {
      const fns = Array.from({ length: 20 }, (_, i) => {
        const ps = Array.from({ length: 1 + ri(3) }, (_, j) => ({ n: "pqr"[j]!, t: pick(T) }));
        const t = pick(RESULTS);
        // The last parameter may be left out, or have a default.
        const last = ri(4);
        const head = ps.map((p, j) => (j < ps.length - 1 || last > 1 ? `${p.n}: ${p.t}` : last === 0 && !p.t.includes("undefined") ? `${p.n}?: ${p.t}` : `${p.n}: ${p.t} = ${val(1, p.t, ps.slice(0, j).length ? ps.slice(0, j) : [{ n: "ROLES", t: "string[]" }])}`)).join(", ");
        const scope = ps.map((p, j) => (j === ps.length - 1 && last === 0 && !p.t.includes("undefined") ? { n: p.n, t: `${p.t} | undefined` } : p));
        const body = stmt(3, t, scope);
        // A loop or a `try` is read as a function of its own, which needs the result type.
        return { name: `f${i}`, src: `export const f${i} = (${head})${ri(5) || /try \{|for \(const/.test(body) ? `: ${t}` : ""} => { ${body} };` };
      });
      const { prog } = admit(elaborate([parseModule("m.ts", HEAD + fns.map((f) => f.src).join("\n"))]).prog);
      const good = fns.filter((f) => prog.defs.has(`m.ts:${f.name}`));
      kept += good.length;
      const js = strip.transformSync([...HEAD.split("\n").filter((l) => /^(export )?const/.test(l)), ...good.map((f) => f.src)].join("\n").replaceAll("export const", "const"));
      const mod = new Function("eq", `${js}\nreturn { ${good.map((f) => f.name).join(", ")} };`)(eq) as Record<string, (...args: unknown[]) => unknown>;
      for (const f of good) {
        for (const what of ["?.", "??", " || ", "...", "`", ".map(", ".filter(", ".some(", ".every(", ".join(", ".includes(", ".reduce(", ".concat(", ".flatMap(", ".slice(1)", ".slice(0, 2)", ".map((s, i)", ".filter((s, i)", ".flatMap((s, i)", ".findIndex((s, i)", ".some((s, i)", ".every((s, i)", ".find((s, i)", ".slice(2)", ".findIndex(", "].indexOf(", ".indexOf(", ".length", "const {", "switch", "== null", "NAMES[", ".trim()", ".test(", ".split(", ".replace(", "Number", "parseInt", ".toFixed(", ".startsWith(", "!p", "({ role", ", ...", "{ ...", ".has(", "new Set", "new Map", ".get(", ".size", ".keys()", ".values()", "! <", "! >", "for (const", "for (let", "continue;", "break;", ".add(", ".set(", "[0]", "[1]", "const [", " as Role", " as readonly", "decodeURIComponent(", "new URL(", "try {", "let ", " += ", '.kind === "box" ? ', "throw new", ".filter(Boolean)", " && ", ".tag"]) if (f.src.includes(what)) used.set(what, (used.get(what) ?? 0) + 1);
        const def = prog.defs.get(`m.ts:${f.name}`)!;
        // Opaque functions are parameters of what reaches them. The search for counterexamples knows what they really give.
        const lists = def.params!.filter((p) => !isOpaque(p.name)).map((p) => valuesOf(prog, p.type, 4, 40));
        const opaque = def.params!.filter((p) => isOpaque(p.name)).map((p): Term => ({ k: "var", name: p.name }));
        for (let k = 0; k < 16; k++) {
          // A set or a map that JavaScript could not have is no input to try.
          const made = lists.map(pick).map(canonical);
          if (made.some((a) => a === null)) continue;
          const args = made as Term[];
          const core = toJs(evaluated(prog, { fuel: 400_000 }, { k: "app", fn: { k: "ref", name: def.name }, args: [...args, ...opaque] }, new Map()).value);
          const given = args.map((a) => thin(toJs(a)));
          let real: unknown;
          try {
            real = mod[f.name]!(...given);
          } catch {
            real = THREW;
          }
          const text = (x: unknown): string => JSON.stringify(x, (_, v: unknown) => (v instanceof Set ? { set: [...v] } : v instanceof Map ? { map: [...v] } : v === THREW ? "(threw)" : v));
          const same = core === THREW || real === THREW ? core === real : typeof core === typeof real && eq(core, real);
          if (!same) throw new Error(`${f.src}\nfor ${text(given)}: core gives ${text(core)}, Bun gives ${text(real)}`);
        }
      }
    }
  }
  if (process.env["ORDINARY_SEEDS"]) console.log(kept, Object.fromEntries(used));
  // Most random programs are ill-typed. Enough must be left for this to mean something.
  expect(kept).toBeGreaterThan(SEEDS.length * 80);
  // Each construct has to be in some of them. Seeds given by hand are for a longer look.
  if (!process.env["ORDINARY_SEEDS"]) expect([...used].filter(([, n]) => n < 2).map(([what]) => what)).toEqual([]);
  expect(used.size).toBeGreaterThan(18);
}, 60_000);
