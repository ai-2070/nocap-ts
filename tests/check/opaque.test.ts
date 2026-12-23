// Functions that are not looked into. A law that reaches one is proved for
// whatever it gives, and a false law must not get through that way.
import { expect, test } from "bun:test";
import { check, type CheckOptions } from "../../src/check.ts";

const run = (source: string, options: CheckOptions = {}, more: Record<string, string> = {}) =>
  check(new Map(Object.entries({ "m.ts": `import { auto, axiom, cases, eq, have, hole, implies, law, opaque, prove, refl, rewrite } from "nocap-ts";\n${source}`, ...more })), options);
const statuses = (source: string, options: CheckOptions = {}): Record<string, string> => Object.fromEntries(run(source, options).verdicts.map((v) => [v.law, v.status]));

test("a law holds whatever the functions of JavaScript give, and says which it reaches", () => {
  const r = run(`
export const label = (s: string, n: number): string => (s.trim() === "" ? "none" : \`\${s.trim().toLowerCase()} \${n}\`);
export const decide = (s: string, n: number): { kind: "skip" } | { kind: "send"; text: string } => (s.trim() === "" || n > 3 ? { kind: "skip" } : { kind: "send", text: label(s, n) });
export const few = law((s: string, n: number): boolean => decide(s, n).kind === "skip" || !(n > 3));
export const fewProof = prove(few, () => auto);
`);
  expect(r.ok).toBe(true);
  expect(r.verdicts[0]!.opaque).toEqual([".toLowerCase", ".trim", "String"]);
  expect(r.verdicts[0]!.axioms).toEqual([]);
  // The report shows the law as it is written.
  expect(r.verdicts[0]!.statement).toStartWith("(s: string, n: number) =>");
});

test("nothing is known about what they give, and the search knows what they really give", () => {
  expect(statuses(`
export const idempotent = law((s: string): boolean => s.trim().trim() === s.trim());
export const idempotentProof = prove(idempotent, () => auto);
export const same = law((s: string): boolean => s.trim() === s.trim());
export const sameProof = prove(same, () => refl);
export const none = law((s: string): boolean => s.trim() === s);
export const digits = law((n: number): boolean => \`\${n}\` !== "0.5");
export const order = law((a: string, b: string): boolean => a < b || b < a);
`)).toEqual({
    // True of the real one, but not of every function.
    idempotent: "open",
    same: "proved",
    // No string that is tried by itself has a space around it, so this one is not found to be false.
    none: "open",
    digits: "refuted",
    order: "refuted",
  });
});

test("a false law is not refuted with a function that is not the real one", () => {
  // With a \`trim\` that always gives "a" this would be false.
  expect(statuses('export const t = law((b: boolean): boolean => "".trim() === "" || b);')).toEqual({ t: "open" });
});

const ASSUMED = `
const tidy = (s: string): string => { let out = s; for (const c of s) out += c; return out; };
export const f = (s: string, n: bigint): bigint => (tidy(s) === "" ? 0n : n);
export const assumed = opaque(tidy);
export const t = law((s: string, n: bigint): boolean => f(s, n) === 0n || f(s, n) === n);
export const p = prove(t, () => auto);
`;

test("a function that is declared opaque is listed with every law that reaches it", () => {
  const r = run(ASSUMED);
  expect(r.ok).toBe(true);
  expect(r.verdicts[0]!.axioms.map((a) => [a.kind, a.name, a.file])).toEqual([["opaque", "tidy", "m.ts"]]);
  // Another text of the function is another claim, although the statement is the same.
  expect(run(ASSUMED.replace("out += c", "out = c")).verdicts[0]!.claim).not.toBe(r.verdicts[0]!.claim!);
  const strict = run(ASSUMED, { denyAxioms: true });
  expect([strict.ok, strict.verdicts[0]!.status, strict.verdicts[0]!.diagnostics.map((d) => d.code)]).toEqual([false, "invalid-proof", ["A0004"]]);
  // Without the declaration the law is about something that cannot be read.
  expect(run(ASSUMED.replace("export const assumed = opaque(tidy);\n", "")).verdicts[0]!.status).toBe("unsupported");
});

test("--allow-opaque lets the opaque functions it names through --deny-axioms, and nothing else", () => {
  const allowed = (names: string[]) => run(ASSUMED, { denyAxioms: true, allowOpaque: names });
  for (const names of [["tidy"], ["m.ts:tidy"]]) {
    const r = allowed(names);
    expect([r.ok, r.verdicts[0]!.status]).toEqual([true, "proved"]);
    // It is still an assumption, and still listed.
    expect(r.verdicts[0]!.axioms.map((a) => [a.kind, a.name])).toEqual([["opaque", "tidy"]]);
  }
  const wrong = allowed(["tydi"]);
  expect([wrong.ok, wrong.verdicts[0]!.status, wrong.verdicts[0]!.diagnostics.map((d) => d.code), wrong.diagnostics.map((d) => d.code)]).toEqual([false, "invalid-proof", ["A0004"], ["A0005"]]);
});

test("what cannot be a function of its arguments cannot be opaque", () => {
  const codes = (fn: string): string[] => run(`${fn}\nexport const assumed = opaque(g);\nexport const t = law((s: string): boolean => g(s) === g(s));\nexport const p = prove(t, () => refl);\n`).diagnostics.map((d) => d.code);
  for (const body of ["{ return s + Date.now(); }", "{ if (s === \"\") throw new Error(); return s; }", "{ return s.localeCompare(\"a\") > 0 ? s : \"\"; }", "{ return Math.random() > 0.5 ? s : \"\"; }", "{ console.log(s); return s; }"])
    expect([body, codes(`const g = (s: string): string => ${body};`)]).toEqual([body, ["L0140"]]);
  expect(codes("async function g(s: string): Promise<string> { return s; }")).toEqual(["L0140"]);
  expect(codes("const g = (s: string) => { let x = s; return x; };")).toEqual(["L0140"]);
  expect(codes("const g = (s: string, f: (x: string) => string): string => { let x = f(s); return x; };")).toEqual(["L0140"]);
  expect(run("export const assumed = opaque(1n);\nexport const t = law((b: boolean): boolean => b || !b);\nexport const p = prove(t, () => auto);\n").diagnostics.map((d) => d.code)).toEqual(["L0140"]);
  expect(run("export const list = [opaque(eq)];\nexport const t = law((b: boolean): boolean => b || !b);\nexport const p = prove(t, () => auto);\n").ok).toBe(false);
});

test("an axiom about an opaque function is refused, as it would hold of no other", () => {
  const r = run(`
export const trimmed = axiom((s: string): boolean => s.trim().trim() === s.trim());
export const target = law((b: boolean): boolean => b);
export const p = prove(target, (b) => hole());
`);
  expect(r.diagnostics.map((d) => d.code)).toContain("L0141");
  expect(r.ok).toBe(false);
});

test("a lemma about an opaque function can be used by a law that knows nothing of it, for nothing more than it says", () => {
  expect(statuses(`
export const size = (s: string): bigint => (s.trim() === "" ? 0n : 1n);
export const small = law((s: string): boolean => size(s) <= 1n);
export const smallProof = prove(small, () => auto);
export const uses = law((s: string): boolean => size(s) < 2n);
export const usesProof = prove(uses, (s) => have(size(s) <= 1n, rewrite(small(s), refl), () => auto));
export const target = law((b: boolean): boolean => b);
export const targetProof = prove(target, (b) => have(size("a") === 1n, hole(), () => auto));
`)).toEqual({ small: "proved", uses: "proved", target: "refuted" });
  // The wrong number of arguments is counted as the proof writes them.
  const r = run(`
export const small = law((s: string): boolean => s.trim() === s.trim());
export const smallProof = prove(small, () => refl);
export const t = law((s: string): boolean => s.trim() === s.trim());
export const p = prove(t, (s) => rewrite(small(s, s), refl));
`);
  expect(r.verdicts[1]!.diagnostics[0]!.title).toBe("this law takes 1 argument(s), found 2");
});

test("functions that reach an opaque one are the same functions as values, in constants and in recursion", () => {
  expect(statuses(`
export const clean = (s: string): string => s.trim();
export const NAME = " x ";
export const SHORT = clean(NAME);
export const all = (xs: readonly string[]): readonly string[] => xs.map(clean);
export const count = (xs: readonly string[]): bigint => (xs.length === 0 ? 0n : (clean(xs[0]) === "" ? 0n : 1n) + count(xs.slice(1)));
export const constant = law((b: boolean): boolean => SHORT === NAME.trim());
export const constantProof = prove(constant, () => refl);
export const mapped = law((x: string): boolean => eq(all([x]), [x.trim()]));
export const mappedProof = prove(mapped, () => refl);
export const counted = law((xs: readonly string[]): boolean => count(xs) >= 0n);
export const countedProof = prove(counted, (xs) => cases(xs, { nil: () => refl, cons: ({ head, tail }) => have(count(tail) >= 0n, rewrite(counted(tail), refl), () => auto) }));
export const wrong = law((xs: readonly string[]): boolean => count(xs) <= 1n);
`)).toEqual({ constant: "proved", mapped: "proved", counted: "proved", wrong: "refuted" });
});

test("a schema gives the type that zod infers", () => {
  const typed = (schema: string, body: string): string => {
    const r = run(`import { z } from "zod";\nconst KINDS = ["a", "b"] as const;\nexport const S = ${schema};\nexport type T = z.infer<typeof S>;\nexport type In = z.input<typeof S>;\nexport const t = law(${body});\nexport const p = prove(t, () => auto);`);
    return r.verdicts[0]!.status;
  };
  expect(typed('z.object({ kind: z.enum(KINDS), n: z.number().min(0).optional(), s: z.string().max(3).default("") })', '(x: T): boolean => (x.kind === "a" || x.kind === "b") && (x.n === undefined || typeof x.n === "number") && x.s === x.s')).toBe("proved");
  expect(typed('z.object({ s: z.string().default("") })', "(x: In): boolean => x.s === undefined || x.s === x.s")).toBe("proved");
  expect(typed('z.discriminatedUnion("ok", [z.object({ ok: z.literal(true), v: z.string() }), z.strictObject({ ok: z.literal(false) })])', "(x: T): boolean => (x.ok ? x.v === x.v : true)")).toBe("proved");
  // What changes the value, or is not known, is not guessed at.
  for (const schema of ["z.string().transform((s) => s.length)", "z.looseObject({ a: z.string() })", "z.coerce.number()", "z.object({ a: z.string() }).catchall(z.number())", "y.string()"])
    expect([schema, typed(schema, "(x: T): boolean => true")]).toEqual([schema, "unsupported"]);
});

test("a law kept out by a function says what `opaque` needs of it, and never offers one that has effects", () => {
  const r = run(`import { decide } from "./code.ts";
export const t = law((name: string): boolean => decide(name) !== "");
export const p = prove(t, () => auto);
`, {}, { "code.ts": `const WORDS: readonly string[] = ["a"];
const hidden = (name: string) => {
  let n = 0;
  for (const w of WORDS) if (name.includes(w)) n++;
  return n > 0;
};
export function shown(name: string): boolean {
  for (let i = 0; i < WORDS.length; i += 2) if (name === WORDS[i]) return true;
  return false;
}
export const stamped = (name: string): string => \`\${name}\${Date.now()}\`;
export const decide = (name: string): string => (hidden(name) || shown(name) ? "yes" : stamped(name));
` });
  const top = r.verdicts[0]!.diagnostics.find((d) => d.code === "L0201")!;
  expect(top.help.slice(1)).toEqual([
    "if the law is to hold whatever `hidden` and `shown` give, write `export const assumed = opaque(hidden, shown);` next to the laws. They are then listed as assumptions",
    "for that, first export `hidden` and give it a result type",
  ]);
});
