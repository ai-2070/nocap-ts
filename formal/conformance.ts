// Does the Lean model decide what the TypeScript kernel decides?
//
// The soundness theorem is about the model in TsProof/. This script runs the
// model, compiled, next to the real kernel and compares the answers on the
// examples, the corpus, the known attacks, and random changes to all of them:
//   prog   is the whole program accepted?
//   law    is the statement well typed?
//   proof  is the proof accepted, and which laws does it rely on?
//   verify which laws of the input are proved, and on which axioms do they rest?
//   norm   what is the normal form, and how many steps did it take?
//   induction, names   are these small proofs accepted?
//   recursion   do these random functions terminate?
//   arith, subst, replace, number   the same for these functions alone, on random terms
//
//   cd formal && lake build conform && bun conformance.ts [cases] [seed]
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { expand } from "../src/auto.ts";
import { check } from "../src/check.ts";
import { admit, checkLawProof, checkProgram, checkStatement } from "../src/kernel/check.ts";
import { decideArith } from "../src/kernel/arith.ts";
import { groupOf } from "../src/kernel/terminate.ts";
import { OutOfFuel, normalizer } from "../src/kernel/norm.ts";
import type { Proof } from "../src/kernel/proof.ts";
import { show } from "../src/kernel/show.ts";
import { replaceAll, sortFields, subst, tInt, type Ctor, type DataDecl, type LawDecl, type NumOp, type PrimOp, type Program, type Term, type Type } from "../src/kernel/term.ts";
import { Reject } from "../src/syntax/ast.ts";
import { elaborate, resolutionKey } from "../src/syntax/elaborate.ts";
import { importsOf, parseModule } from "../src/syntax/parser.ts";
import { elaborateProof } from "../src/syntax/proofs.ts";

const COUNT = Number(process.argv[2] ?? 4000);
const SEED = Number(process.argv[3] ?? 1);
const NORM_FUEL = 20_000;

// ---- inputs ---------------------------------------------------------------

type Entry = { readonly law: LawDecl; readonly names: readonly string[]; readonly proof: Proof };
type Case = { readonly from: string; readonly prog: Program; readonly laws: readonly LawDecl[]; readonly entries: readonly Entry[]; readonly verify: { readonly ask: unknown; readonly expected: unknown } | null };

const root = join(import.meta.dir, "..");

/** The 64 bits of a number, with one pattern for `NaN`. */
const bits = (v: number): string => (Number.isNaN(v) ? 0x7ff8000000000000n : new BigUint64Array(new Float64Array([v]).buffer)[0]!).toString();

const termOut = (t: Term): unknown => {
  switch (t.k) {
    case "num":
      return { k: "num", v: bits(t.v) };
    case "var":
    case "ref":
      return { k: t.k, name: t.name };
    case "int":
      return { k: "int", v: String(t.v) };
    case "bool":
      return { k: "bool", v: t.v };
    case "str":
      return { k: "str", v: [...Array(t.v.length)].map((_, i) => t.v.charCodeAt(i)) };
    case "ctor":
      return { k: "ctor", tag: t.tag, fields: t.fields.map(([n, f]) => [n, termOut(f)]) };
    case "lam":
      return { k: "lam", params: t.params, body: termOut(t.body) };
    case "app":
      return { k: "app", fn: termOut(t.fn), args: t.args.map(termOut) };
    case "prim":
      return { k: "prim", op: t.op, args: t.args.map(termOut) };
    case "if":
      return { k: "if", cond: termOut(t.cond), then: termOut(t.then), else: termOut(t.else) };
    case "match":
      return { k: "match", scrut: termOut(t.scrut), arms: t.arms.map((a) => ({ tag: a.tag, binders: a.binders, body: termOut(a.body) })) };
    case "let":
      return { k: "let", name: t.name, ...(t.type ? { type: t.type } : {}), value: termOut(t.value), body: termOut(t.body) };
  }
};
const proofOut = (p: Proof): unknown => {
  switch (p.k) {
    case "rewrite":
      return { k: "rewrite", back: p.back, fact: p.fact.k === "hyp" ? { k: "hyp", name: p.fact.name } : { k: "law", name: p.fact.name, args: p.fact.args.map(termOut) }, then: proofOut(p.then) };
    case "have":
      return { k: "have", claim: termOut(p.claim), by: proofOut(p.by), hyp: p.hyp, then: proofOut(p.then) };
    case "cases":
      // An arm with a plain name for its pattern is always an error; a case that does not exist is one too.
      return { k: "cases", scrut: termOut(p.scrut), arms: p.arms.map((a) => ({ tag: a.whole === undefined ? a.tag : "?", binders: a.binders, hyp: a.hyp ?? null, body: proofOut(a.body) })) };
    default:
      return { k: p.k };
  }
};
const lawOut = (l: LawDecl) => ({ name: l.name, params: l.params, body: termOut(l.body) });
const progOut = (p: Program) => ({
  datas: [...p.datas.values()].map((d) => ({ name: d.name, tparams: d.tparams, ctors: d.ctors.map((c) => ({ tag: c.tag, fields: c.fields, taken: c.from !== undefined })), includes: d.includes ?? [] })),
  defs: [...p.defs.values()].map((d) => ({ name: d.name, tparams: d.tparams, params: d.params, result: d.result, body: termOut(d.body) })),
});

type Files = { readonly files: Map<string, string>; readonly resolutions: Map<string, string> };
/** Reads a file and what it imports. nocap-ts's own packages are the folders of this repository. */
const load = (entry: string): Files => {
  const files = new Map<string, string>();
  const resolutions = new Map<string, string>();
  const visit = (path: string): void => {
    if (files.has(path)) return;
    const text = readFileSync(path, "utf8");
    files.set(path, text);
    for (const spec of importsOf(path, text)) {
      if (spec === "nocap-ts") continue;
      if (spec.startsWith(".")) visit(join(dirname(path), spec));
      else {
        const found = join(root, spec.replace(/^nocap-ts\//, ""));
        resolutions.set(resolutionKey(path, spec), found);
        visit(found);
      }
    }
  };
  visit(entry);
  return { files, resolutions };
};

const read = (from: string, { files, resolutions }: Files): Case => {
  const e = elaborate([...files].map(([file, text]) => parseModule(file, text)), resolutions);
  const axioms = e.laws.filter((l) => l.axiom).map((l) => l.decl);
  const laws = new Map(e.laws.map((l) => [l.decl.name, l.decl] as const));
  const entries: Entry[] = [];
  for (const p of e.proofs) {
    const law = laws.get(e.world.lawRef(p.file, p.law) ?? "");
    if (!law) continue;
    try {
      const { names, proof: written, autos } = elaborateProof(e.world, p, law);
      const { proof } = expand({ prog: admit(e.prog).prog, laws, law, names }, written, autos);
      entries.push({ law, names, proof });
    } catch (x) {
      if (!(x instanceof Reject)) throw x;
    }
  }
  // The whole run. Left out: files with a false axiom, which only the TypeScript looks for.
  const report = check(files, { resolutions });
  const verify = report.axioms.some((a) => a.status === "refuted") ? null : {
    ask: { q: "verify", prog: progOut(admit(e.prog).prog), laws: e.laws.filter((l) => !l.axiom).map((l) => lawOut(l.decl)), axioms: axioms.map(lawOut), entries: entries.map((x) => ({ law: x.law.name, names: x.names, proof: proofOut(x.proof) })) },
    expected: report.verdicts.filter((v) => v.status === "proved").map((v) => [`${v.file}:${v.law}`, v.axioms.filter((a) => a.kind === "axiom").map((a) => `${a.file}:${a.name}`).sort()]).sort(),
  };
  return { from, prog: e.prog, laws: [...laws.values()], entries, verify };
};

const attacks = (): Case[] => {
  const text = readFileSync(join(root, "tests/check/soundness.test.ts"), "utf8");
  const api = readFileSync(join(root, "lib/nocap-ts.ts"), "utf8");
  const head = /const HEAD = `([\s\S]*?)`;/.exec(text)![1]!;
  return [...text.matchAll(/^  "(.*)": `\n([\s\S]*?)`,$/gm)].map(([, name, source]) => read(`attack: ${name}`, { files: new Map([["m.ts", head + source!], ["nocap-ts.ts", api]]), resolutions: new Map() }));
};

const cases: Case[] = [
  ...["examples/nat/proofs.ts", "examples/sort/proofs.ts", "examples/number/proofs.ts", "examples/retry/proofs.ts", "examples/review/proofs.ts", ...["tests/valid", "tests/invalid"].flatMap((d) => [...new Glob(`${d}/*.ts`).scanSync(root)].sort())].map((f) => read(f, load(join(root, f)))),
  ...attacks(),
];

// Without laws and proofs there is nothing to compare, and nothing would differ.
if (cases.filter((c) => c.entries.length > 0).length < cases.length / 2) throw new Error("most inputs have no proof that could be read");

// ---- random changes -------------------------------------------------------

let state = SEED >>> 0;
/** mulberry32 */
const rand = (n: number): number => {
  state = (state + 0x6d2b79f5) >>> 0;
  let t = Math.imul(state ^ (state >>> 15), state | 1);
  t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return Math.floor((((t ^ (t >>> 14)) >>> 0) / 2 ** 32) * n);
};
const pick = <T>(xs: readonly T[]): T => xs[rand(xs.length)]!;

const termsIn = (x: unknown, out: Term[] = []): Term[] => {
  if (Array.isArray(x)) x.forEach((y) => termsIn(y, out));
  else if (x && typeof x === "object") {
    const o = x as Record<string, unknown>;
    if (typeof o["k"] === "string" && ["var", "ref", "int", "bool", "str", "num", "ctor", "lam", "app", "prim", "if", "match", "let"].includes(o["k"]) && !("result" in o)) out.push(o as Term);
    for (const [k, y] of Object.entries(o)) if (k !== "at" && k !== "type") termsIn(y, out);
  }
  return out;
};

/** Rebuilds `x`, replacing the one node that is `target`. */
const replace = <T>(x: T, target: unknown, by: unknown): T => {
  if (x === target) return by as T;
  if (Array.isArray(x)) return x.map((y) => replace(y, target, by)) as T;
  if (x && typeof x === "object" && !(x instanceof Map)) return Object.fromEntries(Object.entries(x).map(([k, y]) => [k, k === "at" ? y : replace(y, target, by)])) as T;
  return x;
};

const OPS = [["add", "sub", "mul"], ["lt", "le"], ["eq", "eqPrim", "feq"], ["flt", "fle", "fsafe"], ["fadd", "fsub", "fmul", "fdiv", "fmod", "fmin", "fmax"], ["fneg", "ffloor", "fceil", "ftrunc", "fround", "fabs", "fsign", "fsqrt"]] as const;

/** A small change to one subterm. Often ill typed, often false: both kernels must say so. */
const changeTerm = <T>(x: T, pool: readonly Term[]): T => {
  const here = termsIn(x);
  if (here.length === 0) return x;
  const t = pick(here);
  const others = here.concat(pool);
  switch (rand(6)) {
    case 0:
      if (t.k === "int") return replace(x, t, { ...t, v: t.v + BigInt(rand(3) - 1) });
      if (t.k === "bool") return replace(x, t, { ...t, v: !t.v });
      return replace(x, t, pick(others));
    case 1: {
      if (t.k !== "prim") return replace(x, t, pick(others));
      const group = OPS.find((g) => (g as readonly string[]).includes(t.op));
      return group ? replace(x, t, { ...t, op: pick(group) }) : replace(x, t, t.args[0]);
    }
    case 2:
      if ((t.k === "app" || t.k === "prim") && t.args.length > 1) return replace(x, t, { ...t, args: [...t.args].reverse() });
      return replace(x, t, pick(others));
    case 3:
      if (t.k === "if") return replace(x, t, { ...t, then: t.else, else: t.then });
      if (t.k === "match" && t.arms.length > 1) return replace(x, t, { ...t, arms: t.arms.map((a, i) => ({ ...a, body: t.arms[(i + 1) % t.arms.length]!.body })) });
      return replace(x, t, pick(others));
    case 4:
      return replace(x, t, { k: "prim", op: "not", args: [t] });
    default:
      return replace(x, t, pick(others));
  }
};

const proofsIn = (p: Proof, out: Proof[] = []): Proof[] => {
  out.push(p);
  if (p.k === "rewrite") proofsIn(p.then, out);
  if (p.k === "have") proofsIn(p.then, proofsIn(p.by, out));
  if (p.k === "cases") p.arms.forEach((a) => proofsIn(a.body, out));
  return out;
};

const changeProof = (p: Proof, pool: readonly Term[]): Proof => {
  const t = pick(proofsIn(p));
  const closers: Proof[] = [{ k: "refl" }, { k: "arith" }, { k: "absurd" }];
  switch (rand(6)) {
    case 0:
      return replace(p, t, pick(closers));
    case 1:
      return t.k === "rewrite" ? replace(p, t, t.then) : t.k === "have" ? replace(p, t, t.then) : replace(p, t, pick(closers));
    case 2:
      return t.k === "rewrite" ? replace(p, t, { ...t, back: !t.back }) : changeTerm(p, pool);
    case 3:
      if (t.k === "cases" && t.arms.length > 1) return replace(p, t, { ...t, arms: t.arms.map((a, i) => ({ ...a, body: t.arms[(i + 1) % t.arms.length]!.body })) });
      return replace(p, t, pick(proofsIn(p)));
    case 4:
      // Unnamed fields get generated names.
      if (t.k === "cases") return replace(p, t, { ...t, arms: t.arms.map((a) => ({ ...a, binders: [] })) });
      return changeTerm(p, pool);
    default:
      return changeTerm(p, pool);
  }
};

// ---- questions ------------------------------------------------------------

/** A nameless term, printed as the Lean side prints it. */
const showKey = (term: Term): string => {
  const go = (t: Term, sc: readonly string[]): string => {
    const all = (ts: readonly Term[]): string => ts.map((a) => ` ${go(a, sc)}`).join("");
    switch (t.k) {
      case "var":
        return sc.includes(t.name) ? `#${sc.indexOf(t.name)}` : `v:${t.name}`;
      case "ref":
        return `r:${t.name}`;
      case "num":
        return `n${bits(t.v)}`;
      case "int":
        return `i${t.v}`;
      case "bool":
        return t.v ? "T" : "F";
      case "str":
        return `s[${[...Array(t.v.length)].map((_, i) => t.v.charCodeAt(i)).join(", ")}]`;
      case "ctor":
        return `(c ${t.tag}${sortFields(t.fields).map(([n, f]) => ` ${n}=${go(f, sc)}`).join("")})`;
      case "lam":
        return `(lam ${t.params.length} ${go(t.body, [...t.params.map((p) => p.name).reverse(), ...sc])})`;
      case "app":
        return `(app ${go(t.fn, sc)}${all(t.args)})`;
      case "prim":
        return `(${t.op === "eqPrim" ? "eq" : t.op}${all(t.args)})`;
      case "if":
        return `(if ${go(t.cond, sc)} ${go(t.then, sc)} ${go(t.else, sc)})`;
      case "match":
        return `(match ${go(t.scrut, sc)}${t.arms.map((a) => ` (arm ${a.tag} [${a.binders.map(([f]) => f).join(", ")}] ${go(a.body, [...a.binders.map(([, n]) => n).reverse(), ...sc])})`).join("")})`;
      case "let":
        return `(let ${go(t.value, sc)} ${go(t.body, [t.name, ...sc])})`;
    }
  };
  return go(term, []);
};

type Question = { readonly from: string; readonly kind: string; readonly ask: unknown; readonly expected: unknown };
const questions: Question[] = [];

const askProg = (from: string, prog: Program): void => void questions.push({ from, kind: "prog", ask: { q: "prog", prog: progOut(prog) }, expected: checkProgram(prog).size === 0 });
const askLaw = (from: string, prog: Program, law: LawDecl): boolean => {
  const ok = checkStatement(prog, new Map(), law) === null;
  questions.push({ from, kind: "law", ask: { q: "law", prog: progOut(prog), law: lawOut(law) }, expected: ok });
  return ok;
};
const askProof = (from: string, prog: Program, laws: readonly LawDecl[], e: Entry): void => {
  const good = laws.filter((l) => checkStatement(prog, new Map(), l) === null);
  const r = checkLawProof(prog, new Map(good.map((l) => [l.name, l] as const)), e.law, e.names, e.proof, undefined);
  const accepted = r.errors.length === 0 && r.holes.length === 0;
  questions.push({
    from,
    kind: accepted ? "proof accepted" : "proof rejected",
    ask: { q: "proof", prog: progOut(prog), laws: good.map(lawOut), law: lawOut(e.law), names: e.names, proof: proofOut(e.proof) },
    expected: accepted ? r.deps : null,
  });
};
const askNorm = (from: string, prog: Program, law: LawDecl): void => {
  const budget = { fuel: NORM_FUEL };
  const scope = new Set(law.params.map((p) => p.name));
  let expected: unknown = null;
  try {
    expected = [showKey(normalizer(prog, new Map(), budget, scope).norm(law.body)), budget.fuel];
  } catch (x) {
    if (!(x instanceof OutOfFuel)) throw x;
  }
  questions.push({ from, kind: "norm", ask: { q: "norm", prog: progOut(prog), term: termOut(law.body), scope: [...scope], fuel: NORM_FUEL }, expected });
};

for (const c of cases) {
  if (c.verify) questions.push({ from: c.from, kind: "verify", ...c.verify });
  askProg(c.from, c.prog);
  const { prog } = admit(c.prog);
  askProg(`${c.from} (admitted)`, prog);
  for (const l of c.laws) if (askLaw(c.from, prog, l)) askNorm(c.from, prog, l);
  for (const e of c.entries) if (checkStatement(prog, new Map(), e.law) === null) askProof(c.from, prog, c.laws, e);
}

const withProofs = cases.filter((c) => c.entries.length > 0);
for (let n = 0; n < COUNT; n++) {
  const c = pick(withProofs);
  const { prog } = admit(c.prog);
  const e = pick(c.entries);
  const pool = termsIn(c.laws.map((l) => l.body));
  const from = `${c.from} #${n}`;
  const kind = rand(8);
  if (kind === 0 && c.prog.defs.size > 0) {
    // A changed definition: type and termination checks.
    const d = pick([...c.prog.defs.values()]);
    askProg(from, { datas: prog.datas, defs: new Map([...prog.defs, [d.name, { ...d, body: changeTerm(d.body, termsIn(d.body)) }]]) });
  } else if (kind <= 2) {
    const law = { ...e.law, body: changeTerm(e.law.body, pool) };
    if (!askLaw(from, prog, law)) continue;
    askNorm(from, prog, law);
    askProof(from, prog, c.laws.map((l) => (l.name === law.name ? law : l)), { ...e, law });
  } else {
    if (checkStatement(prog, new Map(), e.law) !== null) continue;
    let proof = changeProof(e.proof, pool);
    if (rand(3) === 0) proof = changeProof(proof, pool);
    // Names left out are filled in.
    askProof(from, prog, c.laws, { ...e, proof, names: rand(8) === 0 ? e.names.slice(0, rand(e.names.length + 1)) : e.names });
  }
}

// Random linear problems, small enough that many are just barely true or false.
const int = (): Term => ({ k: "int", v: BigInt(rand(7) - 3) });
const prim = (op: "add" | "sub" | "mul" | "neg" | "lt" | "le" | "eq" | "not", ...args: Term[]): Term => ({ k: "prim", op, args });
const linear = (depth: number): Term => {
  const atom = (): Term => (rand(4) === 0 ? { k: "app", fn: { k: "ref", name: "f" }, args: [{ k: "var", name: pick(["x", "y"]) }] } : { k: "var", name: pick(["x", "y", "z"]) });
  if (depth === 0) return rand(3) === 0 ? int() : atom();
  switch (rand(6)) {
    case 0:
    case 1:
      return prim("add", linear(depth - 1), linear(depth - 1));
    case 2:
      return prim("sub", linear(depth - 1), linear(depth - 1));
    case 3:
      return prim("mul", int(), linear(depth - 1));
    case 4:
      return prim("neg", linear(depth - 1));
    default:
      return linear(0);
  }
};
const compare = (): Term => {
  const c = prim(pick(["lt", "le", "eq"] as const), linear(rand(2)), linear(rand(3)));
  return rand(3) === 0 ? prim("not", c) : c;
};
/** A consequence of two facts, or close to one. */
const nearly = (facts: readonly Term[]): Term => {
  const bounds = facts.filter((f) => f.k === "prim" && (f.op === "lt" || f.op === "le")) as (Term & { k: "prim" })[];
  if (bounds.length === 0) return compare();
  const [a, b] = [pick(bounds), pick(bounds)];
  const slack: Term = { k: "int", v: BigInt((a.op === "lt" ? 1 : 0) + (b.op === "lt" ? 1 : 0) + rand(3) - 1) };
  return prim("le", prim("add", prim("add", a.args[0]!, b.args[0]!), slack), prim("add", a.args[1]!, b.args[1]!));
};
const FALSE: Term = { k: "bool", v: false };
const TRUE: Term = { k: "bool", v: true };
for (let n = 0; n < COUNT / 2; n++) {
  const facts = Array.from({ length: rand(5) }, () => (rand(6) === 0 ? { k: "if", cond: compare(), then: compare(), else: FALSE } as Term : compare()));
  const simple = (): Term => (rand(2) ? nearly(facts) : compare());
  const goal: Term = rand(4) === 0 ? { k: "if", cond: simple(), then: simple(), else: pick([TRUE, FALSE]) } : simple();
  const yes = decideArith(facts, goal);
  questions.push({ from: `arith #${n}`, kind: yes ? "arith yes" : "arith no", ask: { q: "arith", prog: { datas: [], defs: [] }, facts: facts.map(termOut), goal: termOut(goal) }, expected: yes });
}

// The same about numbers, where what is whole and how large it is decides what can be read.
const LIMITS = [2 ** 53, 2 ** 53 - 1, 2 ** 53 - 2, 2 ** 52, 1 - 2 ** 53, -(2 ** 53), 0.5, NaN, -0, 1e300];
const nvar = (): Term => ({ k: "var", name: pick(["n", "m", "k"]) });
const numLit = (): Term => ({ k: "num", v: rand(5) === 0 ? pick(LIMITS) : rand(9) - 4 });
const num = (op: NumOp, ...args: Term[]): Term => ({ k: "prim", op, args });
const numLinear = (depth: number): Term => (depth === 0 ? (rand(3) === 0 ? numLit() : nvar()) : rand(8) === 0 ? num(pick(["fmul", "fmin"] as const), numLinear(0), numLinear(0)) : num(pick(["fadd", "fadd", "fsub"] as const), numLinear(depth - 1), numLinear(0)));
const safe = (t: Term): Term => num("fsafe", t, rand(6) === 0 ? nvar() : t);
const numCompare = (): Term => {
  const c = num(pick(["flt", "fle", "fle", "feq"] as const), numLinear(rand(2)), numLinear(rand(2)));
  return rand(4) === 0 ? { k: "prim", op: "not", args: [c] } : c;
};
/** True when the facts are and nothing rounds, or close to it. */
const numNearly = (facts: readonly Term[]): Term => {
  const bounds = facts.filter((f) => f.k === "prim" && (f.op === "flt" || f.op === "fle")) as (Term & { k: "prim" })[];
  if (bounds.length === 0) return numCompare();
  const a = pick(bounds);
  const step: Term = { k: "num", v: rand(3) };
  switch (rand(4)) {
    case 0:
      return num(a.op as NumOp, num("fadd", a.args[0]!, step), num("fadd", a.args[1]!, step));
    case 1:
      return num("fle", num("fadd", a.args[0]!, { k: "num", v: a.op === "flt" ? 1 : rand(2) }), a.args[1]!);
    case 2:
      return safe(num(pick(["fadd", "fsub"] as const), pick(a.args), step));
    default:
      return num("fle", num("fsub", a.args[0]!, step), a.args[1]!);
  }
};
for (let n = 0; n < COUNT / 2; n++) {
  const bound = (): Term => (rand(2) ? num(pick(["flt", "fle"] as const), nvar(), rand(2) ? { k: "num", v: pick([...LIMITS, 3, 10, 1000]) } : nvar()) : numCompare());
  const facts: Term[] = [...["n", "m", "k"].filter(() => rand(5) > 0).map((name) => safe({ k: "var", name })), ...Array.from({ length: rand(4) }, bound)];
  // The order in which facts are read matters.
  if (rand(3) === 0) facts.reverse();
  // `n === m` does not make them the same value: one can be `0` and the other `-0`.
  const twin = rand(12) === 0 ? (["n", "m"].map((name) => ({ k: "var", name })) as [Term, Term]) : null;
  if (twin) facts.push(safe(twin[0]), safe(twin[1]), ...(rand(2) ? [num("feq", ...twin)] : [num("fle", ...twin), num("fle", twin[1], twin[0])]));
  const simple = (): Term => (rand(3) ? numNearly(facts) : rand(4) === 0 ? safe(numLinear(1)) : numCompare());
  const goal: Term = rand(4) === 0 ? { k: "if", cond: simple(), then: simple(), else: pick([TRUE, FALSE]) } : twin ? { k: "prim", op: "eq", args: twin } : simple();
  const yes = decideArith(facts, goal);
  // A "yes" has to be right for the numbers themselves, too.
  if (yes)
    for (let i = 0; i < 40; i++) {
      const at = new Map(["n", "m", "k"].map((x) => [x, { k: "num", v: twin ? pick([0, -0]) : rand(3) ? pick(LIMITS) + rand(3) - 1 : rand(9) - 4 } as Term] as const));
      const holds = (t: Term): boolean => {
        const r = normalizer({ datas: new Map(), defs: new Map() }, new Map(), { fuel: 1000 }).norm(t, at);
        return r.k === "bool" && r.v;
      };
      if (facts.every(holds) && !holds(goal)) throw new Error(`arith is wrong about numbers: ${facts.map((f) => show(f)).join("; ")} does not give ${show(goal)} for ${[...at].map(([x, v]) => `${x} = ${show(v)}`).join(", ")}`);
    }
  questions.push({ from: `number arith #${n}`, kind: yes ? "number arith yes" : "number arith no", ask: { q: "arith", prog: { datas: [], defs: [] }, facts: facts.map(termOut), goal: termOut(goal) }, expected: yes });
}

// Random functions that call themselves and each other, well typed, to ask which groups terminate.
// `Tree` has one case, so its fields are read without a split.
const tTree: Type = { k: "data", name: "Tree", args: [] };
const tTrees: Type = { k: "data", name: "List", args: [tTree] };
const TREE: Program["datas"] = new Map([["Tree", { name: "Tree", tparams: [], ctors: [{ tag: "", fields: [{ name: "v", type: tInt }, { name: "kids", type: tTrees }] }] }]]);
type Scope = readonly (readonly [string, Type])[];
const recursive = (): Program => {
  const sigs = ["f", "g", "h"].slice(0, 1 + rand(3)).map((name) => ({ name, params: ["n", "m"].slice(0, 1 + rand(2)).map((x) => ({ name: x, type: pick([tInt, tInt, tTree, tTrees]) })) }));
  const v = (name: string): Term => ({ k: "var", name });
  const lit = (n: number): Term => ({ k: "int", v: BigInt(n) });
  /** The variables in scope of a type; a name counts with its latest type. */
  const vars = (sc: Scope, t: Type): string[] => [...new Map(sc)].filter(([, u]) => u === t).map(([x]) => x);
  const field = (t: Term, f: string): Term => ({ k: "match", scrut: t, arms: [{ tag: "", binders: [[f, "q"]], body: v("q") }] });
  /** Looks like a field, but returns another variable. */
  const fake = (tree: Term, x: string): Term => ({ k: "match", scrut: tree, arms: [{ tag: "", binders: [["v", "q"]], body: v(x) }] });
  const trees = (sc: Scope): Term | null => (vars(sc, tTree).length ? v(pick(vars(sc, tTree))) : null);
  const simple = (sc: Scope): Term => {
    const ints = vars(sc, tInt);
    if (ints.length === 0 || rand(6) === 0) return lit(rand(4) - 1);
    return rand(3) === 0 ? prim(pick(["add", "sub"] as const), v(pick(ints)), lit(rand(3))) : v(pick(ints));
  };
  const value = (sc: Scope, t: Type): Term => {
    const tree = trees(sc);
    if (t === tInt) {
      const ints = vars(sc, tInt);
      if (tree && rand(3) === 0) return field(tree, "v");
      if (ints.length && rand(6) === 0) return prim("sub", v(pick(ints)), v(pick(ints)));
      return ints.length && rand(3) ? prim("sub", v(pick(ints)), lit(rand(8) ? 1 : rand(3))) : simple(sc);
    }
    const own = vars(sc, t);
    if (own.length && tree && rand(6) === 0) return fake(tree, pick(own));
    if (own.length && rand(4)) return v(pick(own));
    if (t === tTrees) return tree && rand(3) ? field(tree, "kids") : { k: "ctor", tag: "[]", fields: [] };
    return { k: "ctor", tag: "", fields: [["v", simple(sc)], ["kids", value(sc, tTrees)]] };
  };
  const test = (sc: Scope): Term => {
    const ints = vars(sc, tInt);
    const c = ints.length && rand(3) ? pick([prim("lt", lit(0), v(pick(ints))), prim("le", lit(1), v(pick(ints))), prim("le", v(pick(ints)), lit(0)), prim("lt", v(pick(ints)), v(pick(ints)))]) : prim(pick(["lt", "le", "eq"] as const), simple(sc), simple(sc));
    return rand(6) === 0 ? prim("not", c) : rand(6) === 0 ? { k: "if", cond: c, then: test(sc), else: FALSE } : c;
  };
  const body = (sc: Scope, depth: number): Term => {
    const call = (): Term => {
      const s = pick(sigs);
      return { k: "app", fn: { k: "ref", name: s.name }, args: s.params.map((q) => value(sc, q.type)) };
    };
    if (depth === 0) return rand(5) < 3 ? call() : simple(sc);
    const lists = vars(sc, tTrees);
    const name = (): string => pick(["n", "m", "a", "b", "c"]);
    switch (rand(8)) {
      case 0:
      case 1:
        return { k: "if", cond: test(sc), then: body(sc, depth - 1), else: rand(2) ? simple(sc) : body(sc, depth - 1) };
      case 2: {
        const [x, t] = [name(), pick([tInt, tInt, tTree, tTrees])];
        return { k: "let", name: x, type: t, value: value(sc, t), body: body([...sc, [x, t]], depth - 1) };
      }
      case 3:
      case 4: {
        if (lists.length === 0) return body(sc, depth - 1);
        const [x, y] = [name(), pick(["t", "u"])];
        return { k: "match", scrut: v(pick(lists)), arms: [{ tag: "[]", binders: [], body: simple(sc) }, { tag: "::", binders: [["head", x], ["tail", y]], body: body([...sc, [x, tTree], [y, tTrees]], depth - 1) }] };
      }
      case 5: {
        const x = name();
        return { k: "app", fn: { k: "lam", params: [{ name: x, type: tInt }], body: body([...sc, [x, tInt]], depth - 1) }, args: [simple(sc)] };
      }
      case 6:
        return prim("add", body(sc, depth - 1), body(sc, 0));
      default:
        return call();
    }
  };
  return { datas: TREE, defs: new Map(sigs.map((s) => [s.name, { name: s.name, tparams: [], params: s.params, result: tInt, body: body(s.params.map((q) => [q.name, q.type] as const), 1 + rand(3)) }] as const)) };
};
/** One function that renames and rebinds its two integers, tests one, and calls itself. */
const rebinding = (): Program => {
  const v = (): Term => ({ k: "var", name: pick(["n", "m", "a"]) });
  const one: Term = { k: "int", v: 1n };
  const less = (): Term => (rand(2) ? v() : prim("sub", v(), rand(5) ? one : v()));
  let body: Term = { k: "app", fn: { k: "ref", name: "f" }, args: [less(), less()] };
  const test = (then: Term): Term => ({ k: "if", cond: prim("le", one, v()), then, else: one });
  const at = rand(4);
  for (let i = 0; i < 4; i++) {
    if (i === at) body = test(body);
    if (rand(3)) body = { k: "let", name: pick(["n", "m", "a"]), type: tInt, value: less(), body };
  }
  body = { k: "let", name: "a", type: tInt, value: prim("sub", { k: "var", name: pick(["n", "m"]) }, one), body };
  const params = [{ name: "n", type: tInt }, { name: "m", type: tInt }];
  return { datas: TREE, defs: new Map([["f", { name: "f", tparams: [], params, result: tInt, body }]]) };
};
for (let n = 0; n < COUNT / 2; n++) {
  const prog = rand(4) ? recursive() : rebinding();
  const errors = [...checkProgram(prog).values()];
  if (errors.some((e) => !e.code.startsWith("T030"))) throw new Error(`badly typed: ${JSON.stringify(errors[0])}`);
  const group = Math.max(...[...prog.defs.keys()].map((f) => groupOf(prog, f).length));
  if (group === 0) continue;
  questions.push({ from: `recursion #${n}`, kind: `recursion ${group > 1 ? "mutual" : "self"} ${errors.length ? "no" : "yes"}`, ask: { q: "prog", prog: progOut(prog) }, expected: errors.length === 0 });
}

/** Asks about a law that need not come from a file. */
const askLawProof = (from: string, prog: Program, e: Entry): void => {
  const before = questions.length;
  askProof(from, prog, [e.law], e);
  questions[before] = { ...questions[before]!, kind: questions[before]!.expected ? `${from.split(" ")[0]} yes` : `${from.split(" ")[0]} no` };
};
const tBool: Type = { k: "bool" };
const split = (scrut: Term, yes: Proof, no: Proof): Proof => ({ k: "cases", scrut, arms: [{ tag: "true", binders: [], body: yes }, { tag: "false", binders: [], body: no }] });

// Induction on an integer, with steps and splits that are sometimes one off. `p` counts down by `step`.
for (let n = 0; n < COUNT / 10; n++) {
  const x: Term = { k: "var", name: "x" };
  const lit = (i: number): Term => ({ k: "int", v: BigInt(i) });
  const step = 1 + rand(3);
  const down = (a: Term): Term => ({ k: "app", fn: { k: "ref", name: "p" }, args: [a] });
  const below = (t: Term, i: number): Term => prim("le", t, lit(i));
  const body: Term = { k: "if", cond: below(x, 0), then: TRUE, else: { k: "if", cond: below(x, step - 1), then: TRUE, else: down(prim("sub", x, lit(step))) } };
  const prog: Program = { datas: new Map(), defs: new Map([["p", { name: "p", tparams: [], params: [{ name: "x", type: tInt }], result: tBool, body }]]) };
  const law: LawDecl = { name: "always", params: [{ name: "x", type: tInt }, { name: "y", type: tInt }], body: down(x) };
  const use: Proof = { k: "rewrite", back: false, fact: { k: "law", name: "always", args: [rand(6) ? prim("sub", x, lit(rand(6) ? step : rand(4))) : x, { k: "var", name: pick(["x", "y"]) }] }, then: { k: "refl" } };
  const refl: Proof = { k: "refl" };
  // Sometimes the use comes before the split that makes it fine.
  const early: Proof = { k: "have", claim: down(prim("sub", x, lit(step))), by: use, hyp: "h", then: split(below(x, step - 1), refl, refl) };
  const inner = rand(4) === 0 ? early : split(below(x, rand(3) ? step - 1 : rand(4)), rand(5) ? refl : use, use);
  askLawProof(`induction #${n}`, prog, { law, names: ["x", "y"], proof: rand(8) ? split(below(x, rand(5) ? 0 : rand(4) - 1), refl, inner) : inner });
}

// A proof that names only some parameters: the rest keep the law's names, or get a number when those are taken.
for (let n = 0; n < COUNT / 20; n++) {
  const names = ["a", "b", "a2", "b2"];
  const params = [...new Set(Array.from({ length: 3 }, () => pick(names)))].map((name) => ({ name, type: tInt }));
  const given = [...new Set(Array.from({ length: rand(params.length + 1) }, () => pick(names)))];
  const proof = split(prim("le", { k: "var", name: pick([...names, "a3", "b3", "a22", "b22"]) }, { k: "int", v: 0n }), { k: "refl" }, { k: "refl" });
  askLawProof(`names #${n}`, { datas: new Map(), defs: new Map() }, { law: { name: "l", params, body: TRUE }, names: given, proof });
}

// Unions made of unions: `W` has the cases of `U` and `V`, sometimes with a mistake, and one of its own.
const tag = (t: string, ...fields: (readonly [string, Term])[]): Term => ({ k: "ctor", tag: t, fields });
for (let n = 0; n < COUNT / 10; n++) {
  const data = (name: string): Type => ({ k: "data", name, args: [] });
  const [U, V, W] = [data("U"), data("V"), data("W")];
  const u = [{ tag: "a", fields: [{ name: "x", type: tInt }, { name: "y", type: tBool }] }, { tag: "b", fields: [] }];
  const v = [{ tag: "c", fields: [{ name: "x", type: tInt }] }];
  let taken = [...u.map((c) => ({ ...c, from: "U" })), ...v.map((c) => ({ ...c, from: "V" }))];
  const wrong = rand(12);
  if (wrong === 0) taken = taken.slice(1);
  if (wrong === 1) taken = taken.map((c) => ({ ...c, fields: c.fields.slice(1) }));
  if (wrong === 2) taken = taken.map((c) => ({ ...c, fields: c.fields.map((f) => ({ ...f, type: tInt })) }));
  if (wrong === 3) taken = taken.map((c) => ({ ...c, fields: [...c.fields].reverse() }));
  const decl = (name: string, ctors: readonly Ctor[], includes?: readonly string[]): DataDecl => ({ name, tparams: [], ctors, ...(includes ? { includes } : {}) });
  const own = { tag: "d", fields: [{ name: "w", type: rand(2) ? U : tInt }] };
  const datas = new Map([["U", decl("U", u)], ["V", decl("V", v)], ["W", decl("W", [...taken, own], wrong === 4 ? ["U", "V", "X"] : ["U", "V"])]]);
  const defs: Program["defs"] = new Map([["U", U], ["V", V], ["W", W]].map(([name, type]) => [`is${name as string}`, { name: `is${name as string}`, tparams: [], params: [{ name: "z", type: type as Type }], result: tBool, body: prim("eq", { k: "var", name: "z" }, { k: "var", name: "z" }) }] as const));
  const prog: Program = { datas, defs };
  askProg(`union #${n}`, prog);
  if (checkProgram(prog).size > 0) continue;
  const any = (): Term => pick<Term>([{ k: "var", name: pick(["u", "v", "w"]) }, tag("a", ["x", int()], ["y", TRUE]), tag("a", ["y", TRUE], ["x", int()]), tag("b"), tag("c", ["x", int()]), tag("c", ["y", int()]), tag("d", ["w", rand(2) ? int() : tag("b")])]);
  const choose = (): Term => (rand(3) === 0 ? { k: "if", cond: TRUE, then: any(), else: any() } : any());
  const list = (t: Term): Term => tag("::", ["head", t], ["tail", rand(2) ? tag("[]") : tag("::", ["head", any()], ["tail", tag("[]")])]);
  const body: Term = pick([
    () => prim("eq", choose(), choose()),
    () => prim("eq", list(choose()), list(choose())),
    () => ({ k: "app", fn: { k: "ref", name: pick(["isU", "isV", "isW"]) }, args: [choose()] }) as Term,
    () => ({ k: "app", fn: { k: "lam", params: [{ name: "z", type: pick([U, V, W]) }], body: TRUE }, args: [choose()] }) as Term,
    () => ({ k: "let", name: "z", type: pick([U, V, W]), value: choose(), body: prim("eq", { k: "var", name: "z" }, choose()) }) as Term,
  ])();
  const law: LawDecl = { name: "l", params: [{ name: "u", type: U }, { name: "v", type: V }, { name: "w", type: W }], body };
  if (askLaw(`union #${n}`, prog, law)) askNorm(`union #${n}`, prog, law);
}

// Arithmetic on numbers: edge cases, small numbers with ties, and any 64 bits at all.
const EDGES = [0, -0, 1, -1, 0.5, -0.5, 1.5, 2.5, -2.5, 0.49999999999999994, 5e-324, -5e-324, 2.2250738585072014e-308, 1.7976931348623157e308, 2 ** 52 + 0.5, 2 ** 53, 2 ** 53 - 1, 1 - 2 ** 53, -(2 ** 53), 2 ** 53 + 2, 2 ** 52, NaN, Infinity, -Infinity];
const double = (): number => {
  switch (rand(5)) {
    case 0:
      return pick(EDGES);
    // Whole numbers of every size that a float holds exactly, and their neighbours.
    case 4:
      return (rand(2) ? 1 : -1) * (Math.floor(rand(2 ** 32) * 2 ** (rand(23) - 2)) + rand(2));
    case 1:
      return (rand(41) - 20) / pick([1, 2, 4, 10]);
    case 2:
      return (rand(2) ? 1 : -1) * rand(2 ** 32) * 2 ** (rand(60) - 40);
    default:
      return new Float64Array(new Uint32Array([rand(2 ** 32), rand(2 ** 32)]).buffer)[0]!;
  }
};
for (let n = 0; n < COUNT / 2; n++) {
  const op = pick(OPS.slice(2).flat().filter((o) => o !== "eq" && o !== "eqPrim")) as PrimOp;
  const unary = (OPS[5] as readonly string[]).includes(op);
  const a = double();
  // Often the same number again, or its negation: the cases where comparisons are easy to get wrong.
  const b = rand(3) ? double() : rand(2) ? a : -a;
  const t: Term = { k: "prim", op, args: (unary ? [a] : [a, b]).map((v) => ({ k: "num", v }) as Term) };
  const none: Program = { datas: new Map(), defs: new Map() };
  const budget = { fuel: 100 };
  questions.push({ from: `number #${n}`, kind: "number", ask: { q: "norm", prog: progOut(none), term: termOut(t), scope: [], fuel: 100 }, expected: [showKey(normalizer(none, new Map(), budget).norm(t)), budget.fuel] });
}

// Random terms over a few names that collide with the ones renaming makes up.
const NAMES = ["x", "y", "x'1", "x'2", "x'3", "y'1"];
const wild = (depth: number): Term => {
  if (depth === 0) return rand(5) === 0 ? int() : { k: "var", name: pick(NAMES) };
  const sub = (): Term => wild(depth - 1);
  switch (rand(6)) {
    case 0:
      return { k: "lam", params: rand(2) ? [{ name: "x", type: tInt }, { name: pick(["y", "y'1"]), type: tInt }] : [{ name: pick(NAMES), type: tInt }], body: sub() };
    case 1:
      return { k: "let", name: pick(NAMES), value: sub(), body: sub() };
    case 2:
      return { k: "match", scrut: sub(), arms: [{ tag: "a", binders: [], body: sub() }, { tag: "b", binders: [["p", pick(["x", "x'1", "x'2"])], ["q", pick(["y", "x'3"])]], body: sub() }] };
    case 3:
      return { k: "ctor", tag: "b", fields: [["q", sub()], ["p", sub()]] };
    case 4:
      return { k: "app", fn: { k: "var", name: pick(NAMES) }, args: [sub()] };
    default:
      return prim("add", sub(), sub());
  }
};
for (let n = 0; n < COUNT / 2; n++) {
  const t = wild(1 + rand(4));
  const empty = { datas: [], defs: [] };
  const map = NAMES.filter(() => rand(3) === 0).map((name) => [name, wild(rand(2))] as const);
  questions.push({ from: `subst #${n}`, kind: "subst", ask: { q: "subst", prog: empty, term: termOut(t), map: map.map(([a, b]) => [a, termOut(b)]) }, expected: showKey(subst(t, new Map(map))) });
  const src = rand(2) ? pick(termsIn(t)) : wild(rand(2));
  const dst = wild(rand(2));
  const r = replaceAll(t, src, dst);
  questions.push({ from: `replace #${n}`, kind: "replace", ask: { q: "replace", prog: empty, term: termOut(t), src: termOut(src), dst: termOut(dst) }, expected: [showKey(r.term), r.count] });
}

// ---- comparison -----------------------------------------------------------

const lean = Bun.spawnSync([join(import.meta.dir, ".lake/build/bin/conform")], { stdin: Buffer.from(questions.map((q) => JSON.stringify(q.ask)).join("\n") + "\n"), maxBuffer: 1 << 30 });
if (lean.exitCode !== 0) {
  console.error(`the model stopped: exit ${lean.exitCode} ${lean.signalCode ?? ""}\n${lean.stderr.toString().slice(0, 500)}`);
  process.exit(2);
}
const answers = lean.stdout.toString().trimEnd().split("\n").map((l) => JSON.parse(l) as unknown);
const tally = new Map<string, { asked: number; differ: number }>();
let shown = 0;
questions.forEach((q, i) => {
  const got = (q.kind === "norm" || q.kind === "number") && Array.isArray(answers[i]) ? (answers[i] as unknown[]).slice(0, 2) : q.kind.startsWith("proof") && Array.isArray(answers[i]) ? [...new Set(answers[i] as string[])].sort() : q.kind === "verify" ? (answers[i] as [string, string[]][]).map(([n, as]) => [n, [...as].sort()]).sort() : answers[i];
  const t = tally.get(q.kind) ?? { asked: 0, differ: 0 };
  tally.set(q.kind, t);
  t.asked++;
  if (JSON.stringify(got) === JSON.stringify(q.expected)) return;
  t.differ++;
  if (shown++ < 8) console.log(`DIFFER ${q.kind}: ${q.from}\n  kernel ${JSON.stringify(q.expected)?.slice(0, 400)}\n  model  ${JSON.stringify(got)?.slice(0, 400)}\n  ask ${JSON.stringify((q.ask as Record<string, unknown>)["proof"] ?? (q.ask as Record<string, unknown>)["term"] ?? "").slice(0, 600)}`);
});
for (const [kind, t] of [...tally].sort()) console.log(`${kind.padEnd(20)} ${String(t.asked).padStart(6)} asked  ${t.differ} differ`);
process.exit(shown ? 1 : 0);
