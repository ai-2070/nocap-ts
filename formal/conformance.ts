// Does the Lean model decide what the TypeScript kernel decides?
//
// The soundness theorem is about the model in TsProof/. This script runs the
// model, compiled, next to the real kernel and compares the answers on the
// examples, the corpus, the known attacks, and random changes to all of them:
//   prog   is the whole program accepted?
//   law    is the statement well typed?
//   proof  is the proof accepted, and which laws does it rely on?
//   norm   what is the normal form, and how many steps did it take?
//   arith, subst, replace   the same for these functions alone, on random terms
//
//   cd formal && lake build conform && bun conformance.ts [cases] [seed]
import { Glob } from "bun";
import { readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { admit, checkLawProof, checkProgram, checkStatement } from "../src/kernel/check.ts";
import { decideArith } from "../src/kernel/arith.ts";
import { groupOf } from "../src/kernel/terminate.ts";
import { OutOfFuel, normalizer } from "../src/kernel/norm.ts";
import type { Proof } from "../src/kernel/proof.ts";
import { dataOf, replaceAll, sortFields, subst, tInt, type LawDecl, type Program, type Term } from "../src/kernel/term.ts";
import { Reject } from "../src/syntax/ast.ts";
import { elaborate } from "../src/syntax/elaborate.ts";
import { importsOf, parseModule } from "../src/syntax/parser.ts";
import { elaborateProof } from "../src/syntax/proofs.ts";

const COUNT = Number(process.argv[2] ?? 4000);
const SEED = Number(process.argv[3] ?? 1);
const NORM_FUEL = 20_000;

// ---- inputs ---------------------------------------------------------------

type Entry = { readonly law: LawDecl; readonly names: readonly string[]; readonly proof: Proof };
type Case = { readonly from: string; readonly prog: Program; readonly laws: readonly LawDecl[]; readonly entries: readonly Entry[] };

const root = join(import.meta.dir, "..");

const load = (entry: string): Map<string, string> => {
  const files = new Map<string, string>();
  const visit = (path: string): void => {
    if (files.has(path)) return;
    const text = readFileSync(path, "utf8");
    files.set(path, text);
    for (const spec of importsOf(path, text)) if (spec.startsWith(".") && !spec.includes("tsproof")) visit(join(dirname(path), spec));
  };
  visit(entry);
  return files;
};

const read = (from: string, files: ReadonlyMap<string, string>): Case => {
  const e = elaborate([...files].map(([file, text]) => parseModule(file, text)));
  const laws = new Map(e.laws.map((l) => [l.decl.name, l.decl] as const));
  const entries: Entry[] = [];
  for (const p of e.proofs) {
    const law = laws.get(e.world.lawRef(p.file, p.law) ?? "");
    if (!law) continue;
    try {
      const { names, proof } = elaborateProof(e.world, p, law);
      entries.push({ law, names, proof });
    } catch (x) {
      if (!(x instanceof Reject)) throw x;
    }
  }
  return { from, prog: e.prog, laws: [...laws.values()], entries };
};

const attacks = (): Case[] => {
  const text = readFileSync(join(root, "tests/check/soundness.test.ts"), "utf8");
  const head = /const HEAD = `([\s\S]*?)`;/.exec(text)![1]!;
  return [...text.matchAll(/^  "(.*)": `\n([\s\S]*?)`,$/gm)].map(([, name, source]) => read(`attack: ${name}`, new Map([["m.ts", head + source]])));
};

/** Is this written without what the model does not have: `number`, and unions made of unions? */
const modelled = (x: unknown): boolean => {
  if (Array.isArray(x)) return x.every(modelled);
  if (x instanceof Map) return [...x.values()].every(modelled);
  if (!x || typeof x !== "object") return true;
  const o = x as Record<string, unknown>;
  if (o["k"] === "num" || "includes" in o || "from" in o) return false;
  return Object.entries(o).every(([k, y]) => k === "at" || modelled(y));
};

const all: Case[] = [
  ...["examples/nat/proofs.ts", "examples/sort/proofs.ts", ...["tests/valid", "tests/invalid"].flatMap((d) => [...new Glob(`${d}/*.ts`).scanSync(root)].sort())].map((f) => read(f, load(join(root, f)))),
  ...attacks(),
];
const cases = all.filter((c) => modelled([c.prog, c.laws, c.entries]));
for (const c of all) if (!cases.includes(c)) console.log(`not modelled: ${c.from}`);

// ---- random changes -------------------------------------------------------

let state = SEED >>> 0 || 1;
const rand = (n: number): number => {
  state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
  return Math.floor((state / 2 ** 32) * n);
};
const pick = <T>(xs: readonly T[]): T => xs[rand(xs.length)]!;

const termsIn = (x: unknown, out: Term[] = []): Term[] => {
  if (Array.isArray(x)) x.forEach((y) => termsIn(y, out));
  else if (x && typeof x === "object") {
    const o = x as Record<string, unknown>;
    if (typeof o["k"] === "string" && ["var", "ref", "int", "bool", "str", "ctor", "lam", "app", "prim", "if", "match", "let"].includes(o["k"]) && !("result" in o)) out.push(o as Term);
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

const OPS = [["add", "sub", "mul"], ["lt", "le"], ["eq", "eqPrim"]] as const;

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

const termOut = (t: Term): unknown => {
  switch (t.k) {
    case "num":
      throw new Error("numbers are not modelled");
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
  datas: [...p.datas.values()].map((d) => ({ name: d.name, tparams: d.tparams, ctors: d.ctors })),
  defs: [...p.defs.values()].map((d) => ({ name: d.name, tparams: d.tparams, params: d.params, result: d.result, body: termOut(d.body) })),
});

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
        throw new Error("numbers are not modelled");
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

/** `newRule`: the kernel may accept this by a rule that the model does not have. Then the model must reject it. */
type Question = { readonly from: string; readonly kind: string; readonly ask: unknown; readonly expected: unknown; readonly newRule?: boolean };

/** Might the kernel use a termination rule the model lacks: mutual recursion, recursion on a bigint, or on a field of a one-case type? */
const newRecursion = (prog: Program): boolean =>
  [...prog.defs.values()].some((d) => {
    const group = groupOf(prog, d.name);
    if (group.length !== 1) return group.length > 1;
    return (d.params ?? []).some((p) => p.type.k === "int" || (p.type.k === "data" && dataOf(prog, p.type.name)?.ctors.length === 1));
  });
/** Might the kernel use induction on a bigint? */
const newInduction = (e: Entry): boolean => {
  const usesSelf = (p: Proof): boolean => proofsIn(p).some((q) => q.k === "rewrite" && q.fact.k === "law" && q.fact.name === e.law.name);
  return e.law.params.some((p) => p.type.k === "int") && usesSelf(e.proof);
};
const questions: Question[] = [];

const askProg = (from: string, prog: Program): void => void questions.push({ from, kind: "prog", ask: { q: "prog", prog: progOut(prog) }, expected: checkProgram(prog).size === 0, newRule: newRecursion(prog) });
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
    newRule: newRecursion(prog) || newInduction(e) || e.names.length < e.law.params.length,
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
    askProof(from, prog, c.laws, { ...e, proof });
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
const tally = new Map<string, { asked: number; differ: number; beyond: number }>();
let shown = 0;
questions.forEach((q, i) => {
  const got = q.kind === "norm" && Array.isArray(answers[i]) ? (answers[i] as unknown[]).slice(0, 2) : q.kind.startsWith("proof") && Array.isArray(answers[i]) ? [...new Set(answers[i] as string[])].sort() : answers[i];
  const t = tally.get(q.kind) ?? { asked: 0, differ: 0, beyond: 0 };
  tally.set(q.kind, t);
  t.asked++;
  if (JSON.stringify(got) === JSON.stringify(q.expected)) return;
  // Accepted by the kernel alone, where a rule the model lacks can explain it: not proved sound, so counted apart.
  if (q.newRule && q.expected && !got) {
    t.beyond++;
    return;
  }
  t.differ++;
  if (shown++ < 8) console.log(`DIFFER ${q.kind}: ${q.from}\n  kernel ${JSON.stringify(q.expected)?.slice(0, 400)}\n  model  ${JSON.stringify(got)?.slice(0, 400)}\n  ask ${JSON.stringify((q.ask as Record<string, unknown>)["proof"] ?? (q.ask as Record<string, unknown>)["term"] ?? "").slice(0, 600)}`);
});
for (const [kind, t] of [...tally].sort()) console.log(`${kind.padEnd(16)} ${String(t.asked).padStart(6)} asked  ${t.differ} differ${t.beyond ? `  ${t.beyond} beyond the model` : ""}`);
process.exit(shown ? 1 : 0);
