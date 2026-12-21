// The whole verifier as one pure function: source texts in, a report out.
// It reads no file, clock, environment or cache; `main.ts` does the IO.

import { CALCULUS, CALCULUS_ID, SEARCH_ID } from "./calculus-id.ts";
import { claimHash, hasher } from "./claim/claim.ts";
import { compareReceipt } from "./claim/receipt.ts";
import { sha256Hex } from "./claim/sha256.ts";
import { fromFailure, render, toJson, type Diagnostic, type JsonDiagnostic } from "./diag/diagnostic.ts";
import { allProblems } from "./diag/problems.ts";
import { explainResult, type ExplainInput } from "./diag/explain.ts";
import { admit, checkLawProof, checkStatement, closureOf } from "./kernel/check.ts";
import type { Proof, ProofResult } from "./kernel/proof.ts";
import { show, showType, shortName } from "./kernel/show.ts";
import { dataOf, isOpaque, refsOf, type LawDecl, type Program, type Term, type Type } from "./kernel/term.ts";
import { Reject, tooDeep } from "./syntax/ast.ts";
import { elaborate, type LawSource, type ProofSource, type Resolutions } from "./syntax/elaborate.ts";
import { parseModule } from "./syntax/parser.ts";
import { elaborateProof } from "./syntax/proofs.ts";
import { expand, unfinished } from "./auto.ts";
import { evaluated, refute, searchKey } from "./refute/refute.ts";
import { THROWN } from "./syntax/throws.ts";

export type Status = "proved" | "refuted" | "open" | "unsupported" | "invalid-proof";

export const STATUSES: readonly Status[] = ["proved", "refuted", "open", "unsupported", "invalid-proof"];

/** Something a law takes as given rather than proves. */
export type Assumption = {
  /**
   * A model is assumed to describe the world; an axiom is a statement assumed
   * without proof; an opaque function is assumed to be pure, to always return and
   * never to throw.
   */
  readonly kind: "model" | "axiom" | "opaque";
  readonly name: string;
  readonly file: string;
  /** Content hash of the model's definition, of the axiom's statement, or of the opaque function's text. */
  readonly hash: string;
};

export type Verdict = {
  readonly law: string;
  readonly file: string;
  readonly status: Status;
  /** The statement as the kernel reads it. */
  readonly statement?: string;
  /** Hash of the calculus, the statement with all it mentions, and the axioms. */
  readonly claim?: string;
  /** Hash of the proof's source text. Not part of the claim. */
  readonly proof?: string;
  readonly dependsOn: readonly string[];
  /**
   * What the verdict rests on beyond the proof: every model the statement
   * mentions, every axiom the proof relies on, directly or through other laws, and
   * every function that the program declares opaque and the statement reaches.
   */
  readonly axioms: readonly Assumption[];
  /** The functions of JavaScript that the statement reaches and the verifier does not look into, such as `trim`. It holds whatever they give. */
  readonly opaque: readonly string[];
  /** Arguments for which the statement is false. Only when refuted. */
  readonly counterexample?: Readonly<Record<string, string>>;
  readonly diagnostics: readonly JsonDiagnostic[];
};

/** A declared axiom, and what became of it in this run. */
export type AxiomReport = {
  readonly name: string;
  readonly file: string;
  readonly statement?: string;
  readonly hash?: string;
  /** `refuted`: a counterexample was found. `unsupported`: the statement is outside the subset. */
  readonly status: "assumed" | "refuted" | "unsupported";
  /** The laws whose proofs rely on it, directly or through other laws. */
  readonly usedBy: readonly string[];
};

export type CheckOptions = {
  readonly calculusId?: string;
  /** Which loaded file each package import leads to. The loader works that out; the checker takes it as given. */
  readonly resolutions?: Resolutions;
  /**
   * Explains, and looks for counterexamples to, this law only (its file and
   * name). The other laws are checked but not more than that. For tools that
   * check the same files over and over; a report made so is not to be shown.
   */
  readonly focus?: string;
  /**
   * The cases that `auto` was found to stand for, kept between checks of nearly
   * the same files. The kernel checks them again each time.
   */
  readonly autos?: Map<string, Proof>;
  /** Make any use of an axiom, or of a function that is declared opaque, an error. */
  readonly denyAxioms?: boolean;
  /**
   * Opaque functions that `denyAxioms` lets through, by name or as `file:name`: each
   * is taken to be a function, which is all an opaque function is taken to be. Axioms
   * are still refused.
   */
  readonly allowOpaque?: readonly string[];
};

/** A report, and the keys of the statements that were searched for a counterexample without finding one. */
export type Checked = { readonly report: Report; readonly searched: ReadonlySet<string> };

export type Report = {
  readonly tool: "nocap-ts";
  readonly calculus: { readonly id: string; readonly label: number };
  /** True only when there is at least one law and every law is proved. */
  readonly ok: boolean;
  readonly summary: Readonly<Record<Status, number>>;
  /** Every file that was read, imports included. A law in any other file was not checked. */
  readonly files: readonly string[];
  readonly verdicts: readonly Verdict[];
  readonly axioms: readonly AxiomReport[];
  /** Problems that belong to no single law. */
  readonly diagnostics: readonly JsonDiagnostic[];
};

/** How many problems of one declaration are printed. */
const MAX_REASONS = 10;

type Prelim = {
  readonly key: string;
  readonly law: string;
  readonly file: string;
  readonly order: number;
  status: Status;
  diags: Diagnostic[];
  readonly deps: readonly string[];
  readonly statement?: string;
  /** Hash of the statement and all it mentions; the claim is made from it once the axioms used are known. */
  readonly statementHash?: string;
  readonly proof?: string;
  readonly decl?: LawDecl;
  /** The models the statement mentions. */
  readonly models?: readonly Assumption[];
  counterexample?: Readonly<Record<string, string>>;
};

/** The data types a law's parameters, and the signatures of what it mentions, are built from. */
const datasOf = (prog: Program, law: LawDecl): ReadonlySet<string> => {
  const seen = new Set<string>();
  const go = (t: Type): void => {
    if (t.k === "fn") [...t.params, t.result].forEach(go);
    if (t.k !== "data") return;
    t.args.forEach(go);
    if (seen.has(t.name)) return;
    seen.add(t.name);
    dataOf(prog, t.name)?.ctors.forEach((c) => c.fields.forEach((f) => go(f.type)));
  };
  law.params.forEach((p) => go(p.type));
  for (const name of closureOf(prog, refsOf(law.body))) {
    const def = prog.defs.get(name);
    if (def) [...(def.params ?? []).map((p) => p.type), def.result].forEach(go);
  }
  return seen;
};

/** The parameters that a law is written with, without those that stand for opaque functions. */
const written = (law: LawDecl): LawDecl["params"] => law.params.filter((p) => !isOpaque(p.name));
/** Does the statement throw for these values, rather than give `false`? Only said, never relied on. */
const throwsFor = (prog: Program, law: LawDecl, values: readonly (readonly [string, Term])[]): boolean => {
  const b = law.body;
  if (b.k !== "match" || !b.arms.some((a) => a.tag === THROWN)) return false;
  try {
    const { value } = evaluated(prog, { fuel: 200_000 }, b.scrut, new Map(values));
    return value.k === "ctor" && value.tag === THROWN;
  } catch {
    return false;
  }
};

/** `body` is the statement as it is written, where that is not what is checked. */
const statementText = (law: LawDecl, body: Term = law.body): string => `(${written(law).map((p) => `${p.name}: ${showType(p.type)}`).join(", ")}) => ${show(body, false, new Set(law.params.filter((p) => p.type.k === "num").map((p) => p.name)))}`;

/**
 * `check`, for tools that check nearly the same files again. `known` holds keys
 * that earlier runs gave back in `searched`; the search for a counterexample is
 * left out for those. The report is the same. Reading, types and proofs are never
 * skipped, so keys that are wrong cannot make a law proved, only hide that an
 * unproved one is false, or that the kernel has a bug.
 */
export const checkKnowing = (files: ReadonlyMap<string, string>, known: ReadonlySet<string>, options: CheckOptions = {}): Checked => {
  const searched = new Set<string>();
  const calculusId = options.calculusId ?? CALCULUS_ID;
  const resolutions = options.resolutions ?? new Map<string, string>();
  const order = new Map([...files.keys()].map((f, i) => [f, i] as const));
  const E = elaborate(
    [...files].map(([file, text]) => parseModule(file, text)),
    resolutions,
  );
  const { prog, broken } = admit(E.prog);
  const laws = new Map(E.laws.map((l) => [l.decl.name, l.decl] as const));
  const badLaws = new Set(E.badLaws.map((l) => l.name));
  const hashes = hasher(E.prog);
  const top: Diagnostic[] = [...E.unreadable, ...E.badProofs.map((p) => p.diag)];

  const proofsOf = new Map<string, ProofSource[]>();
  for (const p of E.proofs) {
    const key = E.world.lawRef(p.file, p.law);
    if (key === null || (!laws.has(key) && !badLaws.has(key))) {
      top.push({
        code: "L0121",
        title: "the first argument of `prove` is not a law",
        at: p.law.at,
        label: "expected a law declared with `law(...)`",
        notes: [],
        help: ["import the laws and name one: `prove(laws.name, (x) => ...)`"],
      });
      continue;
    }
    proofsOf.set(key, [...(proofsOf.get(key) ?? []), p]);
  }

  const prelims: Prelim[] = [];
  /** Proofs that did not go through, to be explained once it is known which laws rely on which. */
  const unexplained: { readonly prelim: Prelim; readonly input: ExplainInput; readonly result: ProofResult }[] = [];
  const position = (file: string, start: number): number => (order.get(file) ?? 0) * 1e9 + start;

  /** Does this file hold proofs too? Then a law in it is a lemma, proved next to where it is declared. */
  const nearby = (file: string): boolean => [...E.world.scopes.get(file)!.values.values()].some((b) => b.k === "api" && b.name === "prove");

  /** What a file calls a declaration, if it can name it. */
  const nameIn = (file: string, key: string): string | null => {
    const short = shortName(key);
    for (const [local, binding] of E.world.scopes.get(file)?.values ?? []) {
      if (binding.k === "ns" && key === `${binding.file}:${short}`) return `${local}.${short}`;
      if (binding.k === "def" && binding.key === key) return local;
    }
    return null;
  };

  /** A first proof for a law that has none: a line at the end of a file that has proofs and can name the law. */
  const firstProof = (src: LawSource): Diagnostic["fix"] => {
    const file = [src.file, ...files.keys()].find((f) => E.world.scopes.has(f) && nearby(f) && nameIn(f, src.decl.name) !== null);
    if (file === undefined) return undefined;
    const taken = E.world.scopes.get(file)!.values;
    let name = `${src.short}Proof`;
    for (let i = 2; taken.has(name); i++) name = `${src.short}Proof${i}`;
    const text = files.get(file)!;
    const bound = [...taken.values()].some((b) => b.k === "api" && b.name === "hole");
    return {
      at: { file, start: text.length, end: text.length },
      text: `${text === "" || text.endsWith("\n") ? "" : "\n"}export const ${name} = prove(${nameIn(file, src.decl.name)}, (${written(src.decl).map((p) => p.name).join(", ")}) => hole());\n`,
      needs: bound ? [] : ["hole"],
    };
  };

  /** Why a declaration is outside the subset, with everything else that keeps it out. */
  const reasonsFor = (name: string): readonly Diagnostic[] => {
    const file = name.slice(0, name.lastIndexOf(":"));
    return allProblems(E.rejected.get(name)!, files.get(file), E.world.scopes.get(file)?.own.get(name.slice(file.length + 1))?.at);
  };

  /**
   * How the functions that keep a law out could be taken as they come instead, and
   * what `opaque` needs that they do not have yet. Nothing for those it refuses.
   */
  const opaqueHelp = (names: readonly string[], what: string): readonly string[] => {
    const can = names.flatMap((name) => {
      const file = name.slice(0, name.lastIndexOf(":"));
      const short = name.slice(file.length + 1);
      const d = E.world.scopes.get(file)?.own.get(short);
      const fn = d?.k === "const" ? (d.init.k === "arrow" ? d.init : undefined) : d?.k === "bad" ? d.header : undefined;
      if (!d || (d.k !== "const" && d.k !== "bad") || !fn || fn.tparams.length || d.about.hazard) return [];
      const exported = d.k === "const" ? d.exported : /^\s*export\b/.test(d.about.text);
      const needs = exported ? (fn.ret ? null : `give \`${short}\` a result type`) : fn.ret ? `export \`${short}\`` : `export \`${short}\` and give it a result type`;
      return [{ short, needs }];
    });
    if (can.length === 0) return [];
    const list = (xs: readonly string[]): string => (xs.length === 1 ? xs[0]! : `${xs.slice(0, -1).join(", ")} and ${xs[xs.length - 1]}`);
    const shown = can.map((c) => `\`${c.short}\``);
    return [
      `if the ${what} is to hold whatever ${list(shown)} ${can.length === 1 ? "gives" : "give"}, write \`export const assumed = opaque(${can.map((c) => c.short).join(", ")});\` next to the ${what}s. ${can.length === 1 ? "It is then listed as an assumption" : "They are then listed as assumptions"}`,
      ...can.flatMap((c) => (c.needs ? [`for that, first ${c.needs}`] : [])),
    ];
  };

  /** Why a statement cannot be checked at all, if it cannot. */
  const unsupported = (src: LawSource): Diagnostic[] | null => {
    const law = src.decl;
    const what = src.axiom ? "axiom" : "law";
    const outside = [...closureOf(E.prog, refsOf(law.body))].filter((name) => E.rejected.has(name)).sort();
    if (outside.length)
      return [
        {
          code: "L0201",
          title: `${what} \`${src.short}\` mentions ${outside.map((n) => `\`${shortName(n)}\``).join(", ")}, outside the verifiable subset`,
          ...(law.at ? { at: law.at } : {}),
          label: `${src.axiom ? "an axiom" : "a law"} may only mention definitions that pass the subset gate`,
          notes: [],
          help: [`the reasons follow; fix them, or state the ${what} over definitions that are in the subset`, ...opaqueHelp(outside, what)],
        },
        ...outside.slice(0, 3).flatMap((name) => reasonsFor(name).slice(0, MAX_REASONS)),
      ];
    const failure = checkStatement(prog, broken, law);
    if (!failure) return null;
    const causes = [...closureOf(E.prog, refsOf(law.body)), ...datasOf(E.prog, law)].filter((name) => broken.has(name)).sort();
    return [fromFailure(failure), ...causes.slice(0, 3).map((name) => fromFailure(broken.get(name)!))];
  };

  // ---- axioms: assumed, never proved, but still tested ---------------------------

  type AxiomInfo = { readonly src: LawSource; status: AxiomReport["status"]; readonly statement?: string; readonly hash?: string };
  const axiomInfo = new Map<string, AxiomInfo>();
  for (const src of E.laws) {
    if (!src.axiom) continue;
    const law = src.decl;
    if (proofsOf.has(law.name))
      top.push({
        code: "L0122",
        title: `\`${src.short}\` is an axiom, so it has no proof`,
        at: proofsOf.get(law.name)![0]!.at,
        label: "an axiom is assumed, not proved",
        notes: [],
        help: ["to prove it, declare it with `law(...)` instead of `axiom(...)`"],
      });
    const why = unsupported(src);
    if (why) {
      top.push(...why);
      axiomInfo.set(law.name, { src, status: "unsupported" });
      continue;
    }
    const info: AxiomInfo = { src, status: "assumed", statement: statementText(law, src.written), hash: hashes.statementHash(law) };
    axiomInfo.set(law.name, info);
    // Always searched: a false axiom that goes unnoticed would let laws count as proved.
    const found = refute(prog, law);
    if (!found) continue;
    info.status = "refuted";
    top.push({
      code: "A0002",
      title: `axiom \`${src.short}\` is false`,
      ...(law.at ? { at: law.at } : {}),
      label: "the statement evaluates to `false` for the values below",
      notes: [{ label: "statement", text: info.statement ?? "" }, ...found.values.map(([name, value]) => ({ label: name, text: show(value) }))],
      help: ["anything follows from a false axiom: correct it or remove it; no law that relies on it is proved"],
    });
  }

  const unreadableAxioms: AxiomReport[] = [];
  for (const bad of E.badLaws) {
    if (bad.axiom) {
      top.push(bad.diag);
      unreadableAxioms.push({ name: bad.short, file: bad.file, status: "unsupported", usedBy: [] });
    } else prelims.push({ key: bad.name, law: bad.short, file: bad.file, order: position(bad.file, bad.at.start), status: "unsupported", diags: allProblems(bad.diag, files.get(bad.file), bad.whole).slice(0, MAX_REASONS), deps: [] });
  }

  for (const src of E.laws) {
    if (src.axiom) continue;
    const law = src.decl;
    const base = { key: law.name, law: src.short, file: src.file, order: position(src.file, law.at?.start ?? 0) };
    const why = unsupported(src);
    if (why) {
      prelims.push({ ...base, status: "unsupported", deps: [], diags: why });
      continue;
    }

    const statement = statementText(law, src.written);
    const models: Assumption[] = [...closureOf(E.prog, refsOf(law.body))]
      .filter((name) => E.models.has(name))
      .sort()
      .map((name) => ({ kind: "model", name: shortName(name), file: name.slice(0, name.lastIndexOf(":")), hash: hashes.defHash(name) }));
    const statementHash = hashes.statementHash(law);
    const found = proofsOf.get(law.name) ?? [];
    if (found.length === 0) {
      const fix = firstProof(src);
      prelims.push({
        ...base,
        decl: law,
        models,
        statement,
        statementHash,
        status: "open",
        deps: [],
        diags: [
          {
            code: "L0101",
            title: `law \`${src.short}\` has no proof`,
            ...(law.at ? { at: law.at } : {}),
            label: "every law needs one `prove`",
            notes: [{ label: "statement", text: statement }],
            help: [`start with: \`export const ${src.short}Proof = prove(${nearby(src.file) ? "" : "laws."}${src.short}, (${written(law).map((p) => p.name).join(", ")}) => hole());\``],
            ...(fix ? { fix } : {}),
          },
        ],
      });
      continue;
    }
    if (found.length > 1) {
      prelims.push({
        ...base,
        decl: law,
        models,
        statement,
        statementHash,
        status: "invalid-proof",
        deps: [],
        diags: [{ code: "L0102", title: `law \`${src.short}\` has ${found.length} proofs`, at: found[1]!.at, label: "a law is proved once", notes: [], help: ["remove all but one `prove` for this law"] }],
      });
      continue;
    }
    const source = found[0]!;
    const text = files.get(source.file) ?? "";
    const proof = sha256Hex(text.slice(source.span.start, source.span.end));
    try {
      const { names, proof: written, autos } = elaborateProof(E.world, source, law);
      const autoKey = `${statementHash}\n${law.name}\n${text.slice(source.span.start, source.span.end)}\n${source.span.start}`;
      const before = autos.length ? options.autos?.get(autoKey) : undefined;
      const { proof: term, stuck } = before ? { proof: before, stuck: new Map<never, never>() } : expand({ prog, laws, law, names }, written, autos);
      if (autos.length && stuck.size === 0) options.autos?.set(autoKey, term);
      // A law that is not proved may be false, and then it fits almost anywhere.
      const lawName = (key: string): string | null => (key !== law.name && (reliesOn(key, law.name) || !stands(key)) ? null : nameIn(source.file, key));
      const checked = checkLawProof(prog, laws, law, names, term, source.at);
      const result = {
        ...checked,
        holes: checked.holes.map((h) => {
          const at = [...stuck.keys()].find((s) => s.start === h.at?.start);
          return at ? unfinished(h, stuck.get(at)!) : h;
        }),
      };
      const status: Status = result.errors.length ? "invalid-proof" : result.holes.length ? "open" : "proved";
      const prelim: Prelim = { ...base, decl: law, models, statement, statementHash, proof, status, deps: result.deps, diags: [] };
      prelims.push(prelim);
      if (status !== "proved") unexplained.push({ prelim, input: { prog, laws, law, names, proof: term, lawName }, result });
    } catch (e) {
      if (!(e instanceof Reject || e instanceof RangeError)) throw e;
      prelims.push({ ...base, decl: law, models, statement, statementHash, proof, status: "invalid-proof", deps: [], diags: [e instanceof Reject ? e.diag : tooDeep(source.at)] });
    }
  }

  const byKey = new Map(prelims.map((p) => [p.key, p] as const));
  /** Does the proof of one law use another, directly or through other laws? */
  function reliesOn(key: string, other: string): boolean {
    const seen = new Set<string>();
    const stack = [...(byKey.get(key)?.deps ?? [])];
    while (stack.length) {
      const next = stack.pop()!;
      if (next === other) return true;
      if (seen.has(next)) continue;
      seen.add(next);
      stack.push(...(byKey.get(next)?.deps ?? []));
    }
    return false;
  }
  /** Is this an axiom, or a law with a proof that uses only such laws? */
  function stands(key: string, path: readonly string[] = []): boolean {
    if (axiomInfo.has(key)) return axiomInfo.get(key)!.status === "assumed";
    const law = byKey.get(key);
    return law?.status === "proved" && !path.includes(key) && law.deps.every((dep) => stands(dep, [...path, key]));
  }
  for (const { prelim, input, result } of unexplained) {
    if (options.focus !== undefined && options.focus !== prelim.key) {
      prelim.diags = [...result.errors, ...result.holes].map(fromFailure);
      continue;
    }
    const { errors, holes } = explainResult(input, result);
    const bound = [...(E.world.scopes.get(input.proof.at?.file ?? prelim.file)?.values.values() ?? [])];
    const usable = (name: string): boolean => bound.some((b) => b.k === "api" && b.name === name);
    prelim.diags = [...errors, ...holes].map(fromFailure).map((d) => {
      if (!d.fix) return d;
      const needs = [...new Set(d.fix.text.match(/\b(?:refl|auto|arith|absurd|hole|rewriteBack|rewrite|cases|eq)\b(?!:)/g) ?? [])].filter((name) => !usable(name));
      return needs.length ? { ...d, fix: { ...d.fix, needs }, help: [...d.help, `this needs ${needs.map((n) => `\`${n}\``).join(", ")} in the import from nocap-ts`] } : d;
    });
  }

  // The axioms a proof rests on: its own, and those of every law it uses.
  const usedMemo = new Map<string, ReadonlySet<string>>();
  const axiomsUsed = (key: string, path: ReadonlySet<string> = new Set()): ReadonlySet<string> => {
    const done = usedMemo.get(key);
    if (done) return done;
    const out = new Set<string>();
    if (!path.has(key))
      for (const dep of byKey.get(key)?.deps ?? []) {
        if (axiomInfo.has(dep)) out.add(dep);
        else for (const a of axiomsUsed(dep, new Set([...path, key]))) out.add(a);
      }
    usedMemo.set(key, out);
    return out;
  };
  // A false law has a counterexample. Looking for one never makes a law proved.
  for (const p of prelims) {
    if (!p.decl || (options.focus !== undefined && options.focus !== p.key)) continue;
    const rests = [...axiomsUsed(p.key)].map((key) => axiomInfo.get(key)!.src.short).sort();
    // Where nothing but the kernel stands behind the proof, a search that found nothing need not be repeated.
    // What an axiom proves is false when the axiom is, and the search may be all that shows it.
    const briefly = p.status === "proved" && rests.length === 0;
    const key = rests.length === 0 && p.statementHash !== undefined ? searchKey([calculusId, SEARCH_ID, ...(briefly ? ["briefly"] : [])], p.statementHash, prog, p.decl) : undefined;
    const found = key !== undefined && known.has(key) ? null : refute(prog, p.decl, briefly);
    if (!found) {
      if (key !== undefined) searched.add(key);
      continue;
    }
    const values = found.values.map(([name, value]) => [name, show(value)] as const);
    p.counterexample = Object.fromEntries(values);
    if (p.status === "proved" && rests.length)
      top.push({
        code: "A0003",
        title: `the ${rests.length === 1 ? "axiom" : "axioms"} ${rests.map((n) => `\`${n}\``).join(", ")} ${rests.length === 1 ? "proves" : "prove"} \`${p.law}\`, which is false`,
        label: rests.length === 1 ? "so the axiom is false" : "so at least one of them is false",
        notes: values.map(([name, value]) => ({ label: name, text: value })),
        help: ["correct the axiom, or remove it"],
      });
    else if (p.status === "proved")
      top.push({
        code: "K0900",
        title: `the kernel accepted a proof of \`${p.law}\`, but the law has a counterexample`,
        label: "this is a bug in nocap-ts: do not rely on this run",
        notes: values.map(([name, value]) => ({ label: name, text: value })),
        help: ["report it with the law, its definitions and the proof"],
      });
    p.status = "refuted";
    p.diags = [
      {
        code: "R0001",
        title: `law \`${p.law}\` is false`,
        ...(p.decl.at ? { at: p.decl.at } : {}),
        label: throwsFor(prog, p.decl, found.values) ? "the statement throws for the values below, so it does not return `true`" : "the statement evaluates to `false` for the values below",
        notes: [{ label: "statement", text: p.statement ?? "" }, ...values.map(([name, value]) => ({ label: name, text: value }))],
        help: ["no proof exists: fix the definitions the law mentions, or correct the law"],
      },
    ];
  }

  // A law is proved only if every law its proof relies on is proved, and the reliance is not circular.
  const settled = new Set<string>();
  const settle = (p: Prelim, path: readonly string[]): void => {
    if (settled.has(p.key)) return;
    if (p.status === "proved") {
      for (const dep of p.deps) {
        const axiom = axiomInfo.get(dep);
        if (axiom) {
          if (options.denyAxioms) {
            p.status = "invalid-proof";
            p.diags = [
              {
                code: "A0001",
                title: `the proof of \`${p.law}\` uses the axiom \`${axiom.src.short}\`, and this run allows none`,
                ...(axiom.src.decl.at ? { at: axiom.src.decl.at } : {}),
                label: "declared here",
                notes: [],
                help: ["prove it: declare it with `law(...)` and give it a `prove`", "or run without `--deny-axioms`"],
              },
            ];
            break;
          }
          if (axiom.status !== "assumed") {
            p.status = "open";
            p.diags = [
              {
                code: "L0104",
                title: `the proof of \`${p.law}\` relies on the axiom \`${axiom.src.short}\`, which is ${axiom.status === "refuted" ? "false" : "outside the verifiable subset"}`,
                label: "a proof is only as good as what it assumes",
                notes: [],
                help: ["correct the axiom, or prove the law without it"],
              },
            ];
            break;
          }
          continue;
        }
        const other = byKey.get(dep);
        if (!other) continue;
        if (path.includes(dep)) {
          p.status = "invalid-proof";
          p.diags = [
            {
              code: "P0402",
              title: `the proofs of ${[...path.slice(path.indexOf(dep)), p.key].map((k) => `\`${shortName(k)}\``).join(", ")} rely on each other in a circle`,
              label: "a law can only rely on laws that are proved without it",
              notes: [],
              help: ["prove one of them first, without the others"],
            },
          ];
          break;
        }
        settle(other, [...path, p.key]);
        if (other.status !== "proved") {
          p.status = "open";
          p.diags = [
            {
              code: "L0103",
              title: `the proof of \`${p.law}\` relies on \`${other.law}\`, which is ${other.status}`,
              label: "a proof is only as good as the laws it uses",
              notes: [],
              help: [`prove \`${other.law}\` first`],
            },
          ];
          break;
        }
      }
    }
    settled.add(p.key);
  };
  for (const p of prelims) settle(p, []);

  const opaquesOf = (p: Prelim): Assumption[] =>
    (p.decl?.params ?? []).flatMap((x): Assumption[] => {
      const o = E.opaques.get(x.name);
      return o ? [{ kind: "opaque", name: o.short, file: o.file, hash: sha256Hex(o.text) }] : [];
    });
  const allowed = options.allowOpaque ?? [];
  const isAllowed = (o: { readonly name: string; readonly file: string }): boolean => allowed.includes(o.name) || allowed.includes(`${o.file}:${o.name}`);
  if (options.denyAxioms) {
    for (const p of prelims) {
      const [first] = p.status === "proved" ? opaquesOf(p).filter((o) => !isAllowed(o)) : [];
      if (!first) continue;
      p.status = "invalid-proof";
      p.diags = [
        {
          code: "A0004",
          title: `\`${p.law}\` rests on the opaque function \`${first.name}\`, and this run ${allowed.length ? "does not allow it" : "allows none"}`,
          at: E.opaques.get(`@${first.file}:${first.name}`)!.at,
          label: "declared here",
          notes: [],
          help: [`write \`${first.name}\` in the verifiable subset, and take it out of \`opaque\``, `or allow it by name: \`--allow-opaque ${first.name}\``],
        },
      ];
    }
    // A name that is no opaque function would allow nothing, and say nothing: a slip of the pen.
    const declared = [...E.opaques.values()];
    for (const name of allowed)
      if (!declared.some((o) => name === o.short || name === `${o.file}:${o.short}`))
        top.push({ code: "A0005", title: `\`--allow-opaque\` names \`${name}\`, which is not declared opaque`, notes: [], help: [declared.length ? `declared opaque are ${declared.map((o) => `\`${o.short}\``).join(", ")}` : "declare it next to the laws: `export const assumed = opaque(f);`"] });
  }

  const assumptionsOf = (p: Prelim): Assumption[] => [
    ...(p.models ?? []),
    ...opaquesOf(p),
    ...[...axiomsUsed(p.key)].sort().flatMap((key): Assumption[] => {
      const info = axiomInfo.get(key)!;
      return [{ kind: "axiom", name: info.src.short, file: info.src.file, hash: info.hash ?? "" }];
    }),
  ];

  if (prelims.length === 0)
    top.push({ code: "L0001", title: "no laws found", label: "nothing was checked", notes: [], help: ["declare a law: `export const name = law((x: T): boolean => ...);`"] });

  const verdicts: Verdict[] = [...prelims]
    .sort((a, b) => a.order - b.order)
    .map((p) => {
      const axioms = assumptionsOf(p);
      const claim = p.statementHash !== undefined ? claimHash(calculusId, p.statementHash, axioms.map((a) => `${a.kind}:${a.hash}`)) : undefined;
      return {
      law: p.law,
      file: p.file,
      status: p.status,
      ...(p.statement !== undefined ? { statement: p.statement } : {}),
      ...(claim !== undefined ? { claim } : {}),
      ...(p.proof !== undefined ? { proof: p.proof } : {}),
      dependsOn: p.deps.filter((d) => !axiomInfo.has(d)).map(shortName),
      axioms,
      opaque: (p.decl?.params ?? []).filter((x) => isOpaque(x.name) && !E.opaques.has(x.name)).map((x) => shortName(x.name)),
      ...(p.counterexample !== undefined ? { counterexample: p.counterexample } : {}),
      diagnostics: p.diags.map((d) => toJson(d, files)),
      };
    });

  const axiomReports: AxiomReport[] = [...unreadableAxioms, ...[...axiomInfo.values()].map((info): AxiomReport => ({
    name: info.src.short,
    file: info.src.file,
    ...(info.statement !== undefined ? { statement: info.statement } : {}),
    ...(info.hash !== undefined ? { hash: info.hash } : {}),
    status: info.status,
    usedBy: prelims.filter((p) => axiomsUsed(p.key).has(info.src.decl.name)).map((p) => p.law),
  }))];

  const summary = Object.fromEntries(STATUSES.map((s) => [s, verdicts.filter((x) => x.status === s).length])) as Record<Status, number>;
  const report: Report = {
    tool: "nocap-ts",
    calculus: { id: calculusId, label: CALCULUS },
    ok: top.length === 0 && verdicts.length > 0 && verdicts.every((x) => x.status === "proved"),
    summary,
    files: E.read,
    verdicts,
    axioms: axiomReports,
    diagnostics: top.map((d) => toJson(d, files)),
  };
  return { report, searched };
};

/** Maps source texts to a report. */
export const check = (files: ReadonlyMap<string, string>, options: CheckOptions = {}): Report => checkKnowing(files, new Set(), options).report;

/** Adds what a saved report claimed and this one does not. Any difference makes the report not ok. */
export const against = (report: Report, savedJson: string): Report => {
  const extra = compareReceipt(savedJson, report).map((d) => toJson(d, new Map()));
  return extra.length ? { ...report, ok: false, diagnostics: [...report.diagnostics, ...extra] } : report;
};

/** The report as text: one line per law, then every diagnostic. */
export const renderReport = (report: Report): string => {
  const width = Math.max(0, ...report.verdicts.map((x) => x.status.length));
  const names = Math.max(0, ...report.verdicts.map((x) => x.law.length));
  const lines = report.verdicts.map(
    (x) =>
      `${x.status.padEnd(width)}  ${x.law.padEnd(names)}  ${x.file}${x.claim && x.status === "proved" ? `  claim ${x.claim.slice(0, 16)}` : ""}${
        x.axioms.length ? `  assumes ${x.axioms.map((a) => a.name).join(", ")}` : ""
      }`,
  );
  const assumed = report.verdicts.filter((x) => x.status === "proved" && x.axioms.length).length;
  for (const a of report.axioms) lines.push(`${a.status === "assumed" ? "axiom" : `axiom, ${a.status}`}  ${a.name}  ${a.file}${a.usedBy.length ? `  used by ${a.usedBy.join(", ")}` : "  unused"}`);
  const diagnostics = [...report.diagnostics, ...report.verdicts.flatMap((x) => x.diagnostics)].map((d) => d.rendered);
  const counts = STATUSES.filter((s) => report.summary[s] > 0).map((s) => `${report.summary[s]} ${s}`);
  return [
    ...lines,
    ...(diagnostics.length ? ["", diagnostics.join("\n\n")] : []),
    "",
    `${report.ok ? "ok" : "not ok"}: ${counts.join(", ") || "no laws"}${assumed ? `, ${assumed} of them under assumptions` : ""}; ${report.files.length} file${report.files.length === 1 ? "" : "s"} read (calculus ${report.calculus.label}, ${report.calculus.id.slice(0, 16)})`,
  ].join("\n");
};

export { render };
