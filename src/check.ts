// The whole verifier as one pure function: source texts in, a report out.
// It reads no file, clock, environment or cache; `main.ts` does the IO.

import { CALCULUS, CALCULUS_ID } from "./calculus-id.ts";
import { claimHash, hasher } from "./claim/claim.ts";
import { compareReceipt } from "./claim/receipt.ts";
import { sha256Hex } from "./claim/sha256.ts";
import { fromFailure, render, toJson, type Diagnostic, type JsonDiagnostic } from "./diag/diagnostic.ts";
import { explainResult } from "./diag/explain.ts";
import { checkLawProof, checkProgram, checkStatement, closureOf } from "./kernel/check.ts";
import { show, showType, shortName } from "./kernel/show.ts";
import { refsOf, type LawDecl } from "./kernel/term.ts";
import { Reject } from "./syntax/ast.ts";
import { elaborate, type ProofSource, type Resolutions } from "./syntax/elaborate.ts";
import { parseModule } from "./syntax/parser.ts";
import { elaborateProof } from "./syntax/proofs.ts";
import { refute } from "./refute/refute.ts";

export type Status = "proved" | "refuted" | "open" | "unsupported" | "invalid-proof";

export const STATUSES: readonly Status[] = ["proved", "refuted", "open", "unsupported", "invalid-proof"];

/** Something a law takes as given rather than proves. */
export type Assumption = {
  readonly kind: "model";
  readonly name: string;
  readonly file: string;
  /** Content hash of the model's definition. */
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
  /** What the statement assumes about the world: every model it mentions, directly or through definitions. */
  readonly axioms: readonly Assumption[];
  /** Arguments for which the statement is false. Only when refuted. */
  readonly counterexample?: Readonly<Record<string, string>>;
  readonly diagnostics: readonly JsonDiagnostic[];
};

export type Report = {
  readonly tool: "tsproof";
  readonly calculus: { readonly id: string; readonly label: number };
  /** True only when there is at least one law and every law is proved. */
  readonly ok: boolean;
  readonly summary: Readonly<Record<Status, number>>;
  readonly verdicts: readonly Verdict[];
  /** Problems that belong to no single law. */
  readonly diagnostics: readonly JsonDiagnostic[];
};

type Prelim = {
  readonly key: string;
  readonly law: string;
  readonly file: string;
  readonly order: number;
  status: Status;
  diags: Diagnostic[];
  readonly deps: readonly string[];
  readonly statement?: string;
  readonly claim?: string;
  readonly proof?: string;
  readonly decl?: LawDecl;
  readonly axioms?: readonly Assumption[];
  counterexample?: Readonly<Record<string, string>>;
};

const statementText = (law: LawDecl): string => `(${law.params.map((p) => `${p.name}: ${showType(p.type)}`).join(", ")}) => ${show(law.body)}`;

/**
 * `resolutions` says which loaded file each package import leads to. The
 * loader works that out; the checker takes it as given, like the files.
 */
export const check = (files: ReadonlyMap<string, string>, calculusId: string = CALCULUS_ID, resolutions: Resolutions = new Map()): Report => {
  const order = new Map([...files.keys()].map((f, i) => [f, i] as const));
  const E = elaborate(
    [...files].map(([file, text]) => parseModule(file, text)),
    resolutions,
  );
  const broken = checkProgram(E.prog);
  const laws = new Map(E.laws.map((l) => [l.decl.name, l.decl] as const));
  const badLaws = new Set(E.badLaws.map((l) => l.name));
  const hashes = hasher(E.prog);
  const top: Diagnostic[] = E.badProofs.map((p) => p.diag);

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
  const position = (file: string, start: number): number => (order.get(file) ?? 0) * 1e9 + start;

  for (const bad of E.badLaws)
    prelims.push({ key: bad.name, law: bad.short, file: bad.file, order: position(bad.file, bad.at.start), status: "unsupported", diags: [bad.diag], deps: [] });

  for (const src of E.laws) {
    const law = src.decl;
    const base = { key: law.name, law: src.short, file: src.file, order: position(src.file, law.at?.start ?? 0) };
    const outside = [...closureOf(E.prog, refsOf(law.body))].filter((name) => E.rejected.has(name)).sort();
    if (outside.length) {
      prelims.push({
        ...base,
        status: "unsupported",
        deps: [],
        diags: [
          {
            code: "L0201",
            title: `law \`${src.short}\` mentions ${outside.map((n) => `\`${shortName(n)}\``).join(", ")}, outside the verifiable subset`,
            ...(law.at ? { at: law.at } : {}),
            label: "a law may only mention definitions that pass the subset gate",
            notes: [],
            help: ["the reasons follow; fix them, or state the law over definitions that are in the subset"],
          },
          ...outside.slice(0, 3).map((name) => E.rejected.get(name)!),
        ],
      });
      continue;
    }
    const statementFailure = checkStatement(E.prog, broken, law);
    if (statementFailure) {
      const causes = [...closureOf(E.prog, refsOf(law.body))].filter((name) => broken.has(name)).sort();
      prelims.push({ ...base, status: "unsupported", deps: [], diags: [fromFailure(statementFailure), ...causes.slice(0, 3).map((name) => fromFailure(broken.get(name)!))] });
      continue;
    }

    const statement = statementText(law);
    const axioms: Assumption[] = [...closureOf(E.prog, refsOf(law.body))]
      .filter((name) => E.models.has(name))
      .sort()
      .map((name) => ({ kind: "model", name: shortName(name), file: name.slice(0, name.lastIndexOf(":")), hash: hashes.defHash(name) }));
    const claim = claimHash(
      calculusId,
      hashes.statementHash(law),
      axioms.map((a) => `${a.kind}:${a.hash}`),
    );
    const found = proofsOf.get(law.name) ?? [];
    if (found.length === 0) {
      prelims.push({
        ...base,
        decl: law,
        axioms,
        statement,
        claim,
        status: "open",
        deps: [],
        diags: [
          {
            code: "L0101",
            title: `law \`${src.short}\` has no proof`,
            ...(law.at ? { at: law.at } : {}),
            label: "every law needs one `prove`",
            notes: [{ label: "statement", text: statement }],
            help: [`start with: \`export const ${src.short}Proof = prove(laws.${src.short}, (${law.params.map((p) => p.name).join(", ")}) => hole());\``],
          },
        ],
      });
      continue;
    }
    if (found.length > 1) {
      prelims.push({
        ...base,
        decl: law,
        axioms,
        statement,
        claim,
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
      const { names, proof: term } = elaborateProof(E.world, source, law);
      const scope = E.world.scopes.get(source.file);
      const lawName = (key: string): string => {
        const short = shortName(key);
        for (const [local, binding] of scope?.values ?? []) {
          if (binding.k === "ns" && key === `${binding.file}:${short}`) return `${local}.${short}`;
          if (binding.k === "def" && binding.key === key) return local;
        }
        return short;
      };
      const result = explainResult({ prog: E.prog, laws, law, names, proof: term, lawName }, checkLawProof(E.prog, laws, law, names, term, source.at));
      const status: Status = result.errors.length ? "invalid-proof" : result.holes.length ? "open" : "proved";
      prelims.push({ ...base, decl: law, axioms, statement, claim, proof, status, deps: result.deps, diags: [...result.errors, ...result.holes].map(fromFailure) });
    } catch (e) {
      if (!(e instanceof Reject)) throw e;
      prelims.push({ ...base, decl: law, axioms, statement, claim, proof, status: "invalid-proof", deps: [], diags: [e.diag] });
    }
  }

  // A false law has a counterexample. Looking for one never makes a law proved.
  for (const p of prelims) {
    if (!p.decl) continue;
    const found = refute(E.prog, p.decl);
    if (!found) continue;
    const values = found.values.map(([name, value]) => [name, show(value)] as const);
    p.counterexample = Object.fromEntries(values);
    if (p.status === "proved")
      top.push({
        code: "K0900",
        title: `the kernel accepted a proof of \`${p.law}\`, but the law has a counterexample`,
        label: "this is a bug in tsproof: do not rely on this run",
        notes: values.map(([name, value]) => ({ label: name, text: value })),
        help: ["report it with the law, its definitions and the proof"],
      });
    p.status = "refuted";
    p.diags = [
      {
        code: "R0001",
        title: `law \`${p.law}\` is false`,
        ...(p.decl.at ? { at: p.decl.at } : {}),
        label: "the statement evaluates to `false` for the values below",
        notes: [{ label: "statement", text: p.statement ?? "" }, ...values.map(([name, value]) => ({ label: name, text: value }))],
        help: ["no proof exists: fix the definitions the law mentions, or correct the law"],
      },
    ];
  }

  // A law is proved only if every law its proof relies on is proved, and the reliance is not circular.
  const byKey = new Map(prelims.map((p) => [p.key, p] as const));
  const settled = new Set<string>();
  const settle = (p: Prelim, path: readonly string[]): void => {
    if (settled.has(p.key)) return;
    if (p.status === "proved") {
      for (const dep of p.deps) {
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

  if (prelims.length === 0)
    top.push({ code: "L0001", title: "no laws found", label: "nothing was checked", notes: [], help: ["declare a law: `export const name = law((x: T): boolean => ...);`"] });

  const verdicts: Verdict[] = [...prelims]
    .sort((a, b) => a.order - b.order)
    .map((p) => ({
      law: p.law,
      file: p.file,
      status: p.status,
      ...(p.statement !== undefined ? { statement: p.statement } : {}),
      ...(p.claim !== undefined ? { claim: p.claim } : {}),
      ...(p.proof !== undefined ? { proof: p.proof } : {}),
      dependsOn: p.deps.map(shortName),
      axioms: p.axioms ?? [],
      ...(p.counterexample !== undefined ? { counterexample: p.counterexample } : {}),
      diagnostics: p.diags.map((d) => toJson(d, files)),
    }));

  const summary = Object.fromEntries(STATUSES.map((s) => [s, verdicts.filter((x) => x.status === s).length])) as Record<Status, number>;
  return {
    tool: "tsproof",
    calculus: { id: calculusId, label: CALCULUS },
    ok: top.length === 0 && verdicts.length > 0 && verdicts.every((x) => x.status === "proved"),
    summary,
    verdicts,
    diagnostics: top.map((d) => toJson(d, files)),
  };
};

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
  const diagnostics = [...report.diagnostics, ...report.verdicts.flatMap((x) => x.diagnostics)].map((d) => d.rendered);
  const counts = STATUSES.filter((s) => report.summary[s] > 0).map((s) => `${report.summary[s]} ${s}`);
  return [
    ...lines,
    ...(diagnostics.length ? ["", diagnostics.join("\n\n")] : []),
    "",
    `${report.ok ? "ok" : "not ok"}: ${counts.join(", ") || "no laws"}${assumed ? `, ${assumed} of them under assumptions` : ""} (calculus ${report.calculus.label}, ${report.calculus.id.slice(0, 16)})`,
  ].join("\n");
};

export { render };
