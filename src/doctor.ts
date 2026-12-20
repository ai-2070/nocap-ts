// What could be proved about as it stands, and what keeps the rest out. Like
// `check` it is one pure function from source texts to a report, and it uses
// the same front end and kernel: a declaration is provable when a law may
// mention it.

import { fromFailure, toJson, type Diagnostic, type JsonDiagnostic } from "./diag/diagnostic.ts";
import { allProblems } from "./diag/problems.ts";
import { admit } from "./kernel/check.ts";
import { shortName } from "./kernel/show.ts";
import { refsOf } from "./kernel/term.ts";
import { elaborate, type Resolutions } from "./syntax/elaborate.ts";
import { parseModule } from "./syntax/parser.ts";

export type Finding = {
  readonly name: string;
  readonly file: string;
  readonly kind: "function" | "constant" | "type" | "other";
  readonly provable: boolean;
  /** What has to change in it. Empty when it only waits for others. */
  readonly problems: readonly JsonDiagnostic[];
  /** Declarations it uses that are not provable. */
  readonly waitsFor: readonly string[];
};

export type DoctorReport = {
  readonly tool: "nocap-ts";
  readonly summary: { readonly functions: number; readonly provable: number; readonly waiting: number; readonly oneProblem: number };
  readonly findings: readonly Finding[];
  /** Files that could not be read at all. */
  readonly diagnostics: readonly JsonDiagnostic[];
};

/** `about` names the files to report on; `files` also holds what they import. */
export const doctor = (files: ReadonlyMap<string, string>, about: readonly string[], resolutions: Resolutions = new Map()): DoctorReport => {
  const E = elaborate(
    [...files].map(([file, text]) => parseModule(file, text)),
    resolutions,
  );
  const { prog, broken } = admit(E.prog);
  const apart = new Set([...E.laws.map((l) => l.decl.name), ...E.badLaws.map((l) => l.name), ...E.proofs.map((p) => `${p.file}:${p.name}`)]);
  const isOut = (name: string): boolean => E.rejected.has(name) || broken.has(name);

  const findings: Finding[] = [];
  for (const file of about) {
    const scope = E.world.scopes.get(file);
    const text = files.get(file);
    if (!scope || text === undefined) continue;
    for (const [name, d] of [...scope.own, ...scope.ownTypes]) {
      const key = `${file}:${name}`;
      if (apart.has(key)) continue;
      const source = text.slice(d.at.start, d.at.end);
      const kind = d.k === "type" ? "type" : d.k === "const" ? (d.init.k === "arrow" ? "function" : "constant") : /^(?:export\s+)?(?:default\s+)?(?:async\s+)?(?:function\b|(?:const|let|var)\s+[\w$]+\s*(?::[^=]*)?=\s*(?:async\s*)?(?:<[^>]*>\s*)?(?:\(|[\w$]+\s*=>))/.test(source) ? "function" : "other";
      const reason = d.k === "type" ? E.typeProblem(file, name) : (E.rejected.get(key) ?? null);
      const failure = broken.get(key);
      const def = E.prog.defs.get(key);
      const waitsFor = def ? [...refsOf(def.body)].filter((other) => other !== key && isOut(other)).map(shortName).sort() : [];
      let problems: readonly Diagnostic[] = [];
      if (reason) problems = allProblems(reason, text, d.at);
      // Mentioning something that is out is not a problem of its own.
      else if (failure && waitsFor.length === 0) problems = [fromFailure(failure)];
      const provable = d.k === "type" ? !reason && !failure : prog.defs.has(key);
      findings.push({ name, file, kind, provable, problems: provable ? [] : problems.map((p) => toJson(p, files)), waitsFor: provable ? [] : waitsFor });
    }
  }
  const functions = findings.filter((f) => f.kind === "function");
  return {
    tool: "nocap-ts",
    summary: {
      functions: functions.length,
      provable: functions.filter((f) => f.provable).length,
      waiting: functions.filter((f) => !f.provable && f.problems.length === 0).length,
      oneProblem: functions.filter((f) => f.problems.length === 1).length,
    },
    findings,
    diagnostics: E.unreadable.map((d) => toJson(d, files)),
  };
};

/** The report as text: each file with what is provable in it, the rest with its problems, the closest to done first. */
export const renderDoctor = (report: DoctorReport): string => {
  const out: string[] = [];
  for (const file of new Set(report.findings.map((f) => f.file))) {
    const here = report.findings.filter((f) => f.file === file);
    const good = here.filter((f) => f.provable && f.kind !== "type");
    const bad = here.filter((f) => !f.provable).sort((a, b) => a.problems.length - b.problems.length);
    if (good.length + bad.length === 0) continue;
    out.push(file);
    if (good.length) out.push(`  ready    ${good.map((f) => f.name).join(", ")}`);
    for (const f of bad) {
      out.push(`  blocked  ${f.name}${f.problems.length ? "" : `: uses ${f.waitsFor.map((n) => `\`${n}\``).join(", ")}`}`);
      for (const p of f.problems) out.push(`             ${p.line === undefined ? "" : `line ${p.line}: `}${p.title}${p.help[0] ? `; ${p.help[0]}` : ""}`);
    }
    out.push("");
  }
  for (const d of report.diagnostics) out.push(d.rendered, "");
  const { functions, provable, waiting, oneProblem } = report.summary;
  out.push(
    functions === 0
      ? "no functions found"
      : `${provable} of ${functions} function${functions === 1 ? "" : "s"} ready for laws${oneProblem ? `; ${oneProblem} more need${oneProblem === 1 ? "s" : ""} one change` : ""}${waiting ? `; ${waiting} only wait${waiting === 1 ? "s" : ""} for others` : ""}`,
  );
  return out.join("\n");
};

