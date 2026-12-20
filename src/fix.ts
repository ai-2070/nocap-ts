// Applies the steps that the kernel has already accepted, until laws are
// proved. There is no search here: each step is the suggestion that `check`
// prints, applied as written, and everything is checked again after it.
//
// Only proofs are written, and the names they need imported. A law that does
// not end up proved leaves no trace, so a file never gets half a proof.

import type { Report, Verdict } from "./check.ts";
import { parseModule } from "./syntax/parser.ts";

/**
 * How many rounds of steps one law gets, and how many goals in all of them
 * together: looking for a step takes long, and a proof can have more goals after
 * each round. One that is still open then needs an idea, such as a lemma. Cases
 * alone are no reason for a long proof, as `auto` is one step.
 */
const MAX_STEPS = 16;
const MAX_GOALS = 80;

export type Fixed = {
  /** The files that changed, with their new text. */
  readonly files: ReadonlyMap<string, string>;
  /** The laws that are proved now and were not, in the order they were proved. */
  readonly laws: readonly { readonly law: string; readonly file: string }[];
};

/** The names that a step can need. */
const STEPS = ["refl", "auto", "arith", "absurd", "hole", "rewriteBack", "rewrite", "cases", "eq"] as const;

const eolOf = (text: string): string => (text.includes("\r\n") ? "\r\n" : "\n");

/** Adds names to the import from nocap-ts, or a new import when there is none to add to. */
export const withImports = (file: string, text: string, needs: readonly string[]): string => {
  if (needs.length === 0) return text;
  const own = parseModule(file, text).decls.find((d) => d.k === "import" && /(^|\/)nocap-ts(\.ts)?$/.test(d.from) && /^import\s*\{/.test(text.slice(d.at.start)));
  if (!own) {
    const from = parseModule(file, text).decls.flatMap((d) => (d.k === "import" && /(^|\/)nocap-ts(\.ts)?$/.test(d.from) ? [d.from] : []))[0] ?? "nocap-ts";
    const start = text.startsWith("#!") ? text.indexOf("\n") + 1 : 0;
    return `${text.slice(0, start)}import { ${needs.join(", ")} } from ${JSON.stringify(from)};${eolOf(text)}${text.slice(start)}`;
  }
  const open = text.indexOf("{", own.at.start) + 1;
  const close = text.indexOf("}", open);
  const before = text.slice(0, close).trimEnd();
  const names = needs.join(", ");
  // After a comment the names could become part of it.
  if (/\/[/*]/.test(text.slice(open, close))) return `${text.slice(0, open)} ${names},${text.slice(open)}`;
  return `${before}${/[{,]$/.test(before) ? " " : ", "}${names}${text.slice(before.length, close) || " "}${text.slice(close)}`;
};

/** Applies the steps found for one law, last one first, so that the places of the others stay right. */
const applied = (files: ReadonlyMap<string, string>, verdict: Verdict, mayEdit: (file: string) => boolean): ReadonlyMap<string, string> | null => {
  const fixes = verdict.diagnostics.flatMap((d) => (d.fix ? [d.fix] : [])).sort((a, b) => b.at.start - a.at.start);
  if (fixes.length === 0 || fixes.some((f) => !mayEdit(f.at.file))) return null;
  // A goal that no step helps with stays, whatever becomes of the others. An error can go away with another step.
  if (verdict.status === "open" && fixes.length < verdict.diagnostics.length) return null;
  const out = new Map(files);
  const needs = new Map<string, Set<string>>();
  for (const { at, text, needs: names } of fixes) {
    const old = out.get(at.file)!;
    out.set(at.file, old.slice(0, at.start) + text.replaceAll("\n", eolOf(old)) + old.slice(at.end));
    needs.set(at.file, new Set([...(needs.get(at.file) ?? []), ...names]));
  }
  for (const [file, names] of needs) out.set(file, withImports(file, out.get(file)!, [...names]));
  return out;
};

/** Takes out imported names that were only needed on the way, such as `hole`. */
const tidied = (files: ReadonlyMap<string, string>, before: ReadonlyMap<string, string>): ReadonlyMap<string, string> => {
  const out = new Map(files);
  for (const [file, text] of files) {
    const old = before.get(file)!;
    if (text === old) continue;
    const uses = (source: string, name: string): number => source.match(new RegExp(`\\b${name}\\b`, "g"))?.length ?? 0;
    for (const name of STEPS) if (uses(old, name) === 0 && uses(text, name) === 1) out.set(file, out.get(file)!.replace(new RegExp(`,\\s*\\b${name}\\b|\\b${name}\\b,[^\\S\\n]*`), ""));
  }
  return out;
};

/** Is everything that was proved still proved, as the same claim? */
const keeps = (before: Report, after: Report): boolean => {
  const now = new Map(after.verdicts.map((v) => [`${v.file}:${v.law}`, v]));
  return before.verdicts.every((v) => v.status !== "proved" || (now.get(`${v.file}:${v.law}`)?.status === "proved" && now.get(`${v.file}:${v.law}`)?.claim === v.claim));
};

/** `mayEdit` says which files can be written. A law that needs a change in another one is left alone. */
export const fix = (files: ReadonlyMap<string, string>, mayEdit: (file: string) => boolean, check: (files: ReadonlyMap<string, string>, focus?: string) => Report): Fixed => {
  const laws: { law: string; file: string }[] = [];
  let current = files;
  const find = (report: Report, v: { law: string; file: string }): Verdict | undefined => report.verdicts.find((x) => x.law === v.law && x.file === v.file);
  for (;;) {
    let last = check(current);
    const open = last.verdicts.filter((v) => (v.status === "open" || v.status === "invalid-proof") && v.diagnostics.some((d) => d.fix));
    let progress = false;
    for (const law of open) {
      const key = `${law.file}:${law.law}`;
      let next: ReadonlyMap<string, string> | null = current;
      let goals = 0;
      for (let step = 0; step < MAX_STEPS && next !== null; step++) {
        const report: Report = check(next, key);
        const verdict = find(report, law);
        if (verdict?.status === "proved") {
          const clean = tidied(next, current);
          const after = check(clean, key);
          if (!keeps(last, after) || find(after, law)?.status !== "proved") break;
          current = clean;
          last = after;
          laws.push({ law: law.law, file: law.file });
          progress = true;
          break;
        }
        goals += verdict?.diagnostics.length ?? 0;
        next = verdict && verdict.status !== "refuted" && goals <= MAX_GOALS ? applied(next, verdict, mayEdit) : null;
      }
    }
    // A law that waited for a lemma may go through now.
    if (!progress) break;
  }
  return { files: new Map([...current].filter(([file, text]) => files.get(file) !== text)), laws };
};
