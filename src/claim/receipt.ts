// Receipts. A saved report is only evidence about the calculus it was made
// under. Comparing a new report with a saved one says what no longer holds.
// A saved report is never used to accept a law: every run rechecks everything.

import type { Diagnostic } from "../diag/diagnostic.ts";

type SavedVerdict = { readonly law: string; readonly file: string; readonly status: string; readonly claim?: string };
type Saved = { readonly calculus: { readonly id: string }; readonly verdicts: readonly SavedVerdict[] };
type Current = Saved;

const isSaved = (x: unknown): x is Saved => {
  if (typeof x !== "object" || x === null) return false;
  const r = x as { calculus?: { id?: unknown }; verdicts?: unknown };
  return typeof r.calculus?.id === "string" && Array.isArray(r.verdicts) && r.verdicts.every((v) => typeof v?.law === "string" && typeof v?.status === "string" && (v.claim === undefined || typeof v.claim === "string"));
};

/** What a saved report claimed that the current one does not. */
export const compareReceipt = (savedJson: string, current: Current): readonly Diagnostic[] => {
  let saved: unknown;
  try {
    saved = JSON.parse(savedJson);
  } catch {
    saved = null;
  }
  if (!isSaved(saved))
    return [{ code: "K0003", title: "the saved report cannot be read", label: "expected the JSON printed by `nocap-ts check`", notes: [], help: ["save a new report: `nocap-ts check <files> > report.json`"] }];

  if (saved.calculus.id !== current.calculus.id)
    return [
      {
        code: "K0001",
        title: "the saved report was made under another calculus",
        label: "its claims say nothing about the rules in force now",
        notes: [
          { label: "saved", text: saved.calculus.id },
          { label: "current", text: current.calculus.id },
        ],
        help: ["this run has rechecked every law under the current rules; once it is ok, save its report as the new baseline"],
      },
    ];

  const out: Diagnostic[] = [];
  for (const before of saved.verdicts) {
    if (before.status !== "proved") continue;
    if (current.verdicts.some((v) => v.status === "proved" && v.claim === before.claim)) continue;
    const now = current.verdicts.find((v) => v.law === before.law && v.file === before.file);
    const changed = now?.status === "proved";
    out.push({
      code: "K0002",
      title: changed
        ? `\`${before.law}\` is proved, but it is no longer the claim that was saved`
        : `\`${before.law}\` was proved in the saved report and is ${now ? now.status : "missing"} now`,
      label: changed ? "the statement, or a definition it mentions, has changed" : "a law that held before does not hold in this run",
      notes: [
        { label: "saved claim", text: before.claim ?? "none" },
        ...(now?.claim ? [{ label: "current claim", text: now.claim }] : []),
      ],
      help: changed ? ["if the change is intended, save this run's report as the new baseline"] : [],
    });
  }
  return out;
};
