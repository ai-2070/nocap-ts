// A bot asks for changes on a piece of work until it is done, someone has to
// step in, or it has asked often enough. Ordinary TypeScript: the laws are about
// the counts, and hold whatever the texts are.

export interface Check {
  verdict: "done" | "changes" | "unclear";
  summary: string;
  /** What is new since the last check, in the checker's words. */
  progress?: string;
}

export interface Review {
  /** How often changes were asked for. */
  asked: number;
  /** Checks in a row without progress. */
  stalled: number;
  lastProgress: string | null;
}

export type Outcome =
  | { kind: "close"; text: string }
  | { kind: "ask"; text: string }
  | { kind: "escalate"; text: string };

/** Checks without progress before someone has to look. */
export const STALL_LIMIT = 3;

const normalized = (text: string): string => text.toLowerCase().replace(/[^\p{L}\p{N}]+/gu, " ").trim();

/** Is there progress, and is it not what was said the last time? */
const moved = (check: Check, review: Review): boolean => {
  const said = check.progress?.trim() ?? "";
  return said !== "" && normalized(said) !== normalized(review.lastProgress ?? "");
};

export const decide = (check: Check, review: Review, limit: number): Outcome => {
  const { verdict, summary } = check;
  if (verdict === "done") return { kind: "close", text: summary.trim() || "Done." };
  if (verdict === "unclear") return { kind: "escalate", text: `The check gave no answer: ${summary}` };
  if (review.asked >= limit) return { kind: "escalate", text: `Asked ${limit} time${limit === 1 ? "" : "s"}. ${summary}` };
  if (!moved(check, review) && review.stalled + 1 >= STALL_LIMIT) return { kind: "escalate", text: `No progress in ${STALL_LIMIT} checks. ${summary}` };
  return { kind: "ask", text: summary.trim() };
};

/** The review after a check. */
export const next = (review: Review, check: Check, limit: number): Review => ({
  asked: decide(check, review, limit).kind === "ask" ? review.asked + 1 : review.asked,
  stalled: moved(check, review) ? 0 : review.stalled + 1,
  lastProgress: check.progress?.trim() || review.lastProgress,
});

export const START: Readonly<Review> = { asked: 0, stalled: 0, lastProgress: null } as const;

/** The review after any number of checks. */
export const after = (checks: readonly Check[], review: Review, limit: number): Review =>
  checks.length === 0 ? review : after(checks.slice(1), next(review, checks[0]!, limit), limit);
