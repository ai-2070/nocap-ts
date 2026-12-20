import { auto, cases, eq, implies, law, prove, rewrite } from "../../lib/nocap-ts.ts";

// A rule with many branches over a record: only its cases have to be looked at.
export type Answer = "yes" | "no" | "later";
export type Ask = { readonly answer: Answer; readonly note: string | null; readonly tries: bigint; readonly limit: bigint | null; readonly owner: boolean };
export type Next = { readonly tag: "stop"; readonly why: string } | { readonly tag: "again"; readonly tries: bigint };
export const next = (clean: (s: string) => string, a: Ask): Next => {
  if (a.answer === "yes") return { tag: "stop", why: "done" };
  const note: string = clean(a.note ?? "");
  if (note === "" && !a.owner) return { tag: "stop", why: "nothing said" };
  if (a.answer === "no") return { tag: "stop", why: note };
  const limit: bigint | null = a.limit;
  if (limit !== null && a.tries >= limit) return { tag: "stop", why: clean("too many") };
  return { tag: "again", tries: a.tries + 1n };
};
export const within = (n: Next, limit: bigint | null): boolean => n.tag === "stop" || limit === null || n.tries <= limit;

export const keepsLimit = law((clean: (s: string) => string, a: Ask): boolean => within(next(clean, a), a.limit));
export const keepsLimitProof = prove(keepsLimit, () => auto);

export const stops = (n: Next): boolean => n.tag === "stop";
export const yesStops = law((clean: (s: string) => string, a: Ask): boolean => implies(a.answer === "yes", stops(next(clean, a))));
export const yesStopsProof = prove(yesStops, (clean, a) => auto);

// It can finish a step, with the facts that the steps before it brought.
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });
export const addZero = law((x: Nat): boolean => eq(add(x, { tag: "zero" }), x));
export const addZeroProof = prove(addZero, (x) => cases(x, { zero: () => auto, succ: ({ pred }) => rewrite(addZero(pred), auto) }));
