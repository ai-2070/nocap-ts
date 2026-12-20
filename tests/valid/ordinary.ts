import { auto, cases, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// Ordinary TypeScript: an interface, cases told apart by `kind` and by `ok`,
// defaults, `?.`, `||`, spread, template literals and array methods.
export interface Ask {
  text: string;
  owner?: string | null;
  retries: number;
}
export type Reply = { kind: "answer"; text: string } | { kind: "refuse"; why: string };
export type Result = { ok: true; value: string } | { ok: false; error: string };

export const reply = (ask: Ask, limit = 3): Reply => {
  const { text, owner } = ask;
  if (!owner) return { kind: "refuse", why: "no one asked" };
  if (ask.retries >= limit) return { kind: "refuse", why: `${owner} asked too often` };
  return { kind: "answer", text: text || "(nothing)" };
};
export const toResult = (r: Reply): Result => (r.kind === "answer" ? { ok: true, value: r.text } : { ok: false, error: r.why });

export const ownerless = law((ask: Ask): boolean => ask.owner != null || reply(ask).kind === "refuse");
export const ownerlessProof = prove(ownerless, () => auto);
export const never = law((ask: Ask, limit: number): boolean => !(ask.retries >= limit) || !toResult(reply(ask, limit)).ok);
export const neverProof = prove(never, () => auto);
export const neverEmpty = law((ask: Ask): boolean => { const r = reply(ask); return r.kind === "refuse" || r.text !== ""; });
export const neverEmptyProof = prove(neverEmpty, () => auto);

// The arms of `cases` are named after what the field holds.
export const keeps = law((r: Reply): boolean => toResult(r).ok === (r.kind === "answer"));
export const keepsProof = prove(keeps, (r) => cases(r, { answer: ({ text }) => refl, refuse: () => refl }));
export const told = law((r: Result): boolean => (r.ok ? r.value : r.error) === (r.ok ? r.value : r.error));
export const toldProof = prove(told, (r) => cases(r, { true: ({ value }) => refl, false: ({ error }) => refl }));

// Laws about array methods are proved by induction like any other.
export const fits = (x: string): boolean => x !== "";
export const filtered = law((xs: readonly string[]): boolean => xs.filter(fits).every(fits));
export const filteredProof = prove(filtered, (xs) =>
  cases(xs, { nil: () => refl, cons: ({ head, tail }) => cases(head === "", { true: () => rewrite(filtered(tail), refl), false: () => rewrite(filtered(tail), refl) }) }),
);
