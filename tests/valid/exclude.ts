import { law, prove, auto } from "../../lib/nocap-ts.ts";

// `Exclude` and `Extract` on a union of objects, by the field that tells its cases apart.
export type Sender = { kind: "person"; id: string } | { kind: "agent"; id: string } | { kind: "system" };
export type Speaking = Exclude<Sender, { kind: "system" }>;
export type Quiet = Extract<Sender, { kind: "system" }>;

export const idOf = (who: Speaking): string => (who.kind === "agent" ? `agent:${who.id}` : who.id);
// Once `system` is ruled out, the sender is one of the cases that are left.
export const named = (who: Sender): string => {
  if (who.kind === "system") return "";
  return idOf(who);
};
export const personById = law((who: Sender): boolean => who.kind !== "person" || named(who) === who.id);
export const personByIdProof = prove(personById, () => auto);

// And it can be given where the whole union is expected.
export const widen = (who: Speaking): Sender => who;
export const neverSystem = law((who: Speaking): boolean => widen(who).kind !== "system");
export const neverSystemProof = prove(neverSystem, () => auto);

export const isQuiet = (who: Quiet): boolean => who.kind === "system";
export const quiet = law((who: Quiet): boolean => isQuiet(who));
export const quietProof = prove(quiet, () => auto);
