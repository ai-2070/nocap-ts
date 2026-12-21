import { auto, have, implies, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
import * as filter from "../../prelude/filter.ts";

// A rule about what a filter lets through, proved by citing the prelude instead of by induction.
export const ALLOWED: readonly string[] = ["read", "search"];
export const allowedOf = (tools: readonly string[]): readonly string[] => tools.filter((t) => ALLOWED.includes(t));

export const onlyAllowed = law((tools: readonly string[], t: string): boolean => !allowedOf(tools).includes(t) || ALLOWED.includes(t));
export const onlyAllowedProof = prove(onlyAllowed, (tools, t) =>
  have(implies(tools.filter((u) => ALLOWED.includes(u)).includes(t), ALLOWED.includes(t)), rewrite(filter.filteredPassed(tools, (u) => ALLOWED.includes(u), t), refl), () => auto),
);

export const nothingAdded = law((tools: readonly string[], t: string): boolean => !allowedOf(tools).includes(t) || tools.includes(t));
export const nothingAddedProof = prove(nothingAdded, (tools, t) =>
  have(implies(tools.filter((u) => ALLOWED.includes(u)).includes(t), tools.includes(t)), rewrite(filter.filteredFrom(tools, (u) => ALLOWED.includes(u), t), refl), () => auto),
);

export const allowedKept = law((tools: readonly string[], t: string): boolean => !(tools.includes(t) && ALLOWED.includes(t)) || allowedOf(tools).includes(t));
export const allowedKeptProof = prove(allowedKept, (tools, t) =>
  have(implies(tools.includes(t) && ALLOWED.includes(t), tools.filter((u) => ALLOWED.includes(u)).includes(t)), rewrite(filter.passedKept(tools, (u) => ALLOWED.includes(u), t), refl), () => auto),
);
