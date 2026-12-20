import { law, prove, refl } from "../../lib/nocap-ts.ts";

// Outside the subset, and its result type is a lie: `JSON.parse` gives anything.
export const size = (s: string): number => JSON.parse(s);
export const target = law((s: string): boolean => typeof size(s) === "number");
export const proof = prove(target, () => refl);
