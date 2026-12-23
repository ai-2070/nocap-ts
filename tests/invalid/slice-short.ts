import { auto, law, prove } from "../../lib/nocap-ts.ts";

// An array can have fewer elements than are asked for.
export const target = law((xs: readonly string[]): boolean => xs.slice(0, 2).length === 2);
export const proof = prove(target, () => auto);
