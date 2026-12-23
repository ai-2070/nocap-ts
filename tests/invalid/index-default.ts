import { auto, law, prove } from "../../lib/nocap-ts.ts";

// JavaScript passes the index for `by`, so its default is not used.
export const plus = (x: number, by = 0): boolean => by === 0;
export const target = law((x: number): boolean => [x, x].every(plus));
export const proof = prove(target, () => auto);
