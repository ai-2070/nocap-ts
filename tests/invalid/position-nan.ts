import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `indexOf` compares with `===`, so it never finds `NaN`.
export const target = law((x: number): boolean => [x].indexOf(x) === 0);
export const proof = prove(target, () => auto);
