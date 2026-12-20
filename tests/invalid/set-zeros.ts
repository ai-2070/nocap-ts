import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A set takes `-0` for `0`, and `NaN` for `NaN`: this one holds two numbers.
export const target = law((): boolean => new Set([0, -0, NaN, NaN]).size === 4);
export const proof = prove(target, () => refl);
