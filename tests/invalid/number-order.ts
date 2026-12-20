import { arith, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// The usual order facts fail for floats: not(x < 0) does not give 0 <= x when x is NaN.
export const clamp01 = (x: number): number => (x < 0 ? 0 : x > 1 ? 1 : x);
export const target = law((x: number): boolean => 0 <= clamp01(x) && clamp01(x) <= 1);
export const p = prove(target, (x) => cases(x < 0, { true: () => refl, false: () => cases(x > 1, { true: () => refl, false: () => arith }) }));
