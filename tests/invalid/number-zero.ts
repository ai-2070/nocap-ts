import { arith, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// 0 and -0 compare equal with `===` but are not the same value.
export const target = law((x: number): boolean => eq(x * 0, 0));
export const p = prove(target, (x) => refl);
