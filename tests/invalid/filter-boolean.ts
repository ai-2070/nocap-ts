import { law, prove, auto } from "../../lib/nocap-ts.ts";

// `NaN` is false to `Boolean`, as `0` and `-0` are: none of them is kept.
export const kept = (xs: readonly number[]): readonly number[] => xs.filter(Boolean);
export const target = law((): boolean => kept([NaN, 0, -0, 3]).length === 2);
export const proof = prove(target, () => auto);
