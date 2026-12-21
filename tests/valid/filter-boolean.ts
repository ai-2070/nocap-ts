import { law, prove, auto } from "../../lib/nocap-ts.ts";

// `filter(Boolean)` keeps what `if (x)` takes: no "", 0, -0, NaN, null or undefined.
export const words = (s: string): readonly string[] => s.split(" ").filter(Boolean);
export const present = (xs: readonly (string | null)[]): readonly (string | null)[] => xs.filter(Boolean);
export const nonZero = (xs: readonly number[]): readonly number[] => xs.filter(Boolean);
export const keepsTheTrue = law((): boolean => nonZero([0, 1, NaN, -0, 2]).length === 2 && present(["", null, "a"]).length === 1);
export const keepsTheTrueProof = prove(keepsTheTrue, () => auto);
export const anyText = law((): boolean => ["", "a"].some(Boolean) && !["", ""].some(Boolean) && ["a"].every(Boolean));
export const anyTextProof = prove(anyText, () => auto);
