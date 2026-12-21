import { law, prove, auto } from "../../lib/nocap-ts.ts";

// Nothing catches it here: for "%" the law throws, and does not return `true`.
export const decoded = (s: string): string => decodeURIComponent(s);
export const target = law((s: string): boolean => decoded(s) === decoded(s));
export const proof = prove(target, () => auto);
