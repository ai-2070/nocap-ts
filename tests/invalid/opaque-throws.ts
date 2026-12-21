import { law, opaque, prove, auto } from "../../lib/nocap-ts.ts";

// An opaque function is taken to always return; one that may throw does not.
export const decode = (s: string): string => decodeURIComponent(s);
export const assumed = opaque(decode);
export const target = law((s: string): boolean => decode(s) === decode(s));
export const proof = prove(target, () => auto);
