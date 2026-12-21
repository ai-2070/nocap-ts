import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `null` is compared as 0, so `null >= 0` holds. The verifier must not read it as missing.
export const target = law((x: number | null): boolean => !(x! >= 0) || x !== null);
export const proof = prove(target, () => auto);
