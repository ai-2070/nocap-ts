import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A missing value is compared as `NaN`: neither less than 1n nor at least 1n.
export const target = law((x: bigint | undefined): boolean => x! < 1n || x! >= 1n);
export const proof = prove(target, () => auto);
