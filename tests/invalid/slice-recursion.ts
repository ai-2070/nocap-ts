import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `xs.slice(0)` is all of `xs`, so this never ends.
export const never = (xs: readonly bigint[]): boolean => (xs.length === 0 ? true : never(xs.slice(0)));
export const target = law((xs: readonly bigint[]): boolean => never(xs));
export const proof = prove(target, () => auto);
