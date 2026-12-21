import { law, prove, refl } from "../../lib/nocap-ts.ts";

// A set is iterable, but no array: it has no `length`.
export const count = (xs: readonly string[]): number => xs.length;
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const target = law((): boolean => count(new Set(["a"])) === 1);
export const proof = prove(target, () => refl);
