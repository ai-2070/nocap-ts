import { auto, law, prove } from "../../lib/nocap-ts.ts";

// Past the end of a tuple there is `undefined`, of no type that it declares.
const AT: 0 | 1 | 2 = 2;
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const last = (t: readonly [string, string]): string => t[AT];
export const target = law((t: readonly [string, string]): boolean => typeof last(t) === "string");
export const proof = prove(target, () => auto);
