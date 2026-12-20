import { law, prove, refl } from "../../lib/nocap-ts.ts";

// The field a set's elements are kept in is no field of a JavaScript set.
const ITEMS: "'items" = "'items";
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const peek = (s: ReadonlySet<string>): readonly string[] => s[ITEMS];
export const target = law((): boolean => peek(new Set(["a"])).length === 1);
export const proof = prove(target, () => refl);
