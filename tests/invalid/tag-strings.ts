import { auto, law, prove } from "../../lib/nocap-ts.ts";

// One object type whose `tag` can be either of two strings: both have to be looked at.
export type Mark = { readonly tag: "old" | "new"; readonly n: bigint };
export const target = law((m: Mark): boolean => m.tag === "old");
export const proof = prove(target, () => auto);
