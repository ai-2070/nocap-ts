import { eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// A set goes through its elements in the order they were added, so these two differ.
export const target = law((): boolean => eq(new Set(["b", "a"]), new Set(["a", "b"])));
export const proof = prove(target, () => refl);
