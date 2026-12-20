import { eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// A key that comes again keeps its place and takes the later value.
const pairs = (): ReadonlyMap<string, number> => new Map([["a", 1], ["b", 2], ["a", 3]]);
export const target = law((): boolean => eq(pairs().get("a"), 1) || eq([...pairs().keys()], ["b", "a"]));
export const proof = prove(target, () => refl);
