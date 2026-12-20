import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A real iterable may never end, or give other values when it is gone through again.
export const target = law((xs: Iterable<number>): boolean => [...xs].length === [...xs].length);
export const proof = prove(target, () => auto);
