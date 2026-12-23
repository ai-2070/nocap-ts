import { auto, law, prove } from "../../lib/nocap-ts.ts";

// The first index is 0.
export const target = law((x: string): boolean => [x].some((_, i) => i === 1));
export const proof = prove(target, () => auto);
