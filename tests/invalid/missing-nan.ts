import { auto, eq, law, prove } from "../../lib/nocap-ts.ts";

// Numbers that may be missing are compared by `===`, as numbers: `0 === -0`, and they are not the same value.
export const target = law((x: number | undefined, y: number | undefined): boolean => x !== y || eq(x, y));
export const proof = prove(target, () => auto);
