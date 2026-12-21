import { auto, law, prove } from "../../lib/nocap-ts.ts";

// `null` and `undefined` are two values: `===` tells them apart.
export const target = law((x: number | null | undefined): boolean => (x === null ? x === undefined : true));
export const proof = prove(target, () => auto);
