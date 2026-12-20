import { auto, law, prove } from "../../lib/nocap-ts.ts";
// `auto` looks at every case, and one of them is false.
export const clamp = (x: bigint, top: bigint): bigint => (x > top ? top : x);
export const target = law((x: bigint, top: bigint): boolean => clamp(x, top) >= 0n || x < 0n);
export const p = prove(target, (x, top) => auto);
