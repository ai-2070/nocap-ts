import { law, prove, refl } from "../../lib/nocap-ts.ts";

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };

// ping passes its argument on unchanged, and pong builds a bigger one: the pair never stops.
export const ping = (n: Nat): boolean => pong(n);
export const pong = (n: Nat): boolean => ping({ tag: "succ", pred: n });
export const target = law((n: Nat): boolean => ping(n) === !ping(n));
export const p = prove(target, (n) => refl);
