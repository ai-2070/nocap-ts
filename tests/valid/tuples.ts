import { auto, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Pairs, taken apart as they are written.
export type Pair = readonly [key: string, value: number];
export const swap = (p: Pair): readonly [number, string] => [p[1], p[0]];
export const keyOf = ([k]: Pair): string => k;
export const total = (ps: readonly Pair[]): number => ps.reduce((n: number, [, v]) => n + v, 0);
export const head = (xs: readonly string[]): string => {
  const [a = "none", ...rest] = xs;
  return rest.length === 0 ? a : `${a} and more`;
};
export const scores = (ps: readonly Pair[]): ReadonlyMap<string, number> => new Map(ps);

export const swapped = law((p: Pair): boolean => keyOf(p) === p[0] && swap(p)[1] === p[0] && swap(p).length === 2);
export const swappedProof = prove(swapped, () => auto);

export const summed = law((): boolean => total([["a", 1], ["b", 2]]) === 3 && head([]) === "none" && head(["x", "y"]) === "x and more");
export const summedProof = prove(summed, () => refl);

export const lastWins = law((): boolean => eq(scores([["a", 1], ["b", 3], ["a", 2]]).get("a"), 2) && scores([["a", 1], ["a", 2]]).size === 1);
export const lastWinsProof = prove(lastWins, () => refl);

// A cast that the types show already changes nothing.
export type Role = "admin" | "member";
export const admin = (): Role => "admin" as Role;
export const widen = (r: "member"): Role => r as Role;
export const cast = law((): boolean => admin() === "admin" && widen("member") === "member");
export const castProof = prove(cast, () => refl);
