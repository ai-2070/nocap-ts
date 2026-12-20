import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Records (one case, no tag), strings and a switch.
export type Point = { readonly x: bigint; readonly y: bigint };
export const swap = (p: Point): Point => ({ x: p.y, y: p.x });
export const swapTwice = law((p: Point): boolean => eq(swap(swap(p)), p));
export const swapTwiceProof = prove(swapTwice, (p) => cases(p, { record: () => refl }));
export type Color = { readonly tag: "red" } | { readonly tag: "green" } | { readonly tag: "blue" };
export function name(c: Color): string {
  switch (c.tag) {
    case "red":
      return "red";
    case "green":
      return "green";
    default:
      return concat("bl", "ue");
  }
}
export const next = (c: Color): Color => (c.tag === "red" ? { tag: "green" } : c.tag === "green" ? { tag: "blue" } : { tag: "red" });
export const cycle = law((c: Color): boolean => eq(next(next(next(c))), c));
export const cycleProof = prove(cycle, (c) => cases(c, { red: () => refl, green: () => refl, blue: () => refl }));
export const blueName = law((c: Color): boolean => implies(name(c) === "blue", eq(c, { tag: "blue" })));
export const blueNameProof = prove(blueName, (c) => cases(c, { red: () => refl, green: () => refl, blue: () => refl }));
