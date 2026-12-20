import { absurd, arith, cases, concat, eq, have, hole, implies, law, prove, refl, rewrite, rewriteBack } from "../../lib/nocap-ts.ts";
export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => (a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) });

// Generic functions over arrays, higher-order arguments, and a tree.
export const map = <A, B>(f: (a: A) => B, xs: readonly A[]): readonly B[] => (xs.length === 0 ? [] : [f(xs[0]), ...map(f, xs.slice(1))]);
export const size = <T,>(xs: readonly T[]): bigint => (xs.length === 0 ? 0n : 1n + size(xs.slice(1)));
export const mapSize = law((xs: readonly bigint[]): boolean => size(map((x: bigint): bigint => x * 2n, xs)) === size(xs));
export const mapSizeProof = prove(mapSize, (xs) => cases(xs, { nil: () => refl, cons: ({ tail }) => rewrite(mapSize(tail), refl) }));
export const mapId = law((xs: readonly Nat[]): boolean => eq(map((x: Nat): Nat => x, xs), xs));
export const mapIdProof = prove(mapId, (xs) => cases(xs, { nil: () => refl, cons: ({ tail }) => rewrite(mapId(tail), refl) }));
export type Tree = { readonly tag: "leaf" } | { readonly tag: "node"; readonly left: Tree; readonly value: bigint; readonly right: Tree };
export const mirror = (t: Tree): Tree => (t.tag === "leaf" ? t : { tag: "node", left: mirror(t.right), value: t.value, right: mirror(t.left) });
export const mirrorTwice = law((t: Tree): boolean => eq(mirror(mirror(t)), t));
export const mirrorTwiceProof = prove(mirrorTwice, (t) => cases(t, { leaf: () => refl, node: ({ left, right }) => rewrite(mirrorTwice(left), rewrite(mirrorTwice(right), refl)) }));
export const count = (t: Tree): bigint => (t.tag === "leaf" ? 0n : count(t.left) + 1n + count(t.right));
export const mirrorCount = law((t: Tree): boolean => count(mirror(t)) === count(t));
export const mirrorCountProof = prove(mirrorCount, (t) => cases(t, { leaf: () => refl, node: ({ left, right }) => rewrite(mirrorCount(left), rewrite(mirrorCount(right), arith)) }));
