import { cases, eq, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };

// Two functions that call each other; each call passes a smaller value.
export const isEven = (n: Nat): boolean => (n.tag === "zero" ? true : isOdd(n.pred));
export const isOdd = (n: Nat): boolean => (n.tag === "zero" ? false : isEven(n.pred));

export const evenOrOdd = law((n: Nat): boolean => isEven(n) === !isOdd(n));
export const evenOrOddProof = prove(evenOrOdd, (n) => cases(n, { zero: () => refl, succ: ({ pred }) => rewrite(evenOrOdd(pred), refl) }));

// A tree whose children are a list of trees, walked by two functions.
export type Tree = { readonly tag: "node"; readonly value: bigint; readonly kids: Forest };
export type Forest = { readonly tag: "none" } | { readonly tag: "more"; readonly first: Tree; readonly rest: Forest };
export const size = (t: Tree): bigint => 1n + sizeAll(t.kids);
export const sizeAll = (f: Forest): bigint => (f.tag === "none" ? 0n : size(f.first) + sizeAll(f.rest));
export const mirror = (t: Tree): Tree => ({ tag: "node", value: t.value, kids: mirrorAll(t.kids) });
export const mirrorAll = (f: Forest): Forest => (f.tag === "none" ? f : { tag: "more", first: mirror(f.first), rest: mirrorAll(f.rest) });

// One law for both functions, since laws may not rely on each other in a circle.
export const leafSize = law((v: bigint): boolean => size({ tag: "node", value: v, kids: { tag: "none" } }) === 1n);
export const leafSizeProof = prove(leafSize, () => refl);
export const mirrorLeaf = law((v: bigint): boolean => eq(mirror({ tag: "node", value: v, kids: { tag: "none" } }), { tag: "node", value: v, kids: { tag: "none" } }));
export const mirrorLeafProof = prove(mirrorLeaf, () => refl);
