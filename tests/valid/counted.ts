import { auto, cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Loops that count through an array.
export const lastPlace = (xs: readonly string[], x: string): number => {
  let at = -1;
  for (let i = 0; i < xs.length; i++) {
    if (xs[i] !== x) continue;
    at = i;
  }
  return at;
};
export const later = law((): boolean => lastPlace(["a", "b", "a", "c"], "a") === 2 && lastPlace([], "a") === -1);
export const laterProof = prove(later, () => refl);

export type Item = { readonly kind: "text"; readonly text: string } | { readonly kind: "gap" };
export type Page = { readonly items: readonly Item[] };
export const firstText = (page: Page): string | null => {
  for (let i = 0; i < page.items.length; ++i) {
    const item = page.items[i]!;
    if (item.kind === "text") return item.text;
  }
  return null;
};
export const skips = law((text: string, items: readonly Item[]): boolean => firstText({ items: [{ kind: "gap" }, { kind: "text", text }, ...items] }) === text);
export const skipsProof = prove(skips, () => refl);

export const rising = (xs: readonly number[]): boolean => {
  for (let i = 0; i < xs.length; i += 1) {
    const next = xs[i + 1];
    if (next !== undefined && next < xs[i]!) return false;
  }
  return true;
};
export const pairRises = law((a: number, b: number): boolean => rising([a, b]) === !(b < a));
export const pairRisesProof = prove(pairRises, (a, b) => cases(b < a, { true: () => refl, false: () => refl }));

export const pairsOf = (xs: readonly string[], ys: readonly string[]): readonly string[] => {
  const out: string[] = [];
  for (let i = 0; i < xs.length; i++) for (let j = 0; j < ys.length; j++) if (i !== j) out.push(xs[i]! + ys[j]!);
  return out;
};
export const crossed = law((): boolean => eq(pairsOf(["a", "b"], ["c", "d"]), ["ad", "bc"]));
export const crossedProof = prove(crossed, () => refl);

export const allKept = (xs: readonly bigint[]): readonly bigint[] => {
  const out: bigint[] = [];
  for (let i = 0; i < xs.length; i++) out.push(xs[i]!);
  return out;
};
export const twoKept = law((a: bigint, b: bigint): boolean => eq(allKept([a, b]), [a, b]));
export const twoKeptProof = prove(twoKept, () => auto);
