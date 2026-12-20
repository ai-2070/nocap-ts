import { eq, law, prove, refl } from "../../lib/nocap-ts.ts";

// Loops as they are usually written: leaving early, and filling in a set or a map.
export const WORDS = ["stop", "unsubscribe", "remove me"] as const;
export const firstWord = (text: string): string | null => {
  for (const word of WORDS) if (text === word) return word;
  return null;
};

export type Member = { readonly id: string; readonly handle: string };
export const mentioned = (named: readonly string[], everyone: readonly Member[], known: readonly Member[]): readonly string[] => {
  const byHandle = new Map(known.map((m) => [m.handle, m]));
  const out = new Set<string>();
  for (const handle of named) {
    if (handle === "here") for (const m of everyone) out.add(m.id);
    else {
      const found = byHandle.get(handle);
      if (found) out.add(found.id);
    }
  }
  return [...out];
};

export const firstBetween = (xs: readonly number[]): number => {
  for (const x of xs) {
    if (x < 10) continue;
    if (x > 100) break;
    return x;
  }
  return -1;
};

export const counts = (words: readonly string[]): ReadonlyMap<string, number> => {
  const seen = new Map<string, number>();
  for (const w of words) seen.set(w, (seen.get(w) ?? 0) + 1);
  return seen;
};

export const kept = (pairs: ReadonlyMap<string, number>): readonly string[] => {
  const out: string[] = [];
  for (const [k, v] of pairs) if (v > 1) out.push(k);
  return out;
};

// Sets given where an `Iterable` is wanted, and a set returned by its name once nothing changes it.
export type Agent = { readonly id: string; readonly paused: boolean };
export const awake = (wanted: readonly string[], agents: readonly Agent[], sender: string): readonly string[] => {
  const live = new Map(agents.map((a) => [a.id, a]));
  const keep = (ids: Iterable<string>): readonly string[] => [...ids].filter((id) => live.get(id)?.paused === false);
  const out = new Set<string>();
  for (const id of wanted) out.add(id);
  out.delete(sender);
  return keep(out);
};

export const awakeOnly = law((): boolean => eq(awake(["1", "2", "3", "1"], [{ id: "1", paused: false }, { id: "2", paused: true }, { id: "3", paused: false }], "3"), ["1"]));
export const awakeOnlyProof = prove(awakeOnly, () => refl);

export const words = law((): boolean => firstWord("stop") === "stop" && firstWord("go") === null);
export const wordsProof = prove(words, () => refl);

export const everyoneOnce = law((): boolean =>
  eq(mentioned(["here", "bo", "zed", "bo"], [{ id: "1", handle: "a" }, { id: "2", handle: "b" }], [{ id: "9", handle: "bo" }, { id: "1", handle: "x" }]), ["1", "2", "9"]));
export const everyoneOnceProof = prove(everyoneOnce, () => refl);

export const between = law((): boolean => firstBetween([1, 5, 50, 7]) === 50 && firstBetween([1, 200, 50]) === -1 && firstBetween([]) === -1);
export const betweenProof = prove(between, () => refl);

export const counted = law((): boolean => eq(counts(["a", "b", "a"]).get("a"), 2) && counts(["a", "b", "a"]).size === 2 && eq(kept(counts(["a", "b", "a"])), ["a"]));
export const countedProof = prove(counted, () => refl);
