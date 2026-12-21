import { law, prove, auto, refl } from "../../lib/nocap-ts.ts";

// `try` around a JavaScript function that throws for some arguments. A law holds
// whatever the function gives, and wherever it throws.
export const decoded = (s: string): string | null => {
  let text: string;
  try {
    text = decodeURIComponent(s);
  } catch {
    return null;
  }
  return text;
};
// `||` leaves the right side out when the left is true: there, `decodeURIComponent` would throw.
export const decodedIsTheDecoding = law((s: string): boolean => decoded(s) === null || decoded(s) === decodeURIComponent(s));
export const decodedIsTheDecodingProof = prove(decodedIsTheDecoding, () => auto);

export const secure = (s: string): boolean => {
  try {
    return new URL(s).protocol === "https:";
  } catch {
    return false;
  }
};
export const hostOf = (s: string): string | null => {
  try {
    const url = new URL(s);
    if (url.protocol !== "https:") return null;
    return url.hostname;
  } catch {
    return null;
  }
};
export const onlySecureHosts = law((s: string): boolean => hostOf(s) === null || secure(s));
export const onlySecureHostsProof = prove(onlySecureHosts, () => auto);

// A `let` that a loop changes, and one that `catch` gives a value.
export const count = (xs: readonly string[], word: string): number => {
  let n = 0;
  for (const x of xs) {
    if (x === word) n += 1;
  }
  return n;
};
export const countsTwo = law((): boolean => count(["a", "b", "a"], "a") === 2);
export const countsTwoProof = prove(countsTwo, () => refl);

export const lengths = (xs: readonly string[]): number => {
  let total = 0;
  for (const x of xs) {
    try {
      total += decodeURIComponent(x).length;
    } catch {
      continue;
    }
  }
  return total;
};
export const noLengths = law((): boolean => lengths([]) === 0);
export const noLengthsProof = prove(noLengths, () => refl);

export const label = (s: string): string => {
  let out = "none";
  if (s.length > 0) out = s;
  return out;
};
export const labelled = law((s: string): boolean => label(s) !== "" );
export const labelledProof = prove(labelled, () => auto);
