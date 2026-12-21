import { law, prove, auto } from "../../lib/nocap-ts.ts";

// `??` works its right side out where the left is missing, and the throw there counts.
export const fail = (): string => {
  throw new Error("missing");
};
export const named = (s: string | null): string => s ?? fail();
export const target = law((s: string | null): boolean => named(s) === named(s));
export const proof = prove(target, () => auto);
