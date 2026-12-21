import { law, prove, auto } from "../../lib/nocap-ts.ts";

// What was thrown is not known to a proof.
export const message = (s: string): string => {
  try {
    return decodeURIComponent(s);
  } catch (e) {
    return String(e);
  }
};
export const target = law((s: string): boolean => message(s) !== "URIError: URI error");
export const proof = prove(target, () => auto);
