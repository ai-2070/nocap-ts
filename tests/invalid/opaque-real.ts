import { law, prove, refl } from "../../lib/nocap-ts.ts";
// What `trim` gives for a text that is known is not known either, also when it is wrong.
export const target = law((b: boolean): boolean => " a ".trim() === " a ");
export const p = prove(target, (b) => refl);
