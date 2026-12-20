import { law, prove, refl } from "../../lib/nocap-ts.ts";

// `T` could be an object type, and then `has` compares identity.
export const contains = <T,>(s: ReadonlySet<T>, x: T): boolean => s.has(x);
export const target = law((): boolean => contains(new Set([{ id: "a" }]), { id: "a" }));
export const proof = prove(target, () => refl);
