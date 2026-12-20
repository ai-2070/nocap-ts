import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A set has no field that tells it apart, whatever the model calls its case.
// @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
export const target = law((s: ReadonlySet<string>): boolean => s.tag === "?Set");
export const proof = prove(target, () => auto);
