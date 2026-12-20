import { auto, eq, law, prove } from "../../lib/nocap-ts.ts";

// Spreading a set into an object gives `{}`.
export const target = law((s: ReadonlySet<string>): boolean => !eq({ ...s }, {}));
export const proof = prove(target, () => auto);
