import { auto, law, prove } from "../../lib/nocap-ts.ts";

// The index counts what is gone through, not what is kept.
export const target = law((): boolean => ["a", "b", "c"].filter((x, i) => x !== "a" && i !== 1).length === 1 && ["a", "b", "c"].filter((x, i) => x !== "a" && i !== 1)[0] === "b");
export const proof = prove(target, () => auto);
