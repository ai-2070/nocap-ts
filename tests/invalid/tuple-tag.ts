import { auto, law, prove } from "../../lib/nocap-ts.ts";

// A tuple is an array: it has no field that tells it apart, whatever the model calls its case.
export const target = law((t: readonly [string, number]): boolean =>
  // @ts-expect-error TypeScript rejects this too; the verifier must reject it on its own.
  t.tag === "?Tuple2",
);
export const proof = prove(target, () => auto);
