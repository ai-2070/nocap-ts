import { auto, eq, have, law, prove, refl } from "../../lib/nocap-ts.ts";

// Methods that only the proof uses: no function or law here brings them in.
export const same = law((n: number, xs: readonly string[]): boolean => eq([...xs], xs) || n === 0);
export const sameProof = prove(same, (n, xs) =>
  have(xs.slice(0, 0).length === 0, refl, () => have([n, 1].indexOf(n) === [n, 1].indexOf(n), auto, () => auto)),
);
