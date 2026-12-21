import { law, prove, auto } from "../../lib/nocap-ts.ts";

// A case is left out only when it can be given for the second type. `{ kind: "c"; n: number }`
// cannot be given for `{ kind: "c"; m: string }`, so TypeScript keeps it.
export type Who = { kind: "b" } | { kind: "c"; n: number };
export type NotC = Exclude<Who, { kind: "c"; m: string }>;
export const target = law((w: NotC): boolean => w.kind === "b");
export const proof = prove(target, () => auto);
