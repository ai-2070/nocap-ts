import { law, prove, auto } from "../../lib/nocap-ts.ts";

// `Exclude` leaves out the cases it names, and keeps the others.
export type Who = { kind: "a" } | { kind: "b" } | { kind: "c"; n: number };
export type NotA = Exclude<Who, { kind: "a" }>;
// False: `{ kind: "b" }` is a `NotA`.
export const target = law((w: NotA): boolean => w.kind === "c");
export const proof = prove(target, () => auto);
