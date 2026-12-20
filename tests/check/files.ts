// Test helper: an in-memory project. The verifier itself never reads files.
import { readFileSync } from "node:fs";

const api = readFileSync("lib/nocap-ts.ts", "utf8");

export const NAT = `export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };
export const zero: Nat = { tag: "zero" };
export const add = (a: Nat, b: Nat): Nat => a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) };
`;

export const LAWS = `import { eq, law } from "./nocap-ts.ts";
import { add, zero, type Nat } from "./nat.ts";
export const addZero = law((x: Nat): boolean => eq(add(x, zero), x));
`;

export const proofs = (body: string): string => `import { absurd, cases, have, hole, prove, refl, rewrite, rewriteBack } from "./nocap-ts.ts";
import * as laws from "./laws.ts";
${body}
`;

export const GOOD = proofs(`export const addZero = prove(laws.addZero, (x) =>
  cases(x, { zero: () => refl, succ: ({ pred }) => rewrite(laws.addZero(pred), refl) }));`);

export const project = (over: Record<string, string> = {}): Map<string, string> =>
  new Map(Object.entries({ "nocap-ts.ts": api, "nat.ts": NAT, "laws.ts": LAWS, "proofs.ts": GOOD, ...over }));

export const disk = (...paths: string[]): Map<string, string> => new Map(paths.map((p) => [p, readFileSync(p, "utf8")] as const));
