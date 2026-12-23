// The surface that laws and proofs are written in. The verifier reads these
// files as data and never runs them; this module exists so that they
// type-check and can still be imported like any other TypeScript.

declare const proofBrand: unique symbol;
declare const factBrand: unique symbol;

/** A proof term. Only the verifier gives it meaning. */
export type Proof = { readonly [proofBrand]: true };

/** Something known to be true at this point of a proof. */
export type Fact = { readonly [factBrand]: true };

/** A law is used in a proof by calling it: `laws.name(args)` is a fact. */
export type Law<A extends readonly unknown[]> = {
  (...args: A): Fact;
  /** The statement itself, as an ordinary function. */
  readonly holds: (...args: A) => boolean;
};

export type Proved = { readonly proved: true };

type IsUnion<T, U = T> = [T] extends [never] ? false : T extends unknown ? ([U] extends [T] ? false : true) : never;
/** One string, or one of `true` and `false`. */
type IsCase<V> = [V] extends [string | boolean] ? (string extends V ? false : true extends IsUnion<V> ? false : true) : false;
type TellsApart<T, K> = T extends unknown ? (K extends keyof T ? IsCase<T[K]> : false) : never;
/** The field that tells the cases of a union apart: `tag`, or another that holds one literal in each. */
type Told<T> = "tag" extends keyof T ? "tag" : { readonly [K in keyof T]-?: false extends TellsApart<T, K> ? never : K }[keyof T];
type Case<T, K extends keyof T, V> = T extends unknown ? (`${T[K] & (string | boolean)}` extends V ? T : never) : never;

/** Is there a `tag` that is a field like any other: any string, or one of several? */
type LooseTag<T> = T extends { readonly tag: infer V } ? (IsCase<V> extends true ? false : true) : false;

type ArmsOf<T> = null extends T
  ? { readonly null: (fields: {}, h: Fact) => Proof; readonly some: (fields: { readonly value: Exclude<T, null> }, h: Fact) => Proof }
  : undefined extends T
  ? { readonly undefined: (fields: {}, h: Fact) => Proof; readonly some: (fields: { readonly value: Exclude<T, undefined> }, h: Fact) => Proof }
  : [T] extends [string]
  ? { readonly [K in T]: (fields: {}, h: Fact) => Proof }
  : [T] extends [boolean]
  ? { readonly true: (h: Fact) => Proof; readonly false: (h: Fact) => Proof }
  : [T, true] extends [object, IsUnion<T>]
  ? { readonly [V in `${T[Told<T>] & (string | boolean)}`]: (fields: Omit<Case<T, Told<T>, V>, Told<T>>, h: Fact) => Proof }
  : T extends readonly (infer E)[]
    ? { readonly nil: (fields: {}, h: Fact) => Proof; readonly cons: (fields: { readonly head: E; readonly tail: readonly E[] }, h: Fact) => Proof }
    : [T, LooseTag<T>] extends [object, true]
      ? { readonly record: (fields: T, h: Fact) => Proof }
    : T extends { readonly tag: string }
      ? { readonly [K in T["tag"]]: (fields: Omit<Extract<T, { readonly tag: K }>, "tag">, h: Fact) => Proof }
      : T extends object
        ? { readonly record: (fields: T, h: Fact) => Proof }
        : never;

const term = (kind: string): Proof => ({ kind }) as unknown as Proof;
const FACT = {} as Fact;

/** States that `statement` returns `true` for every argument. */
export const law = <A extends readonly unknown[]>(statement: (...args: A) => boolean): Law<A> =>
  Object.assign((..._args: A): Fact => FACT, { holds: statement });

/**
 * States something that is taken as true without proof. It is used in proofs
 * like a law. Every law whose proof relies on it, directly or through other
 * laws, lists it. The verifier still tries to show it false on small values.
 */
export const axiom = <A extends readonly unknown[]>(statement: (...args: A) => boolean): Law<A> => law(statement);

/** Pairs a law with its proof. The proof's parameters stand for the law's, in order. */
export const prove = <A extends readonly unknown[]>(_law: Law<A>, _proof: (...args: A) => Proof): Proved => ({ proved: true });

/** The goal holds by evaluation. */
export const refl: Proof = term("refl");
/** The facts in scope contradict each other, so this case cannot happen. */
export const absurd: Proof = term("absurd");
/** The goal follows from linear integer arithmetic over the facts in scope. */
export const arith: Proof = term("arith");
/** Splits on whatever evaluation is waiting for, until every case holds by evaluation, arithmetic or contradiction. It uses no laws and no induction. */
export const auto: Proof = term("auto");
/** A gap. The verifier reports the goal here and leaves the law open. */
export const hole = (): Proof => term("hole");

/** Uses `fact` left to right in the goal, then continues. */
export const rewrite = (_fact: Fact, _then: Proof): Proof => term("rewrite");
/** Uses `fact` right to left in the goal, then continues. */
export const rewriteBack = (_fact: Fact, _then: Proof): Proof => term("rewriteBack");
/** Proves `claim` with `by`, then continues with it as the fact `h`. */
export const have = (_claim: boolean, _by: Proof, _then: (h: Fact) => Proof): Proof => term("have");
/** Splits on the cases of a boolean, a tagged union or an array. */
export const cases = <T>(_scrutinee: T, _arms: ArmsOf<T>): Proof => term("cases");

/**
 * Marks a pure function as a model: a description of how the world outside
 * the program may respond. It is checked like any function. Every law whose
 * statement mentions it lists it, because such a law is about the model, and
 * says something about the world only as far as the model is right.
 */
export const model = <F extends (...args: never[]) => unknown>(describe: F): F => describe;

/**
 * Says that functions are not to be looked into: `export const assumed = opaque(f);`.
 * Laws can then mention them whatever they are written with, and are proved for
 * anything that they may give. Each law that does lists them: it rests on their
 * being pure, always returning and never throwing, which nothing checks.
 */
export const opaque = (..._functions: readonly ((...args: never[]) => unknown)[]): { readonly opaque: true } => ({ opaque: true });

/**
 * Structural equality: the two values are the same value. In verified code,
 * `===` is only for bigint, boolean, string and number, and on numbers it is
 * the IEEE comparison, which is not the same thing.
 */
export const eq = <T>(a: T, b: T): boolean => {
  // Same value: `NaN` equals itself and `0` differs from `-0`, unlike `===` on numbers.
  if (Object.is(a, b)) return true;
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  // A set or a map is what it holds, in the order it goes through it: so it is verified.
  if (a instanceof Set || b instanceof Set) return a instanceof Set && b instanceof Set && eq([...a], [...b]);
  if (a instanceof Map || b instanceof Map) return a instanceof Map && b instanceof Map && eq([...a.keys()], [...b.keys()]) && eq([...a.values()], [...b.values()]);
  if (Array.isArray(a) || Array.isArray(b)) {
    if (!Array.isArray(a) || !Array.isArray(b) || a.length !== b.length) return false;
    return a.every((x, i) => eq(x, b[i]));
  }
  // An optional field that is `undefined` reads like one that is not there, so they are the same value.
  const given = (x: object): string[] => Object.keys(x).filter((k) => (x as Record<string, unknown>)[k] !== undefined).sort();
  const ka = given(a);
  const kb = given(b);
  if (ka.length !== kb.length || ka.some((k, i) => k !== kb[i])) return false;
  return ka.every((k) => eq((a as Record<string, unknown>)[k], (b as Record<string, unknown>)[k]));
};

/** `a` implies `b`. */
export const implies = (a: boolean, b: boolean): boolean => !a || b;

/** String concatenation. In verified code, `+` is only for bigint. */
export const concat = (a: string, b: string): string => a + b;
