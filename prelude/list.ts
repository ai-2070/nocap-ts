// List helpers written in the verifiable subset. They are ordinary
// TypeScript and run as written; laws may mention any of them. The `!` is for
// projects that type-check with `noUncheckedIndexedAccess`. It is only read where
// the array is known not to be empty.

export const length = <T,>(xs: readonly T[]): bigint =>
  xs.length === 0 ? 0n : 1n + length(xs.slice(1));

export const append = <T,>(xs: readonly T[], ys: readonly T[]): readonly T[] =>
  xs.length === 0 ? ys : [xs[0]!, ...append(xs.slice(1), ys)];

export const reverse = <T,>(xs: readonly T[]): readonly T[] =>
  xs.length === 0 ? [] : append(reverse(xs.slice(1)), [xs[0]!]);

export const map = <A, B>(f: (a: A) => B, xs: readonly A[]): readonly B[] =>
  xs.length === 0 ? [] : [f(xs[0]!), ...map(f, xs.slice(1))];

export const filter = <T,>(keep: (x: T) => boolean, xs: readonly T[]): readonly T[] => {
  if (xs.length === 0) return [];
  const rest: readonly T[] = filter(keep, xs.slice(1));
  return keep(xs[0]!) ? [xs[0]!, ...rest] : rest;
};

export const foldr = <A, B>(f: (a: A, acc: B) => B, init: B, xs: readonly A[]): B =>
  xs.length === 0 ? init : f(xs[0]!, foldr(f, init, xs.slice(1)));

export const sum = (xs: readonly bigint[]): bigint =>
  xs.length === 0 ? 0n : xs[0]! + sum(xs.slice(1));

export const all = <T,>(holds: (x: T) => boolean, xs: readonly T[]): boolean =>
  xs.length === 0 ? true : holds(xs[0]!) && all(holds, xs.slice(1));

export const count = <T,>(holds: (x: T) => boolean, xs: readonly T[]): bigint =>
  xs.length === 0 ? 0n : (holds(xs[0]!) ? 1n : 0n) + count(holds, xs.slice(1));
