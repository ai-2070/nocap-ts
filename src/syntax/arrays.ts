// The array methods that are read, as definitions in the subset. `xs.map(f)`
// stands for `map(xs, f)` with the `map` below, so what a method means is
// checked and evaluated like any other function. Each gives what JavaScript's
// own method gives on an array without holes. Three things are left to the
// caller: that `f` takes just the element, as JavaScript would pass it the index
// too, which the ones named `...At` do, counting from the `i` they are given; that `includes` and `indexOf` are used on values that `===` compares as
// `eq` does, with `indexOfNumber` for numbers, and that what `take` and `drop` are
// told to count is a whole number and not negative.

export const ARRAYS = "array";

export const ARRAY_SOURCE = `import { eq } from "nocap-ts";
export const length = <T,>(xs: readonly T[]): number => xs.length === 0 ? 0 : length(xs.slice(1)) + 1;
export const rest = <T,>(xs: readonly T[]): readonly T[] => xs.length === 0 ? [] : xs.slice(1);
export const concat = <T,>(xs: readonly T[], ys: readonly T[]): readonly T[] => xs.length === 0 ? ys : [xs[0], ...concat(xs.slice(1), ys)];
export const map = <A, B>(xs: readonly A[], f: (a: A) => B): readonly B[] => xs.length === 0 ? [] : [f(xs[0]), ...map(xs.slice(1), f)];
export const flatMap = <A, B>(xs: readonly A[], f: (a: A) => readonly B[]): readonly B[] => xs.length === 0 ? [] : concat(f(xs[0]), flatMap(xs.slice(1), f));
export const filter = <T,>(xs: readonly T[], f: (a: T) => boolean): readonly T[] => xs.length === 0 ? [] : f(xs[0]) ? [xs[0], ...filter(xs.slice(1), f)] : filter(xs.slice(1), f);
export const some = <T,>(xs: readonly T[], f: (a: T) => boolean): boolean => xs.length === 0 ? false : f(xs[0]) || some(xs.slice(1), f);
export const every = <T,>(xs: readonly T[], f: (a: T) => boolean): boolean => xs.length === 0 ? true : f(xs[0]) && every(xs.slice(1), f);
export const mapAt = <A, B>(xs: readonly A[], f: (a: A, i: number) => B, i: number): readonly B[] => xs.length === 0 ? [] : [f(xs[0], i), ...mapAt(xs.slice(1), f, i + 1)];
export const flatMapAt = <A, B>(xs: readonly A[], f: (a: A, i: number) => readonly B[], i: number): readonly B[] => xs.length === 0 ? [] : concat(f(xs[0], i), flatMapAt(xs.slice(1), f, i + 1));
export const filterAt = <T,>(xs: readonly T[], f: (a: T, i: number) => boolean, i: number): readonly T[] => xs.length === 0 ? [] : f(xs[0], i) ? [xs[0], ...filterAt(xs.slice(1), f, i + 1)] : filterAt(xs.slice(1), f, i + 1);
export const someAt = <T,>(xs: readonly T[], f: (a: T, i: number) => boolean, i: number): boolean => xs.length === 0 ? false : f(xs[0], i) || someAt(xs.slice(1), f, i + 1);
export const everyAt = <T,>(xs: readonly T[], f: (a: T, i: number) => boolean, i: number): boolean => xs.length === 0 ? true : f(xs[0], i) && everyAt(xs.slice(1), f, i + 1);
export const findIndexAt = <T,>(xs: readonly T[], f: (a: T, i: number) => boolean, i: number): number => xs.length === 0 ? -1 : f(xs[0], i) ? i : findIndexAt(xs.slice(1), f, i + 1);
export const reduce = <A, B>(xs: readonly A[], f: (acc: B, a: A) => B, init: B): B => xs.length === 0 ? init : reduce(xs.slice(1), f, f(init, xs[0]));
export const includes = <T,>(xs: readonly T[], x: T): boolean => xs.length === 0 ? false : eq(xs[0], x) || includes(xs.slice(1), x);
export const after = (i: number): number => i === -1 ? -1 : i + 1;
export const findIndex = <T,>(xs: readonly T[], f: (a: T) => boolean): number => xs.length === 0 ? -1 : f(xs[0]) ? 0 : after(findIndex(xs.slice(1), f));
export const indexOf = <T,>(xs: readonly T[], x: T): number => xs.length === 0 ? -1 : eq(xs[0], x) ? 0 : after(indexOf(xs.slice(1), x));
export const indexOfNumber = (xs: readonly number[], x: number): number => xs.length === 0 ? -1 : xs[0] === x ? 0 : after(indexOfNumber(xs.slice(1), x));
export const take = <T,>(xs: readonly T[], n: number): readonly T[] => n === 0 ? [] : xs.length === 0 ? [] : [xs[0], ...take(xs.slice(1), n - 1)];
export const drop = <T,>(xs: readonly T[], n: number): readonly T[] => n === 0 ? xs : xs.length === 0 ? [] : drop(xs.slice(1), n - 1);
export const join = (xs: readonly string[], sep: string): string => xs.length === 0 ? "" : xs.slice(1).length === 0 ? xs[0] : xs[0] + sep + join(xs.slice(1), sep);
`;
