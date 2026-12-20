import { implies, law } from "../../lib/nocap-ts.ts";
import { append, length } from "../../prelude/list.ts";
import { insert, isSorted, sort } from "./sort.ts";

// Inserting into a sorted array keeps it sorted.
export const insertSorted = law((x: bigint, xs: readonly bigint[]): boolean => implies(isSorted(xs), isSorted(insert(x, xs))));

// The result of `sort` is sorted, for every input.
export const sortSorted = law((xs: readonly bigint[]): boolean => isSorted(sort(xs)));

// Inserting adds exactly one element.
export const insertLength = law((x: bigint, xs: readonly bigint[]): boolean => length(insert(x, xs)) === 1n + length(xs));

// Sorting keeps the number of elements. (It does not say that they are the same elements.)
export const sortLength = law((xs: readonly bigint[]): boolean => length(sort(xs)) === length(xs));

// Lengths add up under `append`.
export const appendLength = law((xs: readonly bigint[], ys: readonly bigint[]): boolean => length(append(xs, ys)) === length(xs) + length(ys));
