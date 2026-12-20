// Insertion sort over readonly arrays of bigint.

export const insert = (x: bigint, xs: readonly bigint[]): readonly bigint[] => {
  if (xs.length === 0) return [x];
  return x <= xs[0] ? [x, ...xs] : [xs[0], ...insert(x, xs.slice(1))];
};

export const sort = (xs: readonly bigint[]): readonly bigint[] =>
  xs.length === 0 ? [] : insert(xs[0], sort(xs.slice(1)));

export const isSorted = (xs: readonly bigint[]): boolean => {
  if (xs.length === 0) return true;
  const rest: readonly bigint[] = xs.slice(1);
  return rest.length === 0 ? true : xs[0] <= rest[0] && isSorted(rest);
};
