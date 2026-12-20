// Compares a proved function with the ordinary code around it, on many inputs.
//
// A law says something about the function it mentions. It says nothing about
// the method, handler or class that is supposed to do the same thing. These
// helpers run both and show the first input for which they differ. That is a
// test, not a proof: it belongs in your test suite, and nocap-ts does not
// read it.
//
// Nothing here is random, so a difference shows up again on the next run.

/** What a call came to. */
export type Outcome = { readonly returned: unknown } | { readonly threw: unknown };

export type Difference<A extends readonly unknown[]> = {
  readonly args: A;
  readonly core: Outcome;
  readonly other: Outcome;
  /** The other function gave the same result, but changed what it was passed. */
  readonly changedArguments: boolean;
};

export type Comparison<A extends readonly unknown[]> = {
  /** How many inputs were run. */
  readonly tried: number;
  /** How many combinations the values make. When it is more than `tried`, only a part was run. */
  readonly combinations: bigint;
  readonly difference: Difference<A> | null;
};

/** The values to try for each parameter. */
export type Inputs<A extends readonly unknown[]> = { readonly [K in keyof A]: readonly A[K][] };

const isPlain = (x: object): boolean => {
  const proto: unknown = Object.getPrototypeOf(x);
  return proto === Object.prototype || proto === null;
};

/**
 * The same value? Arrays, sets, maps and plain objects by what is in them, where a field
 * that is `undefined` is the same as none, and anything else by `Object.is`.
 * Two `Date`s or class instances are never taken to be the same, since what
 * they hold cannot be seen.
 */
const same = (a: unknown, b: unknown): boolean => {
  if (Object.is(a, b)) return true;
  if (typeof a !== "object" || typeof b !== "object" || a === null || b === null) return false;
  if (Array.isArray(a) || Array.isArray(b)) return Array.isArray(a) && Array.isArray(b) && a.length === b.length && a.every((x, i) => same(x, b[i]));
  // As `eq` has it: what they hold, in order.
  if (a instanceof Set || b instanceof Set) return a instanceof Set && b instanceof Set && same([...a], [...b]);
  if (a instanceof Map || b instanceof Map) return a instanceof Map && b instanceof Map && same([...a.keys()], [...b.keys()]) && same([...a.values()], [...b.values()]);
  if (!isPlain(a) || !isPlain(b)) return false;
  const [x, y] = [a as Record<string, unknown>, b as Record<string, unknown>];
  return [...new Set([...Object.keys(x), ...Object.keys(y)])].every((k) => same(x[k], y[k]));
};

/** A copy of arrays, sets, maps and plain objects, so that one call cannot change the input of the next. */
const copy = <T>(x: T): T => {
  if (Array.isArray(x)) return x.map(copy) as T;
  if (x instanceof Set) return new Set([...x].map(copy)) as T;
  if (x instanceof Map) return new Map([...x].map(([k, v]) => [k, copy(v)])) as T;
  if (typeof x !== "object" || x === null || !isPlain(x)) return x;
  return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, copy(v)])) as T;
};

const show = (x: unknown, depth = 0): string => {
  if (typeof x === "bigint") return `${x}n`;
  if (typeof x === "string") return JSON.stringify(x);
  if (Object.is(x, -0)) return "-0";
  if (typeof x === "function") return "a function";
  if (typeof x !== "object" || x === null) return String(x);
  if (x instanceof Error) return `${x.name}: ${x.message}`;
  if (x instanceof Set) return `new Set(${show([...x], depth + 1)})`;
  if (x instanceof Map) return `new Map(${show([...x], depth + 1)})`;
  if (depth > 6) return "...";
  if (Array.isArray(x)) return `[${x.map((y) => show(y, depth + 1)).join(", ")}]`;
  const fields = Object.entries(x).map(([k, v]) => `${k}: ${show(v, depth + 1)}`);
  const name = isPlain(x) ? "" : `${(x.constructor as { name?: string } | undefined)?.name || "object"} `;
  return name + (fields.length ? `{ ${fields.join(", ")} }` : "{}");
};

const gcd = (a: bigint, b: bigint): bigint => (b === 0n ? a : gcd(b, a % b));

/**
 * Up to `limit` combinations, one value from each list. All of them when they
 * fit. Otherwise first enough to use every value once, as far as the limit
 * allows, and then ones spread evenly over the rest.
 */
const combinations = (lists: readonly (readonly unknown[])[], limit: number): { total: bigint; picks: readonly (readonly unknown[])[] } => {
  const total = lists.reduce((n, l) => n * BigInt(l.length), 1n);
  const at = (index: bigint): readonly unknown[] => {
    let rest = index;
    return lists.map((l) => {
      const value = l[Number(rest % BigInt(l.length))];
      rest /= BigInt(l.length);
      return value;
    });
  };
  if (total <= BigInt(limit)) return { total, picks: Array.from({ length: Number(total) }, (_, i) => at(BigInt(i))) };
  const every = Math.min(limit, Math.max(...lists.map((l) => l.length)));
  const picks = Array.from({ length: every }, (_, i) => lists.map((l) => l[i % l.length]));
  // Steps of about 0.618 of the whole spread out evenly, and never meet when the step shares no factor with it.
  let step = (total * 618n) / 1000n || 1n;
  while (gcd(step, total) !== 1n) step++;
  for (let i = 0n; picks.length < limit; i++) picks.push([...at((i * step) % total)]);
  return { total, picks };
};

const checkLimit = (limit: number): void => {
  if (!Number.isInteger(limit) || limit < 1) throw new RangeError("the limit must be a whole number above 0");
};

const run = <A extends readonly unknown[]>(f: (...args: A) => unknown, args: A): Outcome => {
  let returned: unknown;
  try {
    returned = f(...args);
  } catch (threw) {
    return { threw };
  }
  if (typeof returned === "object" && returned !== null && typeof (returned as { then?: unknown }).then === "function")
    throw new TypeError("compare needs functions that return their result at once, not a promise");
  return { returned };
};

/**
 * Runs both functions on combinations of the values, up to `limit` of them,
 * and stops at the first difference. Throwing is a difference too, unless
 * both throw.
 */
export const compare = <A extends readonly unknown[], R>(core: (...args: A) => R, other: (...args: A) => R, inputs: Inputs<A>, limit = 10_000): Comparison<A> => {
  checkLimit(limit);
  const lists = inputs as readonly (readonly unknown[])[];
  // With no value for a parameter nothing would be run, and that must not look like success.
  const empty = lists.findIndex((l) => l.length === 0);
  if (empty >= 0) throw new RangeError(`there are no values for parameter ${empty + 1}`);
  const { total, picks } = combinations(lists, limit);
  let tried = 0;
  for (const pick of picks) {
    tried++;
    const args = pick as unknown as A;
    const a = run(core, copy(args));
    const given = copy(args);
    const b = run(other, given);
    const agree = "returned" in a ? "returned" in b && same(a.returned, b.returned) : "threw" in b;
    const changedArguments = agree && !same(args, given);
    if (!agree || changedArguments) return { tried, combinations: total, difference: { args, core: a, other: b, changedArguments } };
  }
  return { tried, combinations: total, difference: null };
};

/** Like `compare`, but throws an error that shows the difference. For use in a test. */
export const assertSame = <A extends readonly unknown[], R>(core: (...args: A) => R, other: (...args: A) => R, inputs: Inputs<A>, limit = 10_000): Comparison<A> => {
  const result = compare(core, other, inputs, limit);
  const d = result.difference;
  if (!d) return result;
  const outcome = (o: Outcome): string => ("returned" in o ? `returned ${show(o.returned)}` : `threw ${show(o.threw)}`);
  throw new Error(
    [`the two functions differ for (${d.args.map((x) => show(x)).join(", ")})`, `  core:  ${outcome(d.core)}`, `  other: ${outcome(d.other)}${d.changedArguments ? ", and changed its arguments" : ""}`].join("\n"),
  );
};

// ---- values to try ---------------------------------------------------------
// Each of these is an array, so lists can be written by hand and joined:
// `[null, ...bigints()]`, or `["admin", "member"]` for a union of strings.

const unique = <T>(xs: readonly T[]): readonly T[] => xs.filter((x, i) => xs.findIndex((y) => Object.is(x, y)) === i);

export const booleans: readonly boolean[] = [false, true];

/** Small values, some large ones, and the given ones with their neighbours: name the limits your code has. */
export const bigints = (...extra: readonly bigint[]): readonly bigint[] => unique([0n, 1n, -1n, 2n, 3n, -2n, 10n, 2n ** 53n + 1n, -(2n ** 64n), ...extra.flatMap((x) => [x, x - 1n, x + 1n])]);

/** Likewise, with the values that break most code: `-0`, `NaN`, the infinities, and fractions that do not add up. */
export const numbers = (...extra: readonly number[]): readonly number[] =>
  unique([0, 1, -1, -0, NaN, Infinity, -Infinity, 0.1, 0.2, 2, 2 ** 53, Number.MAX_VALUE, Number.MIN_VALUE, ...extra.flatMap((x) => [x, x - 1, x + 1])]);

export const strings = (...extra: readonly string[]): readonly string[] => unique(["", "a", "b", "A", " ", "ab", "0", "\u00e9", "\ud83d\ude00", ...extra]);

/** Objects with these values in their fields, at most `limit`. */
export const records = <T extends object>(fields: { readonly [K in keyof T]-?: readonly T[K][] }, limit = 200): readonly T[] => {
  checkLimit(limit);
  const names = Object.keys(fields);
  const lists = names.map((n) => (fields as Record<string, readonly unknown[]>)[n]!);
  return lists.some((l) => l.length === 0) ? [] : combinations(lists, limit).picks.map((values) => Object.fromEntries(names.map((n, i) => [n, values[i]])) as T);
};

/** Arrays of these values: the empty one, one of each, and longer ones up to `longest`; at most `limit`. */
export const lists = <T>(items: readonly T[], longest = 3, limit = 200): readonly (readonly T[])[] => {
  checkLimit(limit);
  const out: (readonly T[])[] = [[]];
  for (let length = 1; length <= longest && items.length > 0 && out.length < limit; length++) {
    // What is left is shared between the lengths, so that longer ones get a turn.
    const share = Math.max(1, Math.ceil((limit - out.length) / (longest - length + 1)));
    out.push(...(combinations(Array.from({ length }, () => items), share).picks as readonly (readonly T[])[]));
  }
  return out.slice(0, limit);
};
