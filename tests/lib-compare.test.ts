import { expect, test } from "bun:test";
import { assertSame, bigints, booleans, compare, lists, numbers, records, strings } from "../lib/compare.ts";

type Role = "admin" | "member" | "viewer";
type User = { readonly name: string; readonly role: Role; readonly note?: string };
const can = (role: Role, owner: boolean): boolean => role === "admin" || (role === "member" && owner);
class Permissions {
  constructor(private readonly broken = false) {}
  check(user: { role: string }, owner: boolean): boolean {
    if (user.role === "viewer" && owner && this.broken) return true;
    return user.role === "admin" || (owner && user.role === "member");
  }
}
const roles: readonly Role[] = ["admin", "member", "viewer"];

test("a wrapper that does the same passes, and one that does not is shown with its input", () => {
  const wrap = (p: Permissions) => (role: Role, owner: boolean): boolean => p.check({ role }, owner);
  expect(compare(can, wrap(new Permissions()), [roles, booleans])).toEqual({ tried: 6, combinations: 6n, difference: null });
  expect(() => assertSame(can, wrap(new Permissions(true)), [["admin", "member", "viewer"], booleans])).toThrow('the two functions differ for ("viewer", true)\n  core:  returned false\n  other: returned true');
});

test("limits named by the caller are tried with their neighbours", () => {
  const cap = (n: bigint): bigint => (n > 500n ? 500n : n);
  const off = (n: bigint): bigint => (n >= 502n ? 500n : n);
  expect(compare(cap, off, [bigints(500n)]).difference?.args).toEqual([501n]);
  expect(compare((n: number): number => n + 0, (n: number): number => n, [numbers()]).difference?.args).toEqual([-0]);
});

test("throwing is an outcome", () => {
  const half = (n: bigint): bigint => n;
  const strict = (n: bigint): bigint => {
    if (n < 0n) throw new RangeError("negative");
    return n;
  };
  expect(() => assertSame(half, strict, [bigints()])).toThrow("differ for (-1n)\n  core:  returned -1n\n  other: threw RangeError: negative");
  expect(compare(strict, strict, [bigints()]).difference).toBeNull();
});

test("values that cannot be looked into are not taken for equal", () => {
  expect(compare<[boolean], unknown>(() => new Map([[1, 2]]), () => new Map(), [booleans]).difference).not.toBeNull();
  expect(compare<[boolean], unknown>(() => new Date(0), () => new Date(1), [booleans]).difference).not.toBeNull();
  expect(compare<[boolean], unknown>(() => ({}), () => [], [booleans]).difference).not.toBeNull();
  expect(compare<[boolean], unknown>(() => 0, () => -0, [booleans]).difference).not.toBeNull();
  expect(compare<[boolean], unknown>(() => ({ a: 1, b: undefined }), () => ({ a: 1 }), [booleans]).difference).toBeNull();
  // Two promises would look alike whatever they hold.
  expect(() => compare<[boolean], unknown>(() => Promise.resolve(1), () => Promise.resolve(2), [booleans])).toThrow("not a promise");
});

test("a function that changes its input is found, and does not spoil later runs", () => {
  const first = (xs: readonly bigint[]): bigint => xs[0] ?? 0n;
  const sorts = (xs: readonly bigint[]): bigint => {
    const head = xs[0] ?? 0n;
    (xs as bigint[]).sort((a, b) => (a < b ? -1 : 1));
    return head;
  };
  const inputs = lists(bigints());
  const before = JSON.stringify(inputs, (_, x) => (typeof x === "bigint" ? String(x) : x));
  expect(() => assertSame(first, sorts, [inputs])).toThrow("and changed its arguments");
  expect(JSON.stringify(inputs, (_, x) => (typeof x === "bigint" ? String(x) : x))).toBe(before);
});

test("nothing to run is an error, and a partial run says so", () => {
  expect(() => compare(can, can, [[], booleans])).toThrow("no values for parameter 1");
  expect(() => compare(can, can, [roles, booleans], 0)).toThrow(RangeError);
  const add = (a: bigint, b: bigint, c: bigint): bigint => a + b + c;
  const seen = new Set<string>();
  const r = compare(add, (a, b, c) => (seen.add(`${a},${b},${c}`), a + b + c), [bigints(), bigints(7n), bigints()], 300);
  expect([r.tried, r.combinations]).toEqual([300, 972n]);
  // Hardly anything is run twice, and every value of every parameter has its turn.
  expect(seen.size).toBeGreaterThan(280);
  for (const b of bigints(7n)) expect([...seen].some((s) => s.split(",")[1] === String(b))).toBe(true);
  expect(compare(() => 1n, () => 1n, []).tried).toBe(1);
});

test("records and lists are typed, limited and different from each other", () => {
  const users: readonly User[] = records<User>({ name: strings("root"), role: roles, note: [undefined, "x"] });
  expect(users.length).toBe(60);
  expect(new Set(users.map((u) => JSON.stringify(u))).size).toBe(60);
  expect(records<User>({ name: strings(), role: roles, note: [undefined] }, 5).length).toBe(5);
  const all = lists([1n, 2n, 3n], 3);
  expect(all.length).toBe(1 + 3 + 9 + 27);
  expect(new Set(all.map(String)).size).toBe(all.length);
  const part = lists(strings(), 4, 50);
  expect(part.length).toBe(50);
  expect(part.some((xs) => xs.length === 4)).toBe(true);
  expect(lists([], 3)).toEqual([[]]);
});
