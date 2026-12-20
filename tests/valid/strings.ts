import { arith, cases, concat, eq, have, implies, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// Unions of string literals are plain strings, with a case per string.
export type Role = "admin" | "member" | "viewer";
export type Staff = "admin" | "member";
export type Action = "read" | "write" | "delete";

export const can = (role: Role, action: Action): boolean => {
  switch (role) {
    case "admin":
      return true;
    case "member":
      return action !== "delete";
    default:
      return action === "read";
  }
};
export const rank = (role: Role): bigint => (role === "admin" ? 2n : role === "member" ? 1n : 0n);
export const label = (role: Role): string => concat("role: ", role);
export const asRole = (staff: Staff): Role => staff;
export const demote = (role: Role): Role => (role === "admin" ? "member" : "viewer");
export const parse = (s: string): Role | null => (s === "admin" || s === "member" || s === "viewer" ? (s === "admin" ? "admin" : s === "member" ? "member" : "viewer") : null);

export const onlyAdminsDelete = law((role: Role): boolean => implies(can(role, "delete"), role === "admin"));
export const onlyAdminsDeleteProof = prove(onlyAdminsDelete, (role) => cases(role, { admin: () => refl, member: () => refl, viewer: () => refl }));
export const demoteNeverRaises = law((role: Role): boolean => rank(demote(role)) <= rank(role));
export const demoteNeverRaisesProof = prove(demoteNeverRaises, (role) => cases(role, { admin: () => refl, member: () => refl, viewer: () => refl }));
export const staffCanWrite = law((staff: Staff): boolean => can(asRole(staff), "write") && label(staff) !== "role: viewer");
export const staffCanWriteProof = prove(staffCanWrite, (staff) => cases(staff, { admin: () => refl, member: () => refl }));
export const parseLabels = law((role: Role): boolean => eq(parse(role), role));
export const parseLabelsProof = prove(parseLabels, (role) => cases(role, { admin: () => refl, member: () => refl, viewer: () => refl }));

// `T | null`: a value, or nothing.
export type User = { readonly name: string; readonly role: Role; readonly boss: string | null; readonly note?: string };
export const orZero = (x: bigint | null): bigint => (x === null ? 0n : x);
export const orZeroShort = (x: bigint | null): bigint => x ?? 0n;
export const find = (users: readonly User[], name: string): User | null => {
  if (users.length === 0) return null;
  const first: User = users[0];
  return first.name === name ? first : find(users.slice(1), name);
};
export const roleOf = (user: User | null): Role => (user === null ? "viewer" : user.role);
export const bossOf = (user: User): string => user.boss ?? "nobody";

export const sameZero = law((x: bigint | null): boolean => orZero(x) === orZeroShort(x));
export const sameZeroProof = prove(sameZero, (x) => cases(x, { null: () => refl, some: ({ value }) => refl }));
export const zeroOfValue = law((x: bigint): boolean => orZero(x) === x && orZero(null) === 0n);
export const zeroOfValueProof = prove(zeroOfValue, (x) => refl);
export const found = law((users: readonly User[], name: string): boolean => {
  const user: User | null = find(users, name);
  return user === null || user.name === name;
});
export const foundProof = prove(found, (users, name) =>
  cases(users, {
    nil: () => refl,
    cons: ({ head, tail }) => cases(head, { record: ({ name: n, role, boss, note }) => cases(n === name, { true: (h) => refl, false: (h) => rewrite(found(tail, name), refl) }) }),
  }),
);
export const nobodyIsViewer = law((): boolean => roleOf(null) === "viewer" && roleOf(find([], "x")) === "viewer");
export const nobodyIsViewerProof = prove(nobodyIsViewer, () => refl);

// An optional field that is left out is `undefined`.
export const noteOf = (user: User): string => (user.note === undefined ? "" : user.note);
export const plain = (name: string): User => ({ name, role: "viewer", boss: null });
export const noNote = law((name: string): boolean => noteOf(plain(name)) === "" && eq(plain(name), { name, role: "viewer", boss: null, note: undefined }));
export const noNoteProof = prove(noNote, (name) => refl);
export const bossless = law((name: string): boolean => bossOf(plain(name)) === "nobody");
export const bosslessProof = prove(bossless, (name) => have(1n <= 1n, arith, () => refl));
