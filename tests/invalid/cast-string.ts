import { auto, law, prove } from "../../lib/nocap-ts.ts";

// Any string can be cast to a union of strings, and stays what it was.
export type Role = "admin" | "member";
export const role = (s: string): Role => s as Role;
export const target = law((s: string): boolean => role(s) === "admin" || role(s) === "member");
export const proof = prove(target, () => auto);
