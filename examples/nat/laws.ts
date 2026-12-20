import { eq, law } from "../../lib/nocap-ts.ts";
import { add, isEven, mul, zero, type Nat } from "./nat.ts";

export const addZero = law((x: Nat): boolean => eq(add(x, zero), x));

export const addSucc = law((x: Nat, y: Nat): boolean => eq(add(x, { tag: "succ", pred: y }), { tag: "succ", pred: add(x, y) }));

export const addComm = law((x: Nat, y: Nat): boolean => eq(add(x, y), add(y, x)));

export const addAssoc = law((x: Nat, y: Nat, z: Nat): boolean => eq(add(add(x, y), z), add(x, add(y, z))));

export const mulZero = law((x: Nat): boolean => eq(mul(x, zero), zero));

export const doubleIsEven = law((x: Nat): boolean => isEven(add(x, x)));
