import { cases, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
import * as laws from "./laws.ts";

export const addZero = prove(laws.addZero, (x) =>
  cases(x, {
    zero: () => refl,
    succ: ({ pred }) => rewrite(laws.addZero(pred), refl),
  }),
);

export const addSucc = prove(laws.addSucc, (x, y) =>
  cases(x, {
    zero: () => refl,
    succ: ({ pred }) => rewrite(laws.addSucc(pred, y), refl),
  }),
);

export const addComm = prove(laws.addComm, (x, y) =>
  cases(x, {
    zero: () => rewrite(laws.addZero(y), refl),
    succ: ({ pred }) => rewrite(laws.addComm(pred, y), rewrite(laws.addSucc(y, pred), refl)),
  }),
);

export const addAssoc = prove(laws.addAssoc, (x, y, z) =>
  cases(x, {
    zero: () => refl,
    succ: ({ pred }) => rewrite(laws.addAssoc(pred, y, z), refl),
  }),
);

export const mulZero = prove(laws.mulZero, (x) =>
  cases(x, {
    zero: () => refl,
    succ: ({ pred }) => rewrite(laws.mulZero(pred), refl),
  }),
);

export const doubleIsEven = prove(laws.doubleIsEven, (x) =>
  cases(x, {
    zero: () => refl,
    succ: ({ pred }) => rewrite(laws.addSucc(pred, pred), rewrite(laws.doubleIsEven(pred), refl)),
  }),
);
