import { cases, prove, refl } from "../../lib/nocap-ts.ts";
import * as laws from "./laws.ts";

export const clampIdempotent = prove(laws.clampIdempotent, (x) =>
  cases(x < 0, {
    true: () => refl,
    false: () => cases(x > 1, { true: () => refl, false: () => refl }),
  }),
);

export const signIsSmall = prove(laws.signIsSmall, (x) =>
  cases(x < 0, {
    true: () => refl,
    false: () => cases(x > 0, { true: () => refl, false: () => refl }),
  }),
);

export const floorSideIsNotPositive = prove(laws.floorSideIsNotPositive, (x) => cases(x < 0, { true: () => refl, false: () => refl }));

export const concrete = prove(laws.concrete, () => refl);
