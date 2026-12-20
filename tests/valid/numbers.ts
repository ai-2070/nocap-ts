import { cases, eq, law, prove, refl } from "../../lib/nocap-ts.ts";

export const clamp01 = (x: number): number => (x < 0 ? 0 : x > 1 ? 1 : x);
export const floorSide = (x: number): number => (x < 0 ? Math.floor(-0.5) : Math.floor(0.5));
export type Reading = { readonly celsius: number; readonly ok: boolean };
export const warmer = (a: Reading, b: Reading): Reading => (a.celsius < b.celsius ? b : a);

// `eq` is "the same value", so this holds for every number, NaN included.
export const clampIdempotent = law((x: number): boolean => eq(clamp01(clamp01(x)), clamp01(x)));
export const clampIdempotentProof = prove(clampIdempotent, (x) => cases(x < 0, { true: () => refl, false: () => cases(x > 1, { true: () => refl, false: () => refl }) }));

export const floorSideIsNotPositive = law((x: number): boolean => floorSide(x) <= 0);
export const floorSideProof = prove(floorSideIsNotPositive, (x) => cases(x < 0, { true: () => refl, false: () => refl }));

export const warmerIsOneOfThem = law((a: Reading, b: Reading): boolean => eq(warmer(a, b), a) || eq(warmer(a, b), b));
export const warmerProof = prove(warmerIsOneOfThem, (a, b) =>
  cases(a, { record: ({ celsius, ok }) => cases(b, { record: ({ celsius: other, ok: ok2 }) => cases(celsius < other, { true: () => refl, false: () => refl }) }) }),
);

export const concrete = law((): boolean => eq(0 / 0, NaN) && !eq(0, -0) && 0.1 + 0.2 !== 0.3 && Math.round(2.5) === 3 && Math.round(-2.5) === -2 && 1 / 0 === Infinity);
export const concreteProof = prove(concrete, () => refl);
