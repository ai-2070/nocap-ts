import { eq, law } from "../../lib/nocap-ts.ts";
import { area, clamp01, floorSide, halfFloor, scale, sign3 } from "./shapes.ts";

// Clamping twice is clamping once. `eq` is "the same value", so this holds for NaN too.
export const clampIdempotent = law((x: number): boolean => eq(clamp01(clamp01(x)), clamp01(x)));

// The sign is never further from zero than one.
export const signIsSmall = law((x: number): boolean => Math.abs(sign3(x)) <= 1);

export const floorSideIsNotPositive = law((x: number): boolean => floorSide(x) <= 0);

// Concrete values are computed exactly as JavaScript computes them.
export const concrete = law(
  (): boolean =>
    halfFloor(7) === 3 &&
    halfFloor(-1) === -1 &&
    area(-2, 3) === 6 &&
    0.1 + 0.2 !== 0.3 &&
    Math.max(Math.PI, 3) === Math.PI &&
    Math.sqrt(16) === 4 &&
    eq(scale({ x: 1.5, y: -2 }, 2), { x: 3, y: -4 }),
);
