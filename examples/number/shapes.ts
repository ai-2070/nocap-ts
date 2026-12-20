// Functions over `number`. The verifier computes them on concrete values
// exactly as JavaScript does, and reasons about them only by cases.

export const clamp01 = (x: number): number => (x < 0 ? 0 : x > 1 ? 1 : x);

export const sign3 = (x: number): number => (x < 0 ? -1 : x > 0 ? 1 : 0);

export const halfFloor = (x: number): number => Math.floor(x / 2);

export const mean = (a: number, b: number): number => (a + b) / 2;

export type Point = { readonly x: number; readonly y: number };

export const scale = (p: Point, k: number): Point => ({ x: p.x * k, y: p.y * k });

export const area = (w: number, h: number): number => Math.abs(w) * Math.abs(h);

// Which way a value rounds: -1 below zero, 0 otherwise.
export const floorSide = (x: number): number => (x < 0 ? Math.floor(-0.5) : Math.floor(0.5));
