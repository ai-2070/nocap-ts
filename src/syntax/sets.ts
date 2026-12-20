// What `ReadonlySet` and `ReadonlyMap` mean, as definitions in the subset. A set
// is the list of its elements in the order they were first added, which is the
// order JavaScript goes through them in. A map is two lists of one length: its
// keys, in that order, and the value of each. Only values that are not objects
// are held, so that comparing them is comparing values.
//
// Sets and maps compare elements as SameValueZero does: `NaN` is found again,
// and `-0` is stored as `0`. For strings, bigints and booleans that is `eq`;
// numbers have functions of their own, with `Number` in their names.

export const SETS = "set";

/** The functions for one kind of element. `same` compares two, `stored` is what is kept of one. */
const functions = (suffix: string, K: string, kParams: string, same: (a: string, b: string) => string, stored: (a: string) => string): string => {
  const tp = (...more: string[]): string => {
    const all = [...(kParams ? [kParams] : []), ...more];
    return all.length ? `<${all.join(", ")},>` : "";
  };
  return `
export const has${suffix} = ${tp()}(xs: readonly ${K}[], x: ${K}): boolean => xs.length === 0 ? false : ${same("xs[0]", "x")} || has${suffix}(xs.slice(1), x);
export const add${suffix} = ${tp()}(xs: readonly ${K}[], x: ${K}): readonly ${K}[] => has${suffix}(xs, x) ? xs : last(xs, ${stored("x")});
export const addAll${suffix} = ${tp()}(xs: readonly ${K}[], ys: readonly ${K}[]): readonly ${K}[] => ys.length === 0 ? xs : addAll${suffix}(add${suffix}(xs, ys[0]), ys.slice(1));
export const put${suffix} = ${tp("V")}(ks: readonly ${K}[], vs: readonly V[], k: ${K}, v: V): readonly V[] =>
  ks.length === 0 ? [v] : vs.length === 0 ? [v] : ${same("ks[0]", "k")} ? [v, ...vs.slice(1)] : [vs[0], ...put${suffix}(ks.slice(1), vs.slice(1), k, v)];
export const putAll${suffix} = ${tp("V")}(ks: readonly ${K}[], vs: readonly V[], nks: readonly ${K}[], nvs: readonly V[]): readonly V[] =>
  nks.length === 0 ? vs : nvs.length === 0 ? vs : putAll${suffix}(add${suffix}(ks, nks[0]), put${suffix}(ks, vs, nks[0], nvs[0]), nks.slice(1), nvs.slice(1));
export const remove${suffix} = ${tp()}(xs: readonly ${K}[], x: ${K}): readonly ${K}[] =>
  xs.length === 0 ? [] : ${same("xs[0]", "x")} ? xs.slice(1) : [xs[0], ...remove${suffix}(xs.slice(1), x)];
export const dropValue${suffix} = ${tp("V")}(ks: readonly ${K}[], vs: readonly V[], k: ${K}): readonly V[] =>
  ks.length === 0 ? [] : vs.length === 0 ? [] : ${same("ks[0]", "k")} ? vs.slice(1) : [vs[0], ...dropValue${suffix}(ks.slice(1), vs.slice(1), k)];
export const lookup${suffix} = ${tp("V")}(ks: readonly ${K}[], vs: readonly V[], k: ${K}): readonly V[] =>
  ks.length === 0 ? [] : vs.length === 0 ? [] : ${same("ks[0]", "k")} ? [vs[0]] : lookup${suffix}(ks.slice(1), vs.slice(1), k);
`;
};

export const SET_SOURCE = `import { eq } from "nocap-ts";
export const last = <T,>(xs: readonly T[], x: T): readonly T[] => xs.length === 0 ? [x] : [xs[0], ...last(xs.slice(1), x)];
export const same = (a: number, b: number): boolean => a === b || (Number.isNaN(a) && Number.isNaN(b));
export const length = <T,>(xs: readonly T[]): number => xs.length === 0 ? 0 : length(xs.slice(1)) + 1;
export const pairs = <K, V>(ks: readonly K[], vs: readonly V[]): readonly (readonly [K, V])[] => ks.length === 0 ? [] : vs.length === 0 ? [] : [[ks[0], vs[0]], ...pairs(ks.slice(1), vs.slice(1))];
${functions("", "K", "K", (a, b) => `eq(${a}, ${b})`, (a) => a)}
${functions("Number", "number", "", (a, b) => `same(${a}, ${b})`, (a) => `(${a} === 0 ? 0 : ${a})`)}`;
