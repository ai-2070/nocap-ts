// The functions of JavaScript on strings and numbers that are opaque here: the
// front end knows what they take and give, and nothing else. Each always
// returns, and gives the same for the same arguments on one machine. Those
// that depend on the user's language, or keep something between calls, are not here.

import { MISSING, tBool, tList, tNum, tStr, type Type } from "../kernel/term.ts";
import type { FnType } from "./lift.ts";

const fn = (params: readonly Type[], result: Type): FnType => ({ k: "fn", params, result });

/** Methods of a string, by name and number of arguments. The string comes first. */
const METHODS: Readonly<Record<string, readonly (readonly Type[])[]>> = {
  trim: [[]],
  trimStart: [[]],
  trimEnd: [[]],
  toLowerCase: [[]],
  toUpperCase: [[]],
  startsWith: [[tStr]],
  endsWith: [[tStr]],
  includes: [[tStr]],
  indexOf: [[tStr]],
  lastIndexOf: [[tStr]],
  charAt: [[tNum]],
  charCodeAt: [[tNum]],
  at: [[tNum]],
  slice: [[tNum], [tNum, tNum]],
  substring: [[tNum], [tNum, tNum]],
  padStart: [[tNum], [tNum, tStr]],
  padEnd: [[tNum], [tNum, tStr]],
  split: [[tStr]],
  replace: [[tStr, tStr]],
  replaceAll: [[tStr, tStr]],
};
const RESULTS: Readonly<Record<string, Type>> = {
  startsWith: tBool,
  endsWith: tBool,
  includes: tBool,
  indexOf: tNum,
  lastIndexOf: tNum,
  charCodeAt: tNum,
  at: { k: "data", name: MISSING.undefined, args: [tStr] },
  split: tList(tStr),
};

export type Opaque = { readonly name: string; readonly type: FnType };

/** `s.name(...)` with that many arguments. */
export const stringMethod = (name: string, count: number): Opaque | null => {
  const given = Object.hasOwn(METHODS, name) ? METHODS[name]!.find((args) => args.length === count) : undefined;
  return given ? { name: `.${name}${count === METHODS[name]![0]!.length ? "" : `#${count}`}`, type: fn([tStr, ...given], RESULTS[name] ?? tStr) } : null;
};
export const isStringMethod = (name: string): boolean => Object.hasOwn(METHODS, name) || name === "search" || name === "concat";

/**
 * The same with a regular expression, which is part of the name. `g` is no
 * problem for a function that starts at the front each time, and `y` is.
 */
export const regexMethod = (name: string, regex: string): Opaque | null => {
  const flags = regex.slice(regex.lastIndexOf("/") + 1);
  if (flags.includes("y")) return null;
  if (name === "test") return flags.includes("g") ? null : { name: `=${regex}.test`, type: fn([tStr], tBool) };
  if (name === "search") return { name: `.search${regex}`, type: fn([tStr], tNum) };
  if (name === "replace" || (name === "replaceAll" && flags.includes("g"))) return { name: `.${name}${regex}`, type: fn([tStr, tStr], tStr) };
  // A group in it would put what it matched, or `undefined`, among the parts.
  if (name === "split" && !/\((?!\?[:=!<])|\(\?<[^=!]/.test(regex)) return { name: `.split${regex}`, type: fn([tStr], tList(tStr)) };
  return null;
};

export const STRING_LENGTH: Opaque = { name: ".length", type: fn([tStr], tNum) };
/** The order of strings, by their code units. The other comparisons are said with it. */
export const STRING_LESS: Opaque = { name: "<", type: fn([tStr, tStr], tBool) };
export const NUMBER_TEXT: Opaque = { name: "=String", type: fn([tNum], tStr) };
export const BIGINT_TEXT: Opaque = { name: "=String<bigint>", type: fn([{ k: "int" }], tStr) };
export const TO_FIXED: Opaque = { name: ".toFixed", type: fn([tNum, tNum], tStr) };
/** `Number(s)`, `parseFloat(s)`, and `parseInt(s, 10)`. */
export const PARSERS: Readonly<Record<string, Opaque>> = {
  Number: { name: "=Number", type: fn([tStr], tNum) },
  parseFloat: { name: "=parseFloat", type: fn([tStr], tNum) },
  parseInt: { name: "=parseInt", type: fn([tStr, tNum], tNum) },
};
