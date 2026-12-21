// What the opaque functions of JavaScript give, for the search for
// counterexamples. A proof never looks at this: it holds whatever they give. But
// a law about `trim` is only false if it is false for the real one.

import { CONS, MISSING, NIL, isOpaque, type Term } from "../kernel/term.ts";
import { OK, THROWN, URL_PARTS, URL_TYPE } from "../syntax/throws.ts";

const str = (v: string): Term => ({ k: "str", v });
const num = (v: number): Term => ({ k: "num", v });
const bool = (v: boolean): Term => ({ k: "bool", v });
const list = (items: readonly string[]): Term => items.reduceRight<Term>((tail, x) => ({ k: "ctor", tag: CONS, fields: [["head", str(x)], ["tail", tail]] }), { k: "ctor", tag: NIL, fields: [] });

const regexOf = (text: string): RegExp => new RegExp(text.slice(1, text.lastIndexOf("/")), text.slice(text.lastIndexOf("/") + 1));

const give = (value: unknown): Term | null => {
  if (typeof value === "string") return str(value);
  if (typeof value === "number") return num(value);
  if (typeof value === "boolean") return bool(value);
  return Array.isArray(value) && value.every((x) => typeof x === "string") ? list(value as string[]) : null;
};

/** The result of an opaque function on values, or null when it cannot be had here. */
export const native = (name: string, args: readonly Term[]): Term | null => {
  const values: (string | number | bigint)[] = [];
  for (const a of args) {
    if (a.k !== "str" && a.k !== "num" && a.k !== "int") return null;
    values.push(a.v);
  }
  const [first, ...rest] = values;
  // Those that may throw give `?Ok` or `?Thrown`.
  const URI: Readonly<Record<string, (s: string) => string>> = { "=decodeURIComponent": decodeURIComponent, "=encodeURIComponent": encodeURIComponent, "=decodeURI": decodeURI, "=encodeURI": encodeURI };
  if (Object.hasOwn(URI, name) || name === "=URL" || name === "=URL#2") {
    let made: Term;
    try {
      if (Object.hasOwn(URI, name)) made = str(URI[name]!(first as string));
      else {
        const url = name === "=URL" ? new URL(first as string) : new URL(first as string, rest[0] as string);
        made = { k: "ctor", tag: URL_TYPE, fields: URL_PARTS.map((p) => [`'${p}`, str(url[p])] as const) };
      }
    } catch {
      return { k: "ctor", tag: THROWN, fields: [] };
    }
    return { k: "ctor", tag: OK, fields: [["value", made]] };
  }
  try {
    if (name === "<") return bool((first as string) < (rest[0] as string));
    if (name === "=String" || name === "=String<bigint>") return str(String(first));
    if (name === "=Number") return num(Number(first));
    if (name === "=parseFloat") return num(parseFloat(first as string));
    if (name === "=parseInt") return num(parseInt(first as string, rest[0] as number));
    if (name.startsWith("=/")) return bool(regexOf(name.slice(1, -".test".length)).test(first as string));
    if (!name.startsWith(".")) return null;
    const slash = name.indexOf("/");
    const method = name.slice(1, slash < 0 ? undefined : slash).replace(/#\d+$/, "");
    if (method === "length") return num((first as string).length);
    const found = (Object(first) as Record<string, (...args: unknown[]) => unknown>)[method]!(...(slash < 0 ? [] : [regexOf(name.slice(slash))]), ...rest);
    if (method === "at") return found === undefined ? { k: "ctor", tag: MISSING.undefined, fields: [] } : { k: "ctor", tag: `${MISSING.undefined}.some`, fields: [["value", str(found as string)]] };
    return give(found);
  } catch {
    // Such as a string that would be too long.
    return null;
  }
};

/** The first call in a term of an opaque function on values, with what it gives. */
export const nativeCall = (t: Term): { readonly call: Term; readonly gives: Term } | null => {
  const stack: Term[] = [t];
  while (stack.length) {
    const x = stack.pop()!;
    if (x.k === "app") {
      if (x.fn.k === "var" && isOpaque(x.fn.name)) {
        const gives = native(x.fn.name, x.args);
        if (gives) return { call: x, gives };
      }
      stack.push(...x.args, x.fn);
    } else if (x.k === "ctor") stack.push(...x.fields.map(([, f]) => f));
    else if (x.k === "prim") stack.push(...x.args);
    else if (x.k === "if") stack.push(x.else, x.then, x.cond);
    else if (x.k === "match") stack.push(x.scrut);
  }
  return null;
};
