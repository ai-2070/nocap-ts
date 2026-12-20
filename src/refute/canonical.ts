// Values that JavaScript can make. The model has a set for every list, also one
// that holds an element twice, so a law is proved for more sets than there are.
// A counterexample must be one there is: here a set loses the elements that come
// again, as `new Set` would drop them, and keeps `0` for `-0`.

import { CONS, MAP, NIL, SET, termKey, type Term } from "../kernel/term.ts";

/** Elements that a set takes to be the same have the same key: SameValueZero. */
const sameKey = (t: Term): string => (t.k === "num" ? (Number.isNaN(t.v) ? "NaN" : t.v === 0 ? "0" : String(t.v)) : termKey(t));
const stored = (t: Term): Term => (t.k === "num" && Object.is(t.v, -0) ? { k: "num", v: 0 } : t);

const items = (t: Term): Term[] | null => {
  const out: Term[] = [];
  for (let cur = t; ; ) {
    if (cur.k !== "ctor") return null;
    if (cur.tag === NIL) return out;
    const head = cur.fields.find(([n]) => n === "head");
    const tail = cur.fields.find(([n]) => n === "tail");
    if (cur.tag !== CONS || !head || !tail) return null;
    out.push(head[1]);
    cur = tail[1];
  }
};
const list = (xs: readonly Term[]): Term => xs.reduceRight<Term>((tail, head) => ({ k: "ctor", tag: CONS, fields: [["head", head], ["tail", tail]] }), { k: "ctor", tag: NIL, fields: [] });

/** The positions of the elements that are not there before. */
const firsts = (xs: readonly Term[]): number[] => {
  const seen = new Set<string>();
  const out: number[] = [];
  xs.forEach((x, i) => {
    const key = sameKey(x);
    if (!seen.has(key)) out.push(i);
    seen.add(key);
  });
  return out;
};

/**
 * The value as JavaScript would have it: no set holds an element twice, and no
 * map a key. Null when it is no value JavaScript could have: a map with more keys
 * than values.
 */
export const canonical = (t: Term): Term | null => {
  if (t.k !== "ctor") return t;
  const fields: (readonly [string, Term])[] = [];
  for (const [name, value] of t.fields) {
    const inner = canonical(value);
    if (inner === null) return null;
    fields.push([name, inner]);
  }
  if (t.tag === SET && fields.length === 1) {
    const xs = items(fields[0]![1]);
    if (xs === null) return null;
    return { ...t, fields: [[fields[0]![0], list(firsts(xs).map((i) => stored(xs[i]!)))]] };
  }
  if (t.tag === MAP && fields.length === 2) {
    const [ks, vs] = [items(fields[0]![1]), items(fields[1]![1])];
    if (ks === null || vs === null || ks.length !== vs.length) return null;
    const kept = firsts(ks);
    return { ...t, fields: [[fields[0]![0], list(kept.map((i) => stored(ks[i]!)))], [fields[1]![0], list(kept.map((i) => vs[i]!))]] };
  }
  return { ...t, fields };
};
