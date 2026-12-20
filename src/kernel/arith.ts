// Linear integer arithmetic. `arith` proves a goal by showing that the facts
// in scope together with the goal's negation have no solution.
//
// Terms are read as linear forms over "atoms": anything that is not `+`, `-`
// or multiplication by a literal is an opaque atom. Infeasibility is decided
// by Fourier-Motzkin elimination over the rationals, with integer tightening.
// No rational solution means no integer solution, so a "yes" is always sound;
// some true integer facts are out of its reach.

import { conjuncts } from "./norm.ts";
import { termKey, type Term } from "./term.ts";

/** A linear form `c + sum(coef * atom)`, read as the constraint `form >= 0`. */
type Lin = { readonly c: bigint; readonly m: ReadonlyMap<string, bigint> };

const MAX_CONSTRAINTS = 4_000;

const constant = (c: bigint): Lin => ({ c, m: new Map() });

const combine = (a: Lin, sa: bigint, b: Lin, sb: bigint): Lin => {
  const m = new Map<string, bigint>();
  for (const [k, x] of a.m) m.set(k, x * sa);
  for (const [k, x] of b.m) {
    const next = (m.get(k) ?? 0n) + x * sb;
    if (next === 0n) m.delete(k);
    else m.set(k, next);
  }
  for (const [k, x] of m) if (x === 0n) m.delete(k);
  return { c: a.c * sa + b.c * sb, m };
};

const linOf = (t: Term): Lin => {
  if (t.k === "int") return constant(t.v);
  if (t.k === "prim") {
    const [a, b] = t.args;
    switch (t.op) {
      case "add":
        return combine(linOf(a!), 1n, linOf(b!), 1n);
      case "sub":
        return combine(linOf(a!), 1n, linOf(b!), -1n);
      case "neg":
        return combine(linOf(a!), -1n, constant(0n), 1n);
      case "mul": {
        const la = linOf(a!);
        const lb = linOf(b!);
        if (la.m.size === 0) return combine(lb, la.c, constant(0n), 1n);
        if (lb.m.size === 0) return combine(la, lb.c, constant(0n), 1n);
        break;
      }
      default:
        break;
    }
  }
  return { c: 0n, m: new Map([[termKey(t), 1n]]) };
};

const diff = (a: Term, b: Term, extra: bigint): Lin => combine(combine(linOf(a), 1n, linOf(b), -1n), 1n, constant(extra), 1n);

/** The constraints a true fact gives. Facts it cannot read give none. */
const constraintsOf = (fact: Term): Lin[] => {
  const out: Lin[] = [];
  for (const c of conjuncts(fact)) {
    if (c.k !== "prim") continue;
    const [a, b] = c.args;
    if (c.op === "le") out.push(diff(b!, a!, 0n));
    else if (c.op === "lt") out.push(diff(b!, a!, -1n));
    else if (c.op === "eq" || c.op === "eqPrim") out.push(diff(a!, b!, 0n), diff(b!, a!, 0n));
    else if (c.op === "not" && a!.k === "prim") {
      const [x, y] = a!.args;
      if (a!.op === "le") out.push(diff(x!, y!, -1n));
      else if (a!.op === "lt") out.push(diff(x!, y!, 0n));
    }
  }
  return out;
};

const gcd = (a: bigint, b: bigint): bigint => {
  let [x, y] = [a < 0n ? -a : a, b < 0n ? -b : b];
  while (y !== 0n) [x, y] = [y, x % y];
  return x;
};

const floorDiv = (a: bigint, b: bigint): bigint => {
  const q = a / b;
  return a % b !== 0n && a < 0n !== b < 0n ? q - 1n : q;
};

/** Divides by the gcd of the coefficients; rounding the constant down is exact over the integers. */
const tighten = (l: Lin): Lin => {
  let g = 0n;
  for (const x of l.m.values()) g = gcd(g, x);
  if (g <= 1n) return l;
  const m = new Map<string, bigint>();
  for (const [k, x] of l.m) m.set(k, x / g);
  return { c: floorDiv(l.c, g), m };
};

const keyOf = (l: Lin): string => `${l.c}|${[...l.m].sort(([a], [b]) => (a < b ? -1 : 1)).map(([k, x]) => `${x}*${k}`).join("+")}`;

/** True when the constraints `form >= 0` have no rational, hence no integer, solution. */
const infeasible = (constraints: readonly Lin[]): boolean => {
  let work = constraints.map(tighten);
  const atoms = [...new Set(work.flatMap((l) => [...l.m.keys()]))].sort();
  for (const atom of atoms) {
    const pos: Lin[] = [];
    const neg: Lin[] = [];
    const next = new Map<string, Lin>();
    for (const l of work) {
      const k = l.m.get(atom) ?? 0n;
      if (k > 0n) pos.push(l);
      else if (k < 0n) neg.push(l);
      else next.set(keyOf(l), l);
    }
    for (const p of pos)
      for (const n of neg) {
        const l = tighten(combine(p, -n.m.get(atom)!, n, p.m.get(atom)!));
        if (l.m.size === 0 && l.c < 0n) return true;
        next.set(keyOf(l), l);
        if (next.size > MAX_CONSTRAINTS) return false;
      }
    work = [...next.values()];
  }
  return work.some((l) => l.m.size === 0 && l.c < 0n);
};

/** Does `goal` follow from `facts` by linear integer arithmetic? */
export const decideArith = (facts: readonly Term[], goal: Term): boolean => {
  const prove = (hyps: readonly Lin[], g: Term): boolean => {
    if (g.k === "bool") return g.v || infeasible(hyps);
    if (g.k === "if" && g.else.k === "bool") {
      // `a && b`: prove a, then b knowing a. `implies(a, b)`: prove b knowing a.
      if (!g.else.v) return prove(hyps, g.cond) && prove([...hyps, ...constraintsOf(g.cond)], g.then);
      return prove([...hyps, ...constraintsOf(g.cond)], g.then);
    }
    if (g.k === "prim") {
      const [a, b] = g.args;
      switch (g.op) {
        case "le":
          return infeasible([...hyps, diff(a!, b!, -1n)]);
        case "lt":
          return infeasible([...hyps, diff(a!, b!, 0n)]);
        case "eq":
        case "eqPrim":
          return infeasible([...hyps, diff(a!, b!, -1n)]) && infeasible([...hyps, diff(b!, a!, -1n)]);
        case "not": {
          if (a!.k !== "prim") break;
          const [x, y] = a!.args;
          if (a!.op === "le") return infeasible([...hyps, diff(y!, x!, 0n)]);
          if (a!.op === "lt") return infeasible([...hyps, diff(y!, x!, -1n)]);
          if (a!.op === "eq" || a!.op === "eqPrim") return infeasible([...hyps, diff(y!, x!, 0n)]) || infeasible([...hyps, diff(x!, y!, 0n)]);
          break;
        }
        default:
          break;
      }
    }
    return infeasible(hyps);
  };
  return prove(facts.flatMap(constraintsOf), goal);
};
