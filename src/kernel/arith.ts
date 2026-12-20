// Linear integer arithmetic. `arith` proves a goal by showing that the facts
// in scope together with the goal's negation have no solution.
//
// It also reads numbers, where they are known to be whole. A fact
// `Number.isSafeInteger(n)` makes `n` a quantity like any bigint. `a + b` and `a - b`
// of such quantities are exact as long as the result is at most 2^53 either way,
// so each is read as a sum only when the facts show that. Otherwise nothing is
// known about it, and comparisons with it are left out.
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

/** What the facts come to: the constraints, and the number terms that are known to be whole. */
type Known = { readonly whole: ReadonlySet<string>; readonly lins: readonly Lin[] };

/** The largest sum, either way, that is certain to be exact. */
const EXACT = 1n << 53n;

/**
 * The quantity that a number term stands for. It is not the one that the same
 * term would be in a bigint constraint or an equation: `0` and `-0` are the same
 * quantity, and not the same value.
 */
const numAtom = (t: Term): string => `#${termKey(t)}`;

/** A number term as a linear form, if it is certain to be whole and to have been computed exactly. */
const numLinOf = (known: Known, t: Term): Lin | null => {
  if (t.k === "num") return Number.isInteger(t.v) && Math.abs(t.v) <= Number(EXACT) ? constant(BigInt(t.v)) : null;
  if (t.k === "prim" && (t.op === "fadd" || t.op === "fsub")) {
    const a = numLinOf(known, t.args[0]!);
    const b = a && numLinOf(known, t.args[1]!);
    const sum = a && b && combine(a, 1n, b, t.op === "fadd" ? 1n : -1n);
    if (sum && within(known, sum, EXACT)) return sum;
  }
  return known.whole.has(numAtom(t)) ? { c: 0n, m: new Map([[numAtom(t), 1n]]) } : null;
};

/** Do the constraints keep a form between `-limit` and `limit`? */
const within = (known: Known, l: Lin, limit: bigint): boolean =>
  infeasible([...known.lins, combine(l, 1n, constant(-limit - 1n), 1n)]) && infeasible([...known.lins, combine(l, -1n, constant(-limit - 1n), 1n)]);

/** Two number terms, if both can be read. */
const numPair = (known: Known, a: Term, b: Term): readonly [Lin, Lin] | null => {
  const la = numLinOf(known, a);
  const lb = la && numLinOf(known, b);
  return la && lb ? [la, lb] : null;
};
/** `a - b + extra` */
const apart = (a: Lin, b: Lin, extra: bigint): Lin => combine(combine(a, 1n, b, -1n), 1n, constant(extra), 1n);

/** The constraints that one fact about numbers gives. */
const numConstraints = (known: Known, c: Term): Lin[] => {
  const negated = c.k === "prim" && c.op === "not";
  const test = negated ? c.args[0]! : c;
  if (test.k !== "prim" || (test.op !== "flt" && test.op !== "fle" && (test.op !== "feq" || negated))) return [];
  const pair = numPair(known, test.args[0]!, test.args[1]!);
  if (!pair) return [];
  const [a, b] = pair;
  if (test.op === "feq") return [apart(a, b, 0n), apart(b, a, 0n)];
  // Without `NaN`, what is not less is at least as large.
  if (negated) return [apart(a, b, test.op === "flt" ? 0n : -1n)];
  return [apart(b, a, test.op === "flt" ? -1n : 0n)];
};

/** Adds what facts say. Each comparison of numbers is read with all that was known before it. */
const grow = (known: Known, facts: readonly Term[]): Known => {
  const parts = facts.flatMap(conjuncts);
  const safe = parts.flatMap((c) => (c.k === "prim" && c.op === "fsafe" ? c.args : []));
  const whole = safe.length ? new Set([...known.whole, ...safe.map(numAtom)]) : known.whole;
  const bounds = safe.flatMap((t) => [1n, -1n].map((sign): Lin => ({ c: EXACT - 1n, m: new Map([[numAtom(t), sign]]) })));
  let lins: readonly Lin[] = [...known.lins, ...facts.flatMap(constraintsOf), ...bounds];
  for (const c of parts) {
    const more = numConstraints({ whole, lins }, c);
    if (more.length) lins = [...lins, ...more];
  }
  return { whole, lins };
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
  const prove = (known: Known, g: Term): boolean => {
    const hyps = known.lins;
    if (g.k === "bool") return g.v || infeasible(hyps);
    if (g.k === "if" && g.else.k === "bool") {
      // `a && b`: prove a, then b knowing a. `implies(a, b)`: prove b knowing a.
      if (!g.else.v) return prove(known, g.cond) && prove(grow(known, [g.cond]), g.then);
      return prove(grow(known, [g.cond]), g.then);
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
          if (a!.op === "flt" || a!.op === "fle" || a!.op === "feq") {
            const pair = numPair(known, x!, y!);
            if (!pair) break;
            const [p, q] = pair;
            if (a!.op === "feq") return infeasible([...hyps, apart(q, p, 0n)]) || infeasible([...hyps, apart(p, q, 0n)]);
            return infeasible([...hyps, apart(q, p, a!.op === "flt" ? -1n : 0n)]);
          }
          break;
        }
        case "flt":
        case "fle":
        case "feq": {
          const pair = numPair(known, a!, b!);
          if (!pair) break;
          const [p, q] = pair;
          if (g.op === "feq") return infeasible([...hyps, apart(p, q, -1n)]) && infeasible([...hyps, apart(q, p, -1n)]);
          return infeasible([...hyps, apart(p, q, g.op === "flt" ? 0n : -1n)]);
        }
        case "fsafe": {
          const pair = numPair(known, a!, b!);
          if (!pair) break;
          return within(known, pair[0], EXACT - 1n) && within(known, pair[1], EXACT - 1n);
        }
        default:
          break;
      }
    }
    return infeasible(hyps);
  };
  return prove(grow({ whole: new Set(), lins: [] }, facts), goal);
};
