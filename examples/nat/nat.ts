// Peano naturals as a tagged union.

export type Nat = { readonly tag: "zero" } | { readonly tag: "succ"; readonly pred: Nat };

export const zero: Nat = { tag: "zero" };

export const succ = (n: Nat): Nat => ({ tag: "succ", pred: n });

export const add = (a: Nat, b: Nat): Nat =>
  a.tag === "zero" ? b : { tag: "succ", pred: add(a.pred, b) };

export function mul(a: Nat, b: Nat): Nat {
  switch (a.tag) {
    case "zero":
      return zero;
    case "succ":
      return add(b, mul(a.pred, b));
  }
}

export const isEven = (n: Nat): boolean => {
  if (n.tag === "zero") return true;
  const p: Nat = n.pred;
  return p.tag === "zero" ? false : isEven(p.pred);
};
