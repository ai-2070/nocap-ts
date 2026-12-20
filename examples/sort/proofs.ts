import { arith, cases, have, implies, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
import * as laws from "./laws.ts";
import { insert, isSorted, sort } from "./sort.ts";

export const insertSorted = prove(laws.insertSorted, (x, xs) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) =>
      cases(x <= head, {
        true: () => refl,
        false: () =>
          // The induction hypothesis, stated before `tail` is split so that it is split with it.
          have(implies(isSorted(tail), isSorted(insert(x, tail))), rewrite(laws.insertSorted(x, tail), refl), () =>
            cases(tail, {
              nil: () => have(head <= x, arith, () => refl),
              cons: ({ head: next, tail: rest }) =>
                cases(head <= next, {
                  true: () =>
                    cases(x <= next, {
                      true: () => have(head <= x, arith, () => refl),
                      false: () => refl,
                    }),
                  false: () => refl,
                }),
            }),
          ),
      }),
  }),
);

export const sortSorted = prove(laws.sortSorted, (xs) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) =>
      have(isSorted(sort(tail)), rewrite(laws.sortSorted(tail), refl), () => rewrite(laws.insertSorted(head, sort(tail)), refl)),
  }),
);

export const insertLength = prove(laws.insertLength, (x, xs) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) =>
      cases(x <= head, {
        true: () => refl,
        false: () => rewrite(laws.insertLength(x, tail), refl),
      }),
  }),
);

export const sortLength = prove(laws.sortLength, (xs) =>
  cases(xs, {
    nil: () => refl,
    cons: ({ head, tail }) => rewrite(laws.insertLength(head, sort(tail)), rewrite(laws.sortLength(tail), refl)),
  }),
);

export const appendLength = prove(laws.appendLength, (xs, ys) =>
  cases(xs, {
    nil: () => arith,
    cons: ({ tail }) => rewrite(laws.appendLength(tail, ys), arith),
  }),
);
