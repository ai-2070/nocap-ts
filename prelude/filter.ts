// Laws about `filter` and `includes` on arrays of strings, proved once here, for
// proofs to cite: `rewrite(filter.filteredPassed(xs, keep, x), ...)`. A law cannot
// have type parameters yet, so these are for strings, which names and keys mostly are.

import { auto, cases, have, implies, law, prove, refl, rewrite, rewriteBack } from "../lib/nocap-ts.ts";

/** What a filtered array contains passed the filter. */
export const filteredPassed = law((xs: readonly string[], keep: (x: string) => boolean, x: string): boolean =>
  implies(xs.filter(keep).includes(x), keep(x)));

/** What was in the array and passes the filter is in the filtered array. */
export const passedKept = law((xs: readonly string[], keep: (x: string) => boolean, x: string): boolean =>
  implies(xs.includes(x) && keep(x), xs.filter(keep).includes(x)));

/** What a filtered array contains was in the array. */
export const filteredFrom = law((xs: readonly string[], keep: (x: string) => boolean, x: string): boolean =>
  implies(xs.filter(keep).includes(x), xs.includes(x)));

export const filteredPassedProof = prove(filteredPassed, (xs, keep, x) =>
  cases(xs, {
    nil: () => auto,
    cons: ({ head, tail }) =>
      cases(head === x, {
        // The induction hypothesis about `head`, which is `x` here.
        true: (same) =>
          rewriteBack(same, have(implies(tail.filter(keep).includes(head), keep(head)), rewrite(filteredPassed(tail, keep, head), refl), () => auto)),
        false: () => have(implies(tail.filter(keep).includes(x), keep(x)), rewrite(filteredPassed(tail, keep, x), refl), () => auto),
      }),
  }),
);

export const passedKeptProof = prove(passedKept, (xs, keep, x) =>
  cases(xs, {
    nil: () => auto,
    cons: ({ head, tail }) =>
      cases(head === x, {
        true: (same) => rewriteBack(same, auto),
        false: () => have(implies(tail.includes(x) && keep(x), tail.filter(keep).includes(x)), rewrite(passedKept(tail, keep, x), refl), () => auto),
      }),
  }),
);

export const filteredFromProof = prove(filteredFrom, (xs, keep, x) =>
  cases(xs, {
    nil: () => auto,
    cons: ({ head, tail }) =>
      cases(head === x, {
        // `x` is the head, which is in the array.
        true: () => refl,
        false: () =>
          have(implies(tail.filter(keep).includes(x), tail.includes(x)), rewrite(filteredFrom(tail, keep, x), refl), () =>
            cases(keep(head), { true: () => refl, false: () => refl }),
          ),
      }),
  }),
);
