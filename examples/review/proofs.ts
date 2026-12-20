import { auto, cases, have, law, prove, refl, rewrite } from "../../lib/nocap-ts.ts";
import * as laws from "./laws.ts";
import { after, next, START, type Check, type Review } from "./review.ts";

export const stallEndsProof = prove(laws.stallEnds, () => auto);
export const closesWhenDoneProof = prove(laws.closesWhenDone, () => auto);

// ---- any number of checks -------------------------------------------------

/** What holds of a review at every moment. */
const within = (review: Review, limit: number): boolean => Number.isSafeInteger(limit) && Number.isSafeInteger(review.asked) && review.asked <= limit;

// One check keeps it: `asked` only grows below the limit, where adding 1 is exact.
export const oneCheck = law((review: Review, check: Check, limit: number): boolean => !within(review, limit) || within(next(review, check, limit), limit));
export const oneCheckProof = prove(oneCheck, () => auto);

// So all of them do, by induction on the checks.
export const allChecks = law((checks: readonly Check[], review: Review, limit: number): boolean => !within(review, limit) || within(after(checks, review, limit), limit));
export const allChecksProof = prove(allChecks, (checks, review, limit) =>
  cases(within(review, limit), {
    false: () => auto,
    true: () =>
      cases(checks, {
        nil: () => refl,
        cons: ({ head, tail }) => have(within(next(review, head, limit), limit), rewrite(oneCheck(review, head, limit), refl), () => rewrite(allChecks(tail, next(review, head, limit), limit), refl)),
      }),
  }),
);

export const neverOverLimitProof = prove(laws.neverOverLimit, (checks, limit) =>
  cases(Number.isSafeInteger(limit) && limit >= 0, {
    false: () => auto,
    true: () => have(within(START, limit), auto, () => have(within(after(checks, START, limit), limit), rewrite(allChecks(checks, START, limit), refl), () =>
      // What `after` gives is a record: with its fields named, the last fact says the rest.
      cases(after(checks, START, limit), { record: () => auto }))),
  }),
);
