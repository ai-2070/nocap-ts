import { law } from "../../lib/nocap-ts.ts";
import { after, decide, STALL_LIMIT, START, type Check, type Review } from "./review.ts";

// Whatever the checks say, and however many there are, changes are never asked
// for more often than the limit. The counts are ordinary numbers, so the limit
// has to be one that a number holds exactly.
export const neverOverLimit = law((checks: readonly Check[], limit: number): boolean => !(Number.isSafeInteger(limit) && limit >= 0) || after(checks, START, limit).asked <= limit);

// Once nothing has moved for long enough, no more changes are asked for.
export const stallEnds = law((check: Check, review: Review, limit: number): boolean => check.progress !== undefined || !(review.stalled + 1 >= STALL_LIMIT) || decide(check, review, limit).kind !== "ask");

// Work is only closed when a check said that it is done.
export const closesWhenDone = law((check: Check, review: Review, limit: number): boolean => decide(check, review, limit).kind !== "close" || check.verdict === "done");
