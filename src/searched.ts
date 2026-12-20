// What `--watch` and `--cache` remember between runs: the keys of statements for
// which the search found no counterexample. Nothing here says that a law is proved.

/** Enough for many thousand laws, in about a megabyte. */
const MAX_KEYS = 20_000;

/** The keys of old runs and of the latest, which go last: when there are too many, those not used for longest are dropped. */
export const remembered = (before: ReadonlySet<string>, latest: ReadonlySet<string>, max = MAX_KEYS): ReadonlySet<string> =>
  new Set([...[...before].filter((key) => !latest.has(key)), ...latest].slice(-max));
