// What `--watch` and `--cache` remember between runs: the keys of statements for
// which the search found no counterexample. Nothing here says that a law is proved.
// The file has one key on each line, after a line that names the format.

/** Enough for many thousand laws, in about a megabyte. */
const MAX_KEYS = 20_000;

/** The keys of old runs and of the latest, which go last: when there are too many, those not used for longest are dropped. */
export const remembered = (before: ReadonlySet<string>, latest: ReadonlySet<string>, max = MAX_KEYS): ReadonlySet<string> =>
  new Set([...[...before].filter((key) => !latest.has(key)), ...latest].slice(-max));

const FORMAT = "nocap-ts searched 1";

/** The keys in a saved file. One that is missing, damaged or of another format only costs time: nothing is taken from it. */
export const parseSearched = (text: string | null): ReadonlySet<string> => {
  const [format, ...keys] = (text ?? "").split("\n");
  return new Set(format === FORMAT ? keys.filter((key) => /^[0-9a-f]{64}$/.test(key)) : []);
};

export const renderSearched = (keys: ReadonlySet<string>): string => `${[FORMAT, ...keys].join("\n")}\n`;
