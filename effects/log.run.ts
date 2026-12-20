// The interpreter for effects/log.ts: it writes each message as a line.
// Unverified: this is where the effect actually happens.

import type { Handler } from "../lib/shell.ts";
import type { Log } from "./log.ts";

export const logHandlers = <E,>(write: (line: string) => void = (line) => console.log(line)): { readonly "log/info": Handler<Log, E> } => ({
  "log/info": (effect) => write(effect.message),
});
