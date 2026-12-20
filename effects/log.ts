// Log lines as values. Nothing here writes anything: a program returns
// these, and the shell's interpreter writes them.

export type Log = { readonly tag: "log/info"; readonly message: string };

export const logInfo = (message: string): Log => ({ tag: "log/info", message });
