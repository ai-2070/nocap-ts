// What the kernel returns when it rejects something. A failure is a value;
// `KernelFail` only carries one out of deep recursion to the kernel's boundary.

import type { Span } from "./term.ts";

export type Note = { readonly label: string; readonly text: string };

export type Failure = {
  readonly code: string;
  readonly title: string;
  readonly at?: Span;
  /** Text shown under the marked source. */
  readonly label?: string;
  readonly notes: readonly Note[];
  readonly help: readonly string[];
  /** A step to put in place of the one that failed, when one is known to work. The kernel never sets it. */
  readonly step?: string;
};

export class KernelFail {
  constructor(readonly failure: Failure) {}
}

export const failure = (
  code: string,
  at: Span | undefined,
  title: string,
  rest: { label?: string; notes?: readonly Note[]; help?: readonly string[] } = {},
): Failure => ({
  code,
  title,
  ...(at ? { at } : {}),
  ...(rest.label ? { label: rest.label } : {}),
  notes: rest.notes ?? [],
  help: rest.help ?? [],
});

export const bail = (
  code: string,
  at: Span | undefined,
  title: string,
  rest: { label?: string; notes?: readonly Note[]; help?: readonly string[] } = {},
): never => {
  throw new KernelFail(failure(code, at, title, rest));
};
