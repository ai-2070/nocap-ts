// The shell: the loop that performs what a program asks for.
//
// This is not verified code and the verifier never reads it. A program's laws
// say which effects it requests; whether those requests are carried out as
// intended depends on this loop and on the handlers given to it.

/** Hands an event back to the program, for example the answer to a request. */
export type Emit<E> = (event: E) => void;

/** Performs one kind of effect. It must emit any answer before it finishes. */
export type Handler<F, E> = (effect: F, emit: Emit<E>) => void | Promise<void>;

/** One handler per case of the effect type, keyed by tag. */
export type Handlers<F extends { readonly tag: string }, E> = { readonly [K in F["tag"]]: Handler<Extract<F, { readonly tag: K }>, E> };

export type ShellResult<S, F> = {
  readonly state: S;
  /** Every effect that was performed, in order. */
  readonly effects: readonly F[];
  readonly steps: number;
};

export type ShellOptions<S, E, F extends { readonly tag: string }> = {
  readonly step: (state: S, event: E) => { readonly state: S; readonly effects: readonly F[] };
  readonly initial: S;
  /** The events to begin with. Handlers add more as answers arrive. */
  readonly events: readonly E[];
  readonly handlers: Handlers<F, E>;
  /** Stops a program that never settles. Default: 10000. */
  readonly maxSteps?: number;
};

/** Feeds events to `step` until none are left, performing each requested effect in order. */
export const runShell = async <S, E, F extends { readonly tag: string }>(options: ShellOptions<S, E, F>): Promise<ShellResult<S, F>> => {
  const limit = options.maxSteps ?? 10_000;
  // Each handler takes one case of F; looked up by an effect's own tag, it is given that case.
  const handlers = options.handlers as unknown as Readonly<Record<string, Handler<F, E> | undefined>>;
  const queue: E[] = [...options.events];
  const performed: F[] = [];
  let state = options.initial;
  let steps = 0;
  while (queue.length > 0) {
    if (steps >= limit) throw new Error(`the shell stopped after ${limit} steps`);
    steps++;
    const result = options.step(state, queue.shift() as E);
    state = result.state;
    for (const effect of result.effects) {
      // A tag such as "toString" must not find what every object has.
      const handler = Object.hasOwn(handlers, effect.tag) ? handlers[effect.tag] : undefined;
      if (!handler) throw new Error(`no handler for the effect "${effect.tag}"`);
      performed.push(effect);
      await handler(effect, (event) => queue.push(event));
    }
  }
  return { state, effects: performed, steps };
};
