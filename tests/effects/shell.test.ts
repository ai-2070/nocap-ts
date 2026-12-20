// Runs the verified retry program for real, through the shell. HTTP is
// answered by a fake fetch, so nothing here touches the network.
import { expect, test } from "bun:test";
import type { Http } from "../../effects/http.ts";
import { logHandlers } from "../../effects/log.run.ts";
import { initial, maxRetries, step, target, type Effect, type Event } from "../../examples/retry/app.ts";
import { runShell, type Emit, type Handler } from "../../lib/shell.ts";

type Fetch = (url: string) => Promise<{ readonly status: number; readonly text: () => Promise<string> }>;

/** Answers with the given statuses in turn, then fails as if the network were down. */
const fakeFetch = (statuses: number[]): { calls: string[]; fetch: Fetch } => {
  const calls: string[] = [];
  const remaining = [...statuses];
  return {
    calls,
    fetch: async (url) => {
      calls.push(url);
      const status = remaining.shift();
      if (status === undefined) throw new Error("network down");
      return { status, text: async () => `answer ${calls.length}` };
    },
  };
};

/** An HTTP interpreter for tests: it performs a request with the fetch it is given. */
const httpHandlers = (fetch: Fetch): { readonly "http/get": Handler<Http, Event> } => ({
  "http/get": async (effect: Http, emit: Emit<Event>) => {
    try {
      const response = await fetch(effect.url);
      emit({ tag: "http/response", url: effect.url, status: BigInt(response.status), body: await response.text() });
    } catch {
      emit({ tag: "http/failed", url: effect.url });
    }
  },
});

const runWith = async (statuses: number[]) => {
  const net = fakeFetch(statuses);
  const lines: string[] = [];
  const result = await runShell<typeof initial, Event, Effect>({
    step,
    initial,
    events: [{ tag: "app/start" }],
    handlers: { ...httpHandlers(net.fetch), ...logHandlers<Event>((line) => lines.push(line)) },
  });
  return { ...result, calls: net.calls, lines };
};

test("two failures then a 200: three requests, all to the target, and success", async () => {
  const r = await runWith([500, 503, 200]);
  expect(r.state).toEqual({ tag: "done", ok: true });
  expect(r.calls).toEqual([target, target, target]);
  expect(r.lines).toEqual(["started", "retrying", "retrying", "succeeded"]);
});

test("a network that never answers: the program gives up within the proved bound", async () => {
  const r = await runWith([]);
  expect(r.state).toEqual({ tag: "done", ok: false });
  expect(BigInt(r.calls.length)).toBe(maxRetries + 1n);
  expect(r.calls.every((url) => url === target)).toBe(true);
  expect(r.lines.at(-1)).toBe("gave up");
});

test("the effects performed are the effects requested, in order", async () => {
  const r = await runWith([200]);
  expect(r.effects.map((e) => e.tag)).toEqual(["http/get", "log/info", "log/info"]);
  expect(r.steps).toBe(2);
});

test("an effect with no handler stops the shell instead of being dropped", async () => {
  const run = runShell<typeof initial, Event, Effect>({
    step,
    initial,
    events: [{ tag: "app/start" }],
    handlers: { ...logHandlers<Event>(() => {}) } as never,
  });
  await expect(run).rejects.toThrow('no handler for the effect "http/get"');
});

test("a program that never settles is stopped", async () => {
  type Ping = { readonly tag: "ping" };
  const forever = runShell<bigint, Ping, Ping>({
    step: (n) => ({ state: n + 1n, effects: [{ tag: "ping" }] }),
    initial: 0n,
    events: [{ tag: "ping" }],
    handlers: { ping: (effect, emit) => emit(effect) },
    maxSteps: 50,
  });
  await expect(forever).rejects.toThrow("the shell stopped after 50 steps");
});

test("an effect without a handler is an error, also when its tag names something every object has", async () => {
  type Odd = { readonly tag: "toString" } | { readonly tag: "__proto__" } | { readonly tag: "constructor" };
  for (const tag of ["toString", "__proto__", "constructor"] as const) {
    const handlers = {} as Parameters<typeof runShell<number, null, Odd>>[0]["handlers"];
    const ran = runShell<number, null, Odd>({ step: (state) => ({ state, effects: [{ tag }] }), initial: 0, events: [null], handlers });
    await expect(ran).rejects.toThrow(`no handler for the effect "${tag}"`);
  }
});
