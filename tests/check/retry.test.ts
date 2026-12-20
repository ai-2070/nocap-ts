import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { check } from "../../src/check.ts";
import { disk } from "./files.ts";

const FILES = ["examples/retry/laws.ts", "examples/retry/proofs.ts", "examples/retry/app.ts", "effects/http.ts", "effects/log.ts", "prelude/effects.ts", "prelude/list.ts", "lib/nocap-ts.ts"];
const app = readFileSync("examples/retry/app.ts", "utf8");
const withApp = (text: string) => {
  expect(text).not.toBe(app);
  const r = check(new Map([...disk(...FILES), ["examples/retry/app.ts", text]]));
  return { r, by: Object.fromEntries(r.verdicts.map((x) => [x.law, x])) };
};

test("the retry program: allowed targets and the request bound are proved for every run", () => {
  const r = check(disk(...FILES));
  expect(r.verdicts.map((x) => `${x.law}: ${x.status}`)).toEqual([
    "onlyTarget: proved",
    "boundedRequests: proved",
    "staysValid: proved",
    "allAppend: proved",
    "countAppend: proved",
    "stepAllowed: proved",
    "stepBudget: proved",
    "runBudget: proved",
  ]);
  expect(r.ok).toBe(true);
  expect(r.verdicts.every((x) => x.axioms.length === 0)).toBe(true);
});

test("an off-by-one in the retry bound is refuted with the run that shows it", () => {
  const { r, by } = withApp(app.replace("return 0n < s.retriesLeft", "return 0n <= s.retriesLeft"));
  expect(by.boundedRequests!.status).toBe("refuted");
  // One start and three answers that are not a 200: four requests, where the law allows three.
  const reply = 'http/response{body: "", status: 0n, url: ""}';
  expect(by.boundedRequests!.counterexample).toEqual({ events: `[app/start, ${reply}, ${reply}, ${reply}]` });
  // Still true, but its proof leans on a lemma whose proof was written for the old comparison.
  expect(by.onlyTarget!.status).toBe("open");
  expect(r.ok).toBe(false);
});

test("a request to another host is refuted", () => {
  const { by } = withApp(app.replace('effects: [httpGet(target), logInfo("retrying")]', 'effects: [httpGet("https://elsewhere.example"), logInfo("retrying")]'));
  expect(by.onlyTarget!.status).toBe("refuted");
  expect(by.onlyTarget!.counterexample).toEqual({ s: "idle", events: '[app/start, http/response{body: "", status: 0n, url: ""}]' });
});

test("starting again while waiting would exceed the bound, and is refuted", () => {
  const { by } = withApp(app.replace('? { state: { tag: "waiting", retriesLeft: maxRetries }, effects: [httpGet(target), logInfo("started")] } : stay(s);', '? { state: { tag: "waiting", retriesLeft: maxRetries }, effects: [httpGet(target), logInfo("started")] } : { state: s, effects: [httpGet(target)] };'));
  expect(by.boundedRequests!.status).toBe("refuted");
  expect(by.boundedRequests!.counterexample).toEqual({ events: "[app/start, app/start, app/start, app/start]" });
});
