import { expect, test } from "bun:test";
import { readFileSync } from "node:fs";
import { check } from "../../src/check.ts";
import { disk } from "./files.ts";

const FILES = ["examples/review/laws.ts", "examples/review/proofs.ts", "examples/review/review.ts", "lib/nocap-ts.ts"];
const PATH = "examples/review/review.ts";
const statuses = (files: ReadonlyMap<string, string>): Record<string, string> => Object.fromEntries(check(files).verdicts.map((v) => [v.law, v.status]));
const edited = (from: string, to: string): Map<string, string> => {
  const text = readFileSync(PATH, "utf8");
  expect(text.split(from).length).toBe(2);
  return new Map([...disk(...FILES), [PATH, text.replace(from, to)]]);
};

test("the review example is proved, also for any number of checks", () => {
  const r = check(disk(...FILES));
  expect(r.verdicts.map((v) => `${v.law}: ${v.status}`)).toEqual(["neverOverLimit: proved", "stallEnds: proved", "closesWhenDone: proved", "oneCheck: proved", "allChecks: proved"]);
  expect(r.ok).toBe(true);
});

test("a limit that is off by one is noticed", () => {
  const s = statuses(edited("review.asked >= limit", "review.asked > limit"));
  expect(s["neverOverLimit"]).not.toBe("proved");
  expect(s["oneCheck"]).not.toBe("proved");
  expect(s["closesWhenDone"]).toBe("proved");
});

test("counting by two is noticed: it can step over the limit", () => {
  expect(statuses(edited("review.asked + 1 : review.asked", "review.asked + 2 : review.asked"))["neverOverLimit"]).not.toBe("proved");
});

test("closing without a check that said so is refuted", () => {
  const s = statuses(edited('if (verdict === "unclear") return { kind: "escalate",', 'if (verdict === "unclear") return { kind: "close",'));
  expect(s["closesWhenDone"]).toBe("refuted");
});
