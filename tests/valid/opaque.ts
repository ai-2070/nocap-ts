import { auto, cases, have, law, opaque, prove, refl, rewrite } from "../../lib/nocap-ts.ts";

// A rule about counts, in the middle of text that no law looks at.
export type Note = { text: string; from: string | null };
export type Move = { kind: "ask"; text: string } | { kind: "close"; text: string; left: number };

// Read by nothing: it has a loop. The laws hold whatever it gives.
export const shorten = (text: string, max: number): string => {
  let out = "";
  for (const word of text.split(/\s+/)) if (out.length + word.length < max) out += `${word} `;
  return out;
};
export const assumed = opaque(shorten);

export const move = (notes: readonly Note[], asked: number, limit: number): Move => {
  const said = notes.filter((n) => n.text.trim() !== "");
  const names = said.map((n) => n.from?.toLowerCase() ?? "someone").join(", ");
  if (said.length === 0 || asked >= limit) return { kind: "close", text: `Closed after ${asked} question${asked === 1 ? "" : "s"}`, left: limit - asked };
  return { kind: "ask", text: shorten(`${names} wrote: ${said[0]?.text ?? ""}`, 80) };
};

export const stopsAtLimit = law((notes: readonly Note[], asked: number, limit: number): boolean => move(notes, asked, limit).kind === "close" || !(asked >= limit));
export const stopsAtLimitProof = prove(stopsAtLimit, () => auto);
export const closesWithoutNotes = law((asked: number, limit: number): boolean => move([], asked, limit).kind === "close");
export const closesWithoutNotesProof = prove(closesWithoutNotes, () => auto);

// Induction over something that reaches an opaque function.
export const words = (notes: readonly Note[]): bigint => (notes.length === 0 ? 0n : (notes[0].text.trim() === "" ? 0n : 1n) + words(notes.slice(1)));
export const notNegative = law((notes: readonly Note[]): boolean => words(notes) >= 0n);
export const notNegativeProof = prove(notNegative, (notes) =>
  cases(notes, { nil: () => refl, cons: ({ head, tail }) => have(words(tail) >= 0n, rewrite(notNegative(tail), refl), () => auto) }),
);
