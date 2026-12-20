// Which file is the surface of nocap-ts. The verifier gives `eq`, `implies`,
// `law` and the rest a meaning of its own, which is only right for the real
// file: one that just has its name may define them differently.

import { API_ID } from "../calculus-id.ts";
import { sha256Hex } from "../claim/sha256.ts";

/** The content hash of a copy of the surface, whatever its line ends. */
export const apiIdOf = (text: string): string => sha256Hex(text.replace(/\r\n/g, "\n"));

export const hasApiName = (file: string): boolean => /(^|\/)nocap-ts(\.ts)?$/.test(file);

export const isApiFile = (file: string, text: string): boolean => hasApiName(file) && apiIdOf(text) === API_ID;
