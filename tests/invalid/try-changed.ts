import { law, prove, auto } from "../../lib/nocap-ts.ts";

// The block may change a `let` before it throws: the `catch` cannot know which value it has.
export const read = (s: string): boolean => {
  let seen = false;
  try {
    seen = true;
    const decoded = decodeURIComponent(s);
    return decoded === decoded && false;
  } catch {
    return seen;
  }
};
// False: `read("%")` is `true`.
export const target = law((s: string): boolean => !read(s));
export const proof = prove(target, () => auto);
