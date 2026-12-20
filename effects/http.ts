// HTTP requests as values. Nothing here performs a request: a program returns
// these, and the shell's interpreter carries them out.

export type Http = { readonly tag: "http/get"; readonly url: string };

export const httpGet = (url: string): Http => ({ tag: "http/get", url });

/** What the world answers. The program receives these as events. */
export type HttpEvent =
  | { readonly tag: "http/response"; readonly url: string; readonly status: bigint; readonly body: string }
  | { readonly tag: "http/failed"; readonly url: string };
