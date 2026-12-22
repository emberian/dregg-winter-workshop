// SPDX-License-Identifier: AGPL-3.0-or-later
// Requests and replies as JSON: bytes in lower-case hex, 64-bit integers in decimal strings. The page's side, the service worker
// and the WebAssembly module read the same text.
export const CHANNEL = "solana2-cipherclerk/2";
export type Reply = { ok: unknown } | { error: string };

export const hex = (b: Uint8Array) => Array.from(b, x => x.toString(16).padStart(2, "0")).join("");
export function unhex(s: string): Uint8Array {
  if (!/^(?:[0-9a-f]{2})*$/.test(s)) throw new Error("Not bytes in hex.");
  return Uint8Array.from(s.match(/../g) ?? [], x => parseInt(x, 16));
}
export function encode(v: unknown): unknown {
  if (v instanceof Uint8Array) return hex(v);
  if (typeof v === "bigint") return v.toString();
  if (Array.isArray(v)) return v.map(encode);
  if (v && typeof v === "object") return Object.fromEntries(Object.entries(v).filter(([, x]) => x !== undefined).map(([k, x]) => [k, encode(x)]));
  return v;
}
