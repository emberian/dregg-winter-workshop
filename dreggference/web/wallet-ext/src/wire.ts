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

const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
/** The 32 bytes of a Solana address or blockhash, in hex. */
export function address32(text: string): string {
  let n = 0n;
  for (const c of text.trim()) {
    const d = DIGITS.indexOf(c);
    if (d < 0) throw new Error("Not a Solana address.");
    n = n * 58n + BigInt(d);
  }
  const h = n.toString(16).padStart(64, "0"), zeros = text.trim().match(/^1*/)![0].length;
  // One spelling: as many ones at its head as it has bytes of zero.
  if (h.length !== 64 || (h.match(/^(?:00)*/)![0].length / 2) !== zeros) throw new Error("Not a Solana address.");
  return h;
}
