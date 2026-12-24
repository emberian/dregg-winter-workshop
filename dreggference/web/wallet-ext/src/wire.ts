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

/** The items of an answer of the prover, each after its length in four bytes. */
export function framed(b: Uint8Array): Uint8Array[] {
  const out: Uint8Array[] = [], v = new DataView(b.buffer, b.byteOffset, b.byteLength);
  for (let at = 0; at < b.length;) {
    const n = v.getUint32(at, true);
    if (at + 4 + n > b.length) throw new Error("The prover's answer is cut short.");
    out.push(b.subarray(at + 4, at += 4 + n));
  }
  return out;
}

/** `text` in units of 10^-places, or nothing when it is no such number. Half of the world writes a comma where the other half writes a point, and a phone's keyboard
 *  has the one of its region. `1,500` is a thousand and a half to one reader and one and a half to another, so it is neither. */
export function units(text: string, places: number): bigint | undefined {
  const m = text.trim().match(/^(\d{1,12})(?:([.,])(\d+))?$/);
  if (!m || (m[3]?.length ?? 0) > places || (m[2] === "," && m[3]!.length === 3 && !/^0+$/.test(m[1]!))) return;
  return BigInt(m[1]!) * 10n ** BigInt(places) + BigInt((m[3] ?? "").padEnd(places, "0") || "0");
}

const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
/** A Solana address, from its 32 bytes in hex. */
export function base58(hex: string): string {
  let n = BigInt("0x" + (hex || "0")), s = "";
  for (; n > 0n; n /= 58n) s = DIGITS[Number(n % 58n)] + s;
  return "1".repeat(hex.match(/^(?:00)*/)![0].length / 2) + s;
}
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
