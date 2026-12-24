// SPDX-License-Identifier: AGPL-3.0-or-later
// Numbers and bytes as people read them.
import { unhex } from "../wallet-ext/src/wire";

const DIGITS = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
/** A Solana address, from its 32 bytes in hex. */
export function base58(hex: string): string {
  let n = BigInt("0x" + (hex || "0")), s = "";
  for (; n > 0n; n /= 58n) s = DIGITS[Number(n % 58n)] + s;
  return "1".repeat(hex.match(/^(?:00)*/)![0].length / 2) + s;
}

/** `text` in units of 10^-places, or nothing when it is no such number. */
export function units(text: string, places: number): bigint | undefined {
  const m = text.trim().match(/^(\d{1,12})(?:\.(\d+))?$/);
  if (!m || (m[2]?.length ?? 0) > places) return;
  return BigInt(m[1]!) * 10n ** BigInt(places) + BigInt((m[2] ?? "").padEnd(places, "0") || "0");
}
export function decimal(n: bigint, places: number): string {
  const digits = (n < 0n ? -n : n).toString().padStart(places + 1, "0"), cut = digits.length - places;
  const part = digits.slice(cut).replace(/0+$/, "");
  return (n < 0n ? "−" : "") + BigInt(digits.slice(0, cut)).toLocaleString("en-US") + (part && "." + part);
}
export const count = (n: number | bigint) => n.toLocaleString("en-US");
export const some = (n: number, one: string, many = one + "s") => count(n) + " " + (n === 1 ? one : many);
export const sol = (n: bigint | string) => decimal(BigInt(n), 9) + " SOL";
/** A ledger knows a token by its number, and nothing else of it. Our genesis pools hold a test dollar of six decimals. */
export const TOKEN = "tUSD", TOKEN_PLACES = 6;
export const token = (n: bigint | string) => decimal(BigInt(n), TOKEN_PLACES) + " " + TOKEN;
/** An amount of a ledger's asset, whose number is `0` for SOL. `pool` is the one the pool trades. */
export const money = (asset: string, n: bigint | string, pool?: string | null) => asset === "0" ? sol(n) : asset === pool ? token(n) : `${BigInt(n).toLocaleString("en-US")} of asset ${asset}`;

/** The wallet's account of what was done, with its base units as amounts and its signatures cut. */
export const plainly = (text: string, pool: string | null) => text.replace(/(\d+) units of asset (\d+)/g, (_, n: string, a: string) => money(a, n, pool)).replace(/(\d+) lamports/g, (_, n: string) => sol(n)).replace(/[1-9A-HJ-NP-Za-km-z]{64,}/g, s => short(s, 8, 8));
/** An amount for a dial: four decimals, and none that a large one does not need. */
export const dial = (n: bigint, places: number) => { const drop = 10n ** BigInt(n >= 10n ** BigInt(places + 4) ? places : places - 4); return decimal(n / drop * drop, places); };

export const short = (s: string, head = 6, tail = 4) => s.length <= head + tail + 1 ? s : s.slice(0, head) + "…" + s.slice(-tail);
export const ms = (n: number) => (n < 10 ? n.toFixed(1) : count(Math.round(n))) + " ms";
export const size = (bytes: number) => bytes < 10_000 ? count(bytes) + " B" : bytes < 1e7 ? (bytes / 1e3).toFixed(bytes < 1e5 ? 1 : 0) + " kB" : (bytes / 1e6).toFixed(1) + " MB";
export const said = (e: unknown) => e instanceof Error ? e.message : String(e);
export const ago = (at: number, now = Date.now()) => { const s = Math.max(0, Math.round((now - at) / 1000)); return s < 60 ? s + " s ago" : s < 3600 ? Math.floor(s / 60) + " min ago" : s < 48 * 3600 ? Math.floor(s / 3600) + " h ago" : Math.floor(s / 86400) + " days ago"; };
/** A length of time of a few seconds, or of days. */
export const lasts = (ms: number) => ms < 9_950 ? (ms / 1000).toFixed(1) + " s" : ms < 90_000 ? Math.round(ms / 1000) + " s" : ms < 5400_000 ? Math.round(ms / 60_000) + " min" : ms < 48 * 3600_000 ? Math.round(ms / 3600_000) + " hours" : Math.round(ms / 86400_000) + " days";
/** A large count, in three digits. */
export const round = (n: number | bigint | string) => { const x = Number(n); return x < 1e4 ? count(x) : x < 1e6 ? (x / 1e3).toPrecision(3) + "k" : x < 1e9 ? (x / 1e6).toPrecision(3) + "M" : (x / 1e9).toPrecision(3) + "B"; };

/** About how long, for somebody who waits. */
export const about = (seconds: number) => seconds < 90 ? `about ${Math.ceil(seconds / 5) * 5} seconds` : `about ${Math.round(seconds / 60)} minutes`;

export function concat(parts: readonly Uint8Array[]): Uint8Array<ArrayBuffer> {
  const out = new Uint8Array(parts.reduce((n, p) => n + p.length, 0));
  let at = 0;
  for (const p of parts) { out.set(p, at); at += p.length; }
  return out;
}

/** Bytes in hex, read in order. */
export class Reader {
  readonly #b: Uint8Array; readonly #v: DataView; at = 0;
  constructor(hex: string) { this.#b = unhex(hex); this.#v = new DataView(this.#b.buffer); }
  take(n: number): Uint8Array {
    if (this.at + n > this.#b.length) throw new Error("The node's answer is cut short.");
    return this.#b.subarray(this.at, this.at += n);
  }
  hex(n: number): string { return Array.from(this.take(n), x => x.toString(16).padStart(2, "0")).join(""); }
  u8(): number { return this.take(1)[0]!; }
  u32(): number { const at = this.at; this.take(4); return this.#v.getUint32(at, true); }
  u64(): bigint { const at = this.at; this.take(8); return this.#v.getBigUint64(at, true); }
  get left(): number { return this.#b.length - this.at; }
}
