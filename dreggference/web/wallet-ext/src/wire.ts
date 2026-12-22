// SPDX-License-Identifier: AGPL-3.0-or-later
// Requests and replies as JSON: extension messages carry neither byte arrays nor bigints.
export const CHANNEL = "solana2-pq-wallet/1";
export type Reply = { ok: unknown } | { error: string };
export type Pending = { id: string; origin: string; title: string; lines: string[] };

export function encode(v: unknown): unknown {
  if (v instanceof Uint8Array) return { $b: btoa(Array.from(v, x => String.fromCharCode(x)).join("")) };
  if (typeof v === "bigint") return { $n: v.toString() };
  if (Array.isArray(v)) return v.map(encode);
  if (v && typeof v === "object") return Object.fromEntries(Object.entries(v).filter(([, x]) => x !== undefined).map(([k, x]) => [k, encode(x)]));
  return v;
}
export function decode(v: unknown): unknown {
  if (Array.isArray(v)) return v.map(decode);
  if (!v || typeof v !== "object") return v;
  const o = v as Record<string, unknown>;
  if (typeof o.$b === "string") return Uint8Array.from(atob(o.$b), c => c.charCodeAt(0));
  if (typeof o.$n === "string") return BigInt(o.$n);
  return Object.fromEntries(Object.entries(o).map(([k, x]) => [k, decode(x)]));
}
