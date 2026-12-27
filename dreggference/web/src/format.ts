// SPDX-License-Identifier: AGPL-3.0-or-later
// Numbers and bytes as people read them.
export { Reader, base58, concat, units } from "../wallet-ext/src/wire.ts";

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
export const plainly = (text: string, pool: string | null) => ruled(text).replace(/(\d+) units of asset (\d+)/g, (_, n: string, a: string) => money(a, n, pool)).replace(/(\d+) lamports/g, (_, n: string) => sol(n)).replace(/[1-9A-HJ-NP-Za-km-z]{64,}/g, s => short(s, 8, 8));
/** An amount for a dial: four decimals, and none that a large one does not need. */
export const dial = (n: bigint, places: number) => { const drop = 10n ** BigInt(n >= 10n ** BigInt(places + 4) ? places : places - 4); return decimal(n / drop * drop, places); };

export const short = (s: string, head = 6, tail = 4) => s.length <= head + tail + 1 ? s : s.slice(0, head) + "…" + s.slice(-tail);
export const ms = (n: number) => (n < 10 ? n.toFixed(1) : count(Math.round(n))) + " ms";
export const size = (bytes: number) => bytes < 10_000 ? count(bytes) + " B" : bytes < 1e7 ? (bytes / 1e3).toFixed(bytes < 1e5 ? 1 : 0) + " kB" : (bytes / 1e6).toFixed(1) + " MB";
/** The ledger's rules answer with the name of what is wrong (`step.rs`, `StepError`), and the node passes it on as it is. */
const REFUSALS: Record<string, string> = {
  NoAccount: "There is no account at that address on this network.",
  Place: "That address or number is taken already, or this was done before.",
  Refused: "The ledger’s rules do not allow this as things stand. Read the page again before you try once more.",
};
const ruled = (text: string) => text.replace(/^(?:The node: )?(?:the ledger refuses it: )?(?:"?(NoAccount|Place|Refused)"?|Shape\("([^"]*)"\))$/,
  (_, name: string | undefined, shape: string) => name ? REFUSALS[name]! : `The ledger does not take this: ${shape}.`);
export const said = (e: unknown) => ruled(e instanceof Error ? e.message : String(e));
export const ago = (at: number, now = Date.now()) => { const s = Math.max(0, Math.round((now - at) / 1000)); return s < 60 ? s + " s ago" : s < 3600 ? Math.floor(s / 60) + " min ago" : s < 48 * 3600 ? Math.floor(s / 3600) + " h ago" : Math.floor(s / 86400) + " days ago"; };
/** A length of time of a few seconds, or of days. */
export const lasts = (ms: number) => ms < 9_950 ? (ms / 1000).toFixed(1) + " s" : ms < 90_000 ? Math.round(ms / 1000) + " s" : ms < 5400_000 ? Math.round(ms / 60_000) + " min" : ms < 48 * 3600_000 ? Math.round(ms / 3600_000) + " hours" : Math.round(ms / 86400_000) + " days";
/** A large count, in three digits. */
export const round = (n: number | bigint | string) => { const x = Number(n); return x < 1e4 ? count(x) : x < 1e6 ? (x / 1e3).toPrecision(3) + "k" : x < 1e9 ? (x / 1e6).toPrecision(3) + "M" : (x / 1e9).toPrecision(3) + "B"; };

/** About how long, for somebody who waits. */
export const about = (seconds: number) => seconds < 90 ? `about ${Math.ceil(seconds / 5) * 5} seconds` : `about ${Math.round(seconds / 60)} minutes`;
