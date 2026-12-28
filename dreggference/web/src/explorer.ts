// SPDX-License-Identifier: AGPL-3.0-or-later
// The index of the explorer (`solana-squared explorer`, `GET /explore`): what it answers, asked again when the network moves. It says where things are. What a
// batch did, what an account holds and what Solana took are read and checked by the page that shows them.
import { type Accessor, createResource, createSignal } from "solid-js";
import { Solana } from "../wallet-ext/src/node";
import { hex } from "../wallet-ext/src/wire";
import type { Holds, Item, Step } from "./batch";
import { type Chain, asked } from "./chain";
import { lasts, some } from "./format";

/** How a batch settled, summed up over its transactions on Solana. Times are in seconds since 1970, and `at` of a slot in milliseconds. */
export type Settled = { first: number; seq: number; signature: string; slot: number; at: number | null; settler: string; by: "proof" | "run" | "word"; work: string | null; key: string | null; key_digest: string | null;
  proof_bytes: number; first_slot: number; first_at: number | null; transactions: number; units: number; fees: number };
export type Row = { seq: number; bytes: number; made_slot: number | null; made_at: number | null; signers: number; members: number; settled: Settled | null;
  did: { payments: number; deposits: number; opened: number; keys: number; exits: number; returned: number; lamports_in: string; lamports_out: string } };
export type Home = { batches: number; settled: number; slot_ms: number | null; newest: Row[]; behind: boolean;
  totals: { accounts: number; transactions: number; l1_transactions: number; l1_units: string; l1_fees: string } };
export type Entry = { index: number; what: string; from: string; to: string | null; lamports: string | null; back: string | null; signature: string; slot: number; at: number | null };
export type Part = "open" | "write" | "check" | "tell" | "settle" | "close";
export type OnSolana = { signature: string; slot: number; part: Part; units: number; fee: number; failed?: boolean };
export type BatchAt = Row & { slot_ms: number | null; entries: Entry[]; solana: OnSolana[]; exits: { to: string | null; lamports: string; paid: { signature: string; slot: number; at: number | null; by: string } | null }[] };
export type Move = { is: "in" | "out" | "back" | "escaped"; n: number; signature: string; slot: number; at: number | null; batch?: number | null; index?: number; what?: string; from?: string; account?: string; to?: string; lamports?: string };
export type AccountAt = { times: number; history: { seq: number; made_at: number | null; settled: boolean; step: Step }[]; crossed: Move[] };
export type Act = { is: string; [k: string]: unknown };
export type Vault = { read: false } | { read: true; vault: string; program: string; settles_by: "proof"; room: { name: string; deposits: number; transactions: number; exits: number; accounts: number } | null;
  slot: number; slot_ms: number | null; at: number | null; state: string; next_batch: number; last_batch: string; held_lamports: string; deposits: number; taken: number;
  waiting: { index: number; lamports: string; mint: string | null; tokens: string | null; decimals: number; to: string; back: string; what: string | null; signature: string | null; slot: number | null; at: number | null; due_slot: number | null }[];
  last_settled_slot: number; lease_slots: number; wind_slots: number; frozen: boolean; freezes_slot: number | null; freezes_at: number | null; reclaimed: string; escaped: string;
  committee: { epoch: number; size: number; quorum: number; fault_bound: number; members_root: string; members: { key: string; signed: number }[]; counted: number } | null;
  staked: string; min_bond: string; stakers: { key: string; bonded: string; unbonding: string; release_slot: number; convicted: boolean; behind: string }[];
  events: { signature: string; slot: number; at: number | null; payer: string; units: number; fee: number; acts: Act[] }[] };
export type Found = { is: "batch"; seq: number } | { is: "transaction"; seq: number; digest: string } | { is: "account"; address: string; known: boolean } | { is: "solana"; signature: string; seq: number | null; acts: Act[] };

const AMOUNTS = new Set(["lamports", "tokens", "amount", "nonce"]);
/** A step as `batch.ts` has it, whose amounts are numbers. */
export const revive = (s: Step): Step => ({ digest: s.digest, items: s.items.map(i => Object.fromEntries(Object.entries(i).map(([k, v]) => [k, AMOUNTS.has(k) ? BigInt(v as string) : (k === "was" || k === "now") && v ? { ...v as object, lamports: BigInt((v as { lamports: string }).lamports), tokens: BigInt((v as { tokens: string }).tokens) } as Holds : v])) as Item) });

/** It is `clock()` for whoever shows how long ago something was. */
const [clock, setClock] = createSignal(Date.now()), [beat, setBeat] = createSignal(0);
if (typeof document !== "undefined") {
  setInterval(() => { if (document.visibilityState === "visible") setClock(Date.now()); }, 1_000);
  // Payments on Solana and stakes change no state of the node's.
  setInterval(() => { if (document.visibilityState === "visible") setBeat(n => n + 1); }, 15_000);
}
export { clock };

export const explore = <T,>(chain: Chain, path: string) => asked<T>(chain.node(), "/explore" + path);

/** `now` with every part that `had` has too taken from `had`, so that a page draws again only what changed. */
function keep(had: unknown, now: unknown): unknown {
  if (had === now || typeof had !== "object" || typeof now !== "object" || !had || !now || Array.isArray(had) !== Array.isArray(now)) return now;
  if (Array.isArray(had) && Array.isArray(now)) {
    // A list grows at its head, so its members are known by what they are and not by their places.
    const old = new Map(had.map(x => [JSON.stringify(x), x as unknown])), all = now.map(x => old.get(JSON.stringify(x)) ?? x);
    return all.length === had.length && all.every((x, i) => x === had[i]) ? had : all;
  }
  const was = had as Record<string, unknown>, all = Object.fromEntries(Object.entries(now).map(([k, v]) => [k, keep(was[k], v)]));
  return Object.keys(was).length === Object.keys(all).length && Object.entries(all).every(([k, v]) => k in was && v === was[k]) ? had : all;
}

/** The answer at `path`, asked again whenever the network has moved. While it is asked the last answer stays, and what is the same in the next one stays too. */
export function live<T>(chain: Chain, path: Accessor<string | undefined>) {
  type Got = { at: string; ok: T } | { at: string; error: string };
  // A text, because every look at the node makes new objects, and two texts of the same numbers are equal.
  const [got] = createResource(() => { const at = path(), v = chain.status()?.vault; return at === undefined || !chain.network() ? undefined : [at, chain.state()?.batches, v?.seq, v?.inbox, v?.deposits_waiting, beat()].join(" "); },
    async (key, { value }: { value: Got | undefined }): Promise<Got> => {
      const at = key.split(" ")[0]!;
      let now: Got;
      try { now = { at, ok: await explore<T>(chain, at) }; } catch (e) { now = { at, error: e instanceof Error ? e.message : String(e) }; }
      return value?.at === at ? keep(value, now) as Got : now;
    });
  const latest = () => { const g = got.latest; return g && g.at === path() ? g : undefined; };
  return { value: () => { const g = latest(); return g && "ok" in g ? g.ok : undefined; }, error: () => { const g = latest(); return g && "error" in g ? g.error : undefined; } };
}

/** Whether Solana itself has a transaction `signature` that succeeded, names the vault's program, and has a batch in it: the header `header`, or its digest `digest` where batches after it settled at once with it. */
export async function settledBy(chain: Chain, signature: string, header: string, digest: string): Promise<boolean> {
  const n = chain.network()!, t = await new Solana(n.rpc, n.sequencer).ask<{ meta: { err: unknown }; transaction: [string, string] } | null>("getTransaction", signature, { encoding: "base64", maxSupportedTransactionVersion: 1, commitment: "confirmed" });
  if (!t) return false;
  const bytes = hex(Uint8Array.from(atob(t.transaction[0]), c => c.charCodeAt(0)));
  return t.meta.err === null && bytes.includes(n.bridge) && (bytes.includes(header) || bytes.includes(digest));
}

/** Milliseconds between two slots of Solana, where it is known how long a slot takes there. */
export const between = (from: number, to: number, slot_ms: number | null) => slot_ms === null ? undefined : Math.max(0, (to - from) * slot_ms);
/** The same in words, in slots where nobody knows how long they take. */
export const apart = (from: number, to: number, slot_ms: number | null) => { const ms = between(from, to, slot_ms); return ms === undefined ? some(Math.max(0, to - from), "slot") : lasts(ms); };
