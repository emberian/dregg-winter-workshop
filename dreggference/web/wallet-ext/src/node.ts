// SPDX-License-Identifier: AGPL-3.0-or-later
// A node of a SolanaSquared network, and a Solana RPC, over HTTP. What they answer is data: what it is worth is for `ledger.ts` to
// find out with the wallet's module. A node that is reached through relays (`solana-squared onion-gateway`) has the gateway's URL here.
import { encode } from "./wire.ts";

/** How long a node may take: an action is answered when its batch is certified. */
const LOOK = 20_000, ACT = 300_000;

/** A page's or a person's base URL: https, or this machine. */
export function baseUrl(text: unknown, what: string): string {
  const u = typeof text === "string" && URL.canParse(text.trim()) ? new URL(text.trim()) : undefined;
  if (!u || u.username || u.password || !(u.protocol === "https:" || (u.protocol === "http:" && ["localhost", "127.0.0.1"].includes(u.hostname)))) throw new Error("The " + what + " is not an https URL.");
  return u.href.replace(/\/+$/, "");
}

/** Something that says nothing of the request itself: it was let through by nobody, or nobody knows what became of it. */
export class Unanswered extends Error {}

async function asked(url: string, what: string, body: string | undefined, wait: number): Promise<Record<string, unknown>> {
  let r: Response;
  try {
    r = await fetch(url, { cache: "no-store", credentials: "omit", referrerPolicy: "no-referrer", redirect: "error", signal: AbortSignal.timeout(wait),
      ...(body === undefined ? {} : { method: "POST", headers: { "content-type": "application/json" }, body }) });
  } catch (e) { throw new Unanswered(what + (e instanceof DOMException && e.name === "TimeoutError" ? " did not answer in time." : " does not answer.")); }
  const v: unknown = await r.json().catch(() => undefined);
  if (!v || typeof v !== "object") throw new Unanswered(`${what} answered ${r.status} and nothing that can be read.`);
  if (typeof (v as { error?: unknown }).error === "string" && (r.status === 429 || r.status >= 500)) throw new Unanswered(what + ": " + (v as { error: string }).error);
  return v as Record<string, unknown>;
}

/** A 64-bit number that goes into a node's JSON as a number: JavaScript's lose the low digits. */
export class U64 { readonly n: bigint; constructor(n: bigint | string) { this.n = BigInt(n); } }
/** JSON as the node reads its own actions: digits and all. */
export function actionJson(v: unknown): string {
  if (v instanceof U64) return v.n.toString();
  if (Array.isArray(v)) return "[" + v.map(actionJson).join() + "]";
  if (v && typeof v === "object") return "{" + Object.entries(v).map(([k, x]) => JSON.stringify(k) + ":" + actionJson(x)).join() + "}";
  return JSON.stringify(v);
}
/** The four words of 32 bytes. */
export const words = (hex: string): U64[] => [0, 1, 2, 3].map(i => new U64("0x" + hex.slice(16 * i, 16 * i + 16).match(/../g)!.reverse().join("")));

export type NodeState = { batches: string; slot: string; commitment: string; light: string; of: (Record<string, unknown> & { account: string; asset: string; pool: string; records: unknown[] }) | null; pool: { lamports: string; tokens: string } | null };
export type Receipt = { seq: number; promised: boolean };
export type NodeBatch = { seq: string; header_hex: string; settled: boolean; exits: { recipient_hex: string; lamports: string; kind: number; what_hex: string }[] };
export type NodeAccount = { opening_hex?: string; package_hex: string; owner_hex: string | null; data_hex: string | null; number: string | null; escape: Record<string, string | null> };

export class Node {
  readonly url: string;
  constructor(url: string) { this.url = baseUrl(url, "node's address"); }
  async #ask<T>(path: string, body?: string, wait = body === undefined ? LOOK : ACT): Promise<T> {
    const v = await asked(this.url + path, "The node", body, wait);
    if (typeof v.error === "string") throw new Error("The node: " + v.error);
    return v.ok as T;
  }
  network(): Promise<Record<string, unknown>> { return this.#ask("/network"); }
  state(): Promise<NodeState> { return this.#ask("/state"); }
  /** The batch that an action sent now goes into, and its slot. */
  next(): Promise<{ seq: string; slot: string }> { return this.#ask("/next"); }
  /** `null` where the node says there is none. */
  account(address: string): Promise<NodeAccount | null> { return this.#ask("/light/account/" + address); }
  batch(seq: bigint): Promise<NodeBatch> { return this.#ask("/light/batch/" + seq); }
  quote(sell: boolean, amount: bigint): Promise<{ pays: string }> { return this.#ask("/quote", JSON.stringify(encode({ sell, amount })), LOOK); }
  /** `/faucet`, `/swap` and `/exit`, answered when the batch is certified. */
  desk<T>(path: "/faucet" | "/swap" | "/exit", body: Record<string, unknown>): Promise<T> { return this.#ask(path, JSON.stringify(encode(body))); }
  /** Lamports of the network's faucet: into the account at `address` here, and to that address on Solana. */
  lamports(address: string): Promise<{ signature: string; lamports: string; above: string }> { return this.#ask("/faucet", JSON.stringify({ address })); }
  /** One of the node's `MempoolAction`s, answered with a receipt. */
  submit(action: Record<string, unknown>): Promise<Receipt> { return this.#ask("/submit", actionJson(action)); }
}

type Info = { lamports: number; owner: string; data: [string, "base64"] } | null;
const un64 = (s: string) => Uint8Array.from(atob(s), c => c.charCodeAt(0));
const in64 = (b: Uint8Array) => { let s = ""; for (const x of b) s += String.fromCharCode(x); return btoa(s); };

/** Solana's JSON-RPC. */
export class Solana {
  readonly url: string;
  constructor(url: string) { this.url = baseUrl(url, "Solana RPC"); }
  async #ask<T>(method: string, ...params: unknown[]): Promise<T> {
    const v = await asked(this.url, "Solana", JSON.stringify({ jsonrpc: "2.0", id: 1, method, params }), LOOK);
    const e = v.error as { message?: unknown } | undefined;
    if (e) throw new Error("Solana: " + String(e.message));
    return v.result as T;
  }
  async balance(address: string): Promise<bigint> { return BigInt((await this.#ask<{ value: number }>("getBalance", address, { commitment: "confirmed" })).value); }
  async account(address: string): Promise<{ owner: string; lamports: bigint; data: Uint8Array } | undefined> {
    const { value: a } = await this.#ask<{ value: Info }>("getAccountInfo", address, { encoding: "base64", commitment: "confirmed" });
    return a ? { owner: a.owner, lamports: BigInt(a.lamports), data: un64(a.data[0]) } : undefined;
  }
  /** The least that an account of so many bytes holds there. */
  async rent(bytes: number): Promise<bigint> { return BigInt(await this.#ask<number>("getMinimumBalanceForRentExemption", bytes)); }
  async blockhash(): Promise<string> { return (await this.#ask<{ value: { blockhash: string } }>("getLatestBlockhash", { commitment: "confirmed" })).value.blockhash; }
  /** Send a signed transaction, and wait until it has landed. */
  async send(transaction: Uint8Array): Promise<string> {
    const signature = await this.#ask<string>("sendTransaction", in64(transaction), { encoding: "base64", preflightCommitment: "confirmed" });
    for (const end = Date.now() + 90_000; Date.now() < end; await new Promise(r => setTimeout(r, 400))) {
      const [s] = (await this.#ask<{ value: ({ err: unknown; confirmationStatus?: string } | null)[] }>("getSignatureStatuses", [signature])).value;
      if (s?.err) throw new Error("Solana refused the transaction: " + JSON.stringify(s.err));
      if (s && s.confirmationStatus !== "processed") return signature;
    }
    throw new Error("Solana has not confirmed the transaction " + signature + ". It may still land.");
  }
}
