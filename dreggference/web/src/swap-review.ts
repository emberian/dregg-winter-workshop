// Review locally before authorizing another order. The relay's sync feed
// cannot distinguish an unsent order from one accepted but not yet matched.
import { sha256 } from "@noble/hashes/sha2.js";
import { objectNumber, objectString, type DreggFiApi } from "./api";
import { bytesToHex, concatBytes, textBytes } from "./encoding";
import { readNetworkStatus } from "./sync";

export async function freshAuctionSlot(api: Pick<DreggFiApi, "status">, scope: Uint8Array): Promise<bigint> {
  // The current daemon queries its RPC on every /status call.
  const status = await api.status();
  const current = readNetworkStatus(status);
  if (!current.poolScope || bytesToHex(current.poolScope) !== bytesToHex(scope)) {
    throw new Error("Pool changed. Rescan before creating an order.");
  }
  const slot = objectString(status, "current_slot", "slot");
  if (slot !== undefined) {
    const n = objectNumber(status, "current_slot", "slot");
    if (n === undefined || !Number.isSafeInteger(n) || n < 0) throw new Error("Invalid auction slot.");
    return BigInt(n);
  }
  if (!current.rpcUrl) throw new Error("No fresh auction slot available. Retry when the daemon is online.");
  const response = await fetch(current.rpcUrl, {
    method: "POST", headers: { "Content-Type": "application/json" }, credentials: "omit", referrerPolicy: "no-referrer",
    redirect: "error", signal: AbortSignal.timeout(15_000),
    body: JSON.stringify({ jsonrpc: "2.0", id: 1, method: "getSlot", params: [{ commitment: "confirmed" }] }),
  });
  if (!response.ok) throw new Error(`Solana getSlot returned HTTP ${response.status}.`);
  const payload = await response.json();
  const n = objectNumber(payload, "result");
  if (n === undefined || !Number.isSafeInteger(n) || n < 0 || payload.error) {
    throw new Error("Solana getSlot returned an invalid slot.");
  }
  return BigInt(n);
}

export const SWAP_UNCERTAIN = "A note scan cannot rule out a pending order. Check with the relay before submitting another swap.";

// Retain only the public order commitment in this tab across reload. Never
// persist addresses, order terms, fill material or spending authority.
export class SwapReview {
  private readonly key: string;

  constructor(scope: Uint8Array, owner: Uint8Array, private readonly store: Storage) {
    this.key = "dreggfi.pending." + bytesToHex(sha256(concatBytes(textBytes("swap-review/v1"), scope, owner)));
  }

  current(): string | null { return this.store.getItem(this.key); }

  begin(commitment: string, reviewed: string | null): void {
    if (!/^[0-9a-f]{64}$/.test(commitment)) throw new Error("Missing order commitment.");
    if (this.current() !== reviewed) throw new Error("Another order is awaiting review.");
    this.store.setItem(this.key, commitment);
  }

  filled(commitment: string): void {
    if (this.current() === commitment) this.store.removeItem(this.key);
  }
}
