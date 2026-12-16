// Review locally before authorizing another order. The relay's sync feed
// cannot distinguish an unsent order from one accepted but not yet matched.
import { sha256 } from "@noble/hashes/sha2.js";
import { objectNumber, type DreggFiApi, type JsonObject } from "./api";
import { bytesToHex, concatBytes, textBytes } from "./encoding";
import { readNetworkStatus } from "./sync";

export function auctionSlot(status: JsonObject): bigint {
  // An unavailable slot is a relay outage. Never let a status response
  // redirect this wallet's traffic to a new RPC host.
  if (status.current_slot == null) throw new Error("No fresh auction slot available. Retry when the relay is online.");
  const n = objectNumber(status, "current_slot");
  if (n === undefined || !Number.isSafeInteger(n) || n < 0) throw new Error("Invalid auction slot.");
  return BigInt(n);
}

export async function freshAuctionSlot(api: Pick<DreggFiApi, "status">, scope: Uint8Array): Promise<bigint> {
  // The current daemon queries its RPC on every /status call.
  const status = await api.status();
  const current = readNetworkStatus(status);
  if (!current.poolScope || bytesToHex(current.poolScope) !== bytesToHex(scope)) {
    throw new Error("Pool changed. Rescan before creating an order.");
  }
  return auctionSlot(status);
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
