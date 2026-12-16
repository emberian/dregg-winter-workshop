import { sha256 } from "@noble/hashes/sha2.js";
import { bytesToHex, concatBytes, textBytes } from "./encoding";
import { SwapReview } from "./swap-review";

// Only the last unresolved, proof-bound memo hash. Never save typed references,
// recipients, order terms, proofs or keys. Like SwapReview this survives reload
// in the same tab, with a separate slot for each wallet and pool.
export class OperationRecovery {
  readonly swap: SwapReview;
  private readonly key: string;

  constructor(
    scope: Uint8Array,
    owner: Uint8Array,
    private readonly store: Storage,
  ) {
    this.swap = new SwapReview(scope, owner, store);
    this.key = "dreggfi.send." + bytesToHex(sha256(concatBytes(textBytes("send-review/v1"), scope, owner)));
  }

  pendingSend(): string | null {
    const value = this.store.getItem(this.key);
    if (value !== null && !/^[0-9a-f]{64}$/.test(value)) throw new Error("Invalid saved send reference.");
    return value;
  }

  // Capture before crossing the submission boundary. A second form event or
  // a stale review must never silently replace a different operation.
  beginSend(reference: string): void {
    if (!/^[0-9a-f]{64}$/.test(reference)) throw new Error("Missing send reference.");
    if (this.pendingSend() !== null) throw new Error("Check the previous send before starting another.");
    this.store.setItem(this.key, reference);
  }

  forgetSend(reference: string): void {
    if (this.pendingSend() === reference) this.store.removeItem(this.key);
  }
}
