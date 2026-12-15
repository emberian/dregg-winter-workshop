import { keccak_256 } from "@noble/hashes/sha3.js";
import { concatBytes, textBytes } from "./encoding";
import type { EvmJoinSplit, EvmNote, VaultWasm } from "./vault";

/** One party's private agreement and independent incoming invoice. */
export interface EvmQuoteLeg {
  side: 0 | 1;
  expiry: bigint;
  spend: EvmJoinSplit;
  receive: { asset: Uint8Array; note: EvmNote };
}

type Pair = readonly [Uint8Array, Uint8Array];
const equal = (a: Uint8Array, b: Uint8Array) => a.length === b.length && a.every((x, i) => x === b[i]);
const zero = (a: Uint8Array) => a.every(x => x === 0);

/** Exchange a 64-byte commitment before proving. The receiving party
 * needs the payment commitment, while nullifiers and the change outputs
 * can stay inside the proposing wallet until the proof is released. */
export function evmQuoteCapsule(statement: Uint8Array): Uint8Array {
  if (statement.length !== 352 || !zero(statement.subarray(224, 320))) {
    throw new Error("Expected a private transfer.");
  }
  return concatBytes(keccak_256(statement.subarray(0, 320)), statement.subarray(128, 160));
}

export function evmQuoteMemo(expiry: bigint, legs: Pair): Uint8Array {
  if (expiry <= 0n || expiry >= (1n << 64n)) throw new Error("Invalid quote expiry.");
  if (legs.some(x => x.length !== 64 || zero(x.subarray(32))) || equal(legs[0], legs[1])) {
    throw new Error("Expected two distinct quote capsules.");
  }
  const deadline = new Uint8Array(32);
  new DataView(deadline.buffer).setBigUint64(24, expiry, false);
  const hash = keccak_256(concatBytes(textBytes("DRGPOOL5/EVM/RFQ/v1"), deadline, ...legs));
  return concatBytes(textBytes("RFQ1"), hash.subarray(0, 28));
}

/** Verify this spend and the opposite leg's payout against the user's own
 * invoice. A matching memo alone cannot establish ownership or value. */
export async function approveEvmQuote(vault: VaultWasm, plan: EvmQuoteLeg,
  previews: Pair, proposedMemo: Uint8Array, now: bigint): Promise<EvmJoinSplit> {
  const { side, spend, expiry, receive } = plan;
  if (now > expiry) throw new Error("Quote expired.");
  if (receive.note.amount <= 0n || equal(receive.asset, spend.asset)
      || (receive.note.appTag && !zero(receive.note.appTag))
      || !spend.inputs.some(i => !i.dummy && equal(i.note.ownerRoot, receive.note.ownerRoot))) {
    throw new Error("Expected a spendable invoice for another asset in this wallet.");
  }
  const memoHash = evmQuoteMemo(expiry, previews);
  if (!equal(memoHash, proposedMemo)) throw new Error("Quote commitment changed.");
  const expected = await vault.evmCommitment(receive.asset, receive.note);
  const other = previews[side === 0 ? 1 : 0];
  if (!equal(expected, other.subarray(32))) throw new Error("Counterparty payout differs from invoice.");
  const approved = { ...spend, memoHash };
  if (!equal(evmQuoteCapsule(await vault.previewEvm(approved)), previews[side])) {
    throw new Error("Quote changed this wallet's spend.");
  }
  return approved;
}
