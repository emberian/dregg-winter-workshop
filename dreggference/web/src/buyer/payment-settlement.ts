// Private inference-tab inspect. A valid spent marker can outlive both the
// funding root and transaction history. Report exact amounts only from a
// signed close for this nullifier with a matching registered verifier receipt.
import type { Tx } from "../coreceipt";
import { base64ToBytes, bytesToBase64, bytesToHex as hex, readU64le, textBytes, utf8 } from "../encoding";
import { inspectPayword } from "../payword-statement";
import { programId, poolScope } from "../pool5-deployment";
import { checkSignatures } from "../transaction-signature";
import { makeStandardNote, type VaultWasm } from "../vault";
import { POOL, poolId, pda, type poolState, rpc } from "./funding";

type Bank = Awaited<ReturnType<typeof poolState>> & { nullifier: Uint8Array };
type Lease = { ticks: number; expiry: number; buyer: Uint8Array; salt: Uint8Array };
type Commit = Pick<VaultWasm, "noteCommitment">;
export type Settlement = { signature: string; paidTicks: number; refundLamports: number };

function markerRecord({ marker, nullifier, slot }: Bank) {
  const { address, bump } = pda(textBytes("poolnull"), poolId(), nullifier);
  if (marker?.owner !== programId() || marker.executable !== false || marker.space !== 152 ||
      marker.data?.[1] !== "base64" || typeof marker.data[0] !== "string")
    throw new Error("Unexpected PayWord marker account.");
  const bytes = base64ToBytes(marker.data[0]);
  if (bytes.length !== 152 || utf8(bytes.subarray(0, 8)) !== "DRGPNUL1" ||
      hex(bytes.subarray(8, 40)) !== hex(poolId()) || hex(bytes.subarray(40, 72)) !== hex(nullifier) ||
      bytes.subarray(72, 136).some(Boolean) || bytes[144] !== bump || bytes.subarray(145).some(Boolean))
    throw new Error("Invalid PayWord channel marker.");
  const spent = Number(readU64le(bytes.subarray(136, 144)));
  if (!Number.isSafeInteger(spent) || spent < 1 || spent > slot) throw new Error("Invalid PayWord close slot.");
  return { address, spent };
}

// The settlement circuit reuses the funded salt on a standard refund note.
// Exactly one lamport per tick, at most sixteen candidate refunds. Never put
// the buyer's owner, the opening or these candidate notes into an RPC call.
async function refund(vault: Commit, lease: Lease, commitment: string) {
  if (commitment === "0".repeat(64)) return 0;
  for (let n = 1; n <= lease.ticks; ++n) {
    const note = makeStandardNote(new Uint8Array(32), BigInt(n), lease.buyer, lease.salt);
    try {
      if (hex(await vault.noteCommitment(note)) === commitment) return n;
    } finally {
      note.fill(0);
    }
  }
}

export async function readSettlement(vault: Commit, lease: Lease, bank: Bank, signal: AbortSignal):
  Promise<Settlement | undefined> {
  const { address, spent } = markerRecord(bank);
  const active = { address: POOL, id: poolId(), scope: hex(poolScope(poolId())) };
  const pool = { context: { slot: bank.slot }, value: {
    owner: programId(), data: [bytesToBase64(bank.data), "base64"] as [string, string],
  } };
  type Entry = { signature: string; slot: number; err: unknown };
  const history = await rpc<Entry[]>("getSignaturesForAddress", [address, {
    commitment: "confirmed", minContextSlot: bank.slot, limit: 32,
  }], signal).catch(() => undefined);
  signal.throwIfAborted();
  if (!Array.isArray(history)) return;
  const candidates = history.filter(e => e?.slot === spent && e.err === null &&
    typeof e.signature === "string" && /^[1-9A-HJ-NP-Za-km-z]{64,88}$/.test(e.signature));
  for (const { signature } of candidates.slice(0, 4)) {
    try {
      const tx = await rpc<Tx | null>("getTransaction", [signature, {
        encoding: "json", commitment: "confirmed", maxSupportedTransactionVersion: 1,
      }], signal);
      if (tx?.slot !== spent) continue;
      checkSignatures(tx);
      const close = inspectPayword(tx, pool, signature, active);
      if (!close || close.marker !== address || close.nf !== hex(bank.nullifier) ||
          close.expiry !== BigInt(lease.expiry)) continue;
      const refundLamports = await refund(vault, lease, close.refund);
      if (refundLamports === undefined) continue;
      const paidTicks = lease.ticks - refundLamports;
      if ((close.mode === "refund") !== (paidTicks === 0)) continue;
      return { signature, paidTicks, refundLamports };
    } catch {
      signal.throwIfAborted();
      // A pruned, malformed or unrelated transaction establishes no amount.
    }
  }
}
