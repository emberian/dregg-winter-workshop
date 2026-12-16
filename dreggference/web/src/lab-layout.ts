import type { ProofPart } from "./proof-layout";
import { utf8 } from "./encoding";

type Span = [string, number, string?];

// Mirror the native writers. Refuse partial layouts when a codec changes.
// Offsets are relative to this object, including when bytes is a subarray.
export function labLayout(kind: string, bytes: Uint8Array): ProofPart[] {
  const out: ProofPart[] = [], view = new DataView(bytes.buffer, bytes.byteOffset, bytes.length);
  let offset = 0;
  function take(...fields: Span[]) {
    for (const [label, size, detail] of fields) {
      if (!Number.isSafeInteger(size) || size < 1 || size > bytes.length - offset) throw Error("Invalid lab field width.");
      out.push({ start: offset, end: offset + size, label, detail: detail ?? size + " B" });
      offset += size;
    }
  }
  function magic(expected: string) {
    if (utf8(bytes.subarray(0, expected.length)) !== expected) throw Error("Unknown " + kind + " encoding.");
    take(["Wire tag", 8, expected]);
  }
  switch (kind) {
    case "ClaimPqTabTicks":
      take(["Instruction", 1, "CLAIM_PQ_TAB_TICKS"], ["Paid ticks", 4, String(view.getUint32(1, true))], ["PayWord preimage", 32]);
      break;
    case "GapNonExistenceProof": case "MerklePath":
      for (let i = 0; i < 8; i++) take(["Sibling " + i, 50, i === 0 ? "Leaf level" : "Level " + i]);
      break;
    case "ZeroRevealStatement":
      take(["Name key", 50], ["Padding", 6], ["Authorization root", 32], ["New owner root", 32],
        ["Directory scope", 32], ["Fee nullifier", 32], ["Sealed record digest", 32], ["Lease era", 8],
        ["Action kind", 8], ["Action digest", 32]);
      break;
    case "MicroVoleithProof":
      magic("MVH1");
      take(["Proof profile", 8], ["Initialization vector", 16], ["VOLEitH and QuickSilver transcript", bytes.length - 32]);
      break;
    case "OnChainBleAnchor":
      take(["Note commitment", 48], ["Ciphertext availability root", 48]);
      break;
    case "CuckooBleCiphertext": {
      magic("DRGBLE1");
      take(["Tier", 1], ["Depth", 1], ["Ring dimension", 2], ["Directory root digest", 32], ["Identity tag", 48]);
      const size = (bytes.length - offset) / 3;
      for (let i = 0; i < 3; i++) take(["Encrypted path " + i, size]);
      break;
    }
    case "DaEscrowReceipt":
      take(["Ciphertext body digest", 32], ["Ring count", 4], ["Note commitment rings", view.getUint32(32, true) * 534]);
      for (let i = 0; i < 3; i++) take(["Path " + i + " length", 4], ["LNP proof " + i, view.getUint32(offset, true)]);
      break;
    case "ZoleanCert": {
      magic("ZOLN0001");
      // The lab currently emits custom-inductive certificates with no bus
      // ports or smoothing envelope. Enforce those tags before using offsets.
      if (view.getBigUint64(16, true) !== 2n || view.getBigUint64(168, true) !== 0n || view.getBigUint64(176, true) !== 0n) {
        throw Error("Unsupported .zolean certificate mode.");
      }
      take(["Domain", 8], ["Entry mode", 8, "Custom inductive"], ["Book digest", 48],
        ["Environment root", 48], ["Goal hash", 48], ["Bus ports", 8], ["Smoothing", 8],
        ["Argument", 8], ["Fuel limit", 8], ["Return value", 8], ["Fuel remaining", 8],
        ["Proof type", 8], ["Proof length", 8], ["SemVM proof", Number(view.getBigUint64(224, true))]);
      break;
    }
    case "SemVmZkProof":
      magic("SVZ7");
      take(["Tiled trace", 8]);
      for (const label of ["Trace shape", "Opening"]) {
        const n = Number(view.getBigUint64(offset, true));
        take([label + " length", 8], [label, Math.ceil(n / 8) * 8, n + " B before word alignment"]);
      }
      take(["Execution, regions and links", bytes.length - offset]);
      break;
    case "WorkerStreamReceiptBody":
      take(["Channel", 32], ["Worker Ed448 key", 57], ["Model ID", 8], ["Matrix index", 4], ["Rows", 4],
        ["Sequence", 8], ["Slot", 8], ["Prompt binding", 32], ["Key upload root", 32],
        ["Output root", 32, "The agent fixture hashes its derived seed here. No model ran."],
        ["Answer root", 32], ["Fee", 8], ["ML-DSA-44 key hash", 32]);
      break;
    case "SignedStreamReceipt":
      take(["Channel", 32], ["Ed25519 public key", 32], ["Model ID", 8], ["Matrix index", 4], ["Rows", 4],
        ["Sequence", 8], ["Slot", 8], ["Query root", 32], ["Key upload root", 32], ["Output root", 32],
        ["Answer root", 32], ["Fee", 8], ["Ed25519 signature", 64], ["ML-DSA-44 public key", 1312], ["ML-DSA-44 signature", 2420]);
      break;
    default: return [];
  }
  if (offset !== bytes.length) throw Error("Unexpected trailing bytes in lab object.");
  return out;
}
