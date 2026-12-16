import { keccak_256 } from "@noble/hashes/sha3.js";
import { concatBytes, packFields, textBytes, u32le } from "./encoding";

/** Matches pool5_joinsplit_memo_hash. Opcode 98 binds the same ordered
 * frames as opcode 103, using its own spend binding and output slots. */
export function pool5JoinSplitMemoHash(memos: readonly Uint8Array[]): Uint8Array {
  if (!memos.length) return new Uint8Array(32);
  return keccak_256(concatBytes(textBytes("DRGJS5/MEMO/v1"), u32le(memos.length), packFields(memos)));
}

/** Public framing only, as in pool5_discovery::v3_envelope. Only the vault
 * can authenticate the encrypted pair and check inclusion after append. */
export function checkSwapMemos(memos: readonly Uint8Array[]): void {
  if (memos.length !== 2) throw new Error("Expected two sealed swap outputs.");
  for (const [slot, memo] of memos.entries()) {
    const header = concatBytes(textBytes("DRGJSM03"), Uint8Array.of(0, slot), textBytes("DRGDISC2"));
    if (memo.length !== 2136 || !header.every((byte, i) => memo[i] === byte) ||
        new DataView(memo.buffer, memo.byteOffset).getUint32(memo.length - 516, true) !== 512) {
      throw new Error("Invalid sealed swap output.");
    }
  }
}
