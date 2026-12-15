import { keccak_256 } from "@noble/hashes/sha3.js";
import { bytesToHex, concatBytes, textBytes } from "./encoding";
import type { SolanaOrder, VaultWasm } from "./vault";

/** Decode just the retained order. A solver event is neither required nor
 * accepted here. evmTargetFill checks the two scopes and the order nonce. */
export function decodeSolanaOrder(bytes: Uint8Array): {order: SolanaOrder; terms: Uint8Array} {
  if (bytes.length !== 596) throw new Error("Malformed Solana order.");
  const order = {
    program: bytes.slice(0, 32), genesis: bytes.slice(32, 64), originPool: bytes.slice(64, 96),
    chainId: new DataView(bytes.buffer, bytes.byteOffset).getBigUint64(96),
    vault: bytes.slice(104, 124), targetPool: bytes.slice(124, 156),
    spineScope: bytes.slice(156, 188), salt: bytes.slice(188, 220),
  };
  return {order, terms: bytes.slice(220)};
}

/** Convert the origin SDK's recovered opening to a browser prover input.
 * The caller supplies the independently retained order and an opening from
 * an authenticated reservation. Membership alone cannot establish publication,
 * the winner of an order or finality on either chain.
 *
 * Wire format: root, uint128 amount, uint32 index (both big endian), then
 * three 32-byte siblings per level, left to right, starting at the leaf.
 */
export async function recoverSolanaOpening(vault: Pick<VaultWasm, "evmTargetFill">,
  order: SolanaOrder, terms: Uint8Array, ownerRoot: Uint8Array, opening: Uint8Array) {
  const depth = 16;
  if (opening.length !== 52 + depth * 96) throw new Error("Malformed destination opening.");
  const root = opening.slice(0, 32);
  const amount = BigInt("0x" + bytesToHex(opening.subarray(32, 48)));
  const index = new DataView(opening.buffer, opening.byteOffset).getUint32(48);
  // The shared WASM derivation also constructs calldata and requires a
  // nonzero payout key. That field is independent of the note and discarded.
  const {asset, note, commitment} = await vault.evmTargetFill(terms, order, amount, order.program);
  if (bytesToHex(note.ownerRoot) !== bytesToHex(ownerRoot)) throw new Error("Wrong recipient.");
  const path = new Uint8Array(depth * 97);
  const tag = textBytes("DRGQN5K");
  let node = commitment;
  for (let i = 0; i < depth; ++i) {
    const pos = (index >>> (2 * i)) & 3;
    const siblings = opening.subarray(52 + 96 * i, 52 + 96 * (i + 1));
    path[97 * i] = pos;
    path.set(siblings, 97 * i + 1);
    node = keccak_256(concatBytes(tag, siblings.subarray(0, 32 * pos), node, siblings.subarray(32 * pos)));
  }
  if (bytesToHex(node) !== bytesToHex(root)) throw new Error("Note does not open under the recovered root.");
  return {asset, poolScope: terms.slice(32, 64), root, input: {note, index, path}};
}
