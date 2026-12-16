// Local checks over the lab's returned public values. No RPCs, signing keys or private witnesses.
import { ed25519 } from "@noble/curves/ed25519.js";
import { sha256 } from "@noble/hashes/sha2.js";
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, hexToBytes, textBytes, u64le } from "./encoding";
import type { JsonObject } from "./api";

function hex(value: unknown, width: number): Uint8Array {
  if (typeof value !== "string") throw new Error("Missing encoded field.");
  return hexToBytes(value, width);
}

function natural(value: unknown): number {
  if (typeof value !== "number" || !Number.isSafeInteger(value) || value < 0) throw new Error("Expected a non-negative integer.");
  return value;
}

// tab_escrow::claim and dregg_tab::payword_input for the lab's first cumulative claim.
export function checkPayWord(tab: JsonObject, instruction: Uint8Array) {
  if (instruction.length !== 37 || instruction[0] !== 27) throw new Error("Expected CLAIM_PQ_TAB_TICKS.");
  const ticks = new DataView(instruction.buffer, instruction.byteOffset, instruction.length).getUint32(1, true);
  if (ticks < 1 || ticks > 8) throw new Error("Tick outside the eight-tick lab tab.");
  const tag = concatBytes(textBytes("DTABPW01"), hex(tab.payword_id_hex, 32), hex(tab.chain_id_hex, 32));
  let link: Uint8Array = instruction.subarray(5);
  for (let i = 0; i < ticks; i++) link = keccak_256(concatBytes(tag, link));
  const root = bytesToHex(link);
  const chainMatches = root === bytesToHex(hex(tab.pay_root_hex, 32));
  // Native SOL fixture. Creator takes 10%, then treasury takes 15% of the balance.
  const gross = ticks * 1_000, royalty = gross / 10, treasury = (gross - royalty) * 15 / 100;
  const worker = gross - royalty - treasury, refund = 8_000 - gross;
  const splitMatches = Object.entries({ ticks, max_ticks: 8, unit_price: 1_000, deposit: 8_000, gross, royalty, treasury, worker, refund })
    .every(([key, n]) => tab[key] === n);
  return { matches: chainMatches && splitMatches, chainMatches, splitMatches, root, ticks, worker, royalty, treasury, refund,
    scope: "Keccak chain against the reported tab root, plus the native SOL fixture terms. No on-chain settlement." };
}

// oblivious_naming::verify_non_existence_proof. Digest50 keys compare as little-endian integers.
export function checkGap(report: JsonObject, path: Uint8Array) {
  const depth = natural(report.depth), next = natural(report.next_free_idx);
  let index = natural(report.gap_slot_idx);
  if (depth !== 8 || path.length !== depth * 50 || next > 2 ** depth || index >= next) {
    return { matches: false, reason: "The slot or sibling count falls outside the reported lab directory." };
  }
  const lo = hex(report.gap_lo_hex, 50), hi = hex(report.gap_hi_hex, 50), key = hex(report.name_key_hex, 50);
  const ordered = (bytes: Uint8Array) => bytesToHex(bytes.slice().reverse());
  const inside = ordered(lo) < ordered(key) && ordered(key) < ordered(hi);
  const hash = (D: number, a: Uint8Array, b: Uint8Array) => turboshake256(concatBytes(a, b), { D, dkLen: 50 });
  let node = hash(0x1a, lo, hi);
  for (let i = 0; i < depth; i++) {
    const sibling = path.subarray(i * 50, i * 50 + 50);
    node = index & 1 ? hash(0x1b, sibling, node) : hash(0x1b, node, sibling);
    index >>= 1;
  }
  const root = bytesToHex(node), rootMatches = root === bytesToHex(hex(report.gap_root_hex, 50));
  return { matches: inside && rootMatches, inside, rootMatches, root, depth, trust: "Gap root supplied by this daemon" };
}

// cuckoo_module_ble::{CuckooBleCiphertext::body_digest, compute_da_root}. This binds
// ciphertext to the receipt header and the 48-byte DA half of the anchor only.
export function checkCiphertext(anchor: Uint8Array, receipt: Uint8Array, ciphertext: Uint8Array) {
  if (anchor.length !== 96 || receipt.length < 32 || !ciphertext.length) throw new Error("Incomplete BLE evidence.");
  const framed = (tag: string, ...parts: Uint8Array[]) => turboshake256(concatBytes(
    textBytes("DRGBLE1/DA_" + tag + "/v1"), ...parts.flatMap(p => [u64le(p.length), p]),
  ), { D: 31, dkLen: 48 });
  let level = [];
  for (let i = 0; i < ciphertext.length; i += 256) {
    level.push(framed("LEAF", u64le(i / 256), ciphertext.subarray(i, i + 256)));
  }
  while (level.length > 1) {
    const parents = [];
    for (let i = 0; i < level.length; i += 2) parents.push(framed("NODE", level[i]!, level[i + 1] ?? level[i]!));
    level = parents;
  }
  const root = bytesToHex(framed("ROOT", u64le(ciphertext.length), level[0]!));
  const digest = bytesToHex(turboshake256(concatBytes(textBytes("DRGBLE1/CT_BODY/v1"), ciphertext), { D: 31, dkLen: 32 }));
  const rootMatches = root === bytesToHex(anchor.subarray(48));
  const digestMatches = digest === bytesToHex(receipt.subarray(0, 32));
  return { matches: rootMatches && digestMatches, rootMatches, digestMatches, root, digest,
    scope: "Ciphertext bindings only. The daemon checks the three LNP proofs." };
}

// ZeroRevealStatement::to_pub_io and derive_action_digest. This checks the
// public action binding independently of the MVH1 circuit proof.
export function checkAction(statement: Uint8Array, report: JsonObject) {
  if (statement.length !== 264) throw Error("Expected a 33-word naming statement.");
  const digest = bytesToHex(turboshake256(concatBytes(
    textBytes("DRGNAME/ACT/v1"), statement.subarray(184, 216), statement.subarray(88, 120),
    statement.subarray(152, 184), statement.subarray(216, 232),
  ), { D: 31, dkLen: 32 }));
  const words = new DataView(statement.buffer, statement.byteOffset, statement.length);
  const matches = (offset: number, key: string, size = 32) =>
    bytesToHex(statement.subarray(offset, offset + size)) === bytesToHex(hex(report[key], size));
  const keyMatches = matches(0, "name_key_hex", 50) && statement.subarray(50, 56).every(b => b === 0);
  const ownerMatches = matches(56, "owner_auth_root_hex") && matches(88, "owner_auth_root_hex");
  const termsMatch = matches(120, "directory_scope_hex") && matches(152, "fee_nullifier_hex")
    && words.getBigUint64(216, true) === BigInt(natural(report.lease_era)) && words.getBigUint64(224, true) === 0n;
  const digestMatches = matches(232, "action_digest_hex") && digest === bytesToHex(statement.subarray(232));
  return { matches: keyMatches && ownerMatches && termsMatch && digestMatches, keyMatches, ownerMatches, termsMatch, digestMatches, digest,
    scope: "Public registration inputs and action digest. The daemon checks the MVH1 proof. The directory root is finalized afterwards." };
}

// SignedStreamReceipt::to_bytes. An altered projection can be correctly
// signed. Arithmetic and the worker's second signature are separate checks.
export function checkProjection(wire: Uint8Array, query: string) {
  if (wire.length !== 4028) throw Error("Unknown signed stream receipt length.");
  const digest = sha256(concatBytes(textBytes("DRGCHN/SRCPT/v1"), wire.subarray(0, 232)));
  const message = concatBytes(textBytes("DRGCHN/SATTS/v1"), digest);
  const signed = ed25519.verify(wire.subarray(232, 296), message, wire.subarray(32, 64), { zip215: false });
  const queryMatches = query === bytesToHex(wire.subarray(96, 128));
  return { matches: signed && queryMatches, signed, queryMatches, digest: bytesToHex(digest),
    scope: "Ed25519 with the embedded key and the reported query root. The daemon checks ML-DSA-44 and arithmetic separately." };
}
