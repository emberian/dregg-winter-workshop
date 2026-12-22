// SPDX-License-Identifier: AGPL-3.0-or-later
// SolanaSquared's encodings as a wallet needs them, byte for byte those of the Rust receiver:
// panzk-zkvm `solana_squared` (LegStatement::digest, handover_tx, pq_wallet), dsig-solana-wire
// `bridge_vault::Header` and `pqtr-sched` releases. tests/solana_squared_wallet_ext.rs in panzk-zkvm
// checks this module's output (vectors.txt) with the receiver's own code.
import { keccak_256 } from "@noble/hashes/sha3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { bytesToHex, concatBytes, utf8ToBytes } from "@noble/hashes/utils.js";

export const DIGEST_BYTES = 50;
export const ZODA_BYTES = 144;
export const HEADER_BYTES = 372;
/** The FIPS 204 context string of every wallet signature (Lean `walletCtx`). */
export const WALLET_CTX = utf8ToBytes("dregg/pq-wallet/v1");

const U64 = 1n << 64n;
function le64(v: bigint, what: string, signed = false): Uint8Array {
  if (typeof v !== "bigint" || v < (signed ? -(U64 >> 1n) : 0n) || v >= (signed ? U64 >> 1n : U64))
    throw new TypeError(what + " is not " + (signed ? "an i64" : "a u64"));
  const out = new Uint8Array(8);
  new DataView(out.buffer).setBigUint64(0, BigInt.asUintN(64, v), true);
  return out;
}
export function bytes(v: Uint8Array, length: number, what: string): Uint8Array {
  if (!(v instanceof Uint8Array) || v.length !== length) throw new TypeError(what + " is not " + length + " bytes");
  return v;
}

/** `digest50`: TurboSHAKE256 of the length-framed label and parts, domain 0x1F, 50 bytes. */
export function digest50(label: string, ...parts: Uint8Array[]): Uint8Array {
  const framed = [utf8ToBytes(label), ...parts].flatMap(p => [le64(BigInt(p.length), "length"), p]);
  return turboshake256(concatBytes(...framed), { D: 0x1f, dkLen: DIGEST_BYTES });
}

export type Delta = { asset: bigint; delta: bigint };
/** What a leg's authority signs (Rust `LegStatement`). */
export type LegStatement = {
  tx: Uint8Array; key: Uint8Array; nonce: bigint; slot: bigint; before: Uint8Array; after: Uint8Array; deltas: readonly Delta[];
};
export function legDigest(s: LegStatement): Uint8Array {
  return digest50("solana-squared.leg/v1", bytes(s.tx, 50, "tx"), bytes(s.key, 50, "key"), le64(s.nonce, "nonce"), le64(s.slot, "slot"),
    bytes(s.before, 50, "before"), bytes(s.after, 50, "after"),
    concatBytes(...s.deltas.flatMap(d => [le64(d.asset, "asset"), le64(d.delta, "delta", true)])));
}

/** An account's move to the key `next`, which its present quorum signs (Rust `handover_tx`). */
export type Handover = { chain: Uint8Array; key: Uint8Array; nonce: bigint; next: Uint8Array };
export function handoverDigest(h: Handover): Uint8Array {
  return digest50("solana-squared.handover/v1", bytes(h.chain, 50, "chain"), bytes(h.key, 50, "key"), le64(h.nonce, "nonce"), bytes(h.next, 50, "next"));
}

/** The digest a device's ML-DSA-65 key goes by. */
export const deviceDigest = (publicKey: Uint8Array) => digest50("solana-squared.pq-device/v1", bytes(publicKey, 1952, "device key"));

// Guardians (`pqtr-sched`, Construction A): each commits a Keccak tree of per-event leaves and,
// for an event, releases the seed of its leaf. A guardian signs nothing and holds no share of a key.
export type Guardian = { member: number; chainId: bigint; epoch: bigint; count: number; root: Uint8Array };
export type Release = { member: number; seed: Uint8Array; keyHash: Uint8Array; index: number; siblings: readonly Uint8Array[] };

function le32(v: number, what: string): Uint8Array {
  if (!Number.isInteger(v) || v < 0 || v > 0xffffffff) throw new TypeError(what + " is not a u32");
  const out = new Uint8Array(4);
  new DataView(out.buffer).setUint32(0, v, true);
  return out;
}
const node = (a: Uint8Array, b: Uint8Array) => keccak_256(concatBytes(utf8ToBytes("pqtr/v1/node"), a, b));
const same = (a: Uint8Array, b: Uint8Array) => bytesToHex(a) === bytesToHex(b);

/** Whether `r` opens the leaf of `lane` in the guardian's committed schedule. */
export function releaseOpens(g: Guardian, lane: bigint, r: Release): boolean {
  bytes(g.root, 32, "root"); bytes(r.seed, 64, "seed"); bytes(r.keyHash, 32, "key hash");
  const tag = concatBytes(Uint8Array.of(0), utf8ToBytes("pqtr/v1/slot"), le64(g.chainId, "chain"), le64(g.epoch, "epoch"), le64(lane, "lane"), le32(0, "outcome"));
  let h = keccak_256(concatBytes(utf8ToBytes("pqtr/v2/slot-leaf"), le32(r.member, "member"), tag, keccak_256(r.seed), r.keyHash));
  if (r.member !== g.member || BigInt(r.index) !== lane || r.index >= g.count ||
      r.siblings.length !== (g.count > 1 ? 32 - Math.clz32(g.count - 1) : 0)) return false;
  let i = r.index, width = g.count;
  for (const other of r.siblings) {
    bytes(other, 32, "sibling");
    // A node past the end of its level pairs with itself.
    if ((i ^ 1) >= width && !same(other, h)) return false;
    h = i & 1 ? node(other, h) : node(h, other);
    i >>>= 1;
    width = Math.ceil(width / 2);
  }
  return same(h, g.root);
}

/** What L1 holds of a batch (Rust `bridge_vault::Header`), with its 144-byte ZODA commitment. */
export type BatchHeader = {
  instance: Uint8Array; epoch: bigint; seq: bigint; prevState: Uint8Array; postState: Uint8Array;
  zoda: Uint8Array; inbox: bigint; inboxChain: Uint8Array; exitsRoot: Uint8Array; exitsTotal: bigint;
};
export function parseHeader(b: Uint8Array): BatchHeader {
  bytes(b, HEADER_BYTES, "batch header");
  let at = 0;
  const take = (n: number) => b.slice(at, at += n);
  const u64 = () => new DataView(take(8).buffer).getBigUint64(0, true);
  return { instance: take(32), epoch: u64(), seq: u64(), prevState: take(50), postState: take(50), zoda: take(ZODA_BYTES),
    inbox: u64(), inboxChain: take(32), exitsRoot: take(32), exitsTotal: u64() };
}
export const headerDigest = (b: Uint8Array) => keccak_256(concatBytes(utf8ToBytes("SSQHEAD1"), bytes(b, HEADER_BYTES, "batch header")));
