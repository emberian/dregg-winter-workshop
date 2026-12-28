// SPDX-License-Identifier: AGPL-3.0-or-later
// Deterministic PolytopeEscrow address, commitment, closed, and half-settlement derivations.
// Mirrors `panzk_zkvm::solana_squared::{evidence::PolytopeEscrow, polytope_margin::settlement::{Cover, half}}`
// and `dsig_solana_wire::ledger_run::home_of` bit-for-bit without adding bytes to `wallet.wasm`.
import { blake3 } from "@noble/hashes/blake3.js";
import { turboshake256 } from "@noble/hashes/sha3-addons.js";
import { concat, hex, unhex } from "./wire.ts";

const enc = new TextEncoder();
const ZERO32 = new Uint8Array(32);
const ZERO18 = new Uint8Array(18);
const TAG_PLAIN = 5n;

function u32le(n: number): Uint8Array {
  if (!Number.isInteger(n) || n < 0 || n > 0xffffffff) throw new Error("Invalid u32 length.");
  const b = new Uint8Array(4);
  new DataView(b.buffer).setUint32(0, n, true);
  return b;
}

function u64le(n: bigint): Uint8Array {
  if (n < 0n || n >= (1n << 64n)) throw new Error("Invalid u64 value.");
  const b = new Uint8Array(8);
  new DataView(b.buffer).setBigUint64(0, n, true);
  return b;
}

function bytes32(h: string, what: string): Uint8Array {
  if (!/^[0-9a-f]{64}$/i.test(h)) throw new Error(`Invalid 32-byte ${what}.`);
  return unhex(h.toLowerCase());
}

function wide50(root32: Uint8Array): Uint8Array {
  return concat([root32, ZERO18]);
}

/** `dsig_field::keccak::digest50_framed`: TurboSHAKE256(len_le64(label)||label||(len_le64(p)||p)*, D=0x1f, 50). */
export function digest50Framed(label: string, parts: readonly Uint8Array[]): Uint8Array {
  const lbl = enc.encode(label);
  const chunks: Uint8Array[] = [u64le(BigInt(lbl.length)), lbl];
  for (const p of parts) {
    chunks.push(u64le(BigInt(p.length)), p);
  }
  return turboshake256(concat(chunks), { D: 0x1f, dkLen: 50 });
}

/** `dsig_solana_wire::ledger_run::compress`: single-block TurboSHAKE256(a || b, D=0x1f, 32). */
export function compressStep(a: Uint8Array, b: Uint8Array): Uint8Array {
  if (a.length !== 32 || b.length !== 32) throw new Error("Step compression expects two 32-byte digests.");
  return turboshake256(concat([a, b]), { D: 0x1f, dkLen: 32 });
}

/** One step block of up to four little-endian words, including signed amounts modulo 2^64. */
export const stepWord = (...values: (bigint | number)[]) => {
  const b = new Uint8Array(32), view = new DataView(b.buffer);
  values.forEach((v, i) => view.setBigUint64(i * 8, BigInt(v), true));
  return b;
};
export const stepChain = (...xs: Uint8Array[]) => xs.reduce<Uint8Array>(compressStep, ZERO32);

/** closing::ProvenKey::bound_vk for a single proof shape. */
export function stepBoundKey(shape: Uint8Array, terms: Uint8Array, asset: bigint) {
  let vk = compressStep(compressStep(stepWord(23, asset), stepChain(shape)), terms);
  const tail = stepWord(19);
  for (let i = 0; i < 10; i++) vk = compressStep(vk, tail);
  return vk;
}

/** `dsig_solana_wire::ledger_run::home_of(vk, None, commitment, number)`. */
export function stepHomeOf(vk: Uint8Array, commitment: Uint8Array, number = 0n): Uint8Array {
  const tagWord = concat([u64le(TAG_PLAIN), u64le(number), new Uint8Array(16)]);
  return stepChain(vk, ZERO32, commitment, tagWord);
}

export type PolytopeCoverPreimage = {
  owner: string;
  markets: readonly string[];
  posted: bigint;
  separableCollateral: bigint;
  bandsSets: bigint | null;
  /** Either the 32-byte `certDigest` hex (from `/markets`) or raw `certHex` bytes (from `/markets/quote`). */
  certDigest?: string | undefined;
  certHex?: string | undefined;
  positionHex: string;
};

/** Exact `Cover::bytes` serialization matching `polytope_margin::settlement::Cover::bytes`. */
export function coverPreimageBytes(c: PolytopeCoverPreimage): Uint8Array {
  const certDigest = c.certDigest
    ? bytes32(c.certDigest, "certificate digest")
    : c.certHex !== undefined
      ? blake3(unhex(c.certHex))
      : (() => { throw new Error("Missing polytope certificate digest."); })();
  const parts: Uint8Array[] = [
    bytes32(c.owner, "cover owner"),
    u32le(c.markets.length),
    ...c.markets.map(m => bytes32(m, "market address")),
    u64le(c.posted),
    u64le(c.separableCollateral),
    new Uint8Array([c.bandsSets !== null ? 1 : 0]),
    ...(c.bandsSets !== null ? [u64le(c.bandsSets)] : []),
    certDigest,
    bytes32(c.positionHex, "position commitment"),
  ];
  return concat(parts);
}

/** Derive `PolytopeEscrow` `{ cover, vk, commitment, address }` (all 32-byte lowercase hex). */
export function polytopeEscrow(c: PolytopeCoverPreimage): {
  cover: string;
  vk: string;
  commitment: string;
  address: string;
} {
  const coverBytes = blake3(coverPreimageBytes(c), { context: enc.encode("solana-squared polytope cover v1") });
  const vkBytes = digest50Framed("solana-squared.vk.polytope-escrow/v1", []).slice(0, 32);
  const commitmentBytes = digest50Framed("solana-squared.polytope-escrow/v1", [
    wide50(coverBytes),
    u64le(c.posted),
  ]).slice(0, 32);
  const addressBytes = stepHomeOf(vkBytes, commitmentBytes, 0n);
  return {
    cover: hex(coverBytes),
    vk: hex(vkBytes),
    commitment: hex(commitmentBytes),
    address: hex(addressBytes),
  };
}

/** `PolytopeEscrow::closed(paid, extra)`: commitment & account-only transaction salt when escrow closes. */
export function polytopeClosedCommitment(
  escrowCommitmentHex: string,
  liabilityOwed: bigint,
  excessCollateralRefund: bigint,
  extraLamportsReturned: bigint,
): string {
  const com = bytes32(escrowCommitmentHex, "escrow commitment");
  return hex(digest50Framed("solana-squared.polytope-closed/v1", [
    wide50(com),
    u64le(liabilityOwed),
    u64le(excessCollateralRefund),
    u64le(extraLamportsReturned),
  ]).slice(0, 32));
}

/** `polytope_margin::settlement::half(escrow, paid, first)`: commitment & salt after unilateral first share payout. */
export function polytopeHalfCommitment(
  escrowCommitmentHex: string,
  liabilityOwed: bigint,
  excessCollateralRefund: bigint,
  side: "claim" | "refund",
): string {
  const com = bytes32(escrowCommitmentHex, "escrow commitment");
  return hex(digest50Framed("solana-squared.polytope-half/v1", [
    wide50(com),
    u64le(liabilityOwed),
    u64le(excessCollateralRefund),
    new Uint8Array([side === "claim" ? 0 : 1]),
  ]).slice(0, 32));
}
