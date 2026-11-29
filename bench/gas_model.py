#!/usr/bin/env python3
"""EVM gas of verifying a 1400-signature leanXMSS aggregate directly in a contract.

gas = calldata + sum over operations of (count x unit gas).

Counts are of one verification of a 1400-signature aggregate, measured:
  dsig:   `eth-h2h ops` (bench/eth-h2h, feature opcount)
  leanVM: bench/leanvm-verifier-opcount.patch on its verifier crate, via eth-h2h-ref
Unit gas is measured in a local EVM (`forge test -vv` in evm/), except where marked.
Everything the model leaves out (control flow, memory, proof decoding) would add gas, so each
total is a lower bound for that verifier as specified.
"""

# --- unit gas -------------------------------------------------------------------------------
EXT320_MUL = 17_667        # GF(2^320) x GF(2^320), evm/ measured
EXT128_MUL = 2_249         # GF(2^128) x GF(2^128), evm/ measured
BASE_MUL = 757             # GF(2^64) x GF(2^64), evm/ measured
TURBOSHAKE_NODE = 89_407   # one Keccak-p[1600,12] with packing, evm/ measured
KECCAK_F_BYTECODE = 2 * TURBOSHAKE_NODE  # 24 rounds: twice the 12-round figure (not separately measured)
MULFIELD = 10              # proposed opcode (leanPCS eip-draft-mulfield.md), GF(2^128) only
KECCAK256_BASE, KECCAK256_WORD = 30, 6
CALLDATA_NONZERO, CALLDATA_ZERO = 16, 4
FLOOR_PER_TOKEN = 10       # EIP-7623: a zero byte is 1 token, a nonzero byte 4
TX_GAS_CAP = 1 << 24       # EIP-7825


def keccak256_gas(calls, total_bytes):
    """KECCAK256 opcode over `calls` inputs totalling `total_bytes` (each rounded up to words)."""
    return calls * KECCAK256_BASE + KECCAK256_WORD * (total_bytes // 32 + calls)


def calldata(nonzero, zero):
    return nonzero * CALLDATA_NONZERO + zero * CALLDATA_ZERO, FLOOR_PER_TOKEN * (4 * nonzero + zero)


def show(name, parts):
    total = sum(g for _, g in parts)
    print(f"{name}")
    for label, g in parts:
        print(f"  {label:<58} {g:>18,}")
    print(f"  {'TOTAL':<58} {total:>18,}   = {total / TX_GAS_CAP:,.1f} x the per-transaction gas cap")
    return total


# --- dsig-agg, 1400 leanXMSS signatures -------------------------------------------------------
def dsig(label, ext_mul, ext_scalar, base_mul, perm12, proof_bytes, proof_nonzero):
    std, floor = calldata(proof_nonzero, proof_bytes - proof_nonzero)
    parts = [
        (f"calldata, {proof_bytes:,} proof bytes (floor price {floor:,})", std),
        (f"GF(2^320) multiplications, {ext_mul:,}", ext_mul * EXT320_MUL),
        (f"GF(2^320) x GF(2^64), {ext_scalar:,} (five base products each)", ext_scalar * 5 * BASE_MUL),
        (f"GF(2^64) multiplications, {base_mul:,}", base_mul * BASE_MUL),
        (f"TurboSHAKE256 permutations, {perm12:,}", perm12 * TURBOSHAKE_NODE),
    ]
    return show(f"dsig-agg, {label}", parts)


# --- leanVM, 1400 leanXMSS signatures ---------------------------------------------------------
def leanvm(label, mul128, transcript_perm):
    e_mul, e_table, e_square, e_k, k_mul = 79_860, 16_384, 3_020, 145_858, 18_029
    hash_calls, hash_bytes = 4_806 + 3_577, 377_536 + 298_880
    permutations_outside_hashes = 6_251 - 5_243
    proof_bytes = 208_486
    std, floor = calldata(proof_bytes, 0)  # all bytes priced as nonzero
    scalar = 2 * BASE_MUL if mul128 == EXT128_MUL else MULFIELD
    base = BASE_MUL if mul128 == EXT128_MUL else MULFIELD
    parts = [
        (f"calldata, {proof_bytes:,} proof bytes (floor price {floor:,})", std),
        (f"GF(2^128) multiplications and squarings, {e_mul + e_table + e_square:,}", (e_mul + e_table + e_square) * mul128),
        (f"GF(2^128) x GF(2^64), {e_k:,}", e_k * scalar),
        (f"GF(2^64) multiplications, {k_mul:,}", k_mul * base),
        (f"Keccak-256 hashes (opcode), {hash_calls:,} over {hash_bytes:,} bytes", keccak256_gas(hash_calls, hash_bytes)),
        (f"transcript Keccak-f permutations, {permutations_outside_hashes:,}", permutations_outside_hashes * transcript_perm),
    ]
    return show(f"leanVM, {label}", parts)


if __name__ == "__main__":
    dsig("128-bit QROM target, as specified, today's EVM", 7_176_067, 1_088, 2_400, 181_330, 1_472_516, 1_463_420)
    dsig("classical 128-bit target, as specified, today's EVM", 7_172_127, 1_088, 2_400, 176_012, 1_158_952, 1_151_049)
    leanvm("as specified, today's EVM", EXT128_MUL, KECCAK_F_BYTECODE)
    leanvm("as specified, with the proposed MULFIELD opcode", MULFIELD, KECCAK_F_BYTECODE)
    leanvm("MULFIELD and a transcript respecified over KECCAK256 (hypothetical)", MULFIELD, KECCAK256_BASE + 7 * KECCAK256_WORD)
