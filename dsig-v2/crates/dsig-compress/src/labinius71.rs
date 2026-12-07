//! 2-tier `LaBinius` (`R_243 = Z[X]/(X^162 + X^81 + 1)`) -> `Ring71` `OuterLab` hybrid spine
//! compressor (`labinius71.rs`).
//!
//! Replaces the `Ring71` bit-table commitment, degree-3 `ZeroCheck::Bool`, and `O(2^N)` parity
//! bridge of [`crate::wrap::SpineAkitaProver`] with a 2-tier inert-2 cyclotomic lattice hierarchy:
//!
//! 1. **Tier-0 (`R_243 = Z[X] / Phi_243(X)`, `Phi_243(X) = X^162 + X^81 + 1`)**:
//!    - Because `ord_243(2) = phi(243) = 162`, `Phi_243(X)` is irreducible over `F_2`, so
//!      `R_243 / 2 R_243 = GF(2^162)` and reduction mod 2 is a ring homomorphism on all of `R_243`.
//!      Any Module-SIS-extracted short integer matrix `W in R_243^{m_rows x n_col}` canonically
//!      defines the unique boolean table `b = (W mod 2)` with **zero `ZeroCheck::Bool`**.
//!    - Simultaneously, `q = p_0 * p_1 * p_2` for three 15-bit CRT primes `p_r == 1 (mod 486)`
//!      (`30133 * 26731 * 25759 ~ 2^44.24`), splitting `Phi_243(X)` into 162 linear slots via a
//!      4-layer radix-3 Stockham NTT over each 15-bit prime.
//!    - Each leaf packs `128 = 2^7` table bits into coefficients `0..128` (`128..162 == 0`), so
//!      hypercube dimensions `2^N = 128 * m_rows * n_col` stay exact powers of two and Tier-0 row
//!      commitments `t_i^{(r)} = F^{(r)} * W_i (mod p_r)` run with **additions only** (`0` leaf
//!      muls, `0` leaf NTTs).
//! 2. **`GF(2^320)` -> `GF(2^162)` Ring-Switching (`O(N)` Tensor Verifier)**:
//!    - Coprocessor claims are batched to one `T~(r) = v in GF(2^320)` via [`crate::batch`].
//!    - A `[DP24]` ring-switching reduction sends `128` partial evaluations `S_0..S_127 in GF(2^320)`
//!      (implicitly constraining `coeffs 128..162 == 0` mod 2 at `(r_col, r_row)` with zero extra
//!      constraints) and runs ONE `(N - 7)`-round degree-2 sumcheck over `GF(2^162)` whose final
//!      verifier weight is evaluated in **`O(N - 7)`** time via the tensor algebra
//!      `GF(2^162) (x)_{F_2} GF(2^320)`.
//! 3. **Tier-0 Row Folding & Tier-1 `Ring71 OuterLab` Weld (`O(m_rows + n_col)` Verifier)**:
//!    - The prover sends `m_rows` row evaluations `Y_i in GF(2^162)`, folds Tier-0 rows over `Z`
//!      with independent zero-mean weight-46 challenges `c_i in C_243` (`|C_243| = C(162, 46) ~ 2^135.60`,
//!      every distinct pair differs in support and is therefore invertible in `GF(2^162)`), and
//!      publishes `162` blinded signed integers `P' = <z, beta_hat> + 2 * m` (`689 B`).
//!    - **Row-fold nonce grinding budget (`2^-129.6` post-grinding):** the verifier accepts any
//!      `row_fold_nonce < CHAL71_MAX_TRIALS = 64` (6 bits of grinding), so the parity-binding step
//!      `sum_i (c_i mod 2) * Delta Y_i = 0` has single-draw error `1 / |C_243| = 2^-135.60` and
//!      post-64-trial soundness error `64 / |C_243| = 2^-129.60` (`>= 128`-bit `Standard128` budget
//!      with `1.6` bits of margin).
//!    - **One-time parity mask discipline:** [`prove_spine_labinius71`] and
//!      [`SpineLaBinius71Prover::open`] consume [`SpineLaBinius71CommitState`] by value so the
//!      commit-time `mask_raw` cannot be opened twice.
//!    - One `Ring71` `OuterLab` proof opens `root = B * (g_t || blinders || g_m)` and proves both
//!      the prime-by-prime CRT equations `F^{(r)} z - sum c_i t_i^{(r)} = p_r h^{(r)}` and the
//!      blinded parity inner product `<z, beta_hat> + 2 m = P'` **without wraparound modulo `p_61`
//!      or `q`** (merged into round 0's `JL_COPIES = 3` trace rings with independent random scalars
//!      at zero extra wire bytes).

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::clmul::clmul_u64;
use dsig_binfield::poly::eq_table as bin_eq_table;
#[cfg(test)]
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::AkitaCommitment;
use dsig_lattice_pcs::jl::{JL_COPIES, ProveError, TailError, ceil_sqrt, jl_proven_sq};
use dsig_lattice_pcs::outer_lab::{
    ExtraTrace, OuterLabCrs, OuterLabPlan, OuterLabProof, absorb_round0_commit, commit_round0,
    estimate_outer_lab_bytes, prove_after_round0_jl, prove_round0_jl, verify_after_round0_jl,
    verify_round0_jl,
};
use dsig_lattice_pcs::params::{BRIDGE_MASK_MAX, decomp_limbs_for_bits};
use dsig_lattice_pcs::ring71::{
    CHAL71_MAX_TRIALS, DEG71, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt,
    SecurityTier, add_mul_deg2_acc, ceil_log2_x8, centered_fp, digit_pow2, dot71, fp_from_signed,
    fp_from_small, mul_deg2_71, root_hermite_delta0_ring71, sample_deg2_71, sample_uniform71,
    sis_rank_ring71_for_tier,
};
use dsig_spine::{Bits, Claim, CoProver, CoVerifier, Layout};

use crate::batch::{BatchError, BatchProof, prove_batch, verify_batch};

/// Canonical 4-byte wire magic prefix for [`SpineLaBinius71Proof::to_bytes`].
pub const SPINE_LABINIUS71_MAGIC: [u8; 4] = *b"SLB1";

/// Transparent CRS seed expanded into the Tier-0 `R_243`, Tier-1 `Ring71` root, and `OuterLab` matrices.
pub const LABINIUS71_CRS_SEED: [u8; 32] = *b"dsig-compress/labinius71-crs/v1\0";

/// Cyclotomic conductor `3^5 = 243` and degree `phi(243) = 162`.
pub const R243_IDX: usize = 243;
pub const R243_DEG: usize = 162;
/// Table bits packed into coefficients `0..128` of each `R_243` leaf element (`128..162 == 0`).
pub const R243_LEAF_BITS: usize = 128;
pub const R243_LEAF_LOG2: usize = 7;

/// Three 15-bit CRT primes `p_r == 1 (mod 486)` with `p_r / 2 <= balanced_coverage(5, 3) = 15855`,
/// giving `q = 30133 * 26731 * 25759 = 20_748_486_259_781 ~ 2^44.238`.
pub const R243_NUM_PRIMES: usize = 3;
pub const R243_PRIMES: [u16; R243_NUM_PRIMES] = [30133, 26731, 25759];
/// Primitive 243rd roots of unity `omega_r` modulo each [`R243_PRIMES`].
const R243_W243: [u16; R243_NUM_PRIMES] = [23785, 24516, 10971];
/// Product `q = p_0 * p_1 * p_2`.
pub const R243_Q: u128 = 30133u128 * 26731u128 * 25759u128;
/// Conservative integer lower bound on `100 * log2(R243_Q)` (`44.2381... >= 44.23`).
const R243_LOG2_Q_X100: u128 = 4423;
/// Canonical-embedding geometry factor squared for `Phi_243`: `(3^(1/4))^2 = sqrt(3) < 1.7321`.
const PHI243_SIS_GEOMETRY_SQ: (u128, u128) = (17_321, 10_000);

/// Weight of every Tier-0 row-folding challenge `c_i in C_243`:
/// `23` coefficients `+1` and `23` coefficients `-1` alternating on sorted support positions, so
/// `|C_243| = C(162, 46) ~ 2^135.60`, every `c_i != c'_i` has distinct support hence
/// `(c_i - c'_i) mod 2 != 0` in `GF(2^162)`, and `c_i(1) = 0` (zero DC bias).
/// Accounting for `CHAL71_MAX_TRIALS = 64` (6 bits of grinding on `row_fold_nonce`), the
/// parity-binding soundness error is `64 / C(162, 46) ~ 2^-129.60` (`> 128`-bit `Standard128`).
pub const R243_CHAL_WEIGHT: usize = 46;
/// Signed bit-width of each of the `162` blinded parity integers `P'_k = P_k + 2 * m_k`.
pub const BLINDED_PARITY_BITS: usize = 34;

const HALF_P61: u128 = ((P - 1) / 2) as u128;
const GF162_TOP_MASK: u64 = (1u64 << 34) - 1;
const MIN_BIT_VARS: usize = 10;
const MAX_BIT_VARS: usize = 24;

const LABEL_PARAMS: &[u8] = b"dsig-compress/labinius71/params";
const LABEL_ROOT: &[u8] = b"dsig-compress/labinius71/root";
const LABEL_OPEN: &[u8] = b"dsig-compress/labinius71/open";
const LABEL_STATEMENT: &[u8] = b"dsig-compress/labinius71/statement";
const LABEL_RUN: &[u8] = b"dsig-compress/labinius71/run";
const LABEL_RS_S: &[u8] = b"dsig-compress/labinius71/rs-s";
const LABEL_RS_LAMBDA: &[u8] = b"dsig-compress/labinius71/rs-lambda";
const LABEL_RS_ROUND: &[u8] = b"dsig-compress/labinius71/rs-round";
const LABEL_RS_FINAL: &[u8] = b"dsig-compress/labinius71/rs-final";
const LABEL_ROW_EVALS: &[u8] = b"dsig-compress/labinius71/row-evals";
const LABEL_ROW_FOLD_NONCE: &[u8] = b"dsig-compress/labinius71/row-fold-nonce";
const LABEL_ROW_FOLD_CHAL: &[u8] = b"dsig-compress/labinius71/row-fold-chal";
const LABEL_PARITY: &[u8] = b"dsig-compress/labinius71/blinded-parity";

// Compile-time invariants on the three 15-bit CRT primes and 34-bit parity packing.
const _: () = {
    assert!(R243_PRIMES[0] == 30133 && R243_PRIMES[1] == 26731 && R243_PRIMES[2] == 25759);
    assert!((R243_PRIMES[0] as u64 - 1) % 486 == 0);
    assert!((R243_PRIMES[1] as u64 - 1) % 486 == 0);
    assert!((R243_PRIMES[2] as u64 - 1) % 486 == 0);
    assert!(R243_CHAL_WEIGHT % 2 == 0);
    assert!(((1i64 << 31) + 2 * BRIDGE_MASK_MAX) < (1i64 << (BLINDED_PARITY_BITS - 1)));
};

// ================================================================================================
// Section 1: Binary Cyclotomic Field `GF(2^162) = F_2[X] / (X^162 + X^81 + 1)`
// ================================================================================================

/// Canonical element of `GF(2^162) = F_2[X] / (X^162 + X^81 + 1) = R_243 / 2 R_243`.
///
/// Bit `k in 0..162` is `(self.0[k / 64] >> (k % 64)) & 1`; bits `34..64` of `self.0[2]` are zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Gf162(pub [u64; 3]);

impl Gf162 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);

    #[inline(always)]
    pub const fn from_raw_masked(w: [u64; 3]) -> Self {
        Self([w[0], w[1], w[2] & GF162_TOP_MASK])
    }

    #[inline(always)]
    pub const fn from_128_bits(lo: u64, hi: u64) -> Self {
        Self([lo, hi, 0])
    }

    #[inline(always)]
    pub const fn is_canonical(self) -> bool {
        (self.0[2] >> 34) == 0
    }

    #[inline(always)]
    pub const fn bit(self, k: usize) -> u64 {
        (self.0[k >> 6] >> (k & 63)) & 1
    }

    #[inline(always)]
    pub const fn add(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1], self.0[2] ^ rhs.0[2]])
    }

    /// Multiply by `X` modulo `X^162 + X^81 + 1` in 6 instructions.
    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        let [w0, w1, w2] = self.0;
        let top = (w2 >> 33) & 1;
        let mut r0 = w0 << 1;
        let mut r1 = (w1 << 1) | (w0 >> 63);
        let r2 = ((w2 << 1) | (w1 >> 63)) & GF162_TOP_MASK;
        if top != 0 {
            r0 ^= 1;
            r1 ^= 1u64 << 17; // bit 81 = 64 + 17
        }
        Self([r0, r1, r2])
    }

    /// Karatsuba-3 multiplication over `GF(2)[X]` reduced modulo `X^162 + X^81 + 1` in one pass.
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;

        let d0 = clmul_u64(a0, b0);
        let d1 = clmul_u64(a1, b1);
        let d2 = clmul_u64(a2, b2);
        let k01 = clmul_u64(a0 ^ a1, b0 ^ b1) ^ d0 ^ d1;
        let k02 = clmul_u64(a0 ^ a2, b0 ^ b2) ^ d0 ^ d2;
        let k12 = clmul_u64(a1 ^ a2, b1 ^ b2) ^ d1 ^ d2;

        // 323-bit unreduced product `c[0..6]` (degree <= 322).
        let c0 = d0 as u64;
        let c1 = ((d0 >> 64) as u64) ^ (k01 as u64);
        let c2 = ((k01 >> 64) as u64) ^ (d1 as u64) ^ (k02 as u64);
        let c3 = ((d1 >> 64) as u64) ^ ((k02 >> 64) as u64) ^ (k12 as u64);
        let c4 = ((k12 >> 64) as u64) ^ (d2 as u64);
        let c5 = (d2 >> 64) as u64;

        // Step 1: fold bits `243..323` (`80` bits) onto bits `0..80` using `X^243 == 1`.
        // Bit 243 = 3 * 64 + 51.
        let hi0 = (c3 >> 51) | (c4 << 13);
        let hi1 = (c4 >> 51) | (c5 << 13); // bits 0..16 nonzero

        let h0 = c0 ^ hi0;
        let h1 = c1 ^ hi1;
        let h2 = c2;
        let h3 = c3 & ((1u64 << 51) - 1);

        // Step 2: fold bits `162..243` (`81` bits) onto BOTH `0..81` and `81..162` (`X^162 = X^81 + 1`).
        // Bit 162 = 2 * 64 + 34.
        let m0 = (h2 >> 34) | (h3 << 30);
        let m1 = h3 >> 34; // bits 0..17 nonzero (`51 - 34 = 17`, so `m` has `64 + 17 = 81` bits)

        // Add `m` at offset 0 and `m << 81` (`81 = 64 + 17`):
        // `m << 81` puts low `47` bits of `m0` into `w1[17..64]` and high `17` bits of `m0` + `m1[0..17]` into `w2[0..34]`.
        let r0 = h0 ^ m0;
        let r1 = h1 ^ m1 ^ (m0 << 17);
        let r2 = (h2 & GF162_TOP_MASK) ^ ((m0 >> 47) | (m1 << 17));
        debug_assert!((r2 >> 34) == 0);
        Self([r0, r1, r2])
    }

    #[inline]
    pub fn square(self) -> Self {
        self.mul(self)
    }

    pub fn from_coeffs_mod2(coeffs: &[i64; R243_DEG]) -> Self {
        let mut w = [0u64; 3];
        for (k, &v) in coeffs.iter().enumerate() {
            if (v & 1) != 0 {
                w[k >> 6] |= 1u64 << (k & 63);
            }
        }
        Self(w)
    }
}

fn gf162_eq_table(r: &[Gf162]) -> Vec<Gf162> {
    let mut out = vec![Gf162::ZERO; 1usize << r.len()];
    out[0] = Gf162::ONE;
    let mut len = 1usize;
    for &ri in r {
        for j in 0..len {
            let cur = out[j];
            let hi = cur.mul(ri);
            out[j + len] = hi;
            out[j] = cur.add(hi);
        }
        len <<= 1;
    }
    out
}

fn challenge_gf162(t: &mut BinTranscript) -> Gf162 {
    let w0 = t.next_u64();
    let w1 = t.next_u64();
    let w2 = t.next_u64() & GF162_TOP_MASK;
    Gf162([w0, w1, w2])
}

/// Bit-pack `elems` tightly at 162 bits per element (`ceil(162 * len / 8)` bytes).
fn pack_gf162_slice(elems: &[Gf162]) -> Vec<u8> {
    let total_bytes = (elems.len() * R243_DEG).div_ceil(8);
    let mut out = Vec::with_capacity(total_bytes);
    let mut acc = 0u128;
    let mut have = 0usize;
    let mut push_bits = |val: u64, bits: usize| {
        acc |= (val as u128) << have;
        have += bits;
        while have >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            have -= 8;
        }
    };
    for &e in elems {
        debug_assert!(e.is_canonical());
        push_bits(e.0[0], 64);
        push_bits(e.0[1], 64);
        push_bits(e.0[2], 34);
    }
    if have > 0 {
        out.push(acc as u8);
    }
    debug_assert_eq!(out.len(), total_bytes);
    out
}

/// Unpack exactly `count` canonical `Gf162` elements; rejects wrong length or nonzero pad bits.
fn unpack_gf162_slice(count: usize, bytes: &[u8]) -> Option<Vec<Gf162>> {
    if bytes.len() != (count * R243_DEG).div_ceil(8) {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut acc = 0u128;
    let mut have = 0usize;
    let mut src = bytes.iter();
    let take_bits = |acc: &mut u128, have: &mut usize, src: &mut core::slice::Iter<'_, u8>, bits: usize| -> Option<u64> {
        while *have < bits {
            *acc |= (*src.next()? as u128) << *have;
            *have += 8;
        }
        let mask = if bits == 64 { u128::from(u64::MAX) } else { (1u128 << bits) - 1 };
        let v = (*acc & mask) as u64;
        *acc >>= bits;
        *have -= bits;
        Some(v)
    };
    for _ in 0..count {
        let w0 = take_bits(&mut acc, &mut have, &mut src, 64)?;
        let w1 = take_bits(&mut acc, &mut have, &mut src, 64)?;
        let w2 = take_bits(&mut acc, &mut have, &mut src, 34)?;
        out.push(Gf162([w0, w1, w2]));
    }
    (acc == 0 && src.next().is_none()).then_some(out)
}

/// Pack signed integers in `[-2^(BLINDED_PARITY_BITS-1), 2^(BLINDED_PARITY_BITS-1))` tightly.
fn pack_blinded_parity(vals: &[i64; R243_DEG]) -> Vec<u8> {
    let bits = BLINDED_PARITY_BITS;
    let mask = (1u64 << bits) - 1;
    let mut out = Vec::with_capacity((R243_DEG * bits).div_ceil(8));
    let (mut acc, mut have) = (0u128, 0usize);
    for &v in vals {
        debug_assert!((-(1i64 << (bits - 1))..(1i64 << (bits - 1))).contains(&v));
        acc |= ((v as u64 & mask) as u128) << have;
        have += bits;
        while have >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            have -= 8;
        }
    }
    if have > 0 {
        out.push(acc as u8);
    }
    out
}

fn unpack_blinded_parity(bytes: &[u8]) -> Option<[i64; R243_DEG]> {
    let bits = BLINDED_PARITY_BITS;
    if bytes.len() != (R243_DEG * bits).div_ceil(8) {
        return None;
    }
    let mask = (1u128 << bits) - 1;
    let shift = 64 - bits;
    let mut out = [0i64; R243_DEG];
    let (mut acc, mut have) = (0u128, 0usize);
    let mut src = bytes.iter();
    for slot in &mut out {
        while have < bits {
            acc |= (*src.next()? as u128) << have;
            have += 8;
        }
        let raw = (acc & mask) as u64;
        *slot = ((raw << shift) as i64) >> shift;
        acc >>= bits;
        have -= bits;
    }
    (acc == 0 && src.next().is_none()).then_some(out)
}

// ================================================================================================
// Section 2: 162-Slot Radix-3 Stockham NTT Over 15-Bit CRT Primes `p_r == 1 (mod 486)`
// ================================================================================================

struct PrimeNttTable {
    p: u32,
    z3: u32,
    z3_2: u32,
    inv_dz3: u32,
    w_pow: [u32; 81],
    w2_pow: [u32; 81],
    w_inv_pow: [u32; 81],
    w2_inv_pow: [u32; 81],
    w81_pow: [u32; 81],
    w81_inv_pow: [u32; 81],
}

fn mod_pow_u32(mut base: u32, mut exp: u32, p: u32) -> u32 {
    let mut acc = 1u64;
    let p64 = p as u64;
    let mut b = (base as u64) % p64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = (acc * b) % p64;
        }
        b = (b * b) % p64;
        exp >>= 1;
    }
    base = acc as u32;
    base
}

fn build_prime_ntt_table(p_u16: u16, w243_u16: u16) -> PrimeNttTable {
    let p = p_u16 as u32;
    let w = w243_u16 as u32;
    let z3 = mod_pow_u32(w, 81, p);
    let z3_2 = ((z3 as u64 * z3 as u64) % p as u64) as u32;
    let dz3 = (z3 + p - z3_2) % p;
    let inv_dz3 = mod_pow_u32(dz3, p - 2, p);
    let inv81 = mod_pow_u32(81, p - 2, p);

    let w2 = ((w as u64 * w as u64) % p as u64) as u32;
    let w_inv = mod_pow_u32(w, 242, p);
    let w2_inv = ((w_inv as u64 * w_inv as u64) % p as u64) as u32;
    let w81 = mod_pow_u32(w, 3, p);
    let w81_inv = mod_pow_u32(w, 240, p);

    let mut w_pow = [0u32; 81];
    let mut w2_pow = [0u32; 81];
    let mut w_inv_pow = [0u32; 81];
    let mut w2_inv_pow = [0u32; 81];
    let mut w81_pow = [0u32; 81];
    let mut w81_inv_pow = [0u32; 81];

    let (mut cur_w, mut cur_w2) = (1u64, 1u64);
    let (mut cur_wi, mut cur_w2i) = (inv81 as u64, inv81 as u64);
    let (mut cur_81, mut cur_81i) = (1u64, 1u64);
    let p64 = p as u64;
    for k in 0..81 {
        w_pow[k] = cur_w as u32;
        w2_pow[k] = cur_w2 as u32;
        w_inv_pow[k] = cur_wi as u32;
        w2_inv_pow[k] = cur_w2i as u32;
        w81_pow[k] = cur_81 as u32;
        w81_inv_pow[k] = cur_81i as u32;
        cur_w = (cur_w * w as u64) % p64;
        cur_w2 = (cur_w2 * w2 as u64) % p64;
        cur_wi = (cur_wi * w_inv as u64) % p64;
        cur_w2i = (cur_w2i * w2_inv as u64) % p64;
        cur_81 = (cur_81 * w81 as u64) % p64;
        cur_81i = (cur_81i * w81_inv as u64) % p64;
    }

    PrimeNttTable { p, z3, z3_2, inv_dz3, w_pow, w2_pow, w_inv_pow, w2_inv_pow, w81_pow, w81_inv_pow }
}

fn prime_ntt_tables() -> &'static [PrimeNttTable; R243_NUM_PRIMES] {
    static TABS: OnceLock<[PrimeNttTable; R243_NUM_PRIMES]> = OnceLock::new();
    TABS.get_or_init(|| core::array::from_fn(|r| build_prime_ntt_table(R243_PRIMES[r], R243_W243[r])))
}

/// 4-layer Stockham DIT radix-3 DFT of length 81 over `F_p`.
#[inline]
fn dft81_mod_p(input: &[u32; 81], wp: &[u32; 81], z3: u32, z3_2: u32, p: u32) -> [u32; 81] {
    let mut src = *input;
    let mut dst = [0u32; 81];
    let p64 = p as u64;
    let z3_64 = z3 as u64;
    let z3_2_64 = z3_2 as u64;
    let mut m = 1usize;
    for _ in 0..4 {
        let s = 81 / (3 * m);
        for k in 0..s {
            let base_out = k * (3 * m);
            let b0 = k * m;
            let b1 = (k + s) * m;
            let b2 = (k + 2 * s) * m;
            for j in 0..m {
                let x0 = src[b0 + j] as u64;
                let u1 = (src[b1 + j] as u64 * wp[(j * s) % 81] as u64) % p64;
                let u2 = (src[b2 + j] as u64 * wp[(2 * j * s) % 81] as u64) % p64;
                dst[base_out + j] = ((x0 + u1 + u2) % p64) as u32;
                dst[base_out + m + j] = ((x0 + z3_64 * u1 + z3_2_64 * u2) % p64) as u32;
                dst[base_out + 2 * m + j] = ((x0 + z3_2_64 * u1 + z3_64 * u2) % p64) as u32;
            }
        }
        core::mem::swap(&mut src, &mut dst);
        m *= 3;
    }
    src
}

/// Forward 162-slot radix-3 NTT of `a in Z_{p_r}[X] / Phi_243(X)`.
fn ntt162_forward(prime_idx: usize, a: &[u16; R243_DEG]) -> [u16; R243_DEG] {
    let tab = &prime_ntt_tables()[prime_idx];
    let p64 = tab.p as u64;
    let z3 = tab.z3 as u64;
    let z3_2 = tab.z3_2 as u64;
    let mut u = [0u32; 81];
    let mut v = [0u32; 81];
    for k in 0..81 {
        let lo = a[k] as u64;
        let hi = a[k + 81] as u64;
        u[k] = (((lo + z3 * hi) % p64) * tab.w_pow[k] as u64 % p64) as u32;
        v[k] = (((lo + z3_2 * hi) % p64) * tab.w2_pow[k] as u64 % p64) as u32;
    }
    let fu = dft81_mod_p(&u, &tab.w81_pow, tab.z3, tab.z3_2, tab.p);
    let fv = dft81_mod_p(&v, &tab.w81_pow, tab.z3, tab.z3_2, tab.p);
    let mut out = [0u16; R243_DEG];
    for k in 0..81 {
        out[k] = fu[k] as u16;
        out[k + 81] = fv[k] as u16;
    }
    out
}

/// Inverse 162-slot radix-3 NTT returning canonical residues in `[0, p_r)`.
fn ntt162_inverse(prime_idx: usize, y: &[u16; R243_DEG]) -> [u16; R243_DEG] {
    let tab = &prime_ntt_tables()[prime_idx];
    let p64 = tab.p as u64;
    let mut y0 = [0u32; 81];
    let mut y1 = [0u32; 81];
    for k in 0..81 {
        y0[k] = y[k] as u32;
        y1[k] = y[k + 81] as u32;
    }
    let u = dft81_mod_p(&y0, &tab.w81_inv_pow, tab.z3_2, tab.z3, tab.p);
    let v = dft81_mod_p(&y1, &tab.w81_inv_pow, tab.z3_2, tab.z3, tab.p);
    let z3 = tab.z3 as u64;
    let z3_2 = tab.z3_2 as u64;
    let inv_dz3 = tab.inv_dz3 as u64;
    let mut out = [0u16; R243_DEG];
    for k in 0..81 {
        let uk = (u[k] as u64 * tab.w_inv_pow[k] as u64) % p64;
        let vk = (v[k] as u64 * tab.w2_inv_pow[k] as u64) % p64;
        let hi = ((uk + p64 - vk) * inv_dz3) % p64;
        let lo = ((z3 * vk + p64 * p64 - z3_2 * uk) % p64 * inv_dz3) % p64;
        out[k] = lo as u16;
        out[k + 81] = hi as u16;
    }
    out
}

#[inline(always)]
fn center_mod_p(v: u16, p: u16) -> i16 {
    let half = p >> 1;
    if v <= half { v as i16 } else { (v as i32 - p as i32) as i16 }
}

#[inline(always)]
fn reduce_signed_mod_p(v: i32, p: u16) -> u16 {
    let pm = p as i32;
    let r = v % pm;
    (if r < 0 { r + pm } else { r }) as u16
}

// ================================================================================================
// Section 3: 512-Point Shoup NTT & `O(162)` Geometric Adjoint Over `Fp61`
// ================================================================================================

const NTT512_LEN: usize = 512;
const TWO_P: u64 = P << 1;

#[inline(always)]
const fn shoup_precomp(w: u64) -> u64 {
    (((w as u128) << 64) / (P as u128)) as u64
}

#[inline(always)]
const fn shoup_mul_lazy(x: u64, w: u64, w_shoup: u64) -> u64 {
    let q = ((x as u128 * w_shoup as u128) >> 64) as u64;
    x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(P))
}

#[inline(always)]
const fn shoup_mul_exact(x: u64, w: u64, w_shoup: u64) -> u64 {
    let r = shoup_mul_lazy(x, w, w_shoup);
    if r >= P { r - P } else { r }
}

#[inline(always)]
const fn canon_4p(mut x: u64) -> Fp {
    if x >= TWO_P {
        x -= TWO_P;
    }
    if x >= P {
        x -= P;
    }
    match Fp::from_canonical(x) {
        Some(v) => v,
        None => unreachable!(),
    }
}

struct Ntt512Tables {
    fwd_stages: Vec<Vec<u64>>,
    fwd_shoup: Vec<Vec<u64>>,
    inv_stages: Vec<Vec<u64>>,
    inv_shoup: Vec<Vec<u64>>,
    bitrev: [u16; NTT512_LEN],
    inv_n: u64,
    inv_n_shoup: u64,
}

fn ntt512_tables() -> &'static Ntt512Tables {
    static TAB: OnceLock<Ntt512Tables> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut fwd_stages = Vec::with_capacity(9);
        let mut fwd_shoup = Vec::with_capacity(9);
        let mut inv_stages = Vec::with_capacity(9);
        let mut inv_shoup = Vec::with_capacity(9);
        for s in 0..9 {
            let half = 1usize << s;
            let w = Fp::two_adic_generator(s + 1);
            let wi = w.inverse();
            let mut f = Vec::with_capacity(half);
            let mut fs = Vec::with_capacity(half);
            let mut iv = Vec::with_capacity(half);
            let mut ivs = Vec::with_capacity(half);
            let (mut cf, mut ci) = (Fp::ONE, Fp::ONE);
            for _ in 0..half {
                let fv = cf.value();
                let ivv = ci.value();
                f.push(fv);
                fs.push(shoup_precomp(fv));
                iv.push(ivv);
                ivs.push(shoup_precomp(ivv));
                cf *= w;
                ci *= wi;
            }
            fwd_stages.push(f);
            fwd_shoup.push(fs);
            inv_stages.push(iv);
            inv_shoup.push(ivs);
        }
        let mut bitrev = [0u16; NTT512_LEN];
        for (i, slot) in bitrev.iter_mut().enumerate() {
            *slot = (i.reverse_bits() >> (usize::BITS - 9)) as u16;
        }
        let inv_n = Fp::new(NTT512_LEN as u64).inverse().value();
        Ntt512Tables {
            fwd_stages,
            fwd_shoup,
            inv_stages,
            inv_shoup,
            bitrev,
            inv_n,
            inv_n_shoup: shoup_precomp(inv_n),
        }
    })
}

fn ntt512_lazy_u64(a: &mut [u64; NTT512_LEN], stages: &[Vec<u64>], shoup: &[Vec<u64>]) {
    for base in (0..NTT512_LEN).step_by(2) {
        let u = a[base];
        let v = a[base + 1];
        a[base] = u + v;
        a[base + 1] = u + TWO_P - v;
    }
    for s in 1..9 {
        let half = 1usize << s;
        let step = half << 1;
        let tw = &stages[s];
        let tw_sh = &shoup[s];
        for base in (0..NTT512_LEN).step_by(step) {
            let mut u0 = a[base];
            let mut v0 = a[base + half];
            if u0 >= TWO_P {
                u0 -= TWO_P;
            }
            if v0 >= TWO_P {
                v0 -= TWO_P;
            }
            a[base] = u0 + v0;
            a[base + half] = u0 + TWO_P - v0;
            for j in 1..half {
                let mut u = a[base + j];
                if u >= TWO_P {
                    u -= TWO_P;
                }
                let v = shoup_mul_lazy(a[base + j + half], tw[j], tw_sh[j]);
                a[base + j] = u + v;
                a[base + j + half] = u + TWO_P - v;
            }
        }
    }
}

/// Forward 512-point `Fp61` NTT of a degree `< 162` polynomial `a`.
fn fp_poly162_to_ntt512(a: &[Fp; R243_DEG]) -> [Fp; NTT512_LEN] {
    let tab = ntt512_tables();
    let mut raw = [0u64; NTT512_LEN];
    for i in 0..R243_DEG {
        raw[tab.bitrev[i] as usize] = a[i].value();
    }
    ntt512_lazy_u64(&mut raw, &tab.fwd_stages, &tab.fwd_shoup);
    raw.map(canon_4p)
}

/// Reduce a 512-point `Fp61` product accumulator (degree `<= 322`) modulo `Phi_243(X) = X^162 + X^81 + 1`.
fn fp_ntt512_reduce_phi243(acc: &[Fp; NTT512_LEN]) -> [Fp; R243_DEG] {
    let tab = ntt512_tables();
    let mut raw = [0u64; NTT512_LEN];
    for i in 0..NTT512_LEN {
        raw[tab.bitrev[i] as usize] = acc[i].value();
    }
    ntt512_lazy_u64(&mut raw, &tab.inv_stages, &tab.inv_shoup);
    let c: [Fp; NTT512_LEN] =
        raw.map(|x| Fp::from_canonical(shoup_mul_exact(x, tab.inv_n, tab.inv_n_shoup)).unwrap());
    let mut h = [Fp::ZERO; R243_IDX];
    h.copy_from_slice(&c[..R243_IDX]);
    for k in 0..(2 * R243_DEG - 1 - R243_IDX) {
        h[k] += c[R243_IDX + k];
    }
    let mut out = [Fp::ZERO; R243_DEG];
    for k in 0..81 {
        let top = h[k + 162];
        out[k] = h[k] - top;
        out[k + 81] = h[k + 81] - top;
    }
    out
}

/// Exact `O(162)` geometric adjoint of multiplication modulo `Phi_243(X) = X^162 + X^81 + 1`:
/// returns `v` such that `sum_{k < 162} theta^k * (a * x mod Phi_243)_k == sum_{m < 162} v_m * x_m`
/// for every `x in F_p^162`, using `323` Shoup multiplications (zero NTTs, zero `reduce122`).
#[inline]
fn transpose_mul_phi243_geom(theta: Fp, phi243_theta: Fp, a: &[Fp; R243_DEG]) -> [Fp; R243_DEG] {
    let th = theta.value();
    let th_sh = shoup_precomp(th);
    let ph = phi243_theta.value();
    let ph_sh = shoup_precomp(ph);

    let mut v0 = 0u64;
    for i in (0..R243_DEG).rev() {
        let s = shoup_mul_exact(v0, th, th_sh) + a[i].value();
        v0 = if s >= P { s - P } else { s };
    }
    let mut out = [Fp::ZERO; R243_DEG];
    out[0] = Fp::from_canonical(v0).unwrap();
    let mut prev = v0;
    for m in 0..81 {
        let tv = shoup_mul_exact(prev, th, th_sh);
        let pa = shoup_mul_exact(a[161 - m].value(), ph, ph_sh);
        let next = if tv >= pa { tv - pa } else { tv + P - pa };
        out[m + 1] = Fp::from_canonical(next).unwrap();
        prev = next;
    }
    for m in 81..161 {
        let tv = shoup_mul_exact(prev, th, th_sh);
        let a_hi = a[242 - m].value();
        let a_lo = a[161 - m].value();
        let diff = if a_hi >= a_lo { a_hi - a_lo } else { a_hi + P - a_lo };
        let pd = shoup_mul_exact(diff, ph, ph_sh);
        let s = tv + pd;
        let next = if s >= P { s - P } else { s };
        out[m + 1] = Fp::from_canonical(next).unwrap();
        prev = next;
    }
    out
}

// ================================================================================================
// Section 4: `GF(2^320)` -> `GF(2^162)` Ring-Switching With `O(N)` Tensor Verifier
// ================================================================================================

/// `[DP24]` ring-switching proof reducing `b~(r) = v in GF(2^320)` to a packed `GF(2^162)`
/// multilinear claim `w~(s_col, s_row) = final_val in GF(2^162)` while simultaneously proving
/// that coefficients `128..162` of every packed `w_{i, j}` vanish at `(r_col, r_row)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingSwitchProof {
    /// Partial evaluations `S_k = sum_{i, j} b(k, j, i) eq(r_hi, (j, i)) in GF(2^320)` for `k < 128`.
    pub s_evals: [BinExt; R243_LEAF_BITS],
    /// `(c0, c2)` messages of the `(bit_vars - 7)`-round degree-2 sumcheck over `GF(2^162)`.
    pub rounds: Vec<[Gf162; 2]>,
    /// Final claimed packed evaluation `w~(s_col, s_row) in GF(2^162)`.
    pub final_val: Gf162,
}

impl RingSwitchProof {
    pub fn byte_len_for(bit_vars: usize) -> usize {
        let hi_vars = bit_vars - R243_LEAF_LOG2;
        R243_LEAF_BITS * BIN_EXT_BYTES + ((2 * hi_vars + 1) * R243_DEG).div_ceil(8)
    }

    pub fn byte_len(&self) -> usize {
        R243_LEAF_BITS * BIN_EXT_BYTES + ((2 * self.rounds.len() + 1) * R243_DEG).div_ceil(8)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        for e in &self.s_evals {
            out.extend_from_slice(&e.to_bytes());
        }
        let mut gf = Vec::with_capacity(2 * self.rounds.len() + 1);
        for r in &self.rounds {
            gf.push(r[0]);
            gf.push(r[1]);
        }
        gf.push(self.final_val);
        out.extend_from_slice(&pack_gf162_slice(&gf));
        out
    }

    pub fn from_bytes(bit_vars: usize, bytes: &[u8]) -> Option<Self> {
        if bit_vars < R243_LEAF_LOG2 || bytes.len() != Self::byte_len_for(bit_vars) {
            return None;
        }
        let hi_vars = bit_vars - R243_LEAF_LOG2;
        let (s_bytes, gf_bytes) = bytes.split_at_checked(R243_LEAF_BITS * BIN_EXT_BYTES)?;
        let s_evals: [BinExt; R243_LEAF_BITS] = core::array::from_fn(|k| {
            BinExt::from_bytes(s_bytes[k * BIN_EXT_BYTES..(k + 1) * BIN_EXT_BYTES].try_into().unwrap())
        });
        let gf = unpack_gf162_slice(2 * hi_vars + 1, gf_bytes)?;
        let rounds = (0..hi_vars).map(|i| [gf[2 * i], gf[2 * i + 1]]).collect();
        let final_val = gf[2 * hi_vars];
        Some(Self { s_evals, rounds, final_val })
    }
}

/// Transpose a `128 x 320` bit matrix (`s_evals[0..128]`) into `320` elements `T_t in GF(2^162)`
/// where bit `k < 128` of `T_t` equals bit `t` of `s_evals[k]` (bits `128..162` are zero).
fn transpose_s_evals(s_evals: &[BinExt; R243_LEAF_BITS]) -> [Gf162; 320] {
    let mut out = [Gf162::ZERO; 320];
    for (k, se) in s_evals.iter().enumerate() {
        let dst_word = k >> 6; // 0 or 1
        let dst_bit = 1u64 << (k & 63);
        for limb in 0..5 {
            let mut w = se.0[limb].0;
            let base = limb << 6;
            while w != 0 {
                let b = w.trailing_zeros() as usize;
                w &= w - 1;
                out[base + b].0[dst_word] |= dst_bit;
            }
        }
    }
    out
}

/// Build 40 byte-indexed lookup tables (`40 x 256` `Gf162` entries = `240 KiB`) for evaluating
/// `L_lambda(e) = sum_{t < 320} lambda^t * bit_t(e)` in 40 XORs per `BinExt`.
fn build_lambda_byte_lut(lambda: Gf162) -> Vec<[Gf162; 256]> {
    let mut pows = [Gf162::ZERO; 320];
    let mut cur = Gf162::ONE;
    for p in &mut pows {
        *p = cur;
        cur = cur.mul(lambda);
    }
    let mut lut = vec![[Gf162::ZERO; 256]; 40];
    for b in 0..40 {
        let tbl = &mut lut[b];
        for m in 1usize..256 {
            let lsb = m.trailing_zeros() as usize;
            tbl[m] = tbl[m & (m - 1)].add(pows[8 * b + lsb]);
        }
    }
    lut
}

#[inline]
fn eval_lambda_lin(e: BinExt, lut: &[[Gf162; 256]]) -> Gf162 {
    let mut acc = Gf162::ZERO;
    for limb in 0..5 {
        let mut w = e.0[limb].0;
        let base = limb * 8;
        for bi in 0..8 {
            let entry = lut[base + bi][(w & 0xff) as usize];
            acc = acc.add(entry);
            w >>= 8;
        }
    }
    acc
}

/// Fast 64x64 bit matrix transpose (SWAR, 6 passes).
#[inline]
fn transpose_64x64(m: &mut [u64; 64]) {
    let mut step = 32usize;
    let mut mask = 0x0000_0000_FFFF_FFFFu64;
    while step > 0 {
        let mut j = 0usize;
        while j < 64 {
            for k in 0..step {
                let a = m[j + k];
                let b = m[j + k + step];
                let t = ((a >> step) ^ b) & mask;
                m[j + k + step] = b ^ t;
                m[j + k] = a ^ (t << step);
            }
            j += 2 * step;
        }
        step >>= 1;
        mask ^= mask << step;
    }
}

/// Multiply an element `p in GF(2^162) (x)_{F_2} GF(2^320)` (stored as `162` `BinExt`s) on the
/// left by `s_l in GF(2^162)` via SWAR bit-matrix transpose -> 320 `Gf162` muls -> transpose back.
fn tensor_mul_left_gf162(p: &[BinExt; R243_DEG], s_l: Gf162) -> [BinExt; R243_DEG] {
    // 1. Transpose `162 x 320` -> `320` elements of `Gf162`.
    let mut q = [Gf162::ZERO; 320];
    for limb in 0..5 {
        for rblk in 0..3 {
            let r_start = rblk * 64;
            let r_len = (R243_DEG - r_start).min(64);
            let mut tile = [0u64; 64];
            for r in 0..r_len {
                tile[r] = p[r_start + r].0[limb].0;
            }
            transpose_64x64(&mut tile);
            let c_start = limb * 64;
            for c in 0..64 {
                q[c_start + c].0[rblk] = tile[c];
            }
        }
    }
    // 2. Multiply all 320 columns by `s_l` in `GF(2^162)`.
    for qt in &mut q {
        *qt = qt.mul(s_l);
    }
    // 3. Transpose `320 x 162` back into `162` `BinExt`s.
    let mut out = [BinExt::ZERO; R243_DEG];
    for limb in 0..5 {
        let c_start = limb * 64;
        for rblk in 0..3 {
            let mut tile = [0u64; 64];
            for c in 0..64 {
                tile[c] = q[c_start + c].0[rblk];
            }
            transpose_64x64(&mut tile);
            let r_start = rblk * 64;
            let r_len = (R243_DEG - r_start).min(64);
            for r in 0..r_len {
                out[r_start + r].0[limb] = GF2_64(tile[r]);
            }
        }
    }
    out
}

/// Evaluate `A~(s) = sum_{idx < 2^d} eq_K(s, idx) * L_lambda(eq_E(r_hi, idx)) in GF(2^162)`
/// in **`O(d) = O(log N)`** time using the exact tensor algebra factorization:
/// `prod_{l < d} (1 (x) (1 + r_hi[l]) + s[l] (x) 1) in GF(2^162) (x)_{F_2} GF(2^320)`.
fn eval_ring_switch_weight_tensor(r_hi: &[BinExt], s: &[Gf162], lambda: Gf162) -> Gf162 {
    debug_assert_eq!(r_hi.len(), s.len());
    let mut p = [BinExt::ZERO; R243_DEG];
    p[0] = BinExt::ONE;
    for (&rl, &sl) in r_hi.iter().zip(s) {
        let one_plus_r = BinExt::ONE ^ rl;
        let term2 = tensor_mul_left_gf162(&p, sl);
        for a in 0..R243_DEG {
            p[a] = (p[a] * one_plus_r) ^ term2[a];
        }
    }
    let lut = build_lambda_byte_lut(lambda);
    // Horner evaluation of `sum_{a < 162} X^a * L_lambda(p[a])` in `GF(2^162)`.
    let mut acc = Gf162::ZERO;
    for a in (0..R243_DEG).rev() {
        acc = acc.mul_x().add(eval_lambda_lin(p[a], &lut));
    }
    acc
}

#[inline]
fn gf162_round_eval(claim: Gf162, [c0, c2]: [Gf162; 2], r: Gf162) -> Gf162 {
    c0.add(r.mul(claim.add(c2).add(c2.mul(r))))
}

fn prove_ring_switch_with_leaves(
    leaves_mod2: &[Gf162],
    r: &[BinExt],
    t: &mut BinTranscript,
) -> (RingSwitchProof, Vec<Gf162>) {
    let hi_vars = r.len() - R243_LEAF_LOG2;
    let n_leaves = 1usize << hi_vars;
    debug_assert_eq!(leaves_mod2.len(), n_leaves);

    let eq_hi = bin_eq_table(&r[R243_LEAF_LOG2..]);
    // Compute `S_k = sum_{idx} bit_k(leaves_mod2[idx]) * eq_hi[idx]` for `k < 128`.
    let s_evals: [BinExt; R243_LEAF_BITS] = par::fold_range(
        n_leaves,
        256,
        || [BinExt::ZERO; R243_LEAF_BITS],
        |mut acc, idx| {
            let e = eq_hi[idx];
            let mut lo = leaves_mod2[idx].0[0];
            while lo != 0 {
                let k = lo.trailing_zeros() as usize;
                lo &= lo - 1;
                acc[k] ^= e;
            }
            let mut hi = leaves_mod2[idx].0[1];
            while hi != 0 {
                let k = hi.trailing_zeros() as usize;
                hi &= hi - 1;
                acc[64 + k] ^= e;
            }
            acc
        },
        |mut a, b| {
            for k in 0..R243_LEAF_BITS {
                a[k] ^= b[k];
            }
            a
        },
    );

    t.absorb_ext(LABEL_RS_S, &s_evals);
    t.absorb(LABEL_RS_LAMBDA, &[]);
    let lambda = challenge_gf162(t);
    let lut = build_lambda_byte_lut(lambda);

    let mut w_tbl: Vec<Gf162> = leaves_mod2.to_vec();
    let mut a_tbl: Vec<Gf162> = par::map_range(n_leaves, 256, |idx| eval_lambda_lin(eq_hi[idx], &lut));

    let mut rounds = Vec::with_capacity(hi_vars);
    let mut s_point = Vec::with_capacity(hi_vars);
    for _ in 0..hi_vars {
        let half = w_tbl.len() / 2;
        let msg = par::fold_range(
            half,
            256,
            || [Gf162::ZERO; 2],
            |mut acc, j| {
                let w0 = w_tbl[2 * j];
                let w1 = w_tbl[2 * j + 1];
                let a0 = a_tbl[2 * j];
                let a1 = a_tbl[2 * j + 1];
                acc[0] = acc[0].add(w0.mul(a0));
                acc[1] = acc[1].add(w0.add(w1).mul(a0.add(a1)));
                acc
            },
            |x, y| [x[0].add(y[0]), x[1].add(y[1])],
        );
        t.absorb(LABEL_RS_ROUND, &pack_gf162_slice(&msg));
        let ch = challenge_gf162(t);
        rounds.push(msg);
        s_point.push(ch);

        let next_w: Vec<Gf162> = par::map_range(half, 256, |j| {
            let w0 = w_tbl[2 * j];
            w0.add(ch.mul(w0.add(w_tbl[2 * j + 1])))
        });
        let next_a: Vec<Gf162> = par::map_range(half, 256, |j| {
            let a0 = a_tbl[2 * j];
            a0.add(ch.mul(a0.add(a_tbl[2 * j + 1])))
        });
        w_tbl = next_w;
        a_tbl = next_a;
    }
    let final_val = w_tbl[0];
    t.absorb(LABEL_RS_FINAL, &pack_gf162_slice(&[final_val]));
    (RingSwitchProof { s_evals, rounds, final_val }, s_point)
}

fn verify_ring_switch(
    r: &[BinExt],
    v: BinExt,
    proof: &RingSwitchProof,
    t: &mut BinTranscript,
) -> Result<(Vec<Gf162>, Gf162), LaBinius71Error> {
    let hi_vars = r.len().checked_sub(R243_LEAF_LOG2).ok_or(LaBinius71Error::Shape)?;
    if proof.rounds.len() != hi_vars {
        return Err(LaBinius71Error::Shape);
    }
    let eq_lo = bin_eq_table(&r[..R243_LEAF_LOG2]);
    let low_sum = eq_lo.iter().zip(&proof.s_evals).fold(BinExt::ZERO, |acc, (&e, &s)| acc ^ (e * s));
    if low_sum != v {
        return Err(LaBinius71Error::RingSwitchLowCheck);
    }

    t.absorb_ext(LABEL_RS_S, &proof.s_evals);
    t.absorb(LABEL_RS_LAMBDA, &[]);
    let lambda = challenge_gf162(t);

    let t_elems = transpose_s_evals(&proof.s_evals);
    let mut claim = Gf162::ZERO;
    let mut pw = Gf162::ONE;
    for &te in &t_elems {
        claim = claim.add(pw.mul(te));
        pw = pw.mul(lambda);
    }

    let mut s_point = Vec::with_capacity(hi_vars);
    for &msg in &proof.rounds {
        t.absorb(LABEL_RS_ROUND, &pack_gf162_slice(&msg));
        let ch = challenge_gf162(t);
        claim = gf162_round_eval(claim, msg, ch);
        s_point.push(ch);
    }

    let a_at = eval_ring_switch_weight_tensor(&r[R243_LEAF_LOG2..], &s_point, lambda);
    if claim != proof.final_val.mul(a_at) {
        return Err(LaBinius71Error::RingSwitchFinalCheck);
    }
    t.absorb(LABEL_RS_FINAL, &pack_gf162_slice(&[proof.final_val]));
    Ok((s_point, proof.final_val))
}

// ================================================================================================
// Section 5: Parameters, Exact Module-SIS Sizing (`Phi_243` & `Ring71`), and CRS Setup
// ================================================================================================

/// Conservative integer Module-SIS rank over `R_243 / q R_243` achieving `tier`'s Core-SVP bound
/// (`Everyday80`: `delta_0 <= 1.0045`; `Standard128`: `delta_0 <= 1.003409`), including the
/// `Phi_243` canonical-embedding geometry factor `3^(1/4)`.
pub const fn sis_rank_ring243_for_tier(beta_sq: u128, min_rank: usize, tier: SecurityTier) -> usize {
    let geo_sq = match beta_sq.checked_mul(PHI243_SIS_GEOMETRY_SQ.0) {
        Some(v) => v.div_ceil(PHI243_SIS_GEOMETRY_SQ.1),
        None => u128::MAX,
    };
    let lb8 = ceil_log2_x8(if geo_sq < 1 { 1 } else { geo_sq });
    let num = lb8 * lb8 * 100 * 10_000_000;
    let den = 256 * 4 * R243_DEG as u128 * R243_LOG2_Q_X100 * tier.max_delta0_log2_x10m();
    let k = num.div_ceil(den) as usize;
    if k > min_rank { k } else { min_rank }
}

/// Exact floating-point root-Hermite factor `delta_0` for `R_243 / q R_243` at lift norm
/// `sqrt(beta_sq)` and Module-SIS rank `kappa`, including `3^(1/4)` canonical-embedding geometry.
pub fn root_hermite_delta0_ring243(beta_sq: u128, kappa: usize) -> f64 {
    let geo = 3.0f64.powf(0.25);
    let beta = (beta_sq as f64).sqrt() * geo;
    let lb = beta.max(1.0).log2();
    2.0f64.powf((lb * lb) / (4.0 * kappa as f64 * R243_DEG as f64 * (R243_Q as f64).log2()))
}

const fn exact_small_decomp_params(bits: u32, bound: u128) -> (usize, u128) {
    let d = decomp_limbs_for_bits(bits, bound);
    let half = 1u128 << (bits - 1);
    let low_sq = (d as u128 - 1) * half * half;
    let shift = 1u128 << (bits as usize * (d - 1));
    let rem_max = bound.div_ceil(shift);
    let top = if rem_max < half { rem_max } else { half };
    (d, low_sq + top * top)
}

const fn radix_sum_pow2(bits: u32, limbs: usize) -> Option<u128> {
    let mut s = 0u128;
    let mut d = 0usize;
    while d < limbs {
        let Some(p) = 1u128.checked_shl(bits * d as u32) else {
            return None;
        };
        let Some(ns) = s.checked_add(p) else {
            return None;
        };
        s = ns;
        d += 1;
    }
    Some(s)
}

/// Geometry and exact security bounds of the 2-tier `R_243` -> `Ring71 OuterLab` hybrid compressor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineLaBinius71Shape {
    pub bit_vars: usize,
    pub tier: SecurityTier,
    pub l_row: usize,
    pub l_col: usize,
    pub m_rows: usize,
    pub n_col: usize,
    /// Balanced base-`2^b_t` decomposition of Tier-0 CRT residues `t_i^{(r)}`.
    pub b_t: u32,
    pub d_t: usize,
    /// Balanced base-`2^b_m` decomposition of the `162` blinded parity masks `m_0..m_161`.
    pub b_m: u32,
    pub d_m: usize,
    /// Balanced base-`2^b_h` decomposition of the CRT quotient polynomials `h^{(r)}`.
    pub b_h: u32,
    pub d_h: usize,
    /// Tier-0 Module-SIS rank over `R_243 / q R_243` (`delta_0 <= tier.max_delta0_f64()`).
    pub kappa_0: usize,
    /// Tier-1 root commitment Module-SIS rank over `Ring71` (`delta_0 <= tier.max_delta0_f64()`).
    pub kappa_root: usize,
    /// Honest squared `l_2` bound on the folded Tier-0 witness `z`.
    pub b_z_sq: u128,
    /// Honest squared `l_2` bound on the full round-0 `OuterLab` witness `W_1`.
    pub w1_bound_sq: u128,
    /// Extracted squared lift norm bound `beta_root^2` for Tier-1 `Ring71` root matrix `B`.
    pub beta_root_sq: u128,
    /// Extracted squared lift norm bound `beta_t0^2` for Tier-0 `R_243` matrix `F`.
    pub beta_t0_sq: u128,
    /// Deterministic honest infinity bound `|P_k| <= p_max_honest` on `<z, beta_hat>`.
    pub p_max_honest: i64,
}

impl SpineLaBinius71Shape {
    pub const fn rings_z(&self) -> usize {
        (self.n_col * R243_DEG).div_ceil(DEG71)
    }

    pub const fn gt_scalars(&self) -> usize {
        self.m_rows * R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_t
    }

    pub const fn rings_gt(&self) -> usize {
        self.gt_scalars().div_ceil(DEG71)
    }

    pub const fn gm_scalars(&self) -> usize {
        R243_DEG * self.d_m
    }

    pub const fn rings_gm(&self) -> usize {
        self.gm_scalars().div_ceil(DEG71)
    }

    pub const fn len_root_witness(&self) -> usize {
        self.rings_gt() + self.kappa_root + self.rings_gm()
    }

    pub const fn gh_scalars(&self) -> usize {
        R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_h
    }

    pub const fn rings_gh(&self) -> usize {
        self.gh_scalars().div_ceil(DEG71)
    }

    /// Total `Ring71Coeff` rings entering `OuterLab` round 0: `(z || g_t || blinders || g_m || g_h)`.
    pub const fn w1_len(&self) -> usize {
        self.rings_z() + self.len_root_witness() + self.rings_gh()
    }

    pub const fn commit_wire_bytes(&self) -> usize {
        self.kappa_root * RING71_WIRE_BYTES
    }

    pub fn with_tier(bit_vars: usize, tier: SecurityTier) -> Option<Self> {
        if !(MIN_BIT_VARS..=MAX_BIT_VARS).contains(&bit_vars) {
            return None;
        }
        let lm = bit_vars - R243_LEAF_LOG2;
        let max_l_row = lm.saturating_sub(1).min(7);
        let mut best: Option<(usize, Self)> = None;

        for l_row in 1..=max_l_row {
            let l_col = lm - l_row;
            if l_col == 0 {
                continue;
            }
            for b_t in [5u32, 6, 7, 8] {
                for b_h in [5u32, 6, 7, 8] {
                    let Some(cand) = Self::eval_candidate(bit_vars, l_row, l_col, b_t, b_h, tier) else {
                        continue;
                    };
                    let Some(plan) = OuterLabPlan::build_for_tier(cand.w1_len(), cand.w1_bound_sq, tier) else {
                        continue;
                    };
                    let est = cand.commit_wire_bytes()
                        + (cand.m_rows * R243_DEG).div_ceil(8)
                        + estimate_outer_lab_bytes(&plan);
                    if best.as_ref().is_none_or(|(b, _)| est < *b) {
                        best = Some((est, cand));
                    }
                }
            }
        }
        best.map(|(_, s)| s)
    }

    fn eval_candidate(
        bit_vars: usize,
        l_row: usize,
        l_col: usize,
        b_t: u32,
        b_h: u32,
        tier: SecurityTier,
    ) -> Option<Self> {
        const MAX_BETA_71_SQ: u128 = HALF_P61 * HALF_P61;
        const MAX_BOUND_SQ: u128 = 1u128 << 114;

        let m_rows = 1usize << l_row;
        let n_col = 1usize << l_col;
        let p_max = R243_PRIMES[0] as u128;
        // Ensure exact Z-lift of `z_j = sum c_i W_{i, j}` via 162-slot NTT mod `p_0` never wraps.
        if (R243_CHAL_WEIGHT * m_rows) as u128 >= p_max / 2 {
            return None;
        }

        let (d_t, sq_t_1) = exact_small_decomp_params(b_t, p_max / 2);
        let b_m = b_t;
        let (d_m, sq_m_1) = exact_small_decomp_params(b_m, BRIDGE_MASK_MAX as u128);

        let grow_z: u128 = if bit_vars >= 16 { 140 } else { 180 };
        let b_z_sq = grow_z.checked_shl(bit_vars as u32)?;
        let b_z = ceil_sqrt(b_z_sq);

        // Exact Cauchy-Schwarz deterministic bound on `|P_k|` and `|h^{(r)}_{u, k}|` from `||z||_2 <= b_z`.
        let cs_col = ceil_sqrt((R243_DEG as u128).checked_mul(n_col as u128)?);
        let p_max_honest_u = cs_col.checked_mul(b_z)?;
        let p_max_honest = i64::try_from(p_max_honest_u).ok()?;
        if p_max_honest.checked_add(2 * BRIDGE_MASK_MAX)? >= (1i64 << (BLINDED_PARITY_BITS - 1)) {
            return None;
        }
        let h_inf_honest = p_max_honest_u.checked_add((R243_CHAL_WEIGHT * m_rows) as u128)?;
        let (d_h, sq_h_1) = exact_small_decomp_params(b_h, h_inf_honest);

        let rad_t = radix_sum_pow2(b_t, d_t)?;
        let rad_m = radix_sum_pow2(b_m, d_m)?;
        let rad_h = radix_sum_pow2(b_h, d_h)?;
        let cs_row_chal = ceil_sqrt((4 * R243_CHAL_WEIGHT as u128).checked_mul(m_rows as u128)?);
        // Relaxed 2-transcript cross-mul factor for `Phi_243`:
        // `||delta_2 bar_w_1 - delta_1 bar_w_2||_2 <= 2 * sqrt(3) * (2 * W_CHAL) * (2 * B_ext)`.
        let t0_factor = ceil_sqrt(12u128 * (4 * R243_CHAL_WEIGHT as u128) * (4 * R243_CHAL_WEIGHT as u128));

        let mut kappa_0 = 3usize;
        let mut kappa_root = 3usize;
        let mut w1_bound_sq = 0u128;
        let mut beta_root_sq = 0u128;
        let mut beta_t0_sq = 0u128;
        let mut converged = false;

        for _ in 0..10 {
            let half_bt = 1u128 << (b_t - 1);
            let b_gt_sq = (m_rows as u128)
                .checked_mul(R243_NUM_PRIMES as u128)?
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_t_1)?;
            let b_bl_sq = (kappa_root as u128)
                .checked_mul(DEG71 as u128)?
                .checked_mul(half_bt * half_bt)?;
            let b_gm_sq = (R243_DEG as u128).checked_mul(sq_m_1)?;
            let b_gh_sq = (R243_NUM_PRIMES as u128)
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_h_1)?;

            w1_bound_sq = b_z_sq
                .checked_add(b_gt_sq)?
                .checked_add(b_bl_sq)?
                .checked_add(b_gm_sq)?
                .checked_add(b_gh_sq)?;
            if w1_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            let b_ext = ceil_sqrt(jl_proven_sq(w1_bound_sq)?);

            let beta_root = b_ext.checked_mul(2)?;
            beta_root_sq = beta_root.checked_mul(beta_root)?;
            if beta_root_sq >= MAX_BETA_71_SQ {
                return None;
            }

            let beta_t0 = t0_factor.checked_mul(b_ext)?;
            if beta_t0.checked_mul(2)? >= R243_Q {
                return None;
            }
            beta_t0_sq = beta_t0.checked_mul(beta_t0)?;

            // Verify zero wraparound modulo `p_61` for BOTH the CRT commitment equations and the
            // blinded parity inner product under any adversarial JL-extracted witness `||W_1||_2 <= b_ext`.
            let crt_wrap = p_max
                .checked_mul(cs_col)?
                .checked_mul(b_ext)?
                .checked_add(cs_row_chal.checked_mul(rad_t)?.checked_mul(b_ext)?)?
                .checked_add(p_max.checked_mul(rad_h)?.checked_mul(b_ext)?)?;
            let par_wrap = cs_col
                .checked_mul(b_ext)?
                .checked_add(2u128.checked_mul(rad_m)?.checked_mul(b_ext)?)?
                .checked_add(p_max_honest_u.checked_add(2 * BRIDGE_MASK_MAX as u128)?)?;
            if crt_wrap >= HALF_P61 || par_wrap >= HALF_P61 {
                return None;
            }

            let nk0 = sis_rank_ring243_for_tier(beta_t0_sq, 1, tier);
            let nkr = sis_rank_ring71_for_tier(beta_root_sq, 1, tier);
            if nk0 == kappa_0 && nkr == kappa_root {
                converged = true;
                break;
            }
            kappa_0 = nk0;
            kappa_root = nkr;
        }
        if !converged {
            return None;
        }
        Some(Self {
            bit_vars,
            tier,
            l_row,
            l_col,
            m_rows,
            n_col,
            b_t,
            d_t,
            b_m,
            d_m,
            b_h,
            d_h,
            kappa_0,
            kappa_root,
            b_z_sq,
            w1_bound_sq,
            beta_root_sq,
            beta_t0_sq,
            p_max_honest,
        })
    }
}

struct ParamsInner {
    shape: SpineLaBinius71Shape,
    crs_seed: [u8; 32],
    /// Column-major Tier-0 centered Ajtai matrices `F[col][r * kappa_0 + u][k] in (-p_r/2, p_r/2]`
    /// (contiguous in L1 cache across all `3 * kappa_0` rows per column).
    tier0_f_by_col: Vec<Vec<[i16; R243_DEG]>>,
    /// Column-major doubled cyclic tables `F_dbl[col][r * kappa_0 + u]` in `[0, p_r)`
    /// for zero-mul L1-hot bit-leaf commitments.
    tier0_f_double_by_col: Vec<Vec<[u16; 2 * R243_IDX]>>,
    /// Tier-1 `Ring71` root commitment matrix `B` (`kappa_root x len_root_witness`).
    root_b_ntt: Vec<Vec<Ring71Ntt>>,
    lab_plan: OuterLabPlan,
    lab_crs: OuterLabCrs,
}

/// Public parameters of the 2-tier `LaBinius (R_243)` -> `Ring71 OuterLab` hybrid spine compressor.
///
/// CRS expansion is cached process-wide per `(bit_vars, tier)` in a [`OnceLock`], so cloning and
/// repeated parameter lookups incur zero setup overhead.
#[derive(Clone)]
pub struct SpineLaBinius71Params {
    pub bit_vars: usize,
    pub shape: SpineLaBinius71Shape,
    inner: Arc<ParamsInner>,
}

fn sample_ring71_ntt_matrix(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    let seeds: Vec<[u8; 32]> = (0..rows)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        })
        .collect();
    par::map_range(rows, 1, |r| {
        let mut rrng = XofRng::from_seed(seeds[r]);
        (0..cols)
            .map(|_| Ring71Coeff(core::array::from_fn(|_| rrng.fp())).to_ntt())
            .collect()
    })
}

fn build_params_inner(bit_vars: usize, tier: SecurityTier, seed: [u8; 32]) -> Option<Arc<ParamsInner>> {
    let shape = SpineLaBinius71Shape::with_tier(bit_vars, tier)?;
    let lab_plan = OuterLabPlan::build_for_tier(shape.w1_len(), shape.w1_bound_sq, tier)?;
    let mut rng = XofRng::from_seed(seed);

    // Sample uniform Tier-0 matrices `F^{(r)}` mod `p_r` and store column-major `[col][r * kappa_0 + u]`.
    let total_ru = R243_NUM_PRIMES * shape.kappa_0;
    let mut tier0_f_by_col = vec![vec![[0i16; R243_DEG]; total_ru]; shape.n_col];
    let mut tier0_f_double_by_col = vec![vec![[0u16; 2 * R243_IDX]; total_ru]; shape.n_col];
    for (r, &p) in R243_PRIMES.iter().enumerate() {
        let p64 = p as u64;
        let threshold = p64.wrapping_neg() % p64;
        let row_seeds: Vec<[u8; 32]> = (0..shape.kappa_0)
            .map(|_| {
                let mut s = [0u8; 32];
                rng.fill(&mut s);
                s
            })
            .collect();
        let rows: Vec<(Vec<[i16; R243_DEG]>, Vec<[u16; 2 * R243_IDX]>)> = par::map_range(shape.kappa_0, 1, |u| {
            let mut rrng = XofRng::from_seed(row_seeds[u]);
            let mut centered = Vec::with_capacity(shape.n_col);
            let mut doubled = Vec::with_capacity(shape.n_col);
            for _ in 0..shape.n_col {
                let mut c = [0i16; R243_DEG];
                let mut d = [0u16; 2 * R243_IDX];
                for k in 0..R243_DEG {
                    let v = loop {
                        let x = rrng.next_u64();
                        if x >= threshold {
                            break (x % p64) as u16;
                        }
                    };
                    c[k] = center_mod_p(v, p);
                    d[k] = v;
                    d[R243_IDX + k] = v;
                }
                centered.push(c);
                doubled.push(d);
            }
            (centered, doubled)
        });
        for (u, (c_col, d_col)) in rows.into_iter().enumerate() {
            let ru = r * shape.kappa_0 + u;
            for j in 0..shape.n_col {
                tier0_f_by_col[j][ru] = c_col[j];
                tier0_f_double_by_col[j][ru] = d_col[j];
            }
        }
    }

    let root_b_ntt = sample_ring71_ntt_matrix(&mut rng, shape.kappa_root, shape.len_root_witness());
    let mut lab_seed = [0u8; 32];
    rng.fill(&mut lab_seed);
    let lab_crs = OuterLabCrs::setup(&lab_plan, lab_seed);

    Some(Arc::new(ParamsInner {
        shape,
        crs_seed: seed,
        tier0_f_by_col,
        tier0_f_double_by_col,
        root_b_ntt,
        lab_plan,
        lab_crs,
    }))
}

fn cached_params_inner(bit_vars: usize, tier: SecurityTier) -> Option<Arc<ParamsInner>> {
    type Cache = Mutex<HashMap<(usize, u8), Arc<ParamsInner>>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let key = (bit_vars, tier as u8);
    if let Some(existing) = cache.lock().unwrap().get(&key).cloned() {
        return Some(existing);
    }
    let built = build_params_inner(bit_vars, tier, LABINIUS71_CRS_SEED)?;
    let mut guard = cache.lock().unwrap();
    Some(guard.entry(key).or_insert_with(|| built.clone()).clone())
}

impl SpineLaBinius71Params {
    /// Build cached parameters for a `2^bit_vars`-bit table under [`SecurityTier::Everyday80`].
    pub fn new(bit_vars: usize) -> Option<Self> {
        Self::with_tier(bit_vars, SecurityTier::Everyday80)
    }

    /// Build cached parameters directly from a `dsig-spine` [`Layout`].
    pub fn for_layout(layout: &Layout) -> Option<Self> {
        Self::new(layout.bit_vars())
    }

    /// Build cached parameters for `(bit_vars, tier)`.
    pub fn with_tier(bit_vars: usize, tier: SecurityTier) -> Option<Self> {
        let inner = cached_params_inner(bit_vars, tier)?;
        Some(Self { bit_vars, shape: inner.shape, inner })
    }

    /// Pointer equality of cached CRS internals (for verifying cache reuse).
    pub fn shares_crs_with(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.inner, &other.inner)
    }

    /// Exact Tier-0 `R_243 / q R_243` Module-SIS root-Hermite factor `delta_0`.
    pub fn tier0_delta0(&self) -> f64 {
        root_hermite_delta0_ring243(self.shape.beta_t0_sq, self.shape.kappa_0)
    }

    /// Exact Tier-1 `Ring71` root Module-SIS root-Hermite factor `delta_0`.
    pub fn root_delta0(&self) -> f64 {
        root_hermite_delta0_ring71(self.shape.beta_root_sq, self.shape.kappa_root)
    }

    /// Access the inner `OuterLabPlan` (useful for tests inspecting witness sizes and rounds).
    pub fn lab_plan(&self) -> &OuterLabPlan {
        &self.inner.lab_plan
    }

    /// Verify internal consistency of all public fields.
    pub fn check(&self) -> Result<(), LaBinius71Error> {
        let ok = self.bit_vars == self.shape.bit_vars
            && self.shape == self.inner.shape
            && self.inner.crs_seed == LABINIUS71_CRS_SEED
            && self.shape.l_row + self.shape.l_col + R243_LEAF_LOG2 == self.bit_vars
            && self.inner.lab_plan.n0 == self.shape.w1_len();
        if ok { Ok(()) } else { Err(LaBinius71Error::Shape) }
    }

    /// Canonical transcript encoding of every public parameter.
    pub fn descriptor(&self) -> Vec<u8> {
        let s = &self.shape;
        let mut out = Vec::with_capacity(4 + 32 + 8 * 14 + 128);
        out.extend_from_slice(&SPINE_LABINIUS71_MAGIC);
        out.extend_from_slice(&self.inner.crs_seed);
        out.push(s.tier as u8);
        for v in [
            s.bit_vars,
            s.l_row,
            s.l_col,
            s.b_t as usize,
            s.d_t,
            s.b_m as usize,
            s.d_m,
            s.b_h as usize,
            s.d_h,
            s.kappa_0,
            s.kappa_root,
        ] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out.extend_from_slice(&s.b_z_sq.to_le_bytes());
        out.extend_from_slice(&s.w1_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.inner.lab_plan.transcript_bytes());
        out
    }
}

// ================================================================================================
// Section 6: Proof Structs, Error Enum, and Canonical `SLB1` Wire Codec
// ================================================================================================

/// Byte breakdown of a canonical [`SpineLaBinius71Proof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpineLaBinius71Bytes {
    pub magic: usize,
    pub root: usize,
    pub batch: usize,
    pub ring_switch: usize,
    pub row_evals: usize,
    pub blinded_parity: usize,
    pub row_fold_nonce: usize,
    pub outer_lab: usize,
}

impl SpineLaBinius71Bytes {
    pub fn total(&self) -> usize {
        self.magic
            + self.root
            + self.batch
            + self.ring_switch
            + self.row_evals
            + self.blinded_parity
            + self.row_fold_nonce
            + self.outer_lab
    }
}

/// Compressed 2-tier `LaBinius (R_243)` -> `Ring71 OuterLab` proof discharging `dsig-spine` claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpineLaBinius71Proof {
    pub root: AkitaCommitment,
    pub batch: BatchProof,
    pub ring_switch: RingSwitchProof,
    pub row_evals: Vec<Gf162>,
    pub blinded_parity: [i64; R243_DEG],
    pub row_fold_nonce: u8,
    pub outer_lab: OuterLabProof,
}

/// Errors returned by `SpineLaBinius71` commitment, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LaBinius71Error {
    Shape,
    /// Opening proof carries a commitment root different from the verifier's bound root.
    RootMismatch,
    Batch(BatchError),
    RingSwitchLowCheck,
    RingSwitchFinalCheck,
    RowEvalMismatch,
    ParityRange,
    ParityMismatch,
    Tail(TailError),
    Proving(ProveError),
}

impl From<BatchError> for LaBinius71Error {
    fn from(e: BatchError) -> Self {
        Self::Batch(e)
    }
}

impl From<TailError> for LaBinius71Error {
    fn from(e: TailError) -> Self {
        Self::Tail(e)
    }
}

impl From<ProveError> for LaBinius71Error {
    fn from(e: ProveError) -> Self {
        Self::Proving(e)
    }
}

impl SpineLaBinius71Proof {
    pub fn bytes(&self, params: &SpineLaBinius71Params) -> SpineLaBinius71Bytes {
        SpineLaBinius71Bytes {
            magic: SPINE_LABINIUS71_MAGIC.len(),
            root: params.shape.commit_wire_bytes(),
            batch: self.batch.byte_len(),
            ring_switch: self.ring_switch.byte_len(),
            row_evals: (self.row_evals.len() * R243_DEG).div_ceil(8),
            blinded_parity: (R243_DEG * BLINDED_PARITY_BITS).div_ceil(8),
            row_fold_nonce: 1,
            outer_lab: self.outer_lab.wire_bytes(),
        }
    }

    /// Canonical binary encoding: `b"SLB1" | root | batch | ring_switch | row_evals | parity | nonce | outer_lab`.
    pub fn to_bytes(&self, params: &SpineLaBinius71Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&SPINE_LABINIUS71_MAGIC);
        out.extend_from_slice(&self.root.to_wire_bytes());
        out.extend_from_slice(&self.batch.to_bytes());
        out.extend_from_slice(&self.ring_switch.to_bytes());
        out.extend_from_slice(&pack_gf162_slice(&self.row_evals));
        out.extend_from_slice(&pack_blinded_parity(&self.blinded_parity));
        out.push(self.row_fold_nonce);
        out.extend_from_slice(&self.outer_lab.to_bytes());
        debug_assert_eq!(out.len(), self.bytes(params).total());
        out
    }

    /// Decode a canonical [`SpineLaBinius71Proof`]; returns `None` on bad magic, invalid params,
    /// non-canonical padding bits, bad nonce, truncation, or trailing bytes.
    pub fn from_bytes(params: &SpineLaBinius71Params, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let (magic, rest) = bytes.split_at_checked(SPINE_LABINIUS71_MAGIC.len())?;
        if magic != SPINE_LABINIUS71_MAGIC {
            return None;
        }
        let (root_b, rest) = rest.split_at_checked(params.shape.commit_wire_bytes())?;
        let root = AkitaCommitment::from_wire_bytes(params.shape.kappa_root, root_b)?;
        let (batch_b, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * BIN_EXT_BYTES)?;
        let batch = BatchProof::from_bytes(params.bit_vars, batch_b)?;
        let (rs_b, rest) = rest.split_at_checked(RingSwitchProof::byte_len_for(params.bit_vars))?;
        let ring_switch = RingSwitchProof::from_bytes(params.bit_vars, rs_b)?;
        let row_bytes_len = (params.shape.m_rows * R243_DEG).div_ceil(8);
        let (row_b, rest) = rest.split_at_checked(row_bytes_len)?;
        let row_evals = unpack_gf162_slice(params.shape.m_rows, row_b)?;
        let par_bytes_len = (R243_DEG * BLINDED_PARITY_BITS).div_ceil(8);
        let (par_b, rest) = rest.split_at_checked(par_bytes_len)?;
        let blinded_parity = unpack_blinded_parity(par_b)?;
        let (nonce_b, rest) = rest.split_at_checked(1)?;
        let row_fold_nonce = nonce_b[0];
        if row_fold_nonce >= CHAL71_MAX_TRIALS {
            return None;
        }
        let outer_lab = OuterLabProof::from_bytes(&params.inner.lab_plan, rest)?;
        Some(Self { root, batch, ring_switch, row_evals, blinded_parity, row_fold_nonce, outer_lab })
    }
}

// ================================================================================================
// Section 7: Witness Packing, Tier-0 Commitment, Row Folding, and `OuterLab` Weld
// ================================================================================================

fn pack_signed_into_ring71(vals: &[i64], num_rings: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; num_rings];
    for (idx, &v) in vals.iter().enumerate() {
        out[idx / DEG71].0[idx % DEG71] = fp_from_signed(v);
    }
    out
}

fn decompose_scalars_into_ring71(vals: &[i64], bits: u32, limbs: usize, num_rings: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; num_rings];
    for (i, &v) in vals.iter().enumerate() {
        let mut cur = v;
        let base = i * limbs;
        for d in 0..limbs {
            let (dig, next) = digit_pow2(cur, bits);
            let slot = base + d;
            out[slot / DEG71].0[slot % DEG71] = fp_from_small(dig);
            cur = next;
        }
        debug_assert_eq!(cur, 0, "scalar {v} exceeds {limbs} balanced base-2^{bits} digits");
    }
    out
}

fn sample_parity_masks(rng: &mut XofRng) -> [i64; R243_DEG] {
    let span = (2 * BRIDGE_MASK_MAX as u64) + 1;
    let threshold = span.wrapping_neg() % span;
    core::array::from_fn(|_| loop {
        let x = rng.next_u64();
        if x >= threshold {
            break (x % span) as i64 - BRIDGE_MASK_MAX;
        }
    })
}

/// Sample one balanced weight-46 Tier-0 row-folding challenge `c in C_243`:
/// `46` distinct positions in `0..162` sorted ascending with alternating signs `+1, -1, +1, -1, ...`.
fn sample_r243_chal(tr: &mut Transcript, row_idx: usize) -> [i8; R243_DEG] {
    tr.absorb(LABEL_ROW_FOLD_CHAL, &(row_idx as u32).to_le_bytes());
    let mut mask = [false; R243_DEG];
    let mut placed = 0usize;
    while placed < R243_CHAL_WEIGHT {
        let pos = tr.challenge_index(8);
        if pos >= R243_DEG || mask[pos] {
            continue;
        }
        mask[pos] = true;
        placed += 1;
    }
    let mut out = [0i8; R243_DEG];
    let mut sign = 1i8;
    for k in 0..R243_DEG {
        if mask[k] {
            out[k] = sign;
            sign = -sign;
        }
    }
    out
}

fn chal_to_gf162(c: &[i8; R243_DEG]) -> Gf162 {
    let mut w = [0u64; 3];
    for (k, &v) in c.iter().enumerate() {
        if v != 0 {
            w[k >> 6] |= 1u64 << (k & 63);
        }
    }
    Gf162(w)
}

/// Prover commitment state retaining the Tier-0 `R_243` row commitments and Tier-1 `Ring71` root.
pub struct SpineLaBinius71CommitState {
    /// Tier-0 centered row commitments `[row][prime][u][coeff]` in `(-p_r/2, p_r/2]`.
    pub tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    /// Decomposed digits of `tier0` packed into `Ring71Coeff` rings.
    pub g_t: Vec<Ring71Coeff>,
    /// Short `Ring71Coeff` blinders for `root`.
    pub blinders: Vec<Ring71Coeff>,
    /// Raw signed parity masks `m[0..162]` in `[-BRIDGE_MASK_MAX, BRIDGE_MASK_MAX]`.
    pub mask_raw: [i64; R243_DEG],
    /// Decomposed digits of `mask_raw` packed into `Ring71Coeff` rings.
    pub g_m: Vec<Ring71Coeff>,
    /// Compact `Ring71` root commitment `B * (g_t || blinders || g_m)`.
    pub root: AkitaCommitment,
    /// Exact count of nonzero bit additions performed in Tier-0 leaf commitment (`0` muls!).
    pub tier0_adds: usize,
}

impl SpineLaBinius71CommitState {
    pub fn root(&self) -> &AkitaCommitment {
        &self.root
    }
}

fn finish_root_from_tier0(
    params: &SpineLaBinius71Params,
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    mask_raw: [i64; R243_DEG],
    blinder_seed: [u8; 32],
    tier0_adds: usize,
) -> SpineLaBinius71CommitState {
    let s = &params.shape;
    let mut flat_t = Vec::with_capacity(s.m_rows * R243_NUM_PRIMES * s.kappa_0 * R243_DEG);
    for row in &tier0 {
        for pr in row {
            for u in pr {
                for &c in u {
                    flat_t.push(c as i64);
                }
            }
        }
    }
    let g_t = decompose_scalars_into_ring71(&flat_t, s.b_t, s.d_t, s.rings_gt());
    let mut rng = XofRng::from_seed(blinder_seed);
    let half_bt = 1i64 << (s.b_t - 1);
    let span = (2 * half_bt) as u64;
    let blinders: Vec<Ring71Coeff> = (0..s.kappa_root)
        .map(|_| {
            Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                (rng.next_u64() % span) as i64 - half_bt + 1
            }))
        })
        .collect();
    let g_m = decompose_scalars_into_ring71(&mask_raw, s.b_m, s.d_m, s.rings_gm());

    let mut root_w_ntt = Vec::with_capacity(s.len_root_witness());
    root_w_ntt.extend(par::map_range(g_t.len(), 32, |i| g_t[i].to_ntt()));
    for b in &blinders {
        root_w_ntt.push(b.to_ntt());
    }
    root_w_ntt.extend(par::map_range(g_m.len(), 32, |i| g_m[i].to_ntt()));
    debug_assert_eq!(root_w_ntt.len(), s.len_root_witness());

    let root_vec: Vec<Ring71Coeff> = par::map_range(s.kappa_root, 1, |r| {
        dot71(&params.inner.root_b_ntt[r], &root_w_ntt)
    });
    SpineLaBinius71CommitState {
        tier0,
        g_t,
        blinders,
        mask_raw,
        g_m,
        root: AkitaCommitment(root_vec),
        tier0_adds,
    }
}

/// Commit a packed bit table `words` (`2^bit_vars / 64` `u64` words) into Tier-0 `R_243` with
/// **additions only** (`0` leaf muls, `0` leaf NTTs) and fold into the compact `Ring71` root.
fn commit_table_internal(
    params: &SpineLaBinius71Params,
    words: &[u64],
    rng: &mut XofRng,
) -> SpineLaBinius71CommitState {
    let s = &params.shape;
    let m_rows = s.m_rows;
    let n_col = s.n_col;
    let kappa_0 = s.kappa_0;
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let f_double = &params.inner.tier0_f_double_by_col;

    let rows: Vec<(Vec<Vec<[i16; R243_DEG]>>, usize)> = par::map_range(m_rows, 1, |row| {
        let mut acc64 = vec![[0u64; R243_IDX]; total_ru];
        let mut acc32 = vec![[0u32; R243_IDX]; total_ru];
        let mut adds = 0usize;
        for col in 0..n_col {
            let w_idx = (row * n_col + col) * 2;
            let w_lo = words[w_idx];
            let w_hi = words[w_idx + 1];
            if (w_lo | w_hi) != 0 {
                let col_tbl = &f_double[col];
                for (half_idx, mut w) in [w_lo, w_hi].into_iter().enumerate() {
                    let k_off = half_idx * 64;
                    while w != 0 {
                        let k = k_off + w.trailing_zeros() as usize;
                        w &= w - 1;
                        let shift = R243_IDX - k;
                        for ru in 0..total_ru {
                            let src = &col_tbl[ru][shift..shift + R243_IDX];
                            let dst = &mut acc32[ru];
                            for c in 0..R243_IDX {
                                dst[c] += src[c] as u32;
                            }
                        }
                        adds += 1;
                    }
                }
            }
            // Flush every 8 columns (`<= 1024 * 30133 < 2^25 << u32::MAX`).
            if (col & 7) == 7 || col + 1 == n_col {
                for ru in 0..total_ru {
                    let d64 = &mut acc64[ru];
                    let d32 = &mut acc32[ru];
                    for c in 0..R243_IDX {
                        d64[c] += d32[c] as u64;
                        d32[c] = 0;
                    }
                }
            }
        }
        let mut row_t = vec![vec![[0i16; R243_DEG]; kappa_0]; R243_NUM_PRIMES];
        for r in 0..R243_NUM_PRIMES {
            let p = R243_PRIMES[r] as u64;
            for u in 0..kappa_0 {
                let h = &acc64[r * kappa_0 + u];
                let out = &mut row_t[r][u];
                for k in 0..81 {
                    let top = h[k + 162] % p;
                    let lo = (h[k] % p + p - top) % p;
                    let hi = (h[k + 81] % p + p - top) % p;
                    out[k] = center_mod_p(lo as u16, R243_PRIMES[r]);
                    out[k + 81] = center_mod_p(hi as u16, R243_PRIMES[r]);
                }
            }
        }
        (row_t, adds)
    });

    let mut tier0 = Vec::with_capacity(m_rows);
    let mut total_adds = 0usize;
    for (rt, a) in rows {
        tier0.push(rt);
        total_adds += a;
    }
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let mask_raw = sample_parity_masks(rng);
    finish_root_from_tier0(params, tier0, mask_raw, blinder_seed, total_adds)
}

/// Commit an arbitrary raw `R_243` leaf matrix `raw_leaves[row][col]` (including coefficients
/// `128..162`, used by adversarial tests verifying that nonzero values in `128..162` are rejected).
pub fn commit_raw_r243_leaves(
    params: &SpineLaBinius71Params,
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71CommitState, LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    if raw_leaves.len() != s.m_rows || raw_leaves.iter().any(|r| r.len() != s.n_col) {
        return Err(LaBinius71Error::Shape);
    }
    let f_by_col = &params.inner.tier0_f_by_col;
    let tier0: Vec<Vec<Vec<[i16; R243_DEG]>>> = par::map_range(s.m_rows, 1, |row| {
        let mut row_t = vec![vec![[0i16; R243_DEG]; s.kappa_0]; R243_NUM_PRIMES];
        for r in 0..R243_NUM_PRIMES {
            let p = R243_PRIMES[r];
            let p64 = p as u64;
            let leaf_ntt: Vec<[u16; R243_DEG]> = (0..s.n_col)
                .map(|j| {
                    let red: [u16; R243_DEG] = core::array::from_fn(|k| reduce_signed_mod_p(raw_leaves[row][j][k] as i32, p));
                    ntt162_forward(r, &red)
                })
                .collect();
            for u in 0..s.kappa_0 {
                let ru = r * s.kappa_0 + u;
                let mut acc = [0u64; R243_DEG];
                for j in 0..s.n_col {
                    let f_red: [u16; R243_DEG] = core::array::from_fn(|k| reduce_signed_mod_p(f_by_col[j][ru][k] as i32, p));
                    let f_ntt = ntt162_forward(r, &f_red);
                    for slot in 0..R243_DEG {
                        acc[slot] += f_ntt[slot] as u64 * leaf_ntt[j][slot] as u64;
                    }
                }
                let red: [u16; R243_DEG] = core::array::from_fn(|slot| (acc[slot] % p64) as u16);
                let coeff = ntt162_inverse(r, &red);
                row_t[r][u] = core::array::from_fn(|k| center_mod_p(coeff[k], p));
            }
        }
        row_t
    });
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let mask_raw = sample_parity_masks(rng);
    let state = finish_root_from_tier0(params, tier0, mask_raw, blinder_seed, 0);
    t.absorb(LABEL_PARAMS, &params.descriptor());
    t.absorb(LABEL_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// Build the merged round-0 `ExtraTrace` equations over `Fp61` checking:
/// 1. CRT Tier-0 commitments: `F^{(r)} z - sum_i c_i t_i^{(r)} - p_r h^{(r)} = 0` (`r < 3, u < kappa_0`),
/// 2. Blinded parity inner product: `<z, beta_hat> + 2 * m = P'`,
/// evaluated at `theta[t]^k` with independent uniform scalars `sigma1[t], sigma2[t]` per JL copy
/// (`0` NTTs — uses the exact `O(162)` geometric adjoint [`transpose_mul_phi243_geom`]).
fn build_round0_extra_traces(
    params: &SpineLaBinius71Params,
    c_rows: &[[i8; R243_DEG]],
    beta_col: &[Gf162],
    blinded_parity: &[i64; R243_DEG],
    tr: &mut Transcript,
) -> Vec<ExtraTrace> {
    let s = &params.shape;
    let m_rows = s.m_rows;
    let n_col = s.n_col;
    let kappa_0 = s.kappa_0;
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let f_by_col = &params.inner.tier0_f_by_col;

    let off_z = 0usize;
    let off_gt = off_z + s.rings_z();
    let off_gm = off_gt + s.rings_gt() + s.kappa_root;
    let off_gh = off_gm + s.rings_gm();

    // Draw independent challenges for each of `JL_COPIES = 3` trace copies.
    let mut sigma1 = [Fp::ZERO; JL_COPIES];
    let mut theta = [Fp::ZERO; JL_COPIES];
    let mut phi243 = [Fp::ZERO; JL_COPIES];
    let mut psi = [Fp::ZERO; JL_COPIES];
    let mut sigma2 = [Fp::ZERO; JL_COPIES];
    for t in 0..JL_COPIES {
        sigma1[t] = tr.challenge_fp();
        theta[t] = tr.challenge_fp();
        psi[t] = tr.challenge_fp();
        sigma2[t] = tr.challenge_fp();
        let th81 = theta[t].pow(81);
        phi243[t] = Fp::ONE + th81 + th81 * th81;
    }

    let radix_t: Vec<Fp> = (0..s.d_t).map(|d| Fp::new(1u64 << (s.b_t as usize * d))).collect();
    let radix_m: Vec<Fp> = (0..s.d_m).map(|d| Fp::new(1u64 << (s.b_m as usize * d))).collect();
    let radix_h: Vec<Fp> = (0..s.d_h).map(|d| Fp::new(1u64 << (s.b_h as usize * d))).collect();

    let mut theta_pows = [[Fp::ZERO; R243_DEG]; JL_COPIES];
    let mut psi_scaled: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; total_ru]);
    let mut targets = [Fp::ZERO; JL_COPIES];

    for t in 0..JL_COPIES {
        let mut pw = Fp::ONE;
        let mut tgt = Fp::ZERO;
        for k in 0..R243_DEG {
            theta_pows[t][k] = pw;
            tgt += pw * fp_from_signed(blinded_parity[k]);
            pw *= theta[t];
        }
        targets[t] = tgt * sigma2[t];

        let mut ppw = sigma1[t];
        for ru in 0..total_ru {
            psi_scaled[t][ru] = ppw;
            ppw *= psi[t];
        }
    }

    // 1. Weights on `z` (`n_col * 162` scalars): fuse CRT + parity into ONE `O(162)` geometric
    //    adjoint per `(col, copy)` (`0` NTTs, branchless unsigned biased accumulation).
    const BIAS: i32 = 16_384;
    let fp_bias = Fp::new(BIAS as u64);
    let psi_bias_sub: [Fp; JL_COPIES] = core::array::from_fn(|t| {
        let sum_ps = psi_scaled[t].iter().copied().fold(Fp::ZERO, |acc, x| acc + x);
        sum_ps * fp_bias
    });

    let z_cols: Vec<[[Fp; R243_DEG]; JL_COPIES]> = par::map_range(n_col, 64, |j| {
        let col_f = &f_by_col[j];
        let bj = beta_col[j];
        core::array::from_fn(|t| {
            let ps = &psi_scaled[t];
            let bias_sub = psi_bias_sub[t];
            let s2 = sigma2[t];
            let mut acc = [0u128; R243_DEG];
            for ru in 0..total_ru {
                let w = ps[ru].value() as u128;
                let src = &col_f[ru];
                for k in 0..R243_DEG {
                    acc[k] += ((src[k] as i32 + BIAS) as u128) * w;
                }
            }
            let f_comb: [Fp; R243_DEG] = core::array::from_fn(|k| {
                let mut v = Fp::from_u128(acc[k]) - bias_sub;
                if bj.bit(k) != 0 {
                    v += s2;
                }
                v
            });
            transpose_mul_phi243_geom(theta[t], phi243[t], &f_comb)
        })
    });

    // Pack all four witness regions `(z, g_t, g_m, g_h)` into ONE contiguous `ExtraTrace`
    // (single allocation, zero extra `ws` passes, `blinders` remain zero).
    let total_coeffs = s.w1_len() * DEG71;
    let base_z = off_z * DEG71;
    let base_gt = off_gt * DEG71;
    let base_gm = off_gm * DEG71;
    let base_gh = off_gh * DEG71;

    // 2. Compute `transpose_mul_geom(theta[t], c_i)` sequentially (`m_rows` is tiny, `<= 64`,
    //    so avoiding thread-pool wakeup saves ~2 ms on high-core hosts).
    let c_trans: Vec<[[Fp; R243_DEG]; JL_COPIES]> = (0..m_rows)
        .map(|i| {
            let c_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(c_rows[i][k] as i64));
            core::array::from_fn(|t| transpose_mul_phi243_geom(theta[t], phi243[t], &c_fp))
        })
        .collect();

    let mut weights: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; total_coeffs]);
    for t in 0..JL_COPIES {
        let dst = &mut weights[t];
        // z region
        for j in 0..n_col {
            let b = base_z + j * R243_DEG;
            dst[b..b + R243_DEG].copy_from_slice(&z_cols[j][t]);
        }
        // g_t region (Shoup-precomputed `(-psi_scaled[ru]) * radix_t[d]`, zero `reduce122` in inner loop)
        let neg_psi_rd: Vec<(u64, u64)> = (0..total_ru)
            .flat_map(|ru| {
                let np = -psi_scaled[t][ru];
                radix_t.iter().map(move |&rd| {
                    let v = (np * rd).value();
                    (v, shoup_precomp(v))
                })
            })
            .collect();
        let d_t = s.d_t;
        let mut idx_gt = base_gt;
        for ct_row in &c_trans {
            let ct = &ct_row[t];
            for ru in 0..total_ru {
                let npr = &neg_psi_rd[ru * d_t..(ru + 1) * d_t];
                for &ct_k in ct {
                    let cv = ct_k.value();
                    for &(w, w_sh) in npr {
                        dst[idx_gt] = Fp::from_canonical(shoup_mul_exact(cv, w, w_sh)).unwrap();
                        idx_gt += 1;
                    }
                }
            }
        }
        debug_assert_eq!(idx_gt - base_gt, s.gt_scalars());

        // g_m region: `2 * sigma2[t] * theta[t]^k * radix_m[d]`
        let two_s2 = sigma2[t] * Fp::TWO;
        let mut idx_gm = base_gm;
        for k in 0..R243_DEG {
            let w2 = two_s2 * theta_pows[t][k];
            for &rd in &radix_m {
                dst[idx_gm] = w2 * rd;
                idx_gm += 1;
            }
        }
        debug_assert_eq!(idx_gm - base_gm, s.gm_scalars());

        // g_h region: `-psi_scaled[t][ru] * p_r * theta[t]^k * radix_h[d]`
        let mut idx_gh = base_gh;
        for r in 0..R243_NUM_PRIMES {
            let fp_pr = Fp::new(R243_PRIMES[r] as u64);
            for u in 0..kappa_0 {
                let neg_scale = -(psi_scaled[t][r * kappa_0 + u] * fp_pr);
                for k in 0..R243_DEG {
                    let base_w = neg_scale * theta_pows[t][k];
                    for &rd in &radix_h {
                        dst[idx_gh] = base_w * rd;
                        idx_gh += 1;
                    }
                }
            }
        }
        debug_assert_eq!(idx_gh - base_gh, s.gh_scalars());
    }

    vec![ExtraTrace { offset_rings: 0, weights, targets }]
}

/// Assemble the single batched `Ring71` linear form for `OuterLab` round 0:
/// `sum_{r < kappa_root} alpha^{r+1} (B[r] * root_w) + sum_{t < 3} gamma_t * <l_tr[t], W_1>`.
fn build_round0_aggregated_lane(
    params: &SpineLaBinius71Params,
    root: &AkitaCommitment,
    alpha: &Ring71Ntt,
    gammas: &[[Fp; 3]; JL_COPIES],
    ws: &[Vec<Fp>; JL_COPIES],
    tr_rings: &[Ring71Coeff; JL_COPIES],
    padded_len: usize,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let s = &params.shape;
    let off_root = s.rings_z();
    let len_root = s.len_root_witness();
    let b_ntt = &params.inner.root_b_ntt;

    let mut cur = *alpha;
    let mut rhs_acc = Ring71Acc::ZERO;
    let mut w_root = Vec::with_capacity(s.kappa_root);
    for r in 0..s.kappa_root {
        let w = cur;
        cur = cur.mul(alpha).reduce().to_ntt();
        rhs_acc.add_assign(&w.mul(&root.0[r].to_ntt()));
        w_root.push(w);
    }
    let mut rhs = rhs_acc.reduce();
    for t in 0..JL_COPIES {
        rhs = rhs.add(&mul_deg2_71(&tr_rings[t], &gammas[t]));
    }

    let lane: Vec<Ring71Ntt> = par::map_range(padded_len, 128, |idx| {
        let mut tr_acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][idx * DEG71..(idx + 1) * DEG71].try_into().unwrap();
            let c = Ring71Coeff::coeff_dual(chunk);
            add_mul_deg2_acc(&mut tr_acc, &c, &gammas[t]);
        }
        if idx < off_root || idx >= off_root + len_root {
            return Ring71Coeff(tr_acc.map(Fp::from_u128)).to_ntt();
        }
        let col = idx - off_root;
        let mut acc = [0u128; NTT71_LEN];
        for r in 0..s.kappa_root {
            let br = &b_ntt[r][col];
            let wr = &w_root[r];
            for slot in 0..NTT71_LEN {
                acc[slot] += br.0[slot].value() as u128 * wr.0[slot].value() as u128;
            }
        }
        let mut coeff = Ring71Acc(acc.map(Fp::from_u128)).reduce();
        for k in 0..DEG71 {
            coeff.0[k] += Fp::from_u128(tr_acc[k]);
        }
        coeff.to_ntt()
    });
    (lane, rhs)
}

/// Core prover accepting either packed bit words (`raw_leaves = None`) or explicit raw `R_243`
/// leaf polynomials (`raw_leaves = Some(...)`, used by adversarial tests).
fn prove_core(
    params: &SpineLaBinius71Params,
    words: &[u64],
    raw_leaves: Option<&[Vec<[i16; R243_DEG]>]>,
    use_raw_in_ring_switch: bool,
    commit: &SpineLaBinius71CommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71Proof, LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    if words.len() != (1usize << (params.bit_vars - 6))
        || commit.root.rank() != s.kappa_root
        || claims.is_empty()
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb(LABEL_OPEN, &params.descriptor());
    t.absorb(LABEL_OPEN, &commit.root.to_wire_bytes());

    // 1. Batch all `GF(2^320)` coprocessor claims into one `(r, v)`.
    let (batch, r_point) = prove_batch(words, claims, t)?;

    // 2. Build packed `GF(2^162)` leaves (`W mod 2`) and run `[DP24]` ring-switching.
    let n_leaves = s.m_rows * s.n_col;
    let leaves_mod2: Vec<Gf162> = if let (Some(raw), true) = (raw_leaves, use_raw_in_ring_switch) {
        let mut out = Vec::with_capacity(n_leaves);
        for row in raw {
            for poly in row {
                let c64: [i64; R243_DEG] = core::array::from_fn(|k| poly[k] as i64);
                out.push(Gf162::from_coeffs_mod2(&c64));
            }
        }
        out
    } else {
        (0..n_leaves)
            .map(|idx| Gf162::from_128_bits(words[2 * idx], words[2 * idx + 1]))
            .collect()
    };
    let (ring_switch, s_point) = prove_ring_switch_with_leaves(&leaves_mod2, &r_point, t);
    let beta_col = gf162_eq_table(&s_point[..s.l_col]);

    // 3. Compute and send `m_rows` row evaluations `Y_i = sum_j beta_col[j] * w_{i, j} in GF(2^162)`.
    let row_evals: Vec<Gf162> = par::map_range(s.m_rows, 1, |i| {
        let row_base = i * s.n_col;
        let mut acc = Gf162::ZERO;
        for j in 0..s.n_col {
            acc = acc.add(beta_col[j].mul(leaves_mod2[row_base + j]));
        }
        acc
    });
    t.absorb(LABEL_ROW_EVALS, &pack_gf162_slice(&row_evals));

    // 4. Tier-0 row folding over `Z` with `[HKKTW26]` 64-trial nonce selection.
    //    Because `|z_{j, k}| <= 46 * m_rows < p_0 / 2` for every bit-table witness, the 162-slot
    //    radix-3 NTT mod `p_0` computes the exact integer fold in `< 0.5 ms` (raw adversarial leaves
    //    with arbitrary `i16` coefficients use exact `i64` schoolbook folding).
    let use_fast_ntt_fold = raw_leaves.is_none();
    let leaf_ntt_p0: Vec<Vec<[u16; R243_DEG]>> = if use_fast_ntt_fold {
        par::map_range(s.m_rows, 1, |row| {
            (0..s.n_col)
                .map(|col| {
                    let idx = (row * s.n_col + col) * 2;
                    let w_lo = words[idx];
                    let w_hi = words[idx + 1];
                    let mut poly = [0u16; R243_DEG];
                    for k in 0..64 {
                        poly[k] = ((w_lo >> k) & 1) as u16;
                        poly[64 + k] = ((w_hi >> k) & 1) as u16;
                    }
                    ntt162_forward(0, &poly)
                })
                .collect()
        })
    } else {
        Vec::new()
    };

    let z_target_sq = s.b_z_sq.saturating_sub(s.b_z_sq * 3 / 20);
    let mut best_fold: Option<(u8, Transcript, Vec<[i8; R243_DEG]>, Vec<[i64; R243_DEG]>, u128)> = None;
    let p0 = R243_PRIMES[0];
    let p0_64 = p0 as u64;

    for cand_nonce in 0..CHAL71_MAX_TRIALS {
        let mut cand_tr = t.inner().clone();
        cand_tr.absorb(LABEL_ROW_FOLD_NONCE, &[cand_nonce]);
        let cand_c: Vec<[i8; R243_DEG]> = (0..s.m_rows).map(|i| sample_r243_chal(&mut cand_tr, i)).collect();

        let cand_z: Vec<[i64; R243_DEG]> = if use_fast_ntt_fold {
            let c_ntt: Vec<[u16; R243_DEG]> = cand_c
                .iter()
                .map(|c| {
                    let red: [u16; R243_DEG] = core::array::from_fn(|k| reduce_signed_mod_p(c[k] as i32, p0));
                    ntt162_forward(0, &red)
                })
                .collect();
            par::map_range(s.n_col, 8, |col| {
                let mut acc = [0u64; R243_DEG];
                for row in 0..s.m_rows {
                    let cn = &c_ntt[row];
                    let wn = &leaf_ntt_p0[row][col];
                    for slot in 0..R243_DEG {
                        acc[slot] += cn[slot] as u64 * wn[slot] as u64;
                    }
                }
                let red: [u16; R243_DEG] = core::array::from_fn(|slot| (acc[slot] % p0_64) as u16);
                let coeff = ntt162_inverse(0, &red);
                core::array::from_fn(|k| center_mod_p(coeff[k], p0) as i64)
            })
        } else {
            let raw = raw_leaves.unwrap();
            par::map_range(s.n_col, 8, |col| {
                let mut h = [0i64; R243_IDX];
                for row in 0..s.m_rows {
                    let c = &cand_c[row];
                    let w = &raw[row][col];
                    for i in 0..R243_DEG {
                        let ci = c[i] as i64;
                        if ci == 0 {
                            continue;
                        }
                        for k in 0..R243_DEG {
                            let idx = i + k;
                            let pos = if idx >= R243_IDX { idx - R243_IDX } else { idx };
                            h[pos] += ci * w[k] as i64;
                        }
                    }
                }
                let mut out = [0i64; R243_DEG];
                for k in 0..81 {
                    out[k] = h[k] - h[k + 162];
                    out[k + 81] = h[k + 81] - h[k + 162];
                }
                out
            })
        };

        let z_sq: u128 = cand_z
            .iter()
            .flat_map(|p| p.iter())
            .fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
        if z_sq <= z_target_sq {
            best_fold = Some((cand_nonce, cand_tr, cand_c, cand_z, z_sq));
            break;
        }
        if best_fold.as_ref().is_none_or(|b| z_sq < b.4) {
            best_fold = Some((cand_nonce, cand_tr, cand_c, cand_z, z_sq));
        }
    }

    let (row_fold_nonce, chosen_tr, c_rows, z_polys, z_sq) = best_fold.expect("CHAL71_MAX_TRIALS > 0");
    if z_sq > s.b_z_sq {
        return Err(LaBinius71Error::Proving(ProveError::FinalL2 { norm_sq: z_sq, bound_sq: s.b_z_sq }));
    }
    *t.inner_mut() = chosen_tr;

    // 5. Compute exact integer `P = sum_j beta_hat[j] * z[j] in R_243` via 512-pt `Fp61` NTT,
    //    blind with `2 * mask_raw`, and absorb into transcript.
    let z_ntt512: Vec<[Fp; NTT512_LEN]> = par::map_range(s.n_col, 8, |j| {
        let fp_z: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_signed(z_polys[j][k]));
        fp_poly162_to_ntt512(&fp_z)
    });
    let p_acc = par::fold_range(
        s.n_col,
        8,
        || [Fp::ZERO; NTT512_LEN],
        |mut acc, j| {
            let bj: [Fp; R243_DEG] = core::array::from_fn(|k| if beta_col[j].bit(k) != 0 { Fp::ONE } else { Fp::ZERO });
            let bj_ntt = fp_poly162_to_ntt512(&bj);
            let zj = &z_ntt512[j];
            for slot in 0..NTT512_LEN {
                acc[slot] += bj_ntt[slot] * zj[slot];
            }
            acc
        },
        |mut a, b| {
            for slot in 0..NTT512_LEN {
                a[slot] += b[slot];
            }
            a
        },
    );
    let p_fp = fp_ntt512_reduce_phi243(&p_acc);
    let blinded_parity: [i64; R243_DEG] = core::array::from_fn(|k| centered_fp(p_fp[k]) + 2 * commit.mask_raw[k]);
    t.absorb(LABEL_PARITY, &pack_blinded_parity(&blinded_parity));

    // 6. Compute exact integer CRT quotients `h^{(r)}[u] = (F^{(r)} z - sum_i c_i t_i^{(r)}) / p_r`
    //    via 512-pt `Fp61` NTT (zero wraparound mod `p_61`!).
    let c_ntt512: Vec<[Fp; NTT512_LEN]> = (0..s.m_rows)
        .map(|i| {
            let cf: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(c_rows[i][k] as i64));
            fp_poly162_to_ntt512(&cf)
        })
        .collect();
    let f_by_col = &params.inner.tier0_f_by_col;
    let h_blocks: Vec<[i64; R243_DEG]> = par::map_range(R243_NUM_PRIMES * s.kappa_0, 1, |ru| {
        let r = ru / s.kappa_0;
        let u = ru % s.kappa_0;
        let pr = R243_PRIMES[r] as i64;
        let mut acc = [Fp::ZERO; NTT512_LEN];
        for j in 0..s.n_col {
            let f_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(f_by_col[j][ru][k] as i64));
            let f_ntt = fp_poly162_to_ntt512(&f_fp);
            let zj = &z_ntt512[j];
            for slot in 0..NTT512_LEN {
                acc[slot] += f_ntt[slot] * zj[slot];
            }
        }
        for i in 0..s.m_rows {
            let t_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(commit.tier0[i][r][u][k] as i64));
            let t_ntt = fp_poly162_to_ntt512(&t_fp);
            let ci = &c_ntt512[i];
            for slot in 0..NTT512_LEN {
                acc[slot] -= ci[slot] * t_ntt[slot];
            }
        }
        let diff_fp = fp_ntt512_reduce_phi243(&acc);
        core::array::from_fn(|k| {
            let d = centered_fp(diff_fp[k]);
            debug_assert_eq!(d % pr, 0, "CRT residual not divisible by p_{r}: {d}");
            d / pr
        })
    });
    let mut flat_h = Vec::with_capacity(R243_NUM_PRIMES * s.kappa_0 * R243_DEG);
    for blk in &h_blocks {
        flat_h.extend_from_slice(blk);
    }
    let g_h = decompose_scalars_into_ring71(&flat_h, s.b_h, s.d_h, s.rings_gh());

    // 7. Pack `W_1 = (z || g_t || blinders || g_m || g_h)` and run `Ring71 OuterLab`.
    let mut flat_z = Vec::with_capacity(s.n_col * R243_DEG);
    for zp in &z_polys {
        flat_z.extend_from_slice(zp);
    }
    let z_rings = pack_signed_into_ring71(&flat_z, s.rings_z());
    let mut w1 = Vec::with_capacity(s.w1_len());
    w1.extend(z_rings);
    w1.extend_from_slice(&commit.g_t);
    w1.extend_from_slice(&commit.blinders);
    w1.extend_from_slice(&commit.g_m);
    w1.extend(g_h);
    debug_assert_eq!(w1.len(), s.w1_len());

    let plan = &params.inner.lab_plan;
    let crs = &params.inner.lab_crs;
    let tr = t.inner_mut();
    let committed = commit_round0(crs, plan, tr, w1);
    let (jl0, ws0) = prove_round0_jl(plan, tr, &committed, |tr_inner| {
        build_round0_extra_traces(params, &c_rows, &beta_col, &blinded_parity, tr_inner)
    })?;

    let alpha0 = sample_uniform71(tr, b"labinius71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|copy| sample_deg2_71(tr, b"labinius71/jl_gamma", &[copy as u8]));
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) =
        build_round0_aggregated_lane(params, &commit.root, &alpha0, &gammas0, &ws0, &jl0.trace_elems, padded_len);
    let outer_lab = prove_after_round0_jl(crs, plan, tr, committed, jl0, lane0, rhs0)?;

    Ok(SpineLaBinius71Proof {
        root: commit.root.clone(),
        batch,
        ring_switch,
        row_evals,
        blinded_parity,
        row_fold_nonce,
        outer_lab,
    })
}

// ================================================================================================
// Section 8: Public Low-Level Functions & High-Level `SpineLaBinius71Prover` / `Verifier`
// ================================================================================================

/// Commit a `dsig-spine` [`Bits`] table under [`SpineLaBinius71Params`] using `rng` and bind
/// parameters and root commitment into `t` before any coprocessor runs.
pub fn commit_spine_labinius71(
    params: &SpineLaBinius71Params,
    table: &Bits<'_>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71CommitState, LaBinius71Error> {
    params.check()?;
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    let state = commit_table_internal(params, table.words, rng);
    t.absorb(LABEL_PARAMS, &params.descriptor());
    t.absorb(LABEL_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// [`commit_spine_labinius71`] seeded from the OS CSPRNG (`XofRng::from_os()`).
pub fn commit_spine_labinius71_os(
    params: &SpineLaBinius71Params,
    table: &Bits<'_>,
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71CommitState, LaBinius71Error> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    commit_spine_labinius71(params, table, &mut rng, t)
}

/// Verifier-side binding matching [`commit_spine_labinius71`]: call before running coprocessors.
pub fn bind_spine_labinius71(
    params: &SpineLaBinius71Params,
    root: &AkitaCommitment,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if root.rank() != params.shape.kappa_root {
        return Err(LaBinius71Error::Shape);
    }
    t.absorb(LABEL_PARAMS, &params.descriptor());
    t.absorb(LABEL_ROOT, &root.to_wire_bytes());
    Ok(())
}

/// Discharge an arbitrary non-empty slice of `dsig-spine` [`Claim`]s against a committed
/// [`SpineLaBinius71CommitState`] on the shared [`BinTranscript`].
///
/// Consumes `commit` by value (matching [`SpineLaBinius71Prover::open`]) so the commit-time
/// one-time parity mask `mask_raw` cannot be reused across two openings.
pub fn prove_spine_labinius71(
    params: &SpineLaBinius71Params,
    table: &Bits<'_>,
    commit: SpineLaBinius71CommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71Proof, LaBinius71Error> {
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    prove_core(params, table.words, None, false, &commit, claims, t)
}

/// Adversarial test helper: run the prover with explicit raw `R_243` leaf polynomials (allowing
/// nonzero entries in coefficients `128..162`) against `commit` and `words`.
///
/// Consumes `commit` by value so `mask_raw` is single-use.
pub fn prove_spine_labinius71_raw_leaves(
    params: &SpineLaBinius71Params,
    words: &[u64],
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    use_raw_in_ring_switch: bool,
    commit: SpineLaBinius71CommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SpineLaBinius71Proof, LaBinius71Error> {
    prove_core(params, words, Some(raw_leaves), use_raw_in_ring_switch, &commit, claims, t)
}

/// Verify a [`SpineLaBinius71Proof`] discharging `claims` against `expected_root` on the shared
/// [`BinTranscript`].
pub fn verify_spine_labinius71(
    params: &SpineLaBinius71Params,
    expected_root: &AkitaCommitment,
    claims: &[Claim],
    proof: &SpineLaBinius71Proof,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if &proof.root != expected_root {
        return Err(LaBinius71Error::RootMismatch);
    }
    let s = &params.shape;
    if claims.is_empty()
        || proof.root.rank() != s.kappa_root
        || proof.row_evals.len() != s.m_rows
        || proof.row_fold_nonce >= CHAL71_MAX_TRIALS
        || !proof.ring_switch.final_val.is_canonical()
        || proof.ring_switch.rounds.iter().any(|r| !r[0].is_canonical() || !r[1].is_canonical())
        || proof.row_evals.iter().any(|e| !e.is_canonical())
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb(LABEL_OPEN, &params.descriptor());
    t.absorb(LABEL_OPEN, &proof.root.to_wire_bytes());

    // 1. Verify claim batching sumcheck over `GF(2^320)`.
    let (r_point, v_val) = verify_batch(claims, &proof.batch, t)?;

    // 2. Verify `[DP24]` ring-switching (`O(N)` tensor verifier).
    let (s_point, w_star) = verify_ring_switch(&r_point, v_val, &proof.ring_switch, t)?;
    let beta_col = gf162_eq_table(&s_point[..s.l_col]);
    let alpha_row = gf162_eq_table(&s_point[s.l_col..]);

    // 3. Check `sum_{i < m_rows} alpha_row[i] * Y_i == w_star in GF(2^162)`.
    let row_sum = alpha_row
        .iter()
        .zip(&proof.row_evals)
        .fold(Gf162::ZERO, |acc, (&a, &y)| acc.add(a.mul(y)));
    if row_sum != w_star {
        return Err(LaBinius71Error::RowEvalMismatch);
    }
    t.absorb(LABEL_ROW_EVALS, &pack_gf162_slice(&proof.row_evals));

    // 4. Derive Tier-0 row-folding challenges `c_0..c_{m_rows-1} in C_243`.
    t.inner_mut().absorb(LABEL_ROW_FOLD_NONCE, &[proof.row_fold_nonce]);
    let c_rows: Vec<[i8; R243_DEG]> = (0..s.m_rows).map(|i| sample_r243_chal(t.inner_mut(), i)).collect();

    // 5. Check blinded parity range and exact parity against `Y_fold = sum_i (c_i mod 2) * Y_i`.
    let y_fold = c_rows
        .iter()
        .zip(&proof.row_evals)
        .fold(Gf162::ZERO, |acc, (c, &y)| acc.add(chal_to_gf162(c).mul(y)));
    let max_abs_p = s.p_max_honest + 2 * BRIDGE_MASK_MAX;
    for (k, &pk) in proof.blinded_parity.iter().enumerate() {
        if pk < -max_abs_p || pk > max_abs_p {
            return Err(LaBinius71Error::ParityRange);
        }
        if ((pk & 1) as u64) != y_fold.bit(k) {
            return Err(LaBinius71Error::ParityMismatch);
        }
    }
    t.absorb(LABEL_PARITY, &pack_blinded_parity(&proof.blinded_parity));

    // 6. Verify Tier-1 `Ring71 OuterLab` with merged CRT + parity `ExtraTrace` checks.
    let plan = &params.inner.lab_plan;
    let crs = &params.inner.lab_crs;
    let tr = t.inner_mut();
    absorb_round0_commit(plan, tr, &proof.outer_lab)?;
    let ws0 = verify_round0_jl(plan, tr, &proof.outer_lab.rounds[0].jl, |tr_inner| {
        build_round0_extra_traces(params, &c_rows, &beta_col, &proof.blinded_parity, tr_inner)
    })?;

    let alpha0 = sample_uniform71(tr, b"labinius71/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|copy| sample_deg2_71(tr, b"labinius71/jl_gamma", &[copy as u8]));
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) = build_round0_aggregated_lane(
        params,
        &proof.root,
        &alpha0,
        &gammas0,
        &ws0,
        &proof.outer_lab.rounds[0].jl.trace_elems,
        padded_len,
    );
    verify_after_round0_jl(crs, plan, tr, lane0, rhs0, &proof.outer_lab)?;
    Ok(())
}

/// High-level `dsig-spine` prover driver backed by [`SpineLaBinius71Proof`].
pub struct SpineLaBinius71Prover {
    params: SpineLaBinius71Params,
    layout: Layout,
    words: Vec<u64>,
    commit: SpineLaBinius71CommitState,
    claims: Vec<Claim>,
    runs: usize,
}

impl SpineLaBinius71Prover {
    /// Commit `words` (`layout.words()` long), bind `statement` and the root commitment into `t`.
    pub fn commit(
        params: SpineLaBinius71Params,
        layout: Layout,
        words: Vec<u64>,
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars || words.len() != layout.words() {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb(LABEL_STATEMENT, statement);
        let bits = Bits { layout: &layout, words: &words };
        let commit = commit_spine_labinius71(&params, &bits, rng, t)?;
        Ok(Self { params, layout, words, commit, claims: Vec::new(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn root(&self) -> &AkitaCommitment {
        self.commit.root()
    }

    pub fn commit_state(&self) -> &SpineLaBinius71CommitState {
        &self.commit
    }

    /// Run a transparent `dsig-spine` coprocessor on the shared table and record its claims.
    pub fn run<C: CoProver>(&mut self, co: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, C::Error> {
        t.absorb(LABEL_RUN, &(self.runs as u64).to_le_bytes());
        self.runs += 1;
        let bits = Bits { layout: &self.layout, words: &self.words };
        let (proof, claims) = co.prove(&bits, rng, t)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Append additional externally produced claims (for example from a wiring check).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>) {
        self.claims.extend(claims);
    }

    /// Discharge all collected claims into one compressed [`SpineLaBinius71Proof`].
    pub fn open(self, t: &mut BinTranscript) -> Result<SpineLaBinius71Proof, LaBinius71Error> {
        let bits = Bits { layout: &self.layout, words: &self.words };
        prove_spine_labinius71(&self.params, &bits, self.commit, &self.claims, t)
    }
}

/// High-level `dsig-spine` verifier driver matching [`SpineLaBinius71Prover`].
pub struct SpineLaBinius71Verifier {
    params: SpineLaBinius71Params,
    layout: Layout,
    root: AkitaCommitment,
    claims: Vec<Claim>,
    runs: usize,
}

impl SpineLaBinius71Verifier {
    /// Bind `statement` and `root` into `t` before running coprocessor verifiers.
    pub fn new(
        params: SpineLaBinius71Params,
        layout: Layout,
        root: &AkitaCommitment,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb(LABEL_STATEMENT, statement);
        bind_spine_labinius71(&params, root, t)?;
        Ok(Self { params, layout, root: root.clone(), claims: Vec::new(), runs: 0 })
    }

    pub fn root(&self) -> &AkitaCommitment {
        &self.root
    }

    /// Verify one transparent coprocessor proof and record its returned claims.
    pub fn run<C: CoVerifier>(&mut self, co: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), C::Error> {
        t.absorb(LABEL_RUN, &(self.runs as u64).to_le_bytes());
        self.runs += 1;
        let claims = co.verify(&self.layout, proof, t)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Append additional externally verified claims.
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>) {
        self.claims.extend(claims);
    }

    /// Verify `opening` against the bound root and every recorded claim.
    pub fn finish(self, opening: &SpineLaBinius71Proof, t: &mut BinTranscript) -> Result<(), LaBinius71Error> {
        if opening.root != self.root {
            return Err(LaBinius71Error::RootMismatch);
        }
        verify_spine_labinius71(&self.params, &self.root, &self.claims, opening, t)
    }
}

/// Direct `GF(2^320)` MLE evaluation helper for unit tests and diagnostics.
#[cfg(test)]
fn _eval_table(words: &[u64], point: &[BinExt]) -> BinExt {
    mle_eval_bits(words, point)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn gf162_field_laws_rabin_irreducibility_and_packing() {
        // Verify Rabin irreducibility of X^162 + X^81 + 1 over GF(2):
        // 162 = 2 * 3^4 -> X^(2^162) == X, while X^(2^81) != X and X^(2^54) != X.
        let x = Gf162([2, 0, 0]);
        let mut cur = x;
        for step in 1..=162 {
            cur = cur.square();
            if step == 54 || step == 81 {
                assert_ne!(cur, x, "Phi_243 reducible at step {step}");
            }
        }
        assert_eq!(cur, x);
        assert_eq!(Gf162::ONE.mul_x(), x);

        let mut rng = SplitMix64::new(0x162_0001);
        let mut elems = Vec::new();
        for _ in 0..64 {
            let a = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let b = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let c = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            assert_eq!(a.mul(b), b.mul(a));
            assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
            assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
            assert_eq!(a.mul(x), a.mul_x());
            elems.push(a);
        }
        let packed = pack_gf162_slice(&elems);
        assert_eq!(unpack_gf162_slice(elems.len(), &packed).unwrap(), elems);
        assert!(unpack_gf162_slice(elems.len(), &packed[..packed.len() - 1]).is_none());
        // Odd count (5 * 162 = 810 bits -> 6 unused pad bits in the last byte) must reject nonzero pad bits.
        let odd = pack_gf162_slice(&elems[..5]);
        let mut bad_odd = odd.clone();
        *bad_odd.last_mut().unwrap() |= 0x80;
        assert!(unpack_gf162_slice(5, &bad_odd).is_none());
    }

    #[test]
    fn r243_162_slot_radix3_ntt_matches_schoolbook_all_primes() {
        let mut rng = SplitMix64::new(0x243_0002);
        for r in 0..R243_NUM_PRIMES {
            let p = R243_PRIMES[r];
            let p64 = p as u64;
            for _ in 0..16 {
                let a: [u16; R243_DEG] = core::array::from_fn(|_| (rng.next_u64() % p64) as u16);
                let b: [u16; R243_DEG] = core::array::from_fn(|_| (rng.next_u64() % p64) as u16);
                let fa = ntt162_forward(r, &a);
                let fb = ntt162_forward(r, &b);
                assert_eq!(ntt162_inverse(r, &fa), a);
                let fc: [u16; R243_DEG] = core::array::from_fn(|s| ((fa[s] as u64 * fb[s] as u64) % p64) as u16);
                let got = ntt162_inverse(r, &fc);

                let mut h = [0u64; R243_IDX];
                for i in 0..R243_DEG {
                    for j in 0..R243_DEG {
                        h[(i + j) % R243_IDX] += a[i] as u64 * b[j] as u64;
                    }
                }
                let mut want = [0u16; R243_DEG];
                for k in 0..81 {
                    let top = h[k + 162] % p64;
                    want[k] = ((h[k] % p64 + p64 - top) % p64) as u16;
                    want[k + 81] = ((h[k + 81] % p64 + p64 - top) % p64) as u16;
                }
                assert_eq!(got, want, "NTT mismatch for prime index {r} (p={p})");
            }
        }
    }

    #[test]
    fn fp61_transpose_mul_phi243_is_exact_adjoint() {
        let mut rng = SplitMix64::new(0x512_0003);
        for _ in 0..32 {
            let theta = rng.fp();
            let th81 = theta.pow(81);
            let phi243 = Fp::ONE + th81 + th81 * th81;
            let a: [Fp; R243_DEG] = core::array::from_fn(|_| rng.fp());
            let x: [Fp; R243_DEG] = core::array::from_fn(|_| rng.fp());
            let a_ntt = fp_poly162_to_ntt512(&a);
            let x_ntt = fp_poly162_to_ntt512(&x);
            let prod_ntt: [Fp; NTT512_LEN] = core::array::from_fn(|s| a_ntt[s] * x_ntt[s]);
            let ax = fp_ntt512_reduce_phi243(&prod_ntt);
            let mut lhs = Fp::ZERO;
            let mut pw = Fp::ONE;
            for &y in &ax {
                lhs += pw * y;
                pw *= theta;
            }

            let ta = transpose_mul_phi243_geom(theta, phi243, &a);
            let rhs: Fp = ta.iter().zip(&x).map(|(&v, &xi)| v * xi).sum();
            assert_eq!(lhs, rhs);
        }
    }

    #[test]
    fn tensor_ring_switch_weight_matches_direct_mle_and_verifies() {
        let bit_vars = 12usize;
        let mut rng = SplitMix64::new(0x1234_5678);
        let words: Vec<u64> = (0..(1usize << (bit_vars - 6))).map(|_| rng.next_u64()).collect();
        let mut tr = BinTranscript::new(b"rs-unit-test");
        let r = tr.challenge_exts(bit_vars);
        let v = _eval_table(&words, &r);

        let n_leaves = 1usize << (bit_vars - R243_LEAF_LOG2);
        let leaves: Vec<Gf162> = (0..n_leaves).map(|i| Gf162::from_128_bits(words[2 * i], words[2 * i + 1])).collect();

        let mut tp = BinTranscript::new(b"rs-unit");
        let (proof, s_pt) = prove_ring_switch_with_leaves(&leaves, &r, &mut tp);

        let mut tv = BinTranscript::new(b"rs-unit");
        let (v_s, v_val) = verify_ring_switch(&r, v, &proof, &mut tv).unwrap();
        assert_eq!(v_s, s_pt);
        let eq_s = gf162_eq_table(&v_s);
        let direct_w = eq_s.iter().zip(&leaves).fold(Gf162::ZERO, |acc, (&e, &w)| acc.add(e.mul(w)));
        assert_eq!(v_val, direct_w);

        // Also check direct tensor weight identity against full sum.
        let lambda = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
        let eq_hi = bin_eq_table(&r[R243_LEAF_LOG2..]);
        let lut = build_lambda_byte_lut(lambda);
        let direct_a = eq_s
            .iter()
            .zip(&eq_hi)
            .fold(Gf162::ZERO, |acc, (&es, &eh)| acc.add(es.mul(eval_lambda_lin(eh, &lut))));
        assert_eq!(eval_ring_switch_weight_tensor(&r[R243_LEAF_LOG2..], &v_s, lambda), direct_a);

        // Roundtrip wire encoding.
        let enc = proof.to_bytes();
        assert_eq!(RingSwitchProof::from_bytes(bit_vars, &enc).unwrap(), proof);
        assert!(RingSwitchProof::from_bytes(bit_vars, &enc[..enc.len() - 1]).is_none());
    }

    #[test]
    fn shape_meets_core_svp_delta0_across_all_scales() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            for nv in [12usize, 16, 18, 20, 22, 24] {
                let shape = SpineLaBinius71Shape::with_tier(nv, tier).unwrap();
                let d0_t0 = root_hermite_delta0_ring243(shape.beta_t0_sq, shape.kappa_0);
                let d0_rt = root_hermite_delta0_ring71(shape.beta_root_sq, shape.kappa_root);
                assert!(d0_t0 <= tier.max_delta0_f64(), "tier={tier:?} nv={nv} t0 d0={d0_t0}");
                assert!(d0_rt <= tier.max_delta0_f64(), "tier={tier:?} nv={nv} root d0={d0_rt}");
                assert!(2 * ceil_sqrt(shape.beta_t0_sq) < R243_Q);
                let plan = OuterLabPlan::build_for_tier(shape.w1_len(), shape.w1_bound_sq, tier).unwrap();
                for rp in &plan.rounds {
                    assert!(root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a) <= tier.max_delta0_f64());
                    if rp.rank_o > 0 {
                        assert!(root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o) <= tier.max_delta0_f64());
                    }
                }
            }
        }
    }
}
