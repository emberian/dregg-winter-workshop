//! 2-tier `LaBinius` (`R_243 = Z[X]/(X^162 + X^81 + 1)`) -> `Ring71` `OuterLab` hybrid spine
//! compressor (`labinius71.rs`).
//!
//! Replaces the `Ring71` bit-table commitment, degree-3 `ZeroCheck::Bool`, and `O(2^N)` parity
//! bridge of [`crate::wrap::SlabOuterLabProver`] with a 2-tier inert-2 cyclotomic lattice hierarchy:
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
//!    - Coprocessor claims are batched to one `T~(r) = v in GF(2^320)` via [`dsig_slab::claim_batch`].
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
//!      post-64-trial soundness error `64 / |C_243| = 2^-129.60`. This is one term of the
//!      `Standard128` union bound; the complete sum over every row-fold, `OuterLab`, JL, trace and
//!      batching term is `dsig_lattice_pcs::ring71::slb_soundness_terms` (`< 2^-128.64`).
//!    - **One-time parity mask discipline:** [`prove_slab_labinius71`] and
//!      [`SlabLaBinius71Prover::open`] consume [`SlabLaBinius71CommitState`] by value so the
//!      commit-time `mask_raw` cannot be opened twice.
//!    - One `Ring71` `OuterLab` proof opens `root = B * (g_t || blinders || g_m)` and proves both
//!      the prime-by-prime CRT equations `F^{(r)} z - sum c_i t_i^{(r)} = p_r h^{(r)}` and the
//!      blinded parity inner product `<z, beta_hat> + 2 m = P'` **without wraparound modulo `p_61`
//!      or `q`** (merged into round 0's `JL_COPIES = 3` trace rings with independent random scalars
//!      at zero extra wire bytes).

use std::collections::HashMap;
use std::sync::{Arc, Mutex, OnceLock};

use dsig_binfield::clmul::clmul_u64;
use dsig_binfield::poly::{
    StreamingEq, eq_eval as bin_eq_eval, eq_table as bin_eq_table, fold as bin_fold,
};
#[cfg(test)]
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};
use dsig_lattice_pcs::commit::OuterLab71Commitment;
use dsig_lattice_pcs::jl::{JL_COPIES, ProveError, TailError, ceil_sqrt, jl_proven_sq};
use dsig_lattice_pcs::lnp_lite::{
    LnpLiteCrs, LnpLiteProof, LnpLiteShape, LnpLiteStats, LnpSegment, LnpStatement,
    lnp_lite_projection_modulus, lnp_lite_proven_sq, prove_lnp_lite, verify_lnp_lite,
};
use dsig_lattice_pcs::mlwe_hiding::mlwe_hiding_min_blinders;
use dsig_lattice_pcs::outer_lab::{
    ExtraTrace, OuterLabCrs, OuterLabPlan, OuterLabProof, absorb_round0_commit, commit_round0,
    estimate_outer_lab_bytes, pack_l2_witness, prove_after_round0_jl, prove_round0_jl,
    unpack_l2_witness, verify_after_round0_jl, verify_round0_jl,
};
use dsig_lattice_pcs::params::{BRIDGE_MASK_MAX, decomp_limbs_for_bits};
use dsig_lattice_pcs::ring71::{
    CHAL71_MAX_TRIALS, DEG71, NTT71_LEN, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt,
    SecurityTier, add_mul_deg2_acc, ceil_log2_x8, centered_fp, digit_pow2, dot71, fp_from_signed,
    fp_from_small, mul_deg2_71, root_hermite_delta0_ring71, sample_deg2_71, sample_uniform71,
    shoup_mul_exact, shoup_mul_lazy, shoup_precomp, sis_rank_ring71_for_tier, TWO_P, canon_4p,
};
use dsig_slab::hidden::{
    Coprocessor, Hid, HiddenProof, HiddenShape, run_coprocessor_prover, run_coprocessor_verifier,
};
use dsig_slab::zk::ZkSlabError;
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout};

use dsig_slab::claim_batch::{
    BoundClaims, ClaimBatchError, ClaimBatchProof, prove_claim_batch, prove_claim_batch_bound,
    verify_claim_batch, verify_claim_batch_bound,
};

/// Canonical 4-byte wire magic prefix for [`SlabLaBinius71Proof::to_bytes`].
pub const SLAB_LABINIUS71_MAGIC: [u8; 4] = *b"SLB1";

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
// `PHI243_REDUCED_WEIGHTS`: since `X^162 = -X^81 - 1`, `X^{162 + t} = -X^{81 + t} - X^t` for
// `t < 81` and `X^{162 + t} = X^{t - 81}` for `t >= 81`, so coefficient `k` of `a * b mod Phi_243`
// is `sum_j b_j w_{k, j}` with `w_{k, j} = a_{k - j}` for `j <= k` and
// `w_{k, j} = -a_{162 + k - j} + a_{243 + k - j}` (second term only when `j > k + 81`) for `j > k`.
// Each index of `a` enters at most once through each of the two shifted copies, so: for
// `a in {0, 1}^162`, `|w| <= 1` (Cauchy-Schwarz factor `sqrt(162)` per column, behind `cs_col`);
// for `|a_i| <= A`, `|w| <= 2A <= p_max` for `A = (p_r - 1) / 2` (behind `p_max * cs_col` in
// `crt_wrap`); for a weight-`w` challenge, `sum_j w_{k, j}^2 <= 2 * 46 + 2 * 46 = 4 * 46` (behind
// `cs_row_chal`) and `sum_j |w_{k, j}| <= 2 * 46` (behind the `46 m` term of `h_inf_honest`).
/// Canonical-embedding geometry factor squared for `Phi_243`: `(3^(1/4))^2 = sqrt(3) < 1.7321`.
const PHI243_SIS_GEOMETRY_SQ: (u128, u128) = (17_321, 10_000);

/// Weight of every Tier-0 row-folding challenge `c_i in C_243`:
/// `23` coefficients `+1` and `23` coefficients `-1` alternating on sorted support positions, so
/// `|C_243| = C(162, 46) ~ 2^135.60`, every `c_i != c'_i` has distinct support hence
/// `(c_i - c'_i) mod 2 != 0` in `GF(2^162)`, and `c_i(1) = 0` (zero DC bias).
/// Accounting for `CHAL71_MAX_TRIALS = 64` (6 bits of grinding on `row_fold_nonce`), the
/// parity-binding soundness error is `64 / C(162, 46) ~ 2^-129.60`, the `row_fold` term of
/// `dsig_lattice_pcs::ring71::slb_soundness_terms`.
pub const R243_CHAL_WEIGHT: usize = 46;
/// Signed bit-width of each of the `162` blinded parity integers `P'_k = P_k + 2 * m_k`.
pub const BLINDED_PARITY_BITS: usize = 34;

const HALF_P61: u128 = ((P - 1) / 2) as u128;
const GF162_TOP_MASK: u64 = (1u64 << 34) - 1;
const MIN_BIT_VARS: usize = 10;
const MAX_BIT_VARS: usize = 26;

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

    /// Multiplicative inverse in `GF(2^162)` (`None` iff `self == ZERO`), via `a^(2^162 - 2)`.
    pub fn inverse(self) -> Option<Self> {
        if self == Self::ZERO {
            return None;
        }
        #[inline]
        fn sq_n(mut x: Gf162, n: usize) -> Gf162 {
            for _ in 0..n {
                x = x.square();
            }
            x
        }
        let p1 = self;
        let p2 = sq_n(p1, 1).mul(p1);
        let p4 = sq_n(p2, 2).mul(p2);
        let p8 = sq_n(p4, 4).mul(p4);
        let p16 = sq_n(p8, 8).mul(p8);
        let p32 = sq_n(p16, 16).mul(p16);
        let p64 = sq_n(p32, 32).mul(p32);
        let p128 = sq_n(p64, 64).mul(p64);
        let p160 = sq_n(p128, 32).mul(p32);
        let p161 = sq_n(p160, 1).mul(p1);
        Some(p161.square())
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
    let w0 = t.draw_word();
    let w1 = t.draw_word();
    let w2 = t.draw_word() & GF162_TOP_MASK;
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

/// Pack `162` signed integers in `[-2^(bits-1), 2^(bits-1))` tightly.
fn pack_signed_162(vals: &[i64; R243_DEG], bits: usize) -> Vec<u8> {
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

fn unpack_signed_162(bytes: &[u8], bits: usize) -> Option<[i64; R243_DEG]> {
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

/// Pack signed integers in `[-2^(BLINDED_PARITY_BITS-1), 2^(BLINDED_PARITY_BITS-1))` tightly.
fn pack_blinded_parity(vals: &[i64; R243_DEG]) -> Vec<u8> {
    pack_signed_162(vals, BLINDED_PARITY_BITS)
}

fn unpack_blinded_parity(bytes: &[u8]) -> Option<[i64; R243_DEG]> {
    unpack_signed_162(bytes, BLINDED_PARITY_BITS)
}

/// Multiply a `GF(2^64)` element by `X` modulo `X^64 + X^4 + X^3 + X + 1`.
#[inline(always)]
const fn gf64_mul_x(w: u64) -> u64 {
    let top = (w >> 63) & 1;
    (w << 1) ^ (0u64.wrapping_sub(top) & 0x1b)
}

/// Multiply a `BinExt = GF(2^64)[Y] / (Y^5 + Y^2 + 1)` element by `Y`.
#[inline(always)]
const fn binext_mul_y(e: BinExt) -> BinExt {
    let [c0, c1, c2, c3, c4] = e.0;
    BinExt([c4, c0, GF2_64(c1.0 ^ c4.0), c2, c3])
}

/// Multiply a `BinExt` element by `X` (the `GF(2^64)` generator) across all 5 limbs.
#[inline(always)]
const fn binext_mul_x(e: BinExt) -> BinExt {
    BinExt([
        GF2_64(gf64_mul_x(e.0[0].0)),
        GF2_64(gf64_mul_x(e.0[1].0)),
        GF2_64(gf64_mul_x(e.0[2].0)),
        GF2_64(gf64_mul_x(e.0[3].0)),
        GF2_64(gf64_mul_x(e.0[4].0)),
    ])
}

#[inline(always)]
const fn binext_bit(e: BinExt, t: usize) -> u64 {
    (e.0[t >> 6].0 >> (t & 63)) & 1
}

fn sample_signed_162(rng: &mut XofRng, max_abs: i64) -> [i64; R243_DEG] {
    let span = (2 * max_abs as u64) + 1;
    let threshold = span.wrapping_neg() % span;
    core::array::from_fn(|_| loop {
        let x = rng.next_u64();
        if x >= threshold {
            break (x % span) as i64 - max_abs;
        }
    })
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
    t.absorb_words(LABEL_RS_LAMBDA, &[]);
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
        t.absorb_header(LABEL_RS_ROUND, &pack_gf162_slice(&msg));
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
    t.absorb_header(LABEL_RS_FINAL, &pack_gf162_slice(&[final_val]));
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
    t.absorb_words(LABEL_RS_LAMBDA, &[]);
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
        t.absorb_header(LABEL_RS_ROUND, &pack_gf162_slice(&msg));
        let ch = challenge_gf162(t);
        claim = gf162_round_eval(claim, msg, ch);
        s_point.push(ch);
    }

    let a_at = eval_ring_switch_weight_tensor(&r[R243_LEAF_LOG2..], &s_point, lambda);
    if claim != proof.final_val.mul(a_at) {
        return Err(LaBinius71Error::RingSwitchFinalCheck);
    }
    t.absorb_header(LABEL_RS_FINAL, &pack_gf162_slice(&[proof.final_val]));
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
pub struct SlabLaBinius71Shape {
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

impl SlabLaBinius71Shape {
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
        // `|<z, beta_col>_k| <= sqrt(162 n_col) ||z||_2`: see `PHI243_REDUCED_WEIGHTS`.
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
    shape: SlabLaBinius71Shape,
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
pub struct SlabLaBinius71Params {
    pub bit_vars: usize,
    pub shape: SlabLaBinius71Shape,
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
    let shape = SlabLaBinius71Shape::with_tier(bit_vars, tier)?;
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

impl SlabLaBinius71Params {
    /// Cached parameters for the table of a `dsig-slab` [`Layout`], at `tier`.
    pub fn for_layout_with_tier(layout: &Layout, tier: SecurityTier) -> Option<Self> {
        Self::with_tier(layout.bit_vars(), tier)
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
        out.extend_from_slice(&SLAB_LABINIUS71_MAGIC);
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

/// Byte breakdown of a canonical [`SlabLaBinius71Proof`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabLaBinius71Bytes {
    pub magic: usize,
    pub root: usize,
    pub batch: usize,
    pub ring_switch: usize,
    pub row_evals: usize,
    pub blinded_parity: usize,
    pub row_fold_nonce: usize,
    pub outer_lab: usize,
}

impl SlabLaBinius71Bytes {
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

/// Compressed 2-tier `LaBinius (R_243)` -> `Ring71 OuterLab` proof discharging `dsig-slab` claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabLaBinius71Proof {
    pub root: OuterLab71Commitment,
    pub batch: ClaimBatchProof,
    pub ring_switch: RingSwitchProof,
    pub row_evals: Vec<Gf162>,
    pub blinded_parity: [i64; R243_DEG],
    pub row_fold_nonce: u8,
    pub outer_lab: OuterLabProof,
}

/// Errors returned by `SlabLaBinius71` commitment, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LaBinius71Error {
    Shape,
    /// Opening proof carries a commitment root different from the verifier's bound root.
    RootMismatch,
    Batch(ClaimBatchError),
    RingSwitchLowCheck,
    RingSwitchFinalCheck,
    RowEvalMismatch,
    ParityRange,
    ParityMismatch,
    /// The `SLBZ` parity-mask rejection sampling rejected this opening (probability
    /// `<= 2^-ZK_PARITY_ABORT_LOG2` for an honest prover); re-commit and prove again.
    ParityMaskRejected,
    /// `SLBZ`: the single (witness-independent) Tier-0 row-fold challenge gave `||z||_2^2 > b_z_sq`;
    /// re-commit and prove again (no nonce search, so the published challenges are not selected).
    RowFoldRejected,
    /// `SLBZ`: the `W_1` witness exceeds a declared `LNP-Lite` segment or `l_2` bound.
    LnpWitnessBound,
    Tail(TailError),
    Proving(ProveError),
    /// `SLBA`: the submission or transcript of batch client `index` failed with `err`.
    Client { index: usize, err: Box<LaBinius71Error> },
}

impl From<ClaimBatchError> for LaBinius71Error {
    fn from(e: ClaimBatchError) -> Self {
        Self::Batch(e)
    }
}

impl From<TailError> for LaBinius71Error {
    fn from(e: TailError) -> Self {
        Self::Tail(e)
    }
}

impl From<dsig_lattice_pcs::lnp_lite::LnpError> for LaBinius71Error {
    fn from(e: dsig_lattice_pcs::lnp_lite::LnpError) -> Self {
        use dsig_lattice_pcs::lnp_lite::LnpError;
        match e {
            LnpError::Shape => Self::Shape,
            LnpError::WitnessBound => Self::LnpWitnessBound,
            LnpError::Prove(p) => Self::Proving(p),
        }
    }
}

impl From<ProveError> for LaBinius71Error {
    fn from(e: ProveError) -> Self {
        Self::Proving(e)
    }
}

impl SlabLaBinius71Proof {
    pub fn bytes(&self, params: &SlabLaBinius71Params) -> SlabLaBinius71Bytes {
        SlabLaBinius71Bytes {
            magic: SLAB_LABINIUS71_MAGIC.len(),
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
    pub fn to_bytes(&self, params: &SlabLaBinius71Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&SLAB_LABINIUS71_MAGIC);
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

    /// Decode a canonical [`SlabLaBinius71Proof`]; returns `None` on bad magic, invalid params,
    /// non-canonical padding bits, bad nonce, truncation, or trailing bytes.
    pub fn from_bytes(params: &SlabLaBinius71Params, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let (magic, rest) = bytes.split_at_checked(SLAB_LABINIUS71_MAGIC.len())?;
        if magic != SLAB_LABINIUS71_MAGIC {
            return None;
        }
        let (root_b, rest) = rest.split_at_checked(params.shape.commit_wire_bytes())?;
        let root = OuterLab71Commitment::from_wire_bytes(params.shape.kappa_root, root_b)?;
        let (batch_b, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * BIN_EXT_BYTES)?;
        let batch = ClaimBatchProof::from_bytes(params.bit_vars, batch_b)?;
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
fn sample_r243_chal<T: WordChannel>(tr: &mut T, row_idx: usize) -> [i8; R243_DEG] {
    // The row index is 4 bytes, not a word.
    tr.absorb_bytes(LABEL_ROW_FOLD_CHAL, &(row_idx as u32).to_le_bytes());
    let mut mask = [false; R243_DEG];
    let mut placed = 0usize;
    while placed < R243_CHAL_WEIGHT {
        let pos = (tr.draw_word() & 0xff) as usize;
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
///
/// Every internal field (including the one-time parity mask `mask_raw`) is strictly private and
/// non-`Clone` so callers cannot extract or reuse the commitment's parity mask across two openings.
pub struct SlabLaBinius71CommitState {
    /// Tier-0 centered row commitments `[row][prime][u][coeff]` in `(-p_r/2, p_r/2]`.
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    /// Decomposed digits of `tier0` packed into `Ring71Coeff` rings.
    g_t: Vec<Ring71Coeff>,
    /// Short `Ring71Coeff` blinders for `root`.
    blinders: Vec<Ring71Coeff>,
    /// Raw signed parity masks `m[0..162]` in `[-BRIDGE_MASK_MAX, BRIDGE_MASK_MAX]`.
    mask_raw: [i64; R243_DEG],
    /// Decomposed digits of `mask_raw` packed into `Ring71Coeff` rings.
    g_m: Vec<Ring71Coeff>,
    /// Compact `Ring71` root commitment `B * (g_t || blinders || g_m)`.
    root: OuterLab71Commitment,
    /// Exact count of nonzero bit additions performed in Tier-0 leaf commitment (`0` muls!).
    tier0_adds: usize,
}

impl SlabLaBinius71CommitState {
    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    pub fn tier0_adds(&self) -> usize {
        self.tier0_adds
    }
}

fn finish_root_from_tier0(
    params: &SlabLaBinius71Params,
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    mask_raw: [i64; R243_DEG],
    blinder_seed: [u8; 32],
    tier0_adds: usize,
) -> SlabLaBinius71CommitState {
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
    SlabLaBinius71CommitState {
        tier0,
        g_t,
        blinders,
        mask_raw,
        g_m,
        root: OuterLab71Commitment(root_vec),
        tier0_adds,
    }
}

/// Commit a packed bit table `words` (`2^bit_vars / 64` `u64` words) into Tier-0 `R_243` with
/// **additions only** (`0` leaf muls, `0` leaf NTTs) and fold into the compact `Ring71` root.
fn commit_table_internal(
    params: &SlabLaBinius71Params,
    words: &[u64],
    rng: &mut XofRng,
) -> SlabLaBinius71CommitState {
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
    params: &SlabLaBinius71Params,
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71CommitState, LaBinius71Error> {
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
    t.absorb_header(LABEL_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// Build the merged round-0 `ExtraTrace` equations over `Fp61` checking:
/// 1. CRT Tier-0 commitments: `F^{(r)} z - sum_i c_i t_i^{(r)} - p_r h^{(r)} = 0` (`r < 3, u < kappa_0`),
/// 2. Blinded parity inner product: `<z, beta_hat> + 2 * m = P'`,
/// evaluated at `theta[t]^k` with independent uniform scalars `sigma1[t], sigma2[t]` per JL copy
/// (`0` NTTs — uses the exact `O(162)` geometric adjoint [`transpose_mul_phi243_geom`]).
fn build_round0_extra_traces<T: WordChannel>(
    params: &SlabLaBinius71Params,
    c_rows: &[[i8; R243_DEG]],
    beta_col: &[Gf162],
    blinded_parity: &[i64; R243_DEG],
    tr: &mut T,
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
        sigma1[t] = tr.challenge::<Fp>();
        theta[t] = tr.challenge::<Fp>();
        psi[t] = tr.challenge::<Fp>();
        sigma2[t] = tr.challenge::<Fp>();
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
    params: &SlabLaBinius71Params,
    root: &OuterLab71Commitment,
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
    params: &SlabLaBinius71Params,
    words: &[u64],
    raw_leaves: Option<&[Vec<[i16; R243_DEG]>]>,
    use_raw_in_ring_switch: bool,
    commit: SlabLaBinius71CommitState,
    claims: &[Claim],
    bound: Option<&BoundClaims>,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71Proof, LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    if words.len() != (1usize << (params.bit_vars - 6))
        || commit.root.rank() != s.kappa_root
        || claims.is_empty()
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb_header(LABEL_OPEN, &params.descriptor());
    t.absorb_header(LABEL_OPEN, &commit.root.to_wire_bytes());

    // 1. Batch all `GF(2^320)` coprocessor claims into one `(r, v)`.
    let (batch, r_point) = match bound {
        Some(b) => prove_claim_batch_bound(b, words, claims, t)?,
        None => prove_claim_batch(words, claims, t)?,
    };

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
    t.absorb_header(LABEL_ROW_EVALS, &pack_gf162_slice(&row_evals));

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
    let mut best_fold: Option<(u8, BinTranscript, Vec<[i8; R243_DEG]>, Vec<[i64; R243_DEG]>, u128)> = None;
    let p0 = R243_PRIMES[0];
    let p0_64 = p0 as u64;

    for cand_nonce in 0..CHAL71_MAX_TRIALS {
        let mut cand_tr = t.clone();
        cand_tr.absorb_small(LABEL_ROW_FOLD_NONCE, &[cand_nonce]);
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
    *t = chosen_tr;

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
    t.absorb_header(LABEL_PARITY, &pack_blinded_parity(&blinded_parity));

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
    w1.extend(commit.g_t);
    w1.extend(commit.blinders);
    w1.extend(commit.g_m);
    w1.extend(g_h);
    debug_assert_eq!(w1.len(), s.w1_len());

    let plan = &params.inner.lab_plan;
    let crs = &params.inner.lab_crs;
    let tr = &mut *t;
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
    let outer_lab = prove_after_round0_jl(crs, plan, tr, committed, jl0, lane0, rhs0, None)?;

    Ok(SlabLaBinius71Proof {
        root: commit.root,
        batch,
        ring_switch,
        row_evals,
        blinded_parity,
        row_fold_nonce,
        outer_lab,
    })
}

// ================================================================================================
// Section 8: Public Low-Level Functions & High-Level `SlabLaBinius71Prover` / `Verifier`
// ================================================================================================

/// Commit a `dsig-slab` [`Bits`] table under [`SlabLaBinius71Params`] using `rng` and bind
/// parameters and root commitment into `t` before any coprocessor runs.
pub fn commit_slab_labinius71(
    params: &SlabLaBinius71Params,
    table: &Bits<'_>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71CommitState, LaBinius71Error> {
    params.check()?;
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    let state = commit_table_internal(params, table.words, rng);
    t.absorb_header(LABEL_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// [`commit_slab_labinius71`] seeded from the OS CSPRNG (`XofRng::from_os()`).
pub fn commit_slab_labinius71_os(
    params: &SlabLaBinius71Params,
    table: &Bits<'_>,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71CommitState, LaBinius71Error> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    commit_slab_labinius71(params, table, &mut rng, t)
}

/// Verifier-side binding matching [`commit_slab_labinius71`]: call before running coprocessors.
pub fn bind_slab_labinius71(
    params: &SlabLaBinius71Params,
    root: &OuterLab71Commitment,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if root.rank() != params.shape.kappa_root {
        return Err(LaBinius71Error::Shape);
    }
    t.absorb_header(LABEL_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ROOT, &root.to_wire_bytes());
    Ok(())
}

/// Discharge an arbitrary non-empty slice of `dsig-slab` [`Claim`]s against a committed
/// [`SlabLaBinius71CommitState`] on the shared [`BinTranscript`].
///
/// Consumes `commit` by value (matching [`SlabLaBinius71Prover::open`]) so the commit-time
/// one-time parity mask `mask_raw` cannot be reused across two openings.
pub fn prove_slab_labinius71(
    params: &SlabLaBinius71Params,
    table: &Bits<'_>,
    commit: SlabLaBinius71CommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71Proof, LaBinius71Error> {
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    prove_core(params, table.words, None, false, commit, claims, None, t)
}

/// Adversarial test helper: run the prover with explicit raw `R_243` leaf polynomials (allowing
/// nonzero entries in coefficients `128..162`) against `commit` and `words`.
///
/// Consumes `commit` by value so `mask_raw` is single-use.
pub fn prove_slab_labinius71_raw_leaves(
    params: &SlabLaBinius71Params,
    words: &[u64],
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    use_raw_in_ring_switch: bool,
    commit: SlabLaBinius71CommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71Proof, LaBinius71Error> {
    prove_core(params, words, Some(raw_leaves), use_raw_in_ring_switch, commit, claims, None, t)
}

/// Verify a [`SlabLaBinius71Proof`] discharging `claims` against `expected_root` on the shared
/// [`BinTranscript`].
pub fn verify_slab_labinius71(
    params: &SlabLaBinius71Params,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    proof: &SlabLaBinius71Proof,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    verify_slab_labinius71_inner(params, expected_root, claims, None, proof, t)
}

fn verify_slab_labinius71_inner(
    params: &SlabLaBinius71Params,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    bound: Option<&BoundClaims>,
    proof: &SlabLaBinius71Proof,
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

    t.absorb_header(LABEL_OPEN, &params.descriptor());
    t.absorb_header(LABEL_OPEN, &proof.root.to_wire_bytes());

    // 1. Verify claim batching sumcheck over `GF(2^320)`.
    let (r_point, v_val) = match bound {
        Some(b) => verify_claim_batch_bound(b, claims, &proof.batch, t)?,
        None => verify_claim_batch(claims, &proof.batch, t)?,
    };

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
    t.absorb_header(LABEL_ROW_EVALS, &pack_gf162_slice(&proof.row_evals));

    // 4. Derive Tier-0 row-folding challenges `c_0..c_{m_rows-1} in C_243`.
    t.absorb_small(LABEL_ROW_FOLD_NONCE, &[proof.row_fold_nonce]);
    let c_rows: Vec<[i8; R243_DEG]> = (0..s.m_rows).map(|i| sample_r243_chal(&mut *t, i)).collect();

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
    t.absorb_header(LABEL_PARITY, &pack_blinded_parity(&proof.blinded_parity));

    // 6. Verify Tier-1 `Ring71 OuterLab` with merged CRT + parity `ExtraTrace` checks.
    let plan = &params.inner.lab_plan;
    let crs = &params.inner.lab_crs;
    let tr = &mut *t;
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
    verify_after_round0_jl(crs, plan, tr, lane0, rhs0, &proof.outer_lab, None)?;
    Ok(())
}

/// High-level `dsig-slab` prover driver backed by [`SlabLaBinius71Proof`].
pub struct SlabLaBinius71Prover {
    params: SlabLaBinius71Params,
    layout: Layout,
    words: Vec<u64>,
    commit: SlabLaBinius71CommitState,
    claims: Vec<Claim>,
    bound_claims: BoundClaims,
    runs: usize,
}

impl SlabLaBinius71Prover {
    /// Commit `words` (`layout.words()` long), bind `statement` and the root commitment into `t`.
    pub fn commit(
        params: SlabLaBinius71Params,
        layout: Layout,
        words: Vec<u64>,
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars || words.len() != layout.words() {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb_header(LABEL_STATEMENT, statement);
        let bits = Bits { layout: &layout, words: &words };
        let commit = commit_slab_labinius71(&params, &bits, rng, t)?;
        Ok(Self { params, layout, words, commit, claims: Vec::new(), bound_claims: BoundClaims::empty(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        self.commit.root()
    }

    /// Run a transparent `dsig-slab` coprocessor on the shared table and record its claims.
    pub fn run<C: CoProver>(&mut self, co: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, C::Error> {
        t.absorb_word(LABEL_RUN, self.runs as u64);
        self.runs += 1;
        let bits = Bits { layout: &self.layout, words: &self.words };
        let (proof, claims) = co.prove(&bits, rng, t)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Append additional externally produced claims (for example from a wiring check), absorbing
    /// their count, points and values into `t` before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
    }

    /// Discharge all collected claims into one compressed [`SlabLaBinius71Proof`].
    pub fn open(self, t: &mut BinTranscript) -> Result<SlabLaBinius71Proof, LaBinius71Error> {
        if self.layout.bit_vars() != self.params.bit_vars || self.words.len() != self.layout.words() {
            return Err(LaBinius71Error::Shape);
        }
        prove_core(&self.params, &self.words, None, false, self.commit, &self.claims, Some(&self.bound_claims), t)
    }
}

/// High-level `dsig-slab` verifier driver matching [`SlabLaBinius71Prover`].
pub struct SlabLaBinius71Verifier {
    params: SlabLaBinius71Params,
    layout: Layout,
    root: OuterLab71Commitment,
    claims: Vec<Claim>,
    bound_claims: BoundClaims,
    runs: usize,
}

impl SlabLaBinius71Verifier {
    /// Bind `statement` and `root` into `t` before running coprocessor verifiers.
    pub fn new(
        params: SlabLaBinius71Params,
        layout: Layout,
        root: &OuterLab71Commitment,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb_header(LABEL_STATEMENT, statement);
        bind_slab_labinius71(&params, root, t)?;
        Ok(Self { params, layout, root: root.clone(), claims: Vec::new(), bound_claims: BoundClaims::empty(), runs: 0 })
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    /// Verify one transparent coprocessor proof and record its returned claims.
    pub fn run<C: CoVerifier>(&mut self, co: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), C::Error> {
        t.absorb_word(LABEL_RUN, self.runs as u64);
        self.runs += 1;
        let claims = co.verify(&self.layout, proof, t)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// Append additional externally verified claims, absorbing their count, points and values into
    /// `t` before returning (`wire.md` §2.3, §9.5).
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        self.bound_claims.bind_external(&added, t);
        self.claims.extend(added);
    }

    /// Verify `opening` against the bound root and every recorded claim.
    pub fn finish(self, opening: &SlabLaBinius71Proof, t: &mut BinTranscript) -> Result<(), LaBinius71Error> {
        if opening.root != self.root {
            return Err(LaBinius71Error::RootMismatch);
        }
        verify_slab_labinius71_inner(&self.params, &self.root, &self.claims, Some(&self.bound_claims), opening, t)
    }
}

// ================================================================================================
// Section 9: Zero-knowledge `LaBinius71` (`SLBZ` v2: masked front end + `LNP-Lite` + `OuterLab` tail)
// ================================================================================================
//
// Every message on the `SLBZ` v2 wire is simulatable without the table (honest-verifier, in the
// Module-LWE hybrid where hiding commitments are replaced by uniform values):
//
// * Binary-field front end ([`ZkBinaryView`]: masked batching sumcheck, masked `S_k`, masked
//   ring-switch sumcheck, masked `Y_i`, `y_blind`): exactly simulatable from the claims
//   ([`simulate_zk_binary_view`]).
// * `root`, `u_zk_commit`: Module-LWE hiding, blinders sized by [`mlwe_hiding_min_blinders`].
// * Blinded parity `P'`: uniform-box rejection sampled, exactly uniform given its parities
//   ([`SlabLaBinius71ZkShape::parity_accept_max`]); the parities are recomputed by the verifier.
// * Row-fold challenges: drawn once from the public witness-independent spectral-norm set `C_tuple`
//   (`sample_r243_chals_zk`), with `c_{m_rows} = 1` on the blinding row `W_0`. By Cauchy-Schwarz +
//   Parseval on `Phi_243`, every honest binary table `W` and binary blinding row `W_0` satisfies
//   `||W_0 + sum c_i W_i||_2^2 <= s.b_z_sq` deterministically (`eps_fold(W) == 0`, ZERO witness-
//   dependent aborts, discharging `Phi71LnpLiteZk.Honest.hfsurj` unconditionally).
// * `W_1 = (z || g_t || blinders || g_m || g_h || u_zk_bits || blinders_zk)` is proven by
//   [`dsig_lattice_pcs::lnp_lite`] (ePrint 2026/1289 `LNP-Lite`, adapted to `Phi_71`): outer
//   commitments to Module-LWE hiding `t_s`, `t_v`, `w`; masked first projection low parts `v0`
//   (exactly uniform) with carries and mask digits committed; uniform-box second projection
//   `zbar`; trace masks `h_i = g_i + H_i` (pseudorandom with `Tr(h_i) = tau_i`); garbage `u, v`;
//   and a uniform-box rejection-sampled masked opening `z` (statistical distance `0`). The
//   `OuterLab` tail is NOT zero-knowledge, but its witness is only `z` and the digits of
//   simulatable values ([`dsig_lattice_pcs::lnp_lite::simulate_lnp_lite`]). The first projection
//   restarts with probability `<= 2^-128` (`K = 14 ||W_1||_2`), the second statistical term.
//
// Soundness: `LNP-Lite` extracts `W_1` with `||W_1||_2 < sqrt(lnp_lite_proven_sq(w1_bound_sq))`
// (Theorem 3 of ePrint 2026/1289 on the first projection, `2^-128` per repetition, cited), which is
// the `b_ext` sizing every Tier-0 / root Module-SIS rank and wraparound bound below. The masked
// mask digits are proven binary by the trace-adapted `Phi_71` check (`Tr(x sigma_{-1}(y)) =
// 71 <x, y> - S(x) S(y)`, `Dsig.Crypto.Phi71LnpLiteZk`) after the second projection bounds them
// (`2^-256`). The composed perfect-HVZK statement over the whole transcript is
// `Dsig.Crypto.Phi71LnpLiteZk.slbz_v2_end_to_end_hvzk_simulatable` (front-end simulatability and
// the Module-LWE hybrid are its explicit hypotheses).

/// Canonical 4-byte wire magic prefix for [`SlabLaBinius71ZkProof::to_bytes`].
pub const SLAB_LABINIUS71_ZK_MAGIC: [u8; 4] = *b"SLBZ";
/// Wire version byte following the magic: `2` = `LNP-Lite` composition (end-to-end zero knowledge).
pub const SLBZ_WIRE_VERSION: u8 = 2;

/// Transparent CRS seed expanded into the `SLBZ` Tier-0 `R_243`, Tier-1 `Ring71` root & mask, and
/// `OuterLab` matrices.
pub const LABINIUS71_ZK_CRS_SEED: [u8; 32] = *b"dsig-compress/labinius71-zk/v2\0\0";

/// `log2` of the per-opening abort budget of the `SLBZ` parity-mask rejection sampling: the
/// shape picks the parity mask bound `M` so that an honest opening aborts with probability at most
/// `162 (B + 1) / (2M + 1) <= 2^-ZK_PARITY_ABORT_LOG2` (`B = p_max_honest`; with 16 independent
/// retries in the circuit wrapper, honest failure probability is `<= 2^-128`, while accepted
/// transcripts remain at exact statistical distance `0`).
pub const ZK_PARITY_ABORT_LOG2: u32 = 8;

const LABEL_ZK_PARAMS: &[u8] = b"dsig-compress/labinius71-zk/params";
const LABEL_ZK_ROOT: &[u8] = b"dsig-compress/labinius71-zk/root";
const LABEL_ZK_COP_COMMIT: &[u8] = b"dsig-compress/labinius71-zk/cop-commit";
const LABEL_ZK_OPEN: &[u8] = b"dsig-compress/labinius71-zk/open";
const LABEL_ZK_STATEMENT: &[u8] = b"dsig-compress/labinius71-zk/statement";
const LABEL_ZK_SLAB_STATEMENT: &[u8] = b"dsig-compress/labinius71-zk/slab-statement";
const LABEL_ZK_SLAB_LAYOUT: &[u8] = b"dsig-compress/labinius71-zk/slab-layout";
const LABEL_ZK_RUN: &[u8] = b"dsig-compress/labinius71-zk/run";
const LABEL_ZK_UZK: &[u8] = b"dsig-compress/labinius71-zk/u-zk";
const LABEL_ZK_BATCH_HDR: &[u8] = b"dsig-compress/labinius71-zk/batch-hdr";
const LABEL_ZK_BATCH_PT: &[u8] = b"dsig-compress/labinius71-zk/batch-pt";
const LABEL_ZK_BATCH_VAL: &[u8] = b"dsig-compress/labinius71-zk/batch-val";
const LABEL_ZK_BATCH_MASK_SUM: &[u8] = b"dsig-compress/labinius71-zk/batch-mask-sum";
const LABEL_ZK_BATCH_ROUND: &[u8] = b"dsig-compress/labinius71-zk/batch-round";
const LABEL_ZK_RS_S: &[u8] = b"dsig-compress/labinius71-zk/rs-s";
const LABEL_ZK_RS_LAMBDA: &[u8] = b"dsig-compress/labinius71-zk/rs-lambda";
const LABEL_ZK_RS_MASK_SUM: &[u8] = b"dsig-compress/labinius71-zk/rs-mask-sum";
const LABEL_ZK_RS_ROUND: &[u8] = b"dsig-compress/labinius71-zk/rs-round";
const LABEL_ZK_ROW_EVALS: &[u8] = b"dsig-compress/labinius71-zk/row-evals";
const LABEL_ZK_Y_BLIND: &[u8] = b"dsig-compress/labinius71-zk/y-blind";
const LABEL_ZK_ROW_FOLD_ATTEMPT: &[u8] = b"dsig-compress/labinius71-zk/row-fold-attempt";
const LABEL_ZK_COMB_CHAL: &[u8] = b"dsig-compress/labinius71-zk/comb-chal";
const LABEL_ZK_PARITY: &[u8] = b"dsig-compress/labinius71-zk/blinded-parity";

/// Exact Q20 fixed-point `round(cos(2 * pi * k / 243) * 2^20)` for `k in 0..=121`
/// (`cos(2*pi*(243-k)/243) = cos(2*pi*k/243)`, error `<= 0.5 / 2^20`).
const COS243_Q20: [i32; 122] = [
    1048576, 1048225, 1047174, 1045423, 1042973, 1039825, 1035982, 1031447, 1026222, 1020311,
    1013719, 1006448, 998504, 989893, 980620, 970692, 960115, 948895, 937042, 924562,
    911464, 897756, 883448, 868550, 853071, 837022, 820413, 803256, 785562, 767342,
    748610, 729377, 709656, 689461, 668805, 647702, 626166, 604212, 581853, 559105,
    535984, 512504, 488682, 464533, 440073, 415320, 390288, 364996, 339460, 313696,
    287723, 261558, 235218, 208720, 182083, 155325, 128462, 101514, 74497, 47431,
    20333, -6778, -33885, -60969, -88013, -114997, -141905, -168718, -195418, -221988,
    -248409, -274664, -300735, -326605, -352257, -377674, -402838, -427732, -452341, -476647,
    -500635, -524288, -547590, -570527, -593082, -615240, -636987, -658309, -679190, -699617,
    -719577, -739055, -758039, -776517, -794475, -811902, -828787, -845117, -860883, -876072,
    -890677, -904685, -918089, -930880, -943047, -954585, -965484, -975738, -985339, -994282,
    -1002560, -1010168, -1017100, -1023352, -1028921, -1033801, -1037991, -1041486, -1044285, -1046386,
    -1047787, -1048488,
];

/// Exact Q20 fixed-point `round(sin(2 * pi * k / 243) * 2^20)` for `k in 0..=121`
/// (`sin(2*pi*(243-k)/243) = -sin(2*pi*k/243)`, error `<= 0.5 / 2^20`).
const SIN243_Q20: [i32; 122] = [
    0, 27110, 54201, 81257, 108258, 135186, 162025, 188755, 215358, 241818,
    268116, 294235, 320158, 345866, 371343, 396571, 421535, 446217, 470600, 494669,
    518407, 541799, 564828, 587480, 609739, 631590, 653019, 674012, 694554, 714631,
    734231, 753340, 771945, 790035, 807596, 824617, 841087, 856995, 872330, 887081,
    901240, 914796, 927740, 940064, 951760, 962819, 973235, 983000, 992108, 1000553,
    1008329, 1015430, 1021853, 1027593, 1032646, 1037008, 1040677, 1043651, 1045926, 1047503,
    1048379, 1048554, 1048028, 1046802, 1044876, 1042251, 1038930, 1034913, 1030206, 1024809,
    1018727, 1011964, 1004525, 996414, 987637, 978199, 968108, 957370, 945991, 933980,
    921345, 908093, 894235, 879779, 864734, 849112, 832922, 816175, 798882, 781055,
    762707, 743848, 724492, 704651, 684340, 663571, 642358, 620716, 598659, 576202,
    553359, 530147, 506580, 482675, 458447, 433912, 409087, 383989, 358634, 333039,
    307222, 281199, 254989, 228607, 202073, 175404, 148618, 121732, 94765, 67735,
    40659, 13556,
];

/// Public witness-independent spectral-norm cap `B_tuple(m_rows)` on
/// `max_{zeta: Phi_243(zeta) = 0} (1 + sum_{i < m_rows} |c_i(zeta)|^2)`.
///
/// Deterministic worst-case `l_2^2` spectral cap `B_tuple(m_rows)` on
/// `max_{zeta: Phi_243(zeta) = 0} (1 + sum_{i < m_rows} |c_i(zeta)|^2)` for the public witness-
/// independent row-folding challenge set `C_tuple` of `SLBZ` v2.
///
/// Combined with [`zk_row_fold_dc_cap_sq_4`], accepted with probability `>= 75%` across
/// `m_rows in 2..=256` (strictly independent of the witness `W`), so conditioning `C_243^{m_rows}`
/// on this public set loses `< 0.5` bits of soundness (accounted as `<= 2 / |C_243|` in
/// `slbz_v2_lnp_lite_soundness_terms`). Writing `W_{i, j} = (1/2) 1 + u_{i, j}` with centered
/// `2 u_{i, j} in {-1, +1}^{128} x {0}^{34}` (and `{-1, +1}^{162}` for `W_0`), Parseval +
/// Cauchy-Schwarz on `Phi_243` guarantees deterministically that
/// `||W_0 + sum_{i < m_rows} c_i W_i||_2^2 <= s.b_z_sq` for EVERY honest binary table `W` and
/// binary blinding row `W_0` (`eps_fold(W) == 0`, zero aborts).
pub const fn zk_row_fold_spectral_cap(m_rows: usize) -> u128 {
    1 + 78 * (m_rows as u128) + 440
}

/// Deterministic cap on `4 * ||D||_2^2` where `2 D = 1_162 + 1_128 * (sum_{i < m_rows} c_i) mod Phi_243`
/// is the witness-independent centered DC shift of `z = W_0 + sum_{i < m_rows} c_i W_i`.
pub const fn zk_row_fold_dc_cap_sq_4(m_rows: usize) -> u128 {
    let v = 6 * (m_rows as u128) + 20;
    4 * v * v
}

/// Exact verified upper bound on `max_{k < 162} sum_{j < n_col} sum_{l < 162} w_{k, j, l}^2 / p_r^2`
/// for the public Tier-0 CRS matrices `A^{(r)}` (`mean = 20.25 * n_col`, universal worst case
/// `101.25 * n_col < 102 * n_col`). Verified deterministically on the expanded CRS in
/// [`build_zk_params_inner`].
pub fn zk_tier0_crs_f_col_sq(n_col: usize) -> u128 {
    let nc = n_col as u128;
    (102 * nc).min(24 * nc + 100 * ceil_sqrt(nc))
}

/// Deterministic worst-case column `l_2^2` bound `b_z_col_sq` on `||z_j||_2^2` for any honest
/// binary column under [`sample_r243_chals_zk`]:
/// `2 z_j = 2 D + 2 U_j`, `||2 D||_2 <= sqrt(zk_row_fold_dc_cap_sq_4(m_rows))`, and
/// `||2 U_j||_2^2 <= 2 * B_tuple(m_rows) * (243 + 175 * m_rows)` via exact `Phi_243` Parseval.
fn zk_row_fold_col_bound_2(m_rows: usize) -> Option<u128> {
    let u4_sq = 2u128
        .checked_mul(zk_row_fold_spectral_cap(m_rows))?
        .checked_mul(243u128.checked_add(175u128.checked_mul(m_rows as u128)?)?)?;
    let d4_sq = zk_row_fold_dc_cap_sq_4(m_rows);
    ceil_sqrt(d4_sq).checked_add(ceil_sqrt(u4_sq))
}

/// Exact integer `4 * ||D||_2^2` where `2 D = 1_162 + 1_128 * (sum_i c_i) mod Phi_243`.
fn r243_centered_dc_norm_sq_4(c_rows: &[[i8; R243_DEG]]) -> u128 {
    let mut csum = [0i64; R243_DEG];
    for c in c_rows {
        for (k, &v) in c.iter().enumerate() {
            csum[k] += v as i64;
        }
    }
    let mut tmp = [0i64; R243_DEG + R243_LEAF_BITS];
    for (i, &a) in csum.iter().enumerate() {
        if a != 0 {
            for j in 0..R243_LEAF_BITS {
                tmp[i + j] += a;
            }
        }
    }
    for d in (R243_DEG..tmp.len()).rev() {
        let c = tmp[d];
        if c != 0 {
            tmp[d - 81] -= c;
            tmp[d - R243_DEG] -= c;
        }
    }
    let mut acc = 0u128;
    for &t in &tmp[..R243_DEG] {
        let v = (1 + t) as i128;
        acc += (v * v) as u128;
    }
    acc
}

#[inline]
fn cos243_q20(idx: usize) -> i64 {
    let k = idx % R243_IDX;
    COS243_Q20[if k <= 121 { k } else { R243_IDX - k }] as i64
}

#[inline]
fn sin243_q20(idx: usize) -> i64 {
    let k = idx % R243_IDX;
    if k <= 121 { SIN243_Q20[k] as i64 } else { -(SIN243_Q20[R243_IDX - k] as i64) }
}

/// Rigorous bit-identical integer upper bound on
/// `2^40 * max_{zeta: Phi_243(zeta) = 0} (1 + sum_i |c_i(zeta)|^2)` using Q20 trig tables with
/// exact per-challenge rounding margin `R243_CHAL_WEIGHT` (`|err| <= 46 * 0.5 / 2^20 < 46 / 2^20`).
fn r243_tuple_spectral_upper_q40(c_rows: &[[i8; R243_DEG]]) -> u128 {
    let sparse: Vec<Vec<(usize, i8)>> = c_rows
        .iter()
        .map(|c| {
            c.iter()
                .enumerate()
                .filter_map(|(k, &v)| (v != 0).then_some((k, v)))
                .collect()
        })
        .collect();
    let margin = R243_CHAL_WEIGHT as i64;
    let mut max_sum = 0u128;
    for r in 1..=121usize {
        if r % 3 == 0 {
            continue;
        }
        let mut acc: u128 = 1u128 << 40;
        for row in &sparse {
            let mut re = 0i64;
            let mut im = 0i64;
            for &(k, s) in row {
                let idx = (r * k) % R243_IDX;
                if s > 0 {
                    re += cos243_q20(idx);
                    im += sin243_q20(idx);
                } else {
                    re -= cos243_q20(idx);
                    im -= sin243_q20(idx);
                }
            }
            let re_hi = (re.abs() + margin) as u128;
            let im_hi = (im.abs() + margin) as u128;
            acc += re_hi * re_hi + im_hi * im_hi;
        }
        if acc > max_sum {
            max_sum = acc;
        }
    }
    max_sum
}

/// Sample `SLBZ` v2's `m_rows + 1` Tier-0 row-folding challenges deterministically from the public
/// transcript `tr`: `c_0..c_{m_rows - 1}` drawn uniformly from the public spectral-norm set
/// `C_tuple` (`max_zeta (1 + sum |c_i(zeta)|^2) <= zk_row_fold_spectral_cap(m_rows)` and
/// `4 * ||D||_2^2 <= zk_row_fold_dc_cap_sq_4(m_rows)`) and `c_{m_rows} = 1` on the blinding row
/// `W_0`. Depends ONLY on `tr` (never on the secret witness!).
fn sample_r243_chals_zk<T: WordChannel>(tr: &mut T, m_rows: usize) -> Vec<[i8; R243_DEG]> {
    let cap_q40 = zk_row_fold_spectral_cap(m_rows) << 40;
    let dc_cap = zk_row_fold_dc_cap_sq_4(m_rows);
    let mut attempt = 0u32;
    loop {
        tr.absorb_bytes(LABEL_ZK_ROW_FOLD_ATTEMPT, &attempt.to_le_bytes());
        let mut c_rows: Vec<[i8; R243_DEG]> = (0..m_rows).map(|i| sample_r243_chal(tr, i)).collect();
        if r243_tuple_spectral_upper_q40(&c_rows) <= cap_q40
            && r243_centered_dc_norm_sq_4(&c_rows) <= dc_cap
        {
            let mut one = [0i8; R243_DEG];
            one[0] = 1;
            c_rows.push(one);
            return c_rows;
        }
        attempt = attempt.wrapping_add(1);
    }
}

const fn radix_l2_sq_pow2(bits: u32, limbs: usize) -> Option<u128> {
    let mut s = 0u128;
    let mut d = 0usize;
    while d < limbs {
        let Some(shift) = (2 * bits).checked_mul(d as u32) else {
            return None;
        };
        let Some(p) = 1u128.checked_shl(shift) else {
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

/// Characteristic-2 zero-knowledge sumcheck mask over `GF(2^162)`:
/// `g(x) = sum_{k < vars} g_k(x_k) * prod_{j != k} x_j`, with `deg(g_k) = 2`
/// (`polys[k] = [a0, a1, a2]` representing `a0 + a1 X + a2 X^2`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Gf162Char2Mask {
    pub polys: Vec<[Gf162; 3]>,
}

impl Gf162Char2Mask {
    pub fn random(vars: usize, rng: &mut XofRng) -> Self {
        let polys = (0..vars)
            .map(|_| {
                core::array::from_fn(|_| {
                    Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()])
                })
            })
            .collect();
        Self { polys }
    }

    pub fn vars(&self) -> usize {
        self.polys.len()
    }

    /// `g_k(0) + g_k(1) = a1 + a2` in characteristic 2.
    #[inline]
    pub fn sum01(&self, k: usize) -> Gf162 {
        self.polys[k][1].add(self.polys[k][2])
    }

    /// `G = sum_{x in {0,1}^n} g(x) = sum_k (g_k(0) + g_k(1))`.
    pub fn hypercube_sum(&self) -> Gf162 {
        (0..self.vars()).fold(Gf162::ZERO, |acc, k| acc.add(self.sum01(k)))
    }

    /// `g_k(x) = a0 + x (a1 + x a2)`.
    #[inline]
    pub fn eval_univariate(&self, k: usize, x: Gf162) -> Gf162 {
        let [a0, a1, a2] = self.polys[k];
        a0.add(x.mul(a1.add(x.mul(a2))))
    }

    /// `g(point) = sum_k g_k(point[k]) * prod_{j != k} point[j]`.
    pub fn value(&self, point: &[Gf162]) -> Gf162 {
        assert_eq!(point.len(), self.vars());
        let evals: Vec<Gf162> = point
            .iter()
            .enumerate()
            .map(|(k, &r)| self.eval_univariate(k, r))
            .collect();
        gf162_mask_value(point, &evals)
    }
}

/// Evaluate `sum_k evals[k] * prod_{j != k} point[j]` in `GF(2^162)`.
pub fn gf162_mask_value(point: &[Gf162], evals: &[Gf162]) -> Gf162 {
    assert_eq!(point.len(), evals.len());
    let n = point.len();
    let mut suffix = vec![Gf162::ONE; n + 1];
    for k in (0..n).rev() {
        suffix[k] = suffix[k + 1].mul(point[k]);
    }
    let mut prefix = Gf162::ONE;
    let mut acc = Gf162::ZERO;
    for k in 0..n {
        acc = acc.add(evals[k].mul(prefix.mul(suffix[k + 1])));
        prefix = prefix.mul(point[k]);
    }
    acc
}

/// Streaming round state of [`Gf162Char2Mask`] emitting `[c0, c2]` per round.
pub struct Gf162MaskedProver<'a> {
    mask: &'a Gf162Char2Mask,
    rho: Gf162,
    round: usize,
    prefix: Gf162,
    acc: Gf162,
    suffix: Vec<Gf162>,
}

impl<'a> Gf162MaskedProver<'a> {
    pub fn new(mask: &'a Gf162Char2Mask, rho: Gf162) -> Self {
        let n = mask.vars();
        let mut suffix = vec![Gf162::ZERO; n];
        for k in (0..n.saturating_sub(1)).rev() {
            suffix[k] = suffix[k + 1].add(mask.sum01(k + 1));
        }
        Self { mask, rho, round: 0, prefix: Gf162::ONE, acc: Gf162::ZERO, suffix }
    }

    /// `[c0, c2]` of `rho * s^g_k(X)` for the current round `k`.
    #[inline]
    pub fn round_c0_c2(&self) -> [Gf162; 2] {
        let scale = self.rho.mul(self.prefix);
        let [a0, _, a2] = self.mask.polys[self.round];
        [scale.mul(a0), scale.mul(a2)]
    }

    /// Full `[c0, c1, c2]` coefficients of `rho * s^g_k(X)` for round `k`.
    #[inline]
    pub fn round_poly_coeffs(&self) -> [Gf162; 3] {
        let k = self.round;
        let [a0, a1, a2] = self.mask.polys[k];
        let c = self.acc.add(self.prefix.mul(self.suffix[k]));
        [
            self.rho.mul(self.prefix.mul(a0)),
            self.rho.mul(self.prefix.mul(a1).add(c)),
            self.rho.mul(self.prefix.mul(a2)),
        ]
    }

    #[inline]
    pub fn bind(&mut self, r: Gf162) {
        let e = self.mask.eval_univariate(self.round, r);
        self.acc = self.acc.mul(r).add(self.prefix.mul(e));
        self.prefix = self.prefix.mul(r);
        self.round += 1;
    }
}

/// Degree-2 characteristic-2 mask over `BinExt = GF(2^320)` for zero-knowledge claim batching.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BinExtChar2Mask {
    pub polys: Vec<[BinExt; 3]>,
}

impl BinExtChar2Mask {
    pub fn random(vars: usize, rng: &mut XofRng) -> Self {
        let polys = (0..vars)
            .map(|_| {
                core::array::from_fn(|_| {
                    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
                })
            })
            .collect();
        Self { polys }
    }

    pub fn vars(&self) -> usize {
        self.polys.len()
    }

    #[inline]
    pub fn sum01(&self, k: usize) -> BinExt {
        self.polys[k][1] ^ self.polys[k][2]
    }

    pub fn hypercube_sum(&self) -> BinExt {
        (0..self.vars()).fold(BinExt::ZERO, |acc, k| acc ^ self.sum01(k))
    }

    #[inline]
    pub fn eval_univariate(&self, k: usize, x: BinExt) -> BinExt {
        let [a0, a1, a2] = self.polys[k];
        a0 ^ (x * (a1 ^ (x * a2)))
    }

    pub fn value(&self, point: &[BinExt]) -> BinExt {
        assert_eq!(point.len(), self.vars());
        let n = point.len();
        let mut suffix = vec![BinExt::ONE; n + 1];
        for k in (0..n).rev() {
            suffix[k] = suffix[k + 1] * point[k];
        }
        let mut prefix = BinExt::ONE;
        let mut acc = BinExt::ZERO;
        for k in 0..n {
            acc ^= self.eval_univariate(k, point[k]) * prefix * suffix[k + 1];
            prefix = prefix * point[k];
        }
        acc
    }
}

struct BinExtMaskedProver<'a> {
    mask: &'a BinExtChar2Mask,
    rho: BinExt,
    round: usize,
    prefix: BinExt,
}

impl<'a> BinExtMaskedProver<'a> {
    fn new(mask: &'a BinExtChar2Mask, rho: BinExt) -> Self {
        Self { mask, rho, round: 0, prefix: BinExt::ONE }
    }

    #[inline]
    fn round_c0_c2(&self) -> [BinExt; 2] {
        let scale = self.rho * self.prefix;
        let [a0, _, a2] = self.mask.polys[self.round];
        [scale * a0, scale * a2]
    }

    #[inline]
    fn bind(&mut self, r: BinExt) {
        self.prefix = self.prefix * r;
        self.round += 1;
    }
}

#[inline]
fn binext_round_eval(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

/// Geometry and exact Core-SVP Module-SIS / wraparound bounds of `SLBZ` v2.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabLaBinius71ZkShape {
    pub bit_vars: usize,
    /// Additional committed zero-knowledge coprocessor bits (`0` for raw `SLBZ` v2;
    /// `64 * blind_words + 320 * cop_mask_slots` for `ZkCoProver` slab mode).
    pub cop_bits_len: usize,
    pub tier: SecurityTier,
    pub l_row: usize,
    pub l_col: usize,
    pub m_rows: usize,
    pub n_col: usize,
    pub b_t: u32,
    pub d_t: usize,
    pub b_m: u32,
    pub d_m: usize,
    pub b_h: u32,
    pub d_h: usize,
    pub kappa_0: usize,
    pub kappa_root: usize,
    /// `Ring71` blinders per hiding rank-`kappa_root` commitment (`root`, `u_zk_commit`, and
    /// `u_cop_commit` when `cop_bits_len > 0`), sized by [`mlwe_hiding_min_blinders`] for
    /// coefficients uniform on `[-2^{b_t - 1} + 1, 2^{b_t - 1}]`.
    pub num_blinders: usize,
    pub b_z_sq: u128,
    pub w1_bound_sq: u128,
    pub beta_root_sq: u128,
    pub beta_t0_sq: u128,
    /// Deterministic honest bound `|<z, beta_hat>_k + <u_zk, omega_hat>_k + <u_cop, omega_cop>_k| <= p_max_honest`.
    pub p_max_honest: i64,
    /// Parity mask bound `M` (`m_k` uniform on `[-M, M]`, a power of two with
    /// `162 (p_max_honest + 1) / (2M + 1) <= 2^-ZK_PARITY_ABORT_LOG2`).
    pub parity_mask_max: i64,
    /// Signed bit-width of each blinded parity integer on the wire (`|P'_k| <= 2M - p_max_honest < 2M`).
    pub parity_bits: usize,
}

impl SlabLaBinius71ZkShape {
    /// Acceptance bound `L = 2M - p_max_honest` of the parity-mask rejection sampling: every
    /// accepted `P'_k = X_k + 2 m_k` is exactly uniform on `{v : |v| <= L, v = X_k (mod 2)}`
    /// (each such `v` has exactly one preimage `m_k in [-M, M]` when `|X_k| <= p_max_honest`), so
    /// accepted `P'` depends on the witness only through the publicly checked parities.
    pub const fn parity_accept_max(&self) -> i64 {
        2 * self.parity_mask_max - self.p_max_honest
    }

    /// Total Tier-0 rows including the 1 random `{0, 1}` blinding row `W_{m_rows}`.
    pub const fn m_rows_total(&self) -> usize {
        self.m_rows + 1
    }

    /// Number of `Ring71` blinders per hiding Tier-1 commitment: the least count making the
    /// rank-`kappa_root` commitment Module-LWE hiding at `tier` under the Core-SVP primal/dual
    /// estimate of [`dsig_lattice_pcs::mlwe_hiding`] (`>= 90 / 80`-bit classical/quantum for
    /// `Everyday80`, `>= 140 / 128` for `Standard128`).
    pub const fn num_blinders(&self) -> usize {
        self.num_blinders
    }

    pub const fn rings_z(&self) -> usize {
        (self.n_col * R243_DEG).div_ceil(DEG71)
    }

    pub const fn gt_scalars(&self) -> usize {
        self.m_rows_total() * R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_t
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
        self.rings_gt() + self.num_blinders() + self.rings_gm()
    }

    pub const fn gh_scalars(&self) -> usize {
        R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_h
    }

    pub const fn rings_gh(&self) -> usize {
        self.gh_scalars().div_ceil(DEG71)
    }

    /// Total committed opening-mask bits in `u_zk`:
    /// `g_batch (3 * N * 320) + delta_s (128 * 320) + g_rs (3 * (N - 7) * 162) + delta_y (m_rows * 162)`.
    pub const fn zk_mask_bits(&self) -> usize {
        let hi_vars = self.bit_vars - R243_LEAF_LOG2;
        (3 * self.bit_vars + R243_LEAF_BITS) * 320 + (3 * hi_vars + self.m_rows) * R243_DEG
    }

    pub const fn rings_zk_bits(&self) -> usize {
        self.zk_mask_bits().div_ceil(DEG71)
    }

    pub const fn len_zk_witness(&self) -> usize {
        self.rings_zk_bits() + self.num_blinders()
    }

    pub const fn rings_cop_bits(&self) -> usize {
        self.cop_bits_len.div_ceil(DEG71)
    }

    pub const fn len_cop_witness(&self) -> usize {
        if self.cop_bits_len == 0 { 0 } else { self.rings_cop_bits() + self.num_blinders() }
    }

    /// `W_1` as `LNP-Lite` segments with their deterministic honest infinity bounds:
    /// `z = W_0 + sum_{i < m_rows} c_i W_i` (`|z_k| <= min(sqrt(b_z_col_sq), R243_CHAL_WEIGHT * m_rows + 1)`
    /// for `{0, 1}` leaves), digits `(-2^{b-1}, 2^{b-1}]`, blinders `[-2^{b_t - 1} + 1, 2^{b_t - 1}]`,
    /// mask bits `{0, 1}`.
    pub fn w1_segments(&self) -> Vec<LnpSegment> {
        let h = |b: u32| 1u64 << (b - 1);
        let z2_col = zk_row_fold_col_bound_2(self.m_rows).unwrap_or(u128::MAX);
        let z_col_l2 = z2_col.div_ceil(2);
        let z_inf = z_col_l2
            .min((R243_CHAL_WEIGHT * self.m_rows + 1) as u128) as u64;
        let mut segs = vec![
            LnpSegment { rings: self.rings_z(), inf: z_inf },
            LnpSegment { rings: self.rings_gt(), inf: h(self.b_t) },
            LnpSegment { rings: self.num_blinders, inf: h(self.b_t) },
            LnpSegment { rings: self.rings_gm(), inf: h(self.b_m) },
            LnpSegment { rings: self.rings_gh(), inf: h(self.b_h) },
            LnpSegment { rings: self.rings_zk_bits(), inf: 1 },
            LnpSegment { rings: self.num_blinders, inf: h(self.b_t) },
        ];
        if self.cop_bits_len > 0 {
            segs.push(LnpSegment { rings: self.rings_cop_bits(), inf: 1 });
            segs.push(LnpSegment { rings: self.num_blinders, inf: h(self.b_t) });
        }
        segs
    }

    /// The `LNP-Lite` instance proving the `W_1` relation in zero knowledge.
    pub fn lnp_shape(&self) -> Option<LnpLiteShape> {
        LnpLiteShape::new(self.tier, &self.w1_segments(), self.w1_bound_sq)
    }

    /// Total `Ring71Coeff` rings of the `LNP-Lite` witness
    /// `W_1 = (z || g_t || blinders || g_m || g_h || u_zk_bits || blinders_zk [|| u_cop_bits || blinders_cop])`.
    pub const fn w1_len(&self) -> usize {
        self.rings_z()
            + self.len_root_witness()
            + self.rings_gh()
            + self.len_zk_witness()
            + self.len_cop_witness()
    }

    pub const fn commit_wire_bytes(&self) -> usize {
        self.kappa_root * RING71_WIRE_BYTES
    }

    pub fn with_tier(bit_vars: usize, tier: SecurityTier) -> Option<Self> {
        Self::with_tier_and_cop_bits(bit_vars, 0, tier)
    }

    /// Choose the byte-optimal `SLBZ` v2 shape for a `2^bit_vars`-bit table plus `cop_bits_len`
    /// committed coprocessor mask/blinding bits at security tier `tier`.
    pub fn with_tier_and_cop_bits(bit_vars: usize, cop_bits_len: usize, tier: SecurityTier) -> Option<Self> {
        if !(MIN_BIT_VARS..=MAX_BIT_VARS).contains(&bit_vars) {
            return None;
        }
        let lm = bit_vars - R243_LEAF_LOG2;
        let max_l_row = lm.saturating_sub(1).min(8);
        let n_commits = 2 + usize::from(cop_bits_len > 0);
        let mut best: Option<(usize, Self)> = None;
        for l_row in 1..=max_l_row {
            let l_col = lm - l_row;
            if l_col == 0 {
                continue;
            }
            let mut row_cands: Vec<Self> = Vec::new();
            for b_t in [5u32, 6, 7, 8] {
                for b_m in [6u32, 8, 9, 10, 11, 12, 13, 14, 15, 16] {
                    for b_h in [5u32, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] {
                        if let Some(cand) = Self::eval_candidate(bit_vars, cop_bits_len, l_row, l_col, b_t, b_m, b_h, tier) {
                            row_cands.push(cand);
                        }
                    }
                }
            }
            // Fast-prune per `l_row`: keep the smallest `(w1_len, parity_bits, w1_bound_sq)` candidates
            // so `LnpLiteShape::new` only runs on the Pareto frontier.
            row_cands.sort_by_key(|c| (c.w1_len(), c.parity_bits, c.w1_bound_sq));
            let mut keep: Vec<Self> = row_cands.iter().take(6).copied().collect();
            let mut by_bound = row_cands;
            by_bound.sort_by_key(|c| (c.w1_bound_sq, c.w1_len(), c.parity_bits));
            for c in by_bound.into_iter().take(4) {
                if !keep.contains(&c) {
                    keep.push(c);
                }
            }
            for cand in keep {
                let Some(lnp) = cand.lnp_shape() else {
                    continue;
                };
                let est = n_commits * cand.commit_wire_bytes()
                    + ((cand.m_rows + 1) * R243_DEG).div_ceil(8)
                    + (R243_DEG * cand.parity_bits).div_ceil(8)
                    + lnp.estimate_bytes();
                if best.as_ref().is_none_or(|(b, _)| est < *b) {
                    best = Some((est, cand));
                }
            }
        }
        best.map(|(_, s)| s)
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_candidate(
        bit_vars: usize,
        cop_bits_len: usize,
        l_row: usize,
        l_col: usize,
        b_t: u32,
        b_m: u32,
        b_h: u32,
        tier: SecurityTier,
    ) -> Option<Self> {
        const MAX_BETA_71_SQ: u128 = HALF_P61 * HALF_P61;
        const MAX_BOUND_SQ: u128 = 1u128 << 114;

        let m_rows = 1usize << l_row;
        let n_col = 1usize << l_col;
        let m_tot = m_rows + 1;
        let p_max = R243_PRIMES[0] as u128;
        if (R243_CHAL_WEIGHT * m_tot) as u128 >= p_max / 2 {
            return None;
        }

        let (d_t, sq_t_1) = exact_small_decomp_params(b_t, p_max / 2);

        let hi_vars = bit_vars - R243_LEAF_LOG2;
        let len_zk_bits = (3 * bit_vars + R243_LEAF_BITS) * 320 + (3 * hi_vars + m_rows) * R243_DEG;
        let total_zk_bits = len_zk_bits.checked_add(cop_bits_len)?;

        // Deterministic worst-case zero-abort `l_2` bound on `z = W_0 + sum_{i < m_rows} c_i W_i`
        // for EVERY honest binary table `W` and binary blinding row `W_0` under `sample_r243_chals_zk`:
        // centering `W_{i,j} = (1/2) 1 + u_{i,j}` splits `2 z_j = 2 D + 2 U_j`, so
        // `||2 z||_2 <= sqrt(n_col) * (||2 D||_2 + sqrt(2 * B_tuple * (243 + 175 * m_rows)))`.
        let z2_col = zk_row_fold_col_bound_2(m_rows)?;
        let b_z_sq = (n_col as u128)
            .checked_mul(z2_col)?
            .checked_mul(z2_col)?
            .div_ceil(4);
        let b_z = ceil_sqrt(b_z_sq);

        let cs_col = ceil_sqrt((R243_DEG as u128).checked_mul(n_col as u128)?);
        // `|<z, beta_hat>_k| <= sqrt(162 n_col) ||z||_2` (see `PHI243_REDUCED_WEIGHTS`) and
        // `0 <= <u_zk, omega_hat>_k + <u_cop, omega_cop>_k <= total_zk_bits`.
        let p_max_honest_u = cs_col.checked_mul(b_z)?.checked_add(total_zk_bits as u128)?;
        let p_max_honest = i64::try_from(p_max_honest_u).ok()?;
        // Exact `M = 81 * (B + 1) * 2^ZK_PARITY_ABORT_LOG2`, so `162 (B + 1) / (2M + 1) < 2^-ZK_PARITY_ABORT_LOG2`.
        let parity_mask_max_u = 81u128
            .checked_mul(p_max_honest_u.checked_add(1)?)?
            .checked_shl(ZK_PARITY_ABORT_LOG2)?;
        let parity_mask_max = i64::try_from(parity_mask_max_u).ok()?;
        let accept_max_u = 2u128.checked_mul(parity_mask_max_u)?.checked_sub(p_max_honest_u)?;
        // `|P'_k| <= 2M - B < 2^{parity_bits - 1}`.
        let parity_bits = (128 - accept_max_u.leading_zeros()) as usize + 1;
        if parity_bits > 62 {
            return None;
        }
        let (d_m, sq_m_1) = exact_small_decomp_params(b_m, parity_mask_max_u);
        // Verified exact `Phi_243` weight norm for the public Tier-0 CRS `F^{(r)}`
        // (`sum_{j, l} w_{k, j, l}^2 <= p_r^2 * zk_tier0_crs_f_col_sq(n_col)` checked in setup).
        let f_col_sq = zk_tier0_crs_f_col_sq(n_col);
        let cs_col_f = ceil_sqrt(f_col_sq);
        let h_inf_honest = cs_col_f
            .checked_mul(b_z)?
            .checked_add((R243_CHAL_WEIGHT * m_rows + 1) as u128)?;
        let (d_h, sq_h_1) = exact_small_decomp_params(b_h, h_inf_honest);

        let rad_t_l2_sq = radix_l2_sq_pow2(b_t, d_t)?;
        let rad_m_l2_sq = radix_l2_sq_pow2(b_m, d_m)?;
        let rad_h_l2_sq = radix_l2_sq_pow2(b_h, d_h)?;
        let par_l2_sq = (R243_DEG as u128)
            .checked_mul(n_col as u128)?
            .checked_add(total_zk_bits as u128)?
            .checked_add(4u128.checked_mul(rad_m_l2_sq)?)?;
        let par_l2 = ceil_sqrt(par_l2_sq);
        let p_max_sq = p_max.checked_mul(p_max)?;
        let crt_l2_sq = p_max_sq
            .checked_mul(f_col_sq)?
            .checked_add((4 * R243_CHAL_WEIGHT as u128).checked_mul(m_tot as u128)?.checked_mul(rad_t_l2_sq)?)?
            .checked_add(p_max_sq.checked_mul(rad_h_l2_sq)?)?;
        let crt_l2 = ceil_sqrt(crt_l2_sq);
        let t0_factor = ceil_sqrt(12u128 * (4 * R243_CHAL_WEIGHT as u128) * (4 * R243_CHAL_WEIGHT as u128));
        let num_hiding_commits: u128 = if cop_bits_len > 0 { 3 } else { 2 };

        let mut kappa_0 = 3usize;
        let mut kappa_root = 3usize;
        let mut num_blinders = 0usize;
        let mut w1_bound_sq = 0u128;
        let mut beta_root_sq = 0u128;
        let mut beta_t0_sq = 0u128;
        let mut converged = false;

        for _ in 0..10 {
            let half_bt = 1u128 << (b_t - 1);
            let b_gt_sq = (m_tot as u128)
                .checked_mul(R243_NUM_PRIMES as u128)?
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_t_1)?;
            // `num_blinders` Module-LWE blinders per hiding commitment (`root`, `u_zk_commit`, and `u_cop_commit`).
            num_blinders = mlwe_hiding_min_blinders(kappa_root, half_bt as u64, tier);
            let b_bl_sq = (num_hiding_commits * num_blinders as u128)
                .checked_mul(DEG71 as u128)?
                .checked_mul(half_bt * half_bt)?;
            let b_gm_sq = (R243_DEG as u128).checked_mul(sq_m_1)?;
            let b_gh_sq = (R243_NUM_PRIMES as u128)
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_h_1)?;
            let b_zk_sq = total_zk_bits as u128;

            w1_bound_sq = b_z_sq
                .checked_add(b_gt_sq)?
                .checked_add(b_bl_sq)?
                .checked_add(b_gm_sq)?
                .checked_add(b_gh_sq)?
                .checked_add(b_zk_sq)?;
            if w1_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            // `LNP-Lite` extraction: `||W_1||_2 < sqrt(lnp_lite_proven_sq)` (Theorem 3 of ePrint 2026/1289 on the
            // masked first projection; mask digits proven binary by the `Phi_71` trace check).
            let (_, k_bits) = lnp_lite_projection_modulus(w1_bound_sq)?;
            let reps = tier.jl_reps();
            let n_b = (reps * 256 * k_bits as usize).div_ceil(DEG71) + (reps * 512).div_ceil(DEG71);
            let h_proj2 = (reps * 256 * (k_bits as usize + 1)) as u128;
            let t2 = 2 * 511 * h_proj2;
            if ((n_b * DEG71) as u128).checked_mul(t2.checked_mul(t2 + 1)?)? >= P as u128 {
                return None;
            }
            let b_ext = ceil_sqrt(lnp_lite_proven_sq(w1_bound_sq)?);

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

            let crt_wrap = crt_l2.checked_mul(b_ext)?;
            let par_wrap = par_l2.checked_mul(b_ext)?.checked_add(accept_max_u)?;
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
            cop_bits_len,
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
            num_blinders,
            b_z_sq,
            w1_bound_sq,
            beta_root_sq,
            beta_t0_sq,
            p_max_honest,
            parity_mask_max,
            parity_bits,
        })
    }
}

struct ZkParamsInner {
    shape: SlabLaBinius71ZkShape,
    crs_seed: [u8; 32],
    tier0_f_by_col: Vec<Vec<[i16; R243_DEG]>>,
    tier0_f_double_by_col: Vec<Vec<[u16; 2 * R243_IDX]>>,
    root_b_ntt: Vec<Vec<Ring71Ntt>>,
    zk_b_ntt: Vec<Vec<Ring71Ntt>>,
    cop_b_ntt: Vec<Vec<Ring71Ntt>>,
    lnp_shape: LnpLiteShape,
    lnp_crs: LnpLiteCrs,
}

/// Public parameters of zero-knowledge `SlabLaBinius71Zk` (`SLBZ` v2), cached per `(bit_vars, tier)`.
#[derive(Clone)]
pub struct SlabLaBinius71ZkParams {
    pub bit_vars: usize,
    pub shape: SlabLaBinius71ZkShape,
    inner: Arc<ZkParamsInner>,
}

fn sample_tier0_f_tables(
    rng: &mut XofRng,
    kappa_0: usize,
    n_col: usize,
) -> (Vec<Vec<[i16; R243_DEG]>>, Vec<Vec<[u16; 2 * R243_IDX]>>) {
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let mut tier0_f_by_col = vec![vec![[0i16; R243_DEG]; total_ru]; n_col];
    let mut tier0_f_double_by_col = vec![vec![[0u16; 2 * R243_IDX]; total_ru]; n_col];
    for (r, &p) in R243_PRIMES.iter().enumerate() {
        let p64 = p as u64;
        let threshold = p64.wrapping_neg() % p64;
        let row_seeds: Vec<[u8; 32]> = (0..kappa_0)
            .map(|_| {
                let mut s = [0u8; 32];
                rng.fill(&mut s);
                s
            })
            .collect();
        let rows: Vec<(Vec<[i16; R243_DEG]>, Vec<[u16; 2 * R243_IDX]>)> = par::map_range(kappa_0, 1, |u| {
            let mut rrng = XofRng::from_seed(row_seeds[u]);
            let mut centered = Vec::with_capacity(n_col);
            let mut doubled = Vec::with_capacity(n_col);
            for _ in 0..n_col {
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
            let ru = r * kappa_0 + u;
            for j in 0..n_col {
                tier0_f_by_col[j][ru] = c_col[j];
                tier0_f_double_by_col[j][ru] = d_col[j];
            }
        }
    }
    (tier0_f_by_col, tier0_f_double_by_col)
}

/// Exact deterministic verification that every prime `r`, every row `u < kappa_0`, and every
/// output coefficient `k < 162` of `A^{(r)} * z mod Phi_243` satisfies
/// `sum_{j < n_col} sum_{l < 162} w_{k, j, l}^2 <= p_r^2 * zk_tier0_crs_f_col_sq(n_col)`.
fn tier0_crs_row_l2_sq_ok(
    tier0_f_by_col: &[Vec<[i16; R243_DEG]>],
    kappa_0: usize,
    n_col: usize,
) -> bool {
    let f_col_sq = zk_tier0_crs_f_col_sq(n_col);
    for (r, &p) in R243_PRIMES.iter().enumerate() {
        let limit = (p as u128) * (p as u128) * f_col_sq;
        for u in 0..kappa_0 {
            let ru = r * kappa_0 + u;
            let mut total_sq: i128 = 0;
            let mut d_hi = [0i128; 81];
            let mut d_lo = [0i128; 81];
            for col in &tier0_f_by_col[..n_col] {
                let a = &col[ru];
                for t in 0..81 {
                    let al = a[t] as i128;
                    let ah = a[t + 81] as i128;
                    let al2 = al * al;
                    let ah2 = ah * ah;
                    let cross = 2 * al * ah;
                    total_sq += al2 + ah2;
                    d_hi[t] += ah2 - cross;
                    d_lo[t] += al2 - cross;
                }
            }
            let mut suf_hi: i128 = 0;
            for k in (0..81).rev() {
                if (total_sq + suf_hi) as u128 > limit {
                    return false;
                }
                suf_hi += d_hi[k];
            }
            let mut suf_lo: i128 = d_lo.iter().sum();
            let mut pre_hi: i128 = 0;
            for kk in 0..81 {
                pre_hi += d_hi[kk];
                suf_lo -= d_lo[kk];
                if (total_sq + pre_hi + suf_lo) as u128 > limit {
                    return false;
                }
            }
        }
    }
    true
}

fn build_zk_params_inner(
    bit_vars: usize,
    cop_bits_len: usize,
    tier: SecurityTier,
    seed: [u8; 32],
) -> Option<Arc<ZkParamsInner>> {
    let shape = SlabLaBinius71ZkShape::with_tier_and_cop_bits(bit_vars, cop_bits_len, tier)?;
    let lnp_shape = shape.lnp_shape()?;
    let mut rng = XofRng::from_seed(seed);
    let (tier0_f_by_col, tier0_f_double_by_col) = sample_tier0_f_tables(&mut rng, shape.kappa_0, shape.n_col);
    if !tier0_crs_row_l2_sq_ok(&tier0_f_by_col, shape.kappa_0, shape.n_col) {
        return None;
    }
    let root_b_ntt = sample_ring71_ntt_matrix(&mut rng, shape.kappa_root, shape.len_root_witness());
    let zk_b_ntt = sample_ring71_ntt_matrix(&mut rng, shape.kappa_root, shape.len_zk_witness());
    let cop_b_ntt = if shape.cop_bits_len > 0 {
        sample_ring71_ntt_matrix(&mut rng, shape.kappa_root, shape.len_cop_witness())
    } else {
        Vec::new()
    };
    let mut lnp_seed = [0u8; 32];
    rng.fill(&mut lnp_seed);
    let lnp_crs = LnpLiteCrs::setup(&lnp_shape, lnp_seed);
    Some(Arc::new(ZkParamsInner {
        shape,
        crs_seed: seed,
        tier0_f_by_col,
        tier0_f_double_by_col,
        root_b_ntt,
        zk_b_ntt,
        cop_b_ntt,
        lnp_shape,
        lnp_crs,
    }))
}

fn cached_zk_params_inner(bit_vars: usize, cop_bits_len: usize, tier: SecurityTier) -> Option<Arc<ZkParamsInner>> {
    type Cache = Mutex<HashMap<(usize, usize, u8), Arc<ZkParamsInner>>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let key = (bit_vars, cop_bits_len, tier as u8);
    if let Some(existing) = cache.lock().unwrap().get(&key).cloned() {
        return Some(existing);
    }
    let built = build_zk_params_inner(bit_vars, cop_bits_len, tier, LABINIUS71_ZK_CRS_SEED)?;
    let mut guard = cache.lock().unwrap();
    Some(guard.entry(key).or_insert_with(|| built.clone()).clone())
}

impl SlabLaBinius71ZkParams {
    pub fn for_layout_with_tier(layout: &Layout, tier: SecurityTier) -> Option<Self> {
        Self::with_tier(layout.bit_vars(), tier)
    }

    pub fn with_tier(bit_vars: usize, tier: SecurityTier) -> Option<Self> {
        Self::with_tier_and_cop_bits(bit_vars, 0, tier)
    }

    pub fn with_tier_and_cop_bits(bit_vars: usize, cop_bits_len: usize, tier: SecurityTier) -> Option<Self> {
        let inner = cached_zk_params_inner(bit_vars, cop_bits_len, tier)?;
        Some(Self { bit_vars, shape: inner.shape, inner })
    }

    pub fn tier0_delta0(&self) -> f64 {
        root_hermite_delta0_ring243(self.shape.beta_t0_sq, self.shape.kappa_0)
    }

    pub fn root_delta0(&self) -> f64 {
        root_hermite_delta0_ring71(self.shape.beta_root_sq, self.shape.kappa_root)
    }

    /// The `LNP-Lite` instance (and through it the non-zero-knowledge `OuterLab` tail plan).
    pub fn lnp_shape(&self) -> &LnpLiteShape {
        &self.inner.lnp_shape
    }

    pub fn check(&self) -> Result<(), LaBinius71Error> {
        let ok = self.bit_vars == self.shape.bit_vars
            && self.shape == self.inner.shape
            && self.inner.crs_seed == LABINIUS71_ZK_CRS_SEED
            && self.shape.l_row + self.shape.l_col + R243_LEAF_LOG2 == self.bit_vars
            && self.inner.lnp_shape.s_rings == self.shape.w1_len();
        if ok { Ok(()) } else { Err(LaBinius71Error::Shape) }
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let s = &self.shape;
        let mut out = Vec::with_capacity(4 + 32 + 8 * 14 + 128);
        out.extend_from_slice(&SLAB_LABINIUS71_ZK_MAGIC);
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
            s.num_blinders,
        ] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out.extend_from_slice(&s.b_z_sq.to_le_bytes());
        out.extend_from_slice(&s.w1_bound_sq.to_le_bytes());
        out.push(SLBZ_WIRE_VERSION);
        if s.cop_bits_len > 0 {
            out.extend_from_slice(&(s.cop_bits_len as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.inner.lnp_shape.descriptor_with_crs(&self.inner.lnp_crs.seed));
        out
    }
}

/// One-time `SLBZ` commitment state (all internal fields strictly private & non-`Clone`).
pub struct SlabLaBinius71ZkCommitState {
    blind_row: Vec<Gf162>,
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    g_t: Vec<Ring71Coeff>,
    blinders: Vec<Ring71Coeff>,
    mask_raw: [i64; R243_DEG],
    g_m: Vec<Ring71Coeff>,
    root: OuterLab71Commitment,
    tier0_adds: usize,
}

impl SlabLaBinius71ZkCommitState {
    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    pub fn tier0_adds(&self) -> usize {
        self.tier0_adds
    }
}

/// Byte breakdown of a canonical [`SlabLaBinius71ZkProof`] (`SLBZ` v2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabLaBinius71ZkBytes {
    pub magic: usize,
    pub root: usize,
    pub u_cop_commit: usize,
    pub u_zk_commit: usize,
    pub zk_batch: usize,
    pub masked_s_evals: usize,
    pub zk_rs_and_rows: usize,
    pub blinded_parity: usize,
    /// `LNP-Lite` outer commitments, masked projections, trace masks and garbage.
    pub lnp: usize,
    /// The non-zero-knowledge `OuterLab` tail over the masked opening.
    pub tail: usize,
}

impl SlabLaBinius71ZkBytes {
    pub fn total(&self) -> usize {
        self.magic
            + self.root
            + self.u_cop_commit
            + self.u_zk_commit
            + self.zk_batch
            + self.masked_s_evals
            + self.zk_rs_and_rows
            + self.blinded_parity
            + self.lnp
            + self.tail
    }
}

/// Zero-knowledge `LaBinius71` proof (`SLBZ` v2): the masked front end (masks `S_0..S_127`, the
/// `GF(2^320)` batching sumcheck, the `(N - 7)`-round `GF(2^162)` ring-switching sumcheck, all
/// `m_rows` Tier-0 row evaluations `Y_i` under committed masks and a random `{0, 1}` blinding row)
/// followed by the `LNP-Lite` proof of the `W_1` relation and its `OuterLab` tail (see the Section 9
/// scope note for exactly what is simulated and the two statistical terms).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlabLaBinius71ZkProof {
    pub root: OuterLab71Commitment,
    /// Optional hiding `Ring71` commitment to coprocessor `MaskBank` + sparse `b = 1` blinding
    /// prefix (`Some` iff `params.shape.cop_bits_len > 0`).
    pub u_cop_commit: Option<OuterLab71Commitment>,
    pub u_zk_commit: OuterLab71Commitment,
    pub batch_mask_sum: BinExt,
    pub batch_rounds: Vec<[BinExt; 2]>,
    pub masked_s_evals: [BinExt; R243_LEAF_BITS],
    pub rs_mask_sum: Gf162,
    pub rs_rounds: Vec<[Gf162; 2]>,
    pub masked_row_evals: Vec<Gf162>,
    pub y_blind: Gf162,
    pub blinded_parity: [i64; R243_DEG],
    pub lnp: LnpLiteProof,
}

impl SlabLaBinius71ZkProof {
    fn gf162_packed_count(bit_vars: usize, m_rows: usize) -> usize {
        let hi_vars = bit_vars - R243_LEAF_LOG2;
        1 + 2 * hi_vars + m_rows + 1
    }

    pub fn bytes(&self, params: &SlabLaBinius71ZkParams) -> SlabLaBinius71ZkBytes {
        let gf_cnt = Self::gf162_packed_count(params.bit_vars, params.shape.m_rows);
        SlabLaBinius71ZkBytes {
            magic: SLAB_LABINIUS71_ZK_MAGIC.len() + 1,
            root: params.shape.commit_wire_bytes(),
            u_cop_commit: if params.shape.cop_bits_len > 0 { params.shape.commit_wire_bytes() } else { 0 },
            u_zk_commit: params.shape.commit_wire_bytes(),
            zk_batch: (1 + 2 * self.batch_rounds.len()) * BIN_EXT_BYTES,
            masked_s_evals: R243_LEAF_BITS * BIN_EXT_BYTES,
            zk_rs_and_rows: (gf_cnt * R243_DEG).div_ceil(8),
            blinded_parity: (R243_DEG * params.shape.parity_bits).div_ceil(8),
            lnp: self.lnp.bytes(params.lnp_shape()).total() - self.lnp.tail.wire_bytes(),
            tail: self.lnp.tail.wire_bytes(),
        }
    }

    pub fn to_bytes(&self, params: &SlabLaBinius71ZkParams) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&SLAB_LABINIUS71_ZK_MAGIC);
        out.push(SLBZ_WIRE_VERSION);
        out.extend_from_slice(&self.root.to_wire_bytes());
        if params.shape.cop_bits_len > 0 {
            let cop = self.u_cop_commit.as_ref().expect("cop_bits_len > 0 requires u_cop_commit");
            out.extend_from_slice(&cop.to_wire_bytes());
        }
        out.extend_from_slice(&self.u_zk_commit.to_wire_bytes());
        out.extend_from_slice(&self.batch_mask_sum.to_bytes());
        for r in &self.batch_rounds {
            out.extend_from_slice(&r[0].to_bytes());
            out.extend_from_slice(&r[1].to_bytes());
        }
        for s in &self.masked_s_evals {
            out.extend_from_slice(&s.to_bytes());
        }
        let mut gf = Vec::with_capacity(Self::gf162_packed_count(params.bit_vars, params.shape.m_rows));
        gf.push(self.rs_mask_sum);
        for r in &self.rs_rounds {
            gf.push(r[0]);
            gf.push(r[1]);
        }
        gf.extend_from_slice(&self.masked_row_evals);
        gf.push(self.y_blind);
        out.extend_from_slice(&pack_gf162_slice(&gf));
        out.extend_from_slice(&pack_signed_162(&self.blinded_parity, params.shape.parity_bits));
        out.extend_from_slice(&self.lnp.to_bytes(params.lnp_shape()));
        debug_assert_eq!(out.len(), self.bytes(params).total());
        out
    }

    pub fn from_bytes(params: &SlabLaBinius71ZkParams, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let s = &params.shape;
        let (magic, rest) = bytes.split_at_checked(SLAB_LABINIUS71_ZK_MAGIC.len())?;
        if magic != SLAB_LABINIUS71_ZK_MAGIC {
            return None;
        }
        let (ver, rest) = rest.split_first()?;
        if *ver != SLBZ_WIRE_VERSION {
            return None;
        }
        let (root_b, rest) = rest.split_at_checked(s.commit_wire_bytes())?;
        let root = OuterLab71Commitment::from_wire_bytes(s.kappa_root, root_b)?;
        let (u_cop_commit, rest) = if s.cop_bits_len > 0 {
            let (cop_b, rest) = rest.split_at_checked(s.commit_wire_bytes())?;
            (Some(OuterLab71Commitment::from_wire_bytes(s.kappa_root, cop_b)?), rest)
        } else {
            (None, rest)
        };
        let (uzk_b, rest) = rest.split_at_checked(s.commit_wire_bytes())?;
        let u_zk_commit = OuterLab71Commitment::from_wire_bytes(s.kappa_root, uzk_b)?;

        let (bms_b, rest) = rest.split_at_checked(BIN_EXT_BYTES)?;
        let batch_mask_sum = BinExt::from_bytes(bms_b.try_into().ok()?);
        let (br_b, rest) = rest.split_at_checked(2 * params.bit_vars * BIN_EXT_BYTES)?;
        let mut br_chunks = br_b.chunks_exact(BIN_EXT_BYTES);
        let mut batch_rounds = Vec::with_capacity(params.bit_vars);
        for _ in 0..params.bit_vars {
            let c0 = BinExt::from_bytes(br_chunks.next()?.try_into().ok()?);
            let c2 = BinExt::from_bytes(br_chunks.next()?.try_into().ok()?);
            batch_rounds.push([c0, c2]);
        }

        let (ms_b, rest) = rest.split_at_checked(R243_LEAF_BITS * BIN_EXT_BYTES)?;
        let masked_s_evals: [BinExt; R243_LEAF_BITS] = core::array::from_fn(|k| {
            BinExt::from_bytes(ms_b[k * BIN_EXT_BYTES..(k + 1) * BIN_EXT_BYTES].try_into().unwrap())
        });

        let hi_vars = params.bit_vars - R243_LEAF_LOG2;
        let gf_cnt = Self::gf162_packed_count(params.bit_vars, s.m_rows);
        let gf_bytes_len = (gf_cnt * R243_DEG).div_ceil(8);
        let (gf_b, rest) = rest.split_at_checked(gf_bytes_len)?;
        let gf = unpack_gf162_slice(gf_cnt, gf_b)?;
        let rs_mask_sum = gf[0];
        let rs_rounds: Vec<[Gf162; 2]> = (0..hi_vars).map(|i| [gf[1 + 2 * i], gf[2 + 2 * i]]).collect();
        let row_off = 1 + 2 * hi_vars;
        let masked_row_evals = gf[row_off..row_off + s.m_rows].to_vec();
        let y_blind = gf[row_off + s.m_rows];

        let par_bytes_len = (R243_DEG * s.parity_bits).div_ceil(8);
        let (par_b, rest) = rest.split_at_checked(par_bytes_len)?;
        let blinded_parity = unpack_signed_162(par_b, s.parity_bits)?;

        let lnp = LnpLiteProof::from_bytes(params.lnp_shape(), rest)?;
        Some(Self {
            root,
            u_cop_commit,
            u_zk_commit,
            batch_mask_sum,
            batch_rounds,
            masked_s_evals,
            rs_mask_sum,
            rs_rounds,
            masked_row_evals,
            y_blind,
            blinded_parity,
            lnp,
        })
    }
}

/// Commit one Tier-0 `R_243` bit row (`162` bits per leaf) using additions only.
fn commit_tier0_gf162_row(
    f_double: &[Vec<[u16; 2 * R243_IDX]>],
    kappa_0: usize,
    row_leaves: &[Gf162],
) -> (Vec<Vec<[i16; R243_DEG]>>, usize) {
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let n_col = row_leaves.len();
    let mut acc64 = vec![[0u64; R243_IDX]; total_ru];
    let mut acc32 = vec![[0u32; R243_IDX]; total_ru];
    let mut adds = 0usize;
    for col in 0..n_col {
        let leaf = row_leaves[col];
        if (leaf.0[0] | leaf.0[1] | leaf.0[2]) != 0 {
            let col_tbl = &f_double[col];
            for (limb_idx, mut w) in leaf.0.into_iter().enumerate() {
                let k_off = limb_idx * 64;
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
}

fn finish_zk_root_from_tier0(
    params: &SlabLaBinius71ZkParams,
    blind_row: Vec<Gf162>,
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    mask_raw: [i64; R243_DEG],
    blinder_seed: [u8; 32],
    tier0_adds: usize,
) -> SlabLaBinius71ZkCommitState {
    let s = &params.shape;
    debug_assert_eq!(tier0.len(), s.m_rows_total());
    let mut flat_t = Vec::with_capacity(s.m_rows_total() * R243_NUM_PRIMES * s.kappa_0 * R243_DEG);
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
    let blinders: Vec<Ring71Coeff> = (0..s.num_blinders())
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
    SlabLaBinius71ZkCommitState {
        blind_row,
        tier0,
        g_t,
        blinders,
        mask_raw,
        g_m,
        root: OuterLab71Commitment(root_vec),
        tier0_adds,
    }
}

/// Commit a `dsig-slab` [`Bits`] table under [`SlabLaBinius71ZkParams`] with 1 fresh random
/// `{0, 1}` Tier-0 blinding row `W_{m_rows}` and Module-LWE root blinders.
pub fn commit_slab_labinius71_zk(
    params: &SlabLaBinius71ZkParams,
    table: &Bits<'_>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71ZkCommitState, LaBinius71Error> {
    params.check()?;
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    let s = &params.shape;
    let f_double = &params.inner.tier0_f_double_by_col;
    let blind_row: Vec<Gf162> = (0..s.n_col)
        .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
        .collect();
    let rows: Vec<(Vec<Vec<[i16; R243_DEG]>>, usize)> = par::map_range(s.m_rows_total(), 1, |row| {
        if row < s.m_rows {
            let leaves: Vec<Gf162> = (0..s.n_col)
                .map(|col| {
                    let w_idx = (row * s.n_col + col) * 2;
                    Gf162::from_128_bits(table.words[w_idx], table.words[w_idx + 1])
                })
                .collect();
            commit_tier0_gf162_row(f_double, s.kappa_0, &leaves)
        } else {
            commit_tier0_gf162_row(f_double, s.kappa_0, &blind_row)
        }
    });
    let mut tier0 = Vec::with_capacity(s.m_rows_total());
    let mut total_adds = 0usize;
    for (rt, a) in rows {
        tier0.push(rt);
        total_adds += a;
    }
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let mask_raw = sample_signed_162(rng, params.shape.parity_mask_max);
    let state = finish_zk_root_from_tier0(params, blind_row, tier0, mask_raw, blinder_seed, total_adds);
    t.absorb_header(LABEL_ZK_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ZK_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// [`commit_slab_labinius71_zk`] seeded from the OS CSPRNG.
pub fn commit_slab_labinius71_zk_os(
    params: &SlabLaBinius71ZkParams,
    table: &Bits<'_>,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71ZkCommitState, LaBinius71Error> {
    let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
    commit_slab_labinius71_zk(params, table, &mut rng, t)
}

/// Verifier-side binding matching [`commit_slab_labinius71_zk`].
pub fn bind_slab_labinius71_zk(
    params: &SlabLaBinius71ZkParams,
    root: &OuterLab71Commitment,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if root.rank() != params.shape.kappa_root {
        return Err(LaBinius71Error::Shape);
    }
    t.absorb_header(LABEL_ZK_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ZK_ROOT, &root.to_wire_bytes());
    Ok(())
}

/// Adversarial test helper: commit raw `R_243` leaves (allowing nonzero coeffs in `128..162`)
/// alongside a fresh random blinding row `W_{m_rows}` under `SLBZ`.
pub fn commit_raw_r243_leaves_zk(
    params: &SlabLaBinius71ZkParams,
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71ZkCommitState, LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    if raw_leaves.len() != s.m_rows || raw_leaves.iter().any(|r| r.len() != s.n_col) {
        return Err(LaBinius71Error::Shape);
    }
    let blind_row: Vec<Gf162> = (0..s.n_col)
        .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
        .collect();
    let f_by_col = &params.inner.tier0_f_by_col;
    let f_double = &params.inner.tier0_f_double_by_col;
    let mut tier0: Vec<Vec<Vec<[i16; R243_DEG]>>> = par::map_range(s.m_rows, 1, |row| {
        let mut row_t = vec![vec![[0i16; R243_DEG]; s.kappa_0]; R243_NUM_PRIMES];
        for r in 0..R243_NUM_PRIMES {
            let p = R243_PRIMES[r];
            let p64 = p as u64;
            let leaf_ntt: Vec<[u16; R243_DEG]> = (0..s.n_col)
                .map(|j| {
                    let red: [u16; R243_DEG] =
                        core::array::from_fn(|k| reduce_signed_mod_p(raw_leaves[row][j][k] as i32, p));
                    ntt162_forward(r, &red)
                })
                .collect();
            for u in 0..s.kappa_0 {
                let ru = r * s.kappa_0 + u;
                let mut acc = [0u64; R243_DEG];
                for j in 0..s.n_col {
                    let f_red: [u16; R243_DEG] =
                        core::array::from_fn(|k| reduce_signed_mod_p(f_by_col[j][ru][k] as i32, p));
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
    let (blind_t, _) = commit_tier0_gf162_row(f_double, s.kappa_0, &blind_row);
    tier0.push(blind_t);
    let mut blinder_seed = [0u8; 32];
    rng.fill(&mut blinder_seed);
    let mask_raw = sample_signed_162(rng, params.shape.parity_mask_max);
    let state = finish_zk_root_from_tier0(params, blind_row, tier0, mask_raw, blinder_seed, 0);
    t.absorb_header(LABEL_ZK_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_ZK_ROOT, &state.root.to_wire_bytes());
    Ok(state)
}

/// Opening-time mask bundle committed into `u_zk_commit` before any opening challenge is drawn.
#[derive(Clone, Debug, PartialEq, Eq)]
struct ZkOpeningMasks {
    g_batch: BinExtChar2Mask,
    delta_s: [BinExt; R243_LEAF_BITS],
    g_rs: Gf162Char2Mask,
    delta_y: Vec<Gf162>,
}

impl ZkOpeningMasks {
    fn random(bit_vars: usize, m_rows: usize, rng: &mut XofRng) -> Self {
        let hi_vars = bit_vars - R243_LEAF_LOG2;
        let g_batch = BinExtChar2Mask::random(bit_vars, rng);
        let delta_s: [BinExt; R243_LEAF_BITS] =
            core::array::from_fn(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))));
        let g_rs = Gf162Char2Mask::random(hi_vars, rng);
        let delta_y: Vec<Gf162> = (0..m_rows)
            .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
            .collect();
        Self { g_batch, delta_s, g_rs, delta_y }
    }

    fn flatten_bits(&self) -> Vec<u8> {
        let bit_vars = self.g_batch.vars();
        let hi_vars = self.g_rs.vars();
        let total = (3 * bit_vars + R243_LEAF_BITS) * 320 + (3 * hi_vars + self.delta_y.len()) * R243_DEG;
        let mut bits = Vec::with_capacity(total);
        for p in &self.g_batch.polys {
            for &e in p {
                for t in 0..320 {
                    bits.push(binext_bit(e, t) as u8);
                }
            }
        }
        for &e in &self.delta_s {
            for t in 0..320 {
                bits.push(binext_bit(e, t) as u8);
            }
        }
        for p in &self.g_rs.polys {
            for &e in p {
                for b in 0..R243_DEG {
                    bits.push(e.bit(b) as u8);
                }
            }
        }
        for &e in &self.delta_y {
            for b in 0..R243_DEG {
                bits.push(e.bit(b) as u8);
            }
        }
        debug_assert_eq!(bits.len(), total);
        bits
    }
}

fn pack_bits_into_ring71(bits: &[u8], num_rings: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; num_rings];
    for (idx, &b) in bits.iter().enumerate() {
        if b != 0 {
            out[idx / DEG71].0[idx % DEG71] = Fp::ONE;
        }
    }
    out
}

/// Bind `claims` into `t` and return batching coefficients `gamma^0, gamma^1, ...`.
fn zk_bind_claims(t: &mut BinTranscript, num_vars: usize, claims: &[Claim]) -> Vec<BinExt> {
    t.absorb_words(LABEL_ZK_BATCH_HDR, &[num_vars as u64, claims.len() as u64]);
    for (z, v) in claims {
        t.absorb_ext(LABEL_ZK_BATCH_PT, z);
        t.absorb_ext(LABEL_ZK_BATCH_VAL, &[*v]);
    }
    let gamma = t.challenge_ext();
    core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma))
        .take(claims.len())
        .collect()
}

/// Build the combined `Gf162` linear functional `omega_hat[0..zk_mask_bits]` for `u_zk_bits`:
/// `(E3) + mu_1 * (E1) + mu_2 * (E2)` (shared identically between prover and verifier).
#[allow(clippy::too_many_arguments)]
fn build_zk_omega_hat(
    bit_vars: usize,
    r_point: &[BinExt],
    rho_batch: BinExt,
    q_at_r_inv: BinExt,
    lambda: Gf162,
    s_point: &[Gf162],
    rho_rs: Gf162,
    a_star: Gf162,
    alpha_row: &[Gf162],
    c_rows: &[[i8; R243_DEG]],
    kappa_1: Gf162,
    mu_1: Gf162,
    mu_2: Gf162,
) -> Vec<Gf162> {
    let hi_vars = bit_vars - R243_LEAF_LOG2;
    let m_rows = alpha_row.len();
    let total = (3 * bit_vars + R243_LEAF_BITS) * 320 + (3 * hi_vars + m_rows) * R243_DEG;
    let mut omega = vec![Gf162::ZERO; total];

    let lut_k1 = build_lambda_byte_lut(kappa_1);
    let eq_lo = bin_eq_table(&r_point[..R243_LEAF_LOG2]);

    // Precompute `suffix_r[k] = prod_{j >= k} r_j` for `g_batch(r)`.
    let mut suffix_r = vec![BinExt::ONE; bit_vars + 1];
    for k in (0..bit_vars).rev() {
        suffix_r[k] = suffix_r[k + 1] * r_point[k];
    }
    let batch_scale = rho_batch * q_at_r_inv;
    let mut batch_mults = Vec::with_capacity(3 * bit_vars);
    let mut prefix_r = BinExt::ONE;
    for k in 0..bit_vars {
        let rk = r_point[k];
        let prod_other = batch_scale * prefix_r * suffix_r[k + 1];
        batch_mults.push(prod_other);
        batch_mults.push(prod_other * rk);
        batch_mults.push(prod_other * rk * rk);
        prefix_r = prefix_r * rk;
    }

    // Regions 0 (`g_batch`) & 1 (`delta_s` part E1): `mu_1 * L_{kappa_1}(c * e_t)` in parallel.
    let binext_items = 3 * bit_vars + R243_LEAF_BITS;
    let e1_blocks: Vec<[Gf162; 320]> = par::map_range(binext_items, 8, |idx| {
        let c = if idx < 3 * bit_vars {
            batch_mults[idx]
        } else {
            eq_lo[idx - 3 * bit_vars]
        };
        let mut blk = [Gf162::ZERO; 320];
        let mut cur_y = c;
        for limb in 0..5 {
            let mut cur = cur_y;
            let base = limb * 64;
            for b in 0..64 {
                blk[base + b] = mu_1.mul(eval_lambda_lin(cur, &lut_k1));
                cur = binext_mul_x(cur);
            }
            cur_y = binext_mul_y(cur_y);
        }
        blk
    });
    for (idx, blk) in e1_blocks.iter().enumerate() {
        omega[idx * 320..(idx + 1) * 320].copy_from_slice(blk);
    }

    // Region 1 (`delta_s` part E2): add `mu_2 * P_d * lambda^t * X^k` for `k < 128, t < 320`.
    let p_d = s_point.iter().copied().fold(Gf162::ONE, |acc, x| acc.mul(x));
    let mut mu2_pd_lam = [Gf162::ZERO; 320];
    let mut cur_l = mu_2.mul(p_d);
    for slot in &mut mu2_pd_lam {
        *slot = cur_l;
        cur_l = cur_l.mul(lambda);
    }
    let off_ds = 3 * bit_vars * 320;
    for (t, &base_val) in mu2_pd_lam.iter().enumerate() {
        let mut cur = base_val;
        for k in 0..R243_LEAF_BITS {
            omega[off_ds + k * 320 + t] = omega[off_ds + k * 320 + t].add(cur);
            cur = cur.mul_x();
        }
    }

    // Region 2 (`g_rs`): `mu_2 * rho_rs * prod_{j != k} s_j * s_k^deg * X^b`.
    let mut suffix_s = vec![Gf162::ONE; hi_vars + 1];
    for k in (0..hi_vars).rev() {
        suffix_s[k] = suffix_s[k + 1].mul(s_point[k]);
    }
    let mut pos = off_ds + R243_LEAF_BITS * 320;
    let mut prefix_s = Gf162::ONE;
    let mu2_rho_rs = mu_2.mul(rho_rs);
    for k in 0..hi_vars {
        let sk = s_point[k];
        let base_c = mu2_rho_rs.mul(prefix_s.mul(suffix_s[k + 1]));
        let c_degs = [base_c, base_c.mul(sk), base_c.mul(sk.square())];
        for mut cur in c_degs {
            for _ in 0..R243_DEG {
                omega[pos] = cur;
                pos += 1;
                cur = cur.mul_x();
            }
        }
        prefix_s = prefix_s.mul(sk);
    }

    // Region 3 (`delta_y`): `((c_i mod 2) + mu_2 * A_star * alpha_row[i]) * X^b`.
    let mu2_a = mu_2.mul(a_star);
    for i in 0..m_rows {
        let mut cur = chal_to_gf162(&c_rows[i]).add(mu2_a.mul(alpha_row[i]));
        for _ in 0..R243_DEG {
            omega[pos] = cur;
            pos += 1;
            cur = cur.mul_x();
        }
    }
    debug_assert_eq!(pos, total);
    omega
}

/// Build a 21-byte lookup table (`21 x 256` `Fp` entries) for evaluating
/// `scale * sum_{k < 162} bit_k(e) * theta^k` in `Fp61` in 21 additions per `Gf162`.
fn build_gf162_theta_lut(theta: Fp, scale: Fp) -> [[Fp; 256]; 21] {
    let mut pows = [Fp::ZERO; R243_DEG];
    let mut cur = scale;
    for slot in &mut pows {
        *slot = cur;
        cur *= theta;
    }
    let mut lut = [[Fp::ZERO; 256]; 21];
    for b in 0..21 {
        let max_bits = (R243_DEG - 8 * b).min(8);
        let lim = 1usize << max_bits;
        let tbl = &mut lut[b];
        for m in 1..lim {
            let lsb = m.trailing_zeros() as usize;
            tbl[m] = tbl[m & (m - 1)] + pows[8 * b + lsb];
        }
    }
    lut
}

#[inline]
fn eval_gf162_theta_lut(e: Gf162, lut: &[[Fp; 256]; 21]) -> Fp {
    let mut acc = 0u128;
    let mut w0 = e.0[0];
    for b in 0..8 {
        acc += lut[b][(w0 & 0xff) as usize].value() as u128;
        w0 >>= 8;
    }
    let mut w1 = e.0[1];
    for b in 8..16 {
        acc += lut[b][(w1 & 0xff) as usize].value() as u128;
        w1 >>= 8;
    }
    let mut w2 = e.0[2];
    for b in 16..21 {
        acc += lut[b][(w2 & 0xff) as usize].value() as u128;
        w2 >>= 8;
    }
    Fp::from_u128(acc)
}

/// Build the `Gf162` linear functional `omega_cop[0..cop_bits_len]` over committed coprocessor
/// bits (`blind_prefix` bits `0..blind_bits`, then `MaskBank` `BinExt` bits `blind_bits..`):
/// * `u < blind_bits`: `mu_1 * L_{kappa_1}(blind_scale * w_blind[u])` (sparse `b = 1` blinding term of E1);
/// * `slot < cop_mask_slots, t < 320`: `mu_1 * L_{kappa_1}(eta_mask * w_bank[slot] * basis(t))` (batched E4).
#[allow(clippy::too_many_arguments)]
fn build_zk_cop_omega_hat(
    w_pad: &[BinExt],
    blind_scale: BinExt,
    w_bank: &[BinExt],
    eta_mask: BinExt,
    kappa_1: Gf162,
    mu_1: Gf162,
) -> Vec<Gf162> {
    debug_assert_eq!(w_pad.len(), w_bank.len());
    let num_slots = w_bank.len();
    let total = 320 * num_slots;
    let mut omega = vec![Gf162::ZERO; total];
    let lut_k1 = build_lambda_byte_lut(kappa_1);

    if num_slots > 0 && (blind_scale != BinExt::ZERO || eta_mask != BinExt::ZERO) {
        let bank_blocks: Vec<[Gf162; 320]> = par::map_range(num_slots, 16, |slot| {
            let c = (blind_scale * w_pad[slot]) ^ (eta_mask * w_bank[slot]);
            let mut blk = [Gf162::ZERO; 320];
            if c == BinExt::ZERO {
                return blk;
            }
            let mut cur_y = c;
            for limb in 0..5 {
                let mut cur = cur_y;
                let base = limb * 64;
                for b in 0..64 {
                    blk[base + b] = mu_1.mul(eval_lambda_lin(cur, &lut_k1));
                    cur = binext_mul_x(cur);
                }
                cur_y = binext_mul_y(cur_y);
            }
            blk
        });
        for (slot, blk) in bank_blocks.iter().enumerate() {
            let off = slot * 320;
            omega[off..off + 320].copy_from_slice(blk);
        }
    }
    omega
}

#[allow(clippy::too_many_arguments)]
fn build_zk_round0_extra_traces<T: WordChannel>(
    params: &SlabLaBinius71ZkParams,
    c_rows: &[[i8; R243_DEG]],
    beta_col: &[Gf162],
    omega_hat: &[Gf162],
    omega_cop: &[Gf162],
    blinded_parity: &[i64; R243_DEG],
    tr: &mut T,
) -> Vec<ExtraTrace> {
    let s = &params.shape;
    debug_assert_eq!(omega_cop.len(), s.cop_bits_len);
    let m_tot = s.m_rows_total();
    let n_col = s.n_col;
    let kappa_0 = s.kappa_0;
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let f_by_col = &params.inner.tier0_f_by_col;

    let off_z = 0usize;
    let off_gt = off_z + s.rings_z();
    let off_gm = off_gt + s.rings_gt() + s.num_blinders();
    let off_gh = off_gm + s.rings_gm();
    let off_zk = off_gh + s.rings_gh();
    let off_cop = off_zk + s.len_zk_witness();

    let mut sigma1 = [Fp::ZERO; JL_COPIES];
    let mut theta = [Fp::ZERO; JL_COPIES];
    let mut phi243 = [Fp::ZERO; JL_COPIES];
    let mut psi = [Fp::ZERO; JL_COPIES];
    let mut sigma2 = [Fp::ZERO; JL_COPIES];
    for t in 0..JL_COPIES {
        sigma1[t] = tr.challenge::<Fp>();
        theta[t] = tr.challenge::<Fp>();
        psi[t] = tr.challenge::<Fp>();
        sigma2[t] = tr.challenge::<Fp>();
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

    const BIAS: i32 = 16_384;
    let fp_bias = Fp::new(BIAS as u64);
    let psi_bias_sub: [Fp; JL_COPIES] = core::array::from_fn(|t| {
        psi_scaled[t].iter().copied().fold(Fp::ZERO, |acc, x| acc + x) * fp_bias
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

    let c_trans: Vec<[[Fp; R243_DEG]; JL_COPIES]> = (0..m_tot)
        .map(|i| {
            let c_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(c_rows[i][k] as i64));
            core::array::from_fn(|t| transpose_mul_phi243_geom(theta[t], phi243[t], &c_fp))
        })
        .collect();

    let theta_luts: [[[Fp; 256]; 21]; JL_COPIES] =
        core::array::from_fn(|t| build_gf162_theta_lut(theta[t], sigma2[t]));
    let zk_w_rows: Vec<[Fp; JL_COPIES]> = par::map_range(omega_hat.len(), 512, |idx| {
        let om = omega_hat[idx];
        if om == Gf162::ZERO {
            [Fp::ZERO; JL_COPIES]
        } else {
            core::array::from_fn(|t| eval_gf162_theta_lut(om, &theta_luts[t]))
        }
    });
    let cop_w_rows: Vec<[Fp; JL_COPIES]> = if omega_cop.is_empty() {
        Vec::new()
    } else {
        par::map_range(omega_cop.len(), 1024, |idx| {
            let om = omega_cop[idx];
            if om == Gf162::ZERO {
                [Fp::ZERO; JL_COPIES]
            } else {
                core::array::from_fn(|t| eval_gf162_theta_lut(om, &theta_luts[t]))
            }
        })
    };

    let total_coeffs = s.w1_len() * DEG71;
    let base_z = off_z * DEG71;
    let base_gt = off_gt * DEG71;
    let base_gm = off_gm * DEG71;
    let base_gh = off_gh * DEG71;
    let base_zk = off_zk * DEG71;
    let base_cop = off_cop * DEG71;

    let mut weights: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; total_coeffs]);
    for t in 0..JL_COPIES {
        let dst = &mut weights[t];
        for j in 0..n_col {
            let b = base_z + j * R243_DEG;
            dst[b..b + R243_DEG].copy_from_slice(&z_cols[j][t]);
        }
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

        for (idx, row) in zk_w_rows.iter().enumerate() {
            dst[base_zk + idx] = row[t];
        }
        for (idx, row) in cop_w_rows.iter().enumerate() {
            dst[base_cop + idx] = row[t];
        }
    }

    vec![ExtraTrace { offset_rings: 0, weights, targets }]
}

/// The full-domain `W_1` relation: `B_root W_1[root] = root`, `B_zk W_1[zk] = u_zk_commit`,
/// and (when `cop_bits_len > 0`) `B_cop W_1[cop] = u_cop_commit`, batched with powers of `alpha`
/// into one `<lin, W_1> = rhs`.
fn build_zk_w1_relation(
    params: &SlabLaBinius71ZkParams,
    root: &OuterLab71Commitment,
    u_zk_commit: &OuterLab71Commitment,
    u_cop_commit: Option<&OuterLab71Commitment>,
    alpha: &Ring71Ntt,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let s = &params.shape;
    let off_root = s.rings_z();
    let len_root = s.len_root_witness();
    let off_zk = off_root + len_root + s.rings_gh();
    let len_zk = s.len_zk_witness();
    let off_cop = off_zk + len_zk;
    let len_cop = s.len_cop_witness();
    let mut cur = *alpha;
    let mut rhs_acc = Ring71Acc::ZERO;
    let mut pows = |commit: &OuterLab71Commitment, acc: &mut Ring71Acc| -> Vec<Ring71Ntt> {
        (0..s.kappa_root)
            .map(|r| {
                let w = cur;
                cur = cur.mul(alpha).reduce().to_ntt();
                acc.add_assign(&w.mul(&commit.0[r].to_ntt()));
                w
            })
            .collect()
    };
    let w_root = pows(root, &mut rhs_acc);
    let w_zk = pows(u_zk_commit, &mut rhs_acc);
    let w_cop = u_cop_commit.map(|c| pows(c, &mut rhs_acc));
    let rows = |mat: &[Vec<Ring71Ntt>], ws: &[Ring71Ntt], col: usize| -> Ring71Ntt {
        let mut acc = Ring71Acc::ZERO;
        for r in 0..s.kappa_root {
            acc.add_assign(&mat[r][col].mul(&ws[r]));
        }
        acc.reduce().to_ntt()
    };
    let lin = par::map_range(s.w1_len(), 128, |idx| {
        if (off_root..off_root + len_root).contains(&idx) {
            rows(&params.inner.root_b_ntt, &w_root, idx - off_root)
        } else if (off_zk..off_zk + len_zk).contains(&idx) {
            rows(&params.inner.zk_b_ntt, &w_zk, idx - off_zk)
        } else if let Some(ref wc) = w_cop
            && (off_cop..off_cop + len_cop).contains(&idx)
        {
            rows(&params.inner.cop_b_ntt, wc, idx - off_cop)
        } else {
            Ring71Ntt::ZERO
        }
    });
    (lin, rhs_acc.reduce())
}

/// The `LNP-Lite` statement of `SLBZ` v2 over `W_1`, built from the transcript after `LNP-Lite` has
/// bound `W_1` (outer commitment to `t_s`), the masked projections and `t_v`: the three random
/// `F_p` combinations of the CRT quotients and the blinded-parity relation, and the batched
/// `root` / `u_zk_commit` (/ `u_cop_commit`) openings.
#[allow(clippy::too_many_arguments)]
fn zk_w1_statement<T: WordChannel>(
    params: &SlabLaBinius71ZkParams,
    root: &OuterLab71Commitment,
    u_zk_commit: &OuterLab71Commitment,
    u_cop_commit: Option<&OuterLab71Commitment>,
    c_rows: &[[i8; R243_DEG]],
    beta_col: &[Gf162],
    omega_hat: &[Gf162],
    omega_cop: &[Gf162],
    blinded_parity: &[i64; R243_DEG],
    tr: &mut T,
) -> LnpStatement {
    let extras = build_zk_round0_extra_traces(params, c_rows, beta_col, omega_hat, omega_cop, blinded_parity, tr);
    let alpha = sample_uniform71(tr, b"labinius71-zk/alpha0").to_ntt();
    let (lin, rhs) = build_zk_w1_relation(params, root, u_zk_commit, u_cop_commit, &alpha);
    let mut traces = Vec::with_capacity(JL_COPIES * extras.len());
    for ex in extras {
        debug_assert_eq!(ex.offset_rings, 0);
        for (w, tgt) in ex.weights.into_iter().zip(ex.targets) {
            traces.push((w, tgt));
        }
    }
    LnpStatement { lin, rhs, traces }
}

/// Optional prover-side coprocessor witness (`blind_prefix` + `MaskBank`) discharged inside one
/// `SLBZ` v2 proof alongside `ZkClaim`s on the `(bit_vars + 1)`-variable `ZkBits` table.
struct CopOpenWitness<'a> {
    u_cop_commit: OuterLab71Commitment,
    cop_bits: &'a [u8],
    cop_bit_rings: Vec<Ring71Coeff>,
    blinders_cop: Vec<Ring71Coeff>,
    bank_values: &'a [BinExt],
    hidden_claims: &'a [(Vec<BinExt>, Hid)],
    mask_queries: &'a [SparseQuery],
}

/// Optional verifier-side coprocessor claims (hidden claims + `MaskBank` `SparseQuery`s).
struct CopVerifyClaims<'a> {
    expected_cop_commit: &'a OuterLab71Commitment,
    cop_mask_slots: usize,
    hidden_claims: &'a [(Vec<BinExt>, Hid)],
    mask_queries: &'a [SparseQuery],
}

/// Accumulate the per-slot bank weights `w_pad[s] = sum_i coef[i] * term_{i, s}` for hidden
/// claims `m~(z_i) = c_i + sum_{(s, a)} a * bank[s]` on the `n`-bit data table (zero `b = 1`
/// blinding bits).
fn split_hidden_claims(
    n: usize,
    cop_mask_slots: usize,
    hidden_claims: &[(Vec<BinExt>, Hid)],
    coef: &[BinExt],
) -> Result<Vec<BinExt>, LaBinius71Error> {
    let mut w_pad = vec![BinExt::ZERO; cop_mask_slots];
    for ((z, hid), &g) in hidden_claims.iter().zip(coef) {
        if z.len() != n {
            return Err(LaBinius71Error::Shape);
        }
        for &(slot, c) in &hid.terms {
            let dst = w_pad.get_mut(slot).ok_or(LaBinius71Error::Shape)?;
            *dst ^= g * c;
        }
    }
    Ok(w_pad)
}

/// Batch coprocessor `MaskBank` `SparseQuery`s with powers of `chi_mask` into `(w_bank, rhs_bank)`.
fn batch_mask_queries(
    cop_mask_slots: usize,
    queries: &[SparseQuery],
    chi_mask: BinExt,
) -> Result<(Vec<BinExt>, BinExt), LaBinius71Error> {
    let mut w_bank = vec![BinExt::ZERO; cop_mask_slots];
    let mut rhs_bank = BinExt::ZERO;
    let mut pow = BinExt::ONE;
    for sq in queries {
        for &(slot, c) in &sq.terms {
            let dst = w_bank.get_mut(slot).ok_or(LaBinius71Error::Shape)?;
            *dst ^= pow * c;
        }
        rhs_bank ^= pow * sq.value;
        pow *= chi_mask;
    }
    Ok((w_bank, rhs_bank))
}

#[allow(clippy::too_many_arguments)]
fn prove_zk_core(
    params: &SlabLaBinius71ZkParams,
    words: &[u64],
    raw_leaves: Option<&[Vec<[i16; R243_DEG]>]>,
    use_raw_in_ring_switch: bool,
    commit: SlabLaBinius71ZkCommitState,
    claims: &[Claim],
    cop: Option<CopOpenWitness<'_>>,
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(SlabLaBinius71ZkProof, LnpLiteStats), LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    let n = params.bit_vars;
    let hi_vars = n - R243_LEAF_LOG2;
    if words.len() != (1usize << (n - 6)) || commit.root.rank() != s.kappa_root {
        return Err(LaBinius71Error::Shape);
    }
    if let Some(ref c) = cop {
        if s.cop_bits_len == 0
            || c.cop_bits.len() != s.cop_bits_len
            || 320 * c.bank_values.len() != s.cop_bits_len
            || c.cop_bit_rings.len() != s.rings_cop_bits()
            || c.blinders_cop.len() != s.num_blinders()
            || c.u_cop_commit.rank() != s.kappa_root
            || c.hidden_claims.is_empty()
            || !claims.is_empty()
        {
            return Err(LaBinius71Error::Shape);
        }
    } else if s.cop_bits_len != 0 || claims.is_empty() || claims.iter().any(|(z, _)| z.len() != n) {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb_header(LABEL_ZK_OPEN, &params.descriptor());
    t.absorb_header(LABEL_ZK_OPEN, &commit.root.to_wire_bytes());
    if let Some(ref c) = cop {
        t.absorb_header(LABEL_ZK_OPEN, &c.u_cop_commit.to_wire_bytes());
    }

    // 1. Sample and commit ALL opening masks (`g_batch`, `delta_s`, `g_rs`, `delta_y`) into `u_zk_commit`
    //    BEFORE any opening challenge is drawn!
    let masks = ZkOpeningMasks::random(n, s.m_rows, rng);
    let zk_bits = masks.flatten_bits();
    let zk_bit_rings = pack_bits_into_ring71(&zk_bits, s.rings_zk_bits());
    let half_bt = 1i64 << (s.b_t - 1);
    let span_bt = (2 * half_bt) as u64;
    let blinders_zk: Vec<Ring71Coeff> = (0..s.num_blinders())
        .map(|_| {
            Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                (rng.next_u64() % span_bt) as i64 - half_bt + 1
            }))
        })
        .collect();
    let mut zk_w_ntt = Vec::with_capacity(s.len_zk_witness());
    zk_w_ntt.extend(par::map_range(zk_bit_rings.len(), 32, |i| zk_bit_rings[i].to_ntt()));
    for b in &blinders_zk {
        zk_w_ntt.push(b.to_ntt());
    }
    let u_zk_commit = OuterLab71Commitment(par::map_range(s.kappa_root, 1, |r| {
        dot71(&params.inner.zk_b_ntt[r], &zk_w_ntt)
    }));
    t.absorb_header(LABEL_ZK_UZK, &u_zk_commit.to_wire_bytes());

    // 2. Zero-knowledge claim-batching sumcheck over `GF(2^320)` (streaming Round 0 avoids `O(2^n)`
    //    `BinExt` allocation; never reveals `b~(r)` or `e_k`!).
    let (data_points, c_data, w_pad, sigma_blind): (Vec<&[BinExt]>, Vec<BinExt>, Vec<BinExt>, BinExt) =
        if let Some(ref c) = cop {
            let pairs: Vec<Claim> = c.hidden_claims.iter().map(|(z, h)| (z.clone(), h.c)).collect();
            let coef = zk_bind_claims(t, n, &pairs);
            let w_pad = split_hidden_claims(n, c.bank_values.len(), c.hidden_claims, &coef)?;
            let sb = w_pad
                .iter()
                .zip(c.bank_values)
                .fold(BinExt::ZERO, |acc, (&wp, &bv)| acc ^ (wp * bv));
            let pts: Vec<&[BinExt]> = c.hidden_claims.iter().map(|(z, _)| z.as_slice()).collect();
            (pts, coef, w_pad, sb)
        } else {
            let coef = zk_bind_claims(t, n, claims);
            let pts: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
            (pts, coef, Vec::new(), BinExt::ZERO)
        };

    let batch_mask_sum = masks.g_batch.hypercube_sum();
    t.absorb_ext(LABEL_ZK_BATCH_MASK_SUM, &[batch_mask_sum]);
    let rho_batch = t.challenge_ext();
    if rho_batch == BinExt::ZERO {
        return Err(LaBinius71Error::Shape);
    }

    let streams: Vec<(BinExt, BinExt, StreamingEq)> = data_points
        .iter()
        .zip(&c_data)
        .filter(|&(_, c)| *c != BinExt::ZERO)
        .map(|(&z, &c)| (c, z[0], StreamingEq::new(&z[1..])))
        .collect();
    if streams.is_empty() {
        return Err(LaBinius71Error::Shape);
    }

    let xor2 = |a: [BinExt; 2], b: [BinExt; 2]| [a[0] ^ b[0], a[1] ^ b[1]];
    let mut mp_batch = BinExtMaskedProver::new(&masks.g_batch, rho_batch);

    let mut batch_rounds = Vec::with_capacity(n);
    let mut r_point = Vec::with_capacity(n);

    // Round 0 streams `StreamingEq` in L1-sized blocks directly against packed `words` (0 `O(2^n)` alloc).
    let half0 = 1usize << (n - 1);
    let lo_len = streams[0].2.lo_len();
    let n_blocks = half0 / lo_len;
    let mut w_msg0 = par::fold_range(
        n_blocks,
        1,
        || [BinExt::ZERO; 2],
        |mut acc, blk| {
            let mut w0 = [BinExt::ZERO; 1024];
            let mut w1 = [BinExt::ZERO; 1024];
            for (c_d, z0, stream) in &streams {
                let sc = *c_d * stream.block_scale(blk);
                if sc == BinExt::ZERO {
                    continue;
                }
                let s0 = sc * (BinExt::ONE ^ *z0);
                let s1 = sc * *z0;
                let lo_tab = stream.lo_table();
                BinExt::mul_add_into(s0, lo_tab, &mut w0[..lo_len]);
                BinExt::mul_add_into(s1, lo_tab, &mut w1[..lo_len]);
            }
            let base = blk * lo_len;
            for k in 0..lo_len {
                let j = base + k;
                let pair = (words[j >> 5] >> ((j & 31) << 1)) & 3;
                if pair == 0 {
                    continue;
                }
                let (wv0, wv1) = (w0[k], w1[k]);
                if (pair & 1) != 0 {
                    acc[0] ^= wv0;
                }
                if pair == 1 || pair == 2 {
                    acc[1] ^= wv0 ^ wv1;
                }
            }
            acc
        },
        xor2,
    );
    w_msg0[0] ^= sigma_blind;
    let m0 = mp_batch.round_c0_c2();
    let msg0 = [w_msg0[0] ^ m0[0], w_msg0[1] ^ m0[1]];
    t.absorb_ext(LABEL_ZK_BATCH_ROUND, &msg0);
    let r0 = t.challenge_ext();
    if n > 1 && r0 == BinExt::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    batch_rounds.push(msg0);
    r_point.push(r0);
    mp_batch.bind(r0);
    let mut pref_eq0 = BinExt::ONE ^ r0;

    let one_plus_r0 = BinExt::ONE ^ r0;
    let mut b_tbl: Vec<BinExt> = par::map_range(half0, 1 << 13, |j| {
        match (words[j >> 5] >> ((j & 31) << 1)) & 3 {
            0 => BinExt::ZERO,
            3 => BinExt::ONE,
            2 => r0,
            _ => one_plus_r0,
        }
    });
    let mut w_batch = vec![BinExt::ZERO; half0];
    for (c_d, z0, stream) in &streams {
        let scale = *c_d * (BinExt::ONE ^ *z0 ^ r0);
        stream.accumulate_scaled(&mut w_batch, scale);
    }

    for rnd in 1..n {
        let mut w_msg = par::fold_range(
            b_tbl.len() / 2,
            1 << 10,
            || [BinExt::ZERO; 2],
            |mut acc, j| {
                acc[0] ^= b_tbl[2 * j] * w_batch[2 * j];
                acc[1] ^= (b_tbl[2 * j] ^ b_tbl[2 * j + 1]) * (w_batch[2 * j] ^ w_batch[2 * j + 1]);
                acc
            },
            xor2,
        );
        if sigma_blind != BinExt::ZERO {
            w_msg[0] ^= sigma_blind * pref_eq0;
        }
        let mk = mp_batch.round_c0_c2();
        let msg = [w_msg[0] ^ mk[0], w_msg[1] ^ mk[1]];
        t.absorb_ext(LABEL_ZK_BATCH_ROUND, &msg);
        let rk = t.challenge_ext();
        if rnd + 1 < n && rk == BinExt::ZERO {
            return Err(LaBinius71Error::Shape);
        }
        batch_rounds.push(msg);
        r_point.push(rk);
        mp_batch.bind(rk);
        pref_eq0 = pref_eq0 * (BinExt::ONE ^ rk);
        b_tbl = bin_fold(&b_tbl, rk);
        w_batch = bin_fold(&w_batch, rk);
    }
    let q_at_r = data_points
        .iter()
        .zip(&c_data)
        .fold(BinExt::ZERO, |acc, (&z, &c)| acc ^ (c * bin_eq_eval(z, &r_point)));
    if q_at_r == BinExt::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let q_at_r_inv = q_at_r.inverse();
    let blind_scale = pref_eq0 * q_at_r_inv;

    // 3. Masked `[DP24]` subfield evaluations `hat_S_k = S_k + delta_s[k]` + ZK `GF(2^162)` sumcheck.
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

    let eq_hi = bin_eq_table(&r_point[R243_LEAF_LOG2..]);
    let raw_s_evals: [BinExt; R243_LEAF_BITS] = par::fold_range(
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
    let masked_s_evals: [BinExt; R243_LEAF_BITS] =
        core::array::from_fn(|k| raw_s_evals[k] ^ masks.delta_s[k]);
    t.absorb_ext(LABEL_ZK_RS_S, &masked_s_evals);
    t.absorb_words(LABEL_ZK_RS_LAMBDA, &[]);
    let lambda = challenge_gf162(t);
    let lut_lam = build_lambda_byte_lut(lambda);

    let rs_mask_sum = masks.g_rs.hypercube_sum();
    t.absorb_header(LABEL_ZK_RS_MASK_SUM, &pack_gf162_slice(&[rs_mask_sum]));
    let rho_rs = challenge_gf162(t);
    if rho_rs == Gf162::ZERO {
        return Err(LaBinius71Error::Shape);
    }

    let mut w_rs: Vec<Gf162> = leaves_mod2.clone();
    let mut a_rs: Vec<Gf162> = par::map_range(n_leaves, 256, |idx| eval_lambda_lin(eq_hi[idx], &lut_lam));
    let mut mp_rs = Gf162MaskedProver::new(&masks.g_rs, rho_rs);
    let mut rs_rounds = Vec::with_capacity(hi_vars);
    let mut s_point = Vec::with_capacity(hi_vars);

    for rnd in 0..hi_vars {
        let half = w_rs.len() / 2;
        let w_msg = par::fold_range(
            half,
            256,
            || [Gf162::ZERO; 2],
            |mut acc, j| {
                let w0 = w_rs[2 * j];
                let w1 = w_rs[2 * j + 1];
                let a0 = a_rs[2 * j];
                let a1 = a_rs[2 * j + 1];
                acc[0] = acc[0].add(w0.mul(a0));
                acc[1] = acc[1].add(w0.add(w1).mul(a0.add(a1)));
                acc
            },
            |x, y| [x[0].add(y[0]), x[1].add(y[1])],
        );
        let mk = mp_rs.round_c0_c2();
        let msg = [w_msg[0].add(mk[0]), w_msg[1].add(mk[1])];
        t.absorb_header(LABEL_ZK_RS_ROUND, &pack_gf162_slice(&msg));
        let ch = challenge_gf162(t);
        if rnd + 1 < hi_vars && ch == Gf162::ZERO {
            return Err(LaBinius71Error::Shape);
        }
        rs_rounds.push(msg);
        s_point.push(ch);
        mp_rs.bind(ch);

        let next_w: Vec<Gf162> = par::map_range(half, 256, |j| {
            let w0 = w_rs[2 * j];
            w0.add(ch.mul(w0.add(w_rs[2 * j + 1])))
        });
        let next_a: Vec<Gf162> = par::map_range(half, 256, |j| {
            let a0 = a_rs[2 * j];
            a0.add(ch.mul(a0.add(a_rs[2 * j + 1])))
        });
        w_rs = next_w;
        a_rs = next_a;
    }

    let a_star = eval_ring_switch_weight_tensor(&r_point[R243_LEAF_LOG2..], &s_point, lambda);
    if a_star == Gf162::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let beta_col = gf162_eq_table(&s_point[..s.l_col]);
    let alpha_row = gf162_eq_table(&s_point[s.l_col..]);

    // 4. Masked row evaluations `hat_Y_i = Y_i + delta_y[i]` + blinding row evaluation `Y_{m_rows}`.
    let masked_row_evals: Vec<Gf162> = par::map_range(s.m_rows, 1, |i| {
        let row_base = i * s.n_col;
        let mut acc = Gf162::ZERO;
        for j in 0..s.n_col {
            acc = acc.add(beta_col[j].mul(leaves_mod2[row_base + j]));
        }
        acc.add(masks.delta_y[i])
    });
    let y_blind = (0..s.n_col).fold(Gf162::ZERO, |acc, j| acc.add(beta_col[j].mul(commit.blind_row[j])));
    t.absorb_header(LABEL_ZK_ROW_EVALS, &pack_gf162_slice(&masked_row_evals));
    t.absorb_header(LABEL_ZK_Y_BLIND, &pack_gf162_slice(&[y_blind]));

    // 5. Tier-0 row folding over all `m_rows + 1` rows (`m_rows` data rows + 1 random blinding row).
    let use_fast_ntt_fold = raw_leaves.is_none();
    let p0 = R243_PRIMES[0];
    let p0_64 = p0 as u64;
    let leaf_ntt_p0: Vec<Vec<[u16; R243_DEG]>> = if use_fast_ntt_fold {
        par::map_range(s.m_rows_total(), 1, |row| {
            (0..s.n_col)
                .map(|col| {
                    let mut poly = [0u16; R243_DEG];
                    if row < s.m_rows {
                        let idx = (row * s.n_col + col) * 2;
                        let w_lo = words[idx];
                        let w_hi = words[idx + 1];
                        for k in 0..64 {
                            poly[k] = ((w_lo >> k) & 1) as u16;
                            poly[64 + k] = ((w_hi >> k) & 1) as u16;
                        }
                    } else {
                        let br = commit.blind_row[col];
                        for k in 0..R243_DEG {
                            poly[k] = br.bit(k) as u16;
                        }
                    }
                    ntt162_forward(0, &poly)
                })
                .collect()
        })
    } else {
        Vec::new()
    };

    // Row fold with ONE witness-independent challenge tuple from `C_tuple` (`c_{m_rows} = 1` on `W_0`).
    // By Cauchy-Schwarz + Parseval on `Phi_243`, every honest binary table `W` and binary blinding
    // row `W_0` satisfies `||z||_2^2 <= s.b_z_sq` deterministically (`eps_fold(W) == 0`, ZERO aborts!).
    let c_rows = sample_r243_chals_zk(&mut *t, s.m_rows);
    let z_polys: Vec<[i64; R243_DEG]> = if use_fast_ntt_fold {
        let c_ntt: Vec<[u16; R243_DEG]> = c_rows
            .iter()
            .map(|c| {
                let red: [u16; R243_DEG] = core::array::from_fn(|k| reduce_signed_mod_p(c[k] as i32, p0));
                ntt162_forward(0, &red)
            })
            .collect();
        par::map_range(s.n_col, 8, |col| {
            let mut acc = [0u64; R243_DEG];
            for row in 0..s.m_rows_total() {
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
            for row in 0..s.m_rows_total() {
                let c = &c_rows[row];
                for i in 0..R243_DEG {
                    let ci = c[i] as i64;
                    if ci == 0 {
                        continue;
                    }
                    if row < s.m_rows {
                        let w = &raw[row][col];
                        for k in 0..R243_DEG {
                            let idx = i + k;
                            let pos = if idx >= R243_IDX { idx - R243_IDX } else { idx };
                            h[pos] += ci * w[k] as i64;
                        }
                    } else {
                        let br = commit.blind_row[col];
                        for k in 0..R243_DEG {
                            if br.bit(k) != 0 {
                                let idx = i + k;
                                let pos = if idx >= R243_IDX { idx - R243_IDX } else { idx };
                                h[pos] += ci;
                            }
                        }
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

    let z_sq: u128 = z_polys
        .iter()
        .flat_map(|p| p.iter())
        .fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
    debug_assert!(
        z_sq <= s.b_z_sq || raw_leaves.is_some(),
        "SLBZ v2 deterministic zero-abort bound violated for honest binary witness: {z_sq} > {}",
        s.b_z_sq
    );
    if z_sq > s.b_z_sq {
        return Err(LaBinius71Error::RowFoldRejected);
    }

    // 6. Draw batching challenges `kappa_1, mu_1, mu_2 in GF(2^162)` (plus `chi_mask, eta_mask` when
    //    `cop` is present) combining `(E1), (E2), (E3)[, (E4)]` into ONE blinded parity integer
    //    vector `P' = <z, beta_hat> + <u_zk, omega_hat> [+ <u_cop, omega_cop>] + 2 * m`.
    t.absorb_words(LABEL_ZK_COMB_CHAL, &[]);
    let (chi_mask, eta_mask) = if cop.is_some() {
        (t.challenge_ext(), t.challenge_ext())
    } else {
        (BinExt::ZERO, BinExt::ZERO)
    };
    let kappa_1 = challenge_gf162(t);
    let mu_1 = challenge_gf162(t);
    let mu_2 = challenge_gf162(t);

    let omega_hat = build_zk_omega_hat(
        n,
        &r_point,
        rho_batch,
        q_at_r_inv,
        lambda,
        &s_point,
        rho_rs,
        a_star,
        &alpha_row,
        &c_rows,
        kappa_1,
        mu_1,
        mu_2,
    );
    let omega_cop = if let Some(ref c) = cop {
        let (w_bank, _) = batch_mask_queries(c.bank_values.len(), c.mask_queries, chi_mask)?;
        build_zk_cop_omega_hat(&w_pad, blind_scale, &w_bank, eta_mask, kappa_1, mu_1)
    } else {
        Vec::new()
    };

    let z_ntt512: Vec<[Fp; NTT512_LEN]> = par::map_range(s.n_col, 8, |j| {
        let fp_z: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_signed(z_polys[j][k]));
        fp_poly162_to_ntt512(&fp_z)
    });
    let p_acc = par::fold_range(
        s.n_col,
        8,
        || [Fp::ZERO; NTT512_LEN],
        |mut acc, j| {
            let bj: [Fp; R243_DEG] =
                core::array::from_fn(|k| if beta_col[j].bit(k) != 0 { Fp::ONE } else { Fp::ZERO });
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
    let p_z_fp = fp_ntt512_reduce_phi243(&p_acc);
    let mut p_zk = [0i64; R243_DEG];
    let mut add_bit_omega = |bits: &[u8], omegas: &[Gf162]| {
        for (&bit_val, &om) in bits.iter().zip(omegas) {
            if bit_val != 0 {
                for limb in 0..3 {
                    let mut w = om.0[limb];
                    let base = limb * 64;
                    while w != 0 {
                        let b = w.trailing_zeros() as usize;
                        w &= w - 1;
                        p_zk[base + b] += 1;
                    }
                }
            }
        }
    };
    add_bit_omega(&zk_bits, &omega_hat);
    if let Some(ref c) = cop {
        add_bit_omega(c.cop_bits, &omega_cop);
    }
    // Uniform-box rejection sampling on the commit-time mask: accept iff every `|P'_k| <= L`.
    // Accepted `P'` is exactly uniform given its parities (statistical distance 0); an honest
    // opening is rejected with probability `<= 2^-ZK_PARITY_ABORT_LOG2`, in which case the caller
    // must re-commit (the mask is bound into `root`, so it cannot be resampled in place).
    let mut blinded_parity = [0i64; R243_DEG];
    for k in 0..R243_DEG {
        let x_k = centered_fp(p_z_fp[k]) + p_zk[k];
        debug_assert!(x_k.abs() <= s.p_max_honest, "SLBZ honest parity |X_k| exceeds p_max_honest");
        blinded_parity[k] = x_k + 2 * commit.mask_raw[k];
    }
    if blinded_parity.iter().any(|v| v.abs() > s.parity_accept_max()) {
        return Err(LaBinius71Error::ParityMaskRejected);
    }
    t.absorb_header(LABEL_ZK_PARITY, &pack_signed_162(&blinded_parity, s.parity_bits));

    // 7. Compute exact integer CRT quotients `h^{(r)}[u] = (F^{(r)} z - sum_{i=0}^{m_rows} c_i t_i^{(r)}) / p_r`.
    let c_ntt512: Vec<[Fp; NTT512_LEN]> = (0..s.m_rows_total())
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
        for i in 0..s.m_rows_total() {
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
            debug_assert_eq!(d % pr, 0, "SLBZ CRT residual not divisible by p_{r}: {d}");
            d / pr
        })
    });
    let mut flat_h = Vec::with_capacity(R243_NUM_PRIMES * s.kappa_0 * R243_DEG);
    for blk in &h_blocks {
        flat_h.extend_from_slice(blk);
    }
    let g_h = decompose_scalars_into_ring71(&flat_h, s.b_h, s.d_h, s.rings_gh());

    // 8. Pack `W_1 = (z || g_t || blinders || g_m || g_h || u_zk_bits || blinders_zk [|| u_cop_bits || blinders_cop])`
    //    and prove its relation with `LNP-Lite`: the non-zero-knowledge `OuterLab` tail only ever sees the masked opening.
    let mut flat_z = Vec::with_capacity(s.n_col * R243_DEG);
    for zp in &z_polys {
        flat_z.extend_from_slice(zp);
    }
    let z_rings = pack_signed_into_ring71(&flat_z, s.rings_z());
    let mut w1 = Vec::with_capacity(s.w1_len());
    w1.extend(z_rings);
    w1.extend(commit.g_t);
    w1.extend(commit.blinders);
    w1.extend(commit.g_m);
    w1.extend(g_h);
    w1.extend(zk_bit_rings);
    w1.extend(blinders_zk);
    let u_cop_commit = if let Some(c) = cop {
        w1.extend(c.cop_bit_rings);
        w1.extend(c.blinders_cop);
        Some(c.u_cop_commit)
    } else {
        None
    };
    debug_assert_eq!(w1.len(), s.w1_len());

    let (lnp, stats) = prove_lnp_lite(
        &params.inner.lnp_crs,
        &params.inner.lnp_shape,
        &mut *t,
        &w1,
        |tr| {
            zk_w1_statement(
                params,
                &commit.root,
                &u_zk_commit,
                u_cop_commit.as_ref(),
                &c_rows,
                &beta_col,
                &omega_hat,
                &omega_cop,
                &blinded_parity,
                tr,
            )
        },
        rng,
    )?;

    Ok((SlabLaBinius71ZkProof {
        root: commit.root,
        u_cop_commit,
        u_zk_commit,
        batch_mask_sum,
        batch_rounds,
        masked_s_evals,
        rs_mask_sum,
        rs_rounds,
        masked_row_evals,
        y_blind,
        blinded_parity,
        lnp,
    }, stats))
}

/// Prove `claims` with `SLBZ` v2 (zero knowledge end to end, see the Section 9 scope note),
/// consuming `commit` by value. Returns [`LaBinius71Error::ParityMaskRejected`] with probability
/// `<= 2^-ZK_PARITY_ABORT_LOG2`, or [`LaBinius71Error::RowFoldRejected`] with probability `eps_fold(W)`;
/// the caller then re-commits with fresh randomness.
pub fn prove_slab_labinius71_zk(
    params: &SlabLaBinius71ZkParams,
    table: &Bits<'_>,
    commit: SlabLaBinius71ZkCommitState,
    claims: &[Claim],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71ZkProof, LaBinius71Error> {
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    prove_zk_core(params, table.words, None, false, commit, claims, None, rng, t).map(|(p, _)| p)
}

/// Adversarial test helper: run `SLBZ` prover with raw `R_243` leaves (nonzero coeffs in `128..162`).
#[allow(clippy::too_many_arguments)]
pub fn prove_slab_labinius71_zk_raw_leaves(
    params: &SlabLaBinius71ZkParams,
    words: &[u64],
    raw_leaves: &[Vec<[i16; R243_DEG]>],
    use_raw_in_ring_switch: bool,
    commit: SlabLaBinius71ZkCommitState,
    claims: &[Claim],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<SlabLaBinius71ZkProof, LaBinius71Error> {
    prove_zk_core(params, words, Some(raw_leaves), use_raw_in_ring_switch, commit, claims, None, rng, t)
        .map(|(p, _)| p)
}

/// Verify a [`SlabLaBinius71ZkProof`] (`SLBZ` v2) against `expected_root` and `claims`.
pub fn verify_slab_labinius71_zk(
    params: &SlabLaBinius71ZkParams,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    proof: &SlabLaBinius71ZkProof,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    verify_slab_labinius71_zk_inner(params, expected_root, claims, None, proof, t)
}

fn verify_slab_labinius71_zk_inner(
    params: &SlabLaBinius71ZkParams,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    cop: Option<CopVerifyClaims<'_>>,
    proof: &SlabLaBinius71ZkProof,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if &proof.root != expected_root {
        return Err(LaBinius71Error::RootMismatch);
    }
    let s = &params.shape;
    let n = params.bit_vars;
    let hi_vars = n - R243_LEAF_LOG2;
    if proof.root.rank() != s.kappa_root
        || proof.u_zk_commit.rank() != s.kappa_root
        || proof.batch_rounds.len() != n
        || proof.rs_rounds.len() != hi_vars
        || proof.masked_row_evals.len() != s.m_rows
        || !proof.rs_mask_sum.is_canonical()
        || !proof.y_blind.is_canonical()
        || proof.rs_rounds.iter().any(|r| !r[0].is_canonical() || !r[1].is_canonical())
        || proof.masked_row_evals.iter().any(|e| !e.is_canonical())
    {
        return Err(LaBinius71Error::Shape);
    }
    if let Some(ref c) = cop {
        let Some(ref proof_cop) = proof.u_cop_commit else {
            return Err(LaBinius71Error::Shape);
        };
        if proof_cop != c.expected_cop_commit {
            return Err(LaBinius71Error::RootMismatch);
        }
        if s.cop_bits_len == 0
            || proof_cop.rank() != s.kappa_root
            || 320 * c.cop_mask_slots != s.cop_bits_len
            || c.hidden_claims.is_empty()
            || !claims.is_empty()
        {
            return Err(LaBinius71Error::Shape);
        }
    } else if s.cop_bits_len != 0
        || proof.u_cop_commit.is_some()
        || claims.is_empty()
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb_header(LABEL_ZK_OPEN, &params.descriptor());
    t.absorb_header(LABEL_ZK_OPEN, &proof.root.to_wire_bytes());
    if let Some(ref proof_cop) = proof.u_cop_commit {
        t.absorb_header(LABEL_ZK_OPEN, &proof_cop.to_wire_bytes());
    }
    t.absorb_header(LABEL_ZK_UZK, &proof.u_zk_commit.to_wire_bytes());

    // 1. Replay masked `GF(2^320)` batching sumcheck.
    let (data_points, c_data, w_pad, h_batch): (Vec<&[BinExt]>, Vec<BinExt>, Vec<BinExt>, BinExt) =
        if let Some(ref c) = cop {
            let pairs: Vec<Claim> = c.hidden_claims.iter().map(|(z, h)| (z.clone(), h.c)).collect();
            let coef = zk_bind_claims(t, n, &pairs);
            let w_pad = split_hidden_claims(n, c.cop_mask_slots, c.hidden_claims, &coef)?;
            let h = c
                .hidden_claims
                .iter()
                .zip(&coef)
                .fold(BinExt::ZERO, |acc, ((_, hid), &g)| acc ^ (g * hid.c));
            let pts: Vec<&[BinExt]> = c.hidden_claims.iter().map(|(z, _)| z.as_slice()).collect();
            (pts, coef, w_pad, h)
        } else {
            let coef = zk_bind_claims(t, n, claims);
            let h = claims
                .iter()
                .zip(&coef)
                .fold(BinExt::ZERO, |acc, ((_, v), &g)| acc ^ (g * *v));
            let pts: Vec<&[BinExt]> = claims.iter().map(|(z, _)| z.as_slice()).collect();
            (pts, coef, Vec::new(), h)
        };
    t.absorb_ext(LABEL_ZK_BATCH_MASK_SUM, &[proof.batch_mask_sum]);
    let rho_batch = t.challenge_ext();
    if rho_batch == BinExt::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let mut running_batch = h_batch ^ (rho_batch * proof.batch_mask_sum);
    let mut r_point = Vec::with_capacity(n);
    let mut eq0_at_r = BinExt::ONE;
    for (rnd, &msg) in proof.batch_rounds.iter().enumerate() {
        t.absorb_ext(LABEL_ZK_BATCH_ROUND, &msg);
        let rk = t.challenge_ext();
        if rnd + 1 < n && rk == BinExt::ZERO {
            return Err(LaBinius71Error::Shape);
        }
        running_batch = binext_round_eval(running_batch, msg, rk);
        eq0_at_r = eq0_at_r * (BinExt::ONE ^ rk);
        r_point.push(rk);
    }
    let q_at_r = data_points
        .iter()
        .zip(&c_data)
        .fold(BinExt::ZERO, |acc, (&z, &c)| acc ^ (c * bin_eq_eval(z, &r_point)));
    if q_at_r == BinExt::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let q_at_r_inv = q_at_r.inverse();
    let blind_scale = eq0_at_r * q_at_r_inv;
    let v_hat = running_batch * q_at_r_inv;

    // 2. Replay masked `[DP24]` ring-switching over `GF(2^162)`.
    let eq_lo = bin_eq_table(&r_point[..R243_LEAF_LOG2]);
    let s_low_sum = eq_lo
        .iter()
        .zip(&proof.masked_s_evals)
        .fold(BinExt::ZERO, |acc, (&e, &sv)| acc ^ (e * sv));
    let delta_low = v_hat ^ s_low_sum;

    t.absorb_ext(LABEL_ZK_RS_S, &proof.masked_s_evals);
    t.absorb_words(LABEL_ZK_RS_LAMBDA, &[]);
    let lambda = challenge_gf162(t);
    let hat_t = transpose_s_evals(&proof.masked_s_evals);
    let mut h_rs = Gf162::ZERO;
    let mut pw_l = Gf162::ONE;
    for &te in &hat_t {
        h_rs = h_rs.add(pw_l.mul(te));
        pw_l = pw_l.mul(lambda);
    }

    t.absorb_header(LABEL_ZK_RS_MASK_SUM, &pack_gf162_slice(&[proof.rs_mask_sum]));
    let rho_rs = challenge_gf162(t);
    if rho_rs == Gf162::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let mut running_rs = h_rs.add(rho_rs.mul(proof.rs_mask_sum));
    let mut s_point = Vec::with_capacity(hi_vars);
    for (rnd, &msg) in proof.rs_rounds.iter().enumerate() {
        t.absorb_header(LABEL_ZK_RS_ROUND, &pack_gf162_slice(&msg));
        let ch = challenge_gf162(t);
        if rnd + 1 < hi_vars && ch == Gf162::ZERO {
            return Err(LaBinius71Error::Shape);
        }
        running_rs = gf162_round_eval(running_rs, msg, ch);
        s_point.push(ch);
    }

    let a_star = eval_ring_switch_weight_tensor(&r_point[R243_LEAF_LOG2..], &s_point, lambda);
    if a_star == Gf162::ZERO {
        return Err(LaBinius71Error::Shape);
    }
    let beta_col = gf162_eq_table(&s_point[..s.l_col]);
    let alpha_row = gf162_eq_table(&s_point[s.l_col..]);

    // 3. Absorb masked row evaluations `hat_Y_0..hat_Y_{m_rows-1}` + `y_blind`, derive `delta_rs`.
    let hat_row_sum = alpha_row
        .iter()
        .zip(&proof.masked_row_evals)
        .fold(Gf162::ZERO, |acc, (&a, &y)| acc.add(a.mul(y)));
    let delta_rs = running_rs.add(a_star.mul(hat_row_sum));
    t.absorb_header(LABEL_ZK_ROW_EVALS, &pack_gf162_slice(&proof.masked_row_evals));
    t.absorb_header(LABEL_ZK_Y_BLIND, &pack_gf162_slice(&[proof.y_blind]));

    // 4. Derive Tier-0 row-folding challenges `c_0..c_{m_rows - 1} in C_tuple` + `c_{m_rows} = 1` & combination challenges.
    let c_rows = sample_r243_chals_zk(&mut *t, s.m_rows);
    t.absorb_words(LABEL_ZK_COMB_CHAL, &[]);
    let (chi_mask, eta_mask) = if cop.is_some() {
        (t.challenge_ext(), t.challenge_ext())
    } else {
        (BinExt::ZERO, BinExt::ZERO)
    };
    let kappa_1 = challenge_gf162(t);
    let mu_1 = challenge_gf162(t);
    let mu_2 = challenge_gf162(t);

    let (w_bank, rhs_bank) = if let Some(ref c) = cop {
        batch_mask_queries(c.cop_mask_slots, c.mask_queries, chi_mask)?
    } else {
        (Vec::new(), BinExt::ZERO)
    };
    let lut_k1 = build_lambda_byte_lut(kappa_1);
    let rhs_e1_full = if cop.is_some() { delta_low ^ (eta_mask * rhs_bank) } else { delta_low };
    let rhs_e1 = eval_lambda_lin(rhs_e1_full, &lut_k1);
    let rhs_e2 = delta_rs;
    let mut rhs_e3 = chal_to_gf162(&c_rows[s.m_rows]).mul(proof.y_blind);
    for i in 0..s.m_rows {
        rhs_e3 = rhs_e3.add(chal_to_gf162(&c_rows[i]).mul(proof.masked_row_evals[i]));
    }
    let rhs_comb = rhs_e3.add(mu_1.mul(rhs_e1)).add(mu_2.mul(rhs_e2));

    let max_abs_p = s.parity_accept_max();
    for (k, &pk) in proof.blinded_parity.iter().enumerate() {
        if pk < -max_abs_p || pk > max_abs_p {
            return Err(LaBinius71Error::ParityRange);
        }
        if ((pk & 1) as u64) != rhs_comb.bit(k) {
            return Err(LaBinius71Error::ParityMismatch);
        }
    }
    t.absorb_header(LABEL_ZK_PARITY, &pack_signed_162(&proof.blinded_parity, s.parity_bits));

    // 5. Verify the `LNP-Lite` proof of the `W_1` relation (and through it the `OuterLab` tail).
    let omega_hat = build_zk_omega_hat(
        n,
        &r_point,
        rho_batch,
        q_at_r_inv,
        lambda,
        &s_point,
        rho_rs,
        a_star,
        &alpha_row,
        &c_rows,
        kappa_1,
        mu_1,
        mu_2,
    );
    let omega_cop = if cop.is_some() {
        build_zk_cop_omega_hat(&w_pad, blind_scale, &w_bank, eta_mask, kappa_1, mu_1)
    } else {
        Vec::new()
    };
    verify_lnp_lite(
        &params.inner.lnp_crs,
        &params.inner.lnp_shape,
        &mut *t,
        |tr| {
            zk_w1_statement(
                params,
                &proof.root,
                &proof.u_zk_commit,
                proof.u_cop_commit.as_ref(),
                &c_rows,
                &beta_col,
                &omega_hat,
                &omega_cop,
                &proof.blinded_parity,
                tr,
            )
        },
        &proof.lnp,
    )?;
    Ok(())
}

/// High-level `dsig-slab` prover driver backed by `SLBZ` v2 (zero knowledge end to end; `open` may
/// return [`LaBinius71Error::ParityMaskRejected`] or [`LaBinius71Error::RowFoldRejected`], after
/// which the caller re-commits).
pub struct SlabLaBinius71ZkProver {
    params: SlabLaBinius71ZkParams,
    layout: Layout,
    words: Vec<u64>,
    commit: SlabLaBinius71ZkCommitState,
    claims: Vec<Claim>,
    runs: usize,
}

impl SlabLaBinius71ZkProver {
    pub fn commit(
        params: SlabLaBinius71ZkParams,
        layout: Layout,
        words: Vec<u64>,
        statement: &[u8],
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars || words.len() != layout.words() {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb_header(LABEL_ZK_STATEMENT, statement);
        let bits = Bits { layout: &layout, words: &words };
        let commit = commit_slab_labinius71_zk(&params, &bits, rng, t)?;
        Ok(Self { params, layout, words, commit, claims: Vec::new(), runs: 0 })
    }

    pub fn layout(&self) -> &Layout {
        &self.layout
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        self.commit.root()
    }

    pub fn run<C: CoProver>(&mut self, co: &C, rng: &mut XofRng, t: &mut BinTranscript) -> Result<C::Proof, C::Error> {
        t.absorb_word(LABEL_ZK_RUN, self.runs as u64);
        self.runs += 1;
        let bits = Bits { layout: &self.layout, words: &self.words };
        let (proof, claims) = co.prove(&bits, rng, t)?;
        self.claims.extend(claims);
        Ok(proof)
    }

    /// Record claims that enter from outside, absorbing each point and value where they enter.
    /// No [`BoundClaims`] is kept for the opening: its batch absorbs every claim's point and
    /// value again before it draws the batching coefficient (`zk_bind_claims`), so it takes no
    /// evidence that the points were bound earlier.
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        BoundClaims::empty().bind_external(&added, t);
        self.claims.extend(added);
    }

    pub fn open(self, rng: &mut XofRng, t: &mut BinTranscript) -> Result<SlabLaBinius71ZkProof, LaBinius71Error> {
        let bits = Bits { layout: &self.layout, words: &self.words };
        prove_slab_labinius71_zk(&self.params, &bits, self.commit, &self.claims, rng, t)
    }

    pub fn open_os(self, t: &mut BinTranscript) -> Result<SlabLaBinius71ZkProof, LaBinius71Error> {
        let mut rng = XofRng::from_os().expect("OS CSPRNG unavailable");
        self.open(&mut rng, t)
    }

    /// [`Self::open`] also returning the `LNP-Lite` prover's rejection counters (not on the wire).
    pub fn open_with_stats(
        self,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(SlabLaBinius71ZkProof, LnpLiteStats), LaBinius71Error> {
        let bits = Bits { layout: &self.layout, words: &self.words };
        if bits.layout.bit_vars() != self.params.bit_vars || bits.words.len() != bits.layout.words() {
            return Err(LaBinius71Error::Shape);
        }
        prove_zk_core(&self.params, bits.words, None, false, self.commit, &self.claims, None, rng, t)
    }
}

/// High-level `dsig-slab` verifier driver matching [`SlabLaBinius71ZkProver`].
pub struct SlabLaBinius71ZkVerifier {
    params: SlabLaBinius71ZkParams,
    layout: Layout,
    root: OuterLab71Commitment,
    claims: Vec<Claim>,
    runs: usize,
}

impl SlabLaBinius71ZkVerifier {
    pub fn new(
        params: SlabLaBinius71ZkParams,
        layout: Layout,
        root: &OuterLab71Commitment,
        statement: &[u8],
        t: &mut BinTranscript,
    ) -> Result<Self, LaBinius71Error> {
        if layout.bit_vars() != params.bit_vars {
            return Err(LaBinius71Error::Shape);
        }
        t.absorb_header(LABEL_ZK_STATEMENT, statement);
        bind_slab_labinius71_zk(&params, root, t)?;
        Ok(Self { params, layout, root: root.clone(), claims: Vec::new(), runs: 0 })
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    pub fn run<C: CoVerifier>(&mut self, co: &C, proof: &C::Proof, t: &mut BinTranscript) -> Result<(), C::Error> {
        t.absorb_word(LABEL_ZK_RUN, self.runs as u64);
        self.runs += 1;
        let claims = co.verify(&self.layout, proof, t)?;
        self.claims.extend(claims);
        Ok(())
    }

    /// The receiver's side of [`SlabLaBinius71ZkProver::push_claims`]: the same claims, absorbed
    /// at the same place.
    pub fn push_claims(&mut self, claims: impl IntoIterator<Item = Claim>, t: &mut BinTranscript) {
        let added: Vec<Claim> = claims.into_iter().collect();
        BoundClaims::empty().bind_external(&added, t);
        self.claims.extend(added);
    }

    pub fn finish(self, opening: &SlabLaBinius71ZkProof, t: &mut BinTranscript) -> Result<(), LaBinius71Error> {
        if opening.root != self.root {
            return Err(LaBinius71Error::RootMismatch);
        }
        verify_slab_labinius71_zk(&self.params, &self.root, &self.claims, opening, t)
    }
}

/// Errors returned by [`ZkSlabLaBinius71Prover`] / [`ZkSlabLaBinius71Verifier`] when running
/// hiding [`Coprocessor`]s (`run_hidden`) over `SLBZ` v2.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkSlabLaBinius71Error<E> {
    TableSize,
    ClaimShape,
    /// Opening proof carries a commitment root or coprocessor commitment different from the one
    /// bound before the first challenge.
    Commitment,
    /// Coprocessor count or mask-shape mismatch, or witness check refusal.
    Masks,
    Slbz(LaBinius71Error),
    Coprocessor(E),
}

fn map_zk_slab_err<E>(e: ZkSlabError<E>) -> ZkSlabLaBinius71Error<E> {
    match e {
        ZkSlabError::TableSize => ZkSlabLaBinius71Error::TableSize,
        ZkSlabError::ClaimShape => ZkSlabLaBinius71Error::ClaimShape,
        ZkSlabError::Commitment => ZkSlabLaBinius71Error::Commitment,
        ZkSlabError::Masks => ZkSlabLaBinius71Error::Masks,
        ZkSlabError::Coprocessor(c) => ZkSlabLaBinius71Error::Coprocessor(c),
        _ => ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape),
    }
}

/// Total `BinExt` pad-bank slots needed by hiding coprocessor shapes (`run_hidden`).
pub fn slbz_cop_mask_slots(shapes: &[HiddenShape]) -> usize {
    shapes.iter().map(|s| s.slots().max(1)).sum()
}

/// Total committed coprocessor bits (`320 * cop_mask_slots`) for `SLBZ` v2 `run_hidden` mode
/// (zero `b = 1` blinding half).
pub fn slbz_cop_bits_len(shapes: &[HiddenShape]) -> usize {
    320 * slbz_cop_mask_slots(shapes)
}

/// End-to-end zero-knowledge `dsig-slab` prover driver running arbitrary hiding [`Coprocessor`]s
/// (`WordAndCo`, `IntMulCo`, `PointerLinkCo`, `Wiring`, ...) over `SLBZ` v2 (`Ring243` Tier-0 +
/// `Ring71` `LNP-Lite` + `OuterLab`), with zero `b = 1` blinding half.
pub struct ZkSlabLaBinius71Prover {
    params: SlabLaBinius71ZkParams,
    layout: Layout,
    data_words: Vec<u64>,
    commit: SlabLaBinius71ZkCommitState,
    u_cop_commit: OuterLab71Commitment,
    cop_bits: Vec<u8>,
    cop_bit_rings: Vec<Ring71Coeff>,
    blinders_cop: Vec<Ring71Coeff>,
    bank_values: Vec<BinExt>,
    shapes: Vec<HiddenShape>,
    slot_bases: Vec<usize>,
    next: usize,
    claims: Vec<(Vec<BinExt>, Hid)>,
    queries: Vec<SparseQuery>,
}

impl ZkSlabLaBinius71Prover {
    /// Commit `data` (`layout.words()` packed `u64` words) and all coprocessor one-time pads
    /// (`shapes`) into `(root, u_cop_commit)`, and bind `statement`, `layout`, `params`, `root`,
    /// and `u_cop_commit` into `t` before any coprocessor runs.
    pub fn commit(
        layout: Layout,
        data: &[u64],
        shapes: &[HiddenShape],
        statement: &[u8],
        tier: SecurityTier,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabLaBinius71Error<core::convert::Infallible>> {
        if data.len() != layout.words() {
            return Err(ZkSlabLaBinius71Error::TableSize);
        }
        let mut slot_bases = Vec::with_capacity(shapes.len());
        let mut cop_mask_slots = 0usize;
        for sh in shapes {
            slot_bases.push(cop_mask_slots);
            cop_mask_slots += sh.slots().max(1);
        }
        let cop_bits_len = 320 * cop_mask_slots;
        let params = SlabLaBinius71ZkParams::with_tier_and_cop_bits(layout.bit_vars(), cop_bits_len, tier)
            .ok_or(ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape))?;
        let s = &params.shape;

        let bank_values: Vec<BinExt> = (0..cop_mask_slots)
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();

        let mut cop_bits = Vec::with_capacity(cop_bits_len);
        for &e in &bank_values {
            for bit_i in 0..320 {
                cop_bits.push(binext_bit(e, bit_i) as u8);
            }
        }
        debug_assert_eq!(cop_bits.len(), cop_bits_len);

        let cop_bit_rings = pack_bits_into_ring71(&cop_bits, s.rings_cop_bits());
        let half_bt = 1i64 << (s.b_t - 1);
        let span_bt = (2 * half_bt) as u64;
        let blinders_cop: Vec<Ring71Coeff> = (0..s.num_blinders())
            .map(|_| {
                Ring71Coeff::from_signed(&core::array::from_fn(|_| {
                    (rng.next_u64() % span_bt) as i64 - half_bt + 1
                }))
            })
            .collect();
        let mut cop_w_ntt = Vec::with_capacity(s.len_cop_witness());
        cop_w_ntt.extend(par::map_range(cop_bit_rings.len(), 32, |i| cop_bit_rings[i].to_ntt()));
        for b in &blinders_cop {
            cop_w_ntt.push(b.to_ntt());
        }
        let u_cop_commit = OuterLab71Commitment(par::map_range(s.kappa_root, 1, |r| {
            dot71(&params.inner.cop_b_ntt[r], &cop_w_ntt)
        }));

        t.absorb_header(LABEL_ZK_SLAB_STATEMENT, statement);
        t.absorb_header(LABEL_ZK_SLAB_LAYOUT, &layout.descriptor());
        let bits = Bits { layout: &layout, words: data };
        let commit = commit_slab_labinius71_zk(&params, &bits, rng, t).map_err(ZkSlabLaBinius71Error::Slbz)?;
        t.absorb_header(LABEL_ZK_COP_COMMIT, &u_cop_commit.to_wire_bytes());

        Ok(Self {
            params,
            layout,
            data_words: data.to_vec(),
            commit,
            u_cop_commit,
            cop_bits,
            cop_bit_rings,
            blinders_cop,
            bank_values,
            shapes: shapes.to_vec(),
            slot_bases,
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
        })
    }

    pub fn params(&self) -> &SlabLaBinius71ZkParams {
        &self.params
    }

    pub fn root(&self) -> &OuterLab71Commitment {
        self.commit.root()
    }

    pub fn cop_commit(&self) -> &OuterLab71Commitment {
        &self.u_cop_commit
    }

    /// Run the next hiding coprocessor (`run_hidden`) on the shared data table and record its
    /// hidden claims and bank `SparseQuery` obligations.
    pub fn run_hidden<C: Coprocessor>(
        &mut self,
        c: &C,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<HiddenProof<C::Proof>, ZkSlabLaBinius71Error<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        if self.shapes.get(self.next) != Some(&shape) {
            return Err(ZkSlabLaBinius71Error::Masks);
        }
        let base = self.slot_bases[self.next];
        let count = shape.slots().max(1);
        let pads = &self.bank_values[base..base + count];
        t.absorb_word(LABEL_ZK_RUN, self.next as u64);
        let bits = Bits { layout: &self.layout, words: &self.data_words };
        let (proof, hidden, queries) =
            run_coprocessor_prover(c, &bits, base, pads, rng, t).map_err(map_zk_slab_err)?;
        let expected_vars = self.layout.bit_vars();
        if hidden.iter().any(|(z, _)| z.len() != expected_vars) {
            return Err(ZkSlabLaBinius71Error::ClaimShape);
        }
        self.queries.extend(queries);
        self.claims.extend(hidden);
        self.next += 1;
        Ok(proof)
    }

    /// Consume this prover by value and discharge all collected hidden claims and bank queries
    /// into one end-to-end zero-knowledge `SLBZ` v2 proof.
    pub fn open(
        self,
        rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<SlabLaBinius71ZkProof, ZkSlabLaBinius71Error<core::convert::Infallible>> {
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSlabLaBinius71Error::Masks);
        }
        let cop = CopOpenWitness {
            u_cop_commit: self.u_cop_commit,
            cop_bits: &self.cop_bits,
            cop_bit_rings: self.cop_bit_rings,
            blinders_cop: self.blinders_cop,
            bank_values: &self.bank_values,
            hidden_claims: &self.claims,
            mask_queries: &self.queries,
        };
        prove_zk_core(&self.params, &self.data_words, None, false, self.commit, &[], Some(cop), rng, t)
            .map(|(p, _)| p)
            .map_err(ZkSlabLaBinius71Error::Slbz)
    }
}

/// Verifier matching [`ZkSlabLaBinius71Prover`].
pub struct ZkSlabLaBinius71Verifier {
    params: SlabLaBinius71ZkParams,
    layout: Layout,
    root: OuterLab71Commitment,
    u_cop_commit: OuterLab71Commitment,
    cop_mask_slots: usize,
    shapes: Vec<HiddenShape>,
    slot_bases: Vec<usize>,
    next: usize,
    claims: Vec<(Vec<BinExt>, Hid)>,
    queries: Vec<SparseQuery>,
}

impl ZkSlabLaBinius71Verifier {
    /// Bind `statement`, `layout`, `params`, `opening.root`, and `opening.u_cop_commit` into `t`
    /// before verifying coprocessors.
    pub fn new(
        layout: Layout,
        shapes: &[HiddenShape],
        opening: &SlabLaBinius71ZkProof,
        statement: &[u8],
        tier: SecurityTier,
        t: &mut BinTranscript,
    ) -> Result<Self, ZkSlabLaBinius71Error<core::convert::Infallible>> {
        let mut slot_bases = Vec::with_capacity(shapes.len());
        let mut cop_mask_slots = 0usize;
        for sh in shapes {
            slot_bases.push(cop_mask_slots);
            cop_mask_slots += sh.slots().max(1);
        }
        let cop_bits_len = 320 * cop_mask_slots;
        let params = SlabLaBinius71ZkParams::with_tier_and_cop_bits(layout.bit_vars(), cop_bits_len, tier)
            .ok_or(ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape))?;
        let Some(ref u_cop_commit) = opening.u_cop_commit else {
            return Err(ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape));
        };
        if u_cop_commit.rank() != params.shape.kappa_root {
            return Err(ZkSlabLaBinius71Error::Slbz(LaBinius71Error::Shape));
        }

        t.absorb_header(LABEL_ZK_SLAB_STATEMENT, statement);
        t.absorb_header(LABEL_ZK_SLAB_LAYOUT, &layout.descriptor());
        bind_slab_labinius71_zk(&params, &opening.root, t).map_err(ZkSlabLaBinius71Error::Slbz)?;
        t.absorb_header(LABEL_ZK_COP_COMMIT, &u_cop_commit.to_wire_bytes());

        Ok(Self {
            params,
            layout,
            root: opening.root.clone(),
            u_cop_commit: u_cop_commit.clone(),
            cop_mask_slots,
            shapes: shapes.to_vec(),
            slot_bases,
            next: 0,
            claims: Vec::new(),
            queries: Vec::new(),
        })
    }

    pub fn params(&self) -> &SlabLaBinius71ZkParams {
        &self.params
    }

    pub fn run_hidden<C: Coprocessor>(
        &mut self,
        c: &C,
        proof: &HiddenProof<C::Proof>,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabLaBinius71Error<C::Error>> {
        let shape = c.hidden_shape(&self.layout);
        if self.shapes.get(self.next) != Some(&shape) {
            return Err(ZkSlabLaBinius71Error::Masks);
        }
        let base = self.slot_bases[self.next];
        t.absorb_word(LABEL_ZK_RUN, self.next as u64);
        let (hidden, queries) =
            run_coprocessor_verifier(c, &self.layout, proof, base, t).map_err(map_zk_slab_err)?;
        let expected_vars = self.layout.bit_vars();
        if hidden.iter().any(|(z, _)| z.len() != expected_vars) {
            return Err(ZkSlabLaBinius71Error::ClaimShape);
        }
        self.queries.extend(queries);
        self.claims.extend(hidden);
        self.next += 1;
        Ok(())
    }

    /// Verify the single `SLBZ` v2 opening against both bound commitments `(root, u_cop_commit)`,
    /// every hidden claim, and every bank query.
    pub fn finish(
        self,
        opening: &SlabLaBinius71ZkProof,
        t: &mut BinTranscript,
    ) -> Result<(), ZkSlabLaBinius71Error<core::convert::Infallible>> {
        if self.next != self.shapes.len() || self.claims.is_empty() {
            return Err(ZkSlabLaBinius71Error::Masks);
        }
        if opening.root != self.root || opening.u_cop_commit.as_ref() != Some(&self.u_cop_commit) {
            return Err(ZkSlabLaBinius71Error::Commitment);
        }
        let cop = CopVerifyClaims {
            expected_cop_commit: &self.u_cop_commit,
            cop_mask_slots: self.cop_mask_slots,
            hidden_claims: &self.claims,
            mask_queries: &self.queries,
        };
        verify_slab_labinius71_zk_inner(&self.params, &self.root, &[], Some(cop), opening, t)
            .map_err(ZkSlabLaBinius71Error::Slbz)
    }
}

/// Binary-field interactive transcript view of `SLBZ` (the binary-field messages emitted prior to
/// `OuterLab`; it excludes `root`, `u_zk_commit`, `P'` and the `OuterLab` proof, and contains no
/// verification equation), used by the HVZK simulator [`simulate_zk_binary_view`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBinaryView {
    pub batch_mask_sum: BinExt,
    pub batch_rounds: Vec<[BinExt; 2]>,
    pub masked_s_evals: [BinExt; R243_LEAF_BITS],
    pub rs_mask_sum: Gf162,
    pub rs_rounds: Vec<[Gf162; 2]>,
    pub masked_row_evals: Vec<Gf162>,
    pub y_blind: Gf162,
}

/// Fixed interactive verifier coins for testing exact HVZK simulation of [`ZkBinaryView`].
#[derive(Clone, Debug)]
pub struct ZkBinaryCoins {
    pub batch_gamma: BinExt,
    pub rho_batch: BinExt,
    pub r_point: Vec<BinExt>,
    pub lambda: Gf162,
    pub rho_rs: Gf162,
    pub s_point: Vec<Gf162>,
}

/// Compute the unmasked round polynomials `[c0, c1, c2]` of `batch` for `words` under `coins`.
fn unmasked_batch_round_polys(
    words: &[u64],
    claims: &[Claim],
    batch_gamma: BinExt,
    r_point: &[BinExt],
) -> Vec<[BinExt; 3]> {
    let n = r_point.len();
    let coef: Vec<BinExt> = core::iter::successors(Some(BinExt::ONE), |p| Some(*p * batch_gamma))
        .take(claims.len())
        .collect();
    let mut w = vec![BinExt::ZERO; 1usize << n];
    for ((z, _), c) in claims.iter().zip(&coef) {
        let eq = bin_eq_table(z);
        for (slot, &e) in w.iter_mut().zip(&eq) {
            *slot ^= *c * e;
        }
    }
    let mut b: Vec<BinExt> = (0..(1usize << n))
        .map(|i| if ((words[i >> 6] >> (i & 63)) & 1) != 0 { BinExt::ONE } else { BinExt::ZERO })
        .collect();
    let mut out = Vec::with_capacity(n);
    for &rk in r_point {
        let half = b.len() / 2;
        let mut c0 = BinExt::ZERO;
        let mut c1_sum = BinExt::ZERO;
        let mut c2 = BinExt::ZERO;
        for j in 0..half {
            let (b0, b1) = (b[2 * j], b[2 * j + 1]);
            let (w0, w1) = (w[2 * j], w[2 * j + 1]);
            c0 ^= b0 * w0;
            c1_sum ^= b1 * w1;
            c2 ^= (b0 ^ b1) * (w0 ^ w1);
        }
        // In char 2, p(0) + p(1) = c1 + c2 -> c1 = c0 ^ c1_sum ^ c2.
        let c1 = c0 ^ c1_sum ^ c2;
        out.push([c0, c1, c2]);
        b = bin_fold(&b, rk);
        w = bin_fold(&w, rk);
    }
    out
}

/// Compute the unmasked `GF(2^162)` ring-switch round polynomials `[c0, c1, c2]` (including the
/// `delta_lambda * prod x_j` shift) under `coins`.
fn unmasked_rs_round_polys(
    words: &[u64],
    delta_s: &[BinExt; R243_LEAF_BITS],
    r_hi: &[BinExt],
    lambda: Gf162,
    s_point: &[Gf162],
) -> Vec<[Gf162; 3]> {
    let hi_vars = s_point.len();
    let n_leaves = 1usize << hi_vars;
    let lut_lam = build_lambda_byte_lut(lambda);
    let eq_hi = bin_eq_table(r_hi);
    let mut w_rs: Vec<Gf162> = (0..n_leaves)
        .map(|idx| Gf162::from_128_bits(words[2 * idx], words[2 * idx + 1]))
        .collect();
    let mut a_rs: Vec<Gf162> = eq_hi.iter().map(|&e| eval_lambda_lin(e, &lut_lam)).collect();

    let delta_t = transpose_s_evals(delta_s);
    let mut delta_lam = Gf162::ZERO;
    let mut pw = Gf162::ONE;
    for &dt in &delta_t {
        delta_lam = delta_lam.add(pw.mul(dt));
        pw = pw.mul(lambda);
    }

    let mut out = Vec::with_capacity(hi_vars);
    let mut prefix = Gf162::ONE;
    for &sk in s_point {
        let half = w_rs.len() / 2;
        let mut c0 = Gf162::ZERO;
        let mut c1_sum = Gf162::ZERO;
        let mut c2 = Gf162::ZERO;
        for j in 0..half {
            let (w0, w1) = (w_rs[2 * j], w_rs[2 * j + 1]);
            let (a0, a1) = (a_rs[2 * j], a_rs[2 * j + 1]);
            c0 = c0.add(w0.mul(a0));
            c1_sum = c1_sum.add(w1.mul(a1));
            c2 = c2.add(w0.add(w1).mul(a0.add(a1)));
        }
        let c1 = c0.add(c1_sum).add(c2).add(delta_lam.mul(prefix));
        out.push([c0, c1, c2]);
        prefix = prefix.mul(sk);
        w_rs = (0..half)
            .map(|j| w_rs[2 * j].add(sk.mul(w_rs[2 * j].add(w_rs[2 * j + 1]))))
            .collect();
        a_rs = (0..half)
            .map(|j| a_rs[2 * j].add(sk.mul(a_rs[2 * j].add(a_rs[2 * j + 1]))))
            .collect();
    }
    out
}

/// Interactive honest prover's [`ZkBinaryView`] for fixed `coins` and explicit mask tuple (used
/// both by [`simulate_zk_binary_view`] and exact bijection tests).
fn zk_binary_view_with_coins(
    bit_vars: usize,
    l_row: usize,
    words: &[u64],
    blind_row: &[Gf162],
    claims: &[Claim],
    coins: &ZkBinaryCoins,
    masks: &ZkOpeningMasks,
) -> ZkBinaryView {
    let m_rows = 1usize << l_row;
    let hi_vars = bit_vars - R243_LEAF_LOG2;
    let n_leaves = 1usize << hi_vars;
    let l_col = hi_vars - l_row;
    let n_col = 1usize << l_col;

    let w_batch_polys = unmasked_batch_round_polys(words, claims, coins.batch_gamma, &coins.r_point);
    let mut mp_b = BinExtMaskedProver::new(&masks.g_batch, coins.rho_batch);
    let mut batch_rounds = Vec::with_capacity(bit_vars);
    for (k, wp) in w_batch_polys.iter().enumerate() {
        let mk = mp_b.round_c0_c2();
        batch_rounds.push([wp[0] ^ mk[0], wp[2] ^ mk[1]]);
        mp_b.bind(coins.r_point[k]);
    }

    let eq_hi = bin_eq_table(&coins.r_point[R243_LEAF_LOG2..]);
    let leaves: Vec<Gf162> = (0..n_leaves)
        .map(|idx| Gf162::from_128_bits(words[2 * idx], words[2 * idx + 1]))
        .collect();
    let mut raw_s = [BinExt::ZERO; R243_LEAF_BITS];
    for (idx, &leaf) in leaves.iter().enumerate() {
        let e = eq_hi[idx];
        for k in 0..R243_LEAF_BITS {
            if leaf.bit(k) != 0 {
                raw_s[k] ^= e;
            }
        }
    }
    let masked_s_evals: [BinExt; R243_LEAF_BITS] = core::array::from_fn(|k| raw_s[k] ^ masks.delta_s[k]);

    let w_rs_polys = unmasked_rs_round_polys(
        words,
        &masks.delta_s,
        &coins.r_point[R243_LEAF_LOG2..],
        coins.lambda,
        &coins.s_point,
    );
    let mut mp_rs = Gf162MaskedProver::new(&masks.g_rs, coins.rho_rs);
    let mut rs_rounds = Vec::with_capacity(hi_vars);
    for (k, wp) in w_rs_polys.iter().enumerate() {
        let mk = mp_rs.round_c0_c2();
        rs_rounds.push([wp[0].add(mk[0]), wp[2].add(mk[1])]);
        mp_rs.bind(coins.s_point[k]);
    }

    let beta_col = gf162_eq_table(&coins.s_point[..l_col]);
    let masked_row_evals: Vec<Gf162> = (0..m_rows)
        .map(|i| {
            let mut acc = Gf162::ZERO;
            for j in 0..n_col {
                acc = acc.add(beta_col[j].mul(leaves[i * n_col + j]));
            }
            acc.add(masks.delta_y[i])
        })
        .collect();
    let y_blind = (0..n_col).fold(Gf162::ZERO, |acc, j| acc.add(beta_col[j].mul(blind_row[j])));

    ZkBinaryView {
        batch_mask_sum: masks.g_batch.hypercube_sum(),
        batch_rounds,
        masked_s_evals,
        rs_mask_sum: masks.g_rs.hypercube_sum(),
        rs_rounds,
        masked_row_evals,
        y_blind,
    }
}

/// Witness-free simulator for the binary-field view [`ZkBinaryView`] only (not for a full `SLBZ`
/// transcript): runs
/// strictly from public `(bit_vars, l_row, claims, coins)` and fresh randomness `rng`.
pub fn simulate_zk_binary_view(
    bit_vars: usize,
    l_row: usize,
    claims: &[Claim],
    coins: &ZkBinaryCoins,
    rng: &mut XofRng,
) -> ZkBinaryView {
    let m_rows = 1usize << l_row;
    let hi_vars = bit_vars - R243_LEAF_LOG2;
    let n_col = 1usize << (hi_vars - l_row);
    // Dummy witness `M = 0`: note `H_batch = sum gamma^l v_l` enters ONLY via the round-0 claim
    // shift `H_batch * X` on the dummy `batch` witness (matching `zk_sumcheck::dummy_rounds`).
    let coef: Vec<BinExt> = core::iter::successors(Some(BinExt::ONE), |p| Some(*p * coins.batch_gamma))
        .take(claims.len())
        .collect();
    let h_batch = claims
        .iter()
        .zip(&coef)
        .fold(BinExt::ZERO, |acc, ((_, v), c)| acc ^ (*c * *v));

    let masks = ZkOpeningMasks::random(bit_vars, m_rows, rng);
    // Dummy batch round polynomials `W_k(X) = w_k * X` (`c0 = 0, c2 = 0` every round, sum = h_batch!).
    let mut mp_b = BinExtMaskedProver::new(&masks.g_batch, coins.rho_batch);
    let mut batch_rounds = Vec::with_capacity(bit_vars);
    for &rk in &coins.r_point {
        batch_rounds.push(mp_b.round_c0_c2());
        mp_b.bind(rk);
    }
    let _ = h_batch;

    let blind_row: Vec<Gf162> = (0..n_col)
        .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
        .collect();
    let zero_words = vec![0u64; 1usize << (bit_vars - 6)];
    let mut view = zk_binary_view_with_coins(bit_vars, l_row, &zero_words, &blind_row, claims, coins, &masks);
    view.batch_rounds = batch_rounds;
    view
}

// ================================================================================================
// Section 10: Transparent Multi-Client Batch Aggregation Into 1 Shared `OuterLab` (`SLBA`)
// ================================================================================================
//
// `TransparentBatchAgg`. Each of up to `U = batch_size` clients runs the `SLB1` front end (batch
// sumcheck, ring switch, row evaluations, Tier-0 row fold) and hands the aggregator a
// [`Tier0FoldedSubmission`]. The aggregator checks every submission and proves all CRT and parity
// relations of the clients it keeps in ONE shared `OuterLab` proof.
//
// Nothing in this scheme hides anything, from the aggregator or from the public:
// - the submission carries the folded vector `z = sum_i c_i W_i` with public challenges `c_i`, so
//   `z mod 2 = sum_i (c_i mod 2) W_i` is `162 * n_col` exact GF(2)-linear equations on the rows,
//   plus the client's deterministic, unsalted Tier-0 row commitments (equal tables give equal
//   commitments, so low-entropy rows can be tested by dictionary);
// - the published client transcript carries plain sumcheck messages, the ring-switch messages,
//   the raw row evaluations `Y_i in GF(2^162)` and the exact integers `P = <z, beta_col>`;
// - `OuterLab` publishes its JL projections, trace elements, cross terms and final folded witness.
// Use it only where the committed tables are not secret.
//
// Row-fold grinding: the client takes the first `row_fold_nonce < CHAL71_MAX_TRIALS = 64` whose
// folded `z` meets the verifier's own bound `||z||_2^2 <= b_z_sq`. The verifier accepts every nonce
// below 64, so the parity-binding error is `64 / |C_243| = 64 / C(162, 46) ~ 2^-129.60`, the same
// accounting as `SLB1` ([`R243_CHAL_WEIGHT`]). No commit-time randomness exists to replay.
//
// Subsets: [`aggregate_valid_subset`] drops failing submissions and proves the remaining
// `1 <= k <= U` clients. The proof lists their batch indices; the shared transcript absorbs `U`,
// `k`, the `k`-slice `OuterLab` plan, and every included index, root and client digest. The shape is
// sized for `U` slices; a `k`-slice witness has aggregate bound `k * w1_single_bound_sq`, so every
// Module-SIS rank and no-wraparound check made for `U` still holds for `k`.
//
// A shielded batch aggregation is NOT provided. It would need: (1) the `SLBZ` client front end
// (masked sumcheck, masked `S` and `Y`, hiding Tier-0 parity) instead of `prove_claim_batch`;
// (2) a `z` that is statistically simulatable over `Z` (Lyubashevsky-masked with rejection, bounds
// resized); (3) an aggregator that never holds the Tier-0 commitments, their digits or a parity
// unblinder (hiding Tier-0 commitments with masked openings, or per-client proofs of the CRT and
// parity relations); (4) a zero-knowledge `OuterLab` (masked JL projection with rejection, masked
// fold and garbage terms, hidden final witness) with LWE-sized blinders.

/// Canonical 4-byte wire magic prefix for [`AggregatedLaBinius71Proof::to_bytes`].
pub const SLAB_LABINIUS71_AGG_MAGIC: [u8; 4] = *b"SLBA";

/// Transparent CRS seed expanded into the `SLBA` Tier-0 `R_243`, Tier-1 `Ring71` root, and
/// shared `OuterLab` matrices.
pub const LABINIUS71_AGG_CRS_SEED: [u8; 32] = *b"dsig-compress/labinius71-agg/v1\0";

/// Maximum number of client openings aggregated into one shared `OuterLabProof`.
pub const MAX_AGG_BATCH_SIZE: usize = 256;

/// Signed bit-width of one packed Tier-0 commitment coefficient in a [`Tier0FoldedSubmission`]:
/// every coefficient is centered mod `p_r <= 30133`, so `|v| <= 15066 < 2^14`.
const TIER0_COEFF_BITS: usize = 15;
const _: () = assert!((R243_PRIMES[0] as i64 - 1) / 2 < (1i64 << (TIER0_COEFF_BITS - 1)));

const LABEL_AGG_PARAMS: &[u8] = b"dsig-compress/labinius71-agg/params";
const LABEL_AGG_ROOT: &[u8] = b"dsig-compress/labinius71-agg/root";
const LABEL_AGG_OPEN: &[u8] = b"dsig-compress/labinius71-agg/open";
const LABEL_AGG_ROW_EVALS: &[u8] = b"dsig-compress/labinius71-agg/row-evals";
const LABEL_AGG_ROW_FOLD_NONCE: &[u8] = b"dsig-compress/labinius71-agg/row-fold-nonce";
const LABEL_AGG_PARITY: &[u8] = b"dsig-compress/labinius71-agg/parity";
const LABEL_AGG_BATCH: &[u8] = b"dsig-compress/labinius71-agg/batch";
const LABEL_AGG_SUBSET: &[u8] = b"dsig-compress/labinius71-agg/subset";
const LABEL_AGG_CLIENT: &[u8] = b"dsig-compress/labinius71-agg/client";

/// Geometry and Core-SVP Module-SIS / wraparound bounds of `SLBA` aggregating up to `batch_size`
/// client Tier-0 openings into ONE shared `OuterLabProof`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregatedLaBinius71Shape {
    pub bit_vars: usize,
    pub batch_size: usize,
    pub tier: SecurityTier,
    pub l_row: usize,
    pub l_col: usize,
    pub m_rows: usize,
    pub n_col: usize,
    pub b_t: u32,
    pub d_t: usize,
    pub b_h: u32,
    pub d_h: usize,
    pub kappa_0: usize,
    pub kappa_root: usize,
    pub b_z_sq: u128,
    pub w1_single_bound_sq: u128,
    pub w1_agg_bound_sq: u128,
    pub beta_root_sq: u128,
    pub beta_t0_sq: u128,
    /// Largest accepted `|P_k|`, `P = <z, beta_col>`: `ceil(sqrt(162 n_col)) * ceil(sqrt(b_z_sq))`.
    pub p_max_honest: i64,
    /// Signed bit-width of each packed parity integer: the least `b` with `p_max_honest < 2^(b-1)`.
    pub parity_bits: usize,
}

impl AggregatedLaBinius71Shape {
    pub const fn rings_z(&self) -> usize {
        (self.n_col * R243_DEG).div_ceil(DEG71)
    }

    pub const fn gt_scalars(&self) -> usize {
        self.m_rows * R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_t
    }

    pub const fn rings_gt(&self) -> usize {
        self.gt_scalars().div_ceil(DEG71)
    }

    /// Ring length of the Tier-1 root witness `g_t` (the root opens only the Tier-0 digits).
    pub const fn len_root_witness(&self) -> usize {
        self.rings_gt()
    }

    pub const fn gh_scalars(&self) -> usize {
        R243_NUM_PRIMES * self.kappa_0 * R243_DEG * self.d_h
    }

    pub const fn rings_gh(&self) -> usize {
        self.gh_scalars().div_ceil(DEG71)
    }

    /// Ring length of one client's slice `W_1^{(u)} = (z || g_t || g_h)`.
    pub const fn w1_single_len(&self) -> usize {
        self.rings_z() + self.len_root_witness() + self.rings_gh()
    }

    /// Stacked witness length `U * w1_single_len()` of a full-batch shared `OuterLab`.
    pub const fn w1_agg_len(&self) -> usize {
        self.batch_size * self.w1_single_len()
    }

    pub const fn commit_wire_bytes(&self) -> usize {
        self.kappa_root * RING71_WIRE_BYTES
    }

    pub const fn parity_wire_bytes(&self) -> usize {
        (R243_DEG * self.parity_bits).div_ceil(8)
    }

    /// Packed bytes of one client's Tier-0 row commitments in a [`Tier0FoldedSubmission`].
    pub const fn tier0_wire_bytes(&self) -> usize {
        self.m_rows * R243_NUM_PRIMES * self.kappa_0 * (R243_DEG * TIER0_COEFF_BITS).div_ceil(8)
    }

    pub fn with_tier(bit_vars: usize, batch_size: usize, tier: SecurityTier) -> Option<Self> {
        if !(MIN_BIT_VARS..=MAX_BIT_VARS).contains(&bit_vars)
            || batch_size == 0
            || batch_size > MAX_AGG_BATCH_SIZE
        {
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
                    let Some(cand) = Self::eval_candidate(bit_vars, batch_size, l_row, l_col, b_t, b_h, tier) else {
                        continue;
                    };
                    let Some(plan) = OuterLabPlan::build_for_tier(cand.w1_agg_len(), cand.w1_agg_bound_sq, tier) else {
                        continue;
                    };
                    let est = batch_size
                        * (cand.commit_wire_bytes() + (cand.m_rows * R243_DEG).div_ceil(8) + cand.parity_wire_bytes())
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
        batch_size: usize,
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
        // Exact Z-lift of `z_j = sum c_i W_{i, j}` via the 162-slot NTT mod `p_0` never wraps.
        if (R243_CHAL_WEIGHT * m_rows) as u128 >= p_max / 2 {
            return None;
        }

        let (d_t, sq_t_1) = exact_small_decomp_params(b_t, p_max / 2);

        let grow_z: u128 = if bit_vars >= 16 { 140 } else { 180 };
        let b_z_sq = grow_z.checked_shl(bit_vars as u32)?;
        let b_z = ceil_sqrt(b_z_sq);

        let cs_col = ceil_sqrt((R243_DEG as u128).checked_mul(n_col as u128)?);
        // `|<z, beta_col>_k| <= sqrt(162 n_col) ||z||_2`: see `PHI243_REDUCED_WEIGHTS`.
        let p_max_honest_u = cs_col.checked_mul(b_z)?;
        let p_max_honest = i64::try_from(p_max_honest_u).ok()?;
        let parity_bits = (u128::BITS - p_max_honest_u.leading_zeros()) as usize + 1;
        if parity_bits > BLINDED_PARITY_BITS {
            return None;
        }
        let h_inf_honest = p_max_honest_u.checked_add((R243_CHAL_WEIGHT * m_rows) as u128)?;
        let (d_h, sq_h_1) = exact_small_decomp_params(b_h, h_inf_honest);

        let rad_t = radix_sum_pow2(b_t, d_t)?;
        let rad_h = radix_sum_pow2(b_h, d_h)?;
        let cs_row_chal = ceil_sqrt((4 * R243_CHAL_WEIGHT as u128).checked_mul(m_rows as u128)?);
        let t0_factor = ceil_sqrt(12u128 * (4 * R243_CHAL_WEIGHT as u128) * (4 * R243_CHAL_WEIGHT as u128));

        let mut kappa_0 = 3usize;
        let mut kappa_root = 3usize;
        let mut w1_single_bound_sq = 0u128;
        let mut w1_agg_bound_sq = 0u128;
        let mut beta_root_sq = 0u128;
        let mut beta_t0_sq = 0u128;
        let mut converged = false;

        for _ in 0..10 {
            let b_gt_sq = (m_rows as u128)
                .checked_mul(R243_NUM_PRIMES as u128)?
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_t_1)?;
            let b_gh_sq = (R243_NUM_PRIMES as u128)
                .checked_mul(kappa_0 as u128)?
                .checked_mul(R243_DEG as u128)?
                .checked_mul(sq_h_1)?;

            w1_single_bound_sq = b_z_sq.checked_add(b_gt_sq)?.checked_add(b_gh_sq)?;
            w1_agg_bound_sq = (batch_size as u128).checked_mul(w1_single_bound_sq)?;
            if w1_agg_bound_sq >= MAX_BOUND_SQ {
                return None;
            }
            // Every client's extracted slice satisfies `||W_1^{(u)}||_2 <= ||W_agg||_2 <= b_ext_agg`.
            let b_ext_agg = ceil_sqrt(jl_proven_sq(w1_agg_bound_sq)?);

            let beta_root = b_ext_agg.checked_mul(2)?;
            beta_root_sq = beta_root.checked_mul(beta_root)?;
            if beta_root_sq >= MAX_BETA_71_SQ {
                return None;
            }

            let beta_t0 = t0_factor.checked_mul(b_ext_agg)?;
            if beta_t0.checked_mul(2)? >= R243_Q {
                return None;
            }
            beta_t0_sq = beta_t0.checked_mul(beta_t0)?;

            // No wraparound mod `p_61` for the CRT equations and for `<z, beta_col> = P` under any
            // extracted witness `||W_1^{(u)}||_2 <= b_ext_agg` and any accepted `|P_k| <= p_max_honest`.
            let crt_wrap = p_max
                .checked_mul(cs_col)?
                .checked_mul(b_ext_agg)?
                .checked_add(cs_row_chal.checked_mul(rad_t)?.checked_mul(b_ext_agg)?)?
                .checked_add(p_max.checked_mul(rad_h)?.checked_mul(b_ext_agg)?)?;
            let par_wrap = cs_col.checked_mul(b_ext_agg)?.checked_add(p_max_honest_u)?;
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
            batch_size,
            tier,
            l_row,
            l_col,
            m_rows,
            n_col,
            b_t,
            d_t,
            b_h,
            d_h,
            kappa_0,
            kappa_root,
            b_z_sq,
            w1_single_bound_sq,
            w1_agg_bound_sq,
            beta_root_sq,
            beta_t0_sq,
            p_max_honest,
            parity_bits,
        })
    }
}

/// `OuterLab` plan and CRS for a `k`-slice aggregate.
struct AggLab {
    plan: OuterLabPlan,
    crs: OuterLabCrs,
}

fn build_agg_lab(shape: &AggregatedLaBinius71Shape, k: usize, lab_seed: [u8; 32]) -> Option<AggLab> {
    let bound_sq = (k as u128).checked_mul(shape.w1_single_bound_sq)?;
    let plan = OuterLabPlan::build_for_tier(k * shape.w1_single_len(), bound_sq, shape.tier)?;
    let crs = OuterLabCrs::setup(&plan, lab_seed);
    Some(AggLab { plan, crs })
}

struct AggParamsInner {
    shape: AggregatedLaBinius71Shape,
    crs_seed: [u8; 32],
    tier0_f_by_col: Vec<Vec<[i16; R243_DEG]>>,
    tier0_f_double_by_col: Vec<Vec<[u16; 2 * R243_IDX]>>,
    root_b_ntt: Vec<Vec<Ring71Ntt>>,
    lab_seed: [u8; 32],
    full_lab: Arc<AggLab>,
    subset_labs: Mutex<HashMap<usize, Arc<AggLab>>>,
}

/// Public parameters for transparent multi-client batch aggregation (`SLBA`), cached per
/// `(bit_vars, batch_size, tier)`.
#[derive(Clone)]
pub struct AggregatedLaBinius71Params {
    pub bit_vars: usize,
    pub batch_size: usize,
    pub shape: AggregatedLaBinius71Shape,
    inner: Arc<AggParamsInner>,
}

fn build_agg_params_inner(
    bit_vars: usize,
    batch_size: usize,
    tier: SecurityTier,
    seed: [u8; 32],
) -> Option<Arc<AggParamsInner>> {
    let shape = AggregatedLaBinius71Shape::with_tier(bit_vars, batch_size, tier)?;
    let mut rng = XofRng::from_seed(seed);
    let (tier0_f_by_col, tier0_f_double_by_col) = sample_tier0_f_tables(&mut rng, shape.kappa_0, shape.n_col);
    let root_b_ntt = sample_ring71_ntt_matrix(&mut rng, shape.kappa_root, shape.len_root_witness());
    let mut lab_seed = [0u8; 32];
    rng.fill(&mut lab_seed);
    let full_lab = Arc::new(build_agg_lab(&shape, batch_size, lab_seed)?);
    Some(Arc::new(AggParamsInner {
        shape,
        crs_seed: seed,
        tier0_f_by_col,
        tier0_f_double_by_col,
        root_b_ntt,
        lab_seed,
        full_lab,
        subset_labs: Mutex::new(HashMap::new()),
    }))
}

fn cached_agg_params_inner(
    bit_vars: usize,
    batch_size: usize,
    tier: SecurityTier,
) -> Option<Arc<AggParamsInner>> {
    type Cache = Mutex<HashMap<(usize, usize, u8), Arc<AggParamsInner>>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    let key = (bit_vars, batch_size, tier as u8);
    if let Some(existing) = cache.lock().unwrap().get(&key).cloned() {
        return Some(existing);
    }
    let built = build_agg_params_inner(bit_vars, batch_size, tier, LABINIUS71_AGG_CRS_SEED)?;
    let mut guard = cache.lock().unwrap();
    Some(guard.entry(key).or_insert_with(|| built.clone()).clone())
}

impl AggregatedLaBinius71Params {
    pub fn for_layout_with_tier(layout: &Layout, batch_size: usize, tier: SecurityTier) -> Option<Self> {
        Self::with_tier(layout.bit_vars(), batch_size, tier)
    }

    pub fn with_tier(bit_vars: usize, batch_size: usize, tier: SecurityTier) -> Option<Self> {
        let inner = cached_agg_params_inner(bit_vars, batch_size, tier)?;
        Some(Self { bit_vars, batch_size, shape: inner.shape, inner })
    }

    pub fn tier0_delta0(&self) -> f64 {
        root_hermite_delta0_ring243(self.shape.beta_t0_sq, self.shape.kappa_0)
    }

    pub fn root_delta0(&self) -> f64 {
        root_hermite_delta0_ring71(self.shape.beta_root_sq, self.shape.kappa_root)
    }

    /// `OuterLab` plan of a full-batch (`k = batch_size`) aggregate.
    pub fn lab_plan(&self) -> &OuterLabPlan {
        &self.inner.full_lab.plan
    }

    /// `OuterLab` plan and CRS of a `k`-client aggregate, `1 <= k <= batch_size`.
    fn lab_for(&self, k: usize) -> Result<Arc<AggLab>, LaBinius71Error> {
        if k == 0 || k > self.batch_size {
            return Err(LaBinius71Error::Shape);
        }
        if k == self.batch_size {
            return Ok(self.inner.full_lab.clone());
        }
        if let Some(lab) = self.inner.subset_labs.lock().unwrap().get(&k).cloned() {
            return Ok(lab);
        }
        let built = Arc::new(build_agg_lab(&self.shape, k, self.inner.lab_seed).ok_or(LaBinius71Error::Shape)?);
        let mut guard = self.inner.subset_labs.lock().unwrap();
        Ok(guard.entry(k).or_insert(built).clone())
    }

    pub fn check(&self) -> Result<(), LaBinius71Error> {
        let ok = self.bit_vars == self.shape.bit_vars
            && self.batch_size == self.shape.batch_size
            && self.shape == self.inner.shape
            && self.inner.crs_seed == LABINIUS71_AGG_CRS_SEED
            && self.shape.l_row + self.shape.l_col + R243_LEAF_LOG2 == self.bit_vars
            && self.inner.full_lab.plan.n0 == self.shape.w1_agg_len();
        if ok { Ok(()) } else { Err(LaBinius71Error::Shape) }
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let s = &self.shape;
        let mut out = Vec::with_capacity(4 + 32 + 8 * 16 + 128);
        out.extend_from_slice(&SLAB_LABINIUS71_AGG_MAGIC);
        out.extend_from_slice(&self.inner.crs_seed);
        out.push(s.tier as u8);
        for v in [
            s.bit_vars,
            s.batch_size,
            s.l_row,
            s.l_col,
            s.b_t as usize,
            s.d_t,
            s.b_h as usize,
            s.d_h,
            s.kappa_0,
            s.kappa_root,
            s.parity_bits,
        ] {
            out.extend_from_slice(&(v as u64).to_le_bytes());
        }
        out.extend_from_slice(&s.b_z_sq.to_le_bytes());
        out.extend_from_slice(&s.w1_agg_bound_sq.to_le_bytes());
        out.extend_from_slice(&self.inner.full_lab.plan.transcript_bytes());
        out
    }
}

/// Client commitment state for `SLBA`. Deterministic (no commit-time randomness): the root is
/// binding, not hiding, and equal tables give equal roots.
pub struct AggregatedClientCommitState {
    tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
    root: OuterLab71Commitment,
    tier0_adds: usize,
}

impl AggregatedClientCommitState {
    pub fn root(&self) -> &OuterLab71Commitment {
        &self.root
    }

    pub fn tier0_adds(&self) -> usize {
        self.tier0_adds
    }
}

/// Public per-client Tier-0 opening transcript shipped inside [`AggregatedLaBinius71Proof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tier0ClientTranscript {
    pub root: OuterLab71Commitment,
    pub batch: ClaimBatchProof,
    pub ring_switch: RingSwitchProof,
    pub row_evals: Vec<Gf162>,
    /// Exact integers `P_k = <z, beta_col>_k`, `|P_k| <= p_max_honest`; bit `k` of
    /// `sum_i (c_i mod 2) Y_i` is `P_k mod 2`.
    pub parity: [i64; R243_DEG],
    pub row_fold_nonce: u8,
}

impl Tier0ClientTranscript {
    pub fn wire_bytes(&self, params: &AggregatedLaBinius71Params) -> usize {
        params.shape.commit_wire_bytes()
            + self.batch.byte_len()
            + self.ring_switch.byte_len()
            + (self.row_evals.len() * R243_DEG).div_ceil(8)
            + params.shape.parity_wire_bytes()
            + 1
    }

    fn write_bytes(&self, params: &AggregatedLaBinius71Params, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.root.to_wire_bytes());
        out.extend_from_slice(&self.batch.to_bytes());
        out.extend_from_slice(&self.ring_switch.to_bytes());
        out.extend_from_slice(&pack_gf162_slice(&self.row_evals));
        out.extend_from_slice(&pack_signed_162(&self.parity, params.shape.parity_bits));
        out.push(self.row_fold_nonce);
    }

    fn take_bytes<'a>(params: &AggregatedLaBinius71Params, bytes: &'a [u8]) -> Option<(Self, &'a [u8])> {
        let s = &params.shape;
        let (root_b, rest) = bytes.split_at_checked(s.commit_wire_bytes())?;
        let root = OuterLab71Commitment::from_wire_bytes(s.kappa_root, root_b)?;
        let (batch_b, rest) = rest.split_at_checked((2 * params.bit_vars + 1) * BIN_EXT_BYTES)?;
        let batch = ClaimBatchProof::from_bytes(params.bit_vars, batch_b)?;
        let (rs_b, rest) = rest.split_at_checked(RingSwitchProof::byte_len_for(params.bit_vars))?;
        let ring_switch = RingSwitchProof::from_bytes(params.bit_vars, rs_b)?;
        let row_bytes_len = (s.m_rows * R243_DEG).div_ceil(8);
        let (row_b, rest) = rest.split_at_checked(row_bytes_len)?;
        let row_evals = unpack_gf162_slice(s.m_rows, row_b)?;
        let (par_b, rest) = rest.split_at_checked(s.parity_wire_bytes())?;
        let parity = unpack_signed_162(par_b, s.parity_bits)?;
        let (nonce_b, rest) = rest.split_at_checked(1)?;
        let row_fold_nonce = nonce_b[0];
        if row_fold_nonce >= CHAL71_MAX_TRIALS {
            return None;
        }
        Some((Self { root, batch, ring_switch, row_evals, parity, row_fold_nonce }, rest))
    }
}

/// Client-to-aggregator `SLBA` message: the public client transcript, the folded vector
/// `z = sum_i c_i W_i` (canonical `pack_l2_witness`), and the client's Tier-0 row commitments.
/// None of it is hidden from the aggregator (Section 10 header). `Debug` prints sizes only, so logs
/// do not copy witness-derived material.
#[derive(Clone, PartialEq, Eq)]
pub struct Tier0FoldedSubmission {
    pub transcript: Tier0ClientTranscript,
    pub z_packed: Vec<u8>,
    pub(crate) tier0: Vec<Vec<Vec<[i16; R243_DEG]>>>,
}

impl core::fmt::Debug for Tier0FoldedSubmission {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Tier0FoldedSubmission")
            .field("row_fold_nonce", &self.transcript.row_fold_nonce)
            .field("z_packed_len", &self.z_packed.len())
            .field("tier0_rows", &self.tier0.len())
            .finish_non_exhaustive()
    }
}

impl Tier0FoldedSubmission {
    pub fn root(&self) -> &OuterLab71Commitment {
        &self.transcript.root
    }

    pub fn z_packed_bytes(&self) -> usize {
        self.z_packed.len()
    }

    pub fn tier0_transcript_bytes(&self, params: &AggregatedLaBinius71Params) -> usize {
        self.transcript.wire_bytes(params)
    }

    /// Length of [`Self::to_bytes`]: transcript, `u32` length of `z_packed`, `z_packed`, Tier-0 rows.
    pub fn wire_bytes(&self, params: &AggregatedLaBinius71Params) -> usize {
        self.transcript.wire_bytes(params) + 4 + self.z_packed.len() + params.shape.tier0_wire_bytes()
    }

    /// Canonical wire encoding:
    /// `transcript || len(z_packed) as u32 LE || z_packed || tier0[row][prime][u]` (15-bit signed).
    pub fn to_bytes(&self, params: &AggregatedLaBinius71Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes(params));
        self.transcript.write_bytes(params, &mut out);
        out.extend_from_slice(&(self.z_packed.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.z_packed);
        for row in &self.tier0 {
            for pr in row {
                for u in pr {
                    let wide: [i64; R243_DEG] = core::array::from_fn(|k| u[k] as i64);
                    out.extend_from_slice(&pack_signed_162(&wide, TIER0_COEFF_BITS));
                }
            }
        }
        debug_assert_eq!(out.len(), self.wire_bytes(params));
        out
    }

    /// Strict inverse of [`Self::to_bytes`]: rejects truncation, trailing bytes, a non-canonical or
    /// over-norm `z` (`||z||_2^2 > b_z_sq`), out-of-range parity/nonce, Tier-0 coefficients outside
    /// `[-(p_r - 1)/2, (p_r - 1)/2]`, and nonzero padding bits.
    pub fn from_bytes(params: &AggregatedLaBinius71Params, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let s = &params.shape;
        let (transcript, rest) = Tier0ClientTranscript::take_bytes(params, bytes)?;
        if transcript.parity.iter().any(|&p| p < -s.p_max_honest || p > s.p_max_honest) {
            return None;
        }
        let (len_b, rest) = rest.split_at_checked(4)?;
        let z_len = u32::from_le_bytes(len_b.try_into().ok()?) as usize;
        let (z_packed, mut rest) = rest.split_at_checked(z_len)?;
        let flat_z = unpack_l2_witness(z_packed, s.n_col * R243_DEG)?;
        if l2_sq_i64(&flat_z) > s.b_z_sq {
            return None;
        }
        let poly_bytes = (R243_DEG * TIER0_COEFF_BITS).div_ceil(8);
        let mut tier0 = Vec::with_capacity(s.m_rows);
        for _ in 0..s.m_rows {
            let mut row = Vec::with_capacity(R243_NUM_PRIMES);
            for &p in &R243_PRIMES {
                let half = (p as i64 - 1) / 2;
                let mut pr = Vec::with_capacity(s.kappa_0);
                for _ in 0..s.kappa_0 {
                    let (b, next) = rest.split_at_checked(poly_bytes)?;
                    rest = next;
                    let wide = unpack_signed_162(b, TIER0_COEFF_BITS)?;
                    if wide.iter().any(|&v| v < -half || v > half) {
                        return None;
                    }
                    pr.push(core::array::from_fn(|k| wide[k] as i16));
                }
                row.push(pr);
            }
            tier0.push(row);
        }
        if !rest.is_empty() {
            return None;
        }
        Some(Self { transcript, z_packed: z_packed.to_vec(), tier0 })
    }
}

fn l2_sq_i64(v: &[i64]) -> u128 {
    v.iter().fold(0u128, |acc, &x| acc.saturating_add((x as i128 * x as i128) as u128))
}

/// Byte breakdown of a canonical [`AggregatedLaBinius71Proof`] (`SLBA`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AggregatedLaBinius71Bytes {
    pub magic: usize,
    /// `u16` client count `k` plus `k` `u16` batch indices.
    pub header: usize,
    pub client_roots: usize,
    pub client_batches: usize,
    pub client_ring_switches: usize,
    pub client_row_evals: usize,
    pub client_parities: usize,
    pub client_nonces: usize,
    pub outer_lab: usize,
}

impl AggregatedLaBinius71Bytes {
    pub fn total(&self) -> usize {
        self.magic
            + self.header
            + self.client_roots
            + self.client_batches
            + self.client_ring_switches
            + self.client_row_evals
            + self.client_parities
            + self.client_nonces
            + self.outer_lab
    }
}

/// Batch-aggregated proof verifying the `k` client `LaBinius71` openings listed in `included`
/// via ONE shared `Ring71 OuterLabProof` (`SLBA`). Transparent: see the Section 10 header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AggregatedLaBinius71Proof {
    /// Strictly increasing batch indices `< batch_size` of the clients this proof covers.
    pub included: Vec<usize>,
    /// Client transcripts, in the order of `included`.
    pub clients: Vec<Tier0ClientTranscript>,
    pub outer_lab: OuterLabProof,
}

fn agg_included_is_valid(params: &AggregatedLaBinius71Params, included: &[usize]) -> bool {
    !included.is_empty()
        && included.len() <= params.batch_size
        && included.windows(2).all(|w| w[0] < w[1])
        && included.last().is_some_and(|&u| u < params.batch_size)
}

impl AggregatedLaBinius71Proof {
    pub fn bytes(&self, params: &AggregatedLaBinius71Params) -> AggregatedLaBinius71Bytes {
        let k = self.clients.len();
        AggregatedLaBinius71Bytes {
            magic: SLAB_LABINIUS71_AGG_MAGIC.len(),
            header: 2 + 2 * self.included.len(),
            client_roots: k * params.shape.commit_wire_bytes(),
            client_batches: self.clients.iter().map(|c| c.batch.byte_len()).sum(),
            client_ring_switches: self.clients.iter().map(|c| c.ring_switch.byte_len()).sum(),
            client_row_evals: self
                .clients
                .iter()
                .map(|c| (c.row_evals.len() * R243_DEG).div_ceil(8))
                .sum(),
            client_parities: k * params.shape.parity_wire_bytes(),
            client_nonces: k,
            outer_lab: self.outer_lab.wire_bytes(),
        }
    }

    pub fn to_bytes(&self, params: &AggregatedLaBinius71Params) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.bytes(params).total());
        out.extend_from_slice(&SLAB_LABINIUS71_AGG_MAGIC);
        out.extend_from_slice(&(self.included.len() as u16).to_le_bytes());
        for &u in &self.included {
            out.extend_from_slice(&(u as u16).to_le_bytes());
        }
        for c in &self.clients {
            c.write_bytes(params, &mut out);
        }
        out.extend_from_slice(&self.outer_lab.to_bytes());
        debug_assert_eq!(out.len(), self.bytes(params).total());
        out
    }

    pub fn from_bytes(params: &AggregatedLaBinius71Params, bytes: &[u8]) -> Option<Self> {
        params.check().ok()?;
        let (magic, rest) = bytes.split_at_checked(SLAB_LABINIUS71_AGG_MAGIC.len())?;
        if magic != SLAB_LABINIUS71_AGG_MAGIC {
            return None;
        }
        let (cnt_b, mut rest) = rest.split_at_checked(2)?;
        let cnt = u16::from_le_bytes(cnt_b.try_into().ok()?) as usize;
        if cnt == 0 || cnt > params.batch_size {
            return None;
        }
        let mut included = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            let (ib, next) = rest.split_at_checked(2)?;
            included.push(u16::from_le_bytes(ib.try_into().ok()?) as usize);
            rest = next;
        }
        if !agg_included_is_valid(params, &included) {
            return None;
        }
        let mut clients = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            let (c, next) = Tier0ClientTranscript::take_bytes(params, rest)?;
            clients.push(c);
            rest = next;
        }
        let lab = params.lab_for(cnt).ok()?;
        let outer_lab = OuterLabProof::from_bytes(&lab.plan, rest)?;
        Some(Self { included, clients, outer_lab })
    }
}

/// Decompose Tier-0 row commitments into `g_t` and recompute the Tier-1 root `B * g_t`.
fn agg_tier0_root(
    params: &AggregatedLaBinius71Params,
    tier0: &[Vec<Vec<[i16; R243_DEG]>>],
) -> (Vec<Ring71Coeff>, OuterLab71Commitment) {
    let s = &params.shape;
    let flat_t: Vec<i64> = tier0
        .iter()
        .flat_map(|row| row.iter().flat_map(|pr| pr.iter().flat_map(|u| u.iter().map(|&c| c as i64))))
        .collect();
    let g_t = decompose_scalars_into_ring71(&flat_t, s.b_t, s.d_t, s.rings_gt());
    let root_w_ntt: Vec<Ring71Ntt> = par::map_range(g_t.len(), 32, |i| g_t[i].to_ntt());
    let root = OuterLab71Commitment(par::map_range(s.kappa_root, 1, |r| {
        dot71(&params.inner.root_b_ntt[r], &root_w_ntt)
    }));
    (g_t, root)
}

/// Client-side Tier-0 + Tier-1 commitment for batch aggregation (`SLBA`): commits the `m_rows`
/// data rows (additions only) and binds `root = B * g_t` into `t`. Deterministic: no randomness.
pub fn commit_tier0_for_aggregation(
    params: &AggregatedLaBinius71Params,
    table: &Bits<'_>,
    t: &mut BinTranscript,
) -> Result<AggregatedClientCommitState, LaBinius71Error> {
    params.check()?;
    if table.layout.bit_vars() != params.bit_vars || table.words.len() != table.layout.words() {
        return Err(LaBinius71Error::Shape);
    }
    let s = &params.shape;
    let f_double = &params.inner.tier0_f_double_by_col;

    let data_rows: Vec<(Vec<Vec<[i16; R243_DEG]>>, usize)> = par::map_range(s.m_rows, 1, |row| {
        let leaves: Vec<Gf162> = (0..s.n_col)
            .map(|col| {
                let w_idx = (row * s.n_col + col) * 2;
                Gf162::from_128_bits(table.words[w_idx], table.words[w_idx + 1])
            })
            .collect();
        commit_tier0_gf162_row(f_double, s.kappa_0, &leaves)
    });
    let mut tier0 = Vec::with_capacity(s.m_rows);
    let mut total_adds = 0usize;
    for (rt, a) in data_rows {
        tier0.push(rt);
        total_adds += a;
    }
    let (_, root) = agg_tier0_root(params, &tier0);

    t.absorb_header(LABEL_AGG_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_AGG_ROOT, &root.to_wire_bytes());
    Ok(AggregatedClientCommitState { tier0, root, tier0_adds: total_adds })
}

/// Verifier/aggregator-side binding matching [`commit_tier0_for_aggregation`].
pub fn bind_tier0_for_aggregation(
    params: &AggregatedLaBinius71Params,
    root: &OuterLab71Commitment,
    t: &mut BinTranscript,
) -> Result<(), LaBinius71Error> {
    params.check()?;
    if root.rank() != params.shape.kappa_root {
        return Err(LaBinius71Error::Shape);
    }
    t.absorb_header(LABEL_AGG_PARAMS, &params.descriptor());
    t.absorb_header(LABEL_AGG_ROOT, &root.to_wire_bytes());
    Ok(())
}

/// Client-side Tier-0 folded opening (`SLBA`): batch sumcheck + ring switch + row fold
/// `z = sum_i c_i W_i`, then the exact parities `P = <z, beta_col>`. Consumes `commit` and
/// outputs a [`Tier0FoldedSubmission`] without running `OuterLab` or computing CRT quotients.
pub fn submit_tier0_folded_opening(
    params: &AggregatedLaBinius71Params,
    table: &Bits<'_>,
    commit: AggregatedClientCommitState,
    claims: &[Claim],
    t: &mut BinTranscript,
) -> Result<Tier0FoldedSubmission, LaBinius71Error> {
    params.check()?;
    let s = &params.shape;
    let n = params.bit_vars;
    if table.layout.bit_vars() != n
        || table.words.len() != table.layout.words()
        || commit.root.rank() != s.kappa_root
        || claims.is_empty()
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb_header(LABEL_AGG_OPEN, &params.descriptor());
    t.absorb_header(LABEL_AGG_OPEN, &commit.root.to_wire_bytes());

    let (batch, r_point) = prove_claim_batch(table.words, claims, t)?;
    let n_leaves = s.m_rows * s.n_col;
    let leaves: Vec<Gf162> = (0..n_leaves)
        .map(|idx| Gf162::from_128_bits(table.words[2 * idx], table.words[2 * idx + 1]))
        .collect();
    let (ring_switch, s_point) = prove_ring_switch_with_leaves(&leaves, &r_point, t);

    let beta_col = gf162_eq_table(&s_point[..s.l_col]);
    let row_evals: Vec<Gf162> = par::map_range(s.m_rows, 1, |i| {
        let base = i * s.n_col;
        let mut acc = Gf162::ZERO;
        for j in 0..s.n_col {
            acc = acc.add(beta_col[j].mul(leaves[base + j]));
        }
        acc
    });
    t.absorb_header(LABEL_AGG_ROW_EVALS, &pack_gf162_slice(&row_evals));

    let p0 = R243_PRIMES[0];
    let p0_64 = p0 as u64;
    let leaf_ntt_p0: Vec<Vec<[u16; R243_DEG]>> = par::map_range(s.m_rows, 1, |row| {
        (0..s.n_col)
            .map(|col| {
                let idx = (row * s.n_col + col) * 2;
                let w_lo = table.words[idx];
                let w_hi = table.words[idx + 1];
                let mut poly = [0u16; R243_DEG];
                for k in 0..64 {
                    poly[k] = ((w_lo >> k) & 1) as u16;
                    poly[64 + k] = ((w_hi >> k) & 1) as u16;
                }
                ntt162_forward(0, &poly)
            })
            .collect()
    });

    // First nonce whose fold meets the verifier's bound (grinding accounted in `R243_CHAL_WEIGHT`).
    let mut fold: Option<(u8, BinTranscript, Vec<[i64; R243_DEG]>)> = None;
    let mut min_sq = u128::MAX;
    for cand_nonce in 0..CHAL71_MAX_TRIALS {
        let mut cand_tr = t.clone();
        cand_tr.absorb_small(LABEL_AGG_ROW_FOLD_NONCE, &[cand_nonce]);
        let c_ntt: Vec<[u16; R243_DEG]> = (0..s.m_rows)
            .map(|i| {
                let c = sample_r243_chal(&mut cand_tr, i);
                let red: [u16; R243_DEG] = core::array::from_fn(|k| reduce_signed_mod_p(c[k] as i32, p0));
                ntt162_forward(0, &red)
            })
            .collect();
        let cand_z: Vec<[i64; R243_DEG]> = par::map_range(s.n_col, 8, |col| {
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
        });
        let z_sq = cand_z.iter().fold(0u128, |acc, p| acc.saturating_add(l2_sq_i64(p)));
        if z_sq <= s.b_z_sq {
            fold = Some((cand_nonce, cand_tr, cand_z));
            break;
        }
        min_sq = min_sq.min(z_sq);
    }
    let Some((row_fold_nonce, chosen_tr, z_polys)) = fold else {
        return Err(LaBinius71Error::Proving(ProveError::FinalL2 { norm_sq: min_sq, bound_sq: s.b_z_sq }));
    };
    *t = chosen_tr;

    let p_acc = par::fold_range(
        s.n_col,
        8,
        || [Fp::ZERO; NTT512_LEN],
        |mut acc, j| {
            let z_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_signed(z_polys[j][k]));
            let z_ntt = fp_poly162_to_ntt512(&z_fp);
            let bj: [Fp; R243_DEG] =
                core::array::from_fn(|k| if beta_col[j].bit(k) != 0 { Fp::ONE } else { Fp::ZERO });
            let bj_ntt = fp_poly162_to_ntt512(&bj);
            for slot in 0..NTT512_LEN {
                acc[slot] += bj_ntt[slot] * z_ntt[slot];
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
    let p_z_fp = fp_ntt512_reduce_phi243(&p_acc);
    let parity: [i64; R243_DEG] = core::array::from_fn(|k| centered_fp(p_z_fp[k]));
    t.absorb_header(LABEL_AGG_PARITY, &pack_signed_162(&parity, s.parity_bits));

    let mut flat_z = Vec::with_capacity(s.n_col * R243_DEG);
    for zp in &z_polys {
        flat_z.extend_from_slice(zp);
    }
    let z_packed = pack_l2_witness(&flat_z).ok_or(LaBinius71Error::Proving(ProveError::FinalWidth))?;

    Ok(Tier0FoldedSubmission {
        transcript: Tier0ClientTranscript {
            root: commit.root,
            batch,
            ring_switch,
            row_evals,
            parity,
            row_fold_nonce,
        },
        z_packed,
        tier0: commit.tier0,
    })
}

struct VerifiedClientTier0 {
    beta_col: Vec<Gf162>,
    c_rows: Vec<[i8; R243_DEG]>,
    client_digest: [u8; 32],
}

fn verify_tier0_client_transcript(
    params: &AggregatedLaBinius71Params,
    expected_root: &OuterLab71Commitment,
    claims: &[Claim],
    tr_client: &Tier0ClientTranscript,
    t: &mut BinTranscript,
) -> Result<VerifiedClientTier0, LaBinius71Error> {
    if &tr_client.root != expected_root {
        return Err(LaBinius71Error::RootMismatch);
    }
    let s = &params.shape;
    let n = params.bit_vars;
    if claims.is_empty()
        || tr_client.root.rank() != s.kappa_root
        || tr_client.row_evals.len() != s.m_rows
        || tr_client.row_fold_nonce >= CHAL71_MAX_TRIALS
        || tr_client.row_evals.iter().any(|e| !e.is_canonical())
        || claims.iter().any(|(z, _)| z.len() != n)
    {
        return Err(LaBinius71Error::Shape);
    }

    t.absorb_header(LABEL_AGG_OPEN, &params.descriptor());
    t.absorb_header(LABEL_AGG_OPEN, &tr_client.root.to_wire_bytes());

    let (r_point, v_claim) = verify_claim_batch(claims, &tr_client.batch, t)?;
    let (s_point, w_eval) = verify_ring_switch(&r_point, v_claim, &tr_client.ring_switch, t)?;
    let beta_col = gf162_eq_table(&s_point[..s.l_col]);
    let alpha_row = gf162_eq_table(&s_point[s.l_col..]);

    let row_comb = alpha_row
        .iter()
        .zip(&tr_client.row_evals)
        .fold(Gf162::ZERO, |acc, (&a, &y)| acc.add(a.mul(y)));
    if row_comb != w_eval {
        return Err(LaBinius71Error::RowEvalMismatch);
    }
    t.absorb_header(LABEL_AGG_ROW_EVALS, &pack_gf162_slice(&tr_client.row_evals));

    t.absorb_small(LABEL_AGG_ROW_FOLD_NONCE, &[tr_client.row_fold_nonce]);
    let c_rows: Vec<[i8; R243_DEG]> = (0..s.m_rows).map(|i| sample_r243_chal(&mut *t, i)).collect();

    let expected_parity = c_rows
        .iter()
        .zip(&tr_client.row_evals)
        .fold(Gf162::ZERO, |acc, (c, &y)| acc.add(chal_to_gf162(c).mul(y)));
    for (k, &pk) in tr_client.parity.iter().enumerate() {
        if pk < -s.p_max_honest || pk > s.p_max_honest {
            return Err(LaBinius71Error::ParityRange);
        }
        if ((pk & 1) as u64) != expected_parity.bit(k) {
            return Err(LaBinius71Error::ParityMismatch);
        }
    }
    t.absorb_header(LABEL_AGG_PARITY, &pack_signed_162(&tr_client.parity, s.parity_bits));
    let client_digest = t.challenge_bytes32();
    Ok(VerifiedClientTier0 { beta_col, c_rows, client_digest })
}

/// Aggregator-side witness checks of one submission whose public transcript verified: Tier-0
/// shape and range, root `B * g_t`, `||z||_2^2 <= b_z_sq`, exact `<z, beta_col> = P`, and exact CRT
/// divisibility. Returns the client's slice `z || g_t || g_h`.
fn check_tier0_submission_witness(
    params: &AggregatedLaBinius71Params,
    sub: &Tier0FoldedSubmission,
    vc: &VerifiedClientTier0,
) -> Result<Vec<Ring71Coeff>, LaBinius71Error> {
    let s = &params.shape;
    let f_by_col = &params.inner.tier0_f_by_col;
    let tier0_ok = sub.tier0.len() == s.m_rows
        && sub.tier0.iter().all(|row| {
            row.len() == R243_NUM_PRIMES
                && row.iter().zip(R243_PRIMES).all(|(pr, p)| {
                    let half = (p as i16 - 1) / 2;
                    pr.len() == s.kappa_0 && pr.iter().all(|u| u.iter().all(|&c| (-half..=half).contains(&c)))
                })
        });
    if !tier0_ok {
        return Err(LaBinius71Error::Shape);
    }

    let (g_t, root) = agg_tier0_root(params, &sub.tier0);
    if root != sub.transcript.root {
        return Err(LaBinius71Error::RootMismatch);
    }

    let flat_z = unpack_l2_witness(&sub.z_packed, s.n_col * R243_DEG).ok_or(LaBinius71Error::Shape)?;
    let z_sq = l2_sq_i64(&flat_z);
    if z_sq > s.b_z_sq {
        return Err(LaBinius71Error::Proving(ProveError::FinalL2 { norm_sq: z_sq, bound_sq: s.b_z_sq }));
    }

    let z_ntt512: Vec<[Fp; NTT512_LEN]> = (0..s.n_col)
        .map(|j| {
            let fp_z: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_signed(flat_z[j * R243_DEG + k]));
            fp_poly162_to_ntt512(&fp_z)
        })
        .collect();

    let mut p_acc = [Fp::ZERO; NTT512_LEN];
    for j in 0..s.n_col {
        let bj: [Fp; R243_DEG] =
            core::array::from_fn(|k| if vc.beta_col[j].bit(k) != 0 { Fp::ONE } else { Fp::ZERO });
        let bj_ntt = fp_poly162_to_ntt512(&bj);
        let zj = &z_ntt512[j];
        for slot in 0..NTT512_LEN {
            p_acc[slot] += bj_ntt[slot] * zj[slot];
        }
    }
    let p_z_fp = fp_ntt512_reduce_phi243(&p_acc);
    if (0..R243_DEG).any(|k| centered_fp(p_z_fp[k]) != sub.transcript.parity[k]) {
        return Err(LaBinius71Error::ParityMismatch);
    }

    // Exact CRT quotients `h^{(r)} = (F^{(r)} z - sum_i c_i t_i^{(r)}) / p_r`.
    let c_ntt512: Vec<[Fp; NTT512_LEN]> = (0..s.m_rows)
        .map(|i| {
            let cf: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(vc.c_rows[i][k] as i64));
            fp_poly162_to_ntt512(&cf)
        })
        .collect();
    let mut flat_h = Vec::with_capacity(R243_NUM_PRIMES * s.kappa_0 * R243_DEG);
    for ru in 0..R243_NUM_PRIMES * s.kappa_0 {
        let r = ru / s.kappa_0;
        let u_k = ru % s.kappa_0;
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
            let t_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(sub.tier0[i][r][u_k][k] as i64));
            let t_ntt = fp_poly162_to_ntt512(&t_fp);
            let ci = &c_ntt512[i];
            for slot in 0..NTT512_LEN {
                acc[slot] -= ci[slot] * t_ntt[slot];
            }
        }
        let diff_fp = fp_ntt512_reduce_phi243(&acc);
        for k in 0..R243_DEG {
            let d = centered_fp(diff_fp[k]);
            if d % pr != 0 {
                return Err(LaBinius71Error::Tail(TailError::Shape));
            }
            flat_h.push(d / pr);
        }
    }
    let g_h = decompose_scalars_into_ring71(&flat_h, s.b_h, s.d_h, s.rings_gh());

    let mut slice = Vec::with_capacity(s.w1_single_len());
    slice.extend(pack_signed_into_ring71(&flat_z, s.rings_z()));
    slice.extend(g_t);
    slice.extend(g_h);
    debug_assert_eq!(slice.len(), s.w1_single_len());
    Ok(slice)
}

/// One submission that passed every aggregator check.
struct CheckedAggClient {
    index: usize,
    transcript: Tier0ClientTranscript,
    verified: VerifiedClientTier0,
    slice: Vec<Ring71Coeff>,
}

/// Check every one of the `batch_size` submissions; returns the passing clients (in batch order)
/// and `(batch index, error)` for every failing one.
#[allow(clippy::type_complexity)]
fn check_agg_submissions(
    params: &AggregatedLaBinius71Params,
    submissions: Vec<Tier0FoldedSubmission>,
    client_claims: &[&[Claim]],
    client_transcripts: &mut [BinTranscript],
) -> Result<(Vec<CheckedAggClient>, Vec<(usize, LaBinius71Error)>), LaBinius71Error> {
    params.check()?;
    let u_cnt = params.batch_size;
    if submissions.len() != u_cnt || client_claims.len() != u_cnt || client_transcripts.len() != u_cnt {
        return Err(LaBinius71Error::Shape);
    }
    let public: Vec<Result<VerifiedClientTier0, LaBinius71Error>> = (0..u_cnt)
        .map(|u| {
            verify_tier0_client_transcript(
                params,
                &submissions[u].transcript.root,
                client_claims[u],
                &submissions[u].transcript,
                &mut client_transcripts[u],
            )
        })
        .collect();
    let slices: Vec<Result<Vec<Ring71Coeff>, LaBinius71Error>> = par::map_range(u_cnt, 1, |u| match &public[u] {
        Ok(vc) => check_tier0_submission_witness(params, &submissions[u], vc),
        Err(e) => Err(e.clone()),
    });
    let mut checked = Vec::with_capacity(u_cnt);
    let mut rejected = Vec::new();
    for (index, ((sub, vc), slice)) in submissions.into_iter().zip(public).zip(slices).enumerate() {
        match (vc, slice) {
            (Ok(verified), Ok(slice)) => {
                checked.push(CheckedAggClient { index, transcript: sub.transcript, verified, slice })
            }
            (Err(e), _) | (_, Err(e)) => rejected.push((index, e)),
        }
    }
    Ok((checked, rejected))
}

fn absorb_agg_batch_header(
    params: &AggregatedLaBinius71Params,
    included: &[usize],
    clients: &[Tier0ClientTranscript],
    verified: &[VerifiedClientTier0],
    plan: &OuterLabPlan,
    agg_tr: &mut Transcript,
) {
    agg_tr.absorb(LABEL_AGG_BATCH, &params.descriptor());
    agg_tr.absorb(LABEL_AGG_SUBSET, &(params.batch_size as u64).to_le_bytes());
    agg_tr.absorb(LABEL_AGG_SUBSET, &(included.len() as u64).to_le_bytes());
    agg_tr.absorb(LABEL_AGG_SUBSET, &plan.transcript_bytes());
    for ((&u, c), v) in included.iter().zip(clients).zip(verified) {
        agg_tr.absorb(LABEL_AGG_CLIENT, &(u as u64).to_le_bytes());
        agg_tr.absorb(LABEL_AGG_CLIENT, &c.root.to_wire_bytes());
        agg_tr.absorb(LABEL_AGG_CLIENT, &v.client_digest);
    }
}

/// Build one `ExtraTrace` per included client (slot `pos` at ring offset `pos * w1_single_len`)
/// checking its CRT equations `F^{(r)} z - sum_i c_i t_i^{(r)} = p_r h^{(r)}` AND its parity
/// equation `<z, beta_col> = P` in round 0.
fn build_agg_round0_extra_traces(
    params: &AggregatedLaBinius71Params,
    clients: &[Tier0ClientTranscript],
    verified: &[VerifiedClientTier0],
    tr: &mut Transcript,
) -> Vec<ExtraTrace> {
    let s = &params.shape;
    let k_cnt = clients.len();
    let m_rows = s.m_rows;
    let n_col = s.n_col;
    let kappa_0 = s.kappa_0;
    let total_ru = R243_NUM_PRIMES * kappa_0;
    let f_by_col = &params.inner.tier0_f_by_col;

    let mut sigma1 = [Fp::ZERO; JL_COPIES];
    let mut theta = [Fp::ZERO; JL_COPIES];
    let mut phi243 = [Fp::ZERO; JL_COPIES];
    let mut psi = [Fp::ZERO; JL_COPIES];
    let mut sigma2 = [Fp::ZERO; JL_COPIES];
    let mut chi = [Fp::ZERO; JL_COPIES];
    for t in 0..JL_COPIES {
        sigma1[t] = tr.challenge_fp();
        theta[t] = tr.challenge_fp();
        psi[t] = tr.challenge_fp();
        sigma2[t] = tr.challenge_fp();
        chi[t] = tr.challenge_fp();
        let th81 = theta[t].pow(81);
        phi243[t] = Fp::ONE + th81 + th81 * th81;
    }

    let radix_t: Vec<Fp> = (0..s.d_t).map(|d| Fp::new(1u64 << (s.b_t as usize * d))).collect();
    let radix_h: Vec<Fp> = (0..s.d_h).map(|d| Fp::new(1u64 << (s.b_h as usize * d))).collect();

    let mut theta_pows = [[Fp::ZERO; R243_DEG]; JL_COPIES];
    let mut psi_scaled: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; total_ru]);
    let mut chi_pows: Vec<[Fp; JL_COPIES]> = vec![[Fp::ONE; JL_COPIES]; k_cnt];
    for t in 0..JL_COPIES {
        let mut pw = Fp::ONE;
        for k in 0..R243_DEG {
            theta_pows[t][k] = pw;
            pw *= theta[t];
        }
        let mut ppw = sigma1[t];
        for ru in 0..total_ru {
            psi_scaled[t][ru] = ppw;
            ppw *= psi[t];
        }
        let mut cpw = Fp::ONE;
        for slot in &mut chi_pows {
            slot[t] = cpw;
            cpw *= chi[t];
        }
    }

    // Shared `F`-side `z` adjoint weights, computed once for all clients.
    const BIAS: i32 = 16_384;
    let fp_bias = Fp::new(BIAS as u64);
    let psi_bias_sub: [Fp; JL_COPIES] = core::array::from_fn(|t| {
        psi_scaled[t].iter().copied().fold(Fp::ZERO, |acc, x| acc + x) * fp_bias
    });
    let base_f_z_cols: Vec<[[Fp; R243_DEG]; JL_COPIES]> = par::map_range(n_col, 64, |j| {
        let col_f = &f_by_col[j];
        core::array::from_fn(|t| {
            let ps = &psi_scaled[t];
            let bias_sub = psi_bias_sub[t];
            let mut acc = [0u128; R243_DEG];
            for ru in 0..total_ru {
                let w = ps[ru].value() as u128;
                let src = &col_f[ru];
                for k in 0..R243_DEG {
                    acc[k] += ((src[k] as i32 + BIAS) as u128) * w;
                }
            }
            let f_comb: [Fp; R243_DEG] = core::array::from_fn(|k| Fp::from_u128(acc[k]) - bias_sub);
            transpose_mul_phi243_geom(theta[t], phi243[t], &f_comb)
        })
    });

    // Shared base `g_h` scalar weights (client slot `pos` scales by `chi[t]^pos`).
    let base_gh_len = s.gh_scalars();
    let mut base_gh: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| Vec::with_capacity(base_gh_len));
    for t in 0..JL_COPIES {
        for r in 0..R243_NUM_PRIMES {
            let fp_pr = Fp::new(R243_PRIMES[r] as u64);
            for u_k in 0..kappa_0 {
                let neg_scale = -(psi_scaled[t][r * kappa_0 + u_k] * fp_pr);
                for k in 0..R243_DEG {
                    let base_w = neg_scale * theta_pows[t][k];
                    for &rd in &radix_h {
                        base_gh[t].push(base_w * rd);
                    }
                }
            }
        }
    }

    let single_coeffs = s.w1_single_len() * DEG71;
    let base_z = 0usize;
    let base_gt = s.rings_z() * DEG71;
    let base_gh_off = (s.rings_z() + s.rings_gt()) * DEG71;
    let d_t = s.d_t;

    par::map_range(k_cnt, 1, |pos| {
        let vc = &verified[pos];
        let cl = &clients[pos];
        let cu = chi_pows[pos];

        let mut targets = [Fp::ZERO; JL_COPIES];
        for t in 0..JL_COPIES {
            let mut tgt = Fp::ZERO;
            for k in 0..R243_DEG {
                tgt += theta_pows[t][k] * fp_from_signed(cl.parity[k]);
            }
            targets[t] = tgt * sigma2[t] * cu[t];
        }

        let c_trans: Vec<[[Fp; R243_DEG]; JL_COPIES]> = (0..m_rows)
            .map(|i| {
                let c_fp: [Fp; R243_DEG] = core::array::from_fn(|k| fp_from_small(vc.c_rows[i][k] as i64));
                core::array::from_fn(|t| transpose_mul_phi243_geom(theta[t], phi243[t], &c_fp))
            })
            .collect();

        let mut weights: [Vec<Fp>; JL_COPIES] = core::array::from_fn(|_| vec![Fp::ZERO; single_coeffs]);
        for t in 0..JL_COPIES {
            let dst = &mut weights[t];
            let scale_u = cu[t];
            let s2_u = sigma2[t] * scale_u;

            // `z` weights: `chi^pos * (base_f_z + sigma2 * beta_col_adjoint)`.
            for j in 0..n_col {
                let bj = vc.beta_col[j];
                let b_fp: [Fp; R243_DEG] = core::array::from_fn(|k| if bj.bit(k) != 0 { s2_u } else { Fp::ZERO });
                let b_adj = transpose_mul_phi243_geom(theta[t], phi243[t], &b_fp);
                let bf = &base_f_z_cols[j][t];
                let off = base_z + j * R243_DEG;
                for k in 0..R243_DEG {
                    dst[off + k] = scale_u * bf[k] + b_adj[k];
                }
            }

            // `g_t` weights: `-c_i` on data row `i`.
            let neg_psi_rd: Vec<(u64, u64)> = (0..total_ru)
                .flat_map(|ru| {
                    let np = -(psi_scaled[t][ru] * scale_u);
                    radix_t.iter().map(move |&rd| {
                        let v = (np * rd).value();
                        (v, shoup_precomp(v))
                    })
                })
                .collect();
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

            for (k, &v) in base_gh[t].iter().enumerate() {
                dst[base_gh_off + k] = scale_u * v;
            }
        }

        ExtraTrace { offset_rings: pos * s.w1_single_len(), weights, targets }
    })
}

#[allow(clippy::too_many_arguments)]
fn build_agg_round0_aggregated_lane(
    params: &AggregatedLaBinius71Params,
    clients: &[Tier0ClientTranscript],
    alpha: &Ring71Ntt,
    gammas: &[[Fp; 3]; JL_COPIES],
    ws: &[Vec<Fp>; JL_COPIES],
    tr_rings: &[Ring71Coeff; JL_COPIES],
    padded_len: usize,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let s = &params.shape;
    let single_len = s.w1_single_len();
    let agg_len = clients.len() * single_len;
    let off_root = s.rings_z();
    let len_root = s.len_root_witness();
    let b_ntt = &params.inner.root_b_ntt;

    let mut cur = *alpha;
    let mut rhs_acc = Ring71Acc::ZERO;
    let mut w_root = Vec::with_capacity(clients.len() * s.kappa_root);
    for c in clients {
        for r in 0..s.kappa_root {
            let w = cur;
            cur = cur.mul(alpha).reduce().to_ntt();
            rhs_acc.add_assign(&w.mul(&c.root.0[r].to_ntt()));
            w_root.push(w);
        }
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
        if idx < agg_len {
            let u = idx / single_len;
            let local = idx % single_len;
            if local >= off_root && local < off_root + len_root {
                let col = local - off_root;
                let mut acc = [0u128; NTT71_LEN];
                let w_base = u * s.kappa_root;
                for r in 0..s.kappa_root {
                    let br = &b_ntt[r][col];
                    let wr = &w_root[w_base + r];
                    for slot in 0..NTT71_LEN {
                        acc[slot] += br.0[slot].value() as u128 * wr.0[slot].value() as u128;
                    }
                }
                let mut coeff = Ring71Acc(acc.map(Fp::from_u128)).reduce();
                for k in 0..DEG71 {
                    coeff.0[k] += Fp::from_u128(tr_acc[k]);
                }
                return coeff.to_ntt();
            }
        }
        Ring71Coeff(tr_acc.map(Fp::from_u128)).to_ntt()
    });
    (lane, rhs)
}

/// Prove ONE shared `OuterLab` over the checked clients (in batch order).
fn prove_agg_clients(
    params: &AggregatedLaBinius71Params,
    checked: Vec<CheckedAggClient>,
    agg_transcript: &mut Transcript,
) -> Result<AggregatedLaBinius71Proof, LaBinius71Error> {
    let lab = params.lab_for(checked.len())?;
    let mut included = Vec::with_capacity(checked.len());
    let mut clients = Vec::with_capacity(checked.len());
    let mut verified = Vec::with_capacity(checked.len());
    let mut w_agg = Vec::with_capacity(checked.len() * params.shape.w1_single_len());
    for c in checked {
        included.push(c.index);
        clients.push(c.transcript);
        verified.push(c.verified);
        w_agg.extend(c.slice);
    }
    absorb_agg_batch_header(params, &included, &clients, &verified, &lab.plan, agg_transcript);

    let plan = &lab.plan;
    let crs = &lab.crs;
    let committed = commit_round0(crs, plan, agg_transcript, w_agg);
    let (jl0, ws0) = prove_round0_jl(plan, agg_transcript, &committed, |tr_inner| {
        build_agg_round0_extra_traces(params, &clients, &verified, tr_inner)
    })?;

    let alpha0 = sample_uniform71(agg_transcript, b"labinius71-agg/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|copy| sample_deg2_71(agg_transcript, b"labinius71-agg/jl_gamma", &[copy as u8]));
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) =
        build_agg_round0_aggregated_lane(params, &clients, &alpha0, &gammas0, &ws0, &jl0.trace_elems, padded_len);
    let outer_lab = prove_after_round0_jl(crs, plan, agg_transcript, committed, jl0, lane0, rhs0, None)?;
    Ok(AggregatedLaBinius71Proof { included, clients, outer_lab })
}

/// Aggregate all `U = params.batch_size` client [`Tier0FoldedSubmission`]s into ONE shared
/// [`AggregatedLaBinius71Proof`] (`SLBA`).
///
/// Checks every submission's public transcript, Tier-0 root, `z` norm, parity and exact CRT
/// divisibility before any `OuterLab` work. If any client fails, returns
/// [`LaBinius71Error::Client`] naming the first failing batch index; use
/// [`aggregate_valid_subset`] to drop failing clients instead.
pub fn aggregate_labinius71_into_single_outer_lab(
    params: &AggregatedLaBinius71Params,
    submissions: Vec<Tier0FoldedSubmission>,
    client_claims: &[&[Claim]],
    client_transcripts: &mut [BinTranscript],
    agg_transcript: &mut Transcript,
) -> Result<AggregatedLaBinius71Proof, LaBinius71Error> {
    let (checked, rejected) = check_agg_submissions(params, submissions, client_claims, client_transcripts)?;
    if let Some((index, err)) = rejected.into_iter().next() {
        return Err(LaBinius71Error::Client { index, err: Box::new(err) });
    }
    prove_agg_clients(params, checked, agg_transcript)
}

/// Check all `U = params.batch_size` submissions, drop the failing ones, and aggregate the
/// remaining `k >= 1` clients into ONE shared proof whose `included` lists their batch indices.
///
/// Returns the proof and `(batch index, error)` for every dropped client. If every client fails,
/// returns [`LaBinius71Error::Client`] for the first one.
#[allow(clippy::type_complexity)]
pub fn aggregate_valid_subset(
    params: &AggregatedLaBinius71Params,
    submissions: Vec<Tier0FoldedSubmission>,
    client_claims: &[&[Claim]],
    client_transcripts: &mut [BinTranscript],
    agg_transcript: &mut Transcript,
) -> Result<(AggregatedLaBinius71Proof, Vec<(usize, LaBinius71Error)>), LaBinius71Error> {
    let (checked, rejected) = check_agg_submissions(params, submissions, client_claims, client_transcripts)?;
    if checked.is_empty() {
        let (index, err) = rejected.into_iter().next().ok_or(LaBinius71Error::Shape)?;
        return Err(LaBinius71Error::Client { index, err: Box::new(err) });
    }
    let proof = prove_agg_clients(params, checked, agg_transcript)?;
    Ok((proof, rejected))
}

/// Verify an [`AggregatedLaBinius71Proof`] covering the subset `proof.included` of the batch.
/// `expected_roots`, `client_claims` and `client_transcripts` are indexed by batch position (length
/// `batch_size`); only the included entries are read. A failing client transcript is reported as
/// [`LaBinius71Error::Client`] with its batch index. Returns the verified batch indices.
pub fn verify_aggregated_labinius71_subset(
    params: &AggregatedLaBinius71Params,
    expected_roots: &[OuterLab71Commitment],
    client_claims: &[&[Claim]],
    proof: &AggregatedLaBinius71Proof,
    client_transcripts: &mut [BinTranscript],
    agg_transcript: &mut Transcript,
) -> Result<Vec<usize>, LaBinius71Error> {
    params.check()?;
    let u_cnt = params.batch_size;
    if expected_roots.len() != u_cnt
        || client_claims.len() != u_cnt
        || client_transcripts.len() != u_cnt
        || proof.clients.len() != proof.included.len()
        || !agg_included_is_valid(params, &proof.included)
    {
        return Err(LaBinius71Error::Shape);
    }
    let lab = params.lab_for(proof.included.len())?;

    let mut verified = Vec::with_capacity(proof.included.len());
    for (&u, client) in proof.included.iter().zip(&proof.clients) {
        let vc = verify_tier0_client_transcript(
            params,
            &expected_roots[u],
            client_claims[u],
            client,
            &mut client_transcripts[u],
        )
        .map_err(|err| LaBinius71Error::Client { index: u, err: Box::new(err) })?;
        verified.push(vc);
    }

    absorb_agg_batch_header(params, &proof.included, &proof.clients, &verified, &lab.plan, agg_transcript);

    let plan = &lab.plan;
    let crs = &lab.crs;
    absorb_round0_commit(plan, agg_transcript, &proof.outer_lab)?;
    let ws0 = verify_round0_jl(plan, agg_transcript, &proof.outer_lab.rounds[0].jl, |tr_inner| {
        build_agg_round0_extra_traces(params, &proof.clients, &verified, tr_inner)
    })?;

    let alpha0 = sample_uniform71(agg_transcript, b"labinius71-agg/alpha0").to_ntt();
    let gammas0: [[Fp; 3]; JL_COPIES] =
        core::array::from_fn(|copy| sample_deg2_71(agg_transcript, b"labinius71-agg/jl_gamma", &[copy as u8]));
    let padded_len = plan.rounds[0].arity * plan.rounds[0].bw;
    let (lane0, rhs0) = build_agg_round0_aggregated_lane(
        params,
        &proof.clients,
        &alpha0,
        &gammas0,
        &ws0,
        &proof.outer_lab.rounds[0].jl.trace_elems,
        padded_len,
    );
    verify_after_round0_jl(crs, plan, agg_transcript, lane0, rhs0, &proof.outer_lab, None)?;
    Ok(proof.included.clone())
}

/// Verify an [`AggregatedLaBinius71Proof`] that covers the FULL batch (`included = 0..batch_size`).
/// Subset proofs are rejected with [`LaBinius71Error::Shape`]; use
/// [`verify_aggregated_labinius71_subset`] to accept them.
pub fn verify_aggregated_labinius71(
    params: &AggregatedLaBinius71Params,
    expected_roots: &[OuterLab71Commitment],
    client_claims: &[&[Claim]],
    proof: &AggregatedLaBinius71Proof,
    client_transcripts: &mut [BinTranscript],
    agg_transcript: &mut Transcript,
) -> Result<(), LaBinius71Error> {
    if proof.included.len() != params.batch_size {
        return Err(LaBinius71Error::Shape);
    }
    verify_aggregated_labinius71_subset(params, expected_roots, client_claims, proof, client_transcripts, agg_transcript)?;
    Ok(())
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
                let shape = SlabLaBinius71Shape::with_tier(nv, tier).unwrap();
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

    #[test]
    fn tampered_tier0_gt_rejected_by_outer_lab() {
        let layout = Layout::new(&[("w", 12)]).unwrap();
        let bit_vars = layout.bit_vars();
        let params = SlabLaBinius71Params::for_layout_with_tier(&layout, SecurityTier::Everyday80).unwrap();
        let mut rng = XofRng::from_seed([0x41u8; 32]);
        let words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let bits = Bits { layout: &layout, words: &words };

        let mut tr_c = BinTranscript::new(b"labinius71-gt-tamper");
        let mut cstate = commit_slab_labinius71(&params, &bits, &mut rng, &mut tr_c).unwrap();
        let z = tr_c.challenge_exts(bit_vars);
        let v = _eval_table(&words, &z);
        let claims = vec![(z, v)];
        // Tamper a single decomposed Tier-0 commitment digit in `g_t` (crate-private field).
        cstate.g_t[0].0[0] += Fp::ONE;

        let mut tr_p = BinTranscript::new(b"labinius71-gt-tamper");
        bind_slab_labinius71(&params, cstate.root(), &mut tr_p).unwrap();
        let forged = prove_slab_labinius71(&params, &bits, cstate, &claims, &mut tr_p).unwrap();

        let mut tr_v = BinTranscript::new(b"labinius71-gt-tamper");
        bind_slab_labinius71(&params, &forged.root, &mut tr_v).unwrap();
        assert!(
            matches!(
                verify_slab_labinius71(&params, &forged.root, &claims, &forged, &mut tr_v),
                Err(LaBinius71Error::Tail(_))
            ),
            "tampered Tier-0 g_t commitment must fail OuterLab verification"
        );
    }

    #[test]
    fn gf162_inverse_binext_stepping_and_char2_masks_exact() {
        assert_eq!(Gf162::ZERO.inverse(), None);
        assert_eq!(Gf162::ONE.inverse(), Some(Gf162::ONE));
        let mut rng = XofRng::from_seed([0x62u8; 32]);
        for _ in 0..64 {
            let a = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            if a != Gf162::ZERO {
                let inv = a.inverse().unwrap();
                assert_eq!(a.mul(inv), Gf162::ONE);
            }
        }

        // Verify `binext_mul_x` / `binext_mul_y` stepping matches exact `BinExt` multiplication
        // across all 320 `GF(2)` basis elements.
        let c = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        let mut cur_y = c;
        for limb in 0..5 {
            let mut cur = cur_y;
            for b in 0..64 {
                let mut basis_limbs = [GF2_64::ZERO; 5];
                basis_limbs[limb] = GF2_64(1u64 << b);
                let basis = BinExt(basis_limbs);
                assert_eq!(cur, c * basis, "basis mismatch at limb={limb} bit={b}");
                cur = binext_mul_x(cur);
            }
            cur_y = binext_mul_y(cur_y);
        }

        // Verify `Gf162Char2Mask` hypercube sum and streaming round polynomials against brute force.
        let n_gf = 5usize;
        let g = Gf162Char2Mask::random(n_gf, &mut rng);
        let mut brute_sum = Gf162::ZERO;
        for mask_idx in 0..(1usize << n_gf) {
            let pt: Vec<Gf162> = (0..n_gf)
                .map(|k| if ((mask_idx >> k) & 1) != 0 { Gf162::ONE } else { Gf162::ZERO })
                .collect();
            brute_sum = brute_sum.add(g.value(&pt));
        }
        assert_eq!(g.hypercube_sum(), brute_sum);

        let rho = Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
        let r_pt: Vec<Gf162> = (0..n_gf)
            .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
            .collect();
        let mut mp = Gf162MaskedProver::new(&g, rho);
        let mut claim = rho.mul(g.hypercube_sum());
        for k in 0..n_gf {
            let [c0, c1, c2] = mp.round_poly_coeffs();
            let [sc0, sc2] = mp.round_c0_c2();
            assert_eq!(c0, sc0);
            assert_eq!(c2, sc2);
            // Check p(0) + p(1) == claim and brute-force evaluations at x = 0, 1, r_pt[k].
            let p0 = c0;
            let p1 = c0.add(c1).add(c2);
            assert_eq!(p0.add(p1), claim);
            let eval_at = |x: Gf162| {
                let mut acc = Gf162::ZERO;
                let rem = n_gf - 1 - k;
                for tail in 0..(1usize << rem) {
                    let mut pt = Vec::with_capacity(n_gf);
                    pt.extend_from_slice(&r_pt[..k]);
                    pt.push(x);
                    for j in 0..rem {
                        pt.push(if ((tail >> j) & 1) != 0 { Gf162::ONE } else { Gf162::ZERO });
                    }
                    acc = acc.add(rho.mul(g.value(&pt)));
                }
                acc
            };
            assert_eq!(p0, eval_at(Gf162::ZERO));
            assert_eq!(p1, eval_at(Gf162::ONE));
            let next_claim = gf162_round_eval(claim, [sc0, sc2], r_pt[k]);
            assert_eq!(next_claim, eval_at(r_pt[k]));
            claim = next_claim;
            mp.bind(r_pt[k]);
        }
        assert_eq!(claim, rho.mul(g.value(&r_pt)));

        // Verify `BinExtChar2Mask` hypercube sum and streaming evaluation.
        let n_be = 4usize;
        let gb = BinExtChar2Mask::random(n_be, &mut rng);
        let mut brute_be = BinExt::ZERO;
        for idx in 0..(1usize << n_be) {
            let pt: Vec<BinExt> = (0..n_be)
                .map(|k| if ((idx >> k) & 1) != 0 { BinExt::ONE } else { BinExt::ZERO })
                .collect();
            brute_be ^= gb.value(&pt);
        }
        assert_eq!(gb.hypercube_sum(), brute_be);
        let rho_b = BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        let rb: Vec<BinExt> = (0..n_be)
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        let mut mpb = BinExtMaskedProver::new(&gb, rho_b);
        let mut claim_b = rho_b * gb.hypercube_sum();
        for &r in &rb {
            let msg = mpb.round_c0_c2();
            claim_b = binext_round_eval(claim_b, msg, r);
            mpb.bind(r);
        }
        assert_eq!(claim_b, rho_b * gb.value(&rb));
    }

    #[test]
    fn slbz_shapes_meet_module_lwe_hiding_and_parity_rejection_bounds() {
        use dsig_lattice_pcs::mlwe_hiding::{mlwe_core_svp_beta, mlwe_hiding_min_blocksize};
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let thr = mlwe_hiding_min_blocksize(tier);
            for nv in MIN_BIT_VARS..=MAX_BIT_VARS {
                let Some(zk) = SlabLaBinius71ZkShape::with_tier(nv, tier) else { continue };
                let half_bt = 1u64 << (zk.b_t - 1);
                let beta = mlwe_core_svp_beta(zk.kappa_root, zk.num_blinders, half_bt, 2000);
                assert!(beta >= thr, "nv={nv} {tier:?}: hiding blocksize {beta} < {thr}");
                let (cl, qu) = (0.292 * beta as f64, 0.257 * beta as f64);
                match tier {
                    SecurityTier::Everyday80 => assert!(cl >= 90.0 && qu >= 80.0),
                    SecurityTier::Standard128 => assert!(cl >= 140.0 && qu >= 128.0),
                }
                // The retired `2 * kappa_root` sizing is LLL-class.
                assert!(mlwe_core_svp_beta(zk.kappa_root, 2 * zk.kappa_root, half_bt, thr) < 100);
                // Parity-mask rejection: abort probability `<= 2^-ZK_PARITY_ABORT_LOG2`, accepted range fits the wire width.
                let m = zk.parity_mask_max as f64;
                assert!(
                    162.0 * (zk.p_max_honest as f64 + 1.0) / (2.0 * m + 1.0)
                        <= 2f64.powi(-(ZK_PARITY_ABORT_LOG2 as i32))
                );
                assert!(zk.parity_accept_max() > 0);
                assert!(zk.parity_accept_max() < (1i64 << (zk.parity_bits - 1)));
            }
        }
    }

    #[test]
    fn standard128_slb1_slbz_union_bound_below_2_minus_128() {
        use dsig_lattice_pcs::ring71::{
            OUTER_LAB_ROUNDS_MAX, SLB_BIT_VARS_MAX, SLB_KAPPA0_MAX, SLBZ_V2_TAIL_ROUNDS_MAX,
            SlbSoundnessConfig, SlbzV2SoundnessConfig, slb_soundness_terms,
            slbz_v2_lnp_lite_soundness_terms, SOUNDNESS_BUDGET_UNITS_128,
        };
        let tier = SecurityTier::Standard128;
        for nv in MIN_BIT_VARS..=MAX_BIT_VARS {
            // 1. SLB1 (non-ZK OuterLab over W_1).
            if let Some(s) = SlabLaBinius71Shape::with_tier(nv, tier) {
                let plan = OuterLabPlan::build_for_tier(s.w1_len(), s.w1_bound_sq, tier).unwrap();
                let cfg = SlbSoundnessConfig {
                    outer_rounds: plan.rounds.len(),
                    bit_vars: nv,
                    kappa_0: s.kappa_0,
                };
                assert!(cfg.outer_rounds <= OUTER_LAB_ROUNDS_MAX, "SLB1 nv={nv}: {cfg:?}");
                assert!(cfg.bit_vars <= SLB_BIT_VARS_MAX && cfg.kappa_0 <= SLB_KAPPA0_MAX);
                let terms = slb_soundness_terms(tier, cfg);
                assert!(terms.total() < SOUNDNESS_BUDGET_UNITS_128, "SLB1 nv={nv}: {terms:?}");
            }
            // 2. SLBZ v2 (exact LNP-Lite + OuterLab tail accounting over `s.lnp_shape()`).
            if let Some(s) = SlabLaBinius71ZkShape::with_tier(nv, tier) {
                let lnp = s.lnp_shape().unwrap();
                let cfg = SlbzV2SoundnessConfig {
                    tail_rounds: lnp.tail_plan.rounds.len(),
                    bit_vars: nv,
                    kappa_0: s.kappa_0,
                    lambda: lnp.lambda,
                    mask_queries: 0,
                };
                assert!(cfg.tail_rounds <= SLBZ_V2_TAIL_ROUNDS_MAX, "SLBZ v2 nv={nv}: {cfg:?}");
                assert!(cfg.bit_vars <= SLB_BIT_VARS_MAX && cfg.kappa_0 <= SLB_KAPPA0_MAX);
                let terms = slbz_v2_lnp_lite_soundness_terms(tier, cfg);
                assert!(terms.total() < SOUNDNESS_BUDGET_UNITS_128, "SLBZ v2 nv={nv}: {terms:?}");
                if (16..=20).contains(&nv) {
                    eprintln!(
                        "SLBZ v2 nv={nv} tail_rounds={} lambda={} kappa_0={} lnp_est={} total_units={}",
                        cfg.tail_rounds,
                        cfg.lambda,
                        cfg.kappa_0,
                        lnp.estimate_bytes(),
                        terms.total()
                    );
                }
            }
        }
    }

    #[test]
    fn slbz_v2_zero_abort_deterministic_row_fold_across_adversarial_witnesses() {
        // C-09: For every honest binary table `W` (all-zero, all-ones, alternating bit patterns,
        // high-weight correlated, random) and every blinding row `W_0`, `sample_r243_chals_zk`
        // guarantees `||W_0 + sum c_i W_i||_2^2 <= s.b_z_sq` deterministically (`RowFoldRejected`
        // never occurs, `eps_fold(W) == 0`).
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let layout = Layout::new(&[("w", 12)]).unwrap();
            let params = SlabLaBinius71ZkParams::with_tier(layout.bit_vars(), tier).unwrap();
            let s = &params.shape;
            let n_words = layout.words();
            let witnesses: [(&str, Vec<u64>); 5] = [
                ("all_zero", vec![0u64; n_words]),
                ("all_ones", vec![u64::MAX; n_words]),
                ("even_bits", vec![0x5555_5555_5555_5555u64; n_words]),
                ("odd_bits", vec![0xAAAA_AAAA_AAAA_AAAAu64; n_words]),
                ("high_half", (0..n_words).map(|i| if i % 2 == 0 { u64::MAX } else { 0x0F0F_0F0F_0F0F_0F0F }).collect()),
            ];
            for (name, words) in &witnesses {
                let z: Vec<BinExt> = (0..s.bit_vars).map(|i| BinExt::from_gf64(GF2_64((i as u64) + 7))).collect();
                let v = _eval_table(words, &z);
                for seed in 0u8..4 {
                    let mut rng = XofRng::from_seed([seed, tier as u8, name.len() as u8, 0xC9].repeat(8).try_into().unwrap());
                    let mut tp = BinTranscript::new(b"slbz-c09-zero-abort");
                    let bits = Bits { layout: &layout, words };
                    let commit = commit_slab_labinius71_zk(&params, &bits, &mut rng, &mut tp).unwrap();
                    let res = prove_slab_labinius71_zk(&params, &bits, commit, &[(z.clone(), v)], &mut rng, &mut tp);
                    assert_ne!(
                        res.as_ref().err(),
                        Some(&LaBinius71Error::RowFoldRejected),
                        "SLBZ v2 row fold MUST NEVER abort on honest witness '{name}' (tier={tier:?}, seed={seed})"
                    );
                    if let Ok(proof) = res {
                        let mut tv = BinTranscript::new(b"slbz-c09-zero-abort");
                        bind_slab_labinius71_zk(&params, &proof.root, &mut tv).unwrap();
                        verify_slab_labinius71_zk(&params, &proof.root, &[(z.clone(), v)], &proof, &mut tv).unwrap();
                    }
                }
            }
        }
    }

    #[test]
    fn slbz_v2_lnp_lite_and_tail_simulated_without_witness() {
        // The SLBZ v2 transcript after the (exactly simulatable) binary-field front end: `root`,
        // `u_zk_commit` (Module-LWE hybrid: uniform), `P'` (uniform on its accept box) and the whole
        // `LNP-Lite` proof including its `OuterLab` tail, produced with NO table and accepted by the
        // verification equations for the real SLBZ v2 statement builder.
        use dsig_lattice_pcs::lnp_lite::{check_lnp_lite, sample_chals, simulate_lnp_lite};
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let params = SlabLaBinius71ZkParams::with_tier(12, tier).unwrap();
            let s = &params.shape;
            let mut rng = XofRng::from_seed([0x5b ^ tier as u8; 32]);
            let mut rand_ring = || Ring71Coeff(core::array::from_fn(|_| rng.fp()));
            let root = OuterLab71Commitment((0..s.kappa_root).map(|_| rand_ring()).collect());
            let u_zk = OuterLab71Commitment((0..s.kappa_root).map(|_| rand_ring()).collect());
            let mut coins = Transcript::new(b"slbz-v2-hvzk-coins");
            let c_rows = sample_r243_chals_zk(&mut coins, s.m_rows);
            let mut g = || Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]);
            let s_point: Vec<Gf162> = (0..s.l_col).map(|_| g()).collect();
            let beta_col = gf162_eq_table(&s_point);
            let omega_hat: Vec<Gf162> = (0..s.zk_mask_bits()).map(|_| g()).collect();
            let l = s.parity_accept_max();
            let blinded_parity: [i64; R243_DEG] =
                core::array::from_fn(|_| (rng.next_u64() % (2 * l as u64 + 1)) as i64 - l);
            let stmt = zk_w1_statement(&params, &root, &u_zk, None, &c_rows, &beta_col, &omega_hat, &[], &blinded_parity, &mut coins);
            let shape = params.lnp_shape();
            let chals = sample_chals(shape, &stmt, &mut coins);
            let mut sim_tr = Transcript::new(b"slbz-v2-hvzk-tail");
            let sim = simulate_lnp_lite(&params.inner.lnp_crs, shape, &stmt, &chals, &mut sim_tr, &mut rng).unwrap();
            let mut chk = Transcript::new(b"slbz-v2-hvzk-tail");
            check_lnp_lite(&params.inner.lnp_crs, shape, &stmt, &sim, &chals, &mut chk).unwrap();
            let bytes = sim.to_bytes(shape);
            assert_eq!(LnpLiteProof::from_bytes(shape, &bytes).unwrap(), sim);
            // A different statement (another `P'`) rejects the same simulated proof.
            let mut other = blinded_parity;
            other[0] += 2;
            let mut coins2 = Transcript::new(b"slbz-v2-hvzk-coins");
            let _ = sample_r243_chals_zk(&mut coins2, s.m_rows);
            let stmt2 = zk_w1_statement(&params, &root, &u_zk, None, &c_rows, &beta_col, &omega_hat, &[], &other, &mut coins2);
            let mut chk2 = Transcript::new(b"slbz-v2-hvzk-tail");
            assert!(check_lnp_lite(&params.inner.lnp_crs, shape, &stmt2, &sim, &chals, &mut chk2).is_err());
        }
    }

    #[test]
    fn slbz_zk_and_slba_agg_shapes_meet_core_svp_delta0() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            // `SLBZ` v2 now covers `bit_vars = 10..=25` (including ZkHol nv=21, CapFold nv=22, ZkLean nv=25).
            for nv in [12usize, 16, 18, 20, 21, 22, 24, 25] {
                let zk = SlabLaBinius71ZkShape::with_tier(nv, tier)
                    .unwrap_or_else(|| panic!("no SLBZ v2 shape for nv={nv}, tier={tier:?}"));
                assert!(root_hermite_delta0_ring243(zk.beta_t0_sq, zk.kappa_0) <= tier.max_delta0_f64());
                assert!(root_hermite_delta0_ring71(zk.beta_root_sq, zk.kappa_root) <= tier.max_delta0_f64());
                assert!(2 * ceil_sqrt(zk.beta_t0_sq) < R243_Q);
                let lnp = zk.lnp_shape().unwrap();
                let (beta_a_sq, beta_o_sq) = lnp.binding_beta_sq().unwrap();
                assert!(root_hermite_delta0_ring71(beta_a_sq, lnp.kappa_s) <= tier.max_delta0_f64());
                assert!(root_hermite_delta0_ring71(beta_a_sq, lnp.kappa_v) <= tier.max_delta0_f64());
                assert!(root_hermite_delta0_ring71(beta_o_sq, lnp.kappa_o) <= tier.max_delta0_f64());
                assert!(lnp.s_proven_sq > zk.w1_bound_sq);
                let plan = &lnp.tail_plan;
                for rp in &plan.rounds {
                    assert!(root_hermite_delta0_ring71(rp.beta_a_sq, rp.rank_a) <= tier.max_delta0_f64());
                    if rp.rank_o > 0 {
                        assert!(root_hermite_delta0_ring71(rp.beta_o_sq, rp.rank_o) <= tier.max_delta0_f64());
                    }
                }
            }
            for batch_size in [1usize, 4, 16] {
                for nv in [12usize, 16, 20] {
                    let agg = AggregatedLaBinius71Shape::with_tier(nv, batch_size, tier).unwrap();
                    assert!(root_hermite_delta0_ring243(agg.beta_t0_sq, agg.kappa_0) <= tier.max_delta0_f64());
                    assert!(root_hermite_delta0_ring71(agg.beta_root_sq, agg.kappa_root) <= tier.max_delta0_f64());
                    assert!(2 * ceil_sqrt(agg.beta_t0_sq) < R243_Q);
                    let plan = OuterLabPlan::build_for_tier(agg.w1_agg_len(), agg.w1_agg_bound_sq, tier).unwrap();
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

    #[test]
    fn slbz_hvzk_exact_bijection_and_simulator_distribution_independence() {
        // Explicit bijective mask translation proving ZERO-BIT statistical distance (`SD = 0`)
        // between ANY honest witness's `ZkBinaryView` and the witness-free simulator
        // `simulate_zk_binary_view`: given two distinct witnesses `words_a != words_b` satisfying
        // identical public claims (and also a third witness with arbitrary generic claims), every
        // simulator mask tuple maps bijectively to a unique real mask tuple producing a
        // BIT-FOR-BIT IDENTICAL `ZkBinaryView`!
        let bit_vars = 12usize;
        let shape = SlabLaBinius71ZkShape::with_tier(bit_vars, SecurityTier::Everyday80).unwrap();
        let hi_vars = bit_vars - R243_LEAF_LOG2;
        let mut rng = XofRng::from_seed([0x7Au8; 32]);

        let words_a: Vec<u64> = (0..(1usize << (bit_vars - 6))).map(|_| rng.next_u64()).collect();
        // Flip the entire second half (`x_{n-1} == 1`), preserving a claim at `z_{n-1} == 0`
        // while completely changing `S_0..S_127`, `batch_rounds`, `rs_rounds`, and `Y_i`.
        let mut words_b = words_a.clone();
        let half_words = words_b.len() / 2;
        for w in &mut words_b[half_words..] {
            *w ^= 0xA5A5_5A5A_F0F0_0F0F;
        }
        assert_ne!(words_a, words_b);

        let mut z_shared: Vec<BinExt> = (0..bit_vars)
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        z_shared[bit_vars - 1] = BinExt::ZERO;
        let v_shared = _eval_table(&words_a, &z_shared);
        assert_eq!(_eval_table(&words_b, &z_shared), v_shared);
        let shared_claims = vec![(z_shared, v_shared)];

        // Generic random evaluation point (`z_k` all nonzero/non-one) for witness A.
        let z_gen: Vec<BinExt> = (0..bit_vars)
            .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))))
            .collect();
        let gen_claims = vec![(z_gen.clone(), _eval_table(&words_a, &z_gen))];

        let rand_coins = |rng: &mut XofRng| ZkBinaryCoins {
            batch_gamma: BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64()))),
            rho_batch: BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64() | 1))),
            r_point: (0..bit_vars)
                .map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64() | 1))))
                .collect(),
            lambda: Gf162::from_raw_masked([rng.next_u64() | 1, rng.next_u64(), rng.next_u64()]),
            rho_rs: Gf162::from_raw_masked([rng.next_u64() | 1, rng.next_u64(), rng.next_u64()]),
            s_point: (0..hi_vars)
                .map(|_| Gf162::from_raw_masked([rng.next_u64() | 1, rng.next_u64(), rng.next_u64()]))
                .collect(),
        };

        // Explicit bijection `sim_masks -> real_masks(words)` whose inverse is itself (`char 2`!).
        let translate_masks = |words: &[u64], claims: &[Claim], coins: &ZkBinaryCoins, sim: &ZkOpeningMasks| {
            let mut out = sim.clone();
            // 1. `g_batch`: shift `(a_{k,0}, a_{k,2})` by `(rho_batch * pref_k)^-1 * [c0_w, c2_w]`
            //    and compensate `a_{0,1}` to preserve `hypercube_sum` identically.
            let w_b = unmasked_batch_round_polys(words, claims, coins.batch_gamma, &coins.r_point);
            let mut pref_b = BinExt::ONE;
            let mut sum_da2 = BinExt::ZERO;
            for k in 0..bit_vars {
                let scale_inv = (coins.rho_batch * pref_b).inverse();
                let da0 = scale_inv * w_b[k][0];
                let da2 = scale_inv * w_b[k][2];
                out.g_batch.polys[k][0] ^= da0;
                out.g_batch.polys[k][2] ^= da2;
                sum_da2 ^= da2;
                pref_b = pref_b * coins.r_point[k];
            }
            out.g_batch.polys[0][1] ^= sum_da2;

            // 2. `delta_s`: XOR with raw `S_k(words)`.
            let n_leaves = shape.m_rows * shape.n_col;
            let eq_hi = bin_eq_table(&coins.r_point[R243_LEAF_LOG2..]);
            let leaves: Vec<Gf162> = (0..n_leaves)
                .map(|idx| Gf162::from_128_bits(words[2 * idx], words[2 * idx + 1]))
                .collect();
            for (idx, &leaf) in leaves.iter().enumerate() {
                let e = eq_hi[idx];
                for k in 0..R243_LEAF_BITS {
                    if leaf.bit(k) != 0 {
                        out.delta_s[k] ^= e;
                    }
                }
            }

            // 3. `g_rs`: shift `(a_{k,0}, a_{k,2})` by `(rho_rs * pref_k)^-1 * [c0_w, c2_w]`
            //    and compensate `a_{0,1}` to preserve `rs_mask_sum` identically.
            let w_rs = unmasked_rs_round_polys(
                words,
                &out.delta_s,
                &coins.r_point[R243_LEAF_LOG2..],
                coins.lambda,
                &coins.s_point,
            );
            let mut pref_s = Gf162::ONE;
            let mut sum_ds2 = Gf162::ZERO;
            for k in 0..hi_vars {
                let scale_inv = coins.rho_rs.mul(pref_s).inverse().unwrap();
                let da0 = scale_inv.mul(w_rs[k][0]);
                let da2 = scale_inv.mul(w_rs[k][2]);
                out.g_rs.polys[k][0] = out.g_rs.polys[k][0].add(da0);
                out.g_rs.polys[k][2] = out.g_rs.polys[k][2].add(da2);
                sum_ds2 = sum_ds2.add(da2);
                pref_s = pref_s.mul(coins.s_point[k]);
            }
            out.g_rs.polys[0][1] = out.g_rs.polys[0][1].add(sum_ds2);

            // 4. `delta_y`: XOR with raw row evaluations `Y_i(words)`.
            let beta_col = gf162_eq_table(&coins.s_point[..shape.l_col]);
            for i in 0..shape.m_rows {
                let mut yi = Gf162::ZERO;
                for j in 0..shape.n_col {
                    yi = yi.add(beta_col[j].mul(leaves[i * shape.n_col + j]));
                }
                out.delta_y[i] = out.delta_y[i].add(yi);
            }
            out
        };

        for _ in 0..16 {
            let coins = rand_coins(&mut rng);
            let seed1: [u8; 32] = core::array::from_fn(|_| rng.next_u64() as u8);
            let mut sim_rng = XofRng::from_seed(seed1);
            let mut sim_rng_dup = XofRng::from_seed(seed1);
            let sim_view = simulate_zk_binary_view(bit_vars, shape.l_row, &shared_claims, &coins, &mut sim_rng);

            let sim_masks = ZkOpeningMasks::random(bit_vars, shape.m_rows, &mut sim_rng_dup);
            let blind_row: Vec<Gf162> = (0..shape.n_col)
                .map(|_| Gf162::from_raw_masked([sim_rng_dup.next_u64(), sim_rng_dup.next_u64(), sim_rng_dup.next_u64()]))
                .collect();

            let masks_a = translate_masks(&words_a, &shared_claims, &coins, &sim_masks);
            let masks_b = translate_masks(&words_b, &shared_claims, &coins, &sim_masks);
            assert_ne!(masks_a, masks_b, "distinct witnesses require distinct translated masks");
            // Involution check proves the map is a 1-to-1 bijection on the uniform mask space.
            assert_eq!(translate_masks(&words_a, &shared_claims, &coins, &masks_a), sim_masks);
            assert_eq!(translate_masks(&words_b, &shared_claims, &coins, &masks_b), sim_masks);

            let view_a = zk_binary_view_with_coins(bit_vars, shape.l_row, &words_a, &blind_row, &shared_claims, &coins, &masks_a);
            let view_b = zk_binary_view_with_coins(bit_vars, shape.l_row, &words_b, &blind_row, &shared_claims, &coins, &masks_b);
            assert_eq!(view_a, sim_view, "real witness A must match simulator bit-for-bit under bijection");
            assert_eq!(view_b, sim_view, "real witness B must match simulator bit-for-bit under bijection");

            // Also verify for completely generic random claim point (`z_k not in {0, 1}`).
            let seed2: [u8; 32] = core::array::from_fn(|_| rng.next_u64() as u8);
            let mut sim_rng2 = XofRng::from_seed(seed2);
            let mut sim_rng2_dup = XofRng::from_seed(seed2);
            let sim_gen = simulate_zk_binary_view(bit_vars, shape.l_row, &gen_claims, &coins, &mut sim_rng2);
            let sm2 = ZkOpeningMasks::random(bit_vars, shape.m_rows, &mut sim_rng2_dup);
            let br2: Vec<Gf162> = (0..shape.n_col)
                .map(|_| Gf162::from_raw_masked([sim_rng2_dup.next_u64(), sim_rng2_dup.next_u64(), sim_rng2_dup.next_u64()]))
                .collect();
            let ma2 = translate_masks(&words_a, &gen_claims, &coins, &sm2);
            let va2 = zk_binary_view_with_coins(bit_vars, shape.l_row, &words_a, &br2, &gen_claims, &coins, &ma2);
            assert_eq!(va2, sim_gen);
        }

        // Empirical independence sanity: all-0 witness vs all-1 witness vs simulator all produce
        // indistinguishable ~50% bit density across masked S_k, masked Y_i, and y_blind.
        let zero_words = vec![0u64; 1usize << (bit_vars - 6)];
        let ones_words = vec![u64::MAX; 1usize << (bit_vars - 6)];
        let coins = rand_coins(&mut rng);
        for (label, w_opt) in [("all-zero", Some(&zero_words)), ("all-ones", Some(&ones_words)), ("simulator", None)] {
            let mut ones = 0usize;
            let mut total = 0usize;
            for _ in 0..64 {
                let view = if let Some(w) = w_opt {
                    let cl = vec![(z_gen.clone(), _eval_table(w, &z_gen))];
                    let m = ZkOpeningMasks::random(bit_vars, shape.m_rows, &mut rng);
                    let br: Vec<Gf162> = (0..shape.n_col)
                        .map(|_| Gf162::from_raw_masked([rng.next_u64(), rng.next_u64(), rng.next_u64()]))
                        .collect();
                    zk_binary_view_with_coins(bit_vars, shape.l_row, w, &br, &cl, &coins, &m)
                } else {
                    simulate_zk_binary_view(bit_vars, shape.l_row, &gen_claims, &coins, &mut rng)
                };
                for s in &view.masked_s_evals {
                    for limb in &s.0 {
                        ones += limb.0.count_ones() as usize;
                        total += 64;
                    }
                }
                for y in &view.masked_row_evals {
                    ones += (y.0[0].count_ones() + y.0[1].count_ones() + y.0[2].count_ones()) as usize;
                    total += R243_DEG;
                }
                ones += (view.y_blind.0[0].count_ones() + view.y_blind.0[1].count_ones() + view.y_blind.0[2].count_ones()) as usize;
                total += R243_DEG;
            }
            let frac = ones as f64 / total as f64;
            assert!((0.49..=0.51).contains(&frac), "{label} bit density {frac} outside [0.49, 0.51]");
        }
    }
}
