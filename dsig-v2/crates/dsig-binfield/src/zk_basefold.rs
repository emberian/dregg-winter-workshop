//! Disjoint-Coset Interleaved Zero-Knowledge BaseFold (`ZkBaseFold`) over `(GF2_64, BinExt)`
//! with 32-byte (`Everyday80`) and 50-byte (`Standard128`) `TurboSHAKE256` Octopus Merkle
//! commitments and `[HKKTW26]` pre-query proof-of-work grinding.
//!
//! # Mathematical Architecture
//!
//! 1. **Disjoint Affine Coset Evaluation (`beta + U^(0)`) & Upper-Subcube Pad Independence**:
//!    In the unshifted Lin–Chung–Han additive NTT on `U^(0) = span(1, X, ..., X^(d0 - 1))`,
//!    `0 in U^(0)` forces every normalized subspace polynomial `W_hat_j(0) = 0`, so `code0[0]`
//!    equals `words[0]` verbatim even when upper coordinates are randomized. Shifting the
//!    evaluation domain to the disjoint affine coset `beta + U^(0)` with `beta = X^d0 notin U^(0)`
//!    (`d0 = m + log_inv_rate < 64`) ensures `(beta + U^(0)) cap U_j = empty` for every
//!    `j <= d0`. Placing uniform `GF2_64` pads on the upper subcube
//!    `P_r = {y in {0,1}^m : y_kappa = ... = y_{m-1} = 1} = [2^m - 2^kappa, 2^m)` (`2^kappa >=
//!    q_opened + w_0`) maps under `mobius_gf64` + coset additive FFT to
//!    `f(alpha) = (prod_{j=kappa}^{m-1} W_hat_j(alpha)) * g(alpha)`, where the prefactor is
//!    nonzero everywhere on `beta + U^(0)` and `g` ranges bijectively over `GF(2^64)[X]_{< 2^kappa}`.
//!    Hence for every set `S` of `|S| <= 2^kappa` distinct coset points, the pad restriction
//!    `P|_{P_r} -> (f(alpha))_{alpha in S}` is surjective (full row rank `|S|`), closing the
//!    deferred pad-independence lemma (`Dsig.Crypto.CosetZkBaseFold.coset_pad_restriction_surjective`).
//!
//! 2. **Zero-Constraint ZK Bit-Table Reduction (Frigo–shelat Trace-Zero)**:
//!    A packed bit-table `M : {0,1}^bit_vars -> F_2` (`2^(bit_vars - 6)` `GF2_64` words) is
//!    committed alongside 330 constant auxiliary words (`t_trace[0..320]` in `GF2_64`, `r_trace` and
//!    `b_trace = r_trace^2` in `BinExt`, stored as 10 `GF2_64` limbs) in the slack between the
//!    data block and `P_r`. Batched bit-table claims `sum_j alpha_batch^j M~(z_j) = s_claim`
//!    reduce via 320 trace-zero elements `U_k = S_k + bit_k(s_claim) * rho + t_k^2 + t_k` and
//!    1 masked element `a = r + sum_k delta_k t_k` to ONE linear query `<P_M, W_total> = s_total`
//!    on the packed `GF2_64` table `P_M`, with ZERO extra circuit/R1CS constraints, ZERO
//!    restrictions on evaluation points `z_j` (even Boolean points), and `O(K * m)` verifier
//!    folding via Frobenius linearized polynomials (`FrobLinearCoeffs`).
//!
//! 3. **Interleaved Mask Fold (`Protocol 7.1`) & Lockstep Coset BaseFold**:
//!    The commitment interleaves the `GF2_64` coset codeword `Enc_coset(P_M)` (8 B/symbol) with
//!    an independent uniform `BinExt` mask codeword `Enc_coset(omega)` (40 B/symbol) and per-leaf
//!    salt under one Octopus Merkle tree. Before BaseFold begins, the prover sends ONE `BinExt`
//!    mask claim `s' = <omega, W_total>`, the verifier draws `gamma in E \ {0}`, and both parties
//!    form the virtual folded oracle `P^gamma = (1 + gamma) * P_M + gamma * omega` (`lerp` in
//!    characteristic 2) with target `(1 + gamma) * s_total + gamma * s'`. Because `omega -> P^gamma`
//!    is a bijection on `E^(2^m)`, the entire BaseFold transcript is exact HVZK with zero leakage,
//!    while inner stages elide fiber slots already recomputed from the previous stage's fold.
//!
//! 4. **Security Regime**:
//!    Strictly analyzed at the Unique Decoding Radius `delta = (1 - rho) / 2`, where `[BCIKS20]`
//!    Theorem 1.4 holds unconditionally on additive domains over proper subfields (`GF2_64 subset
//!    BinExt`), remaining immune to `DKTZ26` (`ePrint 2026/2424`).

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, BinMerkleTree, bin_root_from_opening};
use std::collections::BTreeSet;
use std::ops::Range;
use std::sync::OnceLock;

use dsig_field::keccak::pow::{grind_pow, pow_ok};
use dsig_field::keccak::{
    DIGEST32_BYTES, DOMAIN_LEAF, Digest32, Sponge, State, keccak_p12_batch,
};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::accounting;
use crate::ext::{
    BIN_EXT_BYTES, BinExt, coset_fold_ext_slice, dot, dot_gf64, lerp_gf64_ext_slice,
    pair_products_c02, scale_slice,
};
use crate::merkle::{MerkleTree32, root_from_opening32};
use crate::gf64::{GF2_64, dual_basis, trace_one_elem};
use crate::pcs::{PhiLut, dual_x_frob_tables, dual_y_frob_tables};
use crate::poly::{StreamingEq, eq_at_index, eq_table, fold, mobius_gf64, xor_transform_ext};
use crate::transcript::BinTranscript;
use crate::zk_bitpcs::lanes;
use crate::zk_ligero::{BinZkProfile, TraceLinearQuery};

/// Constant auxiliary words for zero-constraint trace-zero bit-table opening:
/// `320` `GF2_64` trace masks `t_trace` + `5` limbs of `r_trace` + `5` limbs of `b_trace = r_trace^2`.
pub const TRACE_AUX_WORDS: usize = 320 + 5 + 5;

/// Constant auxiliary words for unified slab trace-zero opening (`TRACE_AUX_WORDS` + `5` limbs of `p_otp`).
pub const SLAB_TRACE_AUX_WORDS: usize = TRACE_AUX_WORDS + 5;

#[inline(never)]
fn zeroize_slice<T: Copy + Send + Sync>(slice: &mut [T], zero: T) {
    par::for_each_chunk_mut(slice, 1 << 14, |_, chunk| {
        for slot in chunk.iter_mut() {
            // SAFETY: `slot` is a valid, aligned, uniquely borrowed mutable reference.
            unsafe { core::ptr::write_volatile(slot, zero) };
        }
    });
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[inline(never)]
fn zeroize_val<T: Copy>(val: &mut T, zero: T) {
    // SAFETY: `val` is a valid, aligned, uniquely borrowed mutable reference.
    unsafe { core::ptr::write_volatile(val, zero) };
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Default inverse rate exponent (`rho = 2^-3 = 1/8`).
pub const DEFAULT_LOG_INV_RATE: usize = 3;

const WIRE_MAGIC: &[u8; 4] = b"ZKBF";
const WIRE_VERSION: u8 = 2;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkBaseFoldError {
    Size,
    Shape,
    ProfileMismatch,
    Claims,
    TraceNonZero,
    ZeroChallenge,
    BaseFoldSumcheck,
    FinalPoly,
    Pow,
    Merkle { tree: usize },
}

#[inline]
const fn salt_bytes_for(profile: BinZkProfile) -> usize {
    profile.salt_bytes()
}

/// Upper pad subcube range `P_r = {y in {0,1}^m : y_kappa = ... = y_{m-1} = 1} = [2^m - 2^kappa, 2^m)`.
#[inline]
pub const fn pad_subcube_range(code_word_vars: usize, pad_vars: usize) -> Range<usize> {
    let total = 1usize << code_word_vars;
    let pad_len = 1usize << pad_vars;
    (total - pad_len)..total
}

/// Parameters for Disjoint-Coset Interleaved Zero-Knowledge BaseFold over packed bit-tables.
#[derive(Clone, Debug, PartialEq)]
pub struct ZkBaseFoldParams {
    pub profile: BinZkProfile,
    /// Number of packed bit-table variables (`2^(bit_vars - 6)` packed `u64` words).
    pub bit_vars: usize,
    /// `word_vars = bit_vars - 6`.
    pub word_vars: usize,
    /// Committed hypercube word dimension `m`: holds data words, `TRACE_AUX_WORDS`, and `2^pad_vars` pads.
    pub code_word_vars: usize,
    /// Upper-subcube pad dimension `kappa` (`2^pad_vars >= queries * 2^fold_0 + 2^fold_0`).
    pub pad_vars: usize,
    /// Inverse rate exponent (`rho = 2^-log_inv_rate`, `1..=4`).
    pub log_inv_rate: usize,
    /// Per-stage BaseFold folding schedule (`sum == code_word_vars - final_vars`).
    pub fold_schedule: Vec<usize>,
    /// Number of variables left unfolded in `final_coeffs` (`4..=12`).
    pub final_vars: usize,
    /// Number of distinct stage-0 fiber trajectories queried.
    pub queries: usize,
    /// `[HKKTW26]` pre-query proof-of-work grinding bits (`0..=63`).
    pub pow_bits: u32,
    /// Merkle digest width (`32` for `Everyday80`, `50` for `Standard128`).
    pub digest_bytes: usize,
    /// Per-leaf stage-0 salt width (`16` for `Everyday80`, `32` for `Standard128`).
    pub salt_bytes: usize,
    /// Disjoint affine coset shift `beta = X^d0 notin U^(0)` (`d0 = code_word_vars + log_inv_rate < 64`).
    pub coset_shift: GF2_64,
    /// Effective QROM round-by-round security bits (Grover-halved PoW + UDR queries + MCA).
    pub rbr_bits: f64,
    /// Certified `[CDHZ25]` QROM security bits at the profile's quantum query budget.
    pub qrom_bits: f64,
    /// Certified classical ROM security bits at `t = 2^64` queries.
    pub classical_bits: f64,
}

impl ZkBaseFoldParams {
    /// Construct byte-optimal canonical parameters for `bit_vars` at `profile`
    /// (`log_inv_rate = 3`, the profile's grinding).
    pub fn new(bit_vars: usize, profile: BinZkProfile) -> Result<Self, ZkBaseFoldError> {
        Self::new_with_pow(bit_vars, DEFAULT_LOG_INV_RATE, profile, profile.grind_bits())
    }

    /// Construct byte-optimal canonical parameters for `(bit_vars, log_inv_rate, profile, pow_bits)`.
    pub fn new_with_pow(
        bit_vars: usize,
        log_inv_rate: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<Self, ZkBaseFoldError> {
        if !(1..=4).contains(&log_inv_rate) || pow_bits > 63 || !(10..=54).contains(&bit_vars) {
            return Err(ZkBaseFoldError::Size);
        }
        let payload_need = Self::payload_need(bit_vars)?;
        let (sched, final_vars) = choose_schedule(bit_vars - 6, payload_need, log_inv_rate, profile, pow_bits)?;
        Self::new_with_schedule(bit_vars, log_inv_rate, sched, final_vars, profile, pow_bits)
    }

    /// Construct canonical parameters with an explicit `(fold_schedule, final_vars, pow_bits)`.
    pub fn new_with_schedule(
        bit_vars: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<Self, ZkBaseFoldError> {
        if !(1..=4).contains(&log_inv_rate)
            || pow_bits > 63
            || !(10..=54).contains(&bit_vars)
            || !(4..=12).contains(&final_vars)
            || fold_schedule.is_empty()
            || fold_schedule.len() > 32
            || fold_schedule.iter().any(|&k| !(1..=6).contains(&k))
        {
            return Err(ZkBaseFoldError::Size);
        }
        let f0 = fold_schedule[0];
        let (code_word_vars, pad_vars, queries, rbr_bits, qrom_bits, classical_bits) =
            Self::compute_dimensions(bit_vars, log_inv_rate, f0, fold_schedule.len(), profile, pow_bits)?;
        let total_folds: usize = fold_schedule.iter().sum();
        if code_word_vars <= final_vars || total_folds != code_word_vars - final_vars {
            return Err(ZkBaseFoldError::Size);
        }
        let d0 = code_word_vars + log_inv_rate;
        if d0 >= 64 {
            return Err(ZkBaseFoldError::Size);
        }
        let top_fibers = 1usize << (d0 - f0);
        if queries > top_fibers {
            return Err(ZkBaseFoldError::Size);
        }
        let coset_shift = GF2_64::new(1u64 << d0);
        Ok(Self {
            profile,
            bit_vars,
            word_vars: bit_vars - 6,
            code_word_vars,
            pad_vars,
            log_inv_rate,
            fold_schedule,
            final_vars,
            queries,
            pow_bits,
            digest_bytes: profile.digest_bytes(),
            salt_bytes: salt_bytes_for(profile),
            coset_shift,
            rbr_bits,
            qrom_bits,
            classical_bits,
        })
    }

    /// Fixed-point solver for `(code_word_vars, pad_vars, queries, rbr_bits, qrom_bits, classical_bits)`.
    fn compute_dimensions(
        bit_vars: usize,
        log_inv_rate: usize,
        f0: usize,
        num_trees: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<(usize, usize, usize, f64, f64, f64), ZkBaseFoldError> {
        compute_dimensions_payload(bit_vars - 6, Self::payload_need(bit_vars)?, log_inv_rate, f0, num_trees, profile, pow_bits)
    }

    /// The words the message must hold besides the pads: the data and [`TRACE_AUX_WORDS`].
    fn payload_need(bit_vars: usize) -> Result<usize, ZkBaseFoldError> {
        let data_words = 1usize.checked_shl(bit_vars as u32 - 6).ok_or(ZkBaseFoldError::Size)?;
        data_words.checked_add(TRACE_AUX_WORDS).ok_or(ZkBaseFoldError::Size)
    }

    /// Recompute canonical parameters matching `self`'s configuration for verifier validation.
    pub fn canonical(&self) -> Result<Self, ZkBaseFoldError> {
        Self::new_with_schedule(
            self.bit_vars,
            self.log_inv_rate,
            self.fold_schedule.clone(),
            self.final_vars,
            self.profile,
            self.pow_bits,
        )
    }

    #[inline]
    pub const fn d0(&self) -> usize {
        self.code_word_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn data_words(&self) -> usize {
        1usize << self.word_vars
    }

    #[inline]
    pub const fn off_t(&self) -> usize {
        self.data_words()
    }

    #[inline]
    pub const fn off_r(&self) -> usize {
        self.off_t() + 320
    }

    #[inline]
    pub const fn off_b(&self) -> usize {
        self.off_r() + 5
    }

    #[inline]
    pub const fn pad_range(&self) -> Range<usize> {
        pad_subcube_range(self.code_word_vars, self.pad_vars)
    }

    #[inline]
    pub const fn total_folds(&self) -> usize {
        self.code_word_vars - self.final_vars
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zkbasefold/v1".to_vec();
        out.push(self.profile.id());
        for x in [
            self.bit_vars,
            self.code_word_vars,
            self.pad_vars,
            self.log_inv_rate,
            self.final_vars,
            self.queries,
            self.pow_bits as usize,
            self.digest_bytes,
            self.salt_bytes,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.coset_shift.to_bytes());
        out.extend_from_slice(&(self.fold_schedule.len() as u64).to_le_bytes());
        for &k in &self.fold_schedule {
            out.push(k as u8);
        }
        out
    }

    /// Expected wire size in bytes (used by the deterministic schedule optimizer).
    pub fn estimated_proof_bytes(&self) -> f64 {
        estimated_proof_bytes_core(
            self.code_word_vars,
            self.log_inv_rate,
            &self.fold_schedule,
            self.final_vars,
            self.queries,
            self.digest_bytes,
            self.salt_bytes,
        )
    }

    #[inline]
    fn core(&self) -> BaseFoldCore<'_> {
        BaseFoldCore {
            profile: self.profile,
            code_word_vars: self.code_word_vars,
            log_inv_rate: self.log_inv_rate,
            fold_schedule: &self.fold_schedule,
            final_vars: self.final_vars,
            queries: self.queries,
            pow_bits: self.pow_bits,
            salt_bytes: self.salt_bytes,
            coset_shift: self.coset_shift,
        }
    }
}

fn compute_dimensions_payload(
    word_vars: usize,
    payload_need: usize,
    log_inv_rate: usize,
    f0: usize,
    num_trees: usize,
    profile: BinZkProfile,
    pow_bits: u32,
) -> Result<(usize, usize, usize, f64, f64, f64), ZkBaseFoldError> {
    let target = profile.target();
    let mut m = (word_vars + 1).max(6);
    for _ in 0..16 {
        let d0 = m + log_inv_rate;
        if d0 >= 64 {
            return Err(ZkBaseFoldError::Size);
        }
        let challenge_rounds = challenge_rounds_of(m, num_trees, pow_bits);
        // The proximity term is `2^d0 / |E|` ([`accounting::hiding_rbr`]).
        let q = accounting::least_hiding_queries(&target, log_inv_rate, pow_bits, d0 as u64, challenge_rounds)
            .ok_or(ZkBaseFoldError::Size)?;
        let w0 = 1usize << f0;
        // Reserve `q * w0` symbols for opened stage-0 fibers plus `w0` extra pad degrees of
        // freedom so every unopened leaf retains `w0 * 64` bits of pad entropy alongside salt.
        let min_pads = q.checked_mul(w0).and_then(|x| x.checked_add(w0)).ok_or(ZkBaseFoldError::Size)?;
        let pad_vars = min_pads.next_power_of_two().trailing_zeros() as usize;
        let pad_len = 1usize << pad_vars;
        let total_need = payload_need.checked_add(pad_len).ok_or(ZkBaseFoldError::Size)?;
        let mut new_m = m.max(pad_vars + 1);
        while (1usize << new_m) < total_need {
            new_m += 1;
            if new_m + log_inv_rate >= 64 {
                return Err(ZkBaseFoldError::Size);
            }
        }
        if new_m == m {
            let rbr_q = accounting::rbr_bits(q, log_inv_rate, (pow_bits / 2) as f64, d0);
            let rbr_c = accounting::rbr_bits(q, log_inv_rate, pow_bits as f64, d0);
            let qrom_bits = accounting::qrom_bits(rbr_q, challenge_rounds, target.log_qrom_queries as f64, target.digest_bits as f64);
            let classical_bits = accounting::classical_bits(rbr_c, target.digest_bits as f64);
            return Ok((m, pad_vars, q, rbr_q, qrom_bits, classical_bits));
        }
        m = new_m;
    }
    Err(ZkBaseFoldError::Size)
}

/// The challenge rounds the QROM envelope charges for a ZK-BaseFold opening of `2^m` words in
/// `num_trees` stages: the trace layer's and the opening's statement challenges, the mask fold, one
/// round per folded variable, one per tree, the query challenge and grinding.
pub const fn challenge_rounds_of(code_word_vars: usize, num_trees: usize, pow_bits: u32) -> usize {
    6 + code_word_vars + num_trees + (pow_bits > 0) as usize
}

fn estimated_proof_bytes_core(
    code_word_vars: usize,
    log_inv_rate: usize,
    fold_schedule: &[usize],
    final_vars: usize,
    queries: usize,
    digest_bytes: usize,
    salt_bytes: usize,
) -> f64 {
    let total_folds = code_word_vars - final_vars;
    let fixed = 6
        + 320 * GF2_64::BYTES
        + 2 * BIN_EXT_BYTES
        + 4 + total_folds * 2 * BIN_EXT_BYTES
        + 4 + (fold_schedule.len() - 1) * digest_bytes
        + 4 + (1usize << final_vars) * BIN_EXT_BYTES
        + 8
        + 20;
    let mut tot = fixed as f64;
    let mut cur_q = queries as f64;
    let mut d_cur = code_word_vars + log_inv_rate;
    for (idx, &k) in fold_schedule.iter().enumerate() {
        let leaves = 1usize << (d_cur - k);
        if idx == 0 {
            let w0 = 1usize << k;
            tot += cur_q * (w0 * (GF2_64::BYTES + BIN_EXT_BYTES) + salt_bytes) as f64;
            tot += accounting::expected_siblings(leaves, cur_q) * digest_bytes as f64;
        } else {
            let prev_q = cur_q;
            cur_q = accounting::expected_distinct(leaves, prev_q);
            let missing = (cur_q * ((1usize << k) as f64) - prev_q).max(0.0);
            tot += 8.0 + missing * BIN_EXT_BYTES as f64;
            tot += accounting::expected_siblings(leaves, cur_q) * digest_bytes as f64;
        }
        d_cur -= k;
    }
    tot
}

/// The pads of a shape with `queries` queries and first fold `2^f0`: `queries * 2^f0` symbols for
/// the opened stage-0 fibers and `2^f0` more, so every unopened leaf keeps `2^f0 * 64` bits of pad
/// entropy beside its salt, rounded up to a power of two (`2^pad_vars`).
fn pad_vars_for(queries: usize, f0: usize) -> Option<usize> {
    let w0 = 1usize << f0;
    let min_pads = queries.checked_mul(w0)?.checked_add(w0)?;
    Some(min_pads.next_power_of_two().trailing_zeros() as usize)
}

/// The schedule of a message of `2^code_word_vars` words with first fold `2^fold0`: the folds, the
/// final size, and the query count and pad size the accounting gives it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldSchedule {
    pub folds: Vec<usize>,
    pub final_vars: usize,
    pub queries: usize,
    pub pad_vars: usize,
}

/// The calculator behind the plan table ([`plan_rows`]): the schedule with the fewest expected
/// proof bytes ([`ZkBaseFoldParams::estimated_proof_bytes`]) for a message of `2^m` words with first
/// fold `2^f0`, at rate `2^-log_inv_rate` and `pow_bits` grinding bits. Stages are tried by count
/// (`1..=32`), then the final size (`4..=10`, at least `min(6, m - f0)`), then the inner folds
/// (every split into folds of `1..=4` up to 14 folded variables, runs of 2, 3 or 4 past that); ties
/// go to the first. `None` when no schedule reaches the target.
pub fn best_schedule_at(profile: BinZkProfile, log_inv_rate: usize, pow_bits: u32, f0: usize, m: usize) -> Option<ZkBaseFoldSchedule> {
    let d0 = m + log_inv_rate;
    if d0 >= 64 || !(1..=3).contains(&f0) {
        return None;
    }
    let fv_lo = 6usize.min(m.saturating_sub(f0));
    let fv_hi = 10usize.min(m.saturating_sub(f0));
    if fv_lo < 4 || fv_lo > fv_hi {
        return None;
    }
    let target = profile.target();
    let mut best: Option<(f64, ZkBaseFoldSchedule)> = None;
    for num_trees in 1..=32usize {
        let rounds = challenge_rounds_of(m, num_trees, pow_bits);
        let Some(queries) = accounting::least_hiding_queries(&target, log_inv_rate, pow_bits, d0 as u64, rounds) else {
            continue;
        };
        let Some(pad_vars) = pad_vars_for(queries, f0) else {
            continue;
        };
        if pad_vars + 1 > m || queries > 1usize << (d0 - f0) {
            continue;
        }
        let k_inner = num_trees - 1;
        for final_vars in fv_lo..=fv_hi {
            let rem = m - final_vars - f0;
            if (k_inner == 0 && rem != 0) || (k_inner > 0 && (rem < k_inner || rem > 4 * k_inner)) {
                continue;
            }
            let mut candidates = Vec::new();
            if rem <= 14 {
                enumerate_inner_splits_exact(rem, k_inner, 4, &mut Vec::new(), &mut candidates);
            } else {
                for chunk in 2..=4usize {
                    if rem.div_ceil(chunk) != k_inner {
                        continue;
                    }
                    let mut tail = Vec::with_capacity(k_inner);
                    let mut left = rem;
                    while left > 0 {
                        let step = left.min(chunk);
                        tail.push(step);
                        left -= step;
                    }
                    candidates.push(tail);
                }
            }
            for tail in candidates {
                let mut folds = Vec::with_capacity(num_trees);
                folds.push(f0);
                folds.extend_from_slice(&tail);
                let est = estimated_proof_bytes_core(m, log_inv_rate, &folds, final_vars, queries, profile.digest_bytes(), salt_bytes_for(profile));
                if best.as_ref().is_none_or(|(b, _)| est < *b) {
                    best = Some((est, ZkBaseFoldSchedule { folds, final_vars, queries, pad_vars }));
                }
            }
        }
    }
    best.map(|(_, s)| s)
}

/// The schedule a message of `payload_need` words (besides the pads) gets: for each first fold
/// `2^f0` (`f0 = 1, 2, 3`), the least `m > word_vars` whose schedule's pads fit beside the payload
/// in `2^m` words, read from the plan table at rate `1/8` and the profile's grinding and from
/// [`best_schedule_at`] otherwise; of those, the one with the fewest expected bytes (ties to the
/// smaller `f0`). Returns the folds and the final size.
fn choose_schedule(
    word_vars: usize,
    payload_need: usize,
    log_inv_rate: usize,
    profile: BinZkProfile,
    pow_bits: u32,
) -> Result<(Vec<usize>, usize), ZkBaseFoldError> {
    if log_inv_rate == DEFAULT_LOG_INV_RATE && pow_bits == profile.grind_bits() {
        choose_schedule_from(word_vars, payload_need, log_inv_rate, profile, |f0, m| plan(profile, f0, m).map(ZkBaseFoldPlan::schedule))
    } else {
        choose_schedule_from(word_vars, payload_need, log_inv_rate, profile, |f0, m| best_schedule_at(profile, log_inv_rate, pow_bits, f0, m))
    }
}

/// [`choose_schedule`] with the schedule at `(f0, m)` from `schedule_at`.
fn choose_schedule_from(
    word_vars: usize,
    payload_need: usize,
    log_inv_rate: usize,
    profile: BinZkProfile,
    schedule_at: impl Fn(usize, usize) -> Option<ZkBaseFoldSchedule>,
) -> Result<(Vec<usize>, usize), ZkBaseFoldError> {
    let mut best: Option<(f64, Vec<usize>, usize)> = None;
    for f0 in 1..=3usize {
        let mut m = (word_vars + 1).max(6);
        let chosen = loop {
            if m + log_inv_rate >= 64 {
                break None;
            }
            if let Some(s) = schedule_at(f0, m) {
                if payload_need.checked_add(1usize << s.pad_vars).is_some_and(|need| need <= 1usize << m) {
                    break Some((m, s));
                }
            }
            m += 1;
        };
        let Some((m, s)) = chosen else {
            continue;
        };
        let est = estimated_proof_bytes_core(m, log_inv_rate, &s.folds, s.final_vars, s.queries, profile.digest_bytes(), salt_bytes_for(profile));
        if best.as_ref().is_none_or(|(b, _, _)| est < *b) {
            best = Some((est, s.folds, s.final_vars));
        }
    }
    best.map(|(_, folds, final_vars)| (folds, final_vars)).ok_or(ZkBaseFoldError::Size)
}

/// One row of the plan table: the schedule [`best_schedule_at`] gives a message of
/// `2^code_word_vars` words with first fold `2^fold0`, at rate `1/8` and the profile's grinding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldPlan {
    pub profile: BinZkProfile,
    pub fold0: usize,
    pub code_word_vars: usize,
    pub folds: &'static [usize],
    pub final_vars: usize,
    pub queries: usize,
    pub pad_vars: usize,
}

impl ZkBaseFoldPlan {
    pub fn schedule(&self) -> ZkBaseFoldSchedule {
        ZkBaseFoldSchedule { folds: self.folds.to_vec(), final_vars: self.final_vars, queries: self.queries, pad_vars: self.pad_vars }
    }
}

#[path = "zk_basefold_plan_rows.rs"]
pub mod plan_rows;

/// The table row for `(profile, fold0, code_word_vars)`.
pub fn plan(profile: BinZkProfile, fold0: usize, code_word_vars: usize) -> Option<&'static ZkBaseFoldPlan> {
    plan_rows::ZK_BASEFOLD_PLANS.iter().find(|p| p.profile == profile && p.fold0 == fold0 && p.code_word_vars == code_word_vars)
}

fn enumerate_inner_splits_exact(
    rem: usize,
    parts: usize,
    max_part: usize,
    cur: &mut Vec<usize>,
    out: &mut Vec<Vec<usize>>,
) {
    if parts == 0 {
        if rem == 0 {
            out.push(cur.clone());
        }
        return;
    }
    if rem < parts || rem > parts * max_part {
        return;
    }
    let min_k = rem.saturating_sub((parts - 1) * max_part).max(1);
    let max_k = (rem - (parts - 1)).min(max_part);
    for k in min_k..=max_k {
        cur.push(k);
        enumerate_inner_splits_exact(rem - k, parts - 1, max_part, cur, out);
        cur.pop();
    }
}

/// Shared BaseFold schedule/codeword metadata used by both [`ZkBaseFoldParams`] and
/// [`ZkBaseFoldTraceParams`].
#[derive(Clone, Copy)]
struct BaseFoldCore<'a> {
    profile: BinZkProfile,
    code_word_vars: usize,
    log_inv_rate: usize,
    fold_schedule: &'a [usize],
    final_vars: usize,
    queries: usize,
    pow_bits: u32,
    salt_bytes: usize,
    coset_shift: GF2_64,
}

impl BaseFoldCore<'_> {
    #[inline]
    const fn d0(&self) -> usize {
        self.code_word_vars + self.log_inv_rate
    }

    #[inline]
    const fn total_folds(&self) -> usize {
        self.code_word_vars - self.final_vars
    }
}

/// Parameters for Unified Slab Trace-Bit-Packing over Disjoint-Coset Interleaved ZK BaseFold
/// (`data_words`, sparse `b = 1` `blind_words`, Frigo–shelat trace masks, `p_otp`, and `MaskBank`
/// committed together in ONE Octopus Merkle tree with polylogarithmic `O(m)` verifier folding).
#[derive(Clone, Debug, PartialEq)]
pub struct ZkBaseFoldTraceParams {
    pub profile: BinZkProfile,
    /// Number of packed data bit-table variables (`6..=54`, `data_words = 2^(bit_vars - 6)`).
    pub bit_vars: usize,
    /// `word_vars = bit_vars - 6`.
    pub word_vars: usize,
    /// Number of sparse `b = 1` blinding prefix words (`0 <= blind_words <= data_words`).
    pub blind_words: usize,
    /// Number of `BinExt` `MaskBank` slots committed alongside the bit-table.
    pub num_masks: usize,
    /// Committed hypercube word dimension `m` (`payload + 2^pad_vars <= 2^m`).
    pub code_word_vars: usize,
    /// Upper-subcube pad dimension `kappa`.
    pub pad_vars: usize,
    /// Inverse rate exponent (`rho = 2^-log_inv_rate`, `1..=4`).
    pub log_inv_rate: usize,
    /// Per-stage BaseFold folding schedule (`sum == code_word_vars - final_vars`).
    pub fold_schedule: Vec<usize>,
    /// Number of variables left unfolded in `final_coeffs` (`4..=12`).
    pub final_vars: usize,
    /// Number of distinct stage-0 fiber trajectories queried.
    pub queries: usize,
    /// `[HKKTW26]` pre-query proof-of-work grinding bits (`0..=63`).
    pub pow_bits: u32,
    /// Merkle digest width (`32` for `Everyday80`, `50` for `Standard128`).
    pub digest_bytes: usize,
    /// Per-leaf stage-0 salt width (`16` for `Everyday80`, `32` for `Standard128`).
    pub salt_bytes: usize,
    /// Disjoint affine coset shift `beta = X^d0 notin U^(0)`.
    pub coset_shift: GF2_64,
    pub rbr_bits: f64,
    pub qrom_bits: f64,
    pub classical_bits: f64,
}

impl ZkBaseFoldTraceParams {
    /// Construct byte-optimal canonical parameters for `(bit_vars, blind_words, num_masks, profile)`
    /// (`log_inv_rate = 3`, the profile's grinding).
    pub fn new(
        bit_vars: usize,
        blind_words: usize,
        num_masks: usize,
        profile: BinZkProfile,
    ) -> Result<Self, ZkBaseFoldError> {
        Self::new_with_pow(bit_vars, blind_words, num_masks, DEFAULT_LOG_INV_RATE, profile, profile.grind_bits())
    }

    /// Construct byte-optimal canonical parameters for `(bit_vars, blind_words, num_masks, log_inv_rate, profile, pow_bits)`.
    pub fn new_with_pow(
        bit_vars: usize,
        blind_words: usize,
        num_masks: usize,
        log_inv_rate: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<Self, ZkBaseFoldError> {
        if !(1..=4).contains(&log_inv_rate) || pow_bits > 63 || !(6..=54).contains(&bit_vars) {
            return Err(ZkBaseFoldError::Size);
        }
        let payload_need = Self::payload_need(bit_vars, blind_words, num_masks)?;
        let (sched, final_vars) = choose_schedule(bit_vars - 6, payload_need, log_inv_rate, profile, pow_bits)?;
        Self::new_with_schedule(bit_vars, blind_words, num_masks, log_inv_rate, sched, final_vars, profile, pow_bits)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new_with_schedule(
        bit_vars: usize,
        blind_words: usize,
        num_masks: usize,
        log_inv_rate: usize,
        fold_schedule: Vec<usize>,
        final_vars: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<Self, ZkBaseFoldError> {
        if !(1..=4).contains(&log_inv_rate)
            || pow_bits > 63
            || !(6..=54).contains(&bit_vars)
            || !(4..=12).contains(&final_vars)
            || fold_schedule.is_empty()
            || fold_schedule.len() > 32
            || fold_schedule.iter().any(|&k| !(1..=6).contains(&k))
        {
            return Err(ZkBaseFoldError::Size);
        }
        let f0 = fold_schedule[0];
        let (code_word_vars, pad_vars, queries, rbr_bits, qrom_bits, classical_bits) =
            Self::compute_dimensions(
                bit_vars,
                blind_words,
                num_masks,
                log_inv_rate,
                f0,
                fold_schedule.len(),
                profile,
                pow_bits,
            )?;
        let total_folds: usize = fold_schedule.iter().sum();
        if code_word_vars <= final_vars || total_folds != code_word_vars - final_vars {
            return Err(ZkBaseFoldError::Size);
        }
        let d0 = code_word_vars + log_inv_rate;
        if d0 >= 64 {
            return Err(ZkBaseFoldError::Size);
        }
        let top_fibers = 1usize << (d0 - f0);
        if queries > top_fibers {
            return Err(ZkBaseFoldError::Size);
        }
        let coset_shift = GF2_64::new(1u64 << d0);
        Ok(Self {
            profile,
            bit_vars,
            word_vars: bit_vars - 6,
            blind_words,
            num_masks,
            code_word_vars,
            pad_vars,
            log_inv_rate,
            fold_schedule,
            final_vars,
            queries,
            pow_bits,
            digest_bytes: profile.digest_bytes(),
            salt_bytes: salt_bytes_for(profile),
            coset_shift,
            rbr_bits,
            qrom_bits,
            classical_bits,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_dimensions(
        bit_vars: usize,
        blind_words: usize,
        num_masks: usize,
        log_inv_rate: usize,
        f0: usize,
        num_trees: usize,
        profile: BinZkProfile,
        pow_bits: u32,
    ) -> Result<(usize, usize, usize, f64, f64, f64), ZkBaseFoldError> {
        let payload_need = Self::payload_need(bit_vars, blind_words, num_masks)?;
        compute_dimensions_payload(bit_vars - 6, payload_need, log_inv_rate, f0, num_trees, profile, pow_bits)
    }

    /// The words the message must hold besides the pads: the data, the blinding prefix,
    /// [`SLAB_TRACE_AUX_WORDS`] and five words a mask slot.
    fn payload_need(bit_vars: usize, blind_words: usize, num_masks: usize) -> Result<usize, ZkBaseFoldError> {
        let data_words = 1usize.checked_shl(bit_vars as u32 - 6).ok_or(ZkBaseFoldError::Size)?;
        if blind_words > data_words {
            return Err(ZkBaseFoldError::Size);
        }
        let mask_words = num_masks.checked_mul(5).ok_or(ZkBaseFoldError::Size)?;
        data_words
            .checked_add(blind_words)
            .and_then(|x| x.checked_add(SLAB_TRACE_AUX_WORDS))
            .and_then(|x| x.checked_add(mask_words))
            .ok_or(ZkBaseFoldError::Size)
    }

    pub fn canonical(&self) -> Result<Self, ZkBaseFoldError> {
        Self::new_with_schedule(
            self.bit_vars,
            self.blind_words,
            self.num_masks,
            self.log_inv_rate,
            self.fold_schedule.clone(),
            self.final_vars,
            self.profile,
            self.pow_bits,
        )
    }

    #[inline]
    fn core(&self) -> BaseFoldCore<'_> {
        BaseFoldCore {
            profile: self.profile,
            code_word_vars: self.code_word_vars,
            log_inv_rate: self.log_inv_rate,
            fold_schedule: &self.fold_schedule,
            final_vars: self.final_vars,
            queries: self.queries,
            pow_bits: self.pow_bits,
            salt_bytes: self.salt_bytes,
            coset_shift: self.coset_shift,
        }
    }

    #[inline]
    pub const fn d0(&self) -> usize {
        self.code_word_vars + self.log_inv_rate
    }

    #[inline]
    pub const fn data_words(&self) -> usize {
        1usize << self.word_vars
    }

    #[inline]
    pub const fn off_blind(&self) -> usize {
        self.data_words()
    }

    #[inline]
    pub const fn off_t(&self) -> usize {
        self.data_words() + self.blind_words
    }

    #[inline]
    pub const fn off_r(&self) -> usize {
        self.off_t() + 320
    }

    #[inline]
    pub const fn off_b(&self) -> usize {
        self.off_r() + 5
    }

    #[inline]
    pub const fn off_p(&self) -> usize {
        self.off_b() + 5
    }

    #[inline]
    pub const fn off_masks(&self) -> usize {
        self.off_p() + 5
    }

    #[inline]
    pub const fn pad_range(&self) -> Range<usize> {
        pad_subcube_range(self.code_word_vars, self.pad_vars)
    }

    #[inline]
    pub const fn total_folds(&self) -> usize {
        self.code_word_vars - self.final_vars
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zkbasefold-trace/v1".to_vec();
        out.push(self.profile.id());
        for x in [
            self.bit_vars,
            self.blind_words,
            self.num_masks,
            self.code_word_vars,
            self.pad_vars,
            self.log_inv_rate,
            self.final_vars,
            self.queries,
            self.pow_bits as usize,
            self.digest_bytes,
            self.salt_bytes,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.coset_shift.to_bytes());
        out.extend_from_slice(&(self.fold_schedule.len() as u64).to_le_bytes());
        for &k in &self.fold_schedule {
            out.push(k as u8);
        }
        out
    }

    pub fn estimated_proof_bytes(&self) -> f64 {
        estimated_proof_bytes_core(
            self.code_word_vars,
            self.log_inv_rate,
            &self.fold_schedule,
            self.final_vars,
            self.queries,
            self.digest_bytes,
            self.salt_bytes,
        )
    }
}

// ================================================================================================
// Disjoint Affine Coset Additive NTT (`beta + U^(0)`) over `GF2_64` and `BinExt`
// ================================================================================================

/// Precomputed normalized twiddle bases and affine shifts for the coset `shift + span(1, ..., X^(d-1))`.
#[derive(Clone, Debug)]
pub struct CosetDomain {
    d: usize,
    shift: GF2_64,
    tw: Vec<Vec<GF2_64>>,
    sh: Vec<GF2_64>,
}

impl CosetDomain {
    /// Construct a coset domain `shift + span(1, X, ..., X^(d-1))` for `max_steps` folding steps.
    pub fn new(d: usize, max_steps: usize, shift: GF2_64) -> Self {
        assert!(d < 64 && max_steps <= d);
        let mut basis: Vec<GF2_64> = (0..d).map(|i| GF2_64::new(1u64 << i)).collect();
        let mut cur_shift = shift;
        let mut tw = Vec::with_capacity(max_steps);
        let mut sh = Vec::with_capacity(max_steps);
        for _ in 0..max_steps {
            let g0_inv = basis[0].inverse();
            let t: Vec<GF2_64> = basis[1..].iter().map(|&b| b * g0_inv).collect();
            let s = cur_shift * g0_inv;
            basis = t.iter().map(|&w| w.square() ^ w).collect();
            cur_shift = s.square() ^ s;
            tw.push(t);
            sh.push(s);
        }
        Self { d, shift, tw, sh }
    }

    /// Canonical disjoint affine coset `X^d + U^(0)` (`shift = GF2_64(1 << d)`), disjoint from
    /// every subspace `U_j` (`j <= d`).
    pub fn disjoint(d: usize, max_steps: usize) -> Self {
        assert!(d < 64);
        Self::new(d, max_steps, GF2_64::new(1u64 << d))
    }

    /// Unshifted linear subspace `U^(0)` (`shift = 0`, containing `0`). Exposed for regression tests.
    pub fn unshifted(d: usize, max_steps: usize) -> Self {
        Self::new(d, max_steps, GF2_64::ZERO)
    }

    #[inline]
    pub const fn dim(&self) -> usize {
        self.d
    }

    #[inline]
    pub const fn shift(&self) -> GF2_64 {
        self.shift
    }

    /// Domain point at index `i < 2^d`: `shift ^ GF2_64(i)`.
    #[inline]
    pub const fn point(&self, i: usize) -> GF2_64 {
        GF2_64(self.shift.0 ^ (i as u64))
    }

    /// Normalized coset twiddle `W_hat_step(point(2*j))` at folding step `step`.
    #[inline(always)]
    pub fn twiddle(&self, step: usize, mut j: usize) -> GF2_64 {
        let mut acc = self.sh[step];
        let t = &self.tw[step];
        while j != 0 {
            acc ^= t[j.trailing_zeros() as usize];
            j &= j - 1;
        }
        acc
    }

    /// Four 256-entry byte lookup tables for `twiddle(step, j)` with `sh[step]` folded into `lut[0]`.
    pub fn byte_luts(&self, step: usize) -> [[GF2_64; 256]; 4] {
        let t = &self.tw[step];
        let mut lut = [[GF2_64::ZERO; 256]; 4];
        for b in 0..4 {
            for m in 1usize..256 {
                let bit = m.trailing_zeros() as usize;
                let idx = 8 * b + bit;
                lut[b][m] = lut[b][m & (m - 1)] ^ if idx < t.len() { t[idx] } else { GF2_64::ZERO };
            }
        }
        let s = self.sh[step];
        for slot in &mut lut[0] {
            *slot ^= s;
        }
        lut
    }
}

/// Evaluate `2^m` LCH novel-basis coefficients over `GF2_64` on `dom` starting at `start_step`:
/// the transparent opening's cache-blocked encoder ([`crate::pcs::additive_fft_luts`]) with the
/// coset's layer tables ([`CosetDomain::byte_luts`], the shift folded in).
pub fn coset_additive_fft_gf64_at(
    coeffs: &[GF2_64],
    d: usize,
    dom: &CosetDomain,
    start_step: usize,
) -> Vec<GF2_64> {
    coset_encode_rev(&crate::pcs::bit_reversed(coeffs), d, dom, start_step)
}

/// [`coset_additive_fft_gf64_at`] of coefficients given in bit-reversed order.
fn coset_encode_rev(coeffs_rev: &[GF2_64], d: usize, dom: &CosetDomain, start_step: usize) -> Vec<GF2_64> {
    let m = coeffs_rev.len().trailing_zeros() as usize;
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| dom.byte_luts(start_step + s)).collect();
    crate::pcs::additive_fft_luts(coeffs_rev, d, &luts, 0)
}

/// The layers of an encoding onto `2^d` points that run in place in memory rather than in cache
/// blocks of `2^14` words: the top `d - 14`. The opening needs `Enc(omega)` only at the opened
/// fibers, and those layers are where the symbols it needs are few.
const fn pruned_layers(d: usize, m: usize) -> usize {
    let top = d.saturating_sub(14);
    if top < m { top } else { m }
}

/// Limb `limb` of `Enc(v)` at the fibers `fibers` (each `w0` consecutive symbols, in order): every
/// layer but the top [`pruned_layers`] on the whole codeword, then the top layers only at the
/// symbols the fibers depend on (a symbol of layer `s`'s output is a butterfly of two of its input).
fn coset_limb_fibers_of_message(v: &[BinExt], limb: usize, d: usize, dom: &CosetDomain, fibers: &[usize], w0: usize) -> Vec<GF2_64> {
    let mut c: Vec<GF2_64> = par::map_range(v.len(), 1 << 14, |i| v[i].0[limb]);
    let mut rev = crate::pcs::bit_reversed(&c);
    zeroize_slice(&mut c, GF2_64::ZERO);
    mobius_gf64(&mut rev);
    let m = rev.len().trailing_zeros() as usize;
    let top = pruned_layers(d, m);
    let luts: Vec<[[GF2_64; 256]; 4]> = (0..m).map(|s| dom.byte_luts(s)).collect();
    let mut partial = crate::pcs::additive_fft_luts(&rev, d, &luts, top);
    zeroize_slice(&mut rev, GF2_64::ZERO);
    // `need[s]`: the positions of layer `s`'s output the fibers depend on (`need[top]` in `partial`).
    let mut need: Vec<Vec<usize>> = vec![fibers.iter().flat_map(|&q| q * w0..(q + 1) * w0).collect()];
    need[0].sort_unstable();
    need[0].dedup();
    let inputs = |s: usize, o: usize| {
        let hb = d - s - 1;
        let p = o >> 1;
        let base = (p >> hb) << (hb + 1);
        let j = p & ((1 << hb) - 1);
        (base + j, base + (1 << hb) + j, j)
    };
    for s in 0..top {
        let mut next: Vec<usize> = need[s].iter().flat_map(|&o| {
            let (lo, hi, _) = inputs(s, o);
            [lo, hi]
        }).collect();
        next.sort_unstable();
        next.dedup();
        need.push(next);
    }
    let mut vals: Vec<GF2_64> = need[top].iter().map(|&p| partial[p]).collect();
    zeroize_slice(&mut partial, GF2_64::ZERO);
    for s in (0..top).rev() {
        let lut = &luts[s];
        let at = |p: usize| vals[need[s + 1].binary_search(&p).expect("a needed input")];
        let out: Vec<GF2_64> = need[s]
            .iter()
            .map(|&o| {
                let (lo, hi, j) = inputs(s, o);
                let jb = (j as u32).to_le_bytes();
                let tw = lut[0][jb[0] as usize] ^ lut[1][jb[1] as usize] ^ lut[2][jb[2] as usize] ^ lut[3][jb[3] as usize];
                let (u, w) = (at(lo), at(hi));
                let even = u ^ (tw * w);
                if o & 1 == 0 { even } else { even ^ w }
            })
            .collect();
        zeroize_slice(&mut vals, GF2_64::ZERO);
        vals = out;
    }
    let out = fibers.iter().flat_map(|&q| (q * w0..(q + 1) * w0).map(|o| vals[need[0].binary_search(&o).expect("an opened symbol")])).collect();
    zeroize_slice(&mut vals, GF2_64::ZERO);
    out
}

/// Evaluate `2^m` LCH novel-basis coefficients over `GF2_64` on the coset domain `dom` at step 0.
pub fn coset_additive_fft_gf64(coeffs: &[GF2_64], d: usize, dom: &CosetDomain) -> Vec<GF2_64> {
    coset_additive_fft_gf64_at(coeffs, d, dom, 0)
}

/// Evaluate `2^m` LCH novel-basis coefficients over `BinExt` on `dom` starting at `start_step`
/// by dispatching all 5 `GF2_64` limbs through the SIMD `additive_fft_chunk` kernel.
pub fn coset_additive_fft_ext(
    coeffs: &[BinExt],
    d: usize,
    dom: &CosetDomain,
    start_step: usize,
) -> Vec<BinExt> {
    let n = 1usize << d;
    // One limb at a time, written straight into the output: the transient is one limb's
    // ping-pong buffers, not five limb codes beside the output.
    let mut out = vec![BinExt::ZERO; n];
    for limb in 0..5 {
        let code = coset_limb_code(coeffs, limb, d, dom, start_step);
        par::for_each_chunk_mut(&mut out, 1 << 13, |off, part| {
            for (slot, &x) in part.iter_mut().zip(&code[off..]) {
                slot.0[limb] = x;
            }
        });
    }
    out
}

/// Limb `limb` of `Enc(v)` for a message `v` in hypercube form: the Möbius transform and the
/// encoding both act limb by limb, so this is the encoding of the limb's coefficients.
fn coset_limb_code_of_message(v: &[BinExt], limb: usize, d: usize, dom: &CosetDomain) -> Vec<GF2_64> {
    let mut c: Vec<GF2_64> = par::map_range(v.len(), 1 << 14, |i| v[i].0[limb]);
    let code = coset_code_of_message_gf64(&mut c, d, dom);
    zeroize_slice(&mut c, GF2_64::ZERO);
    code
}

/// `Enc(v)` for a `GF2_64` message `v` in hypercube form; `v` is left holding secret-derived
/// words for the caller to zeroize. The Möbius transform acts on every index bit alike, so it
/// commutes with reversing the bits, and the encoder then reads its coefficients in order.
fn coset_code_of_message_gf64(v: &mut [GF2_64], d: usize, dom: &CosetDomain) -> Vec<GF2_64> {
    let mut rev = crate::pcs::bit_reversed(v);
    mobius_gf64(&mut rev);
    let code = coset_encode_rev(&rev, d, dom, 0);
    zeroize_slice(&mut rev, GF2_64::ZERO);
    code
}

/// Limb `limb` of [`coset_additive_fft_ext`] (the encoding is `GF2_64`-linear, so it acts limb
/// by limb).
fn coset_limb_code(coeffs: &[BinExt], limb: usize, d: usize, dom: &CosetDomain, start_step: usize) -> Vec<GF2_64> {
    let limb_in: Vec<GF2_64> = coeffs.iter().map(|c| c.0[limb]).collect();
    coset_additive_fft_gf64_at(&limb_in, d, dom, start_step)
}

/// Fold a `BinExt` coset codeword by one BaseFold round at `step` with challenge `r`.
fn coset_fold_code_ext(code: &[BinExt], step: usize, r: BinExt, dom: &CosetDomain) -> Vec<BinExt> {
    let lut = dom.byte_luts(step);
    let mut out = vec![BinExt::ZERO; code.len() / 2];
    par::for_each_chunk_mut(&mut out, 1 << 12, |off, chunk| {
        coset_fold_ext_slice(&code[2 * off..2 * (off + chunk.len())], r, &lut, off, chunk);
    });
    out
}

/// Fold one opened `BinExt` fiber of width `2^k` at fiber index `q` starting from `step0`.
fn coset_fold_fiber(
    mut cur: Vec<BinExt>,
    q: usize,
    step0: usize,
    challenges: &[BinExt],
    dom: &CosetDomain,
) -> BinExt {
    let k = cur.len().trailing_zeros() as usize;
    for local in 0..k {
        let base_j = q << (k - 1 - local);
        let r = challenges[step0 + local];
        cur = (0..cur.len() / 2)
            .map(|u| {
                let (lo, hi) = (cur[2 * u], cur[2 * u + 1]);
                let tw = dom.twiddle(step0 + local, base_j + u);
                lo ^ ((BinExt::from_gf64(tw) ^ r) * (lo ^ hi))
            })
            .collect();
    }
    cur[0]
}

// ================================================================================================
// Variable-BinDigest (32B / 50B) TurboSHAKE256 Octopus Merkle Tree
// ================================================================================================

/// Fixed-width Merkle digest (`32 B` for `Everyday80`, `48 B` for `Standard128`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZkDigest {
    D32(Digest32),
    D48(BinDigest),
}

impl ZkDigest {
    /// Absorb the digest as what it is (`Standard128` a binary-system digest, `Everyday80` 32
    /// bytes).
    #[inline]
    pub fn absorb_into(&self, t: &mut BinTranscript, label: &[u8]) {
        match self {
            Self::D32(d) => t.absorb_digest32(label, d),
            Self::D48(d) => t.absorb_digest(label, d),
        }
    }

    #[inline]
    pub fn as_bytes(&self) -> &[u8] {
        match self {
            Self::D32(d) => d,
            Self::D48(d) => d,
        }
    }

    #[inline]
    pub const fn profile(&self) -> BinZkProfile {
        match self {
            Self::D32(_) => BinZkProfile::Everyday80,
            Self::D48(_) => BinZkProfile::Standard128,
        }
    }

    #[inline]
    pub fn from_slice(profile: BinZkProfile, bytes: &[u8]) -> Option<Self> {
        match profile {
            BinZkProfile::Everyday80 => Some(Self::D32(bytes.try_into().ok()?)),
            BinZkProfile::Standard128 => Some(Self::D48(bytes.try_into().ok()?)),
        }
    }
}

#[inline]
fn hash_stage0_leaf(
    profile: BinZkProfile,
    leaf_idx: u64,
    fiber_m: &[GF2_64],
    fiber_omega: &[BinExt],
    salt: &[u8],
) -> ZkDigest {
    let mut sponge = Sponge::new(12);
    for v in fiber_m {
        sponge.absorb(&v.to_bytes());
    }
    for v in fiber_omega {
        sponge.absorb(&v.to_bytes());
    }
    sponge.absorb(salt);
    match profile {
        BinZkProfile::Everyday80 => {
            let mut out = [0u8; DIGEST32_BYTES];
            sponge.finalize_into(DOMAIN_LEAF, &mut out);
            ZkDigest::D32(out)
        }
        BinZkProfile::Standard128 => {
            sponge.absorb_u64(crate::merkle::bin_leaf_addr(0, leaf_idx));
            let mut out = [0u8; BIN_DIGEST_BYTES];
            sponge.finalize_into(DOMAIN_LEAF, &mut out);
            ZkDigest::D48(out)
        }
    }
}

#[inline]
fn hash_inner_leaf(profile: BinZkProfile, tree: u64, leaf_idx: u64, fiber: &[BinExt]) -> ZkDigest {
    let mut sponge = Sponge::new(12);
    for v in fiber {
        sponge.absorb(&v.to_bytes());
    }
    match profile {
        BinZkProfile::Everyday80 => {
            let mut out = [0u8; DIGEST32_BYTES];
            sponge.finalize_into(DOMAIN_LEAF, &mut out);
            ZkDigest::D32(out)
        }
        BinZkProfile::Standard128 => {
            sponge.absorb_u64(crate::merkle::bin_leaf_addr(tree, leaf_idx));
            let mut out = [0u8; BIN_DIGEST_BYTES];
            sponge.finalize_into(DOMAIN_LEAF, &mut out);
            ZkDigest::D48(out)
        }
    }
}

/// The stage-0 mask codeword `Enc(omega)`, held interleaved (`BinExt` symbols) or limb by limb
/// (five `GF2_64` codewords, as the commit computes them); the leaves hash the same words either way.
#[derive(Clone, Copy)]
enum OmegaCode<'a> {
    Interleaved(&'a [BinExt]),
    Limbs(&'a [Vec<GF2_64>; 5]),
}

impl OmegaCode<'_> {
    #[inline(always)]
    fn word(&self, i: usize, limb: usize) -> u64 {
        match self {
            Self::Interleaved(c) => c[i].0[limb].0,
            Self::Limbs(c) => c[limb][i].0,
        }
    }

    fn len(&self) -> usize {
        match self {
            Self::Interleaved(c) => c.len(),
            Self::Limbs(c) => c[0].len(),
        }
    }
}

/// Stage-0 leaves `base .. base + states.len()` (fibers of `w0` symbols of `Enc(P_M)` and `Enc(omega)`,
/// then the salt, and for `Standard128` the trailing leaf-address word), absorbed side by side.
#[inline]
fn hash_stage0_chunk_states(
    profile: BinZkProfile,
    code_m: &[GF2_64],
    code_omega: OmegaCode<'_>,
    base: usize,
    salts: &[u8],
    w0: usize,
    salt_len: usize,
    states: &mut [State],
) {
    const RATE_LANES: usize = 17;
    let take = states.len();
    debug_assert!(salt_len.is_multiple_of(8));
    let salt_words = salt_len / 8;
    for st in states.iter_mut() {
        *st = [0u64; 25];
    }
    let mut pos = 0usize;
    for u in 0..w0 {
        for k in 0..take {
            states[k][pos] ^= code_m[k * w0 + u].0;
        }
        pos += 1;
        if pos == RATE_LANES {
            keccak_p12_batch(states);
            pos = 0;
        }
    }
    for u in 0..w0 {
        for limb in 0..5 {
            for k in 0..take {
                states[k][pos] ^= code_omega.word((base + k) * w0 + u, limb);
            }
            pos += 1;
            if pos == RATE_LANES {
                keccak_p12_batch(states);
                pos = 0;
            }
        }
    }
    for s_idx in 0..salt_words {
        for k in 0..take {
            let off = k * salt_len + 8 * s_idx;
            states[k][pos] ^= u64::from_le_bytes(salts[off..off + 8].try_into().unwrap());
        }
        pos += 1;
        if pos == RATE_LANES {
            keccak_p12_batch(states);
            pos = 0;
        }
    }
    if profile == BinZkProfile::Standard128 {
        for k in 0..take {
            states[k][pos] ^= crate::merkle::bin_leaf_addr(0, (base + k) as u64);
        }
        pos += 1;
        if pos == RATE_LANES {
            keccak_p12_batch(states);
            pos = 0;
        }
    }
    for st in states.iter_mut() {
        st[pos] ^= DOMAIN_LEAF as u64;
        st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
    }
    keccak_p12_batch(states);
}

#[inline]
fn hash_inner_chunk_states(
    profile: BinZkProfile,
    tree: u64,
    base: usize,
    code: &[BinExt],
    width: usize,
    states: &mut [State],
) {
    const RATE_LANES: usize = 17;
    let take = states.len();
    for st in states.iter_mut() {
        *st = [0u64; 25];
    }
    let mut pos = 0usize;
    for u in 0..width {
        for limb in 0..5 {
            for k in 0..take {
                states[k][pos] ^= code[k * width + u].0[limb].0;
            }
            pos += 1;
            if pos == RATE_LANES {
                keccak_p12_batch(states);
                pos = 0;
            }
        }
    }
    if profile == BinZkProfile::Standard128 {
        for k in 0..take {
            states[k][pos] ^= crate::merkle::bin_leaf_addr(tree, (base + k) as u64);
        }
        pos += 1;
        if pos == RATE_LANES {
            keccak_p12_batch(states);
            pos = 0;
        }
    }
    for st in states.iter_mut() {
        st[pos] ^= DOMAIN_LEAF as u64;
        st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
    }
    keccak_p12_batch(states);
}

#[inline(always)]
fn store_state_d32(s: &State, out: &mut Digest32) {
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
}


enum ZkMerkleTree {
    M32(MerkleTree32),
    M48(BinMerkleTree),
}

impl ZkMerkleTree {
    fn from_leaves(profile: BinZkProfile, tree: u64, count: usize, leaf: impl Fn(usize) -> ZkDigest + Sync) -> Self {
        match profile {
            BinZkProfile::Everyday80 => {
                let digests: Vec<Digest32> = par::map_range(count, 256, |i| match leaf(i) {
                    ZkDigest::D32(d) => d,
                    ZkDigest::D48(_) => unreachable!(),
                });
                Self::M32(MerkleTree32::from_digests(digests))
            }
            BinZkProfile::Standard128 => {
                let digests: Vec<BinDigest> = par::map_range(count, 256, |i| match leaf(i) {
                    ZkDigest::D48(d) => d,
                    ZkDigest::D32(_) => unreachable!(),
                });
                Self::M48(BinMerkleTree::new(tree, digests))
            }
        }
    }

    /// Hash stage-0 interleaved `(code_m, code_omega, salts)` fibers 8-wide via SIMD
    /// `keccak_p12_batch` directly into the Merkle heap buffer.
    fn from_stage0_leaves(
        profile: BinZkProfile,
        code_m: &[GF2_64],
        code_omega: OmegaCode<'_>,
        salts: &[u8],
        w0: usize,
        salt_len: usize,
    ) -> Self {
        const BATCH: usize = 8;
        let count = code_m.len() / w0;
        assert!(count.is_power_of_two() && count >= 1);
        debug_assert_eq!(code_omega.len(), count * w0);
        debug_assert_eq!(salts.len(), count * salt_len);
        match profile {
            BinZkProfile::Everyday80 => {
                let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * count];
                par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; BATCH];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = BATCH.min(chunk.len() - i);
                        let base = off + i;
                        hash_stage0_chunk_states(
                            profile,
                            &code_m[base * w0..(base + take) * w0],
                            code_omega,
                            base,
                            &salts[base * salt_len..(base + take) * salt_len],
                            w0,
                            salt_len,
                            &mut states[..take],
                        );
                        for k in 0..take {
                            store_state_d32(&states[k], &mut chunk[i + k]);
                        }
                        i += take;
                    }
                });
                Self::M32(MerkleTree32::from_heap_nodes(nodes))
            }
            BinZkProfile::Standard128 => {
                let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
                par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; BATCH];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = BATCH.min(chunk.len() - i);
                        let base = off + i;
                        hash_stage0_chunk_states(
                            profile,
                            &code_m[base * w0..(base + take) * w0],
                            code_omega,
                            base,
                            &salts[base * salt_len..(base + take) * salt_len],
                            w0,
                            salt_len,
                            &mut states[..take],
                        );
                        for k in 0..take {
                            crate::merkle::squeeze_bin_digest(&states[k], &mut chunk[i + k]);
                        }
                        i += take;
                    }
                });
                Self::M48(BinMerkleTree::from_heap_nodes(0, nodes))
            }
        }
    }

    /// Hash inner-stage `BinExt` fibers 8-wide via SIMD `keccak_p12_batch` directly into the heap buffer.
    fn from_inner_leaves(profile: BinZkProfile, tree: u64, code: &[BinExt], width: usize) -> Self {
        const BATCH: usize = 8;
        let count = code.len() / width;
        assert!(count.is_power_of_two() && count >= 1);
        match profile {
            BinZkProfile::Everyday80 => {
                let mut nodes = vec![[0u8; DIGEST32_BYTES]; 2 * count];
                par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; BATCH];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = BATCH.min(chunk.len() - i);
                        let base = off + i;
                        hash_inner_chunk_states(
                            profile,
                            tree,
                            base,
                            &code[base * width..(base + take) * width],
                            width,
                            &mut states[..take],
                        );
                        for k in 0..take {
                            store_state_d32(&states[k], &mut chunk[i + k]);
                        }
                        i += take;
                    }
                });
                Self::M32(MerkleTree32::from_heap_nodes(nodes))
            }
            BinZkProfile::Standard128 => {
                let mut nodes = vec![[0u8; BIN_DIGEST_BYTES]; 2 * count];
                par::for_each_chunk_mut(&mut nodes[count..], 256, |off, chunk| {
                    let mut states = [[0u64; 25]; BATCH];
                    let mut i = 0usize;
                    while i < chunk.len() {
                        let take = BATCH.min(chunk.len() - i);
                        let base = off + i;
                        hash_inner_chunk_states(
                            profile,
                            tree,
                            base,
                            &code[base * width..(base + take) * width],
                            width,
                            &mut states[..take],
                        );
                        for k in 0..take {
                            crate::merkle::squeeze_bin_digest(&states[k], &mut chunk[i + k]);
                        }
                        i += take;
                    }
                });
                Self::M48(BinMerkleTree::from_heap_nodes(tree, nodes))
            }
        }
    }

    fn root(&self) -> ZkDigest {
        match self {
            Self::M32(t) => ZkDigest::D32(t.root()),
            Self::M48(t) => ZkDigest::D48(t.root()),
        }
    }

    fn open(&self, indices: &[usize]) -> Vec<u8> {
        match self {
            Self::M32(t) => t.open(indices),
            Self::M48(t) => {
                let sibs = t.open(indices);
                let mut out = Vec::with_capacity(sibs.len() * BIN_DIGEST_BYTES);
                for d in sibs {
                    out.extend_from_slice(&d);
                }
                out
            }
        }
    }
}

fn verify_merkle_opening(
    tree: u64,
    expected_root: ZkDigest,
    height: usize,
    leaves: &[(usize, ZkDigest)],
    siblings: &[u8],
) -> bool {
    match expected_root {
        ZkDigest::D32(root) => {
            let mut l32 = Vec::with_capacity(leaves.len());
            for &(idx, d) in leaves {
                let ZkDigest::D32(d32) = d else { return false };
                l32.push((idx, d32));
            }
            root_from_opening32(height, &l32, siblings) == Some(root)
        }
        ZkDigest::D48(root) => {
            if !siblings.len().is_multiple_of(BIN_DIGEST_BYTES) {
                return false;
            }
            let mut l48 = Vec::with_capacity(leaves.len());
            for &(idx, d) in leaves {
                let ZkDigest::D48(d48) = d else { return false };
                l48.push((idx, d48));
            }
            let sibs: Vec<BinDigest> = siblings
                .chunks_exact(BIN_DIGEST_BYTES)
                .map(|c| c.try_into().unwrap())
                .collect();
            bin_root_from_opening(tree, height, &l48, &sibs) == Some(root)
        }
    }
}

// ================================================================================================
// General `F_2`-Linear Frobenius Evaluator (`O(m)` Verifier Weight Folding)
// ================================================================================================

struct PrimalFrobTables {
    /// `x_frob[a][u] = (X^u)^(2^a)` in `GF(2^64)` (`0 <= a, u < 64`).
    x_frob: [[GF2_64; 64]; 64],
    /// `y_frob[b][v] = (Y^v)^(2^b)` as 5-bit masks in `F_2[Y]/(Y^5 + Y^2 + 1)` (`0 <= b, v < 5`).
    y_frob: [[u8; 5]; 5],
    /// `crt_idx[a][b]` = unique `i in 0..320` with `i % 64 == a` and `i % 5 == b`.
    crt_idx: [[usize; 5]; 64],
}

fn primal_frob_tables() -> &'static PrimalFrobTables {
    static TAB: OnceLock<PrimalFrobTables> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut x_frob = [[GF2_64::ZERO; 64]; 64];
        for u in 0..64 {
            x_frob[0][u] = GF2_64::new(1u64 << u);
        }
        for a in 1..64 {
            for u in 0..64 {
                x_frob[a][u] = x_frob[a - 1][u].square();
            }
        }
        let sq_f32 = |m: u8| -> u8 {
            let mut out = 0u8;
            for bit in 0..5 {
                if (m >> bit) & 1 == 1 {
                    out ^= match 2 * bit {
                        0 => 0b00001,
                        2 => 0b00100,
                        4 => 0b10000,
                        6 => 0b01010,
                        8 => 0b01101,
                        _ => unreachable!(),
                    };
                }
            }
            out
        };
        let mut y_frob = [[0u8; 5]; 5];
        for v in 0..5 {
            y_frob[0][v] = 1u8 << v;
        }
        for b in 1..5 {
            for v in 0..5 {
                y_frob[b][v] = sq_f32(y_frob[b - 1][v]);
            }
        }
        let mut crt_idx = [[0usize; 5]; 64];
        for i in 0..320 {
            crt_idx[i % 64][i % 5] = i;
        }
        PrimalFrobTables { x_frob, y_frob, crt_idx }
    })
}

/// Multiply `x` in `BinExt` by a `F_2[Y]/(Y^5 + Y^2 + 1)` polynomial given by a 5-bit mask.
#[inline(always)]
fn mul_y_mask(x: BinExt, mask: u8) -> BinExt {
    let mut acc = BinExt::ZERO;
    let mut cur = x;
    for d in 0..5 {
        if (mask >> d) & 1 == 1 {
            acc ^= cur;
        }
        if d < 4 {
            cur = cur.mul_y();
        }
    }
    acc
}

/// Linearized-polynomial representation `psi(w) = sum_{i=0}^{319} c[i] * w^(2^i)` for any
/// `F_2`-linear map `psi : BinExt -> BinExt` defined by its images `img[k] = psi(gamma_k)`.
struct FrobLinearCoeffs([BinExt; 320]);

impl FrobLinearCoeffs {
    fn from_basis_images(img: &[BinExt; 320]) -> Self {
        let dual_x = dual_x_frob_tables();
        let dual_y = dual_y_frob_tables();
        let mut s_tab = [[BinExt::ZERO; 64]; 5];
        for v in 0..5 {
            let slice = &img[64 * v..64 * (v + 1)];
            for a in 0..64 {
                s_tab[v][a] = dot_gf64(slice, &dual_x[a]);
            }
        }
        let mut coeffs = [BinExt::ZERO; 320];
        for i in 0..320 {
            let a = i % 64;
            let b = i % 5;
            let mut acc = BinExt::ZERO;
            for v in 0..5 {
                let mask = dual_y[b][v];
                if mask != 0 {
                    acc ^= mul_y_mask(s_tab[v][a], mask);
                }
            }
            coeffs[i] = acc;
        }
        Self(coeffs)
    }

    /// Convert `w -> sum_{i=0}^{319} d[i] * w^(2^i)` into a fast 40-byte `PhiLut`.
    fn coeffs_to_lut(d: &[BinExt; 320]) -> PhiLut {
        let tab = primal_frob_tables();
        let mut t_va = [[BinExt::ZERO; 64]; 5];
        for v in 0..5 {
            for a in 0..64 {
                let mut acc = BinExt::ZERO;
                for b in 0..5 {
                    let mask = tab.y_frob[b][v];
                    if mask != 0 {
                        acc ^= mul_y_mask(d[tab.crt_idx[a][b]], mask);
                    }
                }
                t_va[v][a] = acc;
            }
        }
        let mut basis_img = [BinExt::ZERO; 320];
        for v in 0..5 {
            let off = 64 * v;
            for u in 0..64 {
                let mut acc = BinExt::ZERO;
                for a in 0..64 {
                    acc ^= t_va[v][a].mul_gf64(tab.x_frob[a][u]);
                }
                basis_img[off + u] = acc;
            }
        }
        PhiLut::new(&basis_img)
    }

    /// Accumulate the folded weight `sum_{y_lo} eq(r, y_lo) * psi(eq(z_hi, (y_lo, b)))` into
    /// `dst` (length `2^final_vars`, where `data` lives at `[0 .. 2^word_vars)`).
    fn accumulate_folded(&self, r: &[BinExt], z_hi: &[BinExt], dst: &mut [BinExt]) {
        let total_folds = r.len();
        let k = z_hi.len();
        let fold_k = total_folds.min(k);
        let one_plus_r: Vec<BinExt> = r[..fold_k].iter().map(|&ri| BinExt::ONE ^ ri).collect();
        let mut z_cur: Vec<BinExt> = z_hi[..fold_k].to_vec();

        if k <= total_folds {
            let high_scale = eq_at_index(&r[k..total_folds], 0);
            if high_scale == BinExt::ZERO {
                return;
            }
            let mut prods = [BinExt::ZERO; 320];
            for slot in &mut prods {
                let mut p = high_scale;
                for (&or, &zc) in one_plus_r.iter().zip(&z_cur) {
                    p *= or ^ zc;
                }
                *slot = p;
                for zc in &mut z_cur {
                    *zc = zc.square();
                }
            }
            dst[0] ^= dot(&self.0, &prods);
        } else {
            let mut d = [BinExt::ZERO; 320];
            for (slot, &ci) in d.iter_mut().zip(&self.0) {
                let mut p = ci;
                for (&or, &zc) in one_plus_r.iter().zip(&z_cur) {
                    p *= or ^ zc;
                }
                *slot = p;
                for zc in &mut z_cur {
                    *zc = zc.square();
                }
            }
            let lut = Self::coeffs_to_lut(&d);
            let eq_tail = eq_table(&z_hi[total_folds..]);
            for (slot, &e) in dst[..eq_tail.len()].iter_mut().zip(&eq_tail) {
                *slot ^= lut.apply(e);
            }
        }
    }
}

/// Build the 320 basis images `K[m] = sum_{k=0}^{319} gamma_scaled[k] * Q_k(gamma_m)` for one
/// bit-table evaluation claim (`eq_lo_scaled[u] = claim_weight * eq(z_lo, u)`).
fn build_psi_images(eq_lo_scaled: &[BinExt], gamma_scaled: &[BinExt; 320]) -> [BinExt; 320] {
    debug_assert_eq!(eq_lo_scaled.len(), 64);
    let alpha = dual_basis();
    let phi_gamma = PhiLut::new(gamma_scaled);
    par::fold_range(
        64,
        4,
        || [BinExt::ZERO; 320],
        |mut acc, u| {
            let eu = eq_lo_scaled[u];
            if eu == BinExt::ZERO {
                return acc;
            }
            let au = alpha[u];
            let mut inputs = [BinExt::ZERO; 320];
            let mut base_y = eu;
            for d in 0..5 {
                let mut cur = base_y;
                let off = 64 * d;
                for b in 0..64 {
                    inputs[off + b] = cur;
                    cur = cur.mul_x();
                }
                base_y = base_y.mul_y();
            }
            let mut mapped = [BinExt::ZERO; 320];
            phi_gamma.apply_xor_slice(&inputs, &mut mapped);
            for m in 0..320 {
                acc[m] ^= mapped[m].mul_gf64(au);
            }
            acc
        },
        |mut a, b| {
            for m in 0..320 {
                a[m] ^= b[m];
            }
            a
        },
    )
}

/// Branchless constant-time in-place 64x64 bit-matrix transpose:
/// output `a[b]` has bit `v` equal to input bit `b` of `a[v]`.
#[inline]
fn transpose_64x64_bits(a: &mut [u64; 64]) {
    let mut m: u64 = 0x0000_0000_FFFF_FFFF;
    let mut j: usize = 32;
    while j != 0 {
        let mut k = 0usize;
        while k < 64 {
            for i in k..k + j {
                let t = ((a[i] >> j) ^ a[i + j]) & m;
                a[i + j] ^= t;
                a[i] ^= t << j;
            }
            k += j << 1;
        }
        j >>= 1;
        m ^= m << j;
    }
}

/// Constant-time trace-sum accumulation
/// `S[k] ^= sum_{u=0..63} alpha[u] * sum_{v=0..63} bit_k(eq_lo_scaled[u] * lanes[v]) * X^v`.
///
/// Runs branchlessly over fixed 64-entry / 5-limb / 64-bit / 320-column bounds using
/// vectorized multiplication and constant-time SWAR 64x64 bit-matrix transposition.
fn accumulate_trace_sums(
    dst: &mut [GF2_64; 320],
    eq_lo_scaled: &[BinExt],
    lane_vals: &[BinExt; 64],
) {
    let alpha = dual_basis();
    let part = par::fold_range(
        64,
        4,
        || [GF2_64::ZERO; 320],
        |mut acc, u| {
            // `eu` depends solely on public claim coordinates and public batching challenges.
            let eu = eq_lo_scaled[u];
            if eu == BinExt::ZERO {
                return acc;
            }
            let au = alpha[u];
            let mut prods = [BinExt::ZERO; 64];
            scale_slice(eu, lane_vals, &mut prods);
            for limb in 0..5 {
                let mut mat: [u64; 64] = core::array::from_fn(|v| prods[v].0[limb].0);
                transpose_64x64_bits(&mut mat);
                let base = 64 * limb;
                for b in 0..64 {
                    acc[base + b] ^= au * GF2_64(mat[b]);
                }
            }
            acc
        },
        |mut a, b| {
            for k in 0..320 {
                a[k] ^= b[k];
            }
            a
        },
    );
    for k in 0..320 {
        dst[k] ^= part[k];
    }
}

/// Constant-time accumulation of the sparse `b = 1` blinding prefix into the 64 lane values.
fn accumulate_blind_lanes_ct(
    dst: &mut [BinExt; 64],
    blind_words: &[u64],
    z_hi: &[BinExt],
    scale_blind: BinExt,
) {
    if blind_words.is_empty() || scale_blind == BinExt::ZERO {
        return;
    }
    let eq_hi = StreamingEq::new(z_hi);
    for (y, &w) in blind_words.iter().enumerate() {
        let wy = scale_blind * eq_hi.eval_at(y);
        for u in 0..64 {
            let m = 0u64.wrapping_sub((w >> u) & 1);
            for limb in 0..5 {
                dst[u].0[limb].0 ^= wy.0[limb].0 & m;
            }
        }
    }
}

/// Emit `[weight, weight*Y, weight*Y^2, weight*Y^3, weight*Y^4]` into `dst[..5]` via XOR.
#[inline(always)]
fn accumulate_ext_limbs(dst: &mut [BinExt], mut weight: BinExt) {
    for slot in dst.iter_mut().take(5) {
        *slot ^= weight;
        weight = weight.mul_y();
    }
}

/// Build the dense BaseFold weight vector `W_total` (length `2^code_word_vars`, vanishing on `P_r`)
/// and combined linear target `s_total` from public claims, trace-zero messages, and challenges.
#[allow(clippy::too_many_arguments)]
fn build_dense_weight_and_target(
    params: &ZkBaseFoldParams,
    claims: &[(Vec<BinExt>, BinExt)],
    alpha_batch: BinExt,
    u_trace: &[GF2_64; 320],
    delta: &[BinExt; 320],
    a_trace: BinExt,
    eta_tr: BinExt,
) -> (Vec<BinExt>, BinExt) {
    let gamma_tr: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());
    let mut gamma_scaled = [BinExt::ZERO; 320];
    scale_slice(eta_tr, &gamma_tr, &mut gamma_scaled);

    let mut s_claim = BinExt::ZERO;
    let mut alpha_pow = BinExt::ONE;
    let mut w_total = vec![BinExt::ZERO; 1usize << params.code_word_vars];
    let data_len = params.data_words();

    for (z, v) in claims {
        s_claim ^= alpha_pow * *v;
        if eta_tr != BinExt::ZERO && alpha_pow != BinExt::ZERO {
            let mut eq_lo = eq_table(&z[..6]);
            for slot in &mut eq_lo {
                *slot *= alpha_pow;
            }
            let psi = PhiLut::new(&build_psi_images(&eq_lo, &gamma_scaled));
            let eq_hi = StreamingEq::new(&z[6..]);
            let lo_len = eq_hi.lo_len();
            let lo_vars = eq_hi.lo_vars();
            let lo_tab = eq_hi.lo_table();
            let data_dst = &mut w_total[..data_len];
            par::for_each_aligned_chunk_mut(data_dst, lo_len, 4, |start, chunk| {
                let mut scaled = vec![BinExt::ZERO; lo_len];
                for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
                    let blk_s = eq_hi.block_scale((start >> lo_vars) + sub_idx);
                    if blk_s == BinExt::ZERO {
                        continue;
                    }
                    scale_slice(blk_s, lo_tab, &mut scaled);
                    psi.apply_xor_slice(&scaled, sub);
                }
            });
        }
        alpha_pow *= alpha_batch;
    }

    // Auxiliary weights: `t_trace`, `r_trace`, `b_trace` (strictly below `pad_range`).
    let off_t = params.off_t();
    for k in 0..320 {
        w_total[off_t + k] ^= delta[k] ^ gamma_scaled[k];
    }
    let off_r = params.off_r();
    accumulate_ext_limbs(&mut w_total[off_r..off_r + 5], BinExt::ONE);
    let off_b = params.off_b();
    accumulate_ext_limbs(&mut w_total[off_b..off_b + 5], eta_tr);

    let rho = trace_one_elem();
    let mut s2 = a_trace.square();
    for k in 0..320 {
        let rhs_k = if s_claim.bit(k) == 1 { u_trace[k] ^ rho } else { u_trace[k] };
        s2 ^= gamma_tr[k].mul_gf64(rhs_k);
    }
    let s_total = a_trace ^ (eta_tr * s2);

    debug_assert!(w_total[params.pad_range()].iter().all(|&x| x == BinExt::ZERO));
    (w_total, s_total)
}

/// Evaluate the folded weight `W_total(fold_challenges, .)` on the remaining `2^final_vars`
/// hypercube entries in `O(K * 320 * m + 330 * m)` verifier time without allocating a `2^m` table.
#[allow(clippy::too_many_arguments)]
fn eval_folded_weight_and_target(
    params: &ZkBaseFoldParams,
    claims: &[(Vec<BinExt>, BinExt)],
    alpha_batch: BinExt,
    u_trace: &[GF2_64; 320],
    delta: &[BinExt; 320],
    a_trace: BinExt,
    eta_tr: BinExt,
    fold_challenges: &[BinExt],
) -> (Vec<BinExt>, BinExt) {
    let total_folds = params.total_folds();
    let gamma_tr: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());
    let mut gamma_scaled = [BinExt::ZERO; 320];
    scale_slice(eta_tr, &gamma_tr, &mut gamma_scaled);

    let mut w_final = vec![BinExt::ZERO; 1usize << params.final_vars];
    let mut s_claim = BinExt::ZERO;
    let mut alpha_pow = BinExt::ONE;

    for (z, v) in claims {
        s_claim ^= alpha_pow * *v;
        if eta_tr != BinExt::ZERO && alpha_pow != BinExt::ZERO {
            let mut eq_lo = eq_table(&z[..6]);
            for slot in &mut eq_lo {
                *slot *= alpha_pow;
            }
            let psi_img = build_psi_images(&eq_lo, &gamma_scaled);
            let frob = FrobLinearCoeffs::from_basis_images(&psi_img);
            frob.accumulate_folded(fold_challenges, &z[6..], &mut w_final);
        }
        alpha_pow *= alpha_batch;
    }

    // Fold the 330 sparse auxiliary weights (`t_trace`, `r_trace`, `b_trace`).
    let lo_mask = (1usize << total_folds) - 1;
    let mut fold_sparse = |idx: usize, coeff: BinExt| {
        if coeff != BinExt::ZERO {
            let hi = idx >> total_folds;
            let lo = idx & lo_mask;
            w_final[hi] ^= coeff * eq_at_index(fold_challenges, lo);
        }
    };
    let off_t = params.off_t();
    for k in 0..320 {
        fold_sparse(off_t + k, delta[k] ^ gamma_scaled[k]);
    }
    let mut r_limb_w = BinExt::ONE;
    for limb in 0..5 {
        fold_sparse(params.off_r() + limb, r_limb_w);
        r_limb_w = r_limb_w.mul_y();
    }
    let mut b_limb_w = eta_tr;
    for limb in 0..5 {
        fold_sparse(params.off_b() + limb, b_limb_w);
        b_limb_w = b_limb_w.mul_y();
    }

    let rho = trace_one_elem();
    let mut s2 = a_trace.square();
    for k in 0..320 {
        let rhs_k = if s_claim.bit(k) == 1 { u_trace[k] ^ rho } else { u_trace[k] };
        s2 ^= gamma_tr[k].mul_gf64(rhs_k);
    }
    let s_total = a_trace ^ (eta_tr * s2);
    (w_final, s_total)
}

// ================================================================================================
// Proof, Commitment, Prover State, and Canonical `ZKBF` v1 Wire Codec
// ================================================================================================

/// Hiding commitment to a packed bit-table under the Disjoint-Coset Interleaved ZK BaseFold PCS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldCommitment {
    pub profile: BinZkProfile,
    pub root: ZkDigest,
}

/// Prover state for one hiding commitment. Consumed on opening so pads/masks are never reused.
pub struct ZkBaseFoldProverState {
    params: ZkBaseFoldParams,
    commitment: ZkBaseFoldCommitment,
    data_words: Vec<u64>,
    t_trace: [GF2_64; 320],
    r_trace: BinExt,
    p_m: Vec<GF2_64>,
    omega: Vec<BinExt>,
    code_m: Vec<GF2_64>,
    code_omega: Vec<BinExt>,
    salts: Vec<u8>,
    tree0: ZkMerkleTree,
}

impl ZkBaseFoldProverState {
    #[inline]
    pub fn params(&self) -> &ZkBaseFoldParams {
        &self.params
    }

    #[inline]
    pub fn commitment(&self) -> ZkBaseFoldCommitment {
        self.commitment
    }

    /// Explicitly wipe all secret witness, trace-mask, pad, codeword, and salt buffers in RAM.
    fn zeroize_secrets(&mut self) {
        zeroize_slice(&mut self.data_words, 0u64);
        zeroize_slice(&mut self.t_trace, GF2_64::ZERO);
        zeroize_val(&mut self.r_trace, BinExt::ZERO);
        zeroize_slice(&mut self.p_m, GF2_64::ZERO);
        zeroize_slice(&mut self.omega, BinExt::ZERO);
        zeroize_slice(&mut self.code_m, GF2_64::ZERO);
        zeroize_slice(&mut self.code_omega, BinExt::ZERO);
        zeroize_slice(&mut self.salts, 0u8);
    }
}

impl Drop for ZkBaseFoldProverState {
    fn drop(&mut self) {
        self.zeroize_secrets();
    }
}

/// Prover state for one unified slab trace-bit-packing commitment (`data_words`, `blind_words`,
/// Frigo–shelat trace masks, `p_otp`, and `MaskBank`). Consumed on opening and wiped via `Drop`.
pub struct ZkBaseFoldTraceState {
    params: ZkBaseFoldTraceParams,
    commitment: ZkBaseFoldCommitment,
    data_words: Vec<u64>,
    blind_words: Vec<u64>,
    t_trace: [GF2_64; 320],
    r_trace: BinExt,
    p_otp: BinExt,
    p_m: Vec<GF2_64>,
    omega: Vec<BinExt>,
    code_m: Vec<GF2_64>,
    salts: Vec<u8>,
    tree0: ZkMerkleTree,
}

impl ZkBaseFoldTraceState {
    #[inline]
    pub fn params(&self) -> &ZkBaseFoldTraceParams {
        &self.params
    }

    #[inline]
    pub fn commitment(&self) -> ZkBaseFoldCommitment {
        self.commitment
    }

    /// The uniform one-time pad `p_otp` committed inside this state, used by callers (such as
    /// `ZkSlabProver`) to mask `mu = m~(rho)` as `mu_blind = mu ^ p_otp`.
    #[inline]
    pub const fn p_otp(&self) -> BinExt {
        self.p_otp
    }

    fn zeroize_secrets(&mut self) {
        zeroize_slice(&mut self.data_words, 0u64);
        zeroize_slice(&mut self.blind_words, 0u64);
        zeroize_slice(&mut self.t_trace, GF2_64::ZERO);
        zeroize_val(&mut self.r_trace, BinExt::ZERO);
        zeroize_val(&mut self.p_otp, BinExt::ZERO);
        zeroize_slice(&mut self.p_m, GF2_64::ZERO);
        zeroize_slice(&mut self.omega, BinExt::ZERO);
        zeroize_slice(&mut self.code_m, GF2_64::ZERO);
        zeroize_slice(&mut self.salts, 0u8);
    }
}

impl Drop for ZkBaseFoldTraceState {
    fn drop(&mut self) {
        self.zeroize_secrets();
    }
}

/// Stage-0 opening of interleaved `(Enc_coset(P_M), Enc_coset(omega), salt)` fibers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldStage0Opening {
    pub fibers_m: Vec<GF2_64>,
    pub fibers_omega: Vec<BinExt>,
    pub salts: Vec<u8>,
    pub siblings: Vec<u8>,
}

/// Inner-stage BaseFold opening with known-slot elision: slots already deterministically computed
/// by folding the previous stage's queried fibers are omitted from `missing_fibers`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldInnerOpening {
    pub missing_fibers: Vec<BinExt>,
    pub siblings: Vec<u8>,
}

/// Complete Disjoint-Coset Interleaved ZK BaseFold proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBaseFoldProof {
    pub profile: BinZkProfile,
    /// 320 trace-zero elements `U_k = S_k + bit_k(s_claim) * rho + t_k^2 + t_k`.
    pub u_trace: [GF2_64; 320],
    /// Masked trace random linear combination `a_trace = r_trace + sum_k delta_k * t_k`.
    pub a_trace: BinExt,
    /// Protocol 7.1 mask claim `s' = <omega, W_total>` (1 `BinExt` element).
    pub mask_claim: BinExt,
    /// Lockstep BaseFold degree-2 sumcheck round messages `[c0, c2]`.
    pub fold_sumcheck: Vec<[BinExt; 2]>,
    /// Merkle roots of inner folded BaseFold codewords.
    pub inner_roots: Vec<ZkDigest>,
    /// Final `2^final_vars` LCH novel-basis coefficients of the folded polynomial `P^gamma`.
    pub final_coeffs: Vec<BinExt>,
    /// `[HKKTW26]` pre-query PoW grinding nonce (`0` when `pow_bits == 0`).
    pub pow_nonce: u64,
    /// Stage-0 interleaved `(GF2_64, BinExt, salt)` Octopus Merkle opening.
    pub stage0: ZkBaseFoldStage0Opening,
    /// Inner-stage known-slot-elided `BinExt` Octopus Merkle openings.
    pub inner: Vec<ZkBaseFoldInnerOpening>,
}

impl ZkBaseFoldProof {
    /// Exact serialized wire length in bytes (`ZKBF` v1 format).
    pub fn byte_len(&self) -> usize {
        let d_bytes = self.profile.digest_bytes();
        let mut n = WIRE_MAGIC.len() + 1 + 1; // "ZKBF" + version + profile_id
        n += 320 * GF2_64::BYTES; // u_trace
        n += BIN_EXT_BYTES; // a_trace
        n += BIN_EXT_BYTES; // mask_claim
        n += 4 + self.fold_sumcheck.len() * 2 * BIN_EXT_BYTES;
        n += 4 + self.inner_roots.len() * d_bytes;
        n += 4 + self.final_coeffs.len() * BIN_EXT_BYTES;
        n += 8; // pow_nonce
        n += 4 + self.stage0.fibers_m.len() * GF2_64::BYTES;
        n += 4 + self.stage0.fibers_omega.len() * BIN_EXT_BYTES;
        n += 4 + self.stage0.salts.len();
        n += 4 + self.stage0.siblings.len();
        n += 4; // inner.len()
        for op in &self.inner {
            n += 4 + op.missing_fibers.len() * BIN_EXT_BYTES;
            n += 4 + op.siblings.len();
        }
        n
    }

    /// Canonical `ZKBF` v1 serialization.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.byte_len());
        let put_u32 = |out: &mut Vec<u8>, x: usize| out.extend_from_slice(&(x as u32).to_le_bytes());
        out.extend_from_slice(WIRE_MAGIC);
        out.push(WIRE_VERSION);
        out.push(self.profile.id());
        for u in &self.u_trace {
            out.extend_from_slice(&u.to_bytes());
        }
        out.extend_from_slice(&self.a_trace.to_bytes());
        out.extend_from_slice(&self.mask_claim.to_bytes());
        put_u32(&mut out, self.fold_sumcheck.len());
        for [c0, c2] in &self.fold_sumcheck {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        put_u32(&mut out, self.inner_roots.len());
        for r in &self.inner_roots {
            debug_assert_eq!(r.profile(), self.profile);
            out.extend_from_slice(r.as_bytes());
        }
        put_u32(&mut out, self.final_coeffs.len());
        for c in &self.final_coeffs {
            out.extend_from_slice(&c.to_bytes());
        }
        out.extend_from_slice(&self.pow_nonce.to_le_bytes());
        put_u32(&mut out, self.stage0.fibers_m.len());
        for v in &self.stage0.fibers_m {
            out.extend_from_slice(&v.to_bytes());
        }
        put_u32(&mut out, self.stage0.fibers_omega.len());
        for v in &self.stage0.fibers_omega {
            out.extend_from_slice(&v.to_bytes());
        }
        put_u32(&mut out, self.stage0.salts.len());
        out.extend_from_slice(&self.stage0.salts);
        put_u32(&mut out, self.stage0.siblings.len());
        out.extend_from_slice(&self.stage0.siblings);
        put_u32(&mut out, self.inner.len());
        for op in &self.inner {
            put_u32(&mut out, op.missing_fibers.len());
            for v in &op.missing_fibers {
                out.extend_from_slice(&v.to_bytes());
            }
            put_u32(&mut out, op.siblings.len());
            out.extend_from_slice(&op.siblings);
        }
        debug_assert_eq!(out.len(), self.byte_len());
        out
    }

    /// Canonical OOM-safe `ZKBF` v1 deserialization (consumes entire input, checks bounds before allocating).
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut at = 0usize;
        let take = |n: usize, at: &mut usize| -> Option<&[u8]> {
            let end = at.checked_add(n)?;
            let s = bytes.get(*at..end)?;
            *at = end;
            Some(s)
        };
        let u32_le = |at: &mut usize| -> Option<usize> {
            Some(u32::from_le_bytes(take(4, at)?.try_into().ok()?) as usize)
        };
        let ext = |at: &mut usize| -> Option<BinExt> {
            Some(BinExt::from_bytes(take(BIN_EXT_BYTES, at)?.try_into().ok()?))
        };
        let count = |at: &mut usize, limit: usize, item_bytes: usize| -> Option<usize> {
            let n = u32_le(at)?;
            let rem = bytes.len() - *at;
            (n <= limit && n <= rem / item_bytes).then_some(n)
        };

        if take(4, &mut at)? != WIRE_MAGIC {
            return None;
        }
        if take(1, &mut at)?[0] != WIRE_VERSION {
            return None;
        }
        let profile = BinZkProfile::from_id(take(1, &mut at)?[0])?;
        let d_bytes = profile.digest_bytes();

        let u_raw = take(320 * GF2_64::BYTES, &mut at)?;
        let mut u_trace = [GF2_64::ZERO; 320];
        for (slot, chunk) in u_trace.iter_mut().zip(u_raw.chunks_exact(GF2_64::BYTES)) {
            *slot = GF2_64::from_bytes(chunk.try_into().ok()?);
        }
        let a_trace = ext(&mut at)?;
        let mask_claim = ext(&mut at)?;

        let n_fold = count(&mut at, 64, 2 * BIN_EXT_BYTES)?;
        let mut fold_sumcheck = Vec::with_capacity(n_fold);
        for _ in 0..n_fold {
            fold_sumcheck.push([ext(&mut at)?, ext(&mut at)?]);
        }
        let n_roots = count(&mut at, 32, d_bytes)?;
        let mut inner_roots = Vec::with_capacity(n_roots);
        for _ in 0..n_roots {
            inner_roots.push(ZkDigest::from_slice(profile, take(d_bytes, &mut at)?)?);
        }
        let n_final = count(&mut at, 4096, BIN_EXT_BYTES)?;
        let mut final_coeffs = Vec::with_capacity(n_final);
        for _ in 0..n_final {
            final_coeffs.push(ext(&mut at)?);
        }
        let pow_nonce = u64::from_le_bytes(take(8, &mut at)?.try_into().ok()?);

        let n_fm = count(&mut at, 1 << 20, GF2_64::BYTES)?;
        let mut fibers_m = Vec::with_capacity(n_fm);
        for _ in 0..n_fm {
            fibers_m.push(GF2_64::from_bytes(take(GF2_64::BYTES, &mut at)?.try_into().ok()?));
        }
        let n_fo = count(&mut at, 1 << 20, BIN_EXT_BYTES)?;
        let mut fibers_omega = Vec::with_capacity(n_fo);
        for _ in 0..n_fo {
            fibers_omega.push(ext(&mut at)?);
        }
        let n_salts = count(&mut at, 1 << 24, 1)?;
        let salts = take(n_salts, &mut at)?.to_vec();
        let n_sib0 = count(&mut at, 1 << 24, 1)?;
        let siblings = take(n_sib0, &mut at)?.to_vec();
        let stage0 = ZkBaseFoldStage0Opening { fibers_m, fibers_omega, salts, siblings };

        let n_inner = count(&mut at, 32, 8)?;
        let mut inner = Vec::with_capacity(n_inner);
        for _ in 0..n_inner {
            let n_miss = count(&mut at, 1 << 20, BIN_EXT_BYTES)?;
            let mut missing_fibers = Vec::with_capacity(n_miss);
            for _ in 0..n_miss {
                missing_fibers.push(ext(&mut at)?);
            }
            let n_sib = count(&mut at, 1 << 24, 1)?;
            let sib = take(n_sib, &mut at)?.to_vec();
            inner.push(ZkBaseFoldInnerOpening { missing_fibers, siblings: sib });
        }

        (at == bytes.len()).then_some(Self {
            profile,
            u_trace,
            a_trace,
            mask_claim,
            fold_sumcheck,
            inner_roots,
            final_coeffs,
            pow_nonce,
            stage0,
            inner,
        })
    }
}

// ================================================================================================
// Commit / Open / Verify (Fiat–Shamir Non-Interactive + Interactive HVZK)
// ================================================================================================

#[inline]
fn next_ext(rng: &mut XofRng) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

/// Sample `n` uniform `BinExt` elements bit-identically to `(0..n).map(|_| next_ext(rng))`
/// using parallelized counter-mode `XofRng::fill`.
fn sample_exts_bulk(n: usize, rng: &mut XofRng) -> Vec<BinExt> {
    let mut raw = vec![0u8; n * BIN_EXT_BYTES];
    rng.fill(&mut raw);
    let out = par::map_range(n, 1 << 12, |i| {
        let base = i * BIN_EXT_BYTES;
        BinExt::from_bytes(raw[base..base + BIN_EXT_BYTES].try_into().unwrap())
    });
    zeroize_slice(&mut raw, 0u8);
    out
}

/// Sample a uniform element of `ker(Tr_{GF(2^64)/GF(2)})` via branchless exact 2-to-1 projection.
#[inline]
fn sample_trace_zero(rng: &mut XofRng) -> GF2_64 {
    let x = GF2_64(rng.next_u64());
    let m = 0u64.wrapping_sub(x.trace_fast() & 1);
    GF2_64(x.0 ^ (trace_one_elem().0 & m))
}

fn sample_nonzero_ext(t: &mut BinTranscript) -> BinExt {
    loop {
        let g = t.challenge_ext();
        if g != BinExt::ZERO {
            return g;
        }
    }
}

fn sample_distinct_queries(core: BaseFoldCore<'_>, t: &mut BinTranscript) -> Vec<usize> {
    let bits = core.d0() - core.fold_schedule[0];
    let mut seen = BTreeSet::new();
    while seen.len() < core.queries {
        seen.insert(t.challenge_index(bits));
    }
    seen.into_iter().collect()
}

fn bind_statement(
    params: &ZkBaseFoldParams,
    commitment: &ZkBaseFoldCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<(), ZkBaseFoldError> {
    if claims.is_empty()
        || claims.len() > 1024
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(ZkBaseFoldError::Claims);
    }
    t.absorb_header(b"zkbf/params", &params.descriptor());
    commitment.root.absorb_into(t, b"zkbf/root0");
    t.absorb_count(b"zkbf/num-claims", claims.len());
    for (z, v) in claims {
        t.absorb_ext(b"zkbf/point", z);
        t.absorb_ext(b"zkbf/value", &[*v]);
    }
    Ok(())
}

/// Commit a packed bit-table (`bit_words.len() == 1 << (bit_vars - 6)`) using Disjoint-Coset
/// Interleaved ZK BaseFold.
pub fn commit_zk_basefold(
    params: &ZkBaseFoldParams,
    bit_words: &[u64],
    rng: &mut XofRng,
) -> Result<(ZkBaseFoldCommitment, ZkBaseFoldProverState), ZkBaseFoldError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(ZkBaseFoldError::Shape);
    }
    if bit_words.len() != params.data_words() {
        return Err(ZkBaseFoldError::Size);
    }

    let t_trace: [GF2_64; 320] = core::array::from_fn(|_| GF2_64(rng.next_u64()));
    let r_trace = next_ext(rng);
    let mut b_trace = r_trace.square();

    let n_words = 1usize << params.code_word_vars;
    let mut p_m = vec![GF2_64::ZERO; n_words];
    for (slot, &w) in p_m[..bit_words.len()].iter_mut().zip(bit_words) {
        *slot = GF2_64(w);
    }
    p_m[params.off_t()..params.off_t() + 320].copy_from_slice(&t_trace);
    p_m[params.off_r()..params.off_r() + 5].copy_from_slice(&r_trace.0);
    p_m[params.off_b()..params.off_b() + 5].copy_from_slice(&b_trace.0);
    zeroize_val(&mut b_trace, BinExt::ZERO);
    for slot in &mut p_m[params.pad_range()] {
        *slot = GF2_64(rng.next_u64());
    }

    let omega = sample_exts_bulk(n_words, rng);

    let mut coeffs_m = p_m.clone();
    mobius_gf64(&mut coeffs_m);
    let mut coeffs_omega = omega.clone();
    xor_transform_ext(&mut coeffs_omega);

    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let code_m = coset_additive_fft_gf64(&coeffs_m, params.d0(), &dom);
    let code_omega = coset_additive_fft_ext(&coeffs_omega, params.d0(), &dom, 0);
    zeroize_slice(&mut coeffs_m, GF2_64::ZERO);
    zeroize_slice(&mut coeffs_omega, BinExt::ZERO);

    let w0 = 1usize << params.fold_schedule[0];
    let num_fibers = code_m.len() / w0;
    let salt_len = params.salt_bytes;
    let mut salts = vec![0u8; num_fibers * salt_len];
    rng.fill(&mut salts);

    let profile = params.profile;
    let tree0 = ZkMerkleTree::from_stage0_leaves(profile, &code_m, OmegaCode::Interleaved(&code_omega), &salts, w0, salt_len);
    let commitment = ZkBaseFoldCommitment { profile, root: tree0.root() };
    Ok((
        commitment,
        ZkBaseFoldProverState {
            params: params.clone(),
            commitment,
            data_words: bit_words.to_vec(),
            t_trace,
            r_trace,
            p_m,
            omega,
            code_m,
            code_omega,
            salts,
            tree0,
        },
    ))
}

enum FoldDriver<'a> {
    Transcript(&'a mut BinTranscript),
    Fixed {
        challenges: &'a [BinExt],
        queries: &'a [usize],
        idx: usize,
    },
}

impl FoldDriver<'_> {
    fn next_fold_challenge(&mut self, msg: &[BinExt; 2]) -> BinExt {
        match self {
            Self::Transcript(t) => {
                t.absorb_ext(b"zkbf/fold-sc", msg);
                t.challenge_ext()
            }
            Self::Fixed { challenges, idx, .. } => {
                let r = challenges[*idx];
                *idx += 1;
                r
            }
        }
    }

    fn on_inner_root(&mut self, root: &ZkDigest) {
        if let Self::Transcript(t) = self {
            root.absorb_into(t, b"zkbf/inner-root");
        }
    }

    fn on_final(&mut self, core: BaseFoldCore<'_>, fc: &[BinExt]) -> (u64, Vec<usize>) {
        match self {
            Self::Transcript(t) => {
                t.absorb_ext(b"zkbf/final", fc);
                let pow_nonce = if core.pow_bits > 0 {
                    let seed = [t.draw_word(), t.draw_word(), t.draw_word(), t.draw_word()];
                    let nonce = grind_pow(&seed, core.pow_bits);
                    t.absorb_word(b"zkbf/pow", nonce);
                    nonce
                } else {
                    0
                };
                let queries = sample_distinct_queries(core, t);
                (pow_nonce, queries)
            }
            Self::Fixed { queries, .. } => (0u64, queries.to_vec()),
        }
    }
}

/// The stage-0 codeword `Enc(P^gamma)` handed to [`run_basefold_fold_and_inner`]: materialized,
/// or as its first fold computed on demand from the challenge (never held whole).
enum Stage0Code<'a> {
    Dense(Vec<BinExt>),
    /// The first fold from the folded message `fold(P^gamma, r)`.
    Lazy(&'a dyn Fn(&[BinExt]) -> Vec<BinExt>),
}

/// Run the lockstep Disjoint-Coset BaseFold folding phase on `(p_gamma, w_hyp, code_gamma)` and
/// build the inner openings with known-slot elision.
fn run_basefold_fold_and_inner(
    core: BaseFoldCore<'_>,
    mut p_gamma: Vec<BinExt>,
    mut w_hyp: Vec<BinExt>,
    code0: Stage0Code<'_>,
    dom: &CosetDomain,
    driver: &mut FoldDriver<'_>,
) -> (
    Vec<[BinExt; 2]>,
    Vec<ZkDigest>,
    Vec<BinExt>,
    u64,
    Vec<usize>,
    Vec<ZkBaseFoldInnerOpening>,
) {
    let total_folds = core.total_folds();
    let n_stages = core.fold_schedule.len();
    let mut fold_sumcheck = Vec::with_capacity(total_folds);
    let mut inner_roots = Vec::with_capacity(n_stages - 1);
    let mut inner_trees: Vec<(Vec<BinExt>, ZkMerkleTree, usize)> = Vec::with_capacity(n_stages - 1);
    let (mut code, mut first_fold) = match code0 {
        Stage0Code::Dense(code) => (code, None),
        Stage0Code::Lazy(f) => {
            assert!(core.fold_schedule[0] >= 1, "a lazy stage-0 codeword is folded before any inner tree");
            (Vec::new(), Some(f))
        }
    };

    const SC_PAIRS: usize = 1 << 11;
    let mut trace = crate::pcs::PhaseTrace::start();
    let mut step = 0usize;
    for (stage_idx, &k_fold) in core.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let blocks = (p_gamma.len() / 2).div_ceil(SC_PAIRS);
            let msg = par::fold_range(
                blocks,
                2,
                || [BinExt::ZERO; 2],
                |[a0, a2], b| {
                    let lo = 2 * SC_PAIRS * b;
                    let hi = (lo + 2 * SC_PAIRS).min(p_gamma.len());
                    let [p0, p2] = pair_products_c02(&p_gamma[lo..hi], &w_hyp[lo..hi]);
                    [a0 ^ p0, a2 ^ p2]
                },
                |[x0, x2], [y0, y2]| [x0 ^ y0, x2 ^ y2],
            );
            let r = driver.next_fold_challenge(&msg);
            fold_sumcheck.push(msg);
            p_gamma = fold(&p_gamma, r);
            w_hyp = fold(&w_hyp, r);
            code = match first_fold.take() {
                Some(f) => f(&p_gamma),
                // The first fold of a stage reads the codeword the previous stage's tree holds.
                None if code.is_empty() => coset_fold_code_ext(&inner_trees.last().expect("a stage's tree").0, step, r, dom),
                None => coset_fold_code_ext(&code, step, r, dom),
            };
            step += 1;
        }
        trace.lap(format_args!("zkbf open: stage {stage_idx}, {k_fold} sum-check rounds and folds"));
        if stage_idx + 1 < n_stages {
            let next_fold = core.fold_schedule[stage_idx + 1];
            let width = 1usize << next_fold;
            let profile = core.profile;
            let tree = ZkMerkleTree::from_inner_leaves(profile, (stage_idx + 1) as u64, &code, width);
            let root = tree.root();
            driver.on_inner_root(&root);
            inner_roots.push(root);
            trace.lap(format_args!("zkbf open: inner tree {stage_idx}, 2^{} leaves", code.len().trailing_zeros() as usize - next_fold));
            inner_trees.push((core::mem::take(&mut code), tree, next_fold));
        }
    }

    let mut final_coeffs = p_gamma;
    xor_transform_ext(&mut final_coeffs);
    let (pow_nonce, queries) = driver.on_final(core, &final_coeffs);
    trace.lap(format_args!("zkbf open: final coefficients, grinding, queries"));

    // Build inner openings with known-slot elision: any offset already computed by folding the
    // previous stage's queried fibers is omitted from `missing_fibers`.
    let mut inner = Vec::with_capacity(inner_trees.len());
    let mut prev_q = queries.clone();
    for (stage_code, tree, k_fold) in &inner_trees {
        let width = 1usize << *k_fold;
        let mask = width - 1;
        let mut next_q: Vec<usize> = prev_q.iter().map(|&q| q >> *k_fold).collect();
        next_q.dedup();
        let mut missing_fibers = Vec::new();
        let mut p_idx = 0usize;
        for &fib in &next_q {
            let mut known_mask = 0u64;
            while p_idx < prev_q.len() && (prev_q[p_idx] >> *k_fold) == fib {
                known_mask |= 1u64 << (prev_q[p_idx] & mask);
                p_idx += 1;
            }
            let base = fib * width;
            for off in 0..width {
                if (known_mask >> off) & 1 == 0 {
                    missing_fibers.push(stage_code[base + off]);
                }
            }
        }
        let siblings = tree.open(&next_q);
        inner.push(ZkBaseFoldInnerOpening { missing_fibers, siblings });
        prev_q = next_q;
    }

    trace.lap(format_args!("zkbf open: inner openings"));
    (fold_sumcheck, inner_roots, final_coeffs, pow_nonce, queries, inner)
}

/// Open `claims` `(z, M~(z))` in zero knowledge against `state`. Consumes and zeroizes `state`.
pub fn open_zk_basefold(
    state: ZkBaseFoldProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    t: &mut BinTranscript,
) -> Result<ZkBaseFoldProof, ZkBaseFoldError> {
    let params = &state.params;
    bind_statement(params, &state.commitment, claims, t)?;

    let alpha_batch = t.challenge_ext();
    let mut s_vals = [GF2_64::ZERO; 320];
    let mut s_claim = BinExt::ZERO;
    let mut alpha_pow = BinExt::ONE;
    for (z, v) in claims {
        s_claim ^= alpha_pow * *v;
        if alpha_pow != BinExt::ZERO {
            let mut eq_lo = eq_table(&z[..6]);
            for slot in &mut eq_lo {
                *slot *= alpha_pow;
            }
            let lane_vals = lanes(&state.data_words, &z[6..]);
            accumulate_trace_sums(&mut s_vals, &eq_lo, &lane_vals);
        }
        alpha_pow *= alpha_batch;
    }

    let rho = trace_one_elem();
    let mut u_trace = [GF2_64::ZERO; 320];
    for k in 0..320 {
        let ck_rho = if s_claim.bit(k) == 1 { rho } else { GF2_64::ZERO };
        let tk = state.t_trace[k];
        u_trace[k] = s_vals[k] ^ ck_rho ^ tk.square() ^ tk;
        if u_trace[k].trace_fast() != 0 {
            zeroize_slice(&mut s_vals, GF2_64::ZERO);
            return Err(ZkBaseFoldError::TraceNonZero);
        }
    }
    zeroize_slice(&mut s_vals, GF2_64::ZERO);
    t.absorb_gf64(b"zkbf/u-trace", &u_trace);

    let delta_vec = t.challenge_exts(320);
    let delta: [BinExt; 320] = core::array::from_fn(|k| delta_vec[k]);
    let a_trace = state.r_trace ^ dot_gf64(&delta, &state.t_trace);
    t.absorb_ext(b"zkbf/a-trace", &[a_trace]);

    let eta_tr = t.challenge_ext();
    let (w_hyp, _s_total) =
        build_dense_weight_and_target(params, claims, alpha_batch, &u_trace, &delta, a_trace, eta_tr);

    // Protocol 7.1 Interleaved Mask Fold: send 1 `BinExt` mask claim, draw nonzero `gamma`, form
    // `P^gamma = (1 + gamma) * P_M + gamma * omega`.
    let mask_claim = dot(&state.omega, &w_hyp);
    t.absorb_ext(b"zkbf/mask-claim", &[mask_claim]);
    let gamma = sample_nonzero_ext(t);
    let one_plus_gamma = BinExt::ONE ^ gamma;

    let mut p_gamma = vec![BinExt::ZERO; state.p_m.len()];
    par::for_each_chunk_mut(&mut p_gamma, 1 << 12, |off, chunk| {
        lerp_gf64_ext_slice(
            one_plus_gamma,
            &state.p_m[off..off + chunk.len()],
            gamma,
            &state.omega[off..off + chunk.len()],
            chunk,
        );
    });
    let mut code_gamma = vec![BinExt::ZERO; state.code_m.len()];
    par::for_each_chunk_mut(&mut code_gamma, 1 << 12, |off, chunk| {
        lerp_gf64_ext_slice(
            one_plus_gamma,
            &state.code_m[off..off + chunk.len()],
            gamma,
            &state.code_omega[off..off + chunk.len()],
            chunk,
        );
    });

    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let mut driver = FoldDriver::Transcript(t);
    let (fold_sumcheck, inner_roots, final_coeffs, pow_nonce, queries, inner) =
        run_basefold_fold_and_inner(params.core(), p_gamma, w_hyp, Stage0Code::Dense(code_gamma), &dom, &mut driver);

    let w0 = 1usize << params.fold_schedule[0];
    let salt_len = params.salt_bytes;
    let mut fibers_m = Vec::with_capacity(queries.len() * w0);
    let mut fibers_omega = Vec::with_capacity(queries.len() * w0);
    let mut opened_salts = Vec::with_capacity(queries.len() * salt_len);
    for &q in &queries {
        fibers_m.extend_from_slice(&state.code_m[q * w0..(q + 1) * w0]);
        fibers_omega.extend_from_slice(&state.code_omega[q * w0..(q + 1) * w0]);
        opened_salts.extend_from_slice(&state.salts[q * salt_len..(q + 1) * salt_len]);
    }
    let stage0 = ZkBaseFoldStage0Opening {
        fibers_m,
        fibers_omega,
        salts: opened_salts,
        siblings: state.tree0.open(&queries),
    };

    Ok(ZkBaseFoldProof {
        profile: params.profile,
        u_trace,
        a_trace,
        mask_claim,
        fold_sumcheck,
        inner_roots,
        final_coeffs,
        pow_nonce,
        stage0,
        inner,
    })
}

/// Verify the BaseFold sumcheck, final codeword, and stage-0/inner Octopus Merkle openings given
/// the already-folded verifier weight vector `w_final` and linear target `s_total`.
#[allow(clippy::too_many_arguments)]
fn verify_basefold_after_weight(
    core: BaseFoldCore<'_>,
    commitment: &ZkBaseFoldCommitment,
    proof: &ZkBaseFoldProof,
    w_final: &[BinExt],
    s_total: BinExt,
    gamma: BinExt,
    fold_challenges: &[BinExt],
    queries: &[usize],
) -> Result<(), ZkBaseFoldError> {
    if gamma == BinExt::ZERO {
        return Err(ZkBaseFoldError::ZeroChallenge);
    }
    if queries.len() != core.queries
        || queries.windows(2).any(|w| w[0] >= w[1])
        || queries.iter().any(|&q| q >= (1usize << (core.d0() - core.fold_schedule[0])))
    {
        return Err(ZkBaseFoldError::Shape);
    }
    if proof.u_trace.iter().any(|u| u.trace_fast() != 0) {
        return Err(ZkBaseFoldError::TraceNonZero);
    }

    let one_plus_gamma = BinExt::ONE ^ gamma;
    let mut cur_claim = (one_plus_gamma * s_total) ^ (gamma * proof.mask_claim);
    for (&[c0, c2], &r) in proof.fold_sumcheck.iter().zip(fold_challenges) {
        let c1 = cur_claim ^ c2;
        cur_claim = c0 ^ (r * (c1 ^ (r * c2)));
    }

    let mut final_hyp = proof.final_coeffs.clone();
    xor_transform_ext(&mut final_hyp);
    if dot(w_final, &final_hyp) != cur_claim {
        return Err(ZkBaseFoldError::BaseFoldSumcheck);
    }

    let dom = CosetDomain::new(core.d0(), core.code_word_vars, core.coset_shift);
    let d_final = core.final_vars + core.log_inv_rate;
    let final_code = coset_additive_fft_ext(&proof.final_coeffs, d_final, &dom, core.total_folds());

    // Stage 0: verify interleaved `(Enc_coset(P_M), Enc_coset(omega), salt)` Merkle opening and
    // emulate `Enc_coset(P^gamma) = (1 + gamma) * Enc_coset(P_M) + gamma * Enc_coset(omega)`.
    let f0 = core.fold_schedule[0];
    let w0 = 1usize << f0;
    let salt_len = core.salt_bytes;
    let op0 = &proof.stage0;
    if op0.fibers_m.len() != queries.len() * w0
        || op0.fibers_omega.len() != queries.len() * w0
        || op0.salts.len() != queries.len() * salt_len
    {
        return Err(ZkBaseFoldError::Shape);
    }

    let mut leaves0 = Vec::with_capacity(queries.len());
    let mut targets = Vec::with_capacity(queries.len());
    for (idx, &q) in queries.iter().enumerate() {
        let fm = &op0.fibers_m[idx * w0..(idx + 1) * w0];
        let fo = &op0.fibers_omega[idx * w0..(idx + 1) * w0];
        let salt = &op0.salts[idx * salt_len..(idx + 1) * salt_len];
        leaves0.push((q, hash_stage0_leaf(core.profile, q as u64, fm, fo, salt)));
        let g_fiber: Vec<BinExt> = fm
            .iter()
            .zip(fo)
            .map(|(&xm, &xo)| one_plus_gamma.mul_gf64(xm) ^ (gamma * xo))
            .collect();
        targets.push((q, coset_fold_fiber(g_fiber, q, 0, fold_challenges, &dom)));
    }
    if !verify_merkle_opening(0, commitment.root, core.d0() - f0, &leaves0, &op0.siblings) {
        return Err(ZkBaseFoldError::Merkle { tree: 0 });
    }

    // Inner stages: reconstruct full fibers by combining known folded targets with `missing_fibers`,
    // check Merkle opening (enforcing fold consistency), and fold to the next stage.
    let mut step0 = f0;
    let mut d_cur = core.d0() - f0;
    for (stage_idx, inner) in proof.inner.iter().enumerate() {
        let k_fold = core.fold_schedule[stage_idx + 1];
        let width = 1usize << k_fold;
        let mask = width - 1;
        let mut next_q: Vec<usize> = targets.iter().map(|&(pos, _)| pos >> k_fold).collect();
        next_q.dedup();

        let mut leaves = Vec::with_capacity(next_q.len());
        let mut new_targets = Vec::with_capacity(next_q.len());
        let mut t_idx = 0usize;
        let mut miss_idx = 0usize;

        for &fib in &next_q {
            let mut full_fiber = vec![BinExt::ZERO; width];
            let mut known_mask = 0u64;
            while t_idx < targets.len() && (targets[t_idx].0 >> k_fold) == fib {
                let off = targets[t_idx].0 & mask;
                full_fiber[off] = targets[t_idx].1;
                known_mask |= 1u64 << off;
                t_idx += 1;
            }
            for (off, slot) in full_fiber.iter_mut().enumerate() {
                if (known_mask >> off) & 1 == 0 {
                    *slot = *inner.missing_fibers.get(miss_idx).ok_or(ZkBaseFoldError::Shape)?;
                    miss_idx += 1;
                }
            }
            leaves.push((fib, hash_inner_leaf(core.profile, (stage_idx + 1) as u64, fib as u64, &full_fiber)));
            new_targets.push((fib, coset_fold_fiber(full_fiber, fib, step0, fold_challenges, &dom)));
        }
        if miss_idx != inner.missing_fibers.len() {
            return Err(ZkBaseFoldError::Shape);
        }
        let expected_root = proof.inner_roots[stage_idx];
        if !verify_merkle_opening((stage_idx + 1) as u64, expected_root, d_cur - k_fold, &leaves, &inner.siblings) {
            return Err(ZkBaseFoldError::Merkle { tree: stage_idx + 1 });
        }
        targets = new_targets;
        step0 += k_fold;
        d_cur -= k_fold;
    }

    for &(pos, val) in &targets {
        if final_code[pos] != val {
            return Err(ZkBaseFoldError::FinalPoly);
        }
    }
    Ok(())
}

/// Core verifier shared by non-interactive Fiat–Shamir (`verify_zk_basefold`) and interactive HVZK
/// (`verify_zk_basefold_interactive`).
#[allow(clippy::too_many_arguments)]
fn verify_core(
    params: &ZkBaseFoldParams,
    commitment: &ZkBaseFoldCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &ZkBaseFoldProof,
    alpha_batch: BinExt,
    delta: &[BinExt; 320],
    eta_tr: BinExt,
    gamma: BinExt,
    fold_challenges: &[BinExt],
    queries: &[usize],
) -> Result<(), ZkBaseFoldError> {
    if proof.u_trace.iter().any(|u| u.trace_fast() != 0) {
        return Err(ZkBaseFoldError::TraceNonZero);
    }
    let (w_final, s_total) = eval_folded_weight_and_target(
        params,
        claims,
        alpha_batch,
        &proof.u_trace,
        delta,
        proof.a_trace,
        eta_tr,
        fold_challenges,
    );
    verify_basefold_after_weight(
        params.core(),
        commitment,
        proof,
        &w_final,
        s_total,
        gamma,
        fold_challenges,
        queries,
    )
}

fn check_proof_shape_core(
    core: BaseFoldCore<'_>,
    commitment: &ZkBaseFoldCommitment,
    proof: &ZkBaseFoldProof,
) -> Result<(), ZkBaseFoldError> {
    if commitment.profile != core.profile
        || commitment.root.profile() != core.profile
        || proof.profile != core.profile
    {
        return Err(ZkBaseFoldError::ProfileMismatch);
    }
    let n_stages = core.fold_schedule.len();
    if proof.fold_sumcheck.len() != core.total_folds()
        || proof.inner_roots.len() + 1 != n_stages
        || proof.inner.len() + 1 != n_stages
        || proof.final_coeffs.len() != (1usize << core.final_vars)
        || proof.inner_roots.iter().any(|r| r.profile() != core.profile)
    {
        return Err(ZkBaseFoldError::Shape);
    }
    Ok(())
}

fn check_proof_shape(
    params: &ZkBaseFoldParams,
    commitment: &ZkBaseFoldCommitment,
    proof: &ZkBaseFoldProof,
) -> Result<(), ZkBaseFoldError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(ZkBaseFoldError::Shape);
    }
    check_proof_shape_core(params.core(), commitment, proof)
}

/// Verify a non-interactive Disjoint-Coset Interleaved ZK BaseFold proof.
pub fn verify_zk_basefold(
    params: &ZkBaseFoldParams,
    commitment: &ZkBaseFoldCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    proof: &ZkBaseFoldProof,
    t: &mut BinTranscript,
) -> Result<(), ZkBaseFoldError> {
    check_proof_shape(params, commitment, proof)?;
    bind_statement(params, commitment, claims, t)?;

    if proof.u_trace.iter().any(|u| u.trace_fast() != 0) {
        return Err(ZkBaseFoldError::TraceNonZero);
    }
    let alpha_batch = t.challenge_ext();
    t.absorb_gf64(b"zkbf/u-trace", &proof.u_trace);
    let delta_vec = t.challenge_exts(320);
    let delta: [BinExt; 320] = core::array::from_fn(|k| delta_vec[k]);
    t.absorb_ext(b"zkbf/a-trace", &[proof.a_trace]);
    let eta_tr = t.challenge_ext();

    t.absorb_ext(b"zkbf/mask-claim", &[proof.mask_claim]);
    let gamma = sample_nonzero_ext(t);

    let mut fold_challenges = Vec::with_capacity(params.total_folds());
    let mut sc_idx = 0usize;
    let n_stages = params.fold_schedule.len();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            t.absorb_ext(b"zkbf/fold-sc", &proof.fold_sumcheck[sc_idx]);
            fold_challenges.push(t.challenge_ext());
            sc_idx += 1;
        }
        if stage_idx + 1 < n_stages {
            proof.inner_roots[stage_idx].absorb_into(t, b"zkbf/inner-root");
        }
    }
    t.absorb_ext(b"zkbf/final", &proof.final_coeffs);

    if params.pow_bits > 0 {
        let seed = [t.draw_word(), t.draw_word(), t.draw_word(), t.draw_word()];
        if !pow_ok(&seed, proof.pow_nonce, params.pow_bits) {
            return Err(ZkBaseFoldError::Pow);
        }
        t.absorb_word(b"zkbf/pow", proof.pow_nonce);
    } else if proof.pow_nonce != 0 {
        return Err(ZkBaseFoldError::Shape);
    }
    let queries = sample_distinct_queries(params.core(), t);

    verify_core(
        params,
        commitment,
        claims,
        proof,
        alpha_batch,
        &delta,
        eta_tr,
        gamma,
        &fold_challenges,
        &queries,
    )
}

// ================================================================================================
// Unified Slab Trace-Bit-Packing over Disjoint-Coset Interleaved ZK BaseFold
// ================================================================================================

fn validate_trace_basefold_inputs(
    params: &ZkBaseFoldTraceParams,
    z: &[BinExt],
    extra_queries: &[TraceLinearQuery],
) -> Result<bool, ZkBaseFoldError> {
    let has_top = if z.len() == params.bit_vars {
        if params.blind_words != 0 {
            return Err(ZkBaseFoldError::Shape);
        }
        false
    } else if z.len() == params.bit_vars + 1 {
        true
    } else {
        return Err(ZkBaseFoldError::Shape);
    };
    for q in extra_queries {
        if q.mask_terms.iter().any(|&(slot, _)| slot >= params.num_masks) {
            return Err(ZkBaseFoldError::Shape);
        }
    }
    Ok(has_top)
}

fn bind_trace_basefold_statement(
    params: &ZkBaseFoldTraceParams,
    commitment: &ZkBaseFoldCommitment,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    t: &mut BinTranscript,
) {
    t.absorb_header(b"zkbf-trace/params", &params.descriptor());
    commitment.root.absorb_into(t, b"zkbf-trace/root0");
    t.absorb_ext(b"zkbf-trace/z", z);
    t.absorb_ext(b"zkbf-trace/mu-blind", &[mu_blind]);
    t.absorb_count(b"zkbf-trace/num-extra", extra_queries.len());
    for q in extra_queries {
        t.absorb_ext(b"zkbf-trace/extra-p", &[q.p_otp_coeff, q.value]);
        let mut buf = Vec::with_capacity(1 + 6 * q.mask_terms.len());
        buf.push(q.mask_terms.len() as u64);
        for &(slot, coeff) in &q.mask_terms {
            buf.push(slot as u64);
            buf.extend(coeff.0.iter().map(|c| c.0));
        }
        t.absorb_words(b"zkbf-trace/extra-terms", &buf);
    }
}

#[allow(clippy::too_many_arguments)]
fn build_dense_trace_weight_and_target(
    params: &ZkBaseFoldTraceParams,
    z: &[BinExt],
    has_top: bool,
    mu_blind: BinExt,
    u_trace: &[GF2_64; 320],
    delta: &[BinExt; 320],
    a_trace: BinExt,
    eta_tr: BinExt,
    eta_masks: BinExt,
    extra_queries: &[TraceLinearQuery],
) -> (Vec<BinExt>, BinExt) {
    let gamma_tr: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());
    let mut gamma_scaled = [BinExt::ZERO; 320];
    scale_slice(eta_tr, &gamma_tr, &mut gamma_scaled);

    let eq_lo = eq_table(&z[..6]);
    let z_hi = &z[6..params.bit_vars];
    let (scale_data, scale_blind) = if has_top {
        let z_top = z[params.bit_vars];
        (BinExt::ONE ^ z_top, z_top)
    } else {
        (BinExt::ONE, BinExt::ZERO)
    };

    let mut w_total = vec![BinExt::ZERO; 1usize << params.code_word_vars];
    let data_len = params.data_words();

    if eta_tr != BinExt::ZERO {
        let eq_hi = StreamingEq::new(z_hi);
        if scale_data != BinExt::ZERO {
            let eq_lo_data: Vec<BinExt> = eq_lo.iter().map(|&e| scale_data * e).collect();
            let psi_data = PhiLut::new(&build_psi_images(&eq_lo_data, &gamma_scaled));
            let lo_len = eq_hi.lo_len();
            let lo_vars = eq_hi.lo_vars();
            let lo_tab = eq_hi.lo_table();
            let data_dst = &mut w_total[..data_len];
            par::for_each_aligned_chunk_mut(data_dst, lo_len, 4, |start, chunk| {
                let mut scaled = vec![BinExt::ZERO; lo_len];
                for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
                    let blk_s = eq_hi.block_scale((start >> lo_vars) + sub_idx);
                    if blk_s == BinExt::ZERO {
                        continue;
                    }
                    scale_slice(blk_s, lo_tab, &mut scaled);
                    psi_data.apply_xor_slice(&scaled, sub);
                }
            });
        }
        if params.blind_words > 0 && scale_blind != BinExt::ZERO {
            let eq_lo_blind: Vec<BinExt> = eq_lo.iter().map(|&e| scale_blind * e).collect();
            let psi_blind = PhiLut::new(&build_psi_images(&eq_lo_blind, &gamma_scaled));
            let off_blind = params.off_blind();
            for y in 0..params.blind_words {
                let ey = eq_hi.eval_at(y);
                if ey != BinExt::ZERO {
                    w_total[off_blind + y] ^= psi_blind.apply(ey);
                }
            }
        }
    }

    // Eq 1 (weight 1) + Eq 2 (weight eta_tr) on `t_trace`, `r_trace`, `b_trace`, `p_otp`.
    let off_t = params.off_t();
    for k in 0..320 {
        w_total[off_t + k] ^= delta[k] ^ gamma_scaled[k];
    }
    let off_r = params.off_r();
    accumulate_ext_limbs(&mut w_total[off_r..off_r + 5], BinExt::ONE);
    let off_b = params.off_b();
    accumulate_ext_limbs(&mut w_total[off_b..off_b + 5], eta_tr);

    let alpha = dual_basis();
    let off_p = params.off_p();
    for limb in 0..5 {
        let mut acc = BinExt::ZERO;
        for b in 0..64 {
            acc ^= gamma_tr[64 * limb + b].mul_gf64(alpha[b]);
        }
        w_total[off_p + limb] ^= eta_tr * acc;
    }

    let rho = trace_one_elem();
    let mut s2 = a_trace.square();
    for k in 0..320 {
        let rhs_k = if mu_blind.bit(k) == 1 { u_trace[k] ^ rho } else { u_trace[k] };
        s2 ^= gamma_tr[k].mul_gf64(rhs_k);
    }
    let mut s_total = a_trace ^ (eta_tr * s2);

    // Eq 3 (weight `eta_tr^2`, batched by powers of `eta_masks`) on `(p_otp, mask_bank)`.
    let off_masks = params.off_masks();
    let mut weight = eta_tr.square();
    for q in extra_queries {
        if q.p_otp_coeff != BinExt::ZERO {
            accumulate_ext_limbs(&mut w_total[off_p..off_p + 5], weight * q.p_otp_coeff);
        }
        for &(slot, coeff) in &q.mask_terms {
            if coeff != BinExt::ZERO {
                let m_off = off_masks + 5 * slot;
                accumulate_ext_limbs(&mut w_total[m_off..m_off + 5], weight * coeff);
            }
        }
        s_total ^= weight * q.value;
        weight *= eta_masks;
    }

    debug_assert!(w_total[params.pad_range()].iter().all(|&x| x == BinExt::ZERO));
    (w_total, s_total)
}

/// Evaluate the folded slab trace weight `W_total(fold_challenges, .)` on the remaining
/// `2^final_vars` hypercube entries in polylogarithmic verifier time (`O((360 + |mask_terms|) * m)`).
#[allow(clippy::too_many_arguments)]
fn eval_folded_trace_weight_and_target(
    params: &ZkBaseFoldTraceParams,
    z: &[BinExt],
    has_top: bool,
    mu_blind: BinExt,
    u_trace: &[GF2_64; 320],
    delta: &[BinExt; 320],
    a_trace: BinExt,
    eta_tr: BinExt,
    eta_masks: BinExt,
    extra_queries: &[TraceLinearQuery],
    fold_challenges: &[BinExt],
) -> (Vec<BinExt>, BinExt) {
    let total_folds = params.total_folds();
    let gamma_tr: [BinExt; 320] = core::array::from_fn(|k| delta[k].square());
    let mut gamma_scaled = [BinExt::ZERO; 320];
    scale_slice(eta_tr, &gamma_tr, &mut gamma_scaled);

    let eq_lo = eq_table(&z[..6]);
    let z_hi = &z[6..params.bit_vars];
    let (scale_data, scale_blind) = if has_top {
        let z_top = z[params.bit_vars];
        (BinExt::ONE ^ z_top, z_top)
    } else {
        (BinExt::ONE, BinExt::ZERO)
    };

    let mut w_final = vec![BinExt::ZERO; 1usize << params.final_vars];

    if eta_tr != BinExt::ZERO && scale_data != BinExt::ZERO {
        let eq_lo_data: Vec<BinExt> = eq_lo.iter().map(|&e| scale_data * e).collect();
        let psi_img = build_psi_images(&eq_lo_data, &gamma_scaled);
        let frob = FrobLinearCoeffs::from_basis_images(&psi_img);
        frob.accumulate_folded(fold_challenges, z_hi, &mut w_final);
    }

    let lo_mask = (1usize << total_folds) - 1;
    let mut fold_sparse = |idx: usize, coeff: BinExt| {
        if coeff != BinExt::ZERO {
            let hi = idx >> total_folds;
            let lo = idx & lo_mask;
            w_final[hi] ^= coeff * eq_at_index(fold_challenges, lo);
        }
    };

    if eta_tr != BinExt::ZERO && params.blind_words > 0 && scale_blind != BinExt::ZERO {
        let eq_lo_blind: Vec<BinExt> = eq_lo.iter().map(|&e| scale_blind * e).collect();
        let psi_blind = PhiLut::new(&build_psi_images(&eq_lo_blind, &gamma_scaled));
        let eq_hi = StreamingEq::new(z_hi);
        let off_blind = params.off_blind();
        for y in 0..params.blind_words {
            let ey = eq_hi.eval_at(y);
            if ey != BinExt::ZERO {
                fold_sparse(off_blind + y, psi_blind.apply(ey));
            }
        }
    }

    let off_t = params.off_t();
    for k in 0..320 {
        fold_sparse(off_t + k, delta[k] ^ gamma_scaled[k]);
    }
    let mut r_limb_w = BinExt::ONE;
    for limb in 0..5 {
        fold_sparse(params.off_r() + limb, r_limb_w);
        r_limb_w = r_limb_w.mul_y();
    }
    let mut b_limb_w = eta_tr;
    for limb in 0..5 {
        fold_sparse(params.off_b() + limb, b_limb_w);
        b_limb_w = b_limb_w.mul_y();
    }

    let alpha = dual_basis();
    let off_p = params.off_p();
    for limb in 0..5 {
        let mut acc = BinExt::ZERO;
        for b in 0..64 {
            acc ^= gamma_tr[64 * limb + b].mul_gf64(alpha[b]);
        }
        fold_sparse(off_p + limb, eta_tr * acc);
    }

    let rho = trace_one_elem();
    let mut s2 = a_trace.square();
    for k in 0..320 {
        let rhs_k = if mu_blind.bit(k) == 1 { u_trace[k] ^ rho } else { u_trace[k] };
        s2 ^= gamma_tr[k].mul_gf64(rhs_k);
    }
    let mut s_total = a_trace ^ (eta_tr * s2);

    let off_masks = params.off_masks();
    let mut weight = eta_tr.square();
    for q in extra_queries {
        if q.p_otp_coeff != BinExt::ZERO {
            let mut pw = weight * q.p_otp_coeff;
            for limb in 0..5 {
                fold_sparse(off_p + limb, pw);
                pw = pw.mul_y();
            }
        }
        for &(slot, coeff) in &q.mask_terms {
            if coeff != BinExt::ZERO {
                let mut mw = weight * coeff;
                let m_off = off_masks + 5 * slot;
                for limb in 0..5 {
                    fold_sparse(m_off + limb, mw);
                    mw = mw.mul_y();
                }
            }
        }
        s_total ^= weight * q.value;
        weight *= eta_masks;
    }

    (w_final, s_total)
}

/// Commit packed bit-table words, optional sparse `b = 1` blinding prefix, trace masks, `(r, r^2)`,
/// `p_otp`, and `mask_bank` values in ONE unified Disjoint-Coset Interleaved ZK BaseFold tree.
pub fn commit_zk_basefold_trace(
    params: &ZkBaseFoldTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
) -> Result<(ZkBaseFoldCommitment, ZkBaseFoldTraceState), ZkBaseFoldError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(ZkBaseFoldError::Shape);
    }
    if data_words.len() != params.data_words()
        || blind_words.len() != params.blind_words
        || mask_bank.len() != params.num_masks
    {
        return Err(ZkBaseFoldError::Size);
    }

    let mut trace = crate::pcs::PhaseTrace::start();
    let t_trace: [GF2_64; 320] = core::array::from_fn(|_| GF2_64(rng.next_u64()));
    let r_trace = next_ext(rng);
    let mut b_trace = r_trace.square();
    let p_otp = next_ext(rng);

    let n_words = 1usize << params.code_word_vars;
    let mut p_m = vec![GF2_64::ZERO; n_words];
    for (slot, &w) in p_m[..data_words.len()].iter_mut().zip(data_words) {
        *slot = GF2_64(w);
    }
    for (slot, &w) in p_m[params.off_blind()..params.off_blind() + blind_words.len()]
        .iter_mut()
        .zip(blind_words)
    {
        *slot = GF2_64(w);
    }
    p_m[params.off_t()..params.off_t() + 320].copy_from_slice(&t_trace);
    p_m[params.off_r()..params.off_r() + 5].copy_from_slice(&r_trace.0);
    p_m[params.off_b()..params.off_b() + 5].copy_from_slice(&b_trace.0);
    zeroize_val(&mut b_trace, BinExt::ZERO);
    p_m[params.off_p()..params.off_p() + 5].copy_from_slice(&p_otp.0);
    let off_masks = params.off_masks();
    for (i, m) in mask_bank.iter().enumerate() {
        p_m[off_masks + 5 * i..off_masks + 5 * (i + 1)].copy_from_slice(&m.0);
    }
    for slot in &mut p_m[params.pad_range()] {
        *slot = GF2_64(rng.next_u64());
    }

    trace.lap(format_args!("zkbf commit: P_M, 2^{} words", params.code_word_vars));
    let omega = sample_exts_bulk(n_words, rng);
    trace.lap(format_args!("zkbf commit: omega"));

    // `Enc(omega)` limb by limb, then `Enc(P_M)`, so no two encodings' work buffers coexist.
    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let mut code_omega: [Vec<GF2_64>; 5] = core::array::from_fn(|limb| coset_limb_code_of_message(&omega, limb, params.d0(), &dom));
    trace.lap(format_args!("zkbf commit: Enc(omega), 5 limbs onto 2^{} points", params.d0()));
    let mut copy_m = p_m.clone();
    let code_m = coset_code_of_message_gf64(&mut copy_m, params.d0(), &dom);
    zeroize_slice(&mut copy_m, GF2_64::ZERO);
    drop(copy_m);
    trace.lap(format_args!("zkbf commit: Enc(P_M)"));

    let w0 = 1usize << params.fold_schedule[0];
    let num_fibers = code_m.len() / w0;
    let salt_len = params.salt_bytes;
    let mut salts = vec![0u8; num_fibers * salt_len];
    rng.fill(&mut salts);
    trace.lap(format_args!("zkbf commit: salts"));

    let profile = params.profile;
    let tree0 = ZkMerkleTree::from_stage0_leaves(profile, &code_m, OmegaCode::Limbs(&code_omega), &salts, w0, salt_len);
    let commitment = ZkBaseFoldCommitment { profile, root: tree0.root() };
    trace.lap(format_args!("zkbf commit: stage-0 tree, 2^{} leaves", params.d0() - params.fold_schedule[0]));
    // `Enc(omega)` is a function of `omega`; the opening re-encodes the parts it needs.
    for c in &mut code_omega {
        zeroize_slice(c, GF2_64::ZERO);
    }
    drop(code_omega);
    Ok((
        commitment,
        ZkBaseFoldTraceState {
            params: params.clone(),
            commitment,
            data_words: data_words.to_vec(),
            blind_words: blind_words.to_vec(),
            t_trace,
            r_trace,
            p_otp,
            p_m,
            omega,
            code_m,
            salts,
            tree0,
        },
    ))
}

/// Open `m~(z) ^ p_otp = mu_blind` together with `extra_queries` on `(p_otp, mask_bank)` in ONE
/// Disjoint-Coset Interleaved ZK BaseFold opening. Consumes and zeroizes `state`.
pub fn open_zk_basefold_trace(
    state: ZkBaseFoldTraceState,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    t: &mut BinTranscript,
) -> Result<ZkBaseFoldProof, ZkBaseFoldError> {
    let params = &state.params;
    let mut trace = crate::pcs::PhaseTrace::start();
    let has_top = validate_trace_basefold_inputs(params, z, extra_queries)?;
    bind_trace_basefold_statement(params, &state.commitment, z, mu_blind, extra_queries, t);

    let eq_lo = eq_table(&z[..6]);
    let z_hi = &z[6..params.bit_vars];
    let (scale_data, scale_blind) = if has_top {
        let z_top = z[params.bit_vars];
        (BinExt::ONE ^ z_top, z_top)
    } else {
        (BinExt::ONE, BinExt::ZERO)
    };

    let mut lane_vals = if scale_data != BinExt::ZERO {
        let mut s = lanes(&state.data_words, z_hi);
        for slot in &mut s {
            *slot *= scale_data;
        }
        s
    } else {
        [BinExt::ZERO; 64]
    };
    accumulate_blind_lanes_ct(&mut lane_vals, &state.blind_words, z_hi, scale_blind);

    let mut s_vals = [GF2_64::ZERO; 320];
    accumulate_trace_sums(&mut s_vals, &eq_lo, &lane_vals);
    zeroize_slice(&mut lane_vals, BinExt::ZERO);

    let alpha = dual_basis();
    let rho = trace_one_elem();
    let mut u_trace = [GF2_64::ZERO; 320];
    for k in 0..320 {
        let ck_rho = if mu_blind.bit(k) == 1 { rho } else { GF2_64::ZERO };
        let tk = state.t_trace[k];
        u_trace[k] = s_vals[k] ^ (alpha[k % 64] * state.p_otp.0[k / 64]) ^ ck_rho ^ tk.square() ^ tk;
        if u_trace[k].trace_fast() != 0 {
            zeroize_slice(&mut s_vals, GF2_64::ZERO);
            return Err(ZkBaseFoldError::TraceNonZero);
        }
    }
    zeroize_slice(&mut s_vals, GF2_64::ZERO);
    t.absorb_gf64(b"zkbf-trace/u-trace", &u_trace);
    trace.lap(format_args!("zkbf open: trace-zero values"));

    let delta_vec = t.challenge_exts(320);
    let delta: [BinExt; 320] = core::array::from_fn(|k| delta_vec[k]);
    let a_trace = state.r_trace ^ dot_gf64(&delta, &state.t_trace);
    t.absorb_ext(b"zkbf-trace/a-trace", &[a_trace]);

    let eta_tr = t.challenge_ext();
    let eta_masks = t.challenge_ext();
    let (w_hyp, _s_total) = build_dense_trace_weight_and_target(
        params,
        z,
        has_top,
        mu_blind,
        &u_trace,
        &delta,
        a_trace,
        eta_tr,
        eta_masks,
        extra_queries,
    );

    trace.lap(format_args!("zkbf open: dense weight"));
    let mask_claim = dot(&state.omega, &w_hyp);
    t.absorb_ext(b"zkbf-trace/mask-claim", &[mask_claim]);
    let gamma = sample_nonzero_ext(t);
    let one_plus_gamma = BinExt::ONE ^ gamma;

    let mut p_gamma = vec![BinExt::ZERO; state.p_m.len()];
    par::for_each_chunk_mut(&mut p_gamma, 1 << 12, |off, chunk| {
        lerp_gf64_ext_slice(
            one_plus_gamma,
            &state.p_m[off..off + chunk.len()],
            gamma,
            &state.omega[off..off + chunk.len()],
            chunk,
        );
    });

    // `Enc(P^gamma)` is never held whole: folding a codeword at `r` is encoding the folded message
    // on the next domain, so the first fold is `Enc_1(fold(P^gamma, r))`, half a re-encoding.
    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let first_fold = |p_folded: &[BinExt]| -> Vec<BinExt> {
        let mut coeffs = p_folded.to_vec();
        xor_transform_ext(&mut coeffs);
        let code = coset_additive_fft_ext(&coeffs, params.d0() - 1, &dom, 1);
        zeroize_slice(&mut coeffs, BinExt::ZERO);
        code
    };
    trace.lap(format_args!("zkbf open: mask claim, P^gamma"));
    let mut driver = FoldDriver::Transcript(t);
    let (fold_sumcheck, inner_roots, final_coeffs, pow_nonce, queries, inner) =
        run_basefold_fold_and_inner(params.core(), p_gamma, w_hyp, Stage0Code::Lazy(&first_fold), &dom, &mut driver);
    trace.lap(format_args!("zkbf open: fold sum-check, inner stages, grinding, queries"));

    let w0 = 1usize << params.fold_schedule[0];
    let salt_len = params.salt_bytes;
    let mut fibers_m = Vec::with_capacity(queries.len() * w0);
    let mut opened_salts = Vec::with_capacity(queries.len() * salt_len);
    for &q in &queries {
        fibers_m.extend_from_slice(&state.code_m[q * w0..(q + 1) * w0]);
        opened_salts.extend_from_slice(&state.salts[q * salt_len..(q + 1) * salt_len]);
    }
    let mut fibers_omega = vec![BinExt::ZERO; queries.len() * w0];
    for limb in 0..5 {
        let mut c = coset_limb_fibers_of_message(&state.omega, limb, params.d0(), &dom, &queries, w0);
        for (slot, &x) in fibers_omega.iter_mut().zip(&c) {
            slot.0[limb] = x;
        }
        zeroize_slice(&mut c, GF2_64::ZERO);
    }
    trace.lap(format_args!("zkbf open: stage-0 fibers of Enc(omega)"));
    let stage0 = ZkBaseFoldStage0Opening {
        fibers_m,
        fibers_omega,
        salts: opened_salts,
        siblings: state.tree0.open(&queries),
    };
    trace.lap(format_args!("zkbf open: stage-0 siblings"));

    Ok(ZkBaseFoldProof {
        profile: params.profile,
        u_trace,
        a_trace,
        mask_claim,
        fold_sumcheck,
        inner_roots,
        final_coeffs,
        pow_nonce,
        stage0,
        inner,
    })
}

/// Verify a unified slab trace-bit-packing Disjoint-Coset Interleaved ZK BaseFold opening in
/// polylogarithmic verifier time.
pub fn verify_zk_basefold_trace(
    params: &ZkBaseFoldTraceParams,
    commitment: &ZkBaseFoldCommitment,
    z: &[BinExt],
    mu_blind: BinExt,
    extra_queries: &[TraceLinearQuery],
    proof: &ZkBaseFoldProof,
    t: &mut BinTranscript,
) -> Result<(), ZkBaseFoldError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(ZkBaseFoldError::Shape);
    }
    check_proof_shape_core(params.core(), commitment, proof)?;
    let has_top = validate_trace_basefold_inputs(params, z, extra_queries)?;
    bind_trace_basefold_statement(params, commitment, z, mu_blind, extra_queries, t);

    if proof.u_trace.iter().any(|u| u.trace_fast() != 0) {
        return Err(ZkBaseFoldError::TraceNonZero);
    }
    t.absorb_gf64(b"zkbf-trace/u-trace", &proof.u_trace);
    let delta_vec = t.challenge_exts(320);
    let delta: [BinExt; 320] = core::array::from_fn(|k| delta_vec[k]);
    t.absorb_ext(b"zkbf-trace/a-trace", &[proof.a_trace]);
    let eta_tr = t.challenge_ext();
    let eta_masks = t.challenge_ext();

    t.absorb_ext(b"zkbf-trace/mask-claim", &[proof.mask_claim]);
    let gamma = sample_nonzero_ext(t);

    let mut fold_challenges = Vec::with_capacity(params.total_folds());
    let mut sc_idx = 0usize;
    let n_stages = params.fold_schedule.len();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            t.absorb_ext(b"zkbf/fold-sc", &proof.fold_sumcheck[sc_idx]);
            fold_challenges.push(t.challenge_ext());
            sc_idx += 1;
        }
        if stage_idx + 1 < n_stages {
            proof.inner_roots[stage_idx].absorb_into(t, b"zkbf/inner-root");
        }
    }
    t.absorb_ext(b"zkbf/final", &proof.final_coeffs);

    if params.pow_bits > 0 {
        let seed = [t.draw_word(), t.draw_word(), t.draw_word(), t.draw_word()];
        if !pow_ok(&seed, proof.pow_nonce, params.pow_bits) {
            return Err(ZkBaseFoldError::Pow);
        }
        t.absorb_word(b"zkbf/pow", proof.pow_nonce);
    } else if proof.pow_nonce != 0 {
        return Err(ZkBaseFoldError::Shape);
    }
    let queries = sample_distinct_queries(params.core(), t);

    let (w_final, s_total) = eval_folded_trace_weight_and_target(
        params,
        z,
        has_top,
        mu_blind,
        &proof.u_trace,
        &delta,
        proof.a_trace,
        eta_tr,
        eta_masks,
        extra_queries,
        &fold_challenges,
    );
    verify_basefold_after_weight(
        params.core(),
        commitment,
        proof,
        &w_final,
        s_total,
        gamma,
        &fold_challenges,
        &queries,
    )
}

// ================================================================================================
// Interactive Honest-Verifier Model & Explicit Exact HVZK Simulator
// ================================================================================================

/// Explicit public verifier coins for the interactive protocol and exact HVZK simulator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HvzkCoins {
    pub alpha_batch: BinExt,
    pub delta: [BinExt; 320],
    pub eta_tr: BinExt,
    /// Interleaved mask-fold challenge (`!= 0`).
    pub gamma: BinExt,
    pub fold_challenges: Vec<BinExt>,
    /// Sorted, strictly increasing distinct stage-0 fiber indices (`len == params.queries`).
    pub query_fibers: Vec<usize>,
}

impl HvzkCoins {
    /// Sample fresh uniform public-coin verifier challenges for `params`.
    pub fn random(params: &ZkBaseFoldParams, rng: &mut XofRng) -> Self {
        let alpha_batch = next_ext(rng);
        let delta = core::array::from_fn(|_| next_ext(rng));
        let eta_tr = next_ext(rng);
        let gamma = loop {
            let g = next_ext(rng);
            if g != BinExt::ZERO {
                break g;
            }
        };
        let fold_challenges = (0..params.total_folds()).map(|_| next_ext(rng)).collect();
        let top_bits = params.d0() - params.fold_schedule[0];
        let mask = (1u64 << top_bits) - 1;
        let mut seen = BTreeSet::new();
        while seen.len() < params.queries {
            seen.insert((rng.next_u64() & mask) as usize);
        }
        Self {
            alpha_batch,
            delta,
            eta_tr,
            gamma,
            fold_challenges,
            query_fibers: seen.into_iter().collect(),
        }
    }
}

/// Interactive honest prover driven by explicit verifier coins `coins` (used to directly compare
/// the real prover distribution against [`simulate_zk_basefold_transcript`]). Consumes and zeroizes `state`.
pub fn open_zk_basefold_interactive(
    state: ZkBaseFoldProverState,
    claims: &[(Vec<BinExt>, BinExt)],
    coins: &HvzkCoins,
) -> Result<ZkBaseFoldProof, ZkBaseFoldError> {
    let params = &state.params;
    if claims.is_empty()
        || claims.len() > 1024
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(ZkBaseFoldError::Claims);
    }
    if coins.gamma == BinExt::ZERO {
        return Err(ZkBaseFoldError::ZeroChallenge);
    }
    if coins.fold_challenges.len() != params.total_folds()
        || coins.query_fibers.len() != params.queries
        || coins.query_fibers.windows(2).any(|w| w[0] >= w[1])
    {
        return Err(ZkBaseFoldError::Shape);
    }

    let mut s_vals = [GF2_64::ZERO; 320];
    let mut s_claim = BinExt::ZERO;
    let mut alpha_pow = BinExt::ONE;
    for (z, v) in claims {
        s_claim ^= alpha_pow * *v;
        if alpha_pow != BinExt::ZERO {
            let mut eq_lo = eq_table(&z[..6]);
            for slot in &mut eq_lo {
                *slot *= alpha_pow;
            }
            let lane_vals = lanes(&state.data_words, &z[6..]);
            accumulate_trace_sums(&mut s_vals, &eq_lo, &lane_vals);
        }
        alpha_pow *= coins.alpha_batch;
    }

    let rho = trace_one_elem();
    let mut u_trace = [GF2_64::ZERO; 320];
    for k in 0..320 {
        let ck_rho = if s_claim.bit(k) == 1 { rho } else { GF2_64::ZERO };
        let tk = state.t_trace[k];
        u_trace[k] = s_vals[k] ^ ck_rho ^ tk.square() ^ tk;
        if u_trace[k].trace_fast() != 0 {
            zeroize_slice(&mut s_vals, GF2_64::ZERO);
            return Err(ZkBaseFoldError::TraceNonZero);
        }
    }
    zeroize_slice(&mut s_vals, GF2_64::ZERO);

    let a_trace = state.r_trace ^ dot_gf64(&coins.delta, &state.t_trace);
    let (w_hyp, _s_total) = build_dense_weight_and_target(
        params,
        claims,
        coins.alpha_batch,
        &u_trace,
        &coins.delta,
        a_trace,
        coins.eta_tr,
    );
    let mask_claim = dot(&state.omega, &w_hyp);
    let one_plus_gamma = BinExt::ONE ^ coins.gamma;

    let p_gamma: Vec<BinExt> = par::map_range(state.p_m.len(), 1 << 12, |i| {
        one_plus_gamma.mul_gf64(state.p_m[i]) ^ (coins.gamma * state.omega[i])
    });
    let code_gamma: Vec<BinExt> = par::map_range(state.code_m.len(), 1 << 12, |i| {
        one_plus_gamma.mul_gf64(state.code_m[i]) ^ (coins.gamma * state.code_omega[i])
    });

    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let mut driver = FoldDriver::Fixed {
        challenges: &coins.fold_challenges,
        queries: &coins.query_fibers,
        idx: 0,
    };
    let (fold_sumcheck, inner_roots, final_coeffs, pow_nonce, queries, inner) =
        run_basefold_fold_and_inner(params.core(), p_gamma, w_hyp, Stage0Code::Dense(code_gamma), &dom, &mut driver);

    let w0 = 1usize << params.fold_schedule[0];
    let salt_len = params.salt_bytes;
    let mut fibers_m = Vec::with_capacity(queries.len() * w0);
    let mut fibers_omega = Vec::with_capacity(queries.len() * w0);
    let mut opened_salts = Vec::with_capacity(queries.len() * salt_len);
    for &q in &queries {
        fibers_m.extend_from_slice(&state.code_m[q * w0..(q + 1) * w0]);
        fibers_omega.extend_from_slice(&state.code_omega[q * w0..(q + 1) * w0]);
        opened_salts.extend_from_slice(&state.salts[q * salt_len..(q + 1) * salt_len]);
    }
    let stage0 = ZkBaseFoldStage0Opening {
        fibers_m,
        fibers_omega,
        salts: opened_salts,
        siblings: state.tree0.open(&queries),
    };

    Ok(ZkBaseFoldProof {
        profile: params.profile,
        u_trace,
        a_trace,
        mask_claim,
        fold_sumcheck,
        inner_roots,
        final_coeffs,
        pow_nonce,
        stage0,
        inner,
    })
}

/// Interactive verifier corresponding to [`open_zk_basefold_interactive`] and
/// [`simulate_zk_basefold_transcript`].
pub fn verify_zk_basefold_interactive(
    params: &ZkBaseFoldParams,
    commitment: &ZkBaseFoldCommitment,
    claims: &[(Vec<BinExt>, BinExt)],
    coins: &HvzkCoins,
    proof: &ZkBaseFoldProof,
) -> Result<(), ZkBaseFoldError> {
    check_proof_shape(params, commitment, proof)?;
    if claims.is_empty()
        || claims.len() > 1024
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(ZkBaseFoldError::Claims);
    }
    if coins.fold_challenges.len() != params.total_folds() {
        return Err(ZkBaseFoldError::Shape);
    }
    verify_core(
        params,
        commitment,
        claims,
        proof,
        coins.alpha_batch,
        &coins.delta,
        coins.eta_tr,
        coins.gamma,
        &coins.fold_challenges,
        &coins.query_fibers,
    )
}

/// Explicit **Exact HVZK Simulator** for Disjoint-Coset Interleaved ZK BaseFold.
///
/// Given ONLY the public `(params, claims, coins)` and fresh randomness `rng` (ZERO access to the
/// witness bit-table `M`), synthesizes a verifier-accepting `(commitment, proof)` whose transcript
/// distribution is **identically distributed** to the real prover (exact zero statistical distance
/// conditioned on `coins.gamma != 0`; in the random-oracle model unopened leaves carry uniform
/// digests indistinguishable from salted leaf hashes):
///
/// 1. Sample `u_trace[0..320]` uniformly from `ker(Tr)` and `a_trace` uniformly from `BinExt`.
/// 2. Sample the folded virtual oracle `P^gamma` uniformly over `BinExt^(2^m)` and set
///    `mask_claim = gamma^-1 * (<P^gamma, W_total> + (1 + gamma) * s_total)`.
/// 3. Run the honest BaseFold folding phase on `P^gamma` to produce `fold_sumcheck`, `inner_roots`,
///    `final_coeffs`, and `inner`.
/// 4. Sample opened stage-0 `fibers_m` uniformly over `GF2_64` (justified by Disjoint-Coset
///    Upper-Subcube Pad Independence), and set
///    `fibers_omega = gamma^-1 * (Enc_coset(P^gamma) + (1 + gamma) * fibers_m)`.
pub fn simulate_zk_basefold_transcript(
    params: &ZkBaseFoldParams,
    claims: &[(Vec<BinExt>, BinExt)],
    coins: &HvzkCoins,
    rng: &mut XofRng,
) -> Result<(ZkBaseFoldCommitment, ZkBaseFoldProof), ZkBaseFoldError> {
    let canonical = params.canonical()?;
    if *params != canonical {
        return Err(ZkBaseFoldError::Shape);
    }
    if claims.is_empty()
        || claims.len() > 1024
        || claims.iter().any(|(z, _)| z.len() != params.bit_vars)
    {
        return Err(ZkBaseFoldError::Claims);
    }
    if coins.gamma == BinExt::ZERO {
        return Err(ZkBaseFoldError::ZeroChallenge);
    }
    let f0 = params.fold_schedule[0];
    let num_fibers = 1usize << (params.d0() - f0);
    if coins.fold_challenges.len() != params.total_folds()
        || coins.query_fibers.len() != params.queries
        || coins.query_fibers.windows(2).any(|w| w[0] >= w[1])
        || coins.query_fibers.iter().any(|&q| q >= num_fibers)
    {
        return Err(ZkBaseFoldError::Shape);
    }

    let u_trace: [GF2_64; 320] = core::array::from_fn(|_| sample_trace_zero(rng));
    let a_trace = next_ext(rng);

    let (w_hyp, s_total) = build_dense_weight_and_target(
        params,
        claims,
        coins.alpha_batch,
        &u_trace,
        &coins.delta,
        a_trace,
        coins.eta_tr,
    );

    let n_words = 1usize << params.code_word_vars;
    let p_gamma: Vec<BinExt> = (0..n_words).map(|_| next_ext(rng)).collect();
    let one_plus_gamma = BinExt::ONE ^ coins.gamma;
    let gamma_inv = coins.gamma.inverse();
    let mask_claim = gamma_inv * (dot(&p_gamma, &w_hyp) ^ (one_plus_gamma * s_total));

    let mut coeffs_gamma = p_gamma.clone();
    xor_transform_ext(&mut coeffs_gamma);
    let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
    let code_gamma = coset_additive_fft_ext(&coeffs_gamma, params.d0(), &dom, 0);

    let mut driver = FoldDriver::Fixed {
        challenges: &coins.fold_challenges,
        queries: &coins.query_fibers,
        idx: 0,
    };
    let (fold_sumcheck, inner_roots, final_coeffs, pow_nonce, queries, inner) =
        run_basefold_fold_and_inner(
            params.core(),
            p_gamma,
            w_hyp,
            Stage0Code::Dense(code_gamma.clone()),
            &dom,
            &mut driver,
        );

    let w0 = 1usize << f0;
    let salt_len = params.salt_bytes;
    let mut fibers_m = Vec::with_capacity(queries.len() * w0);
    let mut fibers_omega = Vec::with_capacity(queries.len() * w0);
    let mut opened_salts = Vec::with_capacity(queries.len() * salt_len);

    // Pre-generate uniform digests for all leaves, then overwrite opened leaves with simulated
    // `(fibers_m, fibers_omega, salt)` digests so Merkle paths match identically.
    let profile = params.profile;
    let mut sim_leaves: Vec<ZkDigest> = (0..num_fibers)
        .map(|_| match profile {
            BinZkProfile::Everyday80 => {
                let mut d = [0u8; DIGEST32_BYTES];
                for c in d.chunks_exact_mut(8) {
                    c.copy_from_slice(&rng.next_u64().to_le_bytes());
                }
                ZkDigest::D32(d)
            }
            BinZkProfile::Standard128 => {
                let mut d = [0u8; BIN_DIGEST_BYTES];
                for c in d.chunks_exact_mut(8) {
                    c.copy_from_slice(&rng.next_u64().to_le_bytes());
                }
                ZkDigest::D48(d)
            }
        })
        .collect();

    for &q in &queries {
        let mut fm = Vec::with_capacity(w0);
        let mut fo = Vec::with_capacity(w0);
        let mut salt = vec![0u8; salt_len];
        for c in salt.chunks_exact_mut(8) {
            c.copy_from_slice(&rng.next_u64().to_le_bytes());
        }
        for off in 0..w0 {
            let xm = GF2_64(rng.next_u64());
            let cg = code_gamma[q * w0 + off];
            let xo = gamma_inv * (cg ^ one_plus_gamma.mul_gf64(xm));
            fm.push(xm);
            fo.push(xo);
        }
        sim_leaves[q] = hash_stage0_leaf(profile, q as u64, &fm, &fo, &salt);
        fibers_m.extend_from_slice(&fm);
        fibers_omega.extend_from_slice(&fo);
        opened_salts.extend_from_slice(&salt);
    }

    let tree0 = ZkMerkleTree::from_leaves(profile, 0, num_fibers, |j| sim_leaves[j]);
    let commitment = ZkBaseFoldCommitment { profile, root: tree0.root() };
    let stage0 = ZkBaseFoldStage0Opening {
        fibers_m,
        fibers_omega,
        salts: opened_salts,
        siblings: tree0.open(&queries),
    };

    Ok((
        commitment,
        ZkBaseFoldProof {
            profile,
            u_trace,
            a_trace,
            mask_claim,
            fold_sumcheck,
            inner_roots,
            final_coeffs,
            pow_nonce,
            stage0,
            inner,
        },
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::{mle_eval_bits, mle_eval_gf64};
    use crate::zk_ligero::{ZkTraceParams, commit_trace, open_trace};

    /// Exact `GF(2^64)` row-rank of an `r x c` matrix via Gaussian elimination.
    fn gf64_matrix_rank(mut mat: Vec<Vec<GF2_64>>) -> usize {
        if mat.is_empty() {
            return 0;
        }
        let rows = mat.len();
        let cols = mat[0].len();
        let mut rank = 0usize;
        for col in 0..cols {
            let Some(piv) = (rank..rows).find(|&r| mat[r][col] != GF2_64::ZERO) else {
                continue;
            };
            mat.swap(rank, piv);
            let inv = mat[rank][col].inverse();
            for cell in &mut mat[rank][col..] {
                *cell *= inv;
            }
            for r in 0..rows {
                if r != rank && mat[r][col] != GF2_64::ZERO {
                    let factor = mat[r][col];
                    let piv_row = mat[rank][col..].to_vec();
                    for (dst, src) in mat[r][col..].iter_mut().zip(piv_row) {
                        *dst ^= factor * src;
                    }
                }
            }
            rank += 1;
            if rank == rows {
                break;
            }
        }
        rank
    }

    /// (a) Full rank / surjectivity of the upper-subcube pad map
    /// `P|_{P_r} -> (Enc_coset(P)[alpha])_{alpha in S}` across worst-case (fiber 0, contiguous
    /// prefix/suffix, strided) and random query sets up to `|S| = 2^kappa`, for both `beta = X^d0`
    /// and `beta = X^63`.
    #[test]
    fn coset_upper_subcube_pad_map_is_full_rank_and_surjective() {
        let m = 7usize;
        let kappa = 4usize; // 2^kappa = 16 pad words on P_r = [112..128)
        let log_inv_rate = 3usize;
        let d0 = m + log_inv_rate; // 10 -> 1024 coset points
        let pad_rng = pad_subcube_range(m, kappa);
        let pad_len = 1usize << kappa;
        assert_eq!(pad_rng, (128 - 16)..128);

        for shift in [GF2_64::new(1u64 << d0), GF2_64::new(1u64 << 63)] {
            let dom = CosetDomain::new(d0, m, shift);
            // Build basis codewords for each unit pad vector `e_{pad_rng.start + c}` (`c in 0..16`).
            let mut cols: Vec<Vec<GF2_64>> = Vec::with_capacity(pad_len);
            for c in 0..pad_len {
                let mut table = vec![GF2_64::ZERO; 1 << m];
                table[pad_rng.start + c] = GF2_64::ONE;
                mobius_gf64(&mut table);
                // Verify Mobius support stays strictly inside the upper subcube `P_r`!
                for (s, &val) in table.iter().enumerate() {
                    if s < pad_rng.start {
                        assert_eq!(val, GF2_64::ZERO, "Mobius leaked outside P_r at S={s}");
                    }
                }
                cols.push(coset_additive_fft_gf64(&table, d0, &dom));
            }
            // Verify prefactor `prod_{j=kappa}^{m-1} W_hat_j(alpha)` is nonzero at ALL 2^d0 points:
            // unit coeff at `S = pad_rng.start` (`S_lo = 0`) is literally the prefactor!
            let mut pref_coeffs = vec![GF2_64::ZERO; 1 << m];
            pref_coeffs[pad_rng.start] = GF2_64::ONE;
            let pref_evals = coset_additive_fft_gf64(&pref_coeffs, d0, &dom);
            assert!(
                pref_evals.iter().all(|&x| x != GF2_64::ZERO),
                "prefactor vanished on disjoint coset shift={shift:?}"
            );

            // Check exact full rank `|S| = 16` across adversarial & random query sets.
            let mut rng = XofRng::from_seed([0xA1; 32]);
            let mut query_sets: Vec<Vec<usize>> = vec![
                (0..pad_len).collect(),                                // worst-case prefix incl. 0
                ((1 << d0) - pad_len..(1 << d0)).collect(),            // contiguous suffix
                (0..pad_len).map(|i| i * ((1 << d0) / pad_len)).collect(), // strided
                (0..pad_len).map(|i| (i * 37) & ((1 << d0) - 1)).collect(), // modular stride
            ];
            for _ in 0..20 {
                let mut s = BTreeSet::new();
                while s.len() < pad_len {
                    s.insert((rng.next_u64() as usize) & ((1 << d0) - 1));
                }
                query_sets.push(s.into_iter().collect());
            }
            for qs in &query_sets {
                let mat: Vec<Vec<GF2_64>> = qs
                    .iter()
                    .map(|&idx| (0..pad_len).map(|c| cols[c][idx]).collect())
                    .collect();
                assert_eq!(
                    gf64_matrix_rank(mat),
                    pad_len,
                    "pad restriction lost rank for shift={shift:?}, queries={qs:?}"
                );
            }
        }
    }

    /// (b) Unshifted LCH `shift = 0` leaks `words[0]` verbatim at index `0` regardless of `P_r`
    /// pads (`code_unshifted[0] == words[0]`), whereas disjoint coset `beta = X^d0` uniformly masks
    /// `code_coset[0]` independently of `words[0]`.
    #[test]
    fn unshifted_leaks_word0_while_disjoint_coset_masks_uniformly() {
        let m = 7usize;
        let kappa = 4usize;
        let d0 = m + 3;
        let pad_rng = pad_subcube_range(m, kappa);
        let unshifted = CosetDomain::unshifted(d0, m);
        let coset = CosetDomain::disjoint(d0, m);

        let mut rng = XofRng::from_seed([0xB2; 32]);
        let secret_w0 = GF2_64::new(0xDEAD_BEEF_CAFE_BABE);
        let mut coset_vals = BTreeSet::new();

        for _ in 0..64 {
            let mut table = vec![GF2_64::ZERO; 1 << m];
            table[0] = secret_w0;
            for i in 1..pad_rng.start {
                table[i] = GF2_64(rng.next_u64());
            }
            for slot in &mut table[pad_rng.clone()] {
                *slot = GF2_64(rng.next_u64());
            }
            let mut coeffs = table;
            mobius_gf64(&mut coeffs);
            let code_unshifted = coset_additive_fft_gf64(&coeffs, d0, &unshifted);
            let code_coset = coset_additive_fft_gf64(&coeffs, d0, &coset);

            // Unshifted ALWAYS leaks `words[0]` at position 0!
            assert_eq!(code_unshifted[0], secret_w0);
            coset_vals.insert(code_coset[0]);
        }
        // Disjoint coset produces 64 distinct uniform values at position 0!
        assert_eq!(coset_vals.len(), 64);

        // Also verify coset folding matches exact multilinear evaluation at random `r`.
        let evals: Vec<GF2_64> = (0..1 << m).map(|_| GF2_64(rng.next_u64())).collect();
        let mut coeffs = evals.clone();
        mobius_gf64(&mut coeffs);
        let code0 = coset_additive_fft_gf64(&coeffs, d0, &coset);
        let r: Vec<BinExt> = (0..m).map(|_| next_ext(&mut rng)).collect();
        let mut cur: Vec<BinExt> = code0.iter().map(|&x| BinExt::from_gf64(x)).collect();
        for step in 0..m {
            cur = coset_fold_code_ext(&cur, step, r[step], &coset);
        }
        let expected = mle_eval_gf64(&evals, &r);
        assert_eq!(cur.len(), 1 << 3);
        assert!(cur.iter().all(|&v| v == expected));
    }

    /// Verify `FrobLinearCoeffs` + `eval_folded_weight_and_target` matches dense `build_dense_weight_and_target`
    /// folded at `fold_challenges` for both `word_vars <= total_folds` and `word_vars > total_folds`.
    #[test]
    fn frob_linear_weight_folding_matches_dense_table() {
        let mut rng = XofRng::from_seed([0xC3; 32]);
        for (bit_vars, final_vars, sched) in [
            (13usize, 6usize, vec![2, 3]), // code_word_vars = 11, total_folds = 5 < word_vars = 7
            (13usize, 4usize, vec![2, 3, 2]), // code_word_vars = 11, total_folds = 7 == word_vars = 7
        ] {
            let params = ZkBaseFoldParams::new_with_schedule(
                bit_vars,
                3,
                sched,
                final_vars,
                BinZkProfile::Everyday80,
                0,
            )
            .unwrap();
            let words: Vec<u64> = (0..params.data_words()).map(|_| rng.next_u64()).collect();
            let z0: Vec<BinExt> = (0..bit_vars).map(|_| next_ext(&mut rng)).collect();
            let z1: Vec<BinExt> = (0..bit_vars).map(|_| next_ext(&mut rng)).collect();
            let claims = vec![
                (z0.clone(), mle_eval_bits(&words, &z0)),
                (z1.clone(), mle_eval_bits(&words, &z1)),
            ];
            let alpha_batch = next_ext(&mut rng);
            let u_trace = core::array::from_fn(|_| sample_trace_zero(&mut rng));
            let delta = core::array::from_fn(|_| next_ext(&mut rng));
            let a_trace = next_ext(&mut rng);
            let eta_tr = next_ext(&mut rng);
            let fold_ch: Vec<BinExt> = (0..params.total_folds()).map(|_| next_ext(&mut rng)).collect();

            let (dense_w, s_dense) = build_dense_weight_and_target(
                &params,
                &claims,
                alpha_batch,
                &u_trace,
                &delta,
                a_trace,
                eta_tr,
            );
            let dense_folded = fold_ch.iter().fold(dense_w, |cur, &r| fold(&cur, r));
            let (succinct_folded, s_succinct) = eval_folded_weight_and_target(
                &params,
                &claims,
                alpha_batch,
                &u_trace,
                &delta,
                a_trace,
                eta_tr,
                &fold_ch,
            );
            assert_eq!(s_dense, s_succinct);
            assert_eq!(dense_folded, succinct_folded);
        }
    }

    /// Construct two completely different bit-tables (near-all-0, near-all-1, and structured) that
    /// agree on the exact same Boolean-point claim `M~(z_bool) = v`.
    fn make_twin_bit_tables(bit_vars: usize) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<(Vec<BinExt>, BinExt)>) {
        let n_words = 1usize << (bit_vars - 6);
        let w_zero = vec![0u64; n_words];
        let mut w_ones = vec![u64::MAX; n_words];
        // Clear bit 0 of word 0 so all three witnesses have `M(0, ..., 0) == 0` AND bit 1 == 0
        // (and bit 3 of word 5 == 0), while differing on >99.9% of all bits!
        w_ones[0] &= !1u64;
        let mut w_struct: Vec<u64> = (0..n_words)
            .map(|i| (i as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ 0xA5A5_5A5A_F0F0_0F0F)
            .collect();
        w_struct[0] &= !1u64;

        // Adversarial Boolean query point `z = (0, ..., 0)` (where `zk_bitpcs` cannot even run!).
        let z_bool = vec![BinExt::ZERO; bit_vars];
        let v_bool = mle_eval_bits(&w_zero, &z_bool);
        assert_eq!(v_bool, BinExt::ZERO);
        assert_eq!(mle_eval_bits(&w_ones, &z_bool), v_bool);
        assert_eq!(mle_eval_bits(&w_struct, &z_bool), v_bool);
        (w_zero, w_ones, w_struct, vec![(z_bool, v_bool)])
    }

    /// (c) Exact HVZK simulator acceptance and statistical distribution parity across `all-0`,
    /// `all-1`, `structured` witnesses, and `simulate_zk_basefold_transcript` (including on an
    /// adversarial Boolean evaluation point `z = 0`).
    #[test]
    fn simulator_accepts_and_matches_real_distribution_across_witnesses() {
        let bit_vars = 13usize;
        let params = ZkBaseFoldParams::new_with_schedule(
            bit_vars,
            3,
            vec![1, 2],
            7,
            BinZkProfile::Everyday80,
            0,
        )
        .unwrap();
        let (w_zero, w_ones, w_struct, claims) = make_twin_bit_tables(bit_vars);
        let mut coin_rng = XofRng::from_seed([0xD4; 32]);
        let coins = HvzkCoins::random(&params, &mut coin_rng);

        // Verify simulator directly produces verifier-accepting proofs for both profiles and multi-claim.
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let p_prof = ZkBaseFoldParams::new_with_pow(bit_vars, 3, profile, 0).unwrap();
            let c_prof = HvzkCoins::random(&p_prof, &mut coin_rng);
            let (sim_com, sim_proof) =
                simulate_zk_basefold_transcript(&p_prof, &claims, &c_prof, &mut coin_rng).unwrap();
            verify_zk_basefold_interactive(&p_prof, &sim_com, &claims, &c_prof, &sim_proof).unwrap();
            let wire = sim_proof.to_bytes();
            assert_eq!(wire.len(), sim_proof.byte_len());
            assert_eq!(ZkBaseFoldProof::from_bytes(&wire), Some(sim_proof));
        }

        // Distribution parity test across 4 distributions (all-0, all-1, structured, simulator)
        // on 6 independent observables: `u_trace[0]`, `a_trace`, `mask_claim`, `fold_sumcheck[0][0]`,
        // `final_coeffs[0]`, `stage0.fibers_m[0]`, `stage0.fibers_omega[0]`.
        let trials = 160usize;
        let mut hist = [[[0u32; 16]; 7]; 4];
        let mut rng = XofRng::from_seed([0xE5; 32]);

        for trial in 0..trials {
            let proofs = [
                {
                    let (com, st) = commit_zk_basefold(&params, &w_zero, &mut rng).unwrap();
                    let pf = open_zk_basefold_interactive(st, &claims, &coins).unwrap();
                    if trial == 0 {
                        verify_zk_basefold_interactive(&params, &com, &claims, &coins, &pf).unwrap();
                    }
                    pf
                },
                {
                    let (com, st) = commit_zk_basefold(&params, &w_ones, &mut rng).unwrap();
                    let pf = open_zk_basefold_interactive(st, &claims, &coins).unwrap();
                    if trial == 0 {
                        verify_zk_basefold_interactive(&params, &com, &claims, &coins, &pf).unwrap();
                    }
                    pf
                },
                {
                    let (com, st) = commit_zk_basefold(&params, &w_struct, &mut rng).unwrap();
                    let pf = open_zk_basefold_interactive(st, &claims, &coins).unwrap();
                    if trial == 0 {
                        verify_zk_basefold_interactive(&params, &com, &claims, &coins, &pf).unwrap();
                    }
                    pf
                },
                {
                    let (com, pf) =
                        simulate_zk_basefold_transcript(&params, &claims, &coins, &mut rng).unwrap();
                    if trial == 0 {
                        verify_zk_basefold_interactive(&params, &com, &claims, &coins, &pf).unwrap();
                    }
                    pf
                },
            ];
            for (kind, pf) in proofs.iter().enumerate() {
                hist[kind][0][((pf.u_trace[0].0 >> 4) & 0xF) as usize] += 1;
                hist[kind][1][(pf.a_trace.0[0].0 & 0xF) as usize] += 1;
                hist[kind][2][(pf.mask_claim.0[1].0 & 0xF) as usize] += 1;
                hist[kind][3][(pf.fold_sumcheck[0][0].0[2].0 & 0xF) as usize] += 1;
                hist[kind][4][(pf.final_coeffs[0].0[3].0 & 0xF) as usize] += 1;
                hist[kind][5][(pf.stage0.fibers_m[0].0 & 0xF) as usize] += 1;
                hist[kind][6][(pf.stage0.fibers_omega[0].0[4].0 & 0xF) as usize] += 1;
            }
        }

        let chi2 = |a: &[u32; 16], b: &[u32; 16]| -> f64 {
            a.iter()
                .zip(b)
                .map(|(&x, &y)| {
                    let (x, y) = (x as f64, y as f64);
                    if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
                })
                .sum()
        };
        // Two-sample chi-squared with df = 15 (critical value at p = 1e-4 is 44.3).
        for kind in 0..3 {
            for stat in 0..7 {
                let c = chi2(&hist[kind][stat], &hist[3][stat]);
                assert!(c < 45.0, "witness {kind} vs simulator stat {stat}: chi2 = {c:.2}");
            }
        }
    }

    /// Closed-form Artin–Schreier solver in `GF(2^64)`: given `y` with `Tr(y) == 0`, returns `t`
    /// with `t^2 + t == y`.
    fn solve_artin_schreier_gf64(y: GF2_64) -> GF2_64 {
        assert_eq!(y.trace_fast(), 0);
        let rho = trace_one_elem();
        let mut s = y;
        let mut rho_pow = rho.square(); // rho^(2^1)
        let mut t = GF2_64::ZERO;
        let mut y_pow = y;
        for _ in 0..63 {
            t ^= s * rho_pow;
            y_pow = y_pow.square();
            s ^= y_pow;
            rho_pow = rho_pow.square();
        }
        debug_assert_eq!(t.square() ^ t, y);
        t
    }

    /// Solve `A * x = rhs` over `GF(2^64)` where `A` is `q x p` (`q <= p`) of full row rank `q`.
    fn solve_gf64_underdetermined(mut a: Vec<Vec<GF2_64>>, mut rhs: Vec<GF2_64>) -> Vec<GF2_64> {
        let rows = a.len();
        let cols = a[0].len();
        let mut piv_cols = Vec::with_capacity(rows);
        let mut row = 0usize;
        for col in 0..cols {
            if row == rows {
                break;
            }
            let Some(piv) = (row..rows).find(|&r| a[r][col] != GF2_64::ZERO) else {
                continue;
            };
            a.swap(row, piv);
            rhs.swap(row, piv);
            let inv = a[row][col].inverse();
            for cell in &mut a[row][col..] {
                *cell *= inv;
            }
            rhs[row] *= inv;
            for r in 0..rows {
                if r != row && a[r][col] != GF2_64::ZERO {
                    let f = a[r][col];
                    let prow = a[row][col..].to_vec();
                    let prhs = rhs[row];
                    for (dst, src) in a[r][col..].iter_mut().zip(prow) {
                        *dst ^= f * src;
                    }
                    rhs[r] ^= f * prhs;
                }
            }
            piv_cols.push(col);
            row += 1;
        }
        assert_eq!(piv_cols.len(), rows, "matrix must have full row rank");
        let mut sol = vec![GF2_64::ZERO; cols];
        for (r, &c) in piv_cols.iter().enumerate() {
            sol[c] = rhs[r];
        }
        sol
    }

    /// Exact bit-for-bit algebraic HVZK bijection check: given two completely different witnesses
    /// (`all-0` vs `near-all-1`) satisfying the same claim, explicitly construct the translated
    /// randomness `(t_trace_2, r_trace_2, pads_2, omega_2)` and verify the honest prover on
    /// `witness_2` emits the EXACT BIT-FOR-BIT IDENTICAL proof (every field except Merkle siblings
    /// of unopened salted leaves)!
    #[test]
    fn exact_simulator_bijection_matches_twin_witness_bit_for_bit() {
        let bit_vars = 13usize;
        let params = ZkBaseFoldParams::new_with_schedule(
            bit_vars,
            3,
            vec![1, 2],
            7,
            BinZkProfile::Everyday80,
            0,
        )
        .unwrap();
        let (w1, w2, _, claims) = make_twin_bit_tables(bit_vars);
        let mut rng = XofRng::from_seed([0x77; 32]);
        let coins = HvzkCoins::random(&params, &mut rng);

        // Run honest commit + interactive open on `w1`, keeping a copy of its internal randomness.
        let (_, st1) = commit_zk_basefold(&params, &w1, &mut rng).unwrap();
        let t1 = st1.t_trace;
        let r1 = st1.r_trace;
        let p_m1 = st1.p_m.clone();
        let omega1 = st1.omega.clone();
        let code_m1 = st1.code_m.clone();
        let salts1 = st1.salts.clone();
        let proof1 = open_zk_basefold_interactive(st1, &claims, &coins).unwrap();

        // Compute trace-sum shift `delta_S = S(w1) ^ S(w2)` and translate `t_trace` & `r_trace`.
        let mut s1 = [GF2_64::ZERO; 320];
        let mut s2 = [GF2_64::ZERO; 320];
        let eq_lo = eq_table(&claims[0].0[..6]);
        accumulate_trace_sums(&mut s1, &eq_lo, &lanes(&w1, &claims[0].0[6..]));
        accumulate_trace_sums(&mut s2, &eq_lo, &lanes(&w2, &claims[0].0[6..]));

        let mut t2 = [GF2_64::ZERO; 320];
        let mut dt = [GF2_64::ZERO; 320];
        for k in 0..320 {
            let diff_s = s1[k] ^ s2[k];
            let shift = solve_artin_schreier_gf64(diff_s);
            dt[k] = shift;
            t2[k] = t1[k] ^ shift;
        }
        let r2 = r1 ^ dot_gf64(&coins.delta, &dt);
        let b2 = r2.square();

        // Build `p_m2` with zero pads first, then solve the exact coset pad shift over the opened
        // stage-0 positions `S` so `Enc_coset(p_m2)[S] == Enc_coset(p_m1)[S]` bit-for-bit!
        let n_words = 1usize << params.code_word_vars;
        let pad_rng = params.pad_range();
        let pad_len = pad_rng.len();
        let mut p_m2 = vec![GF2_64::ZERO; n_words];
        for (slot, &w) in p_m2[..w2.len()].iter_mut().zip(&w2) {
            *slot = GF2_64(w);
        }
        p_m2[params.off_t()..params.off_t() + 320].copy_from_slice(&t2);
        p_m2[params.off_r()..params.off_r() + 5].copy_from_slice(&r2.0);
        p_m2[params.off_b()..params.off_b() + 5].copy_from_slice(&b2.0);

        let dom = CosetDomain::new(params.d0(), params.code_word_vars, params.coset_shift);
        let mut c2_nopad = p_m2.clone();
        mobius_gf64(&mut c2_nopad);
        let code2_nopad = coset_additive_fft_gf64(&c2_nopad, params.d0(), &dom);

        let w0 = 1usize << params.fold_schedule[0];
        let opened_pos: Vec<usize> = coins
            .query_fibers
            .iter()
            .flat_map(|&q| q * w0..(q + 1) * w0)
            .collect();
        let rhs: Vec<GF2_64> = opened_pos
            .iter()
            .map(|&pos| code_m1[pos] ^ code2_nopad[pos])
            .collect();

        // Build `q_opened x pad_len` basis matrix on opened coset positions via LCH prefactor +
        // low-degree encoding, solving for exact upper-subcube pads `p_m2[pad_rng]`.
        let mut pad_cols = Vec::with_capacity(pad_len);
        for c in 0..pad_len {
            let mut unit = vec![GF2_64::ZERO; n_words];
            unit[pad_rng.start + c] = GF2_64::ONE;
            mobius_gf64(&mut unit);
            let enc = coset_additive_fft_gf64(&unit, params.d0(), &dom);
            pad_cols.push(opened_pos.iter().map(|&pos| enc[pos]).collect::<Vec<_>>());
        }
        let mat: Vec<Vec<GF2_64>> = (0..opened_pos.len())
            .map(|r| (0..pad_len).map(|c| pad_cols[c][r]).collect())
            .collect();
        let pads2 = solve_gf64_underdetermined(mat, rhs);
        p_m2[pad_rng].copy_from_slice(&pads2);

        // Translate `omega` so `P^gamma = (1 + gamma) * p_m + gamma * omega` is invariant!
        let gamma_inv = coins.gamma.inverse();
        let one_plus_gamma = BinExt::ONE ^ coins.gamma;
        let omega2: Vec<BinExt> = (0..n_words)
            .map(|i| omega1[i] ^ (gamma_inv * one_plus_gamma.mul_gf64(p_m1[i] ^ p_m2[i])))
            .collect();

        let mut coeffs_m2 = p_m2.clone();
        mobius_gf64(&mut coeffs_m2);
        let mut coeffs_omega2 = omega2.clone();
        xor_transform_ext(&mut coeffs_omega2);
        let code_m2 = coset_additive_fft_gf64(&coeffs_m2, params.d0(), &dom);
        let code_omega2 = coset_additive_fft_ext(&coeffs_omega2, params.d0(), &dom, 0);

        let salt_len = params.salt_bytes;
        let num_fibers = code_m2.len() / w0;
        let tree0_2 = ZkMerkleTree::from_leaves(params.profile, 0, num_fibers, |j| {
            hash_stage0_leaf(
                params.profile,
                j as u64,
                &code_m2[j * w0..(j + 1) * w0],
                &code_omega2[j * w0..(j + 1) * w0],
                &salts1[j * salt_len..(j + 1) * salt_len],
            )
        });
        let com2 = ZkBaseFoldCommitment { profile: params.profile, root: tree0_2.root() };
        let st2 = ZkBaseFoldProverState {
            params: params.clone(),
            commitment: com2,
            data_words: w2,
            t_trace: t2,
            r_trace: r2,
            p_m: p_m2,
            omega: omega2,
            code_m: code_m2,
            code_omega: code_omega2,
            salts: salts1,
            tree0: tree0_2,
        };
        let proof2 = open_zk_basefold_interactive(st2, &claims, &coins).unwrap();
        verify_zk_basefold_interactive(&params, &com2, &claims, &coins, &proof2).unwrap();

        // EVERY SINGLE REVEALED PROOF ELEMENT IS BIT-FOR-BIT IDENTICAL BETWEEN `all-0` AND `near-all-1`!
        assert_eq!(proof2.u_trace, proof1.u_trace);
        assert_eq!(proof2.a_trace, proof1.a_trace);
        assert_eq!(proof2.mask_claim, proof1.mask_claim);
        assert_eq!(proof2.fold_sumcheck, proof1.fold_sumcheck);
        assert_eq!(proof2.inner_roots, proof1.inner_roots);
        assert_eq!(proof2.final_coeffs, proof1.final_coeffs);
        assert_eq!(proof2.stage0.fibers_m, proof1.stage0.fibers_m);
        assert_eq!(proof2.stage0.fibers_omega, proof1.stage0.fibers_omega);
        assert_eq!(proof2.stage0.salts, proof1.stage0.salts);
        assert_eq!(proof2.inner, proof1.inner);
    }

    /// (d) Full non-interactive Fiat–Shamir roundtrip (multi-claim + PoW grinding + both profiles)
    /// and exhaustive soundness / tampering / codec rejection.
    #[test]
    fn non_interactive_roundtrip_and_soundness_rejection() {
        let mut rng = XofRng::from_seed([0xF6; 32]);
        for (profile, pow_bits) in [(BinZkProfile::Everyday80, 12u32), (BinZkProfile::Standard128, 12u32)] {
            let bit_vars = 14usize;
            let params = ZkBaseFoldParams::new_with_pow(bit_vars, 3, profile, pow_bits).unwrap();
            let words: Vec<u64> = (0..params.data_words()).map(|_| rng.next_u64()).collect();
            let z0: Vec<BinExt> = (0..bit_vars).map(|_| next_ext(&mut rng)).collect();
            let z1: Vec<BinExt> = (0..bit_vars).map(|_| next_ext(&mut rng)).collect();
            let claims = vec![
                (z0.clone(), mle_eval_bits(&words, &z0)),
                (z1.clone(), mle_eval_bits(&words, &z1)),
            ];

            let (com, state) = commit_zk_basefold(&params, &words, &mut rng).unwrap();
            let proof =
                open_zk_basefold(state, &claims, &mut BinTranscript::new(b"zkbf-test")).unwrap();
            let wire = proof.to_bytes();
            assert_eq!(wire.len(), proof.byte_len());
            let decoded = ZkBaseFoldProof::from_bytes(&wire).expect("canonical decode");
            assert_eq!(decoded, proof);

            verify_zk_basefold(&params, &com, &claims, &decoded, &mut BinTranscript::new(b"zkbf-test"))
                .unwrap();

            // 1. Tampered claim value rejected.
            let mut bad_claims = claims.clone();
            bad_claims[0].1 ^= BinExt::ONE;
            assert!(
                verify_zk_basefold(&params, &com, &bad_claims, &proof, &mut BinTranscript::new(b"zkbf-test"))
                    .is_err()
            );

            // 2. Prover attempting to open false claim is rejected at `TraceNonZero`.
            let (_, bad_st) = commit_zk_basefold(&params, &words, &mut rng).unwrap();
            assert_eq!(
                open_zk_basefold(bad_st, &bad_claims, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::TraceNonZero)
            );

            // 3. Tampered commitment root rejected.
            let mut bad_com = com;
            match &mut bad_com.root {
                ZkDigest::D32(d) => d[0] ^= 1,
                ZkDigest::D48(d) => d[0] ^= 1,
            }
            assert!(
                verify_zk_basefold(&params, &bad_com, &claims, &proof, &mut BinTranscript::new(b"zkbf-test"))
                    .is_err()
            );

            // 4. Tampered `u_trace` with nonzero trace rejected immediately.
            let mut b = proof.clone();
            b.u_trace[0] ^= trace_one_elem();
            assert_eq!(
                verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::TraceNonZero)
            );

            // 5. Tampered `mask_claim`, `fold_sumcheck`, `final_coeffs`, `pow_nonce`, stage-0 fiber,
            //    salt, and inner fiber all rejected.
            let mut b = proof.clone();
            b.mask_claim ^= BinExt::ONE;
            assert!(verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")).is_err());

            let mut b = proof.clone();
            b.fold_sumcheck[0][0] ^= BinExt::ONE;
            assert!(verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")).is_err());

            let mut b = proof.clone();
            b.final_coeffs[0] ^= BinExt::ONE;
            assert!(verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")).is_err());

            let mut b = proof.clone();
            b.pow_nonce ^= 1;
            assert_eq!(
                verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::Pow)
            );

            let mut b = proof.clone();
            b.stage0.fibers_m[0] ^= GF2_64::ONE;
            assert_eq!(
                verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::Merkle { tree: 0 })
            );

            let mut b = proof.clone();
            b.stage0.fibers_omega[0] ^= BinExt::ONE;
            assert_eq!(
                verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::Merkle { tree: 0 })
            );

            let mut b = proof.clone();
            b.stage0.salts[0] ^= 1;
            assert_eq!(
                verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                Err(ZkBaseFoldError::Merkle { tree: 0 })
            );

            if !proof.inner.is_empty() && !proof.inner[0].missing_fibers.is_empty() {
                let mut b = proof.clone();
                b.inner[0].missing_fibers[0] ^= BinExt::ONE;
                assert_eq!(
                    verify_zk_basefold(&params, &com, &claims, &b, &mut BinTranscript::new(b"zkbf-test")),
                    Err(ZkBaseFoldError::Merkle { tree: 1 })
                );
            }

            // 6. Wire codec rejects truncation, trailing bytes, bad magic, and OOM count headers.
            assert!(ZkBaseFoldProof::from_bytes(&wire[..wire.len() - 1]).is_none());
            let mut with_tail = wire.clone();
            with_tail.push(0);
            assert!(ZkBaseFoldProof::from_bytes(&with_tail).is_none());
            let mut bad_magic = wire.clone();
            bad_magic[0] ^= 1;
            assert!(ZkBaseFoldProof::from_bytes(&bad_magic).is_none());
            let mut oom = Vec::new();
            oom.extend_from_slice(WIRE_MAGIC);
            oom.push(WIRE_VERSION);
            oom.push(profile.id());
            oom.extend_from_slice(&[0u8; 320 * 8 + 80]);
            oom.extend_from_slice(&u32::MAX.to_le_bytes());
            assert!(ZkBaseFoldProof::from_bytes(&oom).is_none());
        }
    }

    /// (e) Concrete byte-size comparison across `bit_vars = 16, 18, 20` vs `ZK-Ligero` (`ZkTraceBitPcs`).
    /// The coset encoder (the transparent opening's cache-blocked FFT with the coset's affine layer
    /// tables) is the one-layer-per-pass transform on the coset, at every start step, rate and size
    /// that exercises the in-cache layers, the three-layer passes and the single-layer tail.
    #[test]
    fn coset_encoder_matches_one_layer_per_pass() {
        fn one_layer_per_pass(coeffs: &[GF2_64], d: usize, dom: &CosetDomain, start: usize) -> Vec<GF2_64> {
            let m = coeffs.len().trailing_zeros() as usize;
            let mut cur: Vec<GF2_64> = (0..1usize << d).map(|k| coeffs[crate::merkle::bit_reverse(k >> (d - m), m)]).collect();
            let mut next = cur.clone();
            for s in (0..m).rev() {
                let half_bits = d - s - 1;
                let half = 1usize << half_bits;
                crate::clmul::additive_fft_chunk(&cur, &mut next, 0, half_bits, half, half - 1, half << 1, &dom.byte_luts(start + s));
                core::mem::swap(&mut cur, &mut next);
            }
            cur
        }
        let mut rng = XofRng::from_seed([0xC0; 32]);
        for (m, r, start) in [(0usize, 1usize, 0usize), (3, 2, 0), (6, 1, 1), (9, 3, 0), (12, 3, 1), (13, 3, 0), (15, 3, 2), (16, 1, 0), (17, 3, 0)] {
            // The code of the `start`-times folded domain: `2^(m + r)` points of a `2^(m + r + start)` coset.
            let d = m + r;
            let coeffs: Vec<GF2_64> = (0..1usize << m).map(|_| GF2_64(rng.next_u64())).collect();
            let dom = CosetDomain::disjoint(d + start, m + start);
            let got = coset_additive_fft_gf64_at(&coeffs, d, &dom, start);
            assert_eq!(got, one_layer_per_pass(&coeffs, d, &dom, start), "m = {m}, rate 2^-{r}, start {start}");
        }
    }

    /// `Enc(omega)` at the opened fibers, by the pruned top layers, is the full encoding there, for
    /// sizes with no pruned layer, one, and several, and for fibers that share their cone.
    #[test]
    fn pruned_fibers_match_the_full_encoding() {
        let mut rng = XofRng::from_seed([0xF1; 32]);
        for (m, w0) in [(9usize, 8usize), (12, 4), (15, 8), (16, 2), (17, 8)] {
            let d = m + 3;
            let dom = CosetDomain::new(d, m, GF2_64::new(1u64 << d));
            let v: Vec<BinExt> = (0..1usize << m).map(|_| next_ext(&mut rng)).collect();
            let fibers_total = (1usize << d) / w0;
            let mut fibers: Vec<usize> = (0..40).map(|_| (rng.next_u64() as usize) % fibers_total).collect();
            fibers.extend([0, 1, fibers_total - 1]);
            fibers.sort_unstable();
            fibers.dedup();
            for limb in [0usize, 4] {
                let full = coset_limb_code_of_message(&v, limb, d, &dom);
                let want: Vec<GF2_64> = fibers.iter().flat_map(|&q| full[q * w0..(q + 1) * w0].to_vec()).collect();
                assert_eq!(coset_limb_fibers_of_message(&v, limb, d, &dom, &fibers, w0), want, "m {m} w0 {w0} limb {limb}");
            }
        }
    }

    /// Every table row is the calculator's schedule at its profile, first fold and size, and its
    /// query count is the least the accounting admits there (one fewer misses).
    #[test]
    fn plan_table_is_the_calculators() {
        assert!(!plan_rows::ZK_BASEFOLD_PLANS.is_empty());
        for row in plan_rows::ZK_BASEFOLD_PLANS {
            let pow = row.profile.grind_bits();
            assert_eq!(best_schedule_at(row.profile, DEFAULT_LOG_INV_RATE, pow, row.fold0, row.code_word_vars), Some(row.schedule()), "{row:?}");
            let (mca, k) = ((row.code_word_vars + DEFAULT_LOG_INV_RATE) as u64, challenge_rounds_of(row.code_word_vars, row.folds.len(), pow));
            let t = row.profile.target();
            assert!(accounting::hiding_meets(&t, DEFAULT_LOG_INV_RATE, pow, mca, k, row.queries), "{row:?}");
            assert!(!accounting::hiding_meets(&t, DEFAULT_LOG_INV_RATE, pow, mca, k, row.queries - 1), "{row:?}");
            assert_eq!(plan(row.profile, row.fold0, row.code_word_vars), Some(row));
        }
    }

    /// The table and the calculator choose the same schedule for every payload: data halves of
    /// `2^4 .. 2^48` words with no extras, the trace opening's auxiliary words, and the slab's
    /// blinding prefix with mask banks up to `2^14` slots, at both profiles. The parameters built
    /// from it are those of an explicit schedule (`canonical`).
    #[test]
    fn table_choice_is_the_calculators() {
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let pow = profile.grind_bits();
            for word_vars in 4..=48usize {
                for extra in [TRACE_AUX_WORDS, SLAB_TRACE_AUX_WORDS + 32, SLAB_TRACE_AUX_WORDS + 32 + 5 * 1090, SLAB_TRACE_AUX_WORDS + 32 + 5 * (1 << 14)] {
                    let payload = (1usize << word_vars) + extra;
                    let table = choose_schedule(word_vars, payload, DEFAULT_LOG_INV_RATE, profile, pow);
                    let calc = choose_schedule_from(word_vars, payload, DEFAULT_LOG_INV_RATE, profile, |f0, m| {
                        best_schedule_at(profile, DEFAULT_LOG_INV_RATE, pow, f0, m)
                    });
                    assert_eq!(table, calc, "{profile:?} word_vars {word_vars} extra {extra}");
                }
            }
            for bit_vars in [13usize, 20, 28] {
                let p = ZkBaseFoldTraceParams::new(bit_vars, 32, 1090, profile).unwrap();
                assert_eq!(p.canonical().unwrap(), p);
            }
        }
    }

    #[test]
    fn concrete_byte_size_comparison_vs_zk_ligero() {
        let mut rng = XofRng::from_seed([0x55; 32]);
        for bit_vars in [16usize, 18, 20] {
            let zbf_params = ZkBaseFoldParams::new(bit_vars, BinZkProfile::Everyday80).unwrap();
            let words: Vec<u64> = (0..zbf_params.data_words()).map(|_| rng.next_u64()).collect();
            let z: Vec<BinExt> = (0..bit_vars).map(|_| next_ext(&mut rng)).collect();
            let val = mle_eval_bits(&words, &z);
            let claims = vec![(z.clone(), val)];

            let (zbf_com, zbf_st) = commit_zk_basefold(&zbf_params, &words, &mut rng).unwrap();
            let zbf_proof =
                open_zk_basefold(zbf_st, &claims, &mut BinTranscript::new(b"bench-zkbf")).unwrap();
            verify_zk_basefold(
                &zbf_params,
                &zbf_com,
                &claims,
                &zbf_proof,
                &mut BinTranscript::new(b"bench-zkbf"),
            )
            .unwrap();

            let lig_params = ZkTraceParams::new(bit_vars, 0, 0, BinZkProfile::Everyday80).unwrap();
            let (_, lig_st) = commit_trace(&lig_params, &words, &[], &[], &mut rng).unwrap();
            let mu_blind = val ^ lig_st.p_otp();
            let lig_proof =
                open_trace(lig_st, &z, mu_blind, &[], &mut BinTranscript::new(b"bench-lig")).unwrap();

            let zbf_bytes = zbf_proof.byte_len();
            let lig_bytes = lig_proof.byte_len();
            assert_eq!(zbf_proof.to_bytes().len(), zbf_bytes);
            assert!(zbf_params.qrom_bits >= 80.0);
            assert!(zbf_params.classical_bits >= 104.0);
            println!(
                "Everyday80 bit_vars={bit_vars}: CosetZkBaseFold = {} B ({:.1} KiB, m={}, kappa={}, q={}, sched={:?}, fv={}) | ZkLigero = {} B ({:.1} KiB)",
                zbf_bytes,
                zbf_bytes as f64 / 1024.0,
                zbf_params.code_word_vars,
                zbf_params.pad_vars,
                zbf_params.queries,
                zbf_params.fold_schedule,
                zbf_params.final_vars,
                lig_bytes,
                lig_bytes as f64 / 1024.0,
            );
        }
        // Also verify Standard128 parameters and crossover at bit_vars = 24..26.
        for bit_vars in [16usize, 18, 20, 24, 26] {
            let p80 = ZkBaseFoldParams::new(bit_vars, BinZkProfile::Everyday80).unwrap();
            let p128 = ZkBaseFoldParams::new(bit_vars, BinZkProfile::Standard128).unwrap();
            assert!(p80.qrom_bits >= 80.0 && p80.classical_bits >= 104.0);
            assert!(p128.qrom_bits >= 128.0 && p128.classical_bits >= 200.0);
            println!(
                "Estimate bit_vars={bit_vars}: Everyday80={:.1} KiB (sched={:?}, fv={}) | Standard128={:.1} KiB (sched={:?}, fv={})",
                p80.estimated_proof_bytes() / 1024.0,
                p80.fold_schedule,
                p80.final_vars,
                p128.estimated_proof_bytes() / 1024.0,
                p128.fold_schedule,
                p128.final_vars,
            );
        }
    }

    #[test]
    fn parameter_probe_uses_exact_num_trees_and_drop_zeroizes_prover_secrets() {
        let mut rng = XofRng::from_seed([0xA7; 32]);
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            for bit_vars in [10usize, 14, 20, 26, 32] {
                let p = ZkBaseFoldParams::new_with_pow(bit_vars, 3, profile, 20).unwrap();
                assert_eq!(p.canonical().unwrap(), p);
                // Confirm that exact `num_trees = fold_schedule.len()` matches `compute_dimensions`.
                let dims = ZkBaseFoldParams::compute_dimensions(
                    bit_vars,
                    3,
                    p.fold_schedule[0],
                    p.fold_schedule.len(),
                    profile,
                    20,
                )
                .unwrap();
                assert_eq!(dims.0, p.code_word_vars);
                assert_eq!(dims.1, p.pad_vars);
                assert_eq!(dims.2, p.queries);
            }
        }

        // Verify `zeroize_secrets` (invoked unconditionally by `Drop`) wipes every secret buffer.
        let p = ZkBaseFoldParams::new_with_pow(12, 3, BinZkProfile::Everyday80, 0).unwrap();
        let words: Vec<u64> = (0..p.data_words()).map(|_| rng.next_u64() | 1).collect();
        let (_, mut st) = commit_zk_basefold(&p, &words, &mut rng).unwrap();
        assert!(st.t_trace.iter().any(|&x| x != GF2_64::ZERO));
        assert_ne!(st.r_trace, BinExt::ZERO);
        assert!(st.omega.iter().any(|&x| x != BinExt::ZERO));
        st.zeroize_secrets();
        assert!(st.data_words.iter().all(|&w| w == 0));
        assert!(st.t_trace.iter().all(|&x| x == GF2_64::ZERO));
        assert_eq!(st.r_trace, BinExt::ZERO);
        assert!(st.p_m.iter().all(|&x| x == GF2_64::ZERO));
        assert!(st.omega.iter().all(|&x| x == BinExt::ZERO));
        assert!(st.code_m.iter().all(|&x| x == GF2_64::ZERO));
        assert!(st.code_omega.iter().all(|&x| x == BinExt::ZERO));
        assert!(st.salts.iter().all(|&b| b == 0));
    }

    #[test]
    fn unified_trace_basefold_folding_roundtrip_zeroize_and_soundness() {
        let mut rng = XofRng::from_seed([0x8B; 32]);
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let bit_vars = 13usize;
            let blind_words = 16usize;
            let num_masks = 48usize;
            let params =
                ZkBaseFoldTraceParams::new_with_pow(bit_vars, blind_words, num_masks, 3, profile, 8)
                    .unwrap();
            assert_eq!(params.canonical().unwrap(), params);

            let data_words: Vec<u64> = (0..params.data_words()).map(|_| rng.next_u64()).collect();
            let blind_prefix: Vec<u64> = (0..blind_words).map(|_| rng.next_u64()).collect();
            let mask_bank: Vec<BinExt> = (0..num_masks).map(|_| next_ext(&mut rng)).collect();

            let (com, mut st_check) =
                commit_zk_basefold_trace(&params, &data_words, &blind_prefix, &mask_bank, &mut rng)
                    .unwrap();
            let _ = com;
            assert_ne!(st_check.p_otp(), BinExt::ZERO);
            st_check.zeroize_secrets();
            assert_eq!(st_check.p_otp(), BinExt::ZERO);
            assert!(st_check.blind_words.iter().all(|&w| w == 0));
            assert!(st_check.omega.iter().all(|&x| x == BinExt::ZERO));

            let (com, st) =
                commit_zk_basefold_trace(&params, &data_words, &blind_prefix, &mask_bank, &mut rng)
                    .unwrap();
            let z: Vec<BinExt> = (0..bit_vars + 1).map(|_| next_ext(&mut rng)).collect();
            let mut full_blind = vec![0u64; params.data_words()];
            full_blind[..blind_words].copy_from_slice(&blind_prefix);
            let m0 = mle_eval_bits(&data_words, &z[..bit_vars]);
            let m1 = mle_eval_bits(&full_blind, &z[..bit_vars]);
            let mu = ((BinExt::ONE ^ z[bit_vars]) * m0) ^ (z[bit_vars] * m1);
            let p_otp = st.p_otp();
            let mu_blind = mu ^ p_otp;

            let q0_c0 = next_ext(&mut rng);
            let q0_c1 = next_ext(&mut rng);
            let q1_p = next_ext(&mut rng);
            let q1_c = next_ext(&mut rng);
            let extra = vec![
                TraceLinearQuery {
                    p_otp_coeff: BinExt::ZERO,
                    mask_terms: vec![(0, q0_c0), (17, q0_c1)],
                    value: (q0_c0 * mask_bank[0]) ^ (q0_c1 * mask_bank[17]),
                },
                TraceLinearQuery {
                    p_otp_coeff: q1_p,
                    mask_terms: vec![(num_masks - 1, q1_c)],
                    value: (q1_p * p_otp) ^ (q1_c * mask_bank[num_masks - 1]),
                },
            ];

            // Verify succinct polylog verifier folding matches dense table fold bit-for-bit!
            let u_dbg = core::array::from_fn(|_| sample_trace_zero(&mut rng));
            let d_dbg = core::array::from_fn(|_| next_ext(&mut rng));
            let a_dbg = next_ext(&mut rng);
            let et_dbg = next_ext(&mut rng);
            let em_dbg = next_ext(&mut rng);
            let fc_dbg: Vec<BinExt> = (0..params.total_folds()).map(|_| next_ext(&mut rng)).collect();
            let (dense_w, dense_s) = build_dense_trace_weight_and_target(
                &params, &z, true, mu_blind, &u_dbg, &d_dbg, a_dbg, et_dbg, em_dbg, &extra,
            );
            let dense_folded = fc_dbg.iter().fold(dense_w, |cur, &r| fold(&cur, r));
            let (succ_w, succ_s) = eval_folded_trace_weight_and_target(
                &params, &z, true, mu_blind, &u_dbg, &d_dbg, a_dbg, et_dbg, em_dbg, &extra, &fc_dbg,
            );
            assert_eq!(dense_s, succ_s);
            assert_eq!(dense_folded, succ_w);

            // Honest prove + verify + wire roundtrip.
            let proof =
                open_zk_basefold_trace(st, &z, mu_blind, &extra, &mut BinTranscript::new(b"zkbf-tr"))
                    .unwrap();
            let wire = proof.to_bytes();
            assert_eq!(ZkBaseFoldProof::from_bytes(&wire), Some(proof.clone()));
            verify_zk_basefold_trace(
                &params,
                &com,
                &z,
                mu_blind,
                &extra,
                &proof,
                &mut BinTranscript::new(b"zkbf-tr"),
            )
            .unwrap();

            // Negative controls: tampered mu_blind, tampered extra query, tampered u_trace.
            assert!(
                verify_zk_basefold_trace(
                    &params,
                    &com,
                    &z,
                    mu_blind ^ BinExt::ONE,
                    &extra,
                    &proof,
                    &mut BinTranscript::new(b"zkbf-tr"),
                )
                .is_err()
            );
            let mut bad_extra = extra.clone();
            bad_extra[1].value ^= BinExt::ONE;
            assert!(
                verify_zk_basefold_trace(
                    &params,
                    &com,
                    &z,
                    mu_blind,
                    &bad_extra,
                    &proof,
                    &mut BinTranscript::new(b"zkbf-tr"),
                )
                .is_err()
            );
            let mut bad_u = proof.clone();
            bad_u.u_trace[3] ^= trace_one_elem();
            assert_eq!(
                verify_zk_basefold_trace(
                    &params,
                    &com,
                    &z,
                    mu_blind,
                    &extra,
                    &bad_u,
                    &mut BinTranscript::new(b"zkbf-tr"),
                ),
                Err(ZkBaseFoldError::TraceNonZero)
            );
        }
    }

    #[test]
    fn batched_simd_merkle_leaves_and_bit_transpose_match_scalar() {
        let mut rng = XofRng::from_seed([0xA5; 32]);
        let mut mat: [u64; 64] = core::array::from_fn(|_| rng.next_u64());
        let orig = mat;
        transpose_64x64_bits(&mut mat);
        for b in 0..64 {
            let mut want = 0u64;
            for v in 0..64 {
                want |= ((orig[v] >> b) & 1) << v;
            }
            assert_eq!(mat[b], want, "transpose_64x64_bits row {b}");
        }

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let salt_len = salt_bytes_for(profile);
            for w0 in [1usize, 2, 4, 8] {
                for count in [1usize, 4, 8, 16, 32] {
                    let code_m: Vec<GF2_64> = (0..count * w0).map(|_| GF2_64(rng.next_u64())).collect();
                    let code_omega: Vec<BinExt> = (0..count * w0).map(|_| next_ext(&mut rng)).collect();
                    let mut salts = vec![0u8; count * salt_len];
                    for chunk in salts.chunks_exact_mut(8) {
                        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
                    }
                    let scalar0 = ZkMerkleTree::from_leaves(profile, 0, count, |j| {
                        hash_stage0_leaf(
                            profile,
                            j as u64,
                            &code_m[j * w0..(j + 1) * w0],
                            &code_omega[j * w0..(j + 1) * w0],
                            &salts[j * salt_len..(j + 1) * salt_len],
                        )
                    });
                    let batched0 = ZkMerkleTree::from_stage0_leaves(profile, &code_m, OmegaCode::Interleaved(&code_omega), &salts, w0, salt_len);
                    assert_eq!(batched0.root(), scalar0.root(), "stage0 {profile:?} w0={w0} count={count}");

                    let scalar_in = ZkMerkleTree::from_leaves(profile, 2, count, |j| {
                        hash_inner_leaf(profile, 2, j as u64, &code_omega[j * w0..(j + 1) * w0])
                    });
                    let batched_in = ZkMerkleTree::from_inner_leaves(profile, 2, &code_omega, w0);
                    assert_eq!(batched_in.root(), scalar_in.root(), "inner {profile:?} w0={w0} count={count}");
                }
            }
        }
    }
}
