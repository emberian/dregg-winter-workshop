//! Hiding commitment to a packed bit table, with a zero-knowledge opening of one evaluation
//! claim.
//!
//! [`crate::pcs`] commits a bit table `m : {0, 1}^n -> F_2` one bit per bit and opens claims
//! `m~(z) = v` by ring switching [DP24, §3] followed by BaseFold. Its openings are not hiding:
//! the 64 lanes `s_u = m~(u, z_hi)` are linear functionals of the table in the clear, and the
//! BaseFold symbols are deterministic codeword values. This module opens one claim with:
//!
//! 1. **Blinded lanes.** The table's top variable `b` is a *blinding variable*: its `b = 1` half
//!    holds uniform bits that no relation reads (the caller's protocol puts the factor `1 + b` on
//!    every relation it proves, and sums over `b`, so its claim point has a uniform `z_b`). For
//!    `z = (z_lo, z', z_b)` (`z_lo` the 6 lane variables), each lane is
//!    `s_u = (1 + z_b) D_u + z_b β_u`, `β_u = Σ_y B(u, y) eq(z', y)` over the blinding bits
//!    `B(u, ·)` of lane `u`. If `z_b != 0` and the `GF(2)`-span of `{eq(z', y)}_y` is all of
//!    `GF(2^320)`, then `β_u` is uniform and independent across lanes, so the lanes are uniform
//!    subject to the one relation `Σ_u eq(z_lo, u) s_u = v`, whatever the data `D`.
//!    [`blinding_spans`] decides that condition; the prover refuses and the verifier rejects a
//!    point where it fails, so it costs completeness (probability about `2^-127` for
//!    `n - 7 >= 10`, Lemma S below, not mechanised) and never hiding.
//! 2. **Zero-knowledge BaseFold.** The ring-switch relation is the linear query
//!    `Σ_y P(y) W(y) = σ` on the packed polynomial `P` (`2^(n-6)` words, each 64 bits of the
//!    table), with `W(y) = φ_α(eq(z_hi, y))` and `σ` a function of the lanes and `α`
//!    ([`crate::pcs`]'s ring switching for one claim). It is opened by [`crate::zk_pcs`], the
//!    zero-knowledge BaseFold of [Dia25, Cons. 4.1], on `P` lifted to `BinExt`.
//!
//! **Zero knowledge.** The view is the lanes and the `zk_pcs` view. Lean: the lanes are the image
//! of the blinding bits under an XOR translation that matches any two tables with the same claim
//! (`Dsig.Crypto.ZkBitPcs.lanes_blinding_bijection`), and the `zk_pcs` view depends on `P` only
//! through `σ` (`Dsig.Crypto.ZkBaseFold.basefold_simulator_bijection`, given [Dia25, Lemma 4.4]),
//! and `σ` is a function of the lanes; `Dsig.Crypto.ZkBitPcs.zk_bitpcs_simulator` composes them.
//!
//! **Soundness** is ring switching's for one claim [DP24, Thm. 3.5] and `zk_pcs`'s (its module
//! documentation).
//!
//! **Cost.** `P` is committed as `BinExt` values (40 bytes per 64 table bits before the rate),
//! five times the `GF(2^64)` code of [`crate::pcs`]; a `GF(2^64)`-valued zero-knowledge code is
//! not built. The smallest table is `2^18` bits, where `zk_pcs`'s pads (one per symbol the query
//! phase can open) first fit; an opening there is about 440 kB.
//!
//! # The span condition
//!
//! **Lemma S.** Let `r_1, ..., r_v` be independent and uniform in `K = GF(2^320)` and
//! `V_v = span_GF(2) { eq(r, y) : y in {0,1}^v } = span_GF(2) { prod_{j in S} r_j : S ⊆ [v] }`.
//! Then `Pr[V_v != K]` is below `2^-127` for `v = 10`.
//!
//! Proof sketch, with `V = V_(k-1)` of size `2^d` and `V_k = V + r_k V`:
//! * For `r != 0`, `|V + rV| = |V|^2 / |V ∩ rV|` (additive subgroups), and
//!   `sum_(r != 0) (|V ∩ rV| - 1) = (|V| - 1)^2`, because every pair of nonzero `v, v'` names one
//!   `r = v' / v`; `r_k = 0` has probability `2^-320`. So the dimension doubles except with
//!   probability `<= 2^(2d - 320)`, and after 7 steps `d = 128` except with probability about
//!   `2^-192`. At step 8, `dim V_8 < 192` needs `dim(V ∩ rV) >= 65`, which by Markov on the
//!   same sum has probability `<= (2^128)^2 / (2^320 (2^65 - 1))`, about `2^-129`.
//! * `V + rV != K` iff some nonzero `a` lies in `V^⊥ ∩ r^-1 V^⊥` under the trace form, so
//!   `r = a' / a` with `a, a'` in `V^⊥` (size `2^(320 - d)`): probability `<= 2^(320 - 2d)`, which
//!   is `2^-64` for `d >= 192`. Step 9 fails with probability `<= 2^-64`, and step 10, given any
//!   history in which step 9 failed (still `d >= 192`), fails with probability `<= 2^-64`, so
//!   both fail with probability `<= 2^-128`. `V_10 = K` once `V_9 = K`.
//! * Total: about `2^-129 + 2^-128 + 2^-192 < 2^-127`.
//!
//! It is not mechanised (it needs finite additive subgroups of `GF(2^320)`, the product formula
//! and a nondegenerate trace form). Hiding does not rest on it, because [`blinding_spans`] is
//! checked at the actual point: Lemma S bounds only the probability of that refusal.
//!
//! **One claim per commitment.** Lemma S is about one evaluation map, so it covers one exposure
//! of a blinding half. The 64 lanes of one claim are covered, since their blinding rows are
//! disjoint, and so is the claim value, which is a function of the lanes. Two claims on one
//! blinding half are not: two lane vectors `(1 + b_i) D + b_i phi(B)` with the same `phi(B)`
//! reveal `D`. A protocol with several claims on one table first reduces them to one by a
//! zero-knowledge sumcheck (`dsig_ring_switch::bitz_bridge::zk_leaf`, the batch of
//! `dsig_keccak_gkr::zk`).
//!
//! Other ways to hide the lanes, and why this one is built:
//! * **A fixed public blinding point** `zeta` (rank checked once): the caller's sumcheck runs on
//!   `F(x, b) = (1 + b) D~(x) + b B~(x_lo, zeta)`, which is fixed by the commitment and has the
//!   same weighted cube sum, and its final claim is one ring-switch claim with lane weight
//!   `eq(r_lo, .)` and a two-part high weight. It is sound and hides exactly; the check at the
//!   random point already removes the dependence on Lemma S.
//! * **One-time pads from a mask oracle** [Binius64, §7.1]: send `s_u + k_u` with `k_u` in a
//!   `K`-valued mask oracle. The column check `sum_u eq(z_lo, u) s_u = v` is then a `K`-linear
//!   query on the keys, but the row-form target `sum_k alpha^k row_k(s)` extracts the bits of
//!   each lane, which is only `GF(2)`-linear and is not a `K`-linear query on `K`-valued key
//!   slots. Binius64 proves that step with an outer zero-knowledge R1CS proof.
//! * **Bits as `K` elements** in [`crate::zk_pcs`], with a booleanity zerocheck and `K`-valued
//!   blinding cells: hiding is deterministic and there is no ring switching, but the oracle costs
//!   40 bytes per bit before the rate.
//!
//! [DP24] Diamond, Posen. Polylogarithmic proofs for multilinears over binary towers. ePrint 2024/504.
//! [Dia25] Diamond. Zero-knowledge polynomial commitment in binary fields. ePrint 2025/1015.
//! \[Binius64\] Irreducible. Binius64 blueprint, §7.1.

use crate::ext::BinExt;
use crate::gf64::GF2_64;
use crate::pcs::{BinPcsError, powers_alpha};
use crate::poly::{StreamingEq, eq_at_index, eq_table};
use crate::transcript::BinTranscript;
use crate::zk_pcs::{self, ZkCommitment, ZkPcsParams, ZkPcsProof, ZkProverState};
use dsig_field::par;

/// Lane variables: 64 bits per packed word.
pub const LANE_VARS: usize = 6;
/// Fewest variables below the blinding variable and above the lanes: the blinding bits of one
/// lane must be able to span `GF(2^320)`, which needs at least `320 < 2^9` of them.
pub const MIN_SPAN_VARS: usize = 9;

#[derive(Clone, Debug, PartialEq)]
pub struct ZkBitParams {
    /// `n`: variables of the table, the blinding variable last.
    pub bit_vars: usize,
    pub pcs: ZkPcsParams,
}

impl ZkBitParams {
    pub fn qrom_128(bit_vars: usize) -> Result<Self, BinPcsError> {
        if bit_vars < LANE_VARS + MIN_SPAN_VARS + 1 {
            return Err(BinPcsError::Size);
        }
        Ok(Self { bit_vars, pcs: ZkPcsParams::qrom_128(bit_vars - LANE_VARS)? })
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-zkbitpcs/v1".to_vec();
        out.extend_from_slice(&(self.bit_vars as u64).to_le_bytes());
        out.extend_from_slice(&self.pcs.descriptor());
        out
    }

    /// Words of the table.
    pub fn words(&self) -> usize {
        1 << (self.bit_vars - LANE_VARS)
    }
}

/// Insert one 320-bit vector into a reduced `GF(2)` echelon basis. Returns `true` when the basis
/// reaches full rank `320`.
fn gf2_insert(basis: &mut Vec<[u64; 5]>, pivots: &mut Vec<usize>, v: BinExt) -> bool {
    let mut x: [u64; 5] = core::array::from_fn(|i| v.0[i].0);
    for (b, &p) in basis.iter().zip(pivots.iter()) {
        if (x[p / 64] >> (p % 64)) & 1 == 1 {
            for i in 0..5 {
                x[i] ^= b[i];
            }
        }
    }
    if let Some(p) = (0..320).find(|&p| (x[p / 64] >> (p % 64)) & 1 == 1) {
        for b in basis.iter_mut() {
            if (b[p / 64] >> (p % 64)) & 1 == 1 {
                for i in 0..5 {
                    b[i] ^= x[i];
                }
            }
        }
        basis.push(x);
        pivots.push(p);
    }
    basis.len() == 320
}

/// `GF(2)`-rank of a list of `GF(2^320)` elements, as 320-bit vectors.
pub fn gf2_rank(vectors: &[BinExt]) -> usize {
    let mut basis: Vec<[u64; 5]> = Vec::with_capacity(320);
    let mut pivots: Vec<usize> = Vec::with_capacity(320);
    for &v in vectors {
        if gf2_insert(&mut basis, &mut pivots, v) {
            break;
        }
    }
    basis.len()
}

/// Whether the `GF(2)`-span of `{eq(z_span, y)}_y` is all of `GF(2^320)`.
///
/// Checks a small prefix (`<= 10` variables, `<= 1,024` vectors = `40 KiB`) at a guaranteed
/// nonzero high-coordinate assignment first — reaching rank 320 on the first slice with
/// probability `> 1 - 2^-700` for random points without ever allocating a `2^m` `eq_table` — and
/// streams additional slices into the same basis only if the first slice falls short.
pub fn eq_spans_gf320(z_span: &[BinExt]) -> bool {
    let m = z_span.len();
    if m < MIN_SPAN_VARS {
        return false;
    }
    let prefix_vars = m.min(10);
    let eq_lo = eq_table(&z_span[..prefix_vars]);
    let hi = &z_span[prefix_vars..];
    let hi_vars = hi.len();
    // Pick the initial high-coordinate bit pattern where every factor `eq(hi[j], b_j)` is nonzero.
    let mut init_hi = 0usize;
    for (j, &zj) in hi.iter().enumerate() {
        if zj == BinExt::ONE && j < usize::BITS as usize {
            init_hi |= 1usize << j;
        }
    }
    let mut basis: Vec<[u64; 5]> = Vec::with_capacity(320);
    let mut pivots: Vec<usize> = Vec::with_capacity(320);
    // Stream slices `y_hi = init_hi ^ delta` so `delta == 0` is guaranteed nonzero; for huge
    // `hi_vars`, cap fallback slices cleanly while always covering every slice for `hi_vars <= 20`.
    let max_slices: usize = if hi_vars >= 20 { 1 << 20 } else { 1usize << hi_vars };
    for delta in 0..max_slices {
        let y_hi = init_hi ^ delta;
        let scale = eq_at_index(hi, y_hi);
        if scale == BinExt::ZERO {
            continue;
        }
        for &v in &eq_lo {
            if gf2_insert(&mut basis, &mut pivots, v * scale) {
                return true;
            }
        }
    }
    false
}

/// Whether the claim point `z` hides the lanes: its blinding coordinate is nonzero and the
/// `GF(2)`-span of `{eq(z', y)}_y` (`z'` the coordinates between the lanes and the blinding
/// variable) is all of `GF(2^320)`.
pub fn blinding_spans(z: &[BinExt]) -> bool {
    let n = z.len();
    n > LANE_VARS + MIN_SPAN_VARS && z[n - 1] != BinExt::ZERO && eq_spans_gf320(&z[LANE_VARS..n - 1])
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBitCommitment(pub ZkCommitment);

#[inline(never)]
fn zeroize_u64_slice(slice: &mut [u64]) {
    for slot in slice.iter_mut() {
        // SAFETY: `slot` is a valid, aligned, uniquely borrowed mutable reference.
        unsafe { core::ptr::write_volatile(slot, 0u64) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

struct SecretWords(Vec<u64>);

impl Drop for SecretWords {
    fn drop(&mut self) {
        zeroize_u64_slice(&mut self.0);
    }
}

pub struct ZkBitState {
    params: ZkBitParams,
    words: SecretWords,
    commitment: ZkCommitment,
    pcs: ZkProverState,
}

impl ZkBitState {
    pub fn commitment(&self) -> ZkBitCommitment {
        ZkBitCommitment(self.commitment.clone())
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZkBitProof {
    pub lanes: [BinExt; 64],
    pub pcs: ZkPcsProof,
}

impl ZkBitProof {
    pub fn byte_len(&self) -> usize {
        64 * crate::BIN_EXT_BYTES + self.pcs.byte_len()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZkBitError {
    Shape,
    /// The claim point does not hide the lanes ([`blinding_spans`]).
    Blinding,
    /// The lanes do not give the claimed value.
    Lanes,
    Pcs(BinPcsError),
}

fn accum_block_portable(words: &[u64], lo_tab: &[BinExt]) -> [[u64; 64]; 5] {
    let mut blk_acc = [[0u64; 64]; 5];
    for (&w, &e) in words.iter().zip(lo_tab) {
        let mut masks = [0u64; 64];
        for u in 0..64 {
            masks[u] = 0u64.wrapping_sub((w >> u) & 1);
        }
        for limb in 0..5 {
            let el = e.0[limb].0;
            let dst = &mut blk_acc[limb];
            for u in 0..64 {
                dst[u] ^= el & masks[u];
            }
        }
    }
    blk_acc
}

/// Constant-time AVX-512F bit-sliced block accumulation: zero secret-dependent branches or
/// lookups, keeping 20 ZMM accumulators live per half-word (`32` bit channels x `5` limbs).
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn accum_block_avx512(words: &[u64], lo_tab: &[BinExt]) -> [[u64; 64]; 5] {
    use core::arch::x86_64::*;
    let mut blk_acc = [[0u64; 64]; 5];
    let n = words.len();
    for half in 0..2usize {
        let shift = half * 32;
        let mut a = [[_mm512_setzero_si512(); 4]; 5];
        for k in 0..n {
            let w = words[k] >> shift;
            let m0 = w as u8;
            let m1 = (w >> 8) as u8;
            let m2 = (w >> 16) as u8;
            let m3 = (w >> 24) as u8;
            let e = lo_tab[k];
            for limb in 0..5 {
                let ve = _mm512_set1_epi64(e.0[limb].0 as i64);
                a[limb][0] = _mm512_mask_xor_epi64(a[limb][0], m0, a[limb][0], ve);
                a[limb][1] = _mm512_mask_xor_epi64(a[limb][1], m1, a[limb][1], ve);
                a[limb][2] = _mm512_mask_xor_epi64(a[limb][2], m2, a[limb][2], ve);
                a[limb][3] = _mm512_mask_xor_epi64(a[limb][3], m3, a[limb][3], ve);
            }
        }
        let base_u = half * 32;
        for limb in 0..5 {
            let ptr = blk_acc[limb].as_mut_ptr();
            // SAFETY: `base_u + 32 <= 64`.
            unsafe {
                _mm512_storeu_si512(ptr.add(base_u).cast(), a[limb][0]);
                _mm512_storeu_si512(ptr.add(base_u + 8).cast(), a[limb][1]);
                _mm512_storeu_si512(ptr.add(base_u + 16).cast(), a[limb][2]);
                _mm512_storeu_si512(ptr.add(base_u + 24).cast(), a[limb][3]);
            }
        }
    }
    blk_acc
}

/// The 64 lanes `s_u = m~(u, z_hi)` of the packed table at `z_hi`, computed in parallel with
/// streaming factored `eq` (`<= 80 KiB` auxiliary RAM regardless of `z_hi.len()`).
///
/// Constant-time in the secret witness `words`: performs zero secret-dependent branches and zero
/// witness-indexed table lookups, accumulating bit-sliced bitwise masks across each `StreamingEq`
/// block and multiplying by the public `blk_scale` once per block.
pub fn lanes(words: &[u64], z_hi: &[BinExt]) -> [BinExt; 64] {
    let eq_hi = StreamingEq::new(z_hi);
    assert_eq!(eq_hi.total_len(), words.len(), "one eq value per word");
    let lo_tab = eq_hi.lo_table();
    let lo_len = eq_hi.lo_len();
    let n_blocks = words.len() / lo_len;
    debug_assert_eq!(n_blocks * lo_len, words.len());
    #[cfg(target_arch = "x86_64")]
    let use_avx512 = crate::clmul::has_avx512f();
    par::fold_range(
        n_blocks,
        1,
        || [BinExt::ZERO; 64],
        |mut acc, blk| {
            // `blk_scale` depends solely on the public query coordinates `z_hi`.
            let blk_scale = eq_hi.block_scale(blk);
            if blk_scale == BinExt::ZERO {
                return acc;
            }
            let base = blk * lo_len;
            let block_words = &words[base..base + lo_len];
            #[cfg(target_arch = "x86_64")]
            let blk_acc = if use_avx512 {
                // SAFETY: `has_avx512f()` verified AVX-512F support.
                unsafe { accum_block_avx512(block_words, lo_tab) }
            } else {
                accum_block_portable(block_words, lo_tab)
            };
            #[cfg(not(target_arch = "x86_64"))]
            let blk_acc = accum_block_portable(block_words, lo_tab);

            let sums: [BinExt; 64] = core::array::from_fn(|u| {
                BinExt([
                    GF2_64(blk_acc[0][u]),
                    GF2_64(blk_acc[1][u]),
                    GF2_64(blk_acc[2][u]),
                    GF2_64(blk_acc[3][u]),
                    GF2_64(blk_acc[4][u]),
                ])
            });
            crate::ext::mul_add_slice(blk_scale, &sums, &mut acc);
            acc
        },
        |mut a, b| {
            for u in 0..64 {
                a[u] ^= b[u];
            }
            a
        },
    )
}

/// The structured ring-switch query on `P` (`Weight::Ring`: zero dense table allocation,
/// `O(n)` verifier folding).
fn ring_query(params: &ZkBitParams, z: &[BinExt], lanes: &[BinExt; 64], t: &mut BinTranscript) -> zk_pcs::Query<'static> {
    debug_assert_eq!(z.len(), params.bit_vars);
    ring_query_weight(z, lanes, 0, t)
}

/// The ring switch's linear query for the claim point `z` (`n` variables) and its lanes,
/// without [`ZkBitParams`]: weights over the `2^(n - 6)` packed words of the table, for a caller
/// that places the table in a region of a larger `zk_pcs` oracle.
pub fn ring_query_at(z: &[BinExt], lanes: &[BinExt; 64], t: &mut BinTranscript) -> zk_pcs::LinearQuery {
    let (weight, sigma) = ring_query_weight(z, lanes, 0, t);
    (weight.to_dense(z.len() - LANE_VARS), sigma)
}

/// [`ring_query_at`] with the weight placed at the region starting at symbol `at` of a larger
/// oracle and kept as its description ([`zk_pcs::Weight::Ring`]): the same transcript and value,
/// no table.
pub fn ring_query_weight(z: &[BinExt], lanes: &[BinExt; 64], at: usize, t: &mut BinTranscript) -> zk_pcs::Query<'static> {
    t.absorb_ext(b"zkbitpcs/lanes", lanes);
    let alpha = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let mut sigma = BinExt::ZERO;
    for k in 0..320 {
        let ck = (0..64).fold(0u64, |acc, u| acc | (lanes[u].bit(k) << u));
        sigma ^= pows[k].mul_gf64(GF2_64(ck));
    }
    (zk_pcs::Weight::Ring { at, z_hi: z[LANE_VARS..].to_vec(), alpha }, sigma)
}

/// The column check: `sum_u eq(z_lo, u) s_u = v` for the 6 lane coordinates `z_lo`.
pub fn check_lanes(z_lo: &[BinExt], lanes: &[BinExt; 64], v: BinExt) -> bool {
    z_lo.len() == LANE_VARS && lanes.iter().zip(&eq_table(z_lo)).fold(BinExt::ZERO, |a, (&s, &e)| a ^ (s * e)) == v
}

fn bind(params: &ZkBitParams, commitment: &ZkCommitment, z: &[BinExt], v: BinExt, t: &mut BinTranscript) {
    t.absorb_header(b"zkbitpcs/params", &params.descriptor());
    t.absorb_digest(b"zkbitpcs/root", &commitment.root);
    t.absorb_ext(b"zkbitpcs/point", z);
    t.absorb_ext(b"zkbitpcs/value", &[v]);
}

/// Commit the table `words` (`params.words()` words; the top half, `b = 1`, is the caller's
/// blinding half). `sample` must be a cryptographic source of uniform elements.
pub fn commit(params: &ZkBitParams, words: &[u64], sample: impl FnMut() -> BinExt) -> ZkBitState {
    assert_eq!(words.len(), params.words(), "packed word count");
    let message: Vec<BinExt> = words.iter().map(|&w| BinExt::from_gf64(GF2_64(w))).collect();
    let (commitment, pcs) = zk_pcs::commit(&params.pcs, &message, sample);
    ZkBitState { params: params.clone(), words: SecretWords(words.to_vec()), commitment, pcs }
}

/// Open `m~(z) = v`. Consumes the state: a second opening under one root would not be zero
/// knowledge.
pub fn open(state: ZkBitState, z: &[BinExt], v: BinExt, t: &mut BinTranscript) -> Result<ZkBitProof, ZkBitError> {
    let params = state.params.clone();
    if z.len() != params.bit_vars {
        return Err(ZkBitError::Shape);
    }
    if !blinding_spans(z) {
        return Err(ZkBitError::Blinding);
    }
    let lanes = lanes(&state.words.0, &z[LANE_VARS..]);
    if lanes.iter().zip(&eq_table(&z[..LANE_VARS])).fold(BinExt::ZERO, |a, (&s, &e)| a ^ (s * e)) != v {
        return Err(ZkBitError::Lanes);
    }
    let commitment = state.commitment.clone();
    bind(&params, &commitment, z, v, t);
    let query = ring_query(&params, z, &lanes, t);
    let pcs = zk_pcs::open_structured(state.pcs, &[query], t).map_err(ZkBitError::Pcs)?;
    Ok(ZkBitProof { lanes, pcs })
}

/// Verify an opening of `m~(z) = v`.
pub fn verify(
    params: &ZkBitParams,
    commitment: &ZkBitCommitment,
    z: &[BinExt],
    v: BinExt,
    proof: &ZkBitProof,
    t: &mut BinTranscript,
) -> Result<(), ZkBitError> {
    if z.len() != params.bit_vars {
        return Err(ZkBitError::Shape);
    }
    if !blinding_spans(z) {
        return Err(ZkBitError::Blinding);
    }
    bind(params, &commitment.0, z, v, t);
    if !check_lanes(&z[..LANE_VARS], &proof.lanes, v) {
        return Err(ZkBitError::Lanes);
    }
    let query = ring_query(params, z, &proof.lanes, t);
    zk_pcs::verify_structured(&params.pcs, &commitment.0, &[query], &proof.pcs, t).map_err(ZkBitError::Pcs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_bits;
    use dsig_field::rng::XofRng;

    fn ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// A prover that sends lanes with one lane changed and the claimed value adjusted, so the lane
    /// relation holds, and then opens the ring switch's query for those lanes honestly with
    /// `zk_pcs`: the query's value is not the packed table's, and the verifier rejects.
    #[test]
    fn a_false_ring_query_is_rejected() {
        let n = 18;
        let params = ZkBitParams::qrom_128(n).unwrap();
        let mut rng = XofRng::from_seed([9; 32]);
        let words: Vec<u64> = (0..params.words()).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..n).map(|_| ext(&mut rng)).collect();
        let state = commit(&params, &words, || ext(&mut rng));
        let c = state.commitment();
        let mut fake = lanes(&words, &z[LANE_VARS..]);
        fake[3] += BinExt::ONE;
        let v = mle_eval_bits(&words, &z) + eq_table(&z[..LANE_VARS])[3];
        let mut t = BinTranscript::new(b"false-query");
        bind(&params, &state.commitment, &z, v, &mut t);
        let query = ring_query(&params, &z, &fake, &mut t);
        let pcs = zk_pcs::open_structured(state.pcs, &[query], &mut t).unwrap();
        let proof = ZkBitProof { lanes: fake, pcs };
        let r = verify(&params, &c, &z, v, &proof, &mut BinTranscript::new(b"false-query"));
        assert!(matches!(r, Err(ZkBitError::Pcs(_))), "{r:?}");
    }

    /// The exported query is the ring switch's: on an honest table its value is the inner
    /// product of its weights with the lifted packed words, and the column check accepts the
    /// honest lanes and rejects a changed one.
    #[test]
    fn ring_query_at_matches_the_packed_table() {
        let n = 16;
        let mut rng = XofRng::from_seed([21; 32]);
        let words: Vec<u64> = (0..1usize << (n - LANE_VARS)).map(|_| rng.next_u64()).collect();
        let z: Vec<BinExt> = (0..n).map(|_| ext(&mut rng)).collect();
        let s = lanes(&words, &z[LANE_VARS..]);
        let v = mle_eval_bits(&words, &z);
        assert!(check_lanes(&z[..LANE_VARS], &s, v));
        let mut bad = s;
        bad[5] += BinExt::ONE;
        assert!(!check_lanes(&z[..LANE_VARS], &bad, v));
        let (w, sigma) = ring_query_at(&z, &s, &mut BinTranscript::new(b"rq"));
        assert_eq!(w.len(), words.len());
        let inner = w.iter().zip(&words).fold(BinExt::ZERO, |a, (&x, &m)| a + x * BinExt::from_gf64(GF2_64(m)));
        assert_eq!(inner, sigma);
        let (_, sigma_bad) = ring_query_at(&z, &bad, &mut BinTranscript::new(b"rq"));
        let (wb, _) = ring_query_at(&z, &bad, &mut BinTranscript::new(b"rq"));
        let inner_bad = wb.iter().zip(&words).fold(BinExt::ZERO, |a, (&x, &m)| a + x * BinExt::from_gf64(GF2_64(m)));
        assert_ne!(inner_bad, sigma_bad);
    }

    #[test]
    fn blinding_spans_prefix_check_scales_to_large_n_and_handles_degenerate_prefixes() {
        let mut rng = XofRng::from_seed([42; 32]);
        // n = 40 -> n - 7 = 33 span vars: allocating eq_table would require 320 GiB!
        let z_large: Vec<BinExt> = (0..40).map(|_| ext(&mut rng)).collect();
        assert!(blinding_spans(&z_large));
        // Degenerate prefix (first 10 span coords = 0), random suffix: fallback slices find rank 320.
        let mut z_deg: Vec<BinExt> = (0..26).map(|_| ext(&mut rng)).collect();
        for slot in &mut z_deg[LANE_VARS..LANE_VARS + 10] {
            *slot = BinExt::ZERO;
        }
        assert!(blinding_spans(&z_deg));
        // Truly rank-deficient point (all span coords in GF(2)): rejected.
        let mut z_bad = vec![BinExt::ZERO; 20];
        z_bad[19] = BinExt::ONE;
        assert!(!blinding_spans(&z_bad));
    }

    #[test]
    fn constant_time_lanes_matches_reference_across_word_counts() {
        let mut rng = XofRng::from_seed([0x77; 32]);
        for z_hi_len in [0usize, 1, 2, 3, 5, 10, 11] {
            let n_words = 1usize << z_hi_len;
            let words: Vec<u64> = (0..n_words).map(|_| rng.next_u64()).collect();
            let z_hi: Vec<BinExt> = (0..z_hi_len).map(|_| ext(&mut rng)).collect();
            let got = lanes(&words, &z_hi);
            let eq = eq_table(&z_hi);
            let mut want = [BinExt::ZERO; 64];
            for (w_idx, &w) in words.iter().enumerate() {
                for u in 0..64 {
                    if (w >> u) & 1 == 1 {
                        want[u] ^= eq[w_idx];
                    }
                }
            }
            assert_eq!(got, want, "lanes mismatch at z_hi_len={z_hi_len}");
            #[cfg(target_arch = "x86_64")]
            if crate::clmul::has_avx512f() {
                let lo_len = words.len().min(64);
                assert_eq!(
                    unsafe { accum_block_avx512(&words[..lo_len], &eq[..lo_len]) },
                    accum_block_portable(&words[..lo_len], &eq[..lo_len]),
                    "avx512 vs portable block accum mismatch"
                );
            }
        }
    }
}
