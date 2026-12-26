//! `LNP-Lite` over `Ring71 = Z_{p61}[X] / Phi_71(X) = GF(p61^70)`: a zero-knowledge proof that a
//! committed short witness `s` satisfies a full-domain linear relation `<lin, s> = rhs` and
//! `F_p`-linear (trace) constraints, whose succinct tail is a non-zero-knowledge [`crate::outer_lab`]
//! proof over the rejection-sampled masked opening only.
//!
//! This follows the `LNP-Lite` blueprint of ePrint 2026/1289 (§3.2 "two-step projection", §3.3,
//! Fig. 2), adapted to `Ring71`:
//!
//! 1. **Commit.** `t_s = A_1 s~ + A_1' r_s` with `s~ = (digits(s) || ubar-bits)`: the caller's segments
//!    above `2^{COMMIT_DIGIT_BITS - 1}` are committed as balanced digits, and the first-projection
//!    masks `ubar_{r, j} = U_{r, j} - K/2`, `U` uniform on `[0, K)`, are committed bit by bit. The
//!    trace masks are `g_i = <a_{g, i}, r_s>` and the garbage mask is `<phi_rand, r_s>`: all Module-LWE
//!    rows on the same secret `r_s` (`kappa_s + lambda + 1` rows, blinders sized by
//!    [`mlwe_hiding_min_blinders`]); `tau_i = Tr(g_i)` is sent with `t_s`.
//! 2. **Two-step approximate norm proof.** Step 1: for `Pi <- Bin_1^{256 reps x 70 n}`,
//!    `Pi s + ubar = K (w - t) + v0` with `v0` the balanced residue mod `K`: `v0` is EXACTLY uniform on
//!    `[-K/2, K/2)` whatever `Pi s` is (`masked_lowbits_bijection`), the carries `w, t in {0, 1}^256`
//!    are committed in `t_v`. The honest prover restarts iff `||Pi s||_inf > K`, which has probability
//!    `<= 2^-128` because `K >= 14 ||s||_2` (Hoeffding over `256 reps` rows). Step 2: the binary vector
//!    `b = (ubar-bits || w || t || binary caller rings)` gets a second projection `zbar = Pibar b + ybar`.
//!    Commit `ybar` in `t_v` before `Pibar`. Box rejection makes accepted `zbar` uniform on `[-T, T]^256`.
//!    Extraction: the shifted infinity-norm anti-concentration lemma gives `||b||_inf <= 2T`
//!    (`2^-256` per fixed `(b, ybar)`), so the trace-adapted binary check has no wraparound and `b`
//!    is binary; then `||Pi s mod p||_inf <= K + K/2 + 2^k` and Theorem 3 of ePrint 2026/1289 (modular
//!    Johnson-Lindenstrauss, cited) gives `||s||_2 < (K + K/2 + 2^k) / 0.49` (error `2^-128` per rep).
//! 3. **`Phi_71` binary check.** `Tr(x sigma_{-1}(y)) = 71 <x, y> - S(x) S(y)` (no constant-term
//!    trick in prime conductor `71`), so the witness `v~` also carries `Y_b = 71 sigma_{-1}(b)`, the
//!    packing `E` with `E[j] = S(b_j)`, `Y_E = sigma_{-1}(E)`, the constant `e* = S(E)` and
//!    `f = -S(E) X`; then `Tr(<X, Y>) - 71^2 S(E) = 71^2 sum_i b_i (b_i - 1)` for `X = (b || E || e*)`,
//!    `Y = (Y_b || Y_E || f)` (`Dsig.Crypto.Phi71LnpLiteZk`).
//! 4. **Aggregation.** All `F_p`-linear constraints, the `sigma_{-1}` / packing consistency and the
//!    binary residual are aggregated `lambda` times into `H_i` with `Tr(H_i) = 0`; the prover sends
//!    `h_i = g_i + H_i` and the verifier checks `Tr(h_i) = tau_i` (`tau_i` was fixed before the
//!    aggregation challenges, so a false constraint survives with probability `1 / p` per copy).
//!    The full-domain constraints `<lin, s> = rhs` and `g_i + H_i - h_i = 0` are combined with
//!    uniform `nu in GF(p61^70)` into one quadratic `f = a_q <X, Y> + <phi, x> + f0 = 0`.
//! 5. **Masked opening.** `z = y + c x` for `x = (s~, v~, r_s, r_v)`, `c` from the tier's short
//!    challenge set, with per-segment uniform-box rejection sampling: accepted `z` is exactly uniform
//!    on the box, independent of `x` (statistical distance `0`). The garbage `u = u' + <phi_rand, r_s>`,
//!    `v = v' + <phi_rand, y_r>` makes the verifier equation
//!    `a_q <X(z), Y(z)> + c <phi, z> + c^2 f0 = c u + v - <phi_rand, z_r>` hold.
//! 6. **Tail.** `A_1 z_s + A_1' z_rs = w_s + c t_s`, `A_2 z_v + A_2' z_rv = w_v + c t_v` and the
//!    equation above are proven by [`crate::outer_lab`] with a block-periodic quadratic claim over
//!    the balanced digits of `z`. `t_s`, `t_v`, `(w_s, w_v)` are not sent: like LaBRADOR's outer
//!    commitments, only `u = B G^{-1}(t)` (rank `kappa_o`, sized for the small digit norm) is sent and
//!    the digits `G^{-1}(t)` join the tail witness. The tail is not zero-knowledge; its witness is
//!    `z` and the digits of the simulatable `t_s`, `t_v`, `w_s`, `w_v`.
//!
//! Zero knowledge: `v0`, `zbar`, `z` are exactly uniform on public boxes; `t_s`, `t_v`, `tau`, `h`,
//! `v` are Module-LWE pseudorandom (hybrid: replace them by uniform); `w_s`, `w_v`, `u`, the outer
//! commitments and the whole tail are deterministic functions of those, the challenges and `z`
//! ([`simulate_lnp_lite`]). The only statistical term is the `<= 2^-128` first-projection restart.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::WordChannel;

use crate::jl::{JL_COPIES, JL_ROWS, JlMatrix, ProveError, TailError, ceil_sqrt, jl_proven_sq};
use crate::mlwe_hiding::mlwe_hiding_min_blinders;
use crate::outer_lab::{
    OuterLabCrs, OuterLabPlan, OuterLabProof, OuterQuad, OuterQuadClaim, absorb_round0_commit, commit_round0,
    prove_after_round0_jl, prove_round0_jl, verify_after_round0_jl, verify_round0_jl,
};
use crate::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, add_mul_deg2_acc, centered_fp,
    decompose_balanced71_into, digit_pow2, dot71, fp_from_signed, mul_deg2_71, sample_chal71_for_tier,
    sample_deg2_71, sample_uniform71, sis_rank_ring71_for_tier,
};

/// Balanced digit width for committed segments whose honest infinity bound exceeds `2^6`.
pub const COMMIT_DIGIT_BITS: u32 = 7;
/// Blinder coefficients of `r_s`, `r_v` are uniform on `[-BLIND_HALF + 1, BLIND_HALF]`.
pub const BLIND_HALF: u64 = 8;
/// `log2(1 / restart probability)` of the first projection (`||Pi s||_inf > K`).
pub const PROJ_RESTART_LOG2: u32 = 128;

const RND_PI: usize = 0x4c4e_5031;
const RND_PIBAR: usize = 0x4c4e_5032;

const LABEL_SHAPE: &[u8] = b"dsig-lattice-pcs/lnp-lite/shape";
const LABEL_TS: &[u8] = b"dsig-lattice-pcs/lnp-lite/t-s";
const LABEL_TAU: &[u8] = b"dsig-lattice-pcs/lnp-lite/tau";
const LABEL_V0: &[u8] = b"dsig-lattice-pcs/lnp-lite/v0";
const LABEL_TV: &[u8] = b"dsig-lattice-pcs/lnp-lite/t-v";
const LABEL_ZBAR: &[u8] = b"dsig-lattice-pcs/lnp-lite/zbar";
const LABEL_AGG: &[u8] = b"dsig-lattice-pcs/lnp-lite/agg";
const LABEL_H: &[u8] = b"dsig-lattice-pcs/lnp-lite/h";
const LABEL_NU: &[u8] = b"dsig-lattice-pcs/lnp-lite/nu";
const LABEL_W: &[u8] = b"dsig-lattice-pcs/lnp-lite/w";
const LABEL_C: &[u8] = b"dsig-lattice-pcs/lnp-lite/c";
const LABEL_RHO: &[u8] = b"dsig-lattice-pcs/lnp-lite/tail-rho";
const LABEL_GAMMA: &[u8] = b"dsig-lattice-pcs/lnp-lite/tail-gamma";

// ---------------------------------------------------------------------------------------------
// Shape.

/// One segment of the caller's witness `s`: `rings` consecutive rings whose coefficients are
/// honestly bounded by `inf` in absolute value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LnpSegment {
    pub rings: usize,
    pub inf: u64,
}

/// How a committed ring multiplies with a challenge `c`: the deterministic bound on
/// `||c x||_inf` is `2 ||c||_1 inf` in general, `||c||_inf inf = 2 inf` for constants, and
/// `||c X||_inf inf <= 4 inf` for multiples of `X`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum MulKind {
    General,
    Constant,
    MonomialX,
}

/// A run of committed rings sharing one honest infinity bound and one rejection box.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BoxSeg {
    pub start: usize,
    pub rings: usize,
    /// Deterministic bound on `||c x||_inf` over the challenge set.
    pub cx_max: u64,
    /// Mask bound `M` (`y` uniform on `[-M, M]`).
    pub mask_max: u64,
}

impl BoxSeg {
    /// Accept window `A = M - B`: accepted `z = y + c x` is exactly uniform on `[-A, A]`.
    pub const fn accept_max(&self) -> u64 {
        self.mask_max - self.cx_max
    }
}

/// Public parameters of one `LNP-Lite` instance.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LnpLiteShape {
    pub tier: SecurityTier,
    pub segments: Vec<LnpSegment>,
    pub s_rings: usize,
    /// Honest `||s||_2^2` bound.
    pub s_bound_sq: u128,
    /// Committed digits per caller segment (`1` = committed as is).
    pub seg_digits: Vec<usize>,
    /// Independent first projections (`tier.jl_reps()`).
    pub reps: usize,
    /// First-projection modulus `K` (even, `K >= 14 ||s||_2`).
    pub k_mod: u64,
    /// Bits of `U = ubar + K/2 in [0, K)`.
    pub k_bits: u32,
    pub n_ub: usize,
    pub n_wt: usize,
    /// Caller rings of `s~` that must be binary (indices into `s~`), in order. They follow the
    /// `ubar` bits and the carries in `b`, so the second projection and the binary check cover them.
    pub cb_rings: Vec<usize>,
    // Canonical wire encodings for the two public projection vectors.
    v0_wire: ProjectionWire,
    zbar_wire: ProjectionWire,
    pub n_b: usize,
    pub n_e: usize,
    /// Deterministic bound `||Pibar b||_inf <= h_proj2` for honest binary `b`.
    pub h_proj2: u64,
    /// Second-projection mask bound `Mbar` and accept bound `T = Mbar - h_proj2`.
    pub ybar_max: u64,
    pub zbar_max: u64,
    pub ybar_digits: usize,
    /// Aggregation copies (`1 / p^lambda` aggregation error).
    pub lambda: usize,
    pub kappa_s: usize,
    pub kappa_v: usize,
    /// Rank of the outer commitments `u_ts`, `u_tv`, `u_w` to the tail digits of `t_s`, `t_v`, `(w_s, w_v)`.
    pub kappa_o: usize,
    /// Tail digits per full `F_p` coefficient (`G^{-1}` of `t_s`, `t_v`, `w_s`, `w_v`).
    pub odig: usize,
    pub n_rs: usize,
    pub n_rv: usize,
    /// Rejection boxes over `x1 = (s~ || v~)` and over `r = (r_s || r_v)`.
    pub boxes_x: Vec<BoxSeg>,
    pub boxes_r: Vec<BoxSeg>,
    pub tail_digit_bits: u32,
    pub tail_digits: usize,
    pub tail_plan: OuterLabPlan,
    pub tail_quad: OuterQuad,
    /// Extracted bound `||s||_2^2 < s_proven_sq` (Theorem 3 of ePrint 2026/1289).
    pub s_proven_sq: u128,
}

fn digits_for(inf: u64, bits: u32) -> usize {
    let mut worst = 1usize;
    for start in [inf as i64, -(inf as i64)] {
        let mut cur = start;
        let mut n = 0usize;
        while cur != 0 {
            let (_, next) = digit_pow2(cur, bits);
            cur = next;
            n += 1;
        }
        worst = worst.max(n.max(1));
    }
    worst
}

fn log2_ceil(x: u128) -> u32 {
    if x <= 1 { 0 } else { 128 - (x - 1).leading_zeros() }
}

/// `(K, k)` of the first projection for an honest bound `||s||_2^2 <= s_bound_sq`: `K = 14 beta`
/// (even, `beta = ceil(sqrt(s_bound_sq))`) and `k = ceil(log2 K)`.
pub fn lnp_lite_projection_modulus(s_bound_sq: u128) -> Option<(u64, u32)> {
    let beta = ceil_sqrt(s_bound_sq);
    let k_mod = u64::try_from(14 * beta + (14 * beta) % 2).ok()?;
    Some((k_mod, log2_ceil(k_mod as u128)))
}

/// Extracted `||s||_2^2 < lnp_lite_proven_sq(s_bound_sq)`: Theorem 3 of ePrint 2026/1289 applied to
/// `||Pi s mod p||_inf <= K + K/2 + 2^k < 0.49 b` (`b <= p / 61` is required and checked).
pub fn lnp_lite_proven_sq(s_bound_sq: u128) -> Option<u128> {
    let (k_mod, k_bits) = lnp_lite_projection_modulus(s_bound_sq)?;
    let t1 = k_mod as u128 + (k_mod / 2) as u128 + (1u128 << k_bits);
    let b = (100 * t1) / 49 + 1;
    if b.checked_mul(61)? >= P as u128 {
        return None;
    }
    b.checked_mul(b)
}

impl LnpLiteShape {
    /// Deterministic wire-size estimate (exact except for the tail's Golomb-Rice final witness).
    pub fn estimate_bytes(&self) -> usize {
        (3 * self.kappa_o + self.lambda + 2) * RING71_WIRE_BYTES
            + 8 * self.lambda
            + self.v0_wire.bytes
            + self.zbar_wire.bytes
            + crate::outer_lab::estimate_outer_lab_bytes(&self.tail_plan)
    }

    pub fn n_st(&self) -> usize {
        self.off_ub() + self.n_ub
    }

    pub fn off_ub(&self) -> usize {
        self.segments.iter().zip(&self.seg_digits).map(|(s, d)| s.rings * d).sum()
    }

    pub const fn off_y(&self) -> usize {
        self.n_wt
    }

    pub const fn off_yb(&self) -> usize {
        self.n_wt + 4 * self.ybar_digits
    }

    pub const fn off_e(&self) -> usize {
        self.off_yb() + self.n_b
    }

    pub const fn off_ye(&self) -> usize {
        self.off_e() + self.n_e
    }

    pub const fn off_es(&self) -> usize {
        self.off_ye() + self.n_e
    }

    pub const fn off_f(&self) -> usize {
        self.off_es() + self.n_e
    }

    pub const fn n_vt(&self) -> usize {
        self.off_f() + self.n_e
    }

    pub fn n_x1(&self) -> usize {
        self.n_st() + self.n_vt()
    }

    /// Logical tail rings `(z_s~ || z_v~ || z_rs || z_rv)`.
    pub fn n_tail_logical(&self) -> usize {
        self.n_x1() + self.n_rs + self.n_rv
    }

    /// Raw tail rings `G^{-1}(t_s) || G^{-1}(t_v) || G^{-1}(w_s) || G^{-1}(w_v)` (one position each).
    pub const fn n_raw(&self) -> usize {
        2 * (self.kappa_s + self.kappa_v) * self.odig
    }

    pub const fn off_raw_tv(&self) -> usize {
        self.kappa_s * self.odig
    }

    pub const fn off_raw_ws(&self) -> usize {
        (self.kappa_s + self.kappa_v) * self.odig
    }

    pub const fn off_raw_wv(&self) -> usize {
        (2 * self.kappa_s + self.kappa_v) * self.odig
    }

    pub const fn n_x(&self) -> usize {
        self.n_b + 2 * self.n_e
    }

    /// Index of binary ring `b_j` inside `x1 = (s~ || v~)`.
    pub fn b_index(&self, j: usize) -> usize {
        if j < self.n_ub {
            self.off_ub() + j
        } else if j < self.n_ub + self.n_wt {
            self.n_st() + (j - self.n_ub)
        } else {
            self.cb_rings[j - self.n_ub - self.n_wt]
        }
    }

    /// Logical `x1` index of the `i`-th element of group `X = (b || E || e*)`.
    pub fn x_index(&self, i: usize) -> usize {
        if i < self.n_b {
            self.b_index(i)
        } else if i < self.n_b + self.n_e {
            self.n_st() + self.off_e() + (i - self.n_b)
        } else {
            self.n_st() + self.off_es() + (i - self.n_b - self.n_e)
        }
    }

    /// Logical `x1` index of the `i`-th element of group `Y = (Y_b || Y_E || f)`.
    pub fn y_index(&self, i: usize) -> usize {
        if i < self.n_b {
            self.n_st() + self.off_yb() + i
        } else if i < self.n_b + self.n_e {
            self.n_st() + self.off_ye() + (i - self.n_b)
        } else {
            self.n_st() + self.off_f() + (i - self.n_b - self.n_e)
        }
    }

    /// Bits per entry before packing the first-projection low parts `v0 + K/2 in [0, K)`.
    pub const fn v0_bits(&self) -> u32 {
        self.k_bits
    }

    /// Bits per entry before packing `zbar + T in [0, 2T]`.
    pub fn zbar_bits(&self) -> u32 {
        log2_ceil(2 * self.zbar_max as u128 + 1)
    }

    /// Canonical descriptor bound into every transcript (shape integers only; prefer
    /// [`Self::descriptor_with_crs`] whenever a [`LnpLiteCrs`] is in scope).
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.push(self.tier as u8);
        out.extend_from_slice(&(self.segments.len() as u64).to_le_bytes());
        for (s, d) in self.segments.iter().zip(&self.seg_digits) {
            out.extend_from_slice(&(s.rings as u64).to_le_bytes());
            out.extend_from_slice(&s.inf.to_le_bytes());
            out.extend_from_slice(&(*d as u64).to_le_bytes());
        }
        for v in [
            self.s_bound_sq,
            self.reps as u128,
            self.k_mod as u128,
            self.k_bits as u128,
            self.ybar_max as u128,
            self.zbar_max as u128,
            self.lambda as u128,
            self.kappa_s as u128,
            self.kappa_v as u128,
            self.kappa_o as u128,
            self.odig as u128,
            self.n_rs as u128,
            self.n_rv as u128,
            self.tail_digit_bits as u128,
            self.tail_digits as u128,
            self.s_proven_sq,
        ] {
            out.extend_from_slice(&v.to_le_bytes());
        }
        for b in self.boxes_x.iter().chain(&self.boxes_r) {
            out.extend_from_slice(&(b.start as u64).to_le_bytes());
            out.extend_from_slice(&(b.rings as u64).to_le_bytes());
            out.extend_from_slice(&b.cx_max.to_le_bytes());
            out.extend_from_slice(&b.mask_max.to_le_bytes());
        }
        out.extend_from_slice(&self.tail_plan.transcript_bytes());
        out.extend_from_slice(&(self.tail_quad.chunk0 as u64).to_le_bytes());
        if !self.cb_rings.is_empty() {
            out.extend_from_slice(&(self.cb_rings.len() as u64).to_le_bytes());
            for &r in &self.cb_rings {
                out.extend_from_slice(&(r as u64).to_le_bytes());
            }
        }
        out
    }

    /// Canonical descriptor binding both the shape and `crs_seed` into Fiat-Shamir transcripts.
    pub fn descriptor_with_crs(&self, crs_seed: &[u8; 32]) -> Vec<u8> {
        let mut out = self.descriptor();
        out.extend_from_slice(crs_seed);
        out
    }

    /// Choose parameters for a witness laid out as `segments` with honest `||s||_2^2 <= s_bound_sq`.
    pub fn new(tier: SecurityTier, segments: &[LnpSegment], s_bound_sq: u128) -> Option<Self> {
        Self::new_with_binary(tier, segments, s_bound_sq, &[])
    }

    /// [`Self::new`] with caller segments whose every coefficient is proven to lie in `{0, 1}`:
    /// `binary[i]` marks segment `i` (missing entries are `false`). A binary segment has `inf == 1`.
    /// Its rings join the projection bits, so the unweighted sum `sum b (b - 1) = 0 (mod p)`
    /// covers them under the same no-wraparound bound.
    pub fn new_with_binary(
        tier: SecurityTier,
        segments: &[LnpSegment],
        s_bound_sq: u128,
        binary: &[bool],
    ) -> Option<Self> {
        let s_rings = segments.iter().try_fold(0usize, |n, s| n.checked_add(s.rings))?;
        if s_rings == 0 || s_bound_sq == 0 || binary.len() > segments.len() {
            return None;
        }
        let reps = tier.jl_reps();
        let lambda = match tier {
            SecurityTier::Everyday80 => 2,
            SecurityTier::Standard128 => 3,
        };
        let l1 = tier.chal71_l1();
        // Hoeffding over `256 reps` rows: `256 reps * 2 exp(-K^2 / (2 beta^2)) <= 2^-128` needs
        // `K >= beta * sqrt(2 ln 2 (129 + log2(256 reps)))`, which `K = 14 beta` meets for `reps <= 2`
        // (`2 ln 2 * 138 = 191.3 < 196`).
        let (k_mod, k_bits) = lnp_lite_projection_modulus(s_bound_sq)?;
        let seg_digits: Vec<usize> = segments
            .iter()
            .map(|s| if s.inf < (1 << (COMMIT_DIGIT_BITS - 1)) { 1 } else { digits_for(s.inf, COMMIT_DIGIT_BITS) })
            .collect();
        let n_ub = (reps * JL_ROWS * k_bits as usize).div_ceil(DEG71);
        let n_wt = (reps * 2 * JL_ROWS).div_ceil(DEG71);
        // Keep ranges until the projection budget has ruled out oversized layouts.
        let mut binary_ranges = Vec::new();
        let mut off_st = 0usize;
        for (i, (seg, &dg)) in segments.iter().zip(&seg_digits).enumerate() {
            let end = off_st.checked_add(seg.rings.checked_mul(dg)?)?;
            if binary.get(i).copied().unwrap_or(false) {
                if seg.inf != 1 || dg != 1 {
                    return None;
                }
                binary_ranges.push(off_st..end);
            }
            off_st = end;
        }
        let caller: usize = binary_ranges.iter().map(|r| r.len()).sum();
        let n_b = (n_ub + n_wt).checked_add(caller)?;
        let n_e = n_b.div_ceil(DEG71);
        // At most one of w_j and t_j per row. All caller bits may be set.
        let internal = reps * JL_ROWS * (k_bits as usize + 1);
        let h_proj2 = u64::try_from(internal.checked_add(caller.checked_mul(DEG71)?)?).ok()?;
        // `Mbar = 512 H`: acceptance `((2T + 1) / (2 Mbar + 1))^256 >= e^{-1/2}`.
        let ybar_max = h_proj2.checked_mul(512)?;
        let zbar_max = ybar_max - h_proj2;
        // No wraparound of the binary residual: `#b coefficients * (2T)(2T + 1) < p`.
        let n_bc = n_b as u128 * DEG71 as u128;
        let t2 = 2 * zbar_max as u128;
        if n_bc.checked_mul(t2)?.checked_mul(t2 + 1)? >= P as u128 {
            return None;
        }
        let cb_rings: Vec<_> = binary_ranges.into_iter().flatten().collect();
        let v0_wire = ProjectionWire::new(reps * JL_ROWS, k_mod, caller != 0);
        let zbar_wire = ProjectionWire::new(JL_ROWS, 2 * zbar_max + 1, caller != 0);
        let ybar_digits = digits_for(ybar_max, COMMIT_DIGIT_BITS);
        let s_proven_sq = lnp_lite_proven_sq(s_bound_sq)?;

        let mut kappa_s = 4usize;
        let mut kappa_v = 4usize;
        let mut kappa_o = 2usize;
        for _ in 0..16 {
            let n_rs = mlwe_hiding_min_blinders(kappa_s + lambda + 1, BLIND_HALF, tier);
            let n_rv = mlwe_hiding_min_blinders(kappa_v, BLIND_HALF, tier);
            let mut shape = Self {
                tier,
                segments: segments.to_vec(),
                s_rings,
                s_bound_sq,
                seg_digits: seg_digits.clone(),
                reps,
                k_mod,
                k_bits,
                n_ub,
                n_wt,
                cb_rings: cb_rings.clone(),
                v0_wire,
                zbar_wire,
                n_b,
                n_e,
                h_proj2,
                ybar_max,
                zbar_max,
                ybar_digits,
                lambda,
                kappa_s,
                kappa_v,
                kappa_o,
                odig: 0,
                n_rs,
                n_rv,
                boxes_x: Vec::new(),
                boxes_r: Vec::new(),
                tail_digit_bits: 0,
                tail_digits: 0,
                tail_plan: OuterLabPlan { tier, n0: 0, in_bound_sq: 0, rounds: Vec::new() },
                tail_quad: OuterQuad { groups: 0, chunk0: 0, pairs: Vec::new() },
                s_proven_sq,
            };
            shape.set_boxes(l1);
            shape.set_tail()?;
            let (beta_sq, beta_o_sq) = shape.binding_beta_sq()?;
            let nks = sis_rank_ring71_for_tier(beta_sq, 1, tier);
            let nko = sis_rank_ring71_for_tier(beta_o_sq, 1, tier);
            if nks == kappa_s && nks == kappa_v && nko == kappa_o {
                return Some(shape);
            }
            kappa_s = nks;
            kappa_v = nks;
            kappa_o = nko;
        }
        None
    }

    /// Module-SIS lift norms `(beta_A^2, beta_o^2)`: `A_1`, `A_2` bind `||z - z'||_2 <= 2 sqrt(G T)` where
    /// `T = jl_proven_sq(tail in_bound_sq)` bounds the tail witness and `G = sum_d 2^{2 b_T d}`
    /// recomposes `z` from its tail digits; the outer commitments bind tail digits directly (`2 sqrt(T)`).
    pub fn binding_beta_sq(&self) -> Option<(u128, u128)> {
        let mut g = 0u128;
        for d in 0..self.tail_digits {
            let sh = 2 * self.tail_digit_bits as usize * d;
            if sh >= 128 {
                return None;
            }
            g = g.checked_add(1u128 << sh)?;
        }
        let tail_proven = jl_proven_sq(self.tail_plan.in_bound_sq)?;
        Some((tail_proven.checked_mul(g)?.checked_mul(4)?, tail_proven.checked_mul(4)?))
    }

    fn set_boxes(&mut self, l1: u64) {
        let mut x_runs: Vec<(usize, u64, MulKind)> = Vec::new();
        for (s, &d) in self.segments.iter().zip(&self.seg_digits) {
            let inf = if d == 1 { s.inf } else { 1 << (COMMIT_DIGIT_BITS - 1) };
            x_runs.push((s.rings * d, inf, MulKind::General));
        }
        x_runs.push((self.n_ub, 1, MulKind::General));
        let ydig_inf = if self.ybar_digits == 1 { self.ybar_max } else { 1 << (COMMIT_DIGIT_BITS - 1) };
        let s_e = (DEG71 * DEG71) as u64;
        x_runs.extend_from_slice(&[
            (self.n_wt, 1, MulKind::General),
            (4 * self.ybar_digits, ydig_inf, MulKind::General),
            (self.n_b, 71, MulKind::General),
            (self.n_e, DEG71 as u64, MulKind::General),
            (self.n_e, 2 * DEG71 as u64, MulKind::General),
            (self.n_e, s_e, MulKind::Constant),
            (self.n_e, s_e, MulKind::MonomialX),
        ]);
        let r_runs = [(self.n_rs, BLIND_HALF, MulKind::General), (self.n_rv, BLIND_HALF, MulKind::General)];
        let n_coef = (x_runs.iter().map(|r| r.0).sum::<usize>() + self.n_rs + self.n_rv) * DEG71;
        // `M = B R` with `R >= #coefficients`: acceptance `prod (1 - 2B / (2M + 1))^{n} >= e^{-1}`.
        let ratio = (n_coef as u64).next_power_of_two();
        let mk = |runs: &[(usize, u64, MulKind)]| -> Vec<BoxSeg> {
            let mut out = Vec::new();
            let mut start = 0usize;
            for &(rings, inf, kind) in runs {
                let cx_max = match kind {
                    MulKind::General => 2 * l1 * inf,
                    MulKind::Constant => 2 * inf,
                    MulKind::MonomialX => 4 * inf,
                };
                if rings > 0 {
                    out.push(BoxSeg { start, rings, cx_max, mask_max: cx_max * ratio });
                }
                start += rings;
            }
            out
        };
        self.boxes_x = mk(&x_runs);
        self.boxes_r = mk(&r_runs);
    }

    fn set_tail(&mut self) -> Option<()> {
        let max_a = self.boxes_x.iter().chain(&self.boxes_r).map(BoxSeg::accept_max).max()?;
        let mut best: Option<(usize, u32, usize, usize, OuterLabPlan, OuterQuad)> = None;
        for d_t in 2..=4usize {
            let mut bits = 4u32;
            while digits_for(max_a, bits) > d_t {
                bits += 1;
            }
            let odig = digits_for(P / 2, bits);
            let Some((plan, quad)) = self.tail_plan_for(d_t, bits, odig) else { continue };
            let est = crate::outer_lab::estimate_outer_lab_bytes(&plan);
            if best.as_ref().is_none_or(|b| est < b.0) {
                best = Some((est, bits, d_t, odig, plan, quad));
            }
        }
        let (_, bits, d_t, odig, plan, quad) = best?;
        self.tail_digit_bits = bits;
        self.tail_digits = d_t;
        self.odig = odig;
        self.tail_plan = plan;
        self.tail_quad = quad;
        Some(())
    }

    fn tail_plan_for(&self, d_t: usize, bits: u32, odig: usize) -> Option<(OuterLabPlan, OuterQuad)> {
        let n_t = self.n_tail_logical();
        let n_x = self.n_x();
        let n_raw = 2 * (self.kappa_s + self.kappa_v) * odig;
        let half = 1u128 << (bits - 1);
        let in_bound_sq = ((d_t * n_t + n_raw) * DEG71) as u128 * (half * half);
        let groups = 2 * d_t;
        let mut n0 = d_t * n_t + n_raw + groups * 8;
        let mut seen = Vec::with_capacity(8);
        for _ in 0..8 {
            seen.push(n0);
            let plan = OuterLabPlan::build_for_tier(n0, in_bound_sq, self.tier)?;
            let a0 = plan.rounds[0].arity;
            let later: usize = plan.rounds[1..].iter().map(|r| r.arity).product();
            let chunk0 = n_x.div_ceil(a0).div_ceil(later) * later;
            let need = d_t * (n_t - 2 * n_x) + n_raw + groups * a0 * chunk0;
            let bw0 = need.div_ceil(a0).max(groups * chunk0 + 1);
            let n0_new = a0 * bw0;
            let final_plan = if plan.n0 == n0_new && plan.rounds[0].bw * a0 == n0_new {
                Some(plan)
            } else if seen.contains(&n0_new) {
                // Break 2-cycle schedule oscillations by pinning the current schedule at `n0_new`.
                let spec: Vec<(usize, bool, bool, u32)> = plan
                    .rounds
                    .iter()
                    .map(|r| (r.arity, r.commit_t, r.commit_h, r.digit_bits))
                    .collect();
                OuterLabPlan::from_schedule_for_tier(n0_new, in_bound_sq, &spec, self.tier)
                    .filter(|p| p.n0 == n0_new && p.rounds[0].bw * a0 == n0_new)
            } else {
                None
            };
            if let Some(plan) = final_plan {
                let mut pairs = Vec::with_capacity(d_t * d_t);
                for d in 0..d_t {
                    for e in 0..d_t {
                        let scale = Fp::TWO.pow((bits as usize * (d + e)) as u64);
                        pairs.push((2 * d, 2 * e + 1, Ring71Coeff::constant(scale)));
                    }
                }
                let quad = OuterQuad { groups, chunk0, pairs };
                return quad.fits(&plan).then_some((plan, quad));
            }
            n0 = n0_new;
        }
        None
    }

    /// Round-0 tail positions: digit `d` of logical tail ring `l` at `pos[l][d]`, then one position per
    /// raw digit ring (`pos[n_tail_logical + i][0]`).
    fn tail_positions(&self) -> Vec<Vec<usize>> {
        let d_t = self.tail_digits;
        let n_t = self.n_tail_logical();
        let plan = &self.tail_plan;
        let quad = &self.tail_quad;
        let mut pos = vec![vec![usize::MAX; d_t]; n_t];
        for i in 0..self.n_x() {
            for d in 0..d_t {
                pos[self.x_index(i)][d] = quad.round0_quad_index(plan, 2 * d, i);
                pos[self.y_index(i)][d] = quad.round0_quad_index(plan, 2 * d + 1, i);
            }
        }
        let mut j = 0usize;
        for row in pos.iter_mut() {
            if row[0] == usize::MAX {
                for slot in row.iter_mut() {
                    *slot = quad.round0_rest_index(plan, j);
                    j += 1;
                }
            }
        }
        for _ in 0..self.n_raw() {
            pos.push(vec![quad.round0_rest_index(plan, j)]);
            j += 1;
        }
        pos
    }

    /// Exact `log2` of the accepted masked-opening box volume ratio (for reporting): expected
    /// attempts `prod_seg ((2M + 1) / (2A + 1))^{70 rings}`.
    #[cfg(feature = "std")]
    pub fn expected_attempts(&self) -> f64 {
        let mut l = 0.0f64;
        for b in self.boxes_x.iter().chain(&self.boxes_r) {
            let ratio = (2 * b.mask_max + 1) as f64 / (2 * b.accept_max() + 1) as f64;
            l += (b.rings * DEG71) as f64 * ratio.ln();
        }
        l.exp()
    }
}

// ---------------------------------------------------------------------------------------------
// CRS.

/// Upper bound on rejection-sampling retries in Step 2 (`zbar`) and Step 5 (masked opening) of
/// [`prove_lnp_lite`], guaranteeing termination on malformed or out-of-bounds witnesses.
pub const LNP_LITE_MAX_TRIALS: u32 = 256;
/// Restarts of the first projection in Step 1 before the witness is refused as too large.
pub const LNP_LITE_MAX_PROJ_RESTARTS: u32 = 64;

pub struct LnpLiteCrs {
    /// Transparent seed this CRS was expanded from (bound into every standalone and embedded transcript).
    pub seed: [u8; 32],
    pub a1: Vec<Vec<Ring71Ntt>>,
    pub a1r: Vec<Vec<Ring71Ntt>>,
    pub a_g: Vec<Vec<Ring71Ntt>>,
    pub phi_rand: Vec<Ring71Ntt>,
    pub a2: Vec<Vec<Ring71Ntt>>,
    pub a2r: Vec<Vec<Ring71Ntt>>,
    pub b_ts: Vec<Vec<Ring71Ntt>>,
    pub b_tv: Vec<Vec<Ring71Ntt>>,
    pub b_w: Vec<Vec<Ring71Ntt>>,
    pub tail: OuterLabCrs,
}

fn sample_mat(rng: &mut XofRng, rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
    let seeds: Vec<[u8; 32]> = (0..rows)
        .map(|_| {
            let mut s = [0u8; 32];
            rng.fill(&mut s);
            s
        })
        .collect();
    par::map_range(rows, 1, |r| {
        let mut rr = XofRng::from_seed(seeds[r]);
        (0..cols).map(|_| Ring71Coeff(core::array::from_fn(|_| rr.fp())).to_ntt()).collect()
    })
}

impl LnpLiteCrs {
    pub fn setup(shape: &LnpLiteShape, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let a1 = sample_mat(&mut rng, shape.kappa_s, shape.n_st());
        let a1r = sample_mat(&mut rng, shape.kappa_s, shape.n_rs);
        let a_g = sample_mat(&mut rng, shape.lambda, shape.n_rs);
        let phi_rand = sample_mat(&mut rng, 1, shape.n_rs).pop().unwrap_or_default();
        let a2 = sample_mat(&mut rng, shape.kappa_v, shape.n_vt());
        let a2r = sample_mat(&mut rng, shape.kappa_v, shape.n_rv);
        let b_ts = sample_mat(&mut rng, shape.kappa_o, shape.kappa_s * shape.odig);
        let b_tv = sample_mat(&mut rng, shape.kappa_o, shape.kappa_v * shape.odig);
        let b_w = sample_mat(&mut rng, shape.kappa_o, (shape.kappa_s + shape.kappa_v) * shape.odig);
        let mut tail_seed = [0u8; 32];
        rng.fill(&mut tail_seed);
        let tail = OuterLabCrs::setup(&shape.tail_plan, tail_seed);
        Self { seed, a1, a1r, a_g, phi_rand, a2, a2r, b_ts, b_tv, b_w, tail }
    }
}

// ---------------------------------------------------------------------------------------------
// Statement, proof, errors.

/// The caller's relation over `s`: `<lin, s> = rhs` in `GF(p61^70)` and
/// `<weights_t, coeffs(s)> = target_t` in `F_p` for every trace constraint `t`.
pub struct LnpStatement {
    pub lin: Vec<Ring71Ntt>,
    pub rhs: Ring71Coeff,
    pub traces: Vec<(Vec<Fp>, Fp)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LnpLiteProof {
    /// Outer commitment `B_ts G^{-1}(t_s)` to the hiding commitment `t_s = A_1 s~ + A_1' r_s`.
    pub u_ts: Vec<Ring71Coeff>,
    pub tau: Vec<Fp>,
    /// `reps * 256` low parts `v0 in [-K/2, K/2)`.
    pub v0: Vec<i64>,
    /// Outer commitment `B_tv G^{-1}(t_v)` to `t_v = A_2 v~ + A_2' r_v`.
    pub u_tv: Vec<Ring71Coeff>,
    /// `256` second-projection values `zbar in [-T, T]`.
    pub zbar: Vec<i64>,
    pub h: Vec<Ring71Coeff>,
    /// Outer commitment `B_w G^{-1}(w_s || w_v)` to the masking commitments.
    pub u_w: Vec<Ring71Coeff>,
    pub u: Ring71Coeff,
    pub v: Ring71Coeff,
    pub tail: OuterLabProof,
}

/// Prover-side counters (not on the wire).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LnpLiteStats {
    pub proj_restarts: u32,
    pub zbar_rejections: u32,
    pub opening_rejections: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LnpError {
    Shape,
    /// The honest witness exceeds a declared segment or `l_2` bound.
    WitnessBound,
    Prove(ProveError),
}

impl From<ProveError> for LnpError {
    fn from(e: ProveError) -> Self {
        Self::Prove(e)
    }
}

/// Byte breakdown of an [`LnpLiteProof`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LnpLiteBytes {
    pub commitments: usize,
    pub projections: usize,
    pub garbage: usize,
    pub tail: usize,
}

impl LnpLiteBytes {
    pub const fn total(&self) -> usize {
        self.commitments + self.projections + self.garbage + self.tail
    }
}

fn pack_unsigned(vals: impl Iterator<Item = u64>, bits: u32, out: &mut Vec<u8>) {
    let mut acc = 0u128;
    let mut n = 0u32;
    for v in vals {
        acc |= (v as u128) << n;
        n += bits;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
}

fn unpack_unsigned(bytes: &[u8], count: usize, bits: u32) -> Option<Vec<u64>> {
    if bytes.len() != (count * bits as usize).div_ceil(8) {
        return None;
    }
    let mut out = Vec::with_capacity(count);
    let mut acc = 0u128;
    let mut n = 0u32;
    let mut it = bytes.iter();
    let mask = (1u128 << bits) - 1;
    for _ in 0..count {
        while n < bits {
            acc |= (*it.next()? as u128) << n;
            n += 8;
        }
        out.push((acc & mask) as u64);
        acc >>= bits;
        n -= bits;
    }
    // Canonical: unused high bits of the final byte must be zero.
    if acc != 0 {
        return None;
    }
    Some(out)
}

/// Binary caller segments introduce a new shape descriptor. For these shapes pack
/// the whole vector as a little-endian integer in its exact radix. The first
/// projection uses K=2114 at Standard128, just over the 11-bit boundary. Existing
/// shapes keep the original fixed-bit encoding and transcript.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ProjectionWire {
    count: usize,
    radix: u64,
    bytes: usize,
    dense: bool,
}

impl ProjectionWire {
    fn new(count: usize, radix: u64, dense: bool) -> Self {
        let bytes = if dense {
            // The largest vector encodes radix^count - 1. Compute its width once,
            // with integer arithmetic, outside the proof and verification loops.
            let mut max = Vec::new();
            for _ in 0..count {
                Self::push_digit(&mut max, radix, radix - 1);
            }
            max.len()
        } else {
            (count * log2_ceil(radix as u128) as usize).div_ceil(8)
        };
        Self { count, radix, bytes, dense }
    }

    fn push_digit(buf: &mut Vec<u8>, radix: u64, digit: u64) {
        let mut carry = digit as u128;
        for byte in buf.iter_mut() {
            carry += *byte as u128 * radix as u128;
            *byte = carry as u8;
            carry >>= 8;
        }
        while carry != 0 {
            buf.push(carry as u8);
            carry >>= 8;
        }
    }

    fn encode(self, vals: impl DoubleEndedIterator<Item = u64>, out: &mut Vec<u8>) {
        if !self.dense {
            return pack_unsigned(vals, log2_ceil(self.radix as u128), out);
        }
        let mut buf = Vec::with_capacity(self.bytes);
        for v in vals.rev() {
            Self::push_digit(&mut buf, self.radix, v);
        }
        buf.resize(self.bytes, 0);
        out.extend_from_slice(&buf);
    }

    fn decode(self, bytes: &[u8]) -> Option<Vec<u64>> {
        if bytes.len() != self.bytes {
            return None;
        }
        if !self.dense {
            let v = unpack_unsigned(bytes, self.count, log2_ceil(self.radix as u128))?;
            return v.iter().all(|&x| x < self.radix).then_some(v);
        }
        let mut buf = bytes.to_vec();
        let mut out = Vec::with_capacity(self.count);
        for _ in 0..self.count {
            let mut rem = 0u128;
            for byte in buf.iter_mut().rev() {
                let x = (rem << 8) + *byte as u128;
                *byte = (x / self.radix as u128) as u8;
                rem = x % self.radix as u128;
            }
            out.push(rem as u64);
        }
        // Reject encodings >= radix^count instead of reducing them modulo that power.
        buf.iter().all(|&x| x == 0).then_some(out)
    }
}

impl LnpLiteProof {
    pub fn bytes(&self, shape: &LnpLiteShape) -> LnpLiteBytes {
        let rings = |n: usize| n * RING71_WIRE_BYTES;
        LnpLiteBytes {
            commitments: rings(self.u_ts.len() + self.u_tv.len() + self.u_w.len()),
            projections: shape.v0_wire.bytes + shape.zbar_wire.bytes,
            garbage: 8 * self.tau.len() + rings(self.h.len() + 2),
            tail: self.tail.wire_bytes(),
        }
    }

    pub fn to_bytes(&self, shape: &LnpLiteShape) -> Vec<u8> {
        let mut out = Vec::new();
        let ring = |out: &mut Vec<u8>, e: &Ring71Coeff| out.extend_from_slice(&e.to_wire_bytes());
        for e in &self.u_ts {
            ring(&mut out, e);
        }
        for t in &self.tau {
            out.extend_from_slice(&t.value().to_le_bytes());
        }
        let half = (shape.k_mod / 2) as i64;
        shape.v0_wire.encode(self.v0.iter().map(|&v| (v + half) as u64), &mut out);
        for e in &self.u_tv {
            ring(&mut out, e);
        }
        let zm = shape.zbar_max as i64;
        shape.zbar_wire.encode(self.zbar.iter().map(|&v| (v + zm) as u64), &mut out);
        for e in self.h.iter().chain(&self.u_w) {
            ring(&mut out, e);
        }
        ring(&mut out, &self.u);
        ring(&mut out, &self.v);
        out.extend_from_slice(&self.tail.to_bytes());
        out
    }

    pub fn from_bytes(shape: &LnpLiteShape, mut bytes: &[u8]) -> Option<Self> {
        fn take<'a>(b: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
            let (h, t) = b.split_at_checked(n)?;
            *b = t;
            Some(h)
        }
        fn rings(b: &mut &[u8], n: usize) -> Option<Vec<Ring71Coeff>> {
            (0..n)
                .map(|_| Ring71Coeff::from_wire_bytes(take(b, RING71_WIRE_BYTES)?.try_into().ok()?))
                .collect()
        }
        let u_ts = rings(&mut bytes, shape.kappa_o)?;
        let tau = (0..shape.lambda)
            .map(|_| {
                let v = u64::from_le_bytes(take(&mut bytes, 8)?.try_into().ok()?);
                (v < P).then(|| Fp::new(v))
            })
            .collect::<Option<Vec<_>>>()?;
        let v0_raw = shape.v0_wire.decode(take(&mut bytes, shape.v0_wire.bytes)?)?;
        let half = (shape.k_mod / 2) as i64;
        let v0 = v0_raw.iter().map(|&v| v as i64 - half).collect();
        let u_tv = rings(&mut bytes, shape.kappa_o)?;
        let z_raw = shape.zbar_wire.decode(take(&mut bytes, shape.zbar_wire.bytes)?)?;
        let zm = shape.zbar_max as i64;
        let zbar = z_raw.iter().map(|&v| v as i64 - zm).collect();
        let h = rings(&mut bytes, shape.lambda)?;
        let u_w = rings(&mut bytes, shape.kappa_o)?;
        let mut uv = rings(&mut bytes, 2)?;
        let v = uv.pop()?;
        let u = uv.pop()?;
        let tail = OuterLabProof::from_bytes(&shape.tail_plan, bytes)?;
        Some(Self { u_ts, tau, v0, u_tv, zbar, h, u_w, u, v, tail })
    }
}

// ---------------------------------------------------------------------------------------------
// Exact uniform sampling and packing helpers.

/// Uniform on `[0, n)` by rejection (no modulo bias).
fn uniform_below(rng: &mut XofRng, n: u64) -> u64 {
    debug_assert!(n > 0);
    let lim = (u64::MAX / n) * n;
    loop {
        let x = rng.next_u64();
        if x < lim {
            return x % n;
        }
    }
}

/// Uniform on `[-m, m]`.
fn uniform_sym(rng: &mut XofRng, m: u64) -> i64 {
    uniform_below(rng, 2 * m + 1) as i64 - m as i64
}

fn rand_ring_sym(rng: &mut XofRng, m: u64) -> Ring71Coeff {
    Ring71Coeff::from_signed(&core::array::from_fn(|_| uniform_sym(rng, m)))
}

fn rand_blinder(rng: &mut XofRng) -> Ring71Coeff {
    Ring71Coeff::from_signed(&core::array::from_fn(|_| uniform_below(rng, 2 * BLIND_HALF) as i64 - BLIND_HALF as i64 + 1))
}

fn pack_flat(vals: &[i64], rings: usize) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; rings];
    for (i, &v) in vals.iter().enumerate() {
        out[i / DEG71].0[i % DEG71] = fp_from_signed(v);
    }
    out
}

fn ntt_vec(v: &[Ring71Coeff]) -> Vec<Ring71Ntt> {
    par::map_range(v.len(), 32, |i| v[i].to_ntt())
}

fn mat_vec(mat: &[Vec<Ring71Ntt>], v: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
    par::map_range(mat.len(), 1, |r| dot71(&mat[r], v))
}

fn add_vecs(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    a.iter().zip(b).map(|(x, y)| x.add(y)).collect()
}

fn absorb_rings<T: WordChannel>(tr: &mut T, label: &[u8], v: &[Ring71Coeff]) {
    tr.absorb_words(label, &[v.len() as u64]);
    for e in v {
        tr.absorb_bytes(label, &e.to_wire_bytes());
    }
}

fn absorb_ints<T: WordChannel>(tr: &mut T, label: &[u8], v: &[i64]) {
    let words: Vec<u64> = v.iter().map(|&x| x as u64).collect();
    tr.absorb_words(label, &words);
}

/// Balanced residue of `v` modulo even `k` in `[-k/2, k/2)`.
fn bmod(v: i128, k: i128) -> i128 {
    let r = (v + k / 2).rem_euclid(k);
    r - k / 2
}

/// `<x, y>` over the `X`/`Y` groups: `sum_i X_i(x) * Y_i(y)`.
fn qb(shape: &LnpLiteShape, x: &[Ring71Ntt], y: &[Ring71Ntt]) -> Ring71Coeff {
    let n = shape.n_x();
    let xs: Vec<Ring71Ntt> = (0..n).map(|i| x[shape.x_index(i)]).collect();
    let ys: Vec<Ring71Ntt> = (0..n).map(|i| y[shape.y_index(i)]).collect();
    dot71(&xs, &ys)
}

// ---------------------------------------------------------------------------------------------
// Aggregation challenges and the aggregated functionals.

/// Verifier coins of the aggregation step.
#[derive(Clone, Debug)]
pub struct AggChals {
    pub mu_p1: Vec<Vec<Fp>>,
    pub mu_p2: Vec<Vec<Fp>>,
    pub mu_tr: Vec<Vec<Fp>>,
    pub psi_yb: Vec<Vec<Ring71Coeff>>,
    pub psi_ye: Vec<Vec<Ring71Coeff>>,
    pub mu_e: Vec<Vec<[Fp; DEG71]>>,
    pub mu_es: Vec<Vec<[Fp; DEG71]>>,
    pub mu_f: Vec<Vec<[Fp; DEG71]>>,
    pub mu_bin: Vec<Fp>,
}

fn sample_agg<T: WordChannel>(tr: &mut T, shape: &LnpLiteShape, n_traces: usize) -> AggChals {
    tr.absorb_words(LABEL_AGG, &[n_traces as u64]);
    let lam = shape.lambda;
    let fps = |tr: &mut T, n: usize| -> Vec<Fp> { (0..n).map(|_| tr.challenge::<Fp>()).collect() };
    let arr = |tr: &mut T| -> [Fp; DEG71] { core::array::from_fn(|_| tr.challenge::<Fp>()) };
    let mut c = AggChals {
        mu_p1: Vec::new(),
        mu_p2: Vec::new(),
        mu_tr: Vec::new(),
        psi_yb: Vec::new(),
        psi_ye: Vec::new(),
        mu_e: Vec::new(),
        mu_es: Vec::new(),
        mu_f: Vec::new(),
        mu_bin: Vec::new(),
    };
    for _ in 0..lam {
        c.mu_p1.push(fps(tr, shape.reps * JL_ROWS));
        c.mu_p2.push(fps(tr, JL_ROWS));
        c.mu_tr.push(fps(tr, n_traces));
        c.psi_yb.push((0..shape.n_b).map(|_| Ring71Coeff(core::array::from_fn(|_| tr.challenge::<Fp>()))).collect());
        c.psi_ye.push((0..shape.n_e).map(|_| Ring71Coeff(core::array::from_fn(|_| tr.challenge::<Fp>()))).collect());
        c.mu_e.push((0..shape.n_e).map(|_| arr(tr)).collect());
        c.mu_es.push((0..shape.n_e).map(|_| arr(tr)).collect());
        c.mu_f.push((0..shape.n_e).map(|_| arr(tr)).collect());
        c.mu_bin.push(tr.challenge::<Fp>());
    }
    c
}

/// Aggregated functionals: `H_i(x) = <Phi_i, x1> + mu_bin_i <X(x), Y(x)> + kappa_i` with
/// `Tr(H_i) = sum_j mu_j * (constraint j)`.
struct Aggregated {
    phi: Vec<Vec<Ring71Ntt>>,
    kappa: Vec<Ring71Coeff>,
}

#[allow(clippy::too_many_arguments)]
fn build_aggregated(
    shape: &LnpLiteShape,
    stmt: &LnpStatement,
    pi: &JlMatrix,
    pibar: &JlMatrix,
    v0: &[i64],
    zbar: &[i64],
    ch: &AggChals,
) -> Aggregated {
    let lam = shape.lambda;
    let n_st = shape.n_st();
    let n_x1 = shape.n_x1();
    let k = Fp::new(shape.k_mod);
    let half_k = Fp::new(shape.k_mod / 2);
    let inv70 = Fp::new(70).inverse();
    let ones = Ring71Coeff::coeff_dual(&[Fp::ONE; DEG71]);
    let w_s = pi.combine_all(&ch.mu_p1);
    let w_b = pibar.combine_all(&ch.mu_p2);
    let mut phi = Vec::with_capacity(lam);
    let mut kappa = Vec::with_capacity(lam);
    for i in 0..lam {
        // F_p weights over all x1 coefficients.
        let mut wts = vec![Fp::ZERO; n_x1 * DEG71];
        let mut s_w = w_s[i].clone();
        for ((tw, _), &m) in stmt.traces.iter().zip(&ch.mu_tr[i]) {
            for (a, &b) in s_w.iter_mut().zip(tw) {
                *a += m * b;
            }
        }
        // `s = sum_d 2^{7d} digit_d` per segment.
        let mut off_x = 0usize;
        let mut off_s = 0usize;
        for (seg, &dg) in shape.segments.iter().zip(&shape.seg_digits) {
            for d in 0..dg {
                let rad = Fp::new(1u64 << (COMMIT_DIGIT_BITS as usize * d));
                let dst = (off_x + d * seg.rings) * DEG71;
                let src = off_s * DEG71;
                for t in 0..seg.rings * DEG71 {
                    wts[dst + t] = s_w[src + t] * rad;
                }
            }
            off_x += seg.rings * dg;
            off_s += seg.rings;
        }
        // First projection rows: `Pi s + sum_l 2^l bit - K/2 - K w + K t - v0 = 0`.
        let mut cst = Fp::ZERO;
        let ub0 = shape.off_ub() * DEG71;
        let kb = shape.k_bits as usize;
        for (rj, &m) in ch.mu_p1[i].iter().enumerate() {
            for l in 0..kb {
                wts[ub0 + rj * kb + l] += m * Fp::new(1u64 << l);
            }
            let r = rj / JL_ROWS;
            let j = rj % JL_ROWS;
            wts[(n_st + 0) * DEG71 + r * 2 * JL_ROWS + j] -= m * k;
            wts[n_st * DEG71 + r * 2 * JL_ROWS + JL_ROWS + j] += m * k;
            cst -= m * (half_k + fp_from_signed(v0[rj]));
        }
        // Second projection rows: `Pibar b + ybar - zbar = 0`.
        for j in 0..shape.n_b {
            let dst = shape.b_index(j) * DEG71;
            for t in 0..DEG71 {
                wts[dst + t] += w_b[i][j * DEG71 + t];
            }
        }
        for (j, &m) in ch.mu_p2[i].iter().enumerate() {
            for d in 0..shape.ybar_digits {
                let rad = Fp::new(1u64 << (COMMIT_DIGIT_BITS as usize * d));
                wts[(n_st + shape.off_y() + 4 * d) * DEG71 + j] += m * rad;
            }
            cst -= m * fp_from_signed(zbar[j]);
        }
        for ((_, tgt), &m) in stmt.traces.iter().zip(&ch.mu_tr[i]) {
            cst -= m * *tgt;
        }
        let mut ph: Vec<Ring71Coeff> = par::map_range(n_x1, 32, |r| {
            let chunk: &[Fp; DEG71] = wts[r * DEG71..(r + 1) * DEG71].try_into().unwrap();
            if chunk.iter().all(|&x| x == Fp::ZERO) {
                Ring71Coeff::ZERO
            } else {
                Ring71Coeff::coeff_dual(chunk)
            }
        });
        // `Y_b = 71 sigma(b)`, `Y_E = sigma(E)`: `Tr(psi y - c sigma(psi) x) = sum_k mu_k (y - c sigma(x))_k`.
        let s71 = Fp::new(71);
        for j in 0..shape.n_b {
            let psi = &ch.psi_yb[i][j];
            let yi = n_st + shape.off_yb() + j;
            ph[yi] = ph[yi].add(psi);
            let bi = shape.b_index(j);
            ph[bi] = ph[bi].sub(&psi.conj().scale(s71));
        }
        for m in 0..shape.n_e {
            let psi = &ch.psi_ye[i][m];
            let yi = n_st + shape.off_ye() + m;
            let ei = n_st + shape.off_e() + m;
            ph[yi] = ph[yi].add(psi);
            ph[ei] = ph[ei].sub(&psi.conj());
            // `E_m[j] = S(b_{70 m + j})`.
            let mu = &ch.mu_e[i][m];
            ph[ei] = ph[ei].add(&Ring71Coeff::coeff_dual(mu));
            for jj in 0..DEG71 {
                let j = DEG71 * m + jj;
                if j < shape.n_b {
                    let bi = shape.b_index(j);
                    ph[bi] = ph[bi].sub(&ones.scale(mu[jj]));
                }
            }
            // `e*_m = S(E_m)` constant.
            let mu = &ch.mu_es[i][m];
            let si = n_st + shape.off_es() + m;
            ph[si] = ph[si].add(&Ring71Coeff::coeff_dual(mu));
            ph[ei] = ph[ei].sub(&ones.scale(mu[0]));
            // `f_m = -S(E_m) X`.
            let mu = &ch.mu_f[i][m];
            let fi = n_st + shape.off_f() + m;
            ph[fi] = ph[fi].add(&Ring71Coeff::coeff_dual(mu));
            ph[ei] = ph[ei].add(&ones.scale(mu[1]));
            // Binary residual, linear part `-71^2 / 70 e*` (`Tr(e*) = 70 S(E)`).
            ph[si] = ph[si].add(&Ring71Coeff::constant(Fp::ZERO - Fp::new(71 * 71) * inv70 * ch.mu_bin[i]));
        }
        phi.push(ntt_vec(&ph));
        kappa.push(Ring71Coeff::constant(cst * inv70));
    }
    Aggregated { phi, kappa }
}

/// The combined final constraint `f(x) = a_q <X, Y> + <phi, x1> + <phi_r, r_s> + f0`.
struct Final {
    phi: Vec<Ring71Ntt>,
    phi_r: Vec<Ring71Ntt>,
    a_q: Ring71Coeff,
    f0: Ring71Coeff,
}

fn build_final(
    shape: &LnpLiteShape,
    crs: &LnpLiteCrs,
    stmt: &LnpStatement,
    agg: &Aggregated,
    ch: &AggChals,
    h: &[Ring71Coeff],
    nu: &[Ring71Coeff],
) -> Final {
    let n_x1 = shape.n_x1();
    let nu_ntt: Vec<Ring71Ntt> = nu.iter().map(Ring71Coeff::to_ntt).collect();
    // `nu_0 * lin` on the digits of `s`.
    let mut lin_x = vec![Ring71Ntt::ZERO; n_x1];
    let mut off_x = 0usize;
    let mut off_s = 0usize;
    for (seg, &dg) in shape.segments.iter().zip(&shape.seg_digits) {
        for d in 0..dg {
            let rad = Fp::new(1u64 << (COMMIT_DIGIT_BITS as usize * d));
            for t in 0..seg.rings {
                lin_x[off_x + d * seg.rings + t] = stmt.lin[off_s + t].mul(&nu_ntt[0]).reduce().to_ntt().scale_fp(rad);
            }
        }
        off_x += seg.rings * dg;
        off_s += seg.rings;
    }
    let phi: Vec<Ring71Ntt> = par::map_range(n_x1, 16, |r| {
        let mut acc = lin_x[r].mul(&Ring71Coeff::one().to_ntt());
        for i in 0..shape.lambda {
            acc.add_assign(&agg.phi[i][r].mul(&nu_ntt[i + 1]));
        }
        acc.reduce().to_ntt()
    });
    let phi_r: Vec<Ring71Ntt> = (0..shape.n_rs)
        .map(|r| {
            let mut acc = crs.a_g[0][r].mul(&nu_ntt[1]);
            for i in 1..shape.lambda {
                acc.add_assign(&crs.a_g[i][r].mul(&nu_ntt[i + 1]));
            }
            acc.reduce().to_ntt()
        })
        .collect();
    let mut a_q = Ring71Coeff::ZERO;
    let mut f0 = Ring71Coeff::ZERO.sub(&nu[0].mul(&stmt.rhs));
    for i in 0..shape.lambda {
        a_q = a_q.add(&nu[i + 1].scale(ch.mu_bin[i]));
        f0 = f0.add(&nu[i + 1].mul(&agg.kappa[i].sub(&h[i])));
    }
    Final { phi, phi_r, a_q, f0 }
}

// ---------------------------------------------------------------------------------------------
// Prover.

/// Test-only deviations of a malicious prover (soundness falsifiers); all `false` in production.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct LnpTamper {
    /// Set one `ubar` bit to `2` (breaks the binary check).
    pub ubar_bit_two: bool,
    /// Flip one carry `w_j` without changing `v0` (breaks the first projection relation).
    pub carry_flip: bool,
    /// Perturb one `Y_b` ring (breaks `Y_b = 71 sigma(b)`).
    pub sigma_flip: bool,
    /// Perturb one packed sum `E[j]` (breaks `E[j] = S(b_j)`).
    pub epack_flip: bool,
    /// Skip the honest `||Pi s||_inf <= K` and witness-bound checks.
    pub skip_bounds: bool,
}

struct Committed {
    st: Vec<Ring71Coeff>,
    rs: Vec<Ring71Coeff>,
    ubar_u: Vec<u64>,
    t_s: Vec<Ring71Coeff>,
    u_ts: Vec<Ring71Coeff>,
    tau: Vec<Fp>,
    g: Vec<Ring71Coeff>,
}

fn commit_s(
    shape: &LnpLiteShape,
    crs: &LnpLiteCrs,
    s: &[Ring71Coeff],
    rng: &mut XofRng,
    tamper: &LnpTamper,
) -> Committed {
    let mut st = Vec::with_capacity(shape.n_st());
    let mut off = 0usize;
    for (seg, &dg) in shape.segments.iter().zip(&shape.seg_digits) {
        if dg == 1 {
            st.extend_from_slice(&s[off..off + seg.rings]);
        } else {
            let base = st.len();
            st.resize(base + dg * seg.rings, Ring71Coeff::ZERO);
            for t in 0..seg.rings {
                let mut digs = vec![Ring71Coeff::ZERO; dg];
                if tamper.skip_bounds {
                    for (k, &v) in s[off + t].0.iter().enumerate() {
                        let mut cur = centered_fp(v);
                        for d in &mut digs {
                            let (dig, next) = digit_pow2(cur, COMMIT_DIGIT_BITS);
                            d.0[k] = fp_from_signed(dig);
                            cur = next;
                        }
                    }
                } else {
                    decompose_balanced71_into(&s[off + t], COMMIT_DIGIT_BITS, &mut digs);
                }
                for (d, dig) in digs.into_iter().enumerate() {
                    st[base + d * seg.rings + t] = dig;
                }
            }
        }
        off += seg.rings;
    }
    let n_u = shape.reps * JL_ROWS;
    let ubar_u: Vec<u64> = (0..n_u).map(|_| uniform_below(rng, shape.k_mod)).collect();
    let kb = shape.k_bits as usize;
    let mut bits = vec![0i64; n_u * kb];
    for (rj, &u) in ubar_u.iter().enumerate() {
        for l in 0..kb {
            bits[rj * kb + l] = ((u >> l) & 1) as i64;
        }
    }
    if tamper.ubar_bit_two {
        // `U` unchanged as an integer: bit `0` becomes `2` and bit `1` drops by one, if set.
        if let Some(rj) = (0..n_u).find(|&rj| bits[rj * kb + 1] == 1 && bits[rj * kb] == 0) {
            bits[rj * kb] = 2;
            bits[rj * kb + 1] = 0;
        }
    }
    st.extend(pack_flat(&bits, shape.n_ub));
    let rs: Vec<Ring71Coeff> = (0..shape.n_rs).map(|_| rand_blinder(rng)).collect();
    let st_ntt = ntt_vec(&st);
    let rs_ntt = ntt_vec(&rs);
    let t_s = add_vecs(&mat_vec(&crs.a1, &st_ntt), &mat_vec(&crs.a1r, &rs_ntt));
    let g = mat_vec(&crs.a_g, &rs_ntt);
    let tau = g.iter().map(Ring71Coeff::trace).collect();
    let u_ts = mat_vec(&crs.b_ts, &ntt_vec(&odigits(shape, &t_s)));
    Committed { st, rs, ubar_u, t_s, u_ts, tau, g }
}

/// `G^{-1}(v)`: tail-digit decomposition of every ring of `v` (ring `k`, digit `d` at `k * odig + d`).
fn odigits(shape: &LnpLiteShape, v: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    let mut out = vec![Ring71Coeff::ZERO; v.len() * shape.odig];
    for (k, e) in v.iter().enumerate() {
        decompose_balanced71_into(e, shape.tail_digit_bits, &mut out[k * shape.odig..(k + 1) * shape.odig]);
    }
    out
}

/// The public messages a tail is proven against, and the prover-only digits of `t_s`, `t_v`, `w_s`, `w_v`.
struct TailPublic<'a> {
    u_ts: &'a [Ring71Coeff],
    u_tv: &'a [Ring71Coeff],
    u_w: &'a [Ring71Coeff],
    u: &'a Ring71Coeff,
    v: &'a Ring71Coeff,
    c: &'a Ring71Coeff,
}

fn centered_coeffs(v: &[Ring71Coeff]) -> Vec<i64> {
    v.iter().flat_map(|e| e.centered()).collect()
}

/// Prove the caller's relation over `s` in zero knowledge. `stmt` is called exactly once, after
/// `t_s`, `v0`, `t_v` and `zbar` are bound into `tr` (its challenges may come from `tr`).
pub fn prove_lnp_lite<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    s: &[Ring71Coeff],
    stmt: impl FnOnce(&mut T) -> LnpStatement,
    rng: &mut XofRng,
) -> Result<(LnpLiteProof, LnpLiteStats), LnpError> {
    prove_lnp_lite_tampered(crs, shape, tr, s, stmt, rng, &LnpTamper::default())
}

/// The first message of [`prove_lnp_lite`], which needs no transcript: the hiding commitment
/// `t_s` to `s` and to the first projection's masks. A caller whose statement depends on
/// challenges of its own binds [`LnpPrecommit::u_ts`] before it draws them, then proves with
/// [`prove_lnp_lite_precommitted`].
pub struct LnpPrecommit(Committed);

impl LnpPrecommit {
    /// The outer commitment `B_ts G^{-1}(t_s)`, the proof's `u_ts`.
    pub fn u_ts(&self) -> &[Ring71Coeff] {
        &self.0.u_ts
    }
}

/// Commit to `s` ahead of [`prove_lnp_lite_precommitted`].
pub fn precommit_lnp_lite(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    s: &[Ring71Coeff],
    rng: &mut XofRng,
) -> Result<LnpPrecommit, LnpError> {
    if s.len() != shape.s_rings {
        return Err(LnpError::Shape);
    }
    Ok(LnpPrecommit(commit_s(shape, crs, s, rng, &LnpTamper::default())))
}

/// [`prove_lnp_lite`] on a commitment made by [`precommit_lnp_lite`] for the same `s`. The first
/// projection cannot restart with a new commitment here, so the `2^-128` event `||Pi s||_inf > K`
/// is [`LnpError::WitnessBound`].
pub fn prove_lnp_lite_precommitted<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    s: &[Ring71Coeff],
    pre: LnpPrecommit,
    stmt: impl FnOnce(&mut T) -> LnpStatement,
    rng: &mut XofRng,
) -> Result<(LnpLiteProof, LnpLiteStats), LnpError> {
    prove_lnp_lite_from(crs, shape, tr, s, Some(pre.0), stmt, rng, &LnpTamper::default())
}

/// [`prove_lnp_lite`] with explicit [`LnpTamper`] deviations (used by soundness falsifiers).
#[allow(clippy::too_many_arguments)]
pub fn prove_lnp_lite_tampered<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    s: &[Ring71Coeff],
    stmt: impl FnOnce(&mut T) -> LnpStatement,
    rng: &mut XofRng,
    tamper: &LnpTamper,
) -> Result<(LnpLiteProof, LnpLiteStats), LnpError> {
    prove_lnp_lite_from(crs, shape, tr, s, None, stmt, rng, tamper)
}

#[allow(clippy::too_many_arguments)]
fn prove_lnp_lite_from<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    s: &[Ring71Coeff],
    mut pre: Option<Committed>,
    stmt: impl FnOnce(&mut T) -> LnpStatement,
    rng: &mut XofRng,
    tamper: &LnpTamper,
) -> Result<(LnpLiteProof, LnpLiteStats), LnpError> {
    let precommitted = pre.is_some();
    if s.len() != shape.s_rings {
        return Err(LnpError::Shape);
    }
    let s_coef = centered_coeffs(s);
    if !tamper.skip_bounds {
        let mut off = 0usize;
        for seg in &shape.segments {
            if s[off..off + seg.rings].iter().any(|e| e.norm_inf() > seg.inf) {
                return Err(LnpError::WitnessBound);
            }
            off += seg.rings;
        }
        let sq: u128 = s_coef.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
        if sq > shape.s_bound_sq {
            return Err(LnpError::WitnessBound);
        }
    }
    let mut stats = LnpLiteStats::default();
    tr.absorb_bytes(LABEL_SHAPE, &shape.descriptor_with_crs(&crs.seed));
    let n_st = shape.n_st();
    let n_u = shape.reps * JL_ROWS;
    let k = shape.k_mod as i128;

    // 1-3: commit, first projection (restart iff `||Pi s||_inf > K`).
    let base_tr = tr.clone();
    let (cm, pi, v0, carries) = loop {
        *tr = base_tr.clone();
        let cm = match pre.take() {
            Some(cm) => cm,
            None => commit_s(shape, crs, s, rng, tamper),
        };
        absorb_rings(tr, LABEL_TS, &cm.u_ts);
        tr.absorb_field(LABEL_TAU, &cm.tau);
        let pi = JlMatrix::sample_reps(tr, RND_PI, shape.s_rings * DEG71, shape.reps);
        let x = pi.project(&s_coef);
        if !tamper.skip_bounds && x.iter().any(|&v| v.abs() > k) {
            stats.proj_restarts += 1;
            if precommitted || stats.proj_restarts > LNP_LITE_MAX_PROJ_RESTARTS {
                return Err(LnpError::WitnessBound);
            }
            continue;
        }
        let mut v0 = Vec::with_capacity(n_u);
        let mut carries = Vec::with_capacity(n_u);
        for rj in 0..n_u {
            let p = x[rj] + cm.ubar_u[rj] as i128 - k / 2;
            let lo = bmod(p, k);
            v0.push(lo as i64);
            carries.push(((p - lo) / k) as i64);
        }
        break (cm, pi, v0, carries);
    };
    let mut wt = vec![0i64; shape.reps * 2 * JL_ROWS];
    for (rj, &c) in carries.iter().enumerate() {
        let r = rj / JL_ROWS;
        let j = rj % JL_ROWS;
        debug_assert!((-1..=1).contains(&c) || tamper.skip_bounds);
        wt[r * 2 * JL_ROWS + j] = (c == 1) as i64;
        wt[r * 2 * JL_ROWS + JL_ROWS + j] = (c == -1) as i64;
    }
    if tamper.carry_flip {
        wt[0] ^= 1;
    }
    let wt_rings = pack_flat(&wt, shape.n_wt);
    let b: Vec<Ring71Coeff> = (0..shape.n_b)
        .map(|j| {
            let i = shape.b_index(j);
            if i < shape.n_st() { cm.st[i] } else { wt_rings[i - shape.n_st()] }
        })
        .collect();
    let b_coef = centered_coeffs(&b);
    let after_pi = tr.clone();

    // 3-5: carries, packing, second projection (restart from `t_v` iff `zbar` leaves the box).
    let (vt, rv, t_v, u_tv, zbar, pi_bar) = loop {
        *tr = after_pi.clone();
        let ybar: Vec<i64> = (0..JL_ROWS).map(|_| uniform_sym(rng, shape.ybar_max)).collect();
        let mut vt = Vec::with_capacity(shape.n_vt());
        vt.extend_from_slice(&wt_rings);
        let ybar_ring = pack_flat(&ybar, 4);
        let mut ydig = vec![vec![Ring71Coeff::ZERO; shape.ybar_digits]; 4];
        for (t, dst) in ydig.iter_mut().enumerate() {
            decompose_balanced71_into(&ybar_ring[t], COMMIT_DIGIT_BITS, dst);
        }
        for d in 0..shape.ybar_digits {
            for row in &ydig {
                vt.push(row[d]);
            }
        }
        let s71 = Fp::new(71);
        for (j, bj) in b.iter().enumerate() {
            let mut y = bj.conj().scale(s71);
            if tamper.sigma_flip && j == 0 {
                y.0[3] += Fp::ONE;
            }
            vt.push(y);
        }
        let mut e_rings = vec![Ring71Coeff::ZERO; shape.n_e];
        for (j, bj) in b.iter().enumerate() {
            e_rings[j / DEG71].0[j % DEG71] = bj.coeff_sum();
        }
        if tamper.epack_flip {
            e_rings[0].0[0] += Fp::ONE;
        }
        vt.extend_from_slice(&e_rings);
        vt.extend(e_rings.iter().map(Ring71Coeff::conj));
        vt.extend(e_rings.iter().map(|e| Ring71Coeff::constant(e.coeff_sum())));
        vt.extend(e_rings.iter().map(|e| {
            let mut f = Ring71Coeff::ZERO;
            f.0[1] = Fp::ZERO - e.coeff_sum();
            f
        }));
        debug_assert_eq!(vt.len(), shape.n_vt());
        let rv: Vec<Ring71Coeff> = (0..shape.n_rv).map(|_| rand_blinder(rng)).collect();
        let t_v = add_vecs(&mat_vec(&crs.a2, &ntt_vec(&vt)), &mat_vec(&crs.a2r, &ntt_vec(&rv)));
        let u_tv = mat_vec(&crs.b_tv, &ntt_vec(&odigits(shape, &t_v)));
        absorb_ints(tr, LABEL_V0, &v0);
        absorb_rings(tr, LABEL_TV, &u_tv);
        let pibar = JlMatrix::sample(tr, RND_PIBAR, shape.n_b * DEG71);
        let pb = pibar.project(&b_coef);
        let zbar: Vec<i64> = pb.iter().zip(&ybar).map(|(&p, &y)| p as i64 + y).collect();
        if zbar.iter().any(|&z| z.unsigned_abs() > shape.zbar_max) {
            stats.zbar_rejections += 1;
            if stats.zbar_rejections >= LNP_LITE_MAX_TRIALS {
                return Err(LnpError::WitnessBound);
            }
            continue;
        }
        absorb_ints(tr, LABEL_ZBAR, &zbar);
        break (vt, rv, t_v, u_tv, zbar, pibar);
    };

    // 6-8: statement, aggregation, masked traces `h_i = g_i + H_i`.
    let stmt = stmt(tr);
    if stmt.lin.len() != shape.s_rings || stmt.traces.iter().any(|(w, _)| w.len() != shape.s_rings * DEG71) {
        return Err(LnpError::Shape);
    }
    let ch = sample_agg(tr, shape, stmt.traces.len());
    let agg = build_aggregated(shape, &stmt, &pi, &pi_bar, &v0, &zbar, &ch);
    let mut x1 = Vec::with_capacity(shape.n_x1());
    x1.extend_from_slice(&cm.st);
    x1.extend_from_slice(&vt);
    let x1_ntt = ntt_vec(&x1);
    let q_xx = qb(shape, &x1_ntt, &x1_ntt);
    let h: Vec<Ring71Coeff> = (0..shape.lambda)
        .map(|i| {
            let lin = dot71(&agg.phi[i], &x1_ntt);
            cm.g[i].add(&lin).add(&q_xx.scale(ch.mu_bin[i])).add(&agg.kappa[i])
        })
        .collect();
    absorb_rings(tr, LABEL_H, &h);
    let nu: Vec<Ring71Coeff> = (0..=shape.lambda).map(|i| sample_uniform71(tr, &[LABEL_NU, &[i as u8]].concat())).collect();
    let fin = build_final(shape, crs, &stmt, &agg, &ch, &h, &nu);
    let rs_ntt = ntt_vec(&cm.rs);
    let rv_ntt = ntt_vec(&rv);
    #[cfg(debug_assertions)]
    if *tamper == LnpTamper::default() {
        let f = q_xx.mul(&fin.a_q).add(&dot71(&fin.phi, &x1_ntt)).add(&dot71(&fin.phi_r, &rs_ntt)).add(&fin.f0);
        debug_assert!(f.is_zero(), "LNP-Lite honest final constraint does not vanish");
    }

    // 9-11: masked opening with exact uniform-box rejection.
    let before_w = tr.clone();
    let (z1, z2, w_s, w_v, u_w, u, v, c) = loop {
        *tr = before_w.clone();
        let mut y1 = vec![Ring71Coeff::ZERO; x1.len()];
        for bs in &shape.boxes_x {
            for r in bs.start..bs.start + bs.rings {
                y1[r] = rand_ring_sym(rng, bs.mask_max);
            }
        }
        let mut y2 = vec![Ring71Coeff::ZERO; shape.n_rs + shape.n_rv];
        for bs in &shape.boxes_r {
            for r in bs.start..bs.start + bs.rings {
                y2[r] = rand_ring_sym(rng, bs.mask_max);
            }
        }
        let y1_ntt = ntt_vec(&y1);
        let y2_ntt = ntt_vec(&y2);
        let w_s = add_vecs(&mat_vec(&crs.a1, &y1_ntt[..n_st]), &mat_vec(&crs.a1r, &y2_ntt[..shape.n_rs]));
        let w_v = add_vecs(&mat_vec(&crs.a2, &y1_ntt[n_st..]), &mat_vec(&crs.a2r, &y2_ntt[shape.n_rs..]));
        let q_xy = qb(shape, &x1_ntt, &y1_ntt).add(&qb(shape, &y1_ntt, &x1_ntt));
        let u_p = fin.a_q.mul(&q_xy).add(&dot71(&fin.phi, &y1_ntt)).add(&dot71(&fin.phi_r, &y2_ntt[..shape.n_rs]));
        let v_p = fin.a_q.mul(&qb(shape, &y1_ntt, &y1_ntt));
        let u = u_p.add(&dot71(&crs.phi_rand, &rs_ntt));
        let v = v_p.add(&dot71(&crs.phi_rand, &y2_ntt[..shape.n_rs]));
        let w_all: Vec<Ring71Coeff> = w_s.iter().chain(&w_v).copied().collect();
        let u_w = mat_vec(&crs.b_w, &ntt_vec(&odigits(shape, &w_all)));
        absorb_rings(tr, LABEL_W, &u_w);
        absorb_rings(tr, LABEL_W, &[u, v]);
        let c = sample_chal71_for_tier(tr, LABEL_C, b"c", shape.tier);
        let c_ntt = c.to_ntt();
        let z1: Vec<Ring71Coeff> = par::map_range(x1.len(), 32, |r| y1[r].add(&c_ntt.mul(&x1_ntt[r]).reduce()));
        let r_all: Vec<Ring71Ntt> = rs_ntt.iter().chain(&rv_ntt).copied().collect();
        let z2: Vec<Ring71Coeff> = (0..y2.len()).map(|r| y2[r].add(&c_ntt.mul(&r_all[r]).reduce())).collect();
        let ok = shape.boxes_x.iter().all(|bs| {
            z1[bs.start..bs.start + bs.rings].iter().all(|e| e.norm_inf() <= bs.accept_max())
        }) && shape
            .boxes_r
            .iter()
            .all(|bs| z2[bs.start..bs.start + bs.rings].iter().all(|e| e.norm_inf() <= bs.accept_max()));
        if !ok {
            stats.opening_rejections += 1;
            if stats.opening_rejections >= LNP_LITE_MAX_TRIALS {
                return Err(LnpError::WitnessBound);
            }
            continue;
        }
        break (z1, z2, w_s, w_v, u_w, u, v, c);
    };

    // 12: non-zero-knowledge tail over the digits of `z = (z1 || z2)`.
    let raw = raw_digits(shape, &cm.t_s, &t_v, &w_s, &w_v);
    let public = TailPublic { u_ts: &cm.u_ts, u_tv: &u_tv, u_w: &u_w, u: &u, v: &v, c: &c };
    let tail = prove_tail(crs, shape, tr, &fin, &z1, &z2, &raw, &public)?;
    let proof = LnpLiteProof { u_ts: cm.u_ts, tau: cm.tau, v0, u_tv, zbar, h, u_w, u, v, tail };
    Ok((proof, stats))
}

fn raw_digits(
    shape: &LnpLiteShape,
    t_s: &[Ring71Coeff],
    t_v: &[Ring71Coeff],
    w_s: &[Ring71Coeff],
    w_v: &[Ring71Coeff],
) -> Vec<Ring71Coeff> {
    let mut raw = Vec::with_capacity(shape.n_raw());
    for part in [t_s, t_v, w_s, w_v] {
        raw.extend(odigits(shape, part));
    }
    raw
}

/// The tail statement over logical positions `(z || G^{-1}(t_s) || G^{-1}(t_v) || G^{-1}(w_s) ||
/// G^{-1}(w_v))`: `lin_l` and `rhs` (before tail digits and the JL binding). Equation 0 (weight 1) is
/// `a_q <X, Y> + c <phi, z1> + (c phi_r + phi_rand) z_rs = c u + v - c^2 f0`; then, weighted by powers
/// of `rho`, `A_1 z_s + A_1' z_rs - G w_s - c G t_s = 0`, `A_2 z_v + A_2' z_rv - G w_v - c G t_v = 0`
/// and the outer commitments `B G^{-1}(.) = u`. One unreduced accumulation per column.
fn tail_relation_logical(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    fin: &Final,
    public: &TailPublic<'_>,
    rho: &Ring71Coeff,
) -> (Vec<Ring71Ntt>, Ring71Coeff) {
    let n_st = shape.n_st();
    let n_x1 = shape.n_x1();
    let n_t = shape.n_tail_logical();
    let (ks, kv, ko, od) = (shape.kappa_s, shape.kappa_v, shape.kappa_o, shape.odig);
    let c = public.c;
    let c_ntt = c.to_ntt();
    let rad: Vec<Fp> = (0..od).map(|d| Fp::TWO.pow((shape.tail_digit_bits as usize * d) as u64)).collect();
    let mut pw = *rho;
    let pows: Vec<Ring71Ntt> = (0..ks + kv + 3 * ko)
        .map(|_| {
            let w = pw;
            pw = pw.mul(rho);
            w.to_ntt()
        })
        .collect();
    let (w_aj, w_o) = pows.split_at(ks + kv);
    let neg = |x: Ring71Ntt| Ring71Ntt::ZERO.sub(&x);
    let w_c: Vec<Ring71Ntt> = w_aj.iter().map(|w| w.mul(&c_ntt).reduce().to_ntt()).collect();
    let (off_tv, off_ws, off_wv) = (shape.off_raw_tv(), shape.off_raw_ws(), shape.off_raw_wv());
    let lin = par::map_range(n_t + shape.n_raw(), 16, |idx| {
        let mut acc = Ring71Acc::ZERO;
        if idx < n_x1 {
            acc.add_assign(&c_ntt.mul(&fin.phi[idx]));
            let (mat, base, col) = if idx < n_st { (&crs.a1, 0, idx) } else { (&crs.a2, ks, idx - n_st) };
            for (k, row) in mat.iter().enumerate() {
                acc.add_assign(&w_aj[base + k].mul(&row[col]));
            }
        } else if idx < n_x1 + shape.n_rs {
            let r = idx - n_x1;
            acc.add_assign(&c_ntt.mul(&fin.phi_r[r]));
            acc.add_assign(&Ring71Acc(crs.phi_rand[r].0));
            for (k, row) in crs.a1r.iter().enumerate() {
                acc.add_assign(&w_aj[k].mul(&row[r]));
            }
        } else if idx < n_t {
            let r = idx - n_x1 - shape.n_rs;
            for (k, row) in crs.a2r.iter().enumerate() {
                acc.add_assign(&w_aj[ks + k].mul(&row[r]));
            }
        } else {
            let j = idx - n_t;
            // (Ajtai row weight, scale-by-c, outer matrix, outer weight offset, column in outer matrix)
            let (row_w, by_c, mat, wo_off, col) = if j < off_tv {
                (j / od, true, &crs.b_ts, 0, j)
            } else if j < off_ws {
                (ks + (j - off_tv) / od, true, &crs.b_tv, ko, j - off_tv)
            } else if j < off_wv {
                ((j - off_ws) / od, false, &crs.b_w, 2 * ko, j - off_ws)
            } else {
                (ks + (j - off_wv) / od, false, &crs.b_w, 2 * ko, ks * od + (j - off_wv))
            };
            let w = if by_c { w_c[row_w] } else { w_aj[row_w] };
            acc.add_assign(&Ring71Acc(neg(w.scale_fp(rad[j % od])).0));
            for (o, row) in mat.iter().enumerate() {
                acc.add_assign(&w_o[wo_off + o].mul(&row[col]));
            }
        }
        acc.reduce().to_ntt()
    });
    let mut rhs = c.mul(public.u).add(public.v).sub(&c.mul(c).mul(&fin.f0));
    for (o, u) in public.u_ts.iter().chain(public.u_tv).chain(public.u_w).enumerate() {
        rhs = rhs.add(&w_o[o].mul(&u.to_ntt()).reduce());
    }
    (lin, rhs)
}

/// Map a logical lin onto the round-0 tail layout (digit `d` of a masked-opening ring gets weight
/// `2^{b_T d}`, raw digit rings weight `1`) and add the round-0 JL binding `sum_t gamma_t coeff_dual(ws_t)`.
fn tail_relation_layout(
    shape: &LnpLiteShape,
    lin_l: &[Ring71Ntt],
    ws: &[Vec<Fp>; JL_COPIES],
    gammas: &[[Fp; 3]; JL_COPIES],
) -> Vec<Ring71Ntt> {
    let rp0 = shape.tail_plan.rounds[0];
    let pos = shape.tail_positions();
    let mut lin = vec![Ring71Ntt::ZERO; rp0.arity * rp0.bw];
    for (l, row) in pos.iter().enumerate() {
        for (d, &p) in row.iter().enumerate() {
            lin[p] = lin_l[l].scale_fp(Fp::TWO.pow((shape.tail_digit_bits as usize * d) as u64));
        }
    }
    let len = lin.len();
    par::map_range(len, 8, |i| {
        let mut acc = [0u128; DEG71];
        for t in 0..JL_COPIES {
            let chunk: &[Fp; DEG71] = ws[t][i * DEG71..(i + 1) * DEG71].try_into().unwrap();
            add_mul_deg2_acc(&mut acc, &Ring71Coeff::coeff_dual(chunk), &gammas[t]);
        }
        lin[i].add(&Ring71Coeff(acc.map(Fp::from_u128)).to_ntt())
    })
}

#[allow(clippy::too_many_arguments)]
fn prove_tail<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    fin: &Final,
    z1: &[Ring71Coeff],
    z2: &[Ring71Coeff],
    raw: &[Ring71Coeff],
    public: &TailPublic<'_>,
) -> Result<OuterLabProof, ProveError> {
    let plan = &shape.tail_plan;
    let d_t = shape.tail_digits;
    let pos = shape.tail_positions();
    let n_t = shape.n_tail_logical();
    let rp0 = plan.rounds[0];
    let mut wit = vec![Ring71Coeff::ZERO; rp0.arity * rp0.bw];
    for (l, e) in z1.iter().chain(z2).enumerate() {
        let mut digs = vec![Ring71Coeff::ZERO; d_t];
        decompose_balanced71_into(e, shape.tail_digit_bits, &mut digs);
        for (d, dig) in digs.into_iter().enumerate() {
            wit[pos[l][d]] = dig;
        }
    }
    for (i, e) in raw.iter().enumerate() {
        wit[pos[n_t + i][0]] = *e;
    }
    let committed = commit_round0(&crs.tail, plan, tr, wit);
    let (jl0, ws) = prove_round0_jl(plan, tr, &committed, |_| Vec::new())?;
    let rho = sample_uniform71(tr, LABEL_RHO);
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| sample_deg2_71(tr, LABEL_GAMMA, &[t as u8]));
    let (lin_l, mut rhs) = tail_relation_logical(crs, shape, fin, public, &rho);
    for t in 0..JL_COPIES {
        rhs = rhs.add(&mul_deg2_71(&jl0.trace_elems[t], &gammas[t]));
    }
    let lin = tail_relation_layout(shape, &lin_l, &ws, &gammas);
    let claim = OuterQuadClaim { quad: &shape.tail_quad, weight: fin.a_q };
    prove_after_round0_jl(&crs.tail, plan, tr, committed, jl0, lin, rhs, Some(&claim))
}

// ---------------------------------------------------------------------------------------------
// Verifier.

/// All verifier coins of one `LNP-Lite` run.
pub struct LnpChals {
    pub pi: JlMatrix,
    pub pibar: JlMatrix,
    pub agg: AggChals,
    pub nu: Vec<Ring71Coeff>,
    pub c: Ring71Coeff,
}

/// Fiat-Shamir verifier: absorb `proof`'s messages in order, derive [`LnpChals`], then
/// [`check_lnp_lite`] (whose tail continues on `tr`).
pub fn verify_lnp_lite<T: WordChannel>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    tr: &mut T,
    stmt: impl FnOnce(&mut T) -> LnpStatement,
    proof: &LnpLiteProof,
) -> Result<(), TailError> {
    if !proof_shape_ok(shape, proof) {
        return Err(TailError::Shape);
    }
    tr.absorb_bytes(LABEL_SHAPE, &shape.descriptor_with_crs(&crs.seed));
    absorb_rings(tr, LABEL_TS, &proof.u_ts);
    tr.absorb_field(LABEL_TAU, &proof.tau);
    let pi = JlMatrix::sample_reps(tr, RND_PI, shape.s_rings * DEG71, shape.reps);
    absorb_ints(tr, LABEL_V0, &proof.v0);
    absorb_rings(tr, LABEL_TV, &proof.u_tv);
    let pibar = JlMatrix::sample(tr, RND_PIBAR, shape.n_b * DEG71);
    absorb_ints(tr, LABEL_ZBAR, &proof.zbar);
    let stmt = stmt(tr);
    if stmt.lin.len() != shape.s_rings || stmt.traces.iter().any(|(w, _)| w.len() != shape.s_rings * DEG71) {
        return Err(TailError::Shape);
    }
    let agg = sample_agg(tr, shape, stmt.traces.len());
    absorb_rings(tr, LABEL_H, &proof.h);
    let nu: Vec<Ring71Coeff> = (0..=shape.lambda).map(|i| sample_uniform71(tr, &[LABEL_NU, &[i as u8]].concat())).collect();
    absorb_rings(tr, LABEL_W, &proof.u_w);
    absorb_rings(tr, LABEL_W, &[proof.u, proof.v]);
    let c = sample_chal71_for_tier(tr, LABEL_C, b"c", shape.tier);
    let chals = LnpChals { pi, pibar, agg, nu, c };
    check_lnp_lite(crs, shape, &stmt, proof, &chals, tr)
}

fn proof_shape_ok(shape: &LnpLiteShape, p: &LnpLiteProof) -> bool {
    p.u_ts.len() == shape.kappa_o
        && p.tau.len() == shape.lambda
        && p.v0.len() == shape.reps * JL_ROWS
        && p.u_tv.len() == shape.kappa_o
        && p.zbar.len() == JL_ROWS
        && p.h.len() == shape.lambda
        && p.u_w.len() == shape.kappa_o
}

/// The verification equations of `LNP-Lite` for explicit coins `chals`; the tail's own
/// Fiat-Shamir continues on `tail_tr`.
pub fn check_lnp_lite<T: WordChannel>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    stmt: &LnpStatement,
    proof: &LnpLiteProof,
    chals: &LnpChals,
    tail_tr: &mut T,
) -> Result<(), TailError> {
    if !proof_shape_ok(shape, proof) {
        return Err(TailError::Shape);
    }
    let half = (shape.k_mod / 2) as i64;
    if proof.v0.iter().any(|&v| v < -half || v >= half) {
        return Err(TailError::JlProjectionBound);
    }
    if proof.zbar.iter().any(|&z| z.unsigned_abs() > shape.zbar_max) {
        return Err(TailError::JlProjectionBound);
    }
    if proof.h.iter().zip(&proof.tau).any(|(h, t)| h.trace() != *t) {
        return Err(TailError::JlTraceMismatch);
    }
    let agg = build_aggregated(shape, stmt, &chals.pi, &chals.pibar, &proof.v0, &proof.zbar, &chals.agg);
    let fin = build_final(shape, crs, stmt, &agg, &chals.agg, &proof.h, &chals.nu);
    let plan = &shape.tail_plan;
    absorb_round0_commit(plan, tail_tr, &proof.tail)?;
    let ws = verify_round0_jl(plan, tail_tr, &proof.tail.rounds[0].jl, |_| Vec::new())?;
    let rho = sample_uniform71(tail_tr, LABEL_RHO);
    let gammas: [[Fp; 3]; JL_COPIES] = core::array::from_fn(|t| sample_deg2_71(tail_tr, LABEL_GAMMA, &[t as u8]));
    let public =
        TailPublic { u_ts: &proof.u_ts, u_tv: &proof.u_tv, u_w: &proof.u_w, u: &proof.u, v: &proof.v, c: &chals.c };
    let (lin_l, mut rhs) = tail_relation_logical(crs, shape, &fin, &public, &rho);
    for t in 0..JL_COPIES {
        rhs = rhs.add(&mul_deg2_71(&proof.tail.rounds[0].jl.trace_elems[t], &gammas[t]));
    }
    let lin = tail_relation_layout(shape, &lin_l, &ws, &gammas);
    let claim = OuterQuadClaim { quad: &shape.tail_quad, weight: fin.a_q };
    verify_after_round0_jl(&crs.tail, plan, tail_tr, lin, rhs, &proof.tail, Some(&claim))
}

// ---------------------------------------------------------------------------------------------
// Honest-verifier zero-knowledge simulator.

/// Witness-free HVZK simulator in the Module-LWE hybrid (`t_s`, `t_v`, `h`, `v` uniform): for
/// explicit coins `chals` it samples `v0`, `zbar` and the masked opening `z` from their exact
/// accept boxes, solves `w_s`, `w_v`, `u` from the verification equations, derives the outer
/// commitments, and runs the honest (non-zero-knowledge) tail prover on `z` and the digits of
/// `t_s`, `t_v`, `w_s`, `w_v`. The result passes [`check_lnp_lite`].
pub fn simulate_lnp_lite<T: WordChannel + Clone>(
    crs: &LnpLiteCrs,
    shape: &LnpLiteShape,
    stmt: &LnpStatement,
    chals: &LnpChals,
    tail_tr: &mut T,
    rng: &mut XofRng,
) -> Result<LnpLiteProof, ProveError> {
    let rand_ring = |rng: &mut XofRng| Ring71Coeff(core::array::from_fn(|_| rng.fp()));
    let t_s: Vec<Ring71Coeff> = (0..shape.kappa_s).map(|_| rand_ring(rng)).collect();
    let t_v: Vec<Ring71Coeff> = (0..shape.kappa_v).map(|_| rand_ring(rng)).collect();
    let h: Vec<Ring71Coeff> = (0..shape.lambda).map(|_| rand_ring(rng)).collect();
    let tau: Vec<Fp> = h.iter().map(Ring71Coeff::trace).collect();
    let half = shape.k_mod / 2;
    let v0: Vec<i64> = (0..shape.reps * JL_ROWS).map(|_| uniform_below(rng, shape.k_mod) as i64 - half as i64).collect();
    let zbar: Vec<i64> = (0..JL_ROWS).map(|_| uniform_sym(rng, shape.zbar_max)).collect();
    let mut z1 = vec![Ring71Coeff::ZERO; shape.n_x1()];
    for bs in &shape.boxes_x {
        for r in bs.start..bs.start + bs.rings {
            z1[r] = rand_ring_sym(rng, bs.accept_max());
        }
    }
    let mut z2 = vec![Ring71Coeff::ZERO; shape.n_rs + shape.n_rv];
    for bs in &shape.boxes_r {
        for r in bs.start..bs.start + bs.rings {
            z2[r] = rand_ring_sym(rng, bs.accept_max());
        }
    }
    let v = rand_ring(rng);
    let agg = build_aggregated(shape, stmt, &chals.pi, &chals.pibar, &v0, &zbar, &chals.agg);
    let fin = build_final(shape, crs, stmt, &agg, &chals.agg, &h, &chals.nu);
    let c = chals.c;
    let c_ntt = c.to_ntt();
    let z1_ntt = ntt_vec(&z1);
    let z2_ntt = ntt_vec(&z2);
    let n_st = shape.n_st();
    // `c u = a_q <X(z), Y(z)> + c <phi, z1> + c <phi_r, z_rs> + <phi_rand, z_rs> + c^2 f0 - v`.
    let cu = fin
        .a_q
        .mul(&qb(shape, &z1_ntt, &z1_ntt))
        .add(&c_ntt.mul(&dot71(&fin.phi, &z1_ntt).add(&dot71(&fin.phi_r, &z2_ntt[..shape.n_rs])).to_ntt()).reduce())
        .add(&dot71(&crs.phi_rand, &z2_ntt[..shape.n_rs]))
        .add(&c.mul(&c).mul(&fin.f0))
        .sub(&v);
    let u = cu.mul(&c.inverse().expect("nonzero challenge"));
    let ct_s: Vec<Ring71Coeff> = t_s.iter().map(|t| c.mul(t)).collect();
    let ct_v: Vec<Ring71Coeff> = t_v.iter().map(|t| c.mul(t)).collect();
    let w_s: Vec<Ring71Coeff> = add_vecs(&mat_vec(&crs.a1, &z1_ntt[..n_st]), &mat_vec(&crs.a1r, &z2_ntt[..shape.n_rs]))
        .iter()
        .zip(&ct_s)
        .map(|(a, b)| a.sub(b))
        .collect();
    let w_v: Vec<Ring71Coeff> = add_vecs(&mat_vec(&crs.a2, &z1_ntt[n_st..]), &mat_vec(&crs.a2r, &z2_ntt[shape.n_rs..]))
        .iter()
        .zip(&ct_v)
        .map(|(a, b)| a.sub(b))
        .collect();
    let u_ts = mat_vec(&crs.b_ts, &ntt_vec(&odigits(shape, &t_s)));
    let u_tv = mat_vec(&crs.b_tv, &ntt_vec(&odigits(shape, &t_v)));
    let w_all: Vec<Ring71Coeff> = w_s.iter().chain(&w_v).copied().collect();
    let u_w = mat_vec(&crs.b_w, &ntt_vec(&odigits(shape, &w_all)));
    let raw = raw_digits(shape, &t_s, &t_v, &w_s, &w_v);
    let public = TailPublic { u_ts: &u_ts, u_tv: &u_tv, u_w: &u_w, u: &u, v: &v, c: &c };
    let tail = prove_tail(crs, shape, tail_tr, &fin, &z1, &z2, &raw, &public)?;
    Ok(LnpLiteProof { u_ts, tau, v0, u_tv, zbar, h, u_w, u, v, tail })
}

/// Derive [`LnpChals`] for an explicit statement from a fresh coin transcript (simulation tests).
pub fn sample_chals<T: WordChannel>(shape: &LnpLiteShape, stmt: &LnpStatement, coins: &mut T) -> LnpChals {
    let pi = JlMatrix::sample_reps(coins, RND_PI, shape.s_rings * DEG71, shape.reps);
    let pibar = JlMatrix::sample(coins, RND_PIBAR, shape.n_b * DEG71);
    let agg = sample_agg(coins, shape, stmt.traces.len());
    let nu = (0..=shape.lambda).map(|i| sample_uniform71(coins, &[LABEL_NU, &[i as u8]].concat())).collect();
    let c = sample_chal71_for_tier(coins, LABEL_C, b"c", shape.tier);
    LnpChals { pi, pibar, agg, nu, c }
}

/// Centered `F_p` lift used by callers building integer trace targets.
pub fn lift(x: Fp) -> i64 {
    centered_fp(x)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::transcript::Transcript;

    const SEGS: [LnpSegment; 3] = [
        LnpSegment { rings: 40, inf: 300 },
        LnpSegment { rings: 30, inf: 1 },
        LnpSegment { rings: 20, inf: 16 },
    ];

    struct Fixture {
        shape: LnpLiteShape,
        crs: LnpLiteCrs,
        s: Vec<Ring71Coeff>,
        lin: Vec<Ring71Ntt>,
        rhs: Ring71Coeff,
        traces: Vec<(Vec<Fp>, Fp)>,
    }

    fn fixture(tier: SecurityTier, seed: u64) -> Fixture {
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let mut s = Vec::new();
        for seg in SEGS {
            for _ in 0..seg.rings {
                s.push(rand_ring_sym(&mut rng, seg.inf));
            }
        }
        let s_bound_sq: u128 = SEGS.iter().map(|g| (g.rings * DEG71) as u128 * (g.inf as u128).pow(2)).sum();
        let shape = LnpLiteShape::new(tier, &SEGS, s_bound_sq).expect("shape");
        let crs = LnpLiteCrs::setup(&shape, [7u8; 32]);
        let lin: Vec<Ring71Ntt> =
            (0..s.len()).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect();
        let rhs = dot71(&lin, &ntt_vec(&s));
        let coeffs = centered_coeffs(&s);
        let traces = (0..3)
            .map(|_| {
                let w: Vec<Fp> = (0..coeffs.len()).map(|_| rng.fp()).collect();
                let t = w.iter().zip(&coeffs).fold(Fp::ZERO, |a, (&wi, &c)| a + wi * fp_from_signed(c));
                (w, t)
            })
            .collect();
        Fixture { shape, crs, s, lin, rhs, traces }
    }

    fn stmt_of(f: &Fixture) -> LnpStatement {
        LnpStatement { lin: f.lin.clone(), rhs: f.rhs, traces: f.traces.clone() }
    }

    fn prove(f: &Fixture, tamper: &LnpTamper, seed: u8) -> LnpLiteProof {
        let mut tr = Transcript::new(b"lnp-lite-test");
        let mut rng = XofRng::from_seed([seed; 32]);
        prove_lnp_lite_tampered(&f.crs, &f.shape, &mut tr, &f.s, |_| stmt_of(f), &mut rng, tamper)
            .expect("prover")
            .0
    }

    fn verify(f: &Fixture, p: &LnpLiteProof) -> Result<(), TailError> {
        let mut tr = Transcript::new(b"lnp-lite-test");
        verify_lnp_lite(&f.crs, &f.shape, &mut tr, |_| stmt_of(f), p)
    }

    #[test]
    fn lnp_lite_projection_wire_is_canonical() {
        // Exhaust all two-byte inputs to a small non-power-of-two radix.
        let wire = ProjectionWire::new(3, 7, true);
        for i in 0..=u16::MAX {
            let raw = i.to_le_bytes();
            let decoded = wire.decode(&raw);
            if i >= 343 {
                assert!(decoded.is_none());
            } else {
                let v = decoded.unwrap();
                let n = i as u64;
                assert_eq!(v, [n % 7, (n / 7) % 7, n / 49]);
                let mut canonical = Vec::new();
                wire.encode(v.into_iter(), &mut canonical);
                assert_eq!(canonical, raw);
            }
        }
        for (n, radix) in [(512, 2114), (256, 1848), (256, 9_735_573), (256, 6_072_725)] {
            let dense = ProjectionWire::new(n, radix, true);
            let fixed = ProjectionWire::new(n, radix, false);
            assert!(dense.bytes < fixed.bytes);
            for digit in [0, 1, radix - 1] {
                let vals = vec![digit; n];
                let mut raw = Vec::new();
                dense.encode(vals.iter().copied(), &mut raw);
                assert_eq!(dense.decode(&raw).unwrap(), vals);
                assert!(dense.decode(&raw[1..]).is_none());
            }
            assert!(dense.decode(&vec![255; dense.bytes]).is_none());
        }
    }

    #[test]
    fn lnp_lite_binary_descriptor_and_layout() {
        let seg = [LnpSegment { rings: 2, inf: 128 }, LnpSegment { rings: 1, inf: 1 }, LnpSegment { rings: 1, inf: 1 }];
        let tier = SecurityTier::Everyday80;
        let shape = |binary: &[bool]| LnpLiteShape::new_with_binary(tier, &seg, 512, binary);
        assert!(shape(&[true]).is_none());
        let huge = [LnpSegment { rings: usize::MAX, inf: 1 }];
        assert!(LnpLiteShape::new_with_binary(tier, &huge, 1, &[true]).is_none());
        assert!(shape(&[false; 4]).is_none());
        let plain = LnpLiteShape::new(tier, &seg, 512).unwrap();
        assert_eq!(plain.descriptor(), shape(&[false; 3]).unwrap().descriptor());
        let first = shape(&[false, true]).unwrap();
        let last = shape(&[false, false, true]).unwrap();
        assert_eq!(first.n_b, last.n_b);
        assert_ne!(first.descriptor(), last.descriptor());
        assert!(first.seg_digits[0] > 1);
        assert_eq!(first.b_index(first.n_b - 1), 2 * first.seg_digits[0]);
        assert_eq!(last.b_index(last.n_b - 1), first.b_index(first.n_b - 1) + 1);
    }

    #[test]
    fn lnp_lite_completeness_wire_roundtrip_and_shape_bounds() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let f = fixture(tier, 1);
            let sh = &f.shape;
            // Extracted bound, no-wraparound of the binary residual, digits, boxes.
            assert!(sh.k_mod as u128 >= 14 * ceil_sqrt(sh.s_bound_sq));
            assert!((sh.n_b * DEG71) as u128 * (2 * sh.zbar_max as u128) * (2 * sh.zbar_max as u128 + 1) < P as u128);
            assert_eq!(sh.seg_digits, vec![2, 1, 1]);
            assert!(sh.tail_quad.fits(&sh.tail_plan));
            let mut tr = Transcript::new(b"lnp-lite-test");
            let mut rng = XofRng::from_seed([9; 32]);
            let (p, stats) = prove_lnp_lite(&f.crs, sh, &mut tr, &f.s, |_| stmt_of(&f), &mut rng).expect("prove");
            verify(&f, &p).expect("honest proof verifies");
            let bytes = p.to_bytes(sh);
            assert_eq!(bytes.len(), p.bytes(sh).total());
            let q = LnpLiteProof::from_bytes(sh, &bytes).expect("decode");
            assert_eq!(q, p);
            assert!(LnpLiteProof::from_bytes(sh, &bytes[..bytes.len() - 1]).is_none());
            std::eprintln!(
                "lnp-lite {tier:?}: {:?} total {} B, kappa_s {} kappa_v {} kappa_o {} n_rs {} n_rv {} k_bits {} n_b {} tail {:?} digits {}x{}b stats {:?} expected attempts {:.2}",
                p.bytes(sh),
                bytes.len(),
                sh.kappa_s,
                sh.kappa_v,
                sh.kappa_o,
                sh.n_rs,
                sh.n_rv,
                sh.k_bits,
                sh.n_b,
                sh.tail_plan.rounds.iter().map(|r| (r.arity, r.bw, r.rank_a)).collect::<Vec<_>>(),
                sh.tail_digits,
                sh.tail_digit_bits,
                stats,
                sh.expected_attempts()
            );
        }
    }

    #[test]
    fn lnp_lite_every_message_is_bound() {
        let f = fixture(SecurityTier::Everyday80, 2);
        let p = prove(&f, &LnpTamper::default(), 3);
        verify(&f, &p).unwrap();
        let one = Ring71Coeff::one();
        let mut muts: Vec<(&str, LnpLiteProof)> = Vec::new();
        let mut m = p.clone();
        m.u_ts[0] = m.u_ts[0].add(&one);
        muts.push(("u_ts", m));
        let mut m = p.clone();
        m.tau[0] += Fp::ONE;
        muts.push(("tau", m));
        let mut m = p.clone();
        m.v0[5] = if m.v0[5] > 0 { m.v0[5] - 1 } else { m.v0[5] + 1 };
        muts.push(("v0", m));
        let mut m = p.clone();
        m.u_tv[0] = m.u_tv[0].add(&one);
        muts.push(("u_tv", m));
        let mut m = p.clone();
        m.zbar[7] = if m.zbar[7] > 0 { m.zbar[7] - 1 } else { m.zbar[7] + 1 };
        muts.push(("zbar", m));
        let mut m = p.clone();
        let mut d = Ring71Coeff::ZERO;
        d.0[1] = Fp::ONE;
        d.0[2] = Fp::ONE;
        m.h[0] = m.h[0].add(&d); // trace-preserving (`Tr(X) + Tr(X^2) = -2`), so it reaches the tail
        m.tau[0] -= Fp::new(2);
        muts.push(("h", m));
        let mut m = p.clone();
        m.u_w[0] = m.u_w[0].add(&one);
        muts.push(("u_w", m));
        let mut m = p.clone();
        m.u = m.u.add(&one);
        muts.push(("u", m));
        let mut m = p.clone();
        m.v = m.v.add(&one);
        muts.push(("v", m));
        let mut m = p.clone();
        let last = m.tail.final_witness.len() - 1;
        m.tail.final_witness[last / 2] ^= 0x10;
        muts.push(("tail", m));
        for (name, m) in muts {
            assert!(verify(&f, &m).is_err(), "mutated {name} accepted");
        }
        // Wrong statement at verification time.
        let mut tr = Transcript::new(b"lnp-lite-test");
        let bad = |_: &mut Transcript| {
            let mut s = stmt_of(&f);
            s.rhs = s.rhs.add(&one);
            s
        };
        assert!(verify_lnp_lite(&f.crs, &f.shape, &mut tr, bad, &p).is_err());
        let mut tr = Transcript::new(b"lnp-lite-test");
        let bad_trace = |_: &mut Transcript| {
            let mut s = stmt_of(&f);
            s.traces[1].1 += Fp::ONE;
            s
        };
        assert!(verify_lnp_lite(&f.crs, &f.shape, &mut tr, bad_trace, &p).is_err());
    }

    #[test]
    fn lnp_lite_malicious_prover_falsifiers() {
        let f = fixture(SecurityTier::Everyday80, 4);
        let cases = [
            ("ubar digit = 2 (binary check)", LnpTamper { ubar_bit_two: true, skip_bounds: true, ..Default::default() }),
            ("carry flip (first projection)", LnpTamper { carry_flip: true, skip_bounds: true, ..Default::default() }),
            ("Y_b != 71 sigma(b)", LnpTamper { sigma_flip: true, skip_bounds: true, ..Default::default() }),
            ("E[j] != S(b_j)", LnpTamper { epack_flip: true, skip_bounds: true, ..Default::default() }),
        ];
        for (name, t) in cases {
            let p = prove(&f, &t, 5);
            assert!(verify(&f, &p).is_err(), "falsifier accepted: {name}");
        }
        // A witness that does not satisfy the statement.
        let mut g = fixture(SecurityTier::Everyday80, 4);
        g.s[3] = g.s[3].add(&Ring71Coeff::one());
        let p = prove(&g, &LnpTamper { skip_bounds: true, ..Default::default() }, 6);
        assert!(verify(&g, &p).is_err(), "unsatisfying witness accepted");
        // A witness far above the declared norm: carries leave {-1, 0, 1}.
        let mut g = fixture(SecurityTier::Everyday80, 4);
        let big = Fp::new(1 << 20);
        g.s[0] = Ring71Coeff::constant(big);
        g.rhs = dot71(&g.lin, &ntt_vec(&g.s));
        let coeffs = centered_coeffs(&g.s);
        for (w, t) in g.traces.iter_mut() {
            *t = w.iter().zip(&coeffs).fold(Fp::ZERO, |a, (&wi, &c)| a + wi * fp_from_signed(c));
        }
        let p = prove(&g, &LnpTamper { skip_bounds: true, ..Default::default() }, 7);
        assert!(verify(&g, &p).is_err(), "oversized witness accepted");
    }

    #[test]
    fn lnp_lite_hvzk_simulator_passes_without_witness() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let f = fixture(tier, 8);
            let stmt = stmt_of(&f);
            let mut coins = Transcript::new(b"lnp-lite-hvzk-coins");
            let chals = sample_chals(&f.shape, &stmt, &mut coins);
            let mut rng = XofRng::from_seed([11; 32]);
            let mut sim_tr = Transcript::new(b"lnp-lite-hvzk-tail");
            let sim = simulate_lnp_lite(&f.crs, &f.shape, &stmt, &chals, &mut sim_tr, &mut rng).expect("simulate");
            let mut chk_tr = Transcript::new(b"lnp-lite-hvzk-tail");
            check_lnp_lite(&f.crs, &f.shape, &stmt, &sim, &chals, &mut chk_tr).expect("simulated transcript verifies");
            // The simulated public parts live in exactly the boxes the real prover's do.
            let half = (f.shape.k_mod / 2) as i64;
            assert!(sim.v0.iter().all(|&v| (-half..half).contains(&v)));
            assert!(sim.zbar.iter().all(|&z| z.unsigned_abs() <= f.shape.zbar_max));
            // A tampered simulated `u` fails: the simulator really solves the verifier equation.
            let mut bad = sim.clone();
            bad.u = bad.u.add(&Ring71Coeff::one());
            let mut chk_tr = Transcript::new(b"lnp-lite-hvzk-tail");
            assert!(check_lnp_lite(&f.crs, &f.shape, &stmt, &bad, &chals, &mut chk_tr).is_err());
        }
    }

    #[test]
    fn lnp_lite_lowbits_and_box_rejection_are_exact_bijections() {
        // `u -> bmod(x + u, K)` is a bijection of `[-K/2, K/2)` for every `x` (v0 exactly uniform).
        let k = 24i128;
        for x in -60i128..=60 {
            let mut seen = [false; 24];
            for u in -k / 2..k / 2 {
                let v = bmod(x + u, k);
                assert!((-k / 2..k / 2).contains(&v));
                let i = (v + k / 2) as usize;
                assert!(!seen[i]);
                seen[i] = true;
                if x.abs() <= k {
                    let c = (x + u - v) / k;
                    assert!((-1..=1).contains(&c) && x + u == k * c + v);
                }
            }
        }
        // Box rejection: every accepted `z in [-A, A]` has exactly one mask `y in [-M, M]`.
        let (m, b) = (40i64, 7i64);
        for v in -b..=b {
            let acc: Vec<i64> = (-m..=m).map(|y| y + v).filter(|z| z.abs() <= m - b).collect();
            assert_eq!(acc.len() as i64, 2 * (m - b) + 1);
            let mut sorted = acc.clone();
            sorted.dedup();
            assert_eq!(sorted.len(), acc.len());
        }
        // Exact uniform sampler has no modulo bias on a small range.
        let mut rng = XofRng::from_seed([3; 32]);
        let mut hist = [0u32; 3];
        for _ in 0..30_000 {
            hist[uniform_below(&mut rng, 3) as usize] += 1;
        }
        assert!(hist.iter().all(|&h| (9_400..10_600).contains(&h)));
    }

    #[test]
    fn lnp_lite_binds_crs_seed_and_caps_rejection_loops() {
        let f = fixture(SecurityTier::Everyday80, 17);
        assert_ne!(
            f.shape.descriptor_with_crs(&f.crs.seed),
            f.shape.descriptor_with_crs(&[0x99u8; 32])
        );
        // Standalone proof under crs1 must fail verification under crs2 (different seed).
        let p = prove(&f, &LnpTamper::default(), 5);
        verify(&f, &p).expect("honest verifies under matching CRS");
        let other_crs = LnpLiteCrs::setup(&f.shape, [0x99u8; 32]);
        let mut tr = Transcript::new(b"lnp-lite-test");
        assert!(verify_lnp_lite(&other_crs, &f.shape, &mut tr, |_| stmt_of(&f), &p).is_err());

        // Out-of-bounds witness in a `dg == 1` segment (`SEGS[1]` starts at ring 40) with
        // `skip_bounds: true` must hit `LNP_LITE_MAX_TRIALS` and return `Err(LnpError::WitnessBound)`
        // rather than spinning forever in Step 5.
        let mut huge_s = f.s.clone();
        huge_s[40].0[0] = Fp::new(1 << 40);
        let lin = f.lin.clone();
        let rhs = dot71(&lin, &ntt_vec(&huge_s));
        let coeffs = centered_coeffs(&huge_s);
        let traces: Vec<(Vec<Fp>, Fp)> = f
            .traces
            .iter()
            .map(|(w, _)| {
                let t = w.iter().zip(&coeffs).fold(Fp::ZERO, |a, (&wi, &c)| a + wi * fp_from_signed(c));
                (w.clone(), t)
            })
            .collect();
        let mut tr2 = Transcript::new(b"lnp-lite-oob");
        let mut rng2 = XofRng::from_seed([0x44; 32]);
        let res = prove_lnp_lite_tampered(
            &f.crs,
            &f.shape,
            &mut tr2,
            &huge_s,
            |_| LnpStatement { lin: lin.clone(), rhs, traces: traces.clone() },
            &mut rng2,
            &LnpTamper { skip_bounds: true, ..LnpTamper::default() },
        );
        assert_eq!(res.err(), Some(LnpError::WitnessBound));
    }
}
