// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Mersenne-61 (`p = 2^61 - 1`) 3-party additive secret sharing, fixed-point precision contract
//! (`F = 18, S = 12, F_master = 30`), shared-mask matrix Beaver triples, genuine masked exact-carry
//! truncation, 61-bit secret-shared bit decomposition, oblivious range-reduced Newton-Raphson
//! `InvSqrt`/`Recip`, and oblivious 64-segment cubic splines.
//!
//! ## Zero-Cleartext-Opening Custody Invariant
//! No online MPC protocol method in this crate calls `open_raw`, `open_u64`, or `open_f64` on any
//! secret share. Every online broadcast opens **strictly uniformly masked values** (`x + r mod M61`
//! with fresh uniform offline one-time pads `r`), and correlated preprocessing triples/pads are
//! generated strictly from offline randomness independent of all secret inputs.

use serde::{Deserialize, Serialize};

/// Mersenne-61 prime modulus `p = 2^61 - 1`.
pub const M61: u64 = (1u64 << 61) - 1;
/// Half-modulus threshold for centered signed representation in `[-2^60 + 1, 2^60 - 1]`.
pub const M61_HALF: u64 = M61 / 2;
/// Public signed-to-unsigned offset `2^58` ensuring `x + SIGNED_OFFSET in (0, 2^59)` for all `|x| < 2^58`.
const SIGNED_OFFSET: u64 = 1u64 << 58;

/// Default activation and gradient fixed-point fractional bits (`2^-18 ~ 3.81e-6`).
pub const DEFAULT_FRAC_ACT: u32 = 18;
/// Default static loss-scale exponent (`2^12 = 4096`), preventing Step-2 LoRA `dA` underflow.
pub const DEFAULT_LOSS_SCALE_SHIFT: u32 = 12;
/// Default master-weight fractional bits (`2^-30 ~ 9.31e-10`), stored inside the same 8-byte `M61` word.
pub const DEFAULT_FRAC_MASTER: u32 = 30;

/// Fixed-point precision contract for confidential `M61` training.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrecisionContract {
    /// Fractional bits for activations, active LoRA weights, and unscaled gradients (`F = 18`).
    pub frac_act: u32,
    /// Power-of-two static loss scaling applied to the backward seed (`S = 12`).
    pub loss_scale_shift: u32,
    /// Master-weight fractional bits for zero-RAM-overhead Error Feedback (`F_master = 30`).
    pub frac_master: u32,
}

impl Default for PrecisionContract {
    fn default() -> Self {
        Self {
            frac_act: DEFAULT_FRAC_ACT,
            loss_scale_shift: DEFAULT_LOSS_SCALE_SHIFT,
            frac_master: DEFAULT_FRAC_MASTER,
        }
    }
}

impl PrecisionContract {
    pub fn new(frac_act: u32, loss_scale_shift: u32, frac_master: u32) -> Result<Self, String> {
        if frac_act < 8 || frac_act > 26 {
            return Err(format!("frac_act {frac_act} outside safe range 8..=26"));
        }
        if frac_master < frac_act || frac_master > 42 {
            return Err(format!("frac_master {frac_master} must satisfy frac_act <= frac_master <= 42"));
        }
        if 2 * frac_act + loss_scale_shift >= 59 {
            return Err(format!(
                "precision envelope 2*F + S = {} >= 59 risks M61 wrap-around",
                2 * frac_act + loss_scale_shift
            ));
        }
        Ok(Self { frac_act, loss_scale_shift, frac_master })
    }

    #[inline]
    pub fn loss_scale_f64(&self) -> f64 {
        (1u64 << self.loss_scale_shift) as f64
    }

    #[inline]
    pub fn act_scale_f64(&self) -> f64 {
        (1u64 << self.frac_act) as f64
    }

    #[inline]
    pub fn master_scale_f64(&self) -> f64 {
        (1u64 << self.frac_master) as f64
    }
}

/// Deterministic SplitMix64 PRNG for reproducible tests, Beaver preprocessing, and share generation.
#[derive(Clone, Debug)]
pub struct DetRng(u64);

impl DetRng {
    pub fn new(seed: u64) -> Self {
        Self(seed.wrapping_add(0x9E37_79B9_7F4A_7C15))
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        let mut z = self.0;
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// Uniform element of `[0, M61)`.
    #[inline]
    pub fn m61(&mut self) -> u64 {
        loop {
            let v = self.next_u64() & M61;
            if v < M61 {
                return v;
            }
        }
    }

    #[inline]
    pub fn uniform_f64(&mut self) -> f64 {
        (self.next_u64() >> 11) as f64 * (1.0 / ((1u64 << 53) as f64))
    }

    /// Box-Muller standard normal sample.
    #[inline]
    pub fn normal_f64(&mut self) -> f64 {
        let u1 = self.uniform_f64().max(1e-12);
        let u2 = self.uniform_f64();
        (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
    }
}

#[inline(always)]
pub fn add61(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M61 { s - M61 } else { s }
}

#[inline(always)]
pub fn sub61(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M61 - b }
}

#[inline(always)]
pub fn mul61(a: u64, b: u64) -> u64 {
    let p = (a as u128) * (b as u128);
    let lo = (p as u64) & M61;
    let hi = (p >> 61) as u64;
    let mut s = lo + hi;
    if s >= M61 {
        s -= M61;
    }
    if s >= M61 {
        s -= M61;
    }
    s
}

#[inline(always)]
pub fn to_m61(v: i128) -> u64 {
    let r = v.rem_euclid(M61 as i128) as u64;
    if r == M61 { 0 } else { r }
}

#[inline(always)]
pub fn from_m61(v: u64) -> i64 {
    if v > M61_HALF {
        -((M61 - v) as i64)
    } else {
        v as i64
    }
}

/// Quantize a real scalar to canonical `M61` at scale `2^frac`.
#[inline]
pub fn quant_m61(v: f64, frac: u32) -> u64 {
    to_m61((v * (1u64 << frac) as f64).round() as i128)
}

/// 3-party additive secret share over `F_{M61}` (`sum_p s[p] mod M61 == secret`).
/// Each party stores a single 8-byte `u64`, whether at activation scale `F = 18` or master scale `F_master = 30`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Sh3(pub [u64; 3]);

/// Shared-mask matrix Beaver handle for a secret matrix `M` (`rows x cols`).
///
/// Masking `M` once opens **only** the uniformly masked `opened = M - R_M (mod M61)` so every
/// subsequent left/right multiplication reuses `opened` without re-transmitting `M`.
/// `offline_pad` holds **strictly** the offline preprocessing pad `R_M` (independent of `M`) so
/// correlated Beaver product shares `[R_A * R_B]` are generated without ever reading `A` or `B`.
#[derive(Clone, Debug)]
pub struct MaskedMatrix {
    pub rows: usize,
    pub cols: usize,
    /// Additive share of the random Beaver mask `[R_M]`.
    pub mask_share: Vec<Sh3>,
    /// Publicly opened difference `Delta_M = M - R_M mod M61` (information-theoretically uniform).
    pub opened: Vec<u64>,
    /// Offline dealer's random pad `R_M` (independent of secret `M`, used solely to deal `[R_A R_B]`).
    offline_pad: Vec<u64>,
}

impl MaskedMatrix {
    /// Local zero-round transpose of a masked matrix (`rows x cols -> cols x rows`).
    pub fn transpose(&self) -> Self {
        let mut mask_share = vec![Sh3::default(); self.rows * self.cols];
        let mut opened = vec![0u64; self.rows * self.cols];
        let mut offline_pad = vec![0u64; self.rows * self.cols];
        for r in 0..self.rows {
            for c in 0..self.cols {
                mask_share[c * self.rows + r] = self.mask_share[r * self.cols + c];
                opened[c * self.rows + r] = self.opened[r * self.cols + c];
                offline_pad[c * self.rows + r] = self.offline_pad[r * self.cols + c];
            }
        }
        Self { rows: self.cols, cols: self.rows, mask_share, opened, offline_pad }
    }
}

/// Running MPC operation, round, bandwidth, and oblivious overflow counters.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MpcStats {
    pub beaver_mults: u64,
    pub truncations: u64,
    pub nonlin_evals: u64,
    pub inv_sqrt_calls: u64,
    pub comm_bytes_per_party: u64,
    pub rounds: u64,
    pub mask_openings_elems: u64,
    pub matmul_masked_calls: u64,
}

impl MpcStats {
    pub fn delta_since(&self, earlier: &Self) -> Self {
        Self {
            beaver_mults: self.beaver_mults.saturating_sub(earlier.beaver_mults),
            truncations: self.truncations.saturating_sub(earlier.truncations),
            nonlin_evals: self.nonlin_evals.saturating_sub(earlier.nonlin_evals),
            inv_sqrt_calls: self.inv_sqrt_calls.saturating_sub(earlier.inv_sqrt_calls),
            comm_bytes_per_party: self.comm_bytes_per_party.saturating_sub(earlier.comm_bytes_per_party),
            rounds: self.rounds.saturating_sub(earlier.rounds),
            mask_openings_elems: self.mask_openings_elems.saturating_sub(earlier.mask_openings_elems),
            matmul_masked_calls: self.matmul_masked_calls.saturating_sub(earlier.matmul_masked_calls),
        }
    }
}

/// 3-party `M61` additive secret-sharing evaluator with zero cleartext secret openings.
pub struct MpcCtx {
    pub rng: DetRng,
    pub frac: u32,
    pub stats: MpcStats,
    /// Oblivious secret-shared overflow counter: incremented by `[x'_59 | x'_60]` inside bit-decompositions
    /// without opening any intermediate secret. Verified equal to `0` at client/test teardown.
    overflow_count_sh: Sh3,
}

impl MpcCtx {
    pub fn new(seed: u64, frac: u32) -> Self {
        let mut ctx = Self {
            rng: DetRng::new(seed),
            frac,
            stats: MpcStats::default(),
            overflow_count_sh: Sh3::default(),
        };
        ctx.overflow_count_sh = ctx.share_int(0);
        ctx
    }

    /// Client-boundary audit helper: open the oblivious overflow counter after a step/test completes.
    pub fn audit_overflow_count(&self) -> u64 {
        self.open_u64(self.overflow_count_sh)
    }

    /// Share an exact signed integer into 3 additive `M61` shares.
    #[inline]
    pub fn share_int(&mut self, v: i128) -> Sh3 {
        let s0 = self.rng.m61();
        let s1 = self.rng.m61();
        let s2 = sub61(sub61(to_m61(v), s0), s1);
        Sh3([s0, s1, s2])
    }

    /// Share a canonical `M61` residue in `[0, M61)`.
    #[inline]
    fn share_u64(&mut self, v: u64) -> Sh3 {
        debug_assert!(v < M61);
        let s0 = self.rng.m61();
        let s1 = self.rng.m61();
        let s2 = sub61(sub61(v, s0), s1);
        Sh3([s0, s1, s2])
    }

    /// Share a real scalar quantized at `2^frac`.
    #[inline]
    pub fn share_f64(&mut self, x: f64, frac: u32) -> Sh3 {
        let q = (x * (1u64 << frac) as f64).round() as i128;
        self.share_int(q)
    }

    /// Client-boundary reconstruction of a canonical `M61` field element (NEVER called on secrets inside MPC protocols!).
    #[inline]
    pub fn open_u64(&self, s: Sh3) -> u64 {
        add61(add61(s.0[0], s.0[1]), s.0[2])
    }

    /// Client-boundary reconstruction of a centered signed integer (for final output / test verification only).
    #[inline]
    pub fn open_raw(&self, s: Sh3) -> i64 {
        from_m61(self.open_u64(s))
    }

    /// Client-boundary reconstruction of a real scalar at `2^frac` (for final output / test verification only).
    #[inline]
    pub fn open_f64(&self, s: Sh3, frac: u32) -> f64 {
        self.open_raw(s) as f64 / ((1u64 << frac) as f64)
    }

    /// Reconstruct a **uniformly masked** public value `x + r mod M61` (or `x - r mod M61`) where `r` is a fresh
    /// uniform one-time pad over `F_{M61}`. Information-theoretically independent of `x`.
    #[inline]
    pub(crate) fn open_masked_uniform(&self, masked_sh: Sh3) -> u64 {
        add61(add61(masked_sh.0[0], masked_sh.0[1]), masked_sh.0[2])
    }

    #[inline]
    pub fn add(a: Sh3, b: Sh3) -> Sh3 {
        Sh3([add61(a.0[0], b.0[0]), add61(a.0[1], b.0[1]), add61(a.0[2], b.0[2])])
    }

    #[inline]
    pub fn sub(a: Sh3, b: Sh3) -> Sh3 {
        Sh3([sub61(a.0[0], b.0[0]), sub61(a.0[1], b.0[1]), sub61(a.0[2], b.0[2])])
    }

    #[inline]
    pub fn neg(a: Sh3) -> Sh3 {
        Sh3([sub61(0, a.0[0]), sub61(0, a.0[1]), sub61(0, a.0[2])])
    }

    #[inline]
    pub fn mul_pub(a: Sh3, c: u64) -> Sh3 {
        Sh3([mul61(a.0[0], c), mul61(a.0[1], c), mul61(a.0[2], c)])
    }

    #[inline]
    pub fn add_pub(a: Sh3, c: u64) -> Sh3 {
        Sh3([add61(a.0[0], c), a.0[1], a.0[2]])
    }

    /// Share of a public constant `c` (`[c, 0, 0]` — zero communication).
    #[inline]
    pub fn pub_const(c: u64) -> Sh3 {
        Sh3([c, 0, 0])
    }

    /// Exact Beaver product of two `M61` shares (raw field product without truncation).
    /// Opens ONLY uniformly masked `d = x - a` and `e = y - b`.
    #[inline]
    pub fn mul_raw(&mut self, x: Sh3, y: Sh3) -> Sh3 {
        let ra = self.rng.m61();
        let rb = self.rng.m61();
        let a = self.share_u64(ra);
        let b = self.share_u64(rb);
        let c = self.share_u64(mul61(ra, rb));
        let d = self.open_masked_uniform(Self::sub(x, a));
        let e = self.open_masked_uniform(Self::sub(y, b));
        let mut z = Self::add(Self::add(c, Self::mul_pub(b, d)), Self::mul_pub(a, e));
        z.0[0] = add61(z.0[0], mul61(d, e));
        self.stats.beaver_mults += 1;
        self.stats.comm_bytes_per_party += 16;
        z
    }

    /// Exact bit-comparison `([c_lo < r_lo], [c_lo == r_lo])` between public `n_bits`-bit integer `c_lo`
    /// and secret-shared offline random bits `r_bits[0..n_bits]` (LSB first). Zero secret opening.
    pub(crate) fn lt_eq_pub_secret_bits(&mut self, c_lo: u64, r_bits: &[Sh3]) -> (Sh3, Sh3) {
        let mut lt = Self::pub_const(0);
        let mut eq = Self::pub_const(1);
        for (k, &rk) in r_bits.iter().enumerate() {
            let ck = (c_lo >> k) & 1;
            let rk_lt = self.mul_raw(rk, lt);
            let rk_eq = self.mul_raw(rk, eq);
            if ck == 0 {
                // lt_new = rk + (1 - rk) * lt = rk + lt - rk*lt
                // eq_new = (1 - rk) * eq = eq - rk*eq
                lt = Self::sub(Self::add(rk, lt), rk_lt);
                eq = Self::sub(eq, rk_eq);
            } else {
                // lt_new = rk * lt; eq_new = rk * eq
                lt = rk_lt;
                eq = rk_eq;
            }
        }
        (lt, eq)
    }

    /// Genuine 1-round masked exact-carry truncation `floor((x + 2^(shift - 1)) / 2^shift)` on `M61` shares.
    ///
    /// Opens ONLY the uniformly masked `c = (x + 2^58 + 2^(shift - 1) + r) mod M61`, computes the exact
    /// Mersenne wrap bit `[w] = [r_60] * (1 - c_60)` and exact low-bit borrow `carry = w * (1 - eq) - lt`
    /// purely in `M61` shares. Zero cleartext opening of `x` AND 100% deterministic for bit-exact checkpointing!
    pub fn trunc(&mut self, x: Sh3, shift: u32) -> Sh3 {
        if shift == 0 {
            return x;
        }
        assert!(shift <= 56, "trunc shift {shift} exceeds 56");
        // 1. Offline preprocessing: fresh uniform r in [0, M61) with shared [r], [r_hi], [r_60], and [r_0..shift].
        let r = self.rng.m61();
        let r_sh = self.share_u64(r);
        let r_hi_sh = self.share_u64(r >> shift);
        let r_msb_sh = self.share_u64((r >> 60) & 1);
        let r_lo_bits: Vec<Sh3> = (0..shift).map(|k| self.share_u64((r >> k) & 1)).collect();

        // 2. Online: add public signed offset + round-half-up bias, mask with [r], open ONLY uniform c!
        let half = 1u64 << (shift - 1);
        let x_off = Self::add_pub(x, add61(SIGNED_OFFSET, half));
        let c = self.open_masked_uniform(Self::add(x_off, r_sh));

        // 3. Exact Mersenne wrap bit [w] = [r_60] * (1 - c_60) (0 mults!).
        let c_msb = (c >> 60) & 1;
        let w = if c_msb == 0 { r_msb_sh } else { Self::pub_const(0) };

        // 4. Exact low-bit carry = w * (1 - eq) - lt using public c_lo vs secret offline bits [r_lo].
        let mask_lo = (1u64 << shift) - 1;
        let c_lo = c & mask_lo;
        let (lt, eq) = self.lt_eq_pub_secret_bits(c_lo, &r_lo_bits);
        let one_m_eq = Self::sub(Self::pub_const(1), eq);
        let carry = Self::sub(self.mul_raw(w, one_m_eq), lt);

        // 5. Recombine truncated share: c_hi - [r_hi] + [w] * (M61 >> shift) + [carry] - (SIGNED_OFFSET >> shift).
        let c_hi = c >> shift;
        let p_hi = M61 >> shift;
        let off_hi = SIGNED_OFFSET >> shift;
        let mut res = Self::sub(Self::pub_const(c_hi), r_hi_sh);
        res = Self::add(res, Self::mul_pub(w, p_hi));
        res = Self::add(res, carry);
        res = Self::sub(res, Self::pub_const(off_hi));

        self.stats.truncations += 1;
        self.stats.comm_bytes_per_party += 8;
        res
    }

    /// Fixed-point multiply (raw Beaver product followed by exact masked truncation by `shift`).
    #[inline]
    pub fn fmul(&mut self, x: Sh3, y: Sh3, shift: u32) -> Sh3 {
        let prod = self.mul_raw(x, y);
        self.trunc(prod, shift)
    }

    /// Mask and open a secret matrix `m` (`rows x cols`) ONCE using fresh uniform offline pads `R_M`,
    /// returning a reusable [`MaskedMatrix`]. Leaks zero bits about `m`.
    pub fn mask_matrix(&mut self, m: &[Sh3], rows: usize, cols: usize) -> MaskedMatrix {
        assert_eq!(m.len(), rows * cols);
        let mut mask_share = Vec::with_capacity(m.len());
        let mut opened = Vec::with_capacity(m.len());
        let mut offline_pad = Vec::with_capacity(m.len());
        for &elem in m {
            let r = self.rng.m61();
            let r_sh = self.share_u64(r);
            opened.push(self.open_masked_uniform(Self::sub(elem, r_sh)));
            mask_share.push(r_sh);
            offline_pad.push(r);
        }
        self.stats.mask_openings_elems += m.len() as u64;
        self.stats.comm_bytes_per_party += (m.len() * 8) as u64;
        self.stats.rounds += 1;
        MaskedMatrix { rows, cols, mask_share, opened, offline_pad }
    }

    /// Exact shared-mask matrix Beaver product `A (m x k) * B (k x n)` using ALREADY-MASKED operands!
    ///
    /// Correlated `[C] = [R_A * R_B]` is dealt purely from the input-independent offline pads `(R_A, R_B)`.
    /// Online evaluation performs ONLY local linear combinations on each party's shares, followed by
    /// genuine masked truncation. Zero cleartext secret reconstruction!
    pub fn matmul_masked(&mut self, a: &MaskedMatrix, b: &MaskedMatrix, shift: u32) -> Vec<Sh3> {
        assert_eq!(a.cols, b.rows, "matmul_masked dimension mismatch: {} != {}", a.cols, b.rows);
        let (m, k, n) = (a.rows, a.cols, b.cols);
        let mut out = vec![Sh3::default(); m * n];
        for i in 0..m {
            for j in 0..n {
                // Offline Beaver correlation [C_{ij}] = [sum_p R_A[i, p] * R_B[p, j]] (independent of A, B!)
                let mut c_pad = 0u64;
                for p in 0..k {
                    c_pad = add61(c_pad, mul61(a.offline_pad[i * k + p], b.offline_pad[p * n + j]));
                }
                let mut acc = self.share_u64(c_pad);
                let mut dd = 0u64;
                for p in 0..k {
                    let da = a.opened[i * k + p];
                    let db = b.opened[p * n + j];
                    acc = Self::add(acc, Self::mul_pub(b.mask_share[p * n + j], da));
                    acc = Self::add(acc, Self::mul_pub(a.mask_share[i * k + p], db));
                    dd = add61(dd, mul61(da, db));
                }
                acc.0[0] = add61(acc.0[0], dd);
                out[i * n + j] = self.trunc(acc, shift);
            }
        }
        self.stats.beaver_mults += (m * k * n) as u64;
        self.stats.matmul_masked_calls += 1;
        out
    }

    /// Standard one-shot matrix Beaver product `A (m x k) * B (k x n)`, truncated once per output by `shift`.
    pub fn matmul_sec(&mut self, a: &[Sh3], b: &[Sh3], m: usize, k: usize, n: usize, shift: u32) -> Vec<Sh3> {
        let ma = self.mask_matrix(a, m, k);
        let mb = self.mask_matrix(b, k, n);
        self.stats.rounds = self.stats.rounds.saturating_sub(1);
        self.matmul_masked(&ma, &mb, shift)
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Secret-Shared Bit-Decomposition & Oblivious Comparisons (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Exact secret-shared binary decomposition of `x' = (x + public_offset) in [0, 2^59)` over `M61`,
    /// returning `n_bits` LSB-first secret-shared bits `[b_0, ..., b_{n_bits - 1}]` in `{0, 1}`.
    ///
    /// Uses the Mersenne-61 exact identity `x' = (c + (~r) + (1 - w)) mod 2^61` where `c = (x' + r) mod M61`
    /// is uniformly masked and `w = r_60 * (1 - c_60)`. Zero cleartext secret opening!
    pub fn bit_decompose_m61(&mut self, x: Sh3, public_offset: u64, n_bits: usize) -> Vec<Sh3> {
        assert!((1..=61).contains(&n_bits));
        let r = self.rng.m61();
        let r_sh = self.share_u64(r);
        let r_msb_sh = self.share_u64((r >> 60) & 1);
        let x_off = Self::add_pub(x, public_offset);
        let c = self.open_masked_uniform(Self::add(x_off, r_sh));
        let c_msb = (c >> 60) & 1;
        let w = if c_msb == 0 { r_msb_sh } else { Self::pub_const(0) };
        let mut carry = Self::sub(Self::pub_const(1), w);

        let need = n_bits.max(if public_offset == SIGNED_OFFSET { 60 } else { n_bits });
        let mut bits = Vec::with_capacity(need);
        let one = Self::pub_const(1);
        for k in 0..need {
            let ck = (c >> k) & 1;
            let nr_k = self.share_u64(1 - ((r >> k) & 1));
            let (p_k, g_k) = if ck == 0 {
                (nr_k, Self::pub_const(0))
            } else {
                (Self::sub(one, nr_k), nr_k)
            };
            let pc = self.mul_raw(p_k, carry);
            // s_k = p_k + carry - 2 * (p_k * carry)
            let s_k = Self::sub(Self::add(p_k, carry), Self::add(pc, pc));
            carry = Self::add(g_k, pc);
            bits.push(s_k);
        }
        // Obliviously audit signed overflow (bit 59 set on offset value => |x| >= 2^58).
        if public_offset == SIGNED_OFFSET && bits.len() >= 60 {
            self.overflow_count_sh = Self::add(self.overflow_count_sh, bits[59]);
        }
        bits.truncate(n_bits);
        bits
    }

    /// Secret-shared comparison `[a < b]` in `{0, 1}` for signed `|a - b| < 2^58`. Zero `open_raw`.
    pub fn lt_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        let diff = Self::sub(a, b);
        let bits = self.bit_decompose_m61(diff, SIGNED_OFFSET, 59);
        // diff + 2^58 < 2^58 iff diff < 0 iff bits[58] == 0.
        Self::sub(Self::pub_const(1), bits[58])
    }

    /// Secret-shared maximum `max(a, b) = b + (1 - [a < b]) * (a - b)`. Zero `open_raw`.
    pub fn max_m61(&mut self, a: Sh3, b: Sh3) -> Sh3 {
        let a_lt_b = self.lt_m61(a, b);
        let a_ge_b = Self::sub(Self::pub_const(1), a_lt_b);
        let diff = Self::sub(a, b);
        Self::add(b, self.mul_raw(a_ge_b, diff))
    }

    /// Compute one-hot MSB indicator `[msb_0..59]` and clamped bits `[b_0..59]` for positive `x` (obliviously
    /// clamping `x <= 0` to `1` without opening `x`).
    fn positive_bits_and_msb_onehot(&mut self, x: Sh3) -> (Vec<Sh3>, Vec<Sh3>) {
        let mut bits = self.bit_decompose_m61(x, SIGNED_OFFSET, 59);
        // Check sign bit: bits[58] == 1 iff x >= 0; if x < 0, zero all low 58 bits obliviously!
        let is_nonneg = bits[58];
        let mut pos_bits = Vec::with_capacity(59);
        for k in 0..58 {
            pos_bits.push(self.mul_raw(is_nonneg, bits[k]));
        }
        pos_bits.push(Self::pub_const(0)); // bit 58 is always 0 for x in [0, 2^58)
        let _ = bits.pop();

        // Prefix OR from MSB (58) down to LSB (0)
        let mut por = vec![Self::pub_const(0); 59];
        por[58] = pos_bits[58];
        for i in (0..58).rev() {
            let bi = pos_bits[i];
            let hi = por[i + 1];
            por[i] = Self::sub(Self::add(hi, bi), self.mul_raw(hi, bi));
        }
        let mut msb = vec![Self::pub_const(0); 59];
        msb[58] = por[58];
        for i in 0..58 {
            msb[i] = Self::sub(por[i], por[i + 1]);
        }
        // If x <= 0 (por[0] == 0), obliviously set bit 0 and msb[0] to 1 (equivalent to .max(1))!
        let is_zero = Self::sub(Self::pub_const(1), por[0]);
        pos_bits[0] = Self::add(pos_bits[0], is_zero);
        msb[0] = Self::add(msb[0], is_zero);
        (pos_bits, msb)
    }

    // -----------------------------------------------------------------------------------------------------
    // Oblivious Range-Reduced Newton-Raphson InvSqrt & Recip + Cubic Splines (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Pure `M61` oblivious bit-length range-reduced Newton-Raphson `1 / sqrt(x)` for positive fixed-point
    /// `x` at `2^frac`. Zero `open_raw`, zero multiplicative blinding.
    pub fn inv_sqrt_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.inv_sqrt_m61_scaled(x, frac, frac)
    }

    /// Generalized oblivious range-reduced Newton-Raphson `1 / sqrt(x)` where input `x` is at scale
    /// `2^in_frac` (e.g., `2 * frac = 36` for un-truncated sum-of-squares) and output is at `2^out_frac`.
    ///
    /// Keeps both `x` AND its bit-length `k` completely secret-shared via one-hot MSB extraction!
    pub fn inv_sqrt_m61_scaled(&mut self, x: Sh3, in_frac: u32, out_frac: u32) -> Sh3 {
        self.stats.nonlin_evals += 1;
        self.stats.inv_sqrt_calls += 1;
        self.stats.rounds += 12;

        let (bits, msb) = self.positive_bits_and_msb_onehot(x);

        // Obliviously extract normalized mantissa u in [0.25, 1.0) at scale 2^out_frac:
        // For each MSB bit position i in 0..59, k(i) = floor((i - in_frac + 2) / 2),
        // rsh(i) = in_frac - out_frac + 2*k(i).
        let mut u = Self::pub_const(0);
        let k_max = (58i32 - in_frac as i32 + 2).div_euclid(2).max(0);
        let mut scale_sum = Self::pub_const(0);
        for i in 0..59usize {
            let k_i = (i as i32 - in_frac as i32 + 2).div_euclid(2);
            let rsh = in_frac as i32 - out_frac as i32 + 2 * k_i;
            // window_i = sum_{j = max(0, rsh)..=i} bits[j] * 2^(j - rsh) (0 mults, local linear comb!)
            let j_lo = rsh.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - rsh) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));

            // Rescale factor 2^(k_max - k_i): guaranteed in [0, 30] bits so y * scale << 2^59!
            let exp_s = (k_max - k_i) as u32;
            debug_assert!(exp_s <= 32);
            scale_sum = Self::add(scale_sum, Self::mul_pub(msb[i], 1u64 << exp_s));
        }

        // Quadratic minimax seed on [0.25, 1.0]: y0 = 2.58 - 2.40*u + 0.82*u^2
        let one_f = (1u64 << out_frac) as f64;
        let c0 = to_m61((2.58 * one_f).round() as i128);
        let c1 = to_m61((-2.40 * one_f).round() as i128);
        let c2 = to_m61((0.82 * one_f).round() as i128);
        let u2 = self.fmul(u, u, out_frac);
        let t1 = self.trunc(Self::mul_pub(u, c1), out_frac);
        let t2 = self.trunc(Self::mul_pub(u2, c2), out_frac);
        let mut y = Self::add_pub(Self::add(t1, t2), c0);

        // 4 Newton-Raphson steps: y <- y * (3 - u * y^2) / 2
        let three_sh = Self::pub_const(to_m61(3i128 << out_frac));
        for _ in 0..4 {
            let y2 = self.fmul(y, y, out_frac);
            let uy2 = self.fmul(u, y2, out_frac);
            let diff = Self::sub(three_sh, uy2);
            let prod = self.mul_raw(y, diff);
            y = self.trunc(prod, out_frac + 1);
        }

        // Oblivious unscaling: res = trunc(y * scale_sum, k_max)
        let scaled = self.mul_raw(y, scale_sum);
        self.trunc(scaled, k_max as u32)
    }

    /// Pure `M61` oblivious range-reduced Newton-Raphson reciprocal `1 / x` for positive fixed-point `x` at `2^frac`.
    pub fn recip_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        self.stats.nonlin_evals += 1;
        self.stats.rounds += 11;

        let (bits, msb) = self.positive_bits_and_msb_onehot(x);

        // Extract normalized mantissa u in [0.5, 1.0) at 2^frac: k(i) = i + 1 - frac.
        let mut u = Self::pub_const(0);
        let k_max_lo = (29i32 + 1 - frac as i32).max(0);
        let k_max_hi = (58i32 + 1 - frac as i32).max(0);
        let mut scale_lo = Self::pub_const(0);
        let mut scale_hi = Self::pub_const(0);

        for i in 0..59usize {
            let k_i = i as i32 + 1 - frac as i32;
            let j_lo = k_i.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - k_i) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));

            if i < 30 {
                let exp_s = (k_max_lo - k_i) as u32;
                scale_lo = Self::add(scale_lo, Self::mul_pub(msb[i], 1u64 << exp_s));
            } else {
                let exp_s = (k_max_hi - k_i) as u32;
                scale_hi = Self::add(scale_hi, Self::mul_pub(msb[i], 1u64 << exp_s));
            }
        }

        // Linear minimax seed on [0.5, 1.0]: y0 = 2.9142 - 2.0 * u
        let one_f = (1u64 << frac) as f64;
        let c0 = to_m61((2.9142 * one_f).round() as i128);
        let c1 = to_m61((-2.0 * one_f).round() as i128);
        let mut y = Self::add_pub(self.trunc(Self::mul_pub(u, c1), frac), c0);

        let two_sh = Self::pub_const(to_m61(2i128 << frac));
        for _ in 0..4 {
            let uy = self.fmul(u, y, frac);
            let diff = Self::sub(two_sh, uy);
            y = self.fmul(y, diff, frac);
        }

        // Split two-half unscaling keeps every intermediate strictly < 2^50 << 2^59!
        let lo_prod = self.mul_raw(y, scale_lo);
        let hi_prod = self.mul_raw(y, scale_hi);
        let lo_res = self.trunc(lo_prod, k_max_lo as u32);
        let hi_res = self.trunc(hi_prod, k_max_hi as u32);
        Self::add(lo_res, hi_res)
    }

    /// Pure `M61` oblivious natural logarithm `ln(p)` for positive `p` at scale `2^frac` (for secret-shared cross-entropy loss).
    pub fn ln_m61(&mut self, p: Sh3, frac: u32) -> Sh3 {
        self.stats.nonlin_evals += 1;
        let (bits, msb) = self.positive_bits_and_msb_onehot(p);
        let mut u = Self::pub_const(0);
        let mut k_ln2 = Self::pub_const(0);
        for i in 0..59usize {
            let k_i = i as i32 + 1 - frac as i32;
            let j_lo = k_i.max(0) as usize;
            let mut win = Self::pub_const(0);
            for j in j_lo..=i {
                let sh = (j as i32 - k_i) as u32;
                if sh < 60 {
                    win = Self::add(win, Self::mul_pub(bits[j], 1u64 << sh));
                }
            }
            u = Self::add(u, self.mul_raw(msb[i], win));
            let term = quant_m61((k_i as f64) * std::f64::consts::LN_2, frac);
            k_ln2 = Self::add(k_ln2, Self::mul_pub(msb[i], term));
        }
        // Center u in [0.5, 1.0) at 0.75: y = (4/3)*(u - 0.75) in [-1/3, +1/3], degree-7 Taylor ln(1 + y) (< 3e-5 err!)
        let three_qtr = to_m61((0.75 * ((1u64 << frac) as f64)).round() as i128);
        let four_thirds = quant_m61(4.0 / 3.0, frac);
        let u_diff = Self::sub(u, Self::pub_const(three_qtr));
        let y = self.trunc(Self::mul_pub(u_diff, four_thirds), frac);
        let c7 = quant_m61(1.0 / 7.0, frac);
        let c6 = quant_m61(-1.0 / 6.0, frac);
        let c5 = quant_m61(0.2, frac);
        let c4 = quant_m61(-0.25, frac);
        let c3 = quant_m61(1.0 / 3.0, frac);
        let c2 = quant_m61(-0.5, frac);
        let c1 = 1u64 << frac;
        let ln_075 = quant_m61(0.75f64.ln(), frac);
        let acc = Self::add_pub(self.trunc(Self::mul_pub(y, c7), frac), c6);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c5);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c4);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c3);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c2);
        let acc = Self::add_pub(self.fmul(y, acc, frac), c1);
        let ln_u = Self::add_pub(self.fmul(y, acc, frac), ln_075);
        Self::add(ln_u, k_ln2)
    }

    /// Expand 6 secret-shared index bits (LSB first) into a 64-entry one-hot indicator vector (`62` Beaver mults).
    fn expand_onehot_64(&mut self, idx_bits: &[Sh3]) -> Vec<Sh3> {
        debug_assert_eq!(idx_bits.len(), 6);
        let one = Self::pub_const(1);
        // Expand MSB-first so entry `idx` corresponds to `sum_k idx_bits[k] * 2^k`!
        let mut cur = vec![Self::sub(one, idx_bits[5]), idx_bits[5]];
        for &b in idx_bits[..5].iter().rev() {
            let mut next = Vec::with_capacity(cur.len() * 2);
            for &v in &cur {
                let v1 = self.mul_raw(v, b);
                let v0 = Self::sub(v, v1);
                next.push(v0);
                next.push(v1);
            }
            cur = next;
        }
        cur
    }

    /// Oblivious 64-segment piecewise Hermite cubic spline over `[lo_int, lo_int + 16)` (width `0.25` per segment).
    /// Zero `open_raw`: clamp flags, 6-bit segment index, and local offset `t in [0, 1)` are all secret-shared!
    fn eval_hermite64_m61(
        &mut self,
        x: Sh3,
        lo_int: i64,
        frac: u32,
        table: &[(u64, u64, u64, u64); 64],
        below_val: Sh3,
        above_val: Sh3,
    ) -> Sh3 {
        self.stats.nonlin_evals += 1;
        let one = 1i64 << frac;
        let shift_pub = to_m61((-lo_int * one) as i128);
        let x_sh = Self::add_pub(x, shift_pub);

        // Bit-decompose x_sh + SIGNED_OFFSET:
        //   bits[58] == 0  <=>  x_sh < 0 (below window)
        //   bits[58] == 1 && any(bits[frac+4 .. 58])  <=>  x_sh >= 16 (above window)
        let bits = self.bit_decompose_m61(x_sh, SIGNED_OFFSET, 59);
        let is_nonneg = bits[58];
        let below = Self::sub(Self::pub_const(1), is_nonneg);

        // OR over bits[frac + 4 .. 58] to detect x_sh >= 16 (in-window iff hi_or == 0 && is_nonneg == 1)
        let hi_start = (frac + 4) as usize;
        let mut hi_or = Self::pub_const(0);
        for &bk in &bits[hi_start..58] {
            let prod = self.mul_raw(hi_or, bk);
            hi_or = Self::sub(Self::add(hi_or, bk), prod);
        }
        let above = self.mul_raw(is_nonneg, hi_or);
        let in_win = Self::sub(Self::sub(Self::pub_const(1), below), above);

        // 6-bit segment index = bits[frac - 2 .. frac + 4] -> 64-entry one-hot vector
        let idx_lo = (frac - 2) as usize;
        let onehot = self.expand_onehot_64(&bits[idx_lo..idx_lo + 6]);

        // Local Hermite parameter t = (x_sh mod 2^(frac - 2)) << 2 in [0, 2^frac) (0 mults!)
        let mut t_sh = Self::pub_const(0);
        for j in 0..idx_lo {
            t_sh = Self::add(t_sh, Self::mul_pub(bits[j], 1u64 << (j + 2)));
        }

        // Local 0-round dot products with public Hermite tables
        let mut c0 = Self::pub_const(0);
        let mut c1 = Self::pub_const(0);
        let mut c2 = Self::pub_const(0);
        let mut c3 = Self::pub_const(0);
        for (idx, &e) in onehot.iter().enumerate() {
            let (k0, k1, k2, k3) = table[idx];
            c0 = Self::add(c0, Self::mul_pub(e, k0));
            c1 = Self::add(c1, Self::mul_pub(e, k1));
            c2 = Self::add(c2, Self::mul_pub(e, k2));
            c3 = Self::add(c3, Self::mul_pub(e, k3));
        }

        // Horner cubic evaluation: c0 + t * (c1 + t * (c2 + t * c3))
        let acc = Self::add(c2, self.fmul(t_sh, c3, frac));
        let acc = Self::add(c1, self.fmul(t_sh, acc, frac));
        let poly = Self::add(c0, self.fmul(t_sh, acc, frac));

        // Oblivious clamp selection
        let mut out = self.mul_raw(in_win, poly);
        out = Self::add(out, self.mul_raw(below, below_val));
        out = Self::add(out, self.mul_raw(above, above_val));
        out
    }

    fn hermite64_table(lo_f: f64, frac: u32, f: impl Fn(f64) -> f64, df: impl Fn(f64) -> f64) -> [(u64, u64, u64, u64); 64] {
        let one_f = (1u64 << frac) as f64;
        let q = |v: f64| to_m61((v * one_f).round() as i128);
        let h = 0.25;
        std::array::from_fn(|idx| {
            let a = lo_f + (idx as f64) * h;
            let b = a + h;
            let (fa, fb, dfa, dfb) = (f(a), f(b), df(a), df(b));
            let c0 = fa;
            let c1 = h * dfa;
            let c2 = 3.0 * (fb - fa) - h * (2.0 * dfa + dfb);
            let c3 = 2.0 * (fa - fb) + h * (dfa + dfb);
            (q(c0), q(c1), q(c2), q(c3))
        })
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `sigmoid(x)` on `[-8, 8]`.
    pub fn sigmoid_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let dsg = |z: f64| {
            let s = 1.0 / (1.0 + (-z).exp());
            s * (1.0 - s)
        };
        let table = Self::hermite64_table(-8.0, frac, sg, dsg);
        self.eval_hermite64_m61(x, -8, frac, &table, Self::pub_const(0), Self::pub_const(1u64 << frac))
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `softplus(x)` on `[-8, 8]`, linear above 8.
    pub fn softplus_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let sp = |z: f64| if z > 20.0 { z } else { z.exp().ln_1p() };
        let sg = |z: f64| 1.0 / (1.0 + (-z).exp());
        let table = Self::hermite64_table(-8.0, frac, sp, sg);
        self.eval_hermite64_m61(x, -8, frac, &table, Self::pub_const(0), x)
    }

    /// Pure `M61` oblivious 64-segment piecewise Hermite cubic spline for `exp(x)` on `[-16, 0]`.
    pub fn exp_neg_m61(&mut self, x: Sh3, frac: u32) -> Sh3 {
        let ex = |z: f64| z.exp();
        let table = Self::hermite64_table(-16.0, frac, ex, ex);
        self.eval_hermite64_m61(x, -16, frac, &table, Self::pub_const(0), Self::pub_const(1u64 << frac))
    }

    // -----------------------------------------------------------------------------------------------------
    // Genuine Share-Domain Conversions M61 <-> M31 and M61 <-> Q_STREAM (ZERO open_raw!)
    // -----------------------------------------------------------------------------------------------------

    /// Convert a secret-shared signed integer `[x]` in `M61` (`|x| < 2^28`) into 3-party additive shares
    /// modulo `q` (`sum_p out[p] == x mod q`) via 1-round uniform-pad masking. Zero `open_raw`!
    pub fn convert_m61_to_mod_q(&mut self, x: Sh3, q: u64) -> [u64; 3] {
        let off = 1u64 << 28; // x' = x + 2^28 in (0, 2^29) << 2^59
        let r = self.rng.m61();
        let r_sh = self.share_u64(r);
        let r_msb_bit = (r >> 60) & 1;

        // Share r mod q and r_msb_bit in Z_q (offline correlated preprocessing, independent of x!)
        let share_mod_q = |val: u64, rng: &mut DetRng| -> [u64; 3] {
            let v = val % q;
            let a = rng.next_u64() % q;
            let b = rng.next_u64() % q;
            let ab = (a as u128 + b as u128) % (q as u128);
            let c = ((v as u128 + q as u128 - ab) % (q as u128)) as u64;
            [a, b, c]
        };
        let r_q = share_mod_q(r, &mut self.rng);
        let r_msb_q = share_mod_q(r_msb_bit, &mut self.rng);

        // Online: open ONLY uniformly masked c = (x + off + r) mod M61
        let c = self.open_masked_uniform(Self::add(Self::add_pub(x, off), r_sh));
        let c_msb = (c >> 60) & 1;
        let m61_mod_q = (M61 as u128) % (q as u128);
        let c_mod_q = (c as u128) % (q as u128);
        let off_mod_q = (off as u128) % (q as u128);
        let q128 = q as u128;

        let mut out = [0u64; 3];
        for p in 0..3 {
            let w_p = if c_msb == 0 { r_msb_q[p] as u128 } else { 0u128 };
            let mut term = (w_p * m61_mod_q) % q128;
            term = (term + q128 - (r_q[p] as u128)) % q128;
            if p == 0 {
                term = (term + c_mod_q + q128 - off_mod_q) % q128;
            }
            out[p] = term as u64;
        }
        self.stats.comm_bytes_per_party += 8;
        out
    }

    /// Convert 3-party additive shares `(y_0, y_1, y_2)` modulo `M31 = 2^31 - 1` (representing a signed
    /// integer `y in (-2^30, 2^30)`) back into `M61` shares `[y]` via 1-round uniform-pad masking and exact
    /// 31-bit wrap-bit detection. Zero `open_raw`!
    pub fn convert_m31_to_m61(&mut self, y_m31: [u64; 3]) -> Sh3 {
        const M31_U64: u64 = (1u64 << 31) - 1;
        const OFF31: u64 = 1u64 << 30;
        // Offline uniform mask s in [0, M31) shared in both M31 and M61 (with shared 31 bits in M61!)
        let s = loop {
            let v = self.rng.next_u64() & M31_U64;
            if v < M31_U64 {
                break v;
            }
        };
        let s0 = self.rng.next_u64() % M31_U64;
        let s1 = self.rng.next_u64() % M31_U64;
        let s2 = (s + 2 * M31_U64 - s0 - s1) % M31_U64;
        let s_m61 = self.share_u64(s);
        let s_bits: Vec<Sh3> = (0..31).map(|k| self.share_u64((s >> k) & 1)).collect();

        // Online: open ONLY uniformly masked c31 = (y + OFF31 + s) mod M31
        let m0 = (y_m31[0] + OFF31 + s0) % M31_U64;
        let m1 = (y_m31[1] + s1) % M31_U64;
        let m2 = (y_m31[2] + s2) % M31_U64;
        let c31 = (m0 + m1 + m2) % M31_U64;

        // Exact wrap bit w31 = [c31 < s] in M61 (since y' = y + 2^30 in (0, M31), y' + s >= M31 iff c31 < s!)
        let (w31, _) = self.lt_eq_pub_secret_bits(c31, &s_bits);

        // Exact integer y = c31 - s + w31 * M31 - OFF31 in M61 shares
        let mut res = Self::sub(Self::pub_const(c31), s_m61);
        res = Self::add(res, Self::mul_pub(w31, M31_U64));
        res = Self::sub(res, Self::pub_const(OFF31));
        self.stats.comm_bytes_per_party += 4;
        res
    }
}
