// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batched constant-round degree-2 FLIOP (`BBC+19` / `HatTrick`-style) over `ZmExt2 = F_p61 x F_m61`
//! with `Ext2(p61) x Ext2(m61)` SPDZ MACs and `Ext3(p61) x Ext3(m61)` challenge/folding fields.
//!
//! ## Problem Solved
//! Previously, `Party::spline_v2_ext2` / `Party::spline_checks_ext2` ran `4` challenge views x `2`
//! square-opening batches (`8x` redundant openings of every dealt carry bit, hint bit, one-hot sketch,
//! support sketch, and payload square), spending `~16.7 KB/gate` of check traffic and splitting wide
//! `17,408`-gate Bonsai MLP layers into `5` sequential `GATES_PER_BATCH = 4096` sub-batches (`15` online
//! rounds per MLP layer).
//!
//! ## Construction
//! [`FlIopBatchAccumulator`] accumulates arbitrarily many degree-2 quadratic relations
//! `L_k + sum_{j in S_k} c_j * U_j * V_j = 0` (covering bit checks `b_i * (b_i - 1) = 0`, one-hot
//! sketches `A_0^2 - B_0 = 0`, support checks `C_lambda * A_0 - A_lambda = 0`, payload checks
//! `r_low^2 - C_2 = 0`, general product relations `u_i * v_i - z_i = 0`, and pure linear zero checks
//! `L_k = 0`) across an entire layer or full token pass, partitioned by dealer `d in {0, 1, 2}`:
//!
//! 1. **Extension-field challenge & batching (`|E_p| = p61^3 > 2^182.96`, `|E_q| = m61^3 ~ 2^183`)**:
//!    - `Ext3P = F_p61[X] / (X^3 + X + 1)` (irreducible over `p61 = 2^61 - 2^54 + 1`),
//!    - `Ext3Q = F_m61[X] / (X^3 - 5)` (irreducible over `m61 = 2^61 - 1`).
//!    Because `Ext2` MACs `(m0 = Delta_0 * v, m1 = Delta_1 * v)` are base-field linear, every `Ext3`
//!    linear combination commutes with `(Delta_0, Delta_1)` component-wise.
//! 2. **Constant-round `BBC+19` degree-2 folding (`L <= 3` levels for any `M` up to `2^30`)**:
//!    - Batch all `K` equations with independent random `gamma_k in E` (error `<= |E|^-1 < 2^-182.96`)
//!      into one inner-product claim `sum_{j < M} U_j * V_j = -L^*`.
//!    - At each folding level `l = 1..=L` with branching factor `R_l` (`M_l = R_l * B_l`), prover `d`
//!      secret-shares (with `Ext2` MACs, `0` leakage to evaluators!) the `2 R_l - 2` evaluations
//!      `h(0..R_l-1)` and `h(R_l..2R_l-1)` of `h(X) = sum_{b < B_l} f_b(X) g_b(X)`.
//!    - Evaluators `(a, b)` implicitly define `h(R_l - 1) := C_l - sum_{r=0}^{R_l-2} h(r)` on shares
//!      (enforcing the sum check without an extra zero-test round!), sample a fresh uniform challenge
//!      `tau_l in E` from `seed(a, b)`, send `tau_l` to `d` (both `a` and `b` send it so equivocation
//!      aborts immediately), and fold `(U, V, C)` to length `B_l = M_l / R_l` with soundness error
//!      `<= (2 R_l - 2) / |E| < 2^-173`.
//! 3. **Symmetric dealer-free CNF-PCG leaf check & leak-free `IdentifiableAbort`**:
//!    - At the leaf (`M = 1`), all active dealer buckets pack their single `Ext3` product (`<= 3 * 9 = 27`
//!      base-ring `ZmExt2` multiplications total!) into ONE dealer-free `mul_map_at_a::<ZmExt2>` call
//!      (pair-seeded CNF-PCG masks unknown to every single custodian + sacrifice + `Ext2` MACs).
//!    - A first `try_flush()` verifies ALL opening, MAC-half, and leaf-mask MACs *before* opening the
//!      final residual `W^* = U^* V^* - C^*` (zero selective-failure or share-tamper leakage).
//!    - Then `(a, b)` open `W^*` (`3` words/plane) and run a second `try_flush()`. If MACs pass and
//!      `W^* != 0`, the ONLY possible culprit is prover/dealer `d` -> [`MpcError::IdentifiableAbort`].
//!    - **Total soundness error** per plane:
//!      `eps <= (1 + sum_l (2 R_l - 2)) / p61^3 + p61^-2 < 2^-121.97 < 2^-121`.

use super::ring::{AwExt2, ZmExt2};
use super::rnsgates::{check_layout, Au2Ext, Fld, FP, FQ};
use super::*;
use crate::net::{dec_words, enc_u64, RoundFrames, Stream, Traffic, WireError};
use crate::par::par_map;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_pow, fp61_reduce128, fp61_sub, P61};
use dark_nonlin::rns_trunc::{m61_add, m61_mul, m61_reduce128, m61_sub, M61};
use dark_nonlin::turboshake::turboshake256;

// =================================================================================================
// Cubic Extension Fields: Ext3P = F_p61[X]/(X^3 + X + 1), Ext3Q = F_m61[X]/(X^3 - 5)
// =================================================================================================

/// Common arithmetic interface for the cubic challenge fields `Ext3(p61)` (`|E| > 2^182.96`) and
/// `Ext3(m61)` (`|E| ~ 2^183`).
pub(super) trait Ext3Field: Copy + Default + PartialEq + Eq + std::fmt::Debug + Send + Sync + 'static {
    type Base: Fld;
    const ZERO: Self;
    const ONE: Self;

    fn from_limbs(c: [u64; 3]) -> Self;
    fn limbs(self) -> [u64; 3];
    fn from_base(c0: u64) -> Self {
        Self::from_limbs([c0, 0, 0])
    }
    fn add(self, rhs: Self) -> Self;
    fn sub(self, rhs: Self) -> Self;
    fn scale_base(self, s: u64) -> Self;
    fn mul(self, rhs: Self) -> Self;
    fn inv(self) -> Option<Self>;
    fn rand(st: &mut Stream) -> Self;
    fn base_inv(x: u64) -> u64;
}

/// Element `c0 + c1*X + c2*X^2` in `GF(p61)[X] / (X^3 + X + 1)` (`|E| = p61^3 > 2^182.96`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext3P(pub [u64; 3]);

impl Ext3Field for Ext3P {
    type Base = FP;
    const ZERO: Self = Self([0, 0, 0]);
    const ONE: Self = Self([1, 0, 0]);

    #[inline(always)]
    fn from_limbs(c: [u64; 3]) -> Self {
        Self(c)
    }

    #[inline(always)]
    fn limbs(self) -> [u64; 3] {
        self.0
    }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            fp61_add(self.0[0], rhs.0[0]),
            fp61_add(self.0[1], rhs.0[1]),
            fp61_add(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self([
            fp61_sub(self.0[0], rhs.0[0]),
            fp61_sub(self.0[1], rhs.0[1]),
            fp61_sub(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    fn scale_base(self, s: u64) -> Self {
        Self([
            fp61_mul(self.0[0], s),
            fp61_mul(self.0[1], s),
            fp61_mul(self.0[2], s),
        ])
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let d0 = (a0 as u128) * (b0 as u128);
        let d1 = (a0 as u128) * (b1 as u128) + (a1 as u128) * (b0 as u128);
        let d2 = (a0 as u128) * (b2 as u128) + (a1 as u128) * (b1 as u128) + (a2 as u128) * (b0 as u128);
        let d3 = (a1 as u128) * (b2 as u128) + (a2 as u128) * (b1 as u128);
        let d4 = (a2 as u128) * (b2 as u128);
        // X^3 = -X - 1, X^4 = -X^2 - X
        let r0 = fp61_sub(fp61_reduce128(d0), fp61_reduce128(d3));
        let r1 = fp61_sub(fp61_reduce128(d1), fp61_reduce128(d3 + d4));
        let r2 = fp61_sub(fp61_reduce128(d2), fp61_reduce128(d4));
        Self([r0, r1, r2])
    }

    fn inv(self) -> Option<Self> {
        let [a0, a1, a2] = self.0;
        if a0 == 0 && a1 == 0 && a2 == 0 {
            return None;
        }
        // Adjugate first column for multiplication matrix in F_p61[X]/(X^3 + X + 1):
        // M_a = [[a0, -a2, -a1], [a1, a0 - a2, -a1 - a2], [a2, a1, a0 - a2]]
        let d = fp61_sub(a0, a2);
        let c0 = fp61_add(fp61_add(fp61_mul(d, d), fp61_mul(a1, a1)), fp61_mul(a1, a2));
        let c1 = fp61_sub(0, fp61_add(fp61_mul(a0, a1), fp61_mul(a2, a2)));
        let c2 = fp61_add(fp61_sub(fp61_mul(a1, a1), fp61_mul(a0, a2)), fp61_mul(a2, a2));
        let det = fp61_sub(
            fp61_sub(fp61_mul(a0, c0), fp61_mul(a2, c1)),
            fp61_mul(a1, c2),
        );
        if det == 0 {
            return None;
        }
        let inv_det = fp61_pow(det, P61 - 2);
        Some(Self([
            fp61_mul(c0, inv_det),
            fp61_mul(c1, inv_det),
            fp61_mul(c2, inv_det),
        ]))
    }

    #[inline]
    fn rand(st: &mut Stream) -> Self {
        Self([st.fp(), st.fp(), st.fp()])
    }

    #[inline]
    fn base_inv(x: u64) -> u64 {
        debug_assert_ne!(x, 0);
        fp61_pow(x, P61 - 2)
    }
}

/// Element `c0 + c1*X + c2*X^2` in `GF(m61)[X] / (X^3 - 5)` (`|E| = m61^3 ~ 2^183`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext3Q(pub [u64; 3]);

impl Ext3Field for Ext3Q {
    type Base = FQ;
    const ZERO: Self = Self([0, 0, 0]);
    const ONE: Self = Self([1, 0, 0]);

    #[inline(always)]
    fn from_limbs(c: [u64; 3]) -> Self {
        Self(c)
    }

    #[inline(always)]
    fn limbs(self) -> [u64; 3] {
        self.0
    }

    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            m61_add(self.0[0], rhs.0[0]),
            m61_add(self.0[1], rhs.0[1]),
            m61_add(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self([
            m61_sub(self.0[0], rhs.0[0]),
            m61_sub(self.0[1], rhs.0[1]),
            m61_sub(self.0[2], rhs.0[2]),
        ])
    }

    #[inline(always)]
    fn scale_base(self, s: u64) -> Self {
        Self([
            m61_mul(self.0[0], s),
            m61_mul(self.0[1], s),
            m61_mul(self.0[2], s),
        ])
    }

    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let d0 = (a0 as u128) * (b0 as u128);
        let d1 = (a0 as u128) * (b1 as u128) + (a1 as u128) * (b0 as u128);
        let d2 = (a0 as u128) * (b2 as u128) + (a1 as u128) * (b1 as u128) + (a2 as u128) * (b0 as u128);
        let d3 = (a1 as u128) * (b2 as u128) + (a2 as u128) * (b1 as u128);
        let d4 = (a2 as u128) * (b2 as u128);
        // X^3 = 5, X^4 = 5*X
        let r0 = m61_reduce128(d0 + 5 * d3);
        let r1 = m61_reduce128(d1 + 5 * d4);
        let r2 = m61_reduce128(d2);
        Self([r0, r1, r2])
    }

    fn inv(self) -> Option<Self> {
        let [a0, a1, a2] = self.0;
        if a0 == 0 && a1 == 0 && a2 == 0 {
            return None;
        }
        // Adjugate first column for multiplication matrix in F_m61[X]/(X^3 - 5):
        let c0 = m61_sub(m61_mul(a0, a0), m61_mul(5, m61_mul(a1, a2)));
        let c1 = m61_sub(m61_mul(5, m61_mul(a2, a2)), m61_mul(a0, a1));
        let c2 = m61_sub(m61_mul(a1, a1), m61_mul(a0, a2));
        let det = m61_add(
            m61_mul(a0, c0),
            m61_mul(5, m61_add(m61_mul(a1, c2), m61_mul(a2, c1))),
        );
        if det == 0 {
            return None;
        }
        let inv_det = super::ring::ext2::m61_pow(det, M61 - 2);
        Some(Self([
            m61_mul(c0, inv_det),
            m61_mul(c1, inv_det),
            m61_mul(c2, inv_det),
        ]))
    }

    #[inline]
    fn rand(st: &mut Stream) -> Self {
        Self([
            m61_reduce128(st.u128()),
            m61_reduce128(st.u128()),
            m61_reduce128(st.u128()),
        ])
    }

    #[inline]
    fn base_inv(x: u64) -> u64 {
        debug_assert_ne!(x, 0);
        super::ring::ext2::m61_pow(x, M61 - 2)
    }
}

// =================================================================================================
// Barycentric Lagrange Interpolation on {0, 1, ..., n - 1}
// =================================================================================================

/// Precomputed base-field barycentric weights `w_i = prod_{j != i} (i - j)^-1` on `{0..n}`.
fn barycentric_weights<E: Ext3Field>(n: usize) -> Vec<u64> {
    if n == 0 {
        return Vec::new();
    }
    let mut fact = vec![1u64; n];
    for i in 1..n {
        fact[i] = E::Base::mul(fact[i - 1], i as u64);
    }
    let mut inv_fact = vec![1u64; n];
    inv_fact[n - 1] = E::base_inv(fact[n - 1]);
    for i in (1..n).rev() {
        inv_fact[i - 1] = E::Base::mul(inv_fact[i], i as u64);
    }
    (0..n)
        .map(|i| {
            let mag = E::Base::mul(inv_fact[i], inv_fact[n - 1 - i]);
            if (n - 1 - i) % 2 == 1 {
                E::Base::sub(0, mag)
            } else {
                mag
            }
        })
        .collect()
}

/// Lagrange basis matrix `W[k - r][i] = L^{(r)}_i(k) in Base` for `k in r..2*r-1` and `i in 0..r`.
fn extrap_matrix<E: Ext3Field>(r: usize) -> Vec<Vec<u64>> {
    if r <= 1 {
        return Vec::new();
    }
    let w = barycentric_weights::<E>(r);
    let mut out = Vec::with_capacity(r - 1);
    for k in r..(2 * r - 1) {
        let mut ell = 1u64;
        for s in 0..r {
            ell = E::Base::mul(ell, (k - s) as u64);
        }
        let mut row = Vec::with_capacity(r);
        for i in 0..r {
            let denom_inv = E::base_inv((k - i) as u64);
            row.push(E::Base::mul(E::Base::mul(ell, w[i]), denom_inv));
        }
        out.push(row);
    }
    out
}

/// Lagrange basis vector `[L^{(n)}_0(tau), ..., L^{(n)}_{n-1}(tau)]` in `E` via Montgomery batch inversion.
fn lagrange_at<E: Ext3Field>(n: usize, tau: E) -> Vec<E> {
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![E::ONE];
    }
    let limbs = tau.limbs();
    if limbs[1] == 0 && limbs[2] == 0 && (limbs[0] as usize) < n {
        let mut out = vec![E::ZERO; n];
        out[limbs[0] as usize] = E::ONE;
        return out;
    }
    let w = barycentric_weights::<E>(n);
    let diffs: Vec<E> = (0..n).map(|i| tau.sub(E::from_base(i as u64))).collect();
    let mut pref = Vec::with_capacity(n);
    let mut acc = E::ONE;
    for &d in &diffs {
        acc = acc.mul(d);
        pref.push(acc);
    }
    let ell = acc;
    let mut inv_acc = ell.inv().expect("tau not in domain");
    let mut inv_diffs = vec![E::ZERO; n];
    for i in (1..n).rev() {
        inv_diffs[i] = inv_acc.mul(pref[i - 1]);
        inv_acc = inv_acc.mul(diffs[i]);
    }
    inv_diffs[0] = inv_acc;
    (0..n)
        .map(|i| ell.mul(inv_diffs[i]).scale_base(w[i]))
        .collect()
}

// =================================================================================================
// Authenticated Ext3 Wire Sharing (`Ext3` values with component-wise `Ext2` MACs)
// =================================================================================================

/// Single authenticated element of `E` (`v`, real MAC `m0`, imag MAC `m1` each in `E`).
#[derive(Clone, Copy, Debug, Default)]
pub(super) struct AuthExt3<E: Ext3Field> {
    pub v: E,
    pub m0: E,
    pub m1: E,
}

impl<E: Ext3Field> AuthExt3<E> {
    #[inline(always)]
    pub fn zero() -> Self {
        Self { v: E::ZERO, m0: E::ZERO, m1: E::ZERO }
    }

    #[inline(always)]
    pub fn from_base_share(v: u64, m0: u64, m1: u64) -> Self {
        Self { v: E::from_base(v), m0: E::from_base(m0), m1: E::from_base(m1) }
    }

    #[inline(always)]
    pub fn add(self, rhs: Self) -> Self {
        Self { v: self.v.add(rhs.v), m0: self.m0.add(rhs.m0), m1: self.m1.add(rhs.m1) }
    }

    #[inline(always)]
    pub fn sub(self, rhs: Self) -> Self {
        Self { v: self.v.sub(rhs.v), m0: self.m0.sub(rhs.m0), m1: self.m1.sub(rhs.m1) }
    }

    #[inline(always)]
    pub fn mul_pub(self, s: E) -> Self {
        Self { v: self.v.mul(s), m0: self.m0.mul(s), m1: self.m1.mul(s) }
    }

    #[inline(always)]
    pub fn scale_base(self, s: u64) -> Self {
        Self { v: self.v.scale_base(s), m0: self.m0.scale_base(s), m1: self.m1.scale_base(s) }
    }
}

/// Constant-round branching schedule `[R_1, ..., R_L]` (`L <= 3` for any `M <= 2^30`).
pub(crate) fn fliop_folding_schedule(m: usize) -> Vec<usize> {
    if m <= 1 {
        return Vec::new();
    }
    if m <= 16 {
        return vec![m];
    }
    if m <= 256 {
        let r1 = (m as f64).sqrt().ceil() as usize;
        let r2 = m.div_ceil(r1);
        return if r2 <= 1 { vec![r1] } else { vec![r1, r2] };
    }
    // Strictly 3 constant rounds: smaller R1 keeps Level-1 O(R1 * M) prover work fast in L1 cache.
    let r1 = (((m as f64).cbrt() * 0.5).ceil() as usize).clamp(8, 64);
    let rem = m.div_ceil(r1);
    let r2 = (rem as f64).sqrt().ceil() as usize;
    let r3 = rem.div_ceil(r2);
    let mut sched = vec![r1];
    if r2 > 1 {
        sched.push(r2);
    }
    if r3 > 1 {
        sched.push(r3);
    }
    sched
}

/// Exact upper bound on `log2(soundness_error)` of one FLIOP verification of `m` quadratic relations
/// over `Ext3(p61) x Ext3(m61)` with `Ext2(p61) x Ext2(m61)` MACs.
pub fn fliop_soundness_error_log2(m: usize) -> f64 {
    let sched = fliop_folding_schedule(m);
    let deg_sum: usize = sched.iter().map(|&r| 2 * r - 2).sum();
    let e_p = (P61 as f64).powi(3);
    let p_sq = (P61 as f64).powi(2);
    // Batching error (1 / |E|) + folding Schwartz-Zippel (sum (2R_l - 2) / |E|) + Ext2 MAC forgery (1 / p61^2).
    let eps = (1.0 + deg_sum as f64) / e_p + 1.0 / p_sq;
    eps.log2()
}

// =================================================================================================
// Spline `Ext3` Challenge & Key Linear Forms (1 Ext3 view replacing 4 redundant base-field views)
// =================================================================================================

/// Expand a 16-byte ephemeral per-call challenge seed into a 32-byte `Stream` key.
fn expand_ch_seed(ch_seed: &[u8; 16]) -> [u8; 32] {
    let mut out = [0u8; 32];
    let mut inp = [0u8; 32];
    inp[..16].copy_from_slice(b"rs2e/fliop/ch/v1");
    inp[16..].copy_from_slice(ch_seed);
    turboshake256(&inp, 0x1F, &mut out);
    out
}

/// `Ext3` challenges for one spline call (replaces the 4 base-field `extension_views` with a single
/// `Ext3` view achieving `< 2^-181` one-hot / support sketch soundness).
pub(super) struct ChalExt3<E: Ext3Field> {
    pub pw: Vec<E>,
    pub pw2: Vec<E>,
    pub xp0: Vec<u64>,
    pub xp1: Vec<u64>,
    pub lam: [E; 3],
}

impl<E: Ext3Field> ChalExt3<E> {
    pub fn from_seed(ch_seed: &[u8; 16], call: u64, kb_dpf: usize, l: usize) -> Self {
        let key = expand_ch_seed(ch_seed);
        let tag = if E::Base::TAG == "p" { "rs2e/fliop/chal/p" } else { "rs2e/fliop/chal/q" };
        let mut st = Stream::new(&key, tag, call);
        let pw: Vec<E> = (0..kb_dpf).map(|_| E::rand(&mut st)).collect();
        let pw2: Vec<E> = pw.iter().map(|&x| x.mul(x)).collect();
        let xp0 = E::Base::rands(&mut st, l * kb_dpf);
        let xp1 = E::Base::rands(&mut st, l * kb_dpf);
        let lam = [E::ZERO, E::rand(&mut st), E::rand(&mut st)];
        Self { pw, pw2, xp0, xp1, lam }
    }
}

/// Base-field (`Au2Ext`) + `Ext3` (`AuthExt3`) outputs of one gate's `Vdpf2` evaluation in one plane.
pub(super) struct KeyFormsExt3<E: Ext3Field> {
    /// Base-field forms: `[y, x_mac0, x_mac1, c0, ii, c1, c2, u0_zero, g_flag]`.
    pub base: [(u64, u64, u64); 9],
    /// `Ext3` forms: `[a0, b0, cl, al]`.
    pub ext: [AuthExt3<E>; 4],
}

fn binom_i(n: usize, k: usize) -> i128 {
    (0..k).fold(1i128, |acc, i| acc * (n - i) as i128 / (i as i128 + 1))
}

#[inline]
fn dot_base<F: Fld>(a: &[u64], b: &[u64]) -> u64 {
    if F::TAG == "p" {
        dark_nonlin::field61::fp61_dot_lazy(a, b)
    } else {
        let mut acc = 0u64;
        for (ca, cb) in a.chunks(32).zip(b.chunks(32)) {
            let mut s = 0u128;
            for (&x, &y) in ca.iter().zip(cb) {
                s += (x as u128) * (y as u128);
            }
            acc = FQ::add(acc, m61_reduce128(s));
        }
        acc
    }
}

#[inline]
fn dot_rot_base<F: Fld>(v: &[u64], tab: &[u64], rot: usize) -> u64 {
    if F::TAG == "p" {
        return dark_nonlin::field61::fp61_dot_rot(v, tab, rot);
    }
    let k = tab.len();
    let rot = rot % k;
    let (head, tail) = tab.split_at(rot);
    let (lo, hi) = v.split_at(k - rot);
    FQ::add(dot_base::<FQ>(lo, tail), dot_base::<FQ>(hi, head))
}

#[inline]
fn dot_ext3<E: Ext3Field>(u: &[u64], w: &[E]) -> E {
    let mut acc = [0u64; 3];
    for (cu, cw) in u.chunks(32).zip(w.chunks(32)) {
        let mut s = [0u128; 3];
        for (&ui, &wi) in cu.iter().zip(cw) {
            let u128_v = ui as u128;
            let wl = wi.limbs();
            s[0] += u128_v * (wl[0] as u128);
            s[1] += u128_v * (wl[1] as u128);
            s[2] += u128_v * (wl[2] as u128);
        }
        for l in 0..3 {
            let red = if E::Base::TAG == "p" { fp61_reduce128(s[l]) } else { m61_reduce128(s[l]) };
            acc[l] = E::Base::add(acc[l], red);
        }
    }
    E::from_limbs(acc)
}

/// Evaluate all 9 base-field and 4 `Ext3` linear forms for one spline gate in one plane (`1` `Ext3` pass).
#[allow(clippy::too_many_arguments)]
pub(super) fn key_forms_ext3<E: Ext3Field>(
    full: &[u64],
    kb_dpf: usize,
    kb: usize,
    l: usize,
    coef: &[Vec<u64>],
    top: usize,
    hl: u64,
    ch: &ChalExt3<E>,
    kd0: u64,
    kd1: u64,
    flag_cut: usize,
) -> KeyFormsExt3<E> {
    let g_lo = (kb_dpf - kb) / 2;
    let hp: Vec<u64> = (0..l).map(|e| E::Base::pow(hl, e)).collect();
    let idx: Vec<u64> = (0..kb_dpf as u64).collect();
    let mut base = [(0u64, 0u64, 0u64); 9];
    let mut ext = [AuthExt3::<E>::zero(); 4];
    for half in 0..3 {
        let comp = |m: usize| &full[(half * l + m) * kb_dpf..(half * l + m + 1) * kb_dpf];
        let mut y = 0u64;
        for m in 0..l {
            for j in m..l {
                let cf = E::Base::mul(E::Base::from_i128(binom_i(j, m)), hp[j - m]);
                let cf = if m % 2 == 1 { E::Base::sub(0, cf) } else { cf };
                y = E::Base::add(y, E::Base::mul(cf, dot_rot_base::<E::Base>(comp(m), &coef[j], top)));
            }
        }
        let (mut x0, mut x1) = (0u64, 0u64);
        for m in 0..l {
            x0 = E::Base::add(x0, dot_base::<E::Base>(comp(m), &ch.xp0[m * kb_dpf..(m + 1) * kb_dpf]));
            x1 = E::Base::add(x1, dot_base::<E::Base>(comp(m), &ch.xp1[m * kb_dpf..(m + 1) * kb_dpf]));
        }
        let u0 = comp(0);
        let sum = |v: &[u64]| v.iter().fold(0u64, |s, &e| E::Base::add(s, e));
        let a0 = dot_ext3(u0, &ch.pw);
        let b0 = dot_ext3(u0, &ch.pw2);
        let mut cm = [0u64; 3];
        let mut cl = E::ZERO;
        let mut al = E::ZERO;
        for m in 1..l {
            cm[m] = sum(comp(m));
            cl = cl.add(ch.lam[m].scale_base(cm[m]));
            al = al.add(ch.lam[m].mul(dot_ext3(comp(m), &ch.pw)));
        }
        let u0_zero = u0[0];
        let mut g_flag = 0u64;
        for bp in g_lo..(g_lo + flag_cut).min(kb_dpf) {
            g_flag = E::Base::add(g_flag, u0[(bp + kb_dpf - top) % kb_dpf]);
        }
        let bvals = [y, x0, x1, sum(u0), dot_base::<E::Base>(u0, &idx), cm[1], cm[2], u0_zero, g_flag];
        let evals = [a0, b0, cl, al];
        for k in 0..9 {
            match half {
                0 => base[k].0 = bvals[k],
                1 => base[k].1 = bvals[k],
                _ => base[k].2 = bvals[k],
            }
        }
        for k in 0..4 {
            match half {
                0 => ext[k].v = evals[k],
                1 => ext[k].m0 = evals[k],
                _ => ext[k].m1 = evals[k],
            }
        }
    }
    for o in base.iter_mut() {
        o.1 = E::Base::add(o.1, E::Base::mul(kd0, o.0));
        o.2 = E::Base::add(o.2, E::Base::mul(kd1, o.0));
    }
    for o in ext.iter_mut() {
        o.m0 = o.m0.add(o.v.scale_base(kd0));
        o.m1 = o.m1.add(o.v.scale_base(kd1));
    }
    KeyFormsExt3 { base, ext }
}

// =================================================================================================
// FlIopBatchAccumulator: Deferred Layer / Token-Pass Degree-2 FLIOP Over ZmExt2
// =================================================================================================

/// Compact witness stored at the spline dealer `d` for one spline call until FLIOP verification.
#[derive(Clone, Debug)]
pub(super) struct SplineDealerWitness {
    pub call: u64,
    pub kb_dpf: usize,
    pub l: usize,
    pub alpha_p: Vec<usize>,
    pub alpha_q: Vec<usize>,
    pub rlow_p: Vec<u64>,
    pub rlow_q: Vec<u64>,
}

/// Evaluators' stored `Ext3` key forms for one spline call until FLIOP verification.
#[derive(Clone, Debug)]
pub(super) struct SplineEvalForms {
    pub ch_seed: [u8; 16],
    pub l: usize,
    pub a0_p: Vec<AuthExt3<Ext3P>>,
    pub b0_p: Vec<AuthExt3<Ext3P>>,
    pub cl_p: Vec<AuthExt3<Ext3P>>,
    pub al_p: Vec<AuthExt3<Ext3P>>,
    pub a0_q: Vec<AuthExt3<Ext3Q>>,
    pub b0_q: Vec<AuthExt3<Ext3Q>>,
    pub cl_q: Vec<AuthExt3<Ext3Q>>,
    pub al_q: Vec<AuthExt3<Ext3Q>>,
}

/// One deferred MAC-half pair opening `(w, mac_checked)` for dealer `d`'s evaluators.
#[derive(Clone, Debug)]
pub(super) struct DeferredMacHalfOpen {
    pub w: Au2Ext,
    pub mac_checked: bool,
}

/// Batched inner-product constraints `coef * sum_{s < stride} x[b*stride + s] * y[b*stride + s] + lin[b] = 0`.
#[derive(Default, Clone, Debug)]
struct DotProductBatch {
    pub stride: usize,
    pub coef: i64,
    pub x_share: Au2Ext,
    pub y_share: Au2Ext,
    pub lin_share: Au2Ext,
    pub x_clear_p: Vec<u64>,
    pub y_clear_p: Vec<u64>,
    pub x_clear_q: Vec<u64>,
    pub y_clear_q: Vec<u64>,
}

/// Per-dealer bucket of accumulated degree-2 quadratic + linear constraints over `ZmExt2`.
#[derive(Default, Clone, Debug)]
struct DealerBucket {
    /// Base-field quadratic relations `coef_j * x_j * y_j + lin_j = 0`:
    /// At evaluators `(a, b)`, `x` and `y` hold 2-of-2 authenticated `Au2Ext` shares (`0` at `d`),
    /// and `lin` holds 3-way authenticated `Au2Ext` shares (including `d`'s share if any).
    /// At dealer `d`, `x_clear_p/q` and `y_clear_p/q` hold the plaintext operands.
    x_share: Au2Ext,
    y_share: Au2Ext,
    lin_share: Au2Ext,
    coef: Vec<i64>,
    x_clear_p: Vec<u64>,
    y_clear_p: Vec<u64>,
    x_clear_q: Vec<u64>,
    y_clear_q: Vec<u64>,
    /// Batched inner-product relations `coef * <x_b, y_b> + lin_b = 0` (`0` intermediate product shares dealt).
    dot_batches: Vec<DotProductBatch>,
    /// Native `Ext3P x Ext3Q` (`Ext3Q == Ext3M61`) quadratic relations `u_i * v_i + lin_i = 0` (`3` limbs/elem),
    /// used by `VeriFSS` 3-moment checks (`R^pos, R^sup`).
    ext3_u_share: Au2Ext,
    ext3_v_share: Au2Ext,
    ext3_lin_share: Au2Ext,
    ext3_u_clear_p: Vec<[u64; 3]>,
    ext3_v_clear_p: Vec<[u64; 3]>,
    ext3_u_clear_q: Vec<[u64; 3]>,
    ext3_v_clear_q: Vec<[u64; 3]>,
    /// Pure linear zero checks `z_k = 0` (3-way `Au2Ext` shares; `0` quadratic cost).
    pure_lin: Au2Ext,
    /// Native `Ext3P x Ext3Q` linear zero checks `z_k = 0` (`3` limbs/elem; `0` quadratic cost).
    ext3_pure_lin: Au2Ext,
    /// Deferred `Ext3` spline key-form quadratic checks (`A_0^2 - B_0 = 0`, `C_lambda * A_0 - A_lambda = 0`).
    spline_dealer: Vec<SplineDealerWitness>,
    spline_eval: Vec<SplineEvalForms>,
    /// Deferred MAC-half check openings (`2` scalars per spline call).
    mac_half_opens: Vec<DeferredMacHalfOpen>,
}

impl DealerBucket {
    fn is_empty(&self) -> bool {
        self.coef.is_empty()
            && self.dot_batches.is_empty()
            && self.ext3_u_share.len() == 0
            && self.pure_lin.len() == 0
            && self.ext3_pure_lin.len() == 0
            && self.spline_dealer.is_empty()
            && self.spline_eval.is_empty()
            && self.mac_half_opens.is_empty()
    }

    fn num_spline_quads(&self) -> usize {
        if !self.spline_eval.is_empty() {
            self.spline_eval
                .iter()
                .map(|s| s.a0_p.len() * (1 + usize::from(s.l > 1)))
                .sum()
        } else {
            self.spline_dealer
                .iter()
                .map(|s| s.alpha_p.len() * (1 + usize::from(s.l > 1)))
                .sum()
        }
    }

    fn num_quad_terms(&self) -> usize {
        let dot_terms: usize = self.dot_batches.iter().map(|b| b.x_share.len()).sum();
        let ext3_terms: usize = self.ext3_u_share.len() / 3;
        self.coef.len() + self.num_spline_quads() + dot_terms + ext3_terms
    }

    fn num_quad_equations(&self) -> usize {
        let dot_eqs: usize = self.dot_batches.iter().map(|b| b.lin_share.len()).sum();
        let ext3_eqs: usize = self.ext3_u_share.len() / 3;
        self.coef.len() + self.num_spline_quads() + dot_eqs + ext3_eqs
    }

    fn num_linear_terms(&self) -> usize {
        self.pure_lin.len() + (self.ext3_pure_lin.len() / 3)
    }
}

/// Summary statistics returned by [`FlIopBatchAccumulator::verify`].
#[derive(Clone, Debug, Default)]
pub struct FlIopVerifyStats {
    /// Total degree-2 quadratic relations verified across all dealer buckets.
    pub quadratic_checks: usize,
    /// Total pure-linear zero checks folded into the check at zero marginal bandwidth.
    pub linear_checks: usize,
    /// Number of spline calls covered by this FLIOP batch.
    pub spline_calls: usize,
    /// Maximum folding depth (`<= 3` constant rounds).
    pub folding_rounds: usize,
    /// Exact upper bound on `log2(soundness_error)` (`< -121.0`).
    pub soundness_error_log2: f64,
    /// Online bytes sent by this custodian during [`FlIopBatchAccumulator::verify`].
    pub verify_online_bytes: u64,
    /// Offline bytes sent by this custodian during [`FlIopBatchAccumulator::verify`].
    pub verify_offline_bytes: u64,
    /// Online rounds taken by [`FlIopBatchAccumulator::verify`].
    pub verify_online_rounds: u64,
}

/// Batched constant-round degree-2 FLIOP accumulator over `ZmExt2` (`Ext2(p61) x Ext2(m61)` MACs,
/// `Ext3(p61) x Ext3(m61)` folding field, `< 2^-121` soundness error).
///
/// Accumulates bit checks `u_i * (1 - u_i) = 0`, square checks `x_i^2 + l_i = 0`, general product
/// relations `u_i * v_i + l_i = 0`, spline one-hot/support/payload checks, and pure linear zero checks
/// across an entire layer or full token pass, then verifies everything in one constant-round compressed
/// check instead of inline per-gate square openings.
#[derive(Default, Clone, Debug)]
pub struct FlIopBatchAccumulator {
    buckets: [DealerBucket; 3],
    spline_calls: usize,
}

impl FlIopBatchAccumulator {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn is_empty(&self) -> bool {
        self.buckets.iter().all(DealerBucket::is_empty)
    }

    /// Total accumulated quadratic relations across all 3 dealer buckets.
    pub fn quadratic_count(&self) -> usize {
        self.buckets.iter().map(DealerBucket::num_quad_terms).sum()
    }

    /// Total accumulated pure-linear zero relations across all 3 dealer buckets.
    pub fn linear_count(&self) -> usize {
        self.buckets.iter().map(DealerBucket::num_linear_terms).sum()
    }

    /// Push bit checks `u_i * (u_i - 1) = 0` (`u_i * (1 - u_i) = 0`) for values dealt by `dealer`.
    /// Evaluators `(a, b)` pass their 2-of-2 `Au2Ext` shares; `dealer` passes `Au2Ext::zeros(n)`
    /// together with its plaintext `(clear_p, clear_q)` slices.
    pub fn push_bit_checks(
        &mut self,
        dealer: usize,
        me: usize,
        bits: &Au2Ext,
        clear_p: Option<&[u64]>,
        clear_q: Option<&[u64]>,
    ) {
        let neg_bits = scale_int_ext_local(bits, -1);
        self.push_product_checks(dealer, me, bits, bits, &neg_bits, 1, clear_p, clear_p, clear_q, clear_q);
    }

    /// Push square checks `coef * x_i^2 + lin_i = 0` for values whose quadratic operand `x` is
    /// known to `dealer` and 2-of-2 shared between `(a, b)`.
    #[allow(clippy::too_many_arguments)]
    pub fn push_square_checks(
        &mut self,
        dealer: usize,
        me: usize,
        x: &Au2Ext,
        lin: &Au2Ext,
        coef: i64,
        clear_p: Option<&[u64]>,
        clear_q: Option<&[u64]>,
    ) {
        self.push_product_checks(dealer, me, x, x, lin, coef, clear_p, clear_p, clear_q, clear_q);
    }

    /// Push general degree-2 product relations `coef * x_i * y_i + lin_i = 0` under `dealer`'s bucket.
    #[allow(clippy::too_many_arguments)]
    pub fn push_product_checks(
        &mut self,
        dealer: usize,
        me: usize,
        x: &Au2Ext,
        y: &Au2Ext,
        lin: &Au2Ext,
        coef: i64,
        x_clear_p: Option<&[u64]>,
        y_clear_p: Option<&[u64]>,
        x_clear_q: Option<&[u64]>,
        y_clear_q: Option<&[u64]>,
    ) {
        let n = x.len();
        assert_eq!(y.len(), n);
        assert_eq!(lin.len(), n);
        if n == 0 {
            return;
        }
        let bk = &mut self.buckets[dealer];
        extend_au2_ext(&mut bk.x_share, x);
        extend_au2_ext(&mut bk.y_share, y);
        extend_au2_ext(&mut bk.lin_share, lin);
        bk.coef.extend(std::iter::repeat_n(coef, n));
        if me == dealer {
            let xp = x_clear_p.expect("FLIOP prover/dealer requires plaintext x_p");
            let yp = y_clear_p.expect("FLIOP prover/dealer requires plaintext y_p");
            let xq = x_clear_q.expect("FLIOP prover/dealer requires plaintext x_q");
            let yq = y_clear_q.expect("FLIOP prover/dealer requires plaintext y_q");
            assert_eq!(xp.len(), n);
            assert_eq!(yp.len(), n);
            assert_eq!(xq.len(), n);
            assert_eq!(yq.len(), n);
            bk.x_clear_p.extend_from_slice(xp);
            bk.y_clear_p.extend_from_slice(yp);
            bk.x_clear_q.extend_from_slice(xq);
            bk.y_clear_q.extend_from_slice(yq);
        }
    }

    /// Push pure linear zero checks `z_k = 0` (folded into the FLIOP target at zero wire cost).
    pub fn push_linear_zeros(&mut self, dealer: usize, z: &Au2Ext) {
        if z.len() == 0 {
            return;
        }
        extend_au2_ext(&mut self.buckets[dealer].pure_lin, z);
    }

    /// Push `batch` inner-product equations of uniform `stride`:
    /// `coef * sum_{s = 0..stride} x[b*stride + s] * y[b*stride + s] + lin[b] = 0` for `b in 0..batch`,
    /// folded directly into `dealer`'s FLIOP inner product with `0` intermediate dealt product shares.
    #[allow(clippy::too_many_arguments)]
    pub fn push_dot_product_checks(
        &mut self,
        dealer: usize,
        me: usize,
        stride: usize,
        x: &Au2Ext,
        y: &Au2Ext,
        lin: &Au2Ext,
        coef: i64,
        x_clear_p: Option<&[u64]>,
        y_clear_p: Option<&[u64]>,
        x_clear_q: Option<&[u64]>,
        y_clear_q: Option<&[u64]>,
    ) {
        let batch = lin.len();
        if batch == 0 {
            assert_eq!(x.len(), 0);
            assert_eq!(y.len(), 0);
            return;
        }
        if stride == 0 {
            assert_eq!(x.len(), 0);
            assert_eq!(y.len(), 0);
            if me == dealer {
                assert_eq!(
                    x_clear_p.expect("FLIOP prover/dealer requires plaintext x_p").len(),
                    0
                );
                assert_eq!(
                    y_clear_p.expect("FLIOP prover/dealer requires plaintext y_p").len(),
                    0
                );
                assert_eq!(
                    x_clear_q.expect("FLIOP prover/dealer requires plaintext x_q").len(),
                    0
                );
                assert_eq!(
                    y_clear_q.expect("FLIOP prover/dealer requires plaintext y_q").len(),
                    0
                );
            }
            self.push_linear_zeros(dealer, lin);
            return;
        }
        let total = batch * stride;
        assert_eq!(x.len(), total);
        assert_eq!(y.len(), total);
        let (xcp, ycp, xcq, ycq) = if me == dealer {
            let xp = x_clear_p.expect("FLIOP prover/dealer requires plaintext x_p");
            let yp = y_clear_p.expect("FLIOP prover/dealer requires plaintext y_p");
            let xq = x_clear_q.expect("FLIOP prover/dealer requires plaintext x_q");
            let yq = y_clear_q.expect("FLIOP prover/dealer requires plaintext y_q");
            assert_eq!(xp.len(), total);
            assert_eq!(yp.len(), total);
            assert_eq!(xq.len(), total);
            assert_eq!(yq.len(), total);
            (xp.to_vec(), yp.to_vec(), xq.to_vec(), yq.to_vec())
        } else {
            (Vec::new(), Vec::new(), Vec::new(), Vec::new())
        };
        self.buckets[dealer].dot_batches.push(DotProductBatch {
            stride,
            coef,
            x_share: x.clone(),
            y_share: y.clone(),
            lin_share: lin.clone(),
            x_clear_p: xcp,
            y_clear_p: ycp,
            x_clear_q: xcq,
            y_clear_q: ycq,
        });
    }

    /// Push `n` native `Ext3P x Ext3Q` (`Ext3Q == Ext3M61 = GF(M61)[X]/(X^3 - 5)`) degree-2 relations
    /// `u_i * v_i + lin_i = 0`, where each `Ext3` share is encoded as `3` consecutive `Au2Ext` limbs.
    #[allow(clippy::too_many_arguments)]
    pub fn push_ext3_product_checks(
        &mut self,
        dealer: usize,
        me: usize,
        u_limbs: &Au2Ext,
        v_limbs: &Au2Ext,
        lin_limbs: &Au2Ext,
        u_clear_p: Option<&[[u64; 3]]>,
        v_clear_p: Option<&[[u64; 3]]>,
        u_clear_q: Option<&[[u64; 3]]>,
        v_clear_q: Option<&[[u64; 3]]>,
    ) {
        let len3 = u_limbs.len();
        assert_eq!(len3 % 3, 0);
        assert_eq!(v_limbs.len(), len3);
        assert_eq!(lin_limbs.len(), len3);
        let n = len3 / 3;
        if n == 0 {
            return;
        }
        let bk = &mut self.buckets[dealer];
        extend_au2_ext(&mut bk.ext3_u_share, u_limbs);
        extend_au2_ext(&mut bk.ext3_v_share, v_limbs);
        extend_au2_ext(&mut bk.ext3_lin_share, lin_limbs);
        if me == dealer {
            let up = u_clear_p.expect("FLIOP prover/dealer requires Ext3 u_clear_p");
            let vp = v_clear_p.expect("FLIOP prover/dealer requires Ext3 v_clear_p");
            let uq = u_clear_q.expect("FLIOP prover/dealer requires Ext3 u_clear_q");
            let vq = v_clear_q.expect("FLIOP prover/dealer requires Ext3 v_clear_q");
            assert_eq!(up.len(), n);
            assert_eq!(vp.len(), n);
            assert_eq!(uq.len(), n);
            assert_eq!(vq.len(), n);
            bk.ext3_u_clear_p.extend_from_slice(up);
            bk.ext3_v_clear_p.extend_from_slice(vp);
            bk.ext3_u_clear_q.extend_from_slice(uq);
            bk.ext3_v_clear_q.extend_from_slice(vq);
        }
    }

    /// Push `n` native `Ext3P x Ext3Q` linear zero checks `z_i = 0` (`3` `Au2Ext` limbs per `Ext3`).
    pub fn push_ext3_linear_zeros(&mut self, dealer: usize, z_limbs: &Au2Ext) {
        assert_eq!(z_limbs.len() % 3, 0);
        if z_limbs.len() == 0 {
            return;
        }
        extend_au2_ext(&mut self.buckets[dealer].ext3_pure_lin, z_limbs);
    }

    /// Push a deferred MAC-half check opening for `dealer`'s evaluators `(a, b)`, verified in Stage 1
    /// before any FLIOP residual opening.
    pub fn push_deferred_mac_half_check(&mut self, dealer: usize, w: Au2Ext) {
        self.push_mac_half_open(dealer, w, true);
    }

    pub(super) fn push_mac_half_open(&mut self, dealer: usize, w: Au2Ext, mac_checked: bool) {
        self.buckets[dealer].mac_half_opens.push(DeferredMacHalfOpen { w, mac_checked });
    }

    pub(super) fn push_spline_dealer_witness(&mut self, dealer: usize, w: SplineDealerWitness) {
        self.buckets[dealer].spline_dealer.push(w);
        self.spline_calls += 1;
    }

    pub(super) fn push_spline_eval_forms(&mut self, dealer: usize, f: SplineEvalForms) {
        self.buckets[dealer].spline_eval.push(f);
        self.spline_calls += 1;
    }

    /// Verify all accumulated degree-2 quadratic, spline one-hot/support/payload, linear-zero, and
    /// MAC-half relations across all 3 dealer buckets in ONE constant-round compressed FLIOP check
    /// (`< 2^-121` soundness error), draining the accumulator on completion.
    ///
    /// Returns [`MpcError::IdentifiableAbort`] pinpointing the cheating dealer on any carry-bit,
    /// one-hot, payload, point, or FLIOP polynomial deviation, and [`MpcError::MacCheckFailed`]
    /// on any share tampering or MAC forgery.
    pub fn verify(&mut self, party: &mut Party) -> Result<FlIopVerifyStats, MpcError> {
        let me = party.id;
        let spline_calls = self.spline_calls;
        let buckets = std::mem::take(&mut self.buckets);
        self.spline_calls = 0;

        let active: Vec<usize> = (0..3).filter(|&d| !buckets[d].is_empty()).collect();
        if active.is_empty() {
            return Ok(FlIopVerifyStats {
                soundness_error_log2: fliop_soundness_error_log2(0),
                ..Default::default()
            });
        }

        let online_before = party.net.stats.values().map(|s| s.online_sent).sum::<u64>();
        let offline_before = party.net.stats.values().map(|s| s.offline_sent).sum::<u64>();
        let rounds_before = party.net.stats.values().map(|s| s.rounds).sum::<u64>();

        let total_quads: usize = active.iter().map(|&d| buckets[d].num_quad_terms()).sum();
        let total_lins: usize = active.iter().map(|&d| buckets[d].num_linear_terms()).sum();

        // Allocate synchronized call indices per active bucket.
        let mut bucket_calls = [0u64; 3];
        for &d in &active {
            bucket_calls[d] = party.next_call();
        }

        // ---- Round 1 (Online): MAC-half pair openings + (a, b) -> d reveal FLIOP batch seed & spline ch_seeds ----
        let mut r1 = RoundFrames::default();
        let mut mac_open_tickets: [Vec<Option<(usize, usize)>>; 3] = Default::default();
        let mut chal_from_ab: [Option<((usize, usize), (usize, usize))>; 3] = [None, None, None];
        let mut local_gamma_seed: [[u8; 32]; 3] = [[0u8; 32]; 3];

        for &d in &active {
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let bk = &buckets[d];
            if me == d {
                chal_from_ab[d] = Some((r1.expect(a), r1.expect(b)));
            } else {
                let other = if me == a { b } else { a };
                // MAC-half openings between evaluators `a` and `b`.
                for op in &bk.mac_half_opens {
                    let mut mine = op.w.p.v.clone();
                    mine.extend_from_slice(&op.w.q.v);
                    r1.send(other, enc_u64(&mine));
                    mac_open_tickets[d].push(Some(r1.expect(other)));
                }
                // Derive fresh 32-byte FLIOP batch seed from `seed(a, b)` (unknown to `d` until now!).
                let mut gs = [0u8; 32];
                let mut st = Stream::new(&party.pair[other], "rs2e/fliop/gamma", bucket_calls[d]);
                gs[..16].copy_from_slice(&st.block());
                gs[16..].copy_from_slice(&st.block());
                local_gamma_seed[d] = gs;
                let mut msg = Vec::with_capacity(32 + 16 * bk.spline_eval.len());
                msg.extend_from_slice(&gs);
                for sf in &bk.spline_eval {
                    msg.extend_from_slice(&sf.ch_seed);
                }
                if (me == a && party.fire("fliop_equivocate_chal"))
                    || (me == b && party.fire("fliop_equivocate_chal_b"))
                {
                    msg[0] ^= 0x01;
                }
                r1.send(d, msg);
            }
        }
        let mut r1_got = party.net.exchange_frames(r1, Traffic::Online);

        // Process Round 1 MAC-half openings and check evaluator challenge consistency at `d`.
        let mut ch_seeds_at_d: [Vec<[u8; 16]>; 3] = Default::default();
        let mut equivocation_err: Option<MpcError> = None;

        for &d in &active {
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            let bk = &buckets[d];
            if me == d {
                let (ta, tb) = chal_from_ab[d].unwrap();
                let ma = r1_got.take(ta);
                let mb = r1_got.take(tb);
                let expected_len = 32 + 16 * bk.spline_dealer.len();
                if ma.len() != expected_len || mb.len() != expected_len {
                    equivocation_err = Some(MpcError::Wire(WireError::InvalidLength));
                } else if ma != mb {
                    equivocation_err = Some(MpcError::UnattributedAbort {
                        kind: AbortKind::DisputedPair(a.min(b), a.max(b)),
                        stage: party.net.stage.clone(),
                        reason: format!("FLIOP challenge seed mismatch between evaluators ({a}, {b}) for dealer {d}"),
                    });
                } else {
                    local_gamma_seed[d].copy_from_slice(&ma[..32]);
                    for chunk in ma[32..].chunks_exact(16) {
                        ch_seeds_at_d[d].push(chunk.try_into().unwrap());
                    }
                }
            } else {
                for (op, tkt) in bk.mac_half_opens.iter().zip(mac_open_tickets[d].iter()) {
                    let at = tkt.unwrap();
                    let raw = r1_got.take(at);
                    let th = dec_words(&raw).map_err(MpcError::Wire)?;
                    let n = op.w.len();
                    check_layout_res(&th, &[(n, P61), (n, M61)])?;
                    let op_p = FP::vadd(&op.w.p.v, &th[..n]);
                    let op_q = FQ::vadd(&op.w.q.v, &th[n..]);
                    let prev_mac = party.checks.mac;
                    party.checks.mac = prev_mac && op.mac_checked;
                    party.record_p_ext2(d, &op_p, &op.w.p.m, &op.w.p_m1);
                    party.record_q_ext2(d, &op_q, &op.w.q.m, &op.w.q_m1);
                    party.checks.mac = prev_mac;
                }
            }
        }

        // Synchronize equivocation abort status cleanly (1-byte frame) only if we want zero hangs;
        // we fold the abort flag into Level-1's dealer frame (or status round if M == 0).
        // First build batched inner-product vectors (U, V, target C = -L*) per active bucket.
        struct BucketState {
            d: usize,
            sched: Vec<usize>,
            /// Prover plaintext vectors (non-empty only when `me == d`).
            u_clear_p: Vec<Ext3P>,
            v_clear_p: Vec<Ext3P>,
            u_clear_q: Vec<Ext3Q>,
            v_clear_q: Vec<Ext3Q>,
            /// Evaluator authenticated shares (`0` at `d` for U, V; 3-way for C).
            u_auth_p: Vec<AuthExt3<Ext3P>>,
            v_auth_p: Vec<AuthExt3<Ext3P>>,
            u_auth_q: Vec<AuthExt3<Ext3Q>>,
            v_auth_q: Vec<AuthExt3<Ext3Q>>,
            c_auth_p: AuthExt3<Ext3P>,
            c_auth_q: AuthExt3<Ext3Q>,
            /// Dealer's own authenticated share of the linear target `C = -L*`.
            /// (Evaluators hold their own share in `c_auth_p/q`; dealer holds its share in `c_auth_p/q` too!)
            has_quad: bool,
        }

        let mut states: Vec<BucketState> = Vec::with_capacity(active.len());
        let mut max_levels = 0usize;

        for &d in &active {
            let bk = &buckets[d];
            let m_quad = bk.num_quad_terms();
            let n_quad_eqs = bk.num_quad_equations();
            let n_pure = bk.pure_lin.len();
            let n_ext3_pure = bk.ext3_pure_lin.len() / 3;
            let n_total_gammas = n_quad_eqs + n_pure + n_ext3_pure;
            let sched = fliop_folding_schedule(m_quad);
            max_levels = max_levels.max(sched.len());

            // Expand independent Ext3 batching weights gamma_k in Ext3P x Ext3Q from local_gamma_seed[d].
            // Note: if `equivocation_err` fired at `d`, `local_gamma_seed[d]` is 0, and `d` will send an abort tag.
            let mut st_p = Stream::new(&local_gamma_seed[d], "rs2e/fliop/gp", bucket_calls[d]);
            let mut st_q = Stream::new(&local_gamma_seed[d], "rs2e/fliop/gq", bucket_calls[d]);
            let mut gamma_p = Vec::with_capacity(n_total_gammas);
            let mut gamma_q = Vec::with_capacity(n_total_gammas);
            for _ in 0..n_total_gammas {
                gamma_p.push(Ext3P::rand(&mut st_p));
                gamma_q.push(Ext3Q::rand(&mut st_q));
            }
            #[cfg(test)]
            if super::rnsspline::FIXED_COINS.with(|f| f.get()) {
                gamma_p.fill(Ext3P::ONE);
                gamma_q.fill(Ext3Q::ONE);
            }

            let mut c_auth_p = AuthExt3::<Ext3P>::zero();
            let mut c_auth_q = AuthExt3::<Ext3Q>::zero();

            // 1. Fold pure linear zeros: L* += sum gamma_k * pure_lin[k], so target C = -L* subtracts them.
            let pure_base = n_quad_eqs;
            for k in 0..n_pure {
                let lp = AuthExt3::<Ext3P>::from_base_share(bk.pure_lin.p.v[k], bk.pure_lin.p.m[k], bk.pure_lin.p_m1[k]);
                let lq = AuthExt3::<Ext3Q>::from_base_share(bk.pure_lin.q.v[k], bk.pure_lin.q.m[k], bk.pure_lin.q_m1[k]);
                c_auth_p = c_auth_p.sub(lp.mul_pub(gamma_p[pure_base + k]));
                c_auth_q = c_auth_q.sub(lq.mul_pub(gamma_q[pure_base + k]));
            }
            let ext3_pure_base = pure_base + n_pure;
            for k in 0..n_ext3_pure {
                let o = 3 * k;
                let lp = AuthExt3 {
                    v: Ext3P([bk.ext3_pure_lin.p.v[o], bk.ext3_pure_lin.p.v[o + 1], bk.ext3_pure_lin.p.v[o + 2]]),
                    m0: Ext3P([bk.ext3_pure_lin.p.m[o], bk.ext3_pure_lin.p.m[o + 1], bk.ext3_pure_lin.p.m[o + 2]]),
                    m1: Ext3P([bk.ext3_pure_lin.p_m1[o], bk.ext3_pure_lin.p_m1[o + 1], bk.ext3_pure_lin.p_m1[o + 2]]),
                };
                let lq = AuthExt3 {
                    v: Ext3Q([bk.ext3_pure_lin.q.v[o], bk.ext3_pure_lin.q.v[o + 1], bk.ext3_pure_lin.q.v[o + 2]]),
                    m0: Ext3Q([bk.ext3_pure_lin.q.m[o], bk.ext3_pure_lin.q.m[o + 1], bk.ext3_pure_lin.q.m[o + 2]]),
                    m1: Ext3Q([bk.ext3_pure_lin.q_m1[o], bk.ext3_pure_lin.q_m1[o + 1], bk.ext3_pure_lin.q_m1[o + 2]]),
                };
                c_auth_p = c_auth_p.sub(lp.mul_pub(gamma_p[ext3_pure_base + k]));
                c_auth_q = c_auth_q.sub(lq.mul_pub(gamma_q[ext3_pure_base + k]));
            }

            // 2. Fold base-field quadratic equations: coef_j * x_j * y_j + lin_j = 0
            //    => U_j = gamma_j * coef_j * x_j, V_j = y_j, C -= gamma_j * lin_j.
            let n_base = bk.coef.len();
            let mut u_clear_p = Vec::with_capacity(if me == d { m_quad } else { 0 });
            let mut v_clear_p = Vec::with_capacity(if me == d { m_quad } else { 0 });
            let mut u_clear_q = Vec::with_capacity(if me == d { m_quad } else { 0 });
            let mut v_clear_q = Vec::with_capacity(if me == d { m_quad } else { 0 });
            let mut u_auth_p = Vec::with_capacity(if me != d { m_quad } else { 0 });
            let mut v_auth_p = Vec::with_capacity(if me != d { m_quad } else { 0 });
            let mut u_auth_q = Vec::with_capacity(if me != d { m_quad } else { 0 });
            let mut v_auth_q = Vec::with_capacity(if me != d { m_quad } else { 0 });

            for j in 0..n_base {
                let cp = FP::from_i128(bk.coef[j] as i128);
                let cq = FQ::from_i128(bk.coef[j] as i128);
                let gp = gamma_p[j];
                let gq = gamma_q[j];
                let lp = AuthExt3::<Ext3P>::from_base_share(bk.lin_share.p.v[j], bk.lin_share.p.m[j], bk.lin_share.p_m1[j]);
                let lq = AuthExt3::<Ext3Q>::from_base_share(bk.lin_share.q.v[j], bk.lin_share.q.m[j], bk.lin_share.q_m1[j]);
                c_auth_p = c_auth_p.sub(lp.mul_pub(gp));
                c_auth_q = c_auth_q.sub(lq.mul_pub(gq));
                let gcp = gp.scale_base(cp);
                let gcq = gq.scale_base(cq);
                if me == d {
                    u_clear_p.push(gcp.scale_base(bk.x_clear_p[j]));
                    v_clear_p.push(Ext3P::from_base(bk.y_clear_p[j]));
                    u_clear_q.push(gcq.scale_base(bk.x_clear_q[j]));
                    v_clear_q.push(Ext3Q::from_base(bk.y_clear_q[j]));
                } else {
                    let xp = AuthExt3::<Ext3P>::from_base_share(bk.x_share.p.v[j], bk.x_share.p.m[j], bk.x_share.p_m1[j]);
                    let yp = AuthExt3::<Ext3P>::from_base_share(bk.y_share.p.v[j], bk.y_share.p.m[j], bk.y_share.p_m1[j]);
                    let xq = AuthExt3::<Ext3Q>::from_base_share(bk.x_share.q.v[j], bk.x_share.q.m[j], bk.x_share.q_m1[j]);
                    let yq = AuthExt3::<Ext3Q>::from_base_share(bk.y_share.q.v[j], bk.y_share.q.m[j], bk.y_share.q_m1[j]);
                    u_auth_p.push(xp.mul_pub(gcp));
                    v_auth_p.push(yp);
                    u_auth_q.push(xq.mul_pub(gcq));
                    v_auth_q.push(yq);
                }
            }

            // 3. Fold deferred spline Ext3 one-hot (`A_0^2 - B_0 = 0`) and support (`C_lambda * A_0 - A_lambda = 0`) checks.
            let mut g_idx = n_base;
            if me == d {
                if equivocation_err.is_none() {
                    for (sw, ch_seed) in bk.spline_dealer.iter().zip(ch_seeds_at_d[d].iter()) {
                        let chp = ChalExt3::<Ext3P>::from_seed(ch_seed, sw.call, sw.kb_dpf, sw.l);
                        let chq = ChalExt3::<Ext3Q>::from_seed(ch_seed, sw.call, sw.kb_dpf, sw.l);
                        for i in 0..sw.alpha_p.len() {
                            let a0p = chp.pw[sw.alpha_p[i]];
                            let a0q = chq.pw[sw.alpha_q[i]];
                            // A_0 * A_0 - B_0 = 0
                            u_clear_p.push(gamma_p[g_idx].mul(a0p));
                            v_clear_p.push(a0p);
                            u_clear_q.push(gamma_q[g_idx].mul(a0q));
                            v_clear_q.push(a0q);
                            g_idx += 1;
                            if sw.l > 1 {
                                // C_lambda * A_0 - A_lambda = 0
                                let rl_p = sw.rlow_p[i];
                                let rl_q = sw.rlow_q[i];
                                let mut clp = chp.lam[1].scale_base(rl_p);
                                let mut clq = chq.lam[1].scale_base(rl_q);
                                if sw.l == 3 {
                                    clp = clp.add(chp.lam[2].scale_base(FP::mul(rl_p, rl_p)));
                                    clq = clq.add(chq.lam[2].scale_base(FQ::mul(rl_q, rl_q)));
                                }
                                u_clear_p.push(gamma_p[g_idx].mul(clp));
                                v_clear_p.push(a0p);
                                u_clear_q.push(gamma_q[g_idx].mul(clq));
                                v_clear_q.push(a0q);
                                g_idx += 1;
                            }
                        }
                    }
                } else {
                    g_idx += bk.num_spline_quads();
                }
            } else {
                for sf in &bk.spline_eval {
                    for i in 0..sf.a0_p.len() {
                        // A_0 * A_0 - B_0 = 0 => U = gamma * A_0, V = A_0, C += gamma * B_0
                        let gp = gamma_p[g_idx];
                        let gq = gamma_q[g_idx];
                        u_auth_p.push(sf.a0_p[i].mul_pub(gp));
                        v_auth_p.push(sf.a0_p[i]);
                        c_auth_p = c_auth_p.add(sf.b0_p[i].mul_pub(gp));
                        u_auth_q.push(sf.a0_q[i].mul_pub(gq));
                        v_auth_q.push(sf.a0_q[i]);
                        c_auth_q = c_auth_q.add(sf.b0_q[i].mul_pub(gq));
                        g_idx += 1;
                        if sf.l > 1 {
                            // C_lambda * A_0 - A_lambda = 0 => U = gamma * C_lambda, V = A_0, C += gamma * A_lambda
                            let gp = gamma_p[g_idx];
                            let gq = gamma_q[g_idx];
                            u_auth_p.push(sf.cl_p[i].mul_pub(gp));
                            v_auth_p.push(sf.a0_p[i]);
                            c_auth_p = c_auth_p.add(sf.al_p[i].mul_pub(gp));
                            u_auth_q.push(sf.cl_q[i].mul_pub(gq));
                            v_auth_q.push(sf.a0_q[i]);
                            c_auth_q = c_auth_q.add(sf.al_q[i].mul_pub(gq));
                            g_idx += 1;
                        }
                    }
                }
            }

            // 4. Fold batched dot-product equations `coef * sum_{s < stride} x_{b,s} * y_{b,s} + lin_b = 0`.
            for db in &bk.dot_batches {
                let batch = db.lin_share.len();
                let cp = FP::from_i128(db.coef as i128);
                let cq = FQ::from_i128(db.coef as i128);
                for b_idx in 0..batch {
                    let gp = gamma_p[g_idx];
                    let gq = gamma_q[g_idx];
                    g_idx += 1;
                    let lp = AuthExt3::<Ext3P>::from_base_share(
                        db.lin_share.p.v[b_idx],
                        db.lin_share.p.m[b_idx],
                        db.lin_share.p_m1[b_idx],
                    );
                    let lq = AuthExt3::<Ext3Q>::from_base_share(
                        db.lin_share.q.v[b_idx],
                        db.lin_share.q.m[b_idx],
                        db.lin_share.q_m1[b_idx],
                    );
                    c_auth_p = c_auth_p.sub(lp.mul_pub(gp));
                    c_auth_q = c_auth_q.sub(lq.mul_pub(gq));
                    let gcp = gp.scale_base(cp);
                    let gcq = gq.scale_base(cq);
                    let base = b_idx * db.stride;
                    if me == d {
                        if equivocation_err.is_none() {
                            for s in 0..db.stride {
                                u_clear_p.push(gcp.scale_base(db.x_clear_p[base + s]));
                                v_clear_p.push(Ext3P::from_base(db.y_clear_p[base + s]));
                                u_clear_q.push(gcq.scale_base(db.x_clear_q[base + s]));
                                v_clear_q.push(Ext3Q::from_base(db.y_clear_q[base + s]));
                            }
                        }
                    } else {
                        for s in 0..db.stride {
                            let idx = base + s;
                            let xp = AuthExt3::<Ext3P>::from_base_share(
                                db.x_share.p.v[idx],
                                db.x_share.p.m[idx],
                                db.x_share.p_m1[idx],
                            );
                            let yp = AuthExt3::<Ext3P>::from_base_share(
                                db.y_share.p.v[idx],
                                db.y_share.p.m[idx],
                                db.y_share.p_m1[idx],
                            );
                            let xq = AuthExt3::<Ext3Q>::from_base_share(
                                db.x_share.q.v[idx],
                                db.x_share.q.m[idx],
                                db.x_share.q_m1[idx],
                            );
                            let yq = AuthExt3::<Ext3Q>::from_base_share(
                                db.y_share.q.v[idx],
                                db.y_share.q.m[idx],
                                db.y_share.q_m1[idx],
                            );
                            u_auth_p.push(xp.mul_pub(gcp));
                            v_auth_p.push(yp);
                            u_auth_q.push(xq.mul_pub(gcq));
                            v_auth_q.push(yq);
                        }
                    }
                }
            }

            // 5. Fold native `Ext3P x Ext3Q` (`VeriFSS` `Ext3M61`) quadratic equations `u_i * v_i + lin_i = 0`.
            let n_ext3 = bk.ext3_u_share.len() / 3;
            for i in 0..n_ext3 {
                let gp = gamma_p[g_idx];
                let gq = gamma_q[g_idx];
                g_idx += 1;
                let o = 3 * i;
                let lp = AuthExt3 {
                    v: Ext3P([bk.ext3_lin_share.p.v[o], bk.ext3_lin_share.p.v[o + 1], bk.ext3_lin_share.p.v[o + 2]]),
                    m0: Ext3P([bk.ext3_lin_share.p.m[o], bk.ext3_lin_share.p.m[o + 1], bk.ext3_lin_share.p.m[o + 2]]),
                    m1: Ext3P([bk.ext3_lin_share.p_m1[o], bk.ext3_lin_share.p_m1[o + 1], bk.ext3_lin_share.p_m1[o + 2]]),
                };
                let lq = AuthExt3 {
                    v: Ext3Q([bk.ext3_lin_share.q.v[o], bk.ext3_lin_share.q.v[o + 1], bk.ext3_lin_share.q.v[o + 2]]),
                    m0: Ext3Q([bk.ext3_lin_share.q.m[o], bk.ext3_lin_share.q.m[o + 1], bk.ext3_lin_share.q.m[o + 2]]),
                    m1: Ext3Q([bk.ext3_lin_share.q_m1[o], bk.ext3_lin_share.q_m1[o + 1], bk.ext3_lin_share.q_m1[o + 2]]),
                };
                c_auth_p = c_auth_p.sub(lp.mul_pub(gp));
                c_auth_q = c_auth_q.sub(lq.mul_pub(gq));
                if me == d {
                    if equivocation_err.is_none() {
                        u_clear_p.push(gp.mul(Ext3P(bk.ext3_u_clear_p[i])));
                        v_clear_p.push(Ext3P(bk.ext3_v_clear_p[i]));
                        u_clear_q.push(gq.mul(Ext3Q(bk.ext3_u_clear_q[i])));
                        v_clear_q.push(Ext3Q(bk.ext3_v_clear_q[i]));
                    }
                } else {
                    let up = AuthExt3 {
                        v: Ext3P([bk.ext3_u_share.p.v[o], bk.ext3_u_share.p.v[o + 1], bk.ext3_u_share.p.v[o + 2]]),
                        m0: Ext3P([bk.ext3_u_share.p.m[o], bk.ext3_u_share.p.m[o + 1], bk.ext3_u_share.p.m[o + 2]]),
                        m1: Ext3P([bk.ext3_u_share.p_m1[o], bk.ext3_u_share.p_m1[o + 1], bk.ext3_u_share.p_m1[o + 2]]),
                    };
                    let vp = AuthExt3 {
                        v: Ext3P([bk.ext3_v_share.p.v[o], bk.ext3_v_share.p.v[o + 1], bk.ext3_v_share.p.v[o + 2]]),
                        m0: Ext3P([bk.ext3_v_share.p.m[o], bk.ext3_v_share.p.m[o + 1], bk.ext3_v_share.p.m[o + 2]]),
                        m1: Ext3P([bk.ext3_v_share.p_m1[o], bk.ext3_v_share.p_m1[o + 1], bk.ext3_v_share.p_m1[o + 2]]),
                    };
                    let uq = AuthExt3 {
                        v: Ext3Q([bk.ext3_u_share.q.v[o], bk.ext3_u_share.q.v[o + 1], bk.ext3_u_share.q.v[o + 2]]),
                        m0: Ext3Q([bk.ext3_u_share.q.m[o], bk.ext3_u_share.q.m[o + 1], bk.ext3_u_share.q.m[o + 2]]),
                        m1: Ext3Q([bk.ext3_u_share.q_m1[o], bk.ext3_u_share.q_m1[o + 1], bk.ext3_u_share.q_m1[o + 2]]),
                    };
                    let vq = AuthExt3 {
                        v: Ext3Q([bk.ext3_v_share.q.v[o], bk.ext3_v_share.q.v[o + 1], bk.ext3_v_share.q.v[o + 2]]),
                        m0: Ext3Q([bk.ext3_v_share.q.m[o], bk.ext3_v_share.q.m[o + 1], bk.ext3_v_share.q.m[o + 2]]),
                        m1: Ext3Q([bk.ext3_v_share.q_m1[o], bk.ext3_v_share.q_m1[o + 1], bk.ext3_v_share.q_m1[o + 2]]),
                    };
                    u_auth_p.push(up.mul_pub(gp));
                    v_auth_p.push(vp);
                    u_auth_q.push(uq.mul_pub(gq));
                    v_auth_q.push(vq);
                }
            }
            debug_assert_eq!(g_idx, n_quad_eqs);

            if me == d && equivocation_err.is_some() {
                u_clear_p.resize(m_quad, Ext3P::ZERO);
                v_clear_p.resize(m_quad, Ext3P::ZERO);
                u_clear_q.resize(m_quad, Ext3Q::ZERO);
                v_clear_q.resize(m_quad, Ext3Q::ZERO);
            }

            if me == d {
                debug_assert_eq!(u_clear_p.len(), m_quad);
            } else {
                debug_assert_eq!(u_auth_p.len(), m_quad);
            }

            states.push(BucketState {
                d,
                sched,
                u_clear_p,
                v_clear_p,
                u_clear_q,
                v_clear_q,
                u_auth_p,
                v_auth_p,
                u_auth_q,
                v_auth_q,
                c_auth_p,
                c_auth_q,
                has_quad: m_quad > 0,
            });
        }

        // Propagate any Round-1 challenge-equivocation abort cleanly across all 3 custodians before folding.
        {
            let mut sync = RoundFrames::default();
            let mut got_flags = Vec::new();
            let my_flag = u8::from(equivocation_err.is_some());
            for peer in 0..3 {
                if peer != me {
                    sync.send(peer, vec![my_flag]);
                    got_flags.push((peer, sync.expect(peer)));
                }
            }
            let mut replies = party.net.exchange_frames(sync, Traffic::Offline);
            if let Some(err) = equivocation_err {
                return Err(err);
            }
            for (peer, tkt) in got_flags {
                let f = replies.take(tkt);
                if f.len() != 1 {
                    return Err(MpcError::Wire(WireError::InvalidLength));
                }
                if f[0] != 0 {
                    return Err(MpcError::UnattributedAbort {
                        kind: AbortKind::PeerSyncAbort { reporter: peer },
                        stage: party.net.stage.clone(),
                        reason: format!("custodian {peer} reported FLIOP challenge abort on sync"),
                    });
                }
            }
        }

        // ---- Constant-Round BBC+19 Folding Levels (l = 0..max_levels, <= 3 levels) ----
        for level in 0..max_levels {
            let level_call = party.next_call();

            // Sub-round A (Offline): each active dealer `d` computes and secret-shares h(0..R-2), h(R..2R-2)
            // with `Ext2` MACs (0 bytes to `b`, only `2R - 2` Ext3 elements to `a`!).
            let mut h_frames = RoundFrames::default();
            let mut h_tickets: Vec<Option<(usize, usize)>> = Vec::with_capacity(states.len());
            for st in &states {
                if level >= st.sched.len() {
                    h_tickets.push(None);
                    continue;
                }
                let r = st.sched[level];
                let d = st.d;
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                if me == d {
                    let mut hp = eval_folding_poly(&st.u_clear_p, &st.v_clear_p, r);
                    let hq = eval_folding_poly(&st.u_clear_q, &st.v_clear_q, r);
                    if level == 0 && party.fire("fliop_bad_poly") {
                        hp[0] = hp[0].add(Ext3P::from_base(TAMPER_DELTA));
                    }
                    // Send `2*r - 2` Ext3 values (`h[0..r-1]` and `h[r..2*r-1]`); `h[r-1]` is inferred by verifiers.
                    let n_sent = 2 * r - 2;
                    let mut vals_p = Vec::with_capacity(3 * n_sent);
                    let mut vals_q = Vec::with_capacity(3 * n_sent);
                    for k in (0..r - 1).chain(r..(2 * r - 1)) {
                        vals_p.extend_from_slice(&hp[k].limbs());
                        vals_q.extend_from_slice(&hq[k].limbs());
                    }
                    let mut off = Vec::with_capacity(6 * 3 * n_sent);
                    party.deal2_dealer_ext2::<FP>(b, a, level_call, &vals_p, &mut off);
                    party.deal2_dealer_ext2::<FQ>(b, a, level_call, &vals_q, &mut off);
                    party.dealt_elements.fetch_add((6 * n_sent) as u64, std::sync::atomic::Ordering::Relaxed);
                    h_frames.send(a, enc_u64(&off));
                    h_tickets.push(None);
                } else if me == a {
                    h_tickets.push(Some(h_frames.expect(d)));
                } else {
                    h_tickets.push(None);
                }
            }
            let mut h_got = party.net.exchange_frames(h_frames, Traffic::Offline);

            // Sub-round B (Online): evaluators `(a, b)` draw fresh uniform challenge `tau_l in Ext3P x Ext3Q`
            // from `seed(a, b)` and send it to `d` (48 bytes total!).
            let mut tau_frames = RoundFrames::default();
            let mut tau_from_ab: Vec<Option<((usize, usize), (usize, usize))>> = Vec::with_capacity(states.len());
            let mut local_taus: Vec<(Ext3P, Ext3Q)> = Vec::with_capacity(states.len());

            for st in &states {
                if level >= st.sched.len() {
                    tau_from_ab.push(None);
                    local_taus.push((Ext3P::ZERO, Ext3Q::ZERO));
                    continue;
                }
                let d = st.d;
                let (a, b) = ((d + 1) % 3, (d + 2) % 3);
                if me == d {
                    tau_from_ab.push(Some((tau_frames.expect(a), tau_frames.expect(b))));
                    local_taus.push((Ext3P::ZERO, Ext3Q::ZERO));
                } else {
                    let other = if me == a { b } else { a };
                    let mut ts = Stream::new(&party.pair[other], "rs2e/fliop/tau", (level_call << 4) | (d as u64));
                    let tp = Ext3P::rand(&mut ts);
                    let tq = Ext3Q::rand(&mut ts);
                    let mut words = Vec::with_capacity(6);
                    words.extend_from_slice(&tp.limbs());
                    words.extend_from_slice(&tq.limbs());
                    if level == 0
                        && ((me == a && party.fire("fliop_equivocate_tau"))
                            || (me == b && party.fire("fliop_equivocate_tau_b")))
                    {
                        words[0] = FP::add(words[0], 1);
                    }
                    tau_frames.send(d, enc_u64(&words));
                    tau_from_ab.push(None);
                    local_taus.push((tp, tq));
                }
            }
            let mut tau_got = party.net.exchange_frames(tau_frames, Traffic::Online);

            // Check tau consistency at `d` and synchronize any equivocation cleanly.
            let mut tau_err: Option<MpcError> = None;
            for (idx, st) in states.iter().enumerate() {
                if level >= st.sched.len() {
                    continue;
                }
                if me == st.d {
                    let (a, b) = ((st.d + 1) % 3, (st.d + 2) % 3);
                    let (ta, tb) = tau_from_ab[idx].unwrap();
                    let ma = tau_got.take(ta);
                    let mb = tau_got.take(tb);
                    if ma != mb {
                        tau_err = Some(MpcError::UnattributedAbort {
                            kind: AbortKind::DisputedPair(a.min(b), a.max(b)),
                            stage: party.net.stage.clone(),
                            reason: format!(
                                "FLIOP folding challenge tau mismatch at level {level} between evaluators ({a}, {b}) for dealer {}",
                                st.d
                            ),
                        });
                    } else {
                        match dec_words(&ma).map_err(MpcError::Wire).and_then(|w| {
                            check_layout_res(&w, &[(3, P61), (3, M61)])?;
                            Ok(w)
                        }) {
                            Ok(w) => local_taus[idx] = (Ext3P([w[0], w[1], w[2]]), Ext3Q([w[3], w[4], w[5]])),
                            Err(e) => tau_err = Some(e),
                        }
                    }
                }
            }
            // Fold each active bucket for this level.
            for (idx, st) in states.iter_mut().enumerate() {
                if level >= st.sched.len() {
                    continue;
                }
                let r = st.sched[level];
                let d = st.d;
                let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
                let (tp, tq) = local_taus[idx];
                if me == d {
                    if tau_err.is_none() {
                        let lp = lagrange_at(r, tp);
                        let lq = lagrange_at(r, tq);
                        st.u_clear_p = fold_clear(&st.u_clear_p, r, &lp);
                        st.v_clear_p = fold_clear(&st.v_clear_p, r, &lp);
                        st.u_clear_q = fold_clear(&st.u_clear_q, r, &lq);
                        st.v_clear_q = fold_clear(&st.v_clear_q, r, &lq);
                    }
                    // Dealer's share of `C_next` comes purely from scaling its share of `h[r - 1] = C - sum h[0..r-1]`,
                    // where `h[k]` (`k != r - 1`) has 0 share at `d` and `h[r - 1]` carries `d`'s share `c_auth`!
                    let lh_p = lagrange_at(2 * r - 1, tp);
                    let lh_q = lagrange_at(2 * r - 1, tq);
                    st.c_auth_p = st.c_auth_p.mul_pub(lh_p[r - 1]);
                    st.c_auth_q = st.c_auth_q.mul_pub(lh_q[r - 1]);
                } else {
                    let n_sent = 2 * r - 2;
                    let words = if me == a {
                        let raw = h_got.take(h_tickets[idx].unwrap());
                        let w = dec_words(&raw).map_err(MpcError::Wire)?;
                        check_layout_res(&w, &[(9 * n_sent, P61), (9 * n_sent, M61)])?;
                        w
                    } else {
                        Vec::new()
                    };
                    let mut pos = 0usize;
                    let (dp, dp1) = party.deal2_eval_ext2::<FP>(d, level_call, 3 * n_sent, &words, &mut pos);
                    let (dq, dq1) = party.deal2_eval_ext2::<FQ>(d, level_call, 3 * n_sent, &words, &mut pos);
                    if pos != words.len() {
                        return Err(MpcError::Wire(WireError::InvalidLength));
                    }
                    // Reconstruct all `2*r - 1` authenticated evaluations of `h` with `h[r-1] = C - sum_{j<r-1} h[j]`.
                    let mut h_p = vec![AuthExt3::<Ext3P>::zero(); 2 * r - 1];
                    let mut h_q = vec![AuthExt3::<Ext3Q>::zero(); 2 * r - 1];
                    let mut sum_lo_p = AuthExt3::<Ext3P>::zero();
                    let mut sum_lo_q = AuthExt3::<Ext3Q>::zero();
                    let mut src = 0usize;
                    for k in (0..r - 1).chain(r..(2 * r - 1)) {
                        let o = 3 * src;
                        let ep = AuthExt3 {
                            v: Ext3P([dp.v[o], dp.v[o + 1], dp.v[o + 2]]),
                            m0: Ext3P([dp.m[o], dp.m[o + 1], dp.m[o + 2]]),
                            m1: Ext3P([dp1[o], dp1[o + 1], dp1[o + 2]]),
                        };
                        let eq = AuthExt3 {
                            v: Ext3Q([dq.v[o], dq.v[o + 1], dq.v[o + 2]]),
                            m0: Ext3Q([dq.m[o], dq.m[o + 1], dq.m[o + 2]]),
                            m1: Ext3Q([dq1[o], dq1[o + 1], dq1[o + 2]]),
                        };
                        h_p[k] = ep;
                        h_q[k] = eq;
                        if k < r - 1 {
                            sum_lo_p = sum_lo_p.add(ep);
                            sum_lo_q = sum_lo_q.add(eq);
                        }
                        src += 1;
                    }
                    h_p[r - 1] = st.c_auth_p.sub(sum_lo_p);
                    h_q[r - 1] = st.c_auth_q.sub(sum_lo_q);

                    // Evaluate `C_next = h(tau)` and fold `U, V` by Lagrange weights `L^{(r)}(tau)`.
                    let lh_p = lagrange_at(2 * r - 1, tp);
                    let lh_q = lagrange_at(2 * r - 1, tq);
                    let mut next_cp = AuthExt3::<Ext3P>::zero();
                    let mut next_cq = AuthExt3::<Ext3Q>::zero();
                    for k in 0..(2 * r - 1) {
                        next_cp = next_cp.add(h_p[k].mul_pub(lh_p[k]));
                        next_cq = next_cq.add(h_q[k].mul_pub(lh_q[k]));
                    }
                    st.c_auth_p = next_cp;
                    st.c_auth_q = next_cq;

                    let lp = lagrange_at(r, tp);
                    let lq = lagrange_at(r, tq);
                    st.u_auth_p = fold_auth(&st.u_auth_p, r, &lp);
                    st.v_auth_p = fold_auth(&st.v_auth_p, r, &lp);
                    st.u_auth_q = fold_auth(&st.u_auth_q, r, &lq);
                    st.v_auth_q = fold_auth(&st.v_auth_q, r, &lq);
                }
            }
            {
                let mut sync = RoundFrames::default();
                let mut tkts = Vec::new();
                let my_tau_flag = u8::from(tau_err.is_some());
                for peer in 0..3 {
                    if peer != me {
                        sync.send(peer, vec![my_tau_flag]);
                        tkts.push((peer, sync.expect(peer)));
                    }
                }
                let mut replies = party.net.exchange_frames(sync, Traffic::Offline);
                if let Some(err) = tau_err {
                    return Err(err);
                }
                for (peer, tkt) in tkts {
                    let f = replies.take(tkt);
                    if f.len() != 1 {
                        return Err(MpcError::Wire(WireError::InvalidLength));
                    }
                    if f[0] != 0 {
                        return Err(MpcError::UnattributedAbort {
                            kind: AbortKind::PeerSyncAbort { reporter: peer },
                            stage: party.net.stage.clone(),
                            reason: format!(
                                "custodian {peer} reported FLIOP tau challenge abort at level {level} on sync"
                            ),
                        });
                    }
                }
            }
        }

        // ---- Leaf Check: ONE dealer-free CNF-PCG ZmExt2 multiplication for all active buckets (`<= 27` muls!) ----
        let quad_buckets: Vec<usize> = states
            .iter()
            .enumerate()
            .filter_map(|(i, s)| s.has_quad.then_some(i))
            .collect();

        let mut leaf_u = Au2Ext::default();
        let mut leaf_v = Au2Ext::default();
        let mut leaf_map: Vec<u32> = Vec::with_capacity(9 * quad_buckets.len());

        for (qb_pos, &si) in quad_buckets.iter().enumerate() {
            let st = &states[si];
            let (up, vp, uq, vq) = if me == st.d {
                (AuthExt3::<Ext3P>::zero(), AuthExt3::<Ext3P>::zero(), AuthExt3::<Ext3Q>::zero(), AuthExt3::<Ext3Q>::zero())
            } else {
                debug_assert_eq!(st.u_auth_p.len(), 1);
                debug_assert_eq!(st.v_auth_p.len(), 1);
                (st.u_auth_p[0], st.v_auth_p[0], st.u_auth_q[0], st.v_auth_q[0])
            };
            // Pack 3 limbs of v into leaf_v (indices 3*qb_pos .. 3*qb_pos + 3),
            // and 9 copies of u limbs into leaf_u so `leaf_u[9*qb_pos + 3*i + j] * leaf_v[3*qb_pos + j] = u_i * v_j`.
            for j in 0..3 {
                push_single_au2_ext(
                    &mut leaf_v,
                    vp.v.limbs()[j],
                    vp.m0.limbs()[j],
                    vp.m1.limbs()[j],
                    vq.v.limbs()[j],
                    vq.m0.limbs()[j],
                    vq.m1.limbs()[j],
                );
            }
            for i in 0..3 {
                for j in 0..3 {
                    push_single_au2_ext(
                        &mut leaf_u,
                        up.v.limbs()[i],
                        up.m0.limbs()[i],
                        up.m1.limbs()[i],
                        uq.v.limbs()[i],
                        uq.m0.limbs()[i],
                        uq.m1.limbs()[i],
                    );
                    leaf_map.push((3 * qb_pos + j) as u32);
                }
            }
        }

        let leaf_prods: Au2Ext = if !quad_buckets.is_empty() {
            let u_aw: AwExt2 = (&leaf_u).into();
            let v_aw: AwExt2 = (&leaf_v).into();
            let prev_df = party.dealer_free;
            party.dealer_free = true;
            let prod_aw = party.mul_map_at_a::<ZmExt2>(&u_aw, &v_aw, &leaf_map, None);
            party.dealer_free = prev_df;
            prod_aw.to_au2_ext()
        } else {
            Au2Ext::default()
        };

        // Stage-1 MAC flush BEFORE opening the final residual `W^* = U^* V^* - C^*`!
        // Any evaluator share tamper on `bits`, `U`, `V`, `xhat`, `h`, or leaf masks aborts HERE with zero leakage.
        let r_flush1 = party.try_flush();
        sync_flush_result(party, r_flush1)?;

        // Assemble final residual `W^* = P^* - C^*` (`3` base elements per active bucket) and open per dealer.
        let mut residuals: Vec<(usize, Au2Ext)> = Vec::with_capacity(states.len());
        let mut qb_cursor = 0usize;
        for st in &states {
            let (prod_p, prod_q) = if st.has_quad {
                let off = 9 * qb_cursor;
                qb_cursor += 1;
                let elem = |k: usize| -> (AuthExt3<Ext3P>, AuthExt3<Ext3Q>) {
                    (
                        AuthExt3::from_base_share(leaf_prods.p.v[off + k], leaf_prods.p.m[off + k], leaf_prods.p_m1[off + k]),
                        AuthExt3::from_base_share(leaf_prods.q.v[off + k], leaf_prods.q.m[off + k], leaf_prods.q_m1[off + k]),
                    )
                };
                // Extract the 9 base products p_{i,j} = u_i * v_j and combine into Ext3 product.
                let mut pp = [[AuthExt3::<Ext3P>::zero(); 3]; 3];
                let mut pq = [[AuthExt3::<Ext3Q>::zero(); 3]; 3];
                for i in 0..3 {
                    for j in 0..3 {
                        let (ep, eq) = elem(3 * i + j);
                        pp[i][j] = ep;
                        pq[i][j] = eq;
                    }
                }
                // Plane P: X^3 = -X - 1, X^4 = -X^2 - X
                let d0p = pp[0][0];
                let d1p = pp[0][1].add(pp[1][0]);
                let d2p = pp[0][2].add(pp[1][1]).add(pp[2][0]);
                let d3p = pp[1][2].add(pp[2][1]);
                let d4p = pp[2][2];
                let rp = pack_ext3_from_bases(d0p.sub(d3p), d1p.sub(d3p).sub(d4p), d2p.sub(d4p));

                // Plane Q: X^3 = 5, X^4 = 5*X
                let d0q = pq[0][0];
                let d1q = pq[0][1].add(pq[1][0]);
                let d2q = pq[0][2].add(pq[1][1]).add(pq[2][0]);
                let d3q = pq[1][2].add(pq[2][1]);
                let d4q = pq[2][2];
                let rq = pack_ext3_from_bases(
                    d0q.add(d3q.scale_base(5)),
                    d1q.add(d4q.scale_base(5)),
                    d2q,
                );
                (rp, rq)
            } else {
                (AuthExt3::<Ext3P>::zero(), AuthExt3::<Ext3Q>::zero())
            };

            let wp = prod_p.sub(st.c_auth_p);
            let wq = prod_q.sub(st.c_auth_q);
            let mut w_wire = Au2Ext::default();
            for l in 0..3 {
                push_single_au2_ext(
                    &mut w_wire,
                    wp.v.limbs()[l],
                    wp.m0.limbs()[l],
                    wp.m1.limbs()[l],
                    wq.v.limbs()[l],
                    wq.m0.limbs()[l],
                    wq.m1.limbs()[l],
                );
            }
            residuals.push((st.d, w_wire));
        }

        // Open all active buckets' 3-limb residuals `W^*` (1 online round across all buckets in parallel).
        let mut opened_res: Vec<(usize, Vec<u64>, Vec<u64>)> = Vec::new();
        for (d, w_wire) in &residuals {
            let (zp, mzp0, mzp1, zq, mzq0, mzq1) = party.open2_ext2(*d, w_wire);
            if me != *d {
                party.record_p_ext2(*d, &zp, &mzp0, &mzp1);
                party.record_q_ext2(*d, &zq, &mzq0, &mzq1);
                opened_res.push((*d, zp, zq));
            }
        }

        // Stage-2 MAC flush: verifies `W^*` openings carry valid Ext2 MACs.
        let r_flush2 = party.try_flush();
        sync_flush_result(party, r_flush2)?;

        // Check whether any validly MAC'd residual `W^*` is nonzero -> exact IdentifiableAbort on dealer `d`!
        let mut local_culprit: Option<usize> = None;
        for (d, zp, zq) in &opened_res {
            if zp.iter().any(|&v| v != 0) || zq.iter().any(|&v| v != 0) {
                local_culprit = Some(*d);
                break;
            }
        }

        // Broadcast 1-byte status `has_culprit` so all 3 custodians exit consistently without deadlock,
        // without accepting unauthenticated hearsay blame from any peer.
        let mut st_frames = RoundFrames::default();
        let mut st_tkts = Vec::new();
        let mut my_status = vec![u8::from(local_culprit.is_some())];
        if party.fire("fliop_false_accuse_status") {
            my_status = vec![1u8];
        } else if party.fire("fliop_false_accuse_status_2byte") {
            my_status = vec![1u8, 0u8];
        }
        for peer in 0..3 {
            if peer != me {
                st_frames.send(peer, my_status.clone());
                st_tkts.push((peer, st_frames.expect(peer)));
            }
        }
        let mut st_got = party.net.exchange_frames(st_frames, Traffic::Online);
        if let Some(c) = local_culprit {
            return Err(MpcError::IdentifiableAbort {
                culprit: c,
                stage: party.net.stage.clone(),
                reason: format!(
                    "FLIOP degree-2 check failed with valid Ext2 MACs: dealer {c} committed an invalid bit, one-hot key, payload, or proof polynomial"
                ),
            });
        }
        for (peer, tkt) in st_tkts {
            let b = st_got.take(tkt);
            if b.len() != 1 {
                return Err(MpcError::Wire(WireError::InvalidLength));
            }
            if b[0] != 0 {
                return Err(MpcError::UnattributedAbort {
                    kind: AbortKind::PeerSyncAbort { reporter: peer },
                    stage: party.net.stage.clone(),
                    reason: format!("FLIOP degree-2 check aborted on final status sync by peer {peer}"),
                });
            }
        }
        if my_status.len() != 1 || my_status[0] != 0 {
            return Err(MpcError::UnattributedAbort {
                kind: AbortKind::PeerSyncAbort { reporter: me },
                stage: party.net.stage.clone(),
                reason: "FLIOP final status abort injected locally".into(),
            });
        }

        let online_after = party.net.stats.values().map(|s| s.online_sent).sum::<u64>();
        let offline_after = party.net.stats.values().map(|s| s.offline_sent).sum::<u64>();
        let rounds_after = party.net.stats.values().map(|s| s.rounds).sum::<u64>();

        Ok(FlIopVerifyStats {
            quadratic_checks: total_quads,
            linear_checks: total_lins,
            spline_calls,
            folding_rounds: max_levels,
            soundness_error_log2: fliop_soundness_error_log2(total_quads),
            verify_online_bytes: online_after.saturating_sub(online_before),
            verify_offline_bytes: offline_after.saturating_sub(offline_before),
            verify_online_rounds: rounds_after.saturating_sub(rounds_before),
        })
    }
}

// =================================================================================================
// Prover & Verifier Folding Helpers
// =================================================================================================

/// Evaluate `h(k) = sum_{b=0}^{B-1} f_b(k) * g_b(k)` on `k = 0..2*r-1` in parallel over column chunks.
fn eval_folding_poly<E: Ext3Field>(u: &[E], v: &[E], r: usize) -> Vec<E> {
    let m = u.len();
    debug_assert_eq!(v.len(), m);
    let b_len = m.div_ceil(r);
    let extrap = extrap_matrix::<E>(r);
    let num_pts = 2 * r - 1;
    const CHUNK: usize = 256;
    let num_chunks = b_len.div_ceil(CHUNK).max(1);

    let partials: Vec<Vec<E>> = par_map(num_chunks, |ci| {
        let b0 = ci * CHUNK;
        let b1 = (b0 + CHUNK).min(b_len);
        let mut acc = vec![E::ZERO; num_pts];
        let mut col_u = vec![E::ZERO; r];
        let mut col_v = vec![E::ZERO; r];
        for b in b0..b1 {
            for row in 0..r {
                let idx = row * b_len + b;
                let (uv, vv) = if idx < m { (u[idx], v[idx]) } else { (E::ZERO, E::ZERO) };
                col_u[row] = uv;
                col_v[row] = vv;
                acc[row] = acc[row].add(uv.mul(vv));
            }
            for (ei, wrow) in extrap.iter().enumerate() {
                let mut fu = E::ZERO;
                let mut fv = E::ZERO;
                for row in 0..r {
                    let w = wrow[row];
                    fu = fu.add(col_u[row].scale_base(w));
                    fv = fv.add(col_v[row].scale_base(w));
                }
                acc[r + ei] = acc[r + ei].add(fu.mul(fv));
            }
        }
        acc
    });

    let mut total = vec![E::ZERO; num_pts];
    for p in partials {
        for k in 0..num_pts {
            total[k] = total[k].add(p[k]);
        }
    }
    total
}

/// Fold prover plaintext vector `x` of length `m` along `r` rows using Lagrange weights `weights[0..r]`.
fn fold_clear<E: Ext3Field>(x: &[E], r: usize, weights: &[E]) -> Vec<E> {
    let m = x.len();
    let b_len = m.div_ceil(r);
    const CHUNK: usize = 512;
    let num_chunks = b_len.div_ceil(CHUNK).max(1);
    let parts: Vec<Vec<E>> = par_map(num_chunks, |ci| {
        let b0 = ci * CHUNK;
        let b1 = (b0 + CHUNK).min(b_len);
        let mut out = vec![E::ZERO; b1 - b0];
        for row in 0..r {
            let w = weights[row];
            let base = row * b_len;
            for (dst, b) in out.iter_mut().zip(b0..b1) {
                let idx = base + b;
                if idx < m {
                    *dst = dst.add(x[idx].mul(w));
                }
            }
        }
        out
    });
    parts.into_iter().flatten().collect()
}

/// Fold evaluator authenticated vector `x` of length `m` along `r` rows using Lagrange weights `weights[0..r]`.
fn fold_auth<E: Ext3Field>(x: &[AuthExt3<E>], r: usize, weights: &[E]) -> Vec<AuthExt3<E>> {
    let m = x.len();
    let b_len = m.div_ceil(r);
    const CHUNK: usize = 512;
    let num_chunks = b_len.div_ceil(CHUNK).max(1);
    let parts: Vec<Vec<AuthExt3<E>>> = par_map(num_chunks, |ci| {
        let b0 = ci * CHUNK;
        let b1 = (b0 + CHUNK).min(b_len);
        let mut out = vec![AuthExt3::<E>::zero(); b1 - b0];
        for row in 0..r {
            let w = weights[row];
            let base = row * b_len;
            for (dst, b) in out.iter_mut().zip(b0..b1) {
                let idx = base + b;
                if idx < m {
                    *dst = dst.add(x[idx].mul_pub(w));
                }
            }
        }
        out
    });
    parts.into_iter().flatten().collect()
}

#[inline]
fn pack_ext3_from_bases<E: Ext3Field>(c0: AuthExt3<E>, c1: AuthExt3<E>, c2: AuthExt3<E>) -> AuthExt3<E> {
    AuthExt3 {
        v: E::from_limbs([c0.v.limbs()[0], c1.v.limbs()[0], c2.v.limbs()[0]]),
        m0: E::from_limbs([c0.m0.limbs()[0], c1.m0.limbs()[0], c2.m0.limbs()[0]]),
        m1: E::from_limbs([c0.m1.limbs()[0], c1.m1.limbs()[0], c2.m1.limbs()[0]]),
    }
}

#[inline]
fn push_single_au2_ext(dst: &mut Au2Ext, pv: u64, pm0: u64, pm1: u64, qv: u64, qm0: u64, qm1: u64) {
    dst.p.v.push(pv);
    dst.p.m.push(pm0);
    dst.p_m1.push(pm1);
    dst.q.v.push(qv);
    dst.q.m.push(qm0);
    dst.q_m1.push(qm1);
}

#[inline]
fn extend_au2_ext(dst: &mut Au2Ext, src: &Au2Ext) {
    dst.p.v.extend_from_slice(&src.p.v);
    dst.p.m.extend_from_slice(&src.p.m);
    dst.p_m1.extend_from_slice(&src.p_m1);
    dst.q.v.extend_from_slice(&src.q.v);
    dst.q.m.extend_from_slice(&src.q.m);
    dst.q_m1.extend_from_slice(&src.q_m1);
}

fn scale_int_ext_local(x: &Au2Ext, k: i128) -> Au2Ext {
    let cp = FP::from_i128(k);
    let cq = FQ::from_i128(k);
    let sp = |v: &[u64]| -> Vec<u64> { v.iter().map(|&t| FP::mul(cp, t)).collect() };
    let sq = |v: &[u64]| -> Vec<u64> { v.iter().map(|&t| FQ::mul(cq, t)).collect() };
    Au2Ext {
        p: Au { v: sp(&x.p.v), m: sp(&x.p.m) },
        q: Au { v: sq(&x.q.v), m: sq(&x.q.m) },
        p_m1: sp(&x.p_m1),
        q_m1: sq(&x.q_m1),
    }
}

fn check_layout_res(v: &[u64], runs: &[(usize, u64)]) -> Result<(), MpcError> {
    if runs.iter().try_fold(0usize, |sum, r| sum.checked_add(r.0)) != Some(v.len()) {
        return Err(MpcError::Wire(WireError::InvalidLength));
    }
    let mut at = 0;
    for &(k, bound) in runs {
        if v[at..at + k].iter().any(|&w| w >= bound) {
            return Err(MpcError::Wire(WireError::UnreducedElement));
        }
        at += k;
    }
    Ok(())
}

/// Synchronize a `try_flush()` result across all 3 custodians (1 byte/peer) so a third custodian
/// whose pairwise MAC stream was empty still aborts cleanly instead of hanging on the next round.
fn sync_flush_result(party: &mut Party, res: Result<(), MpcError>) -> Result<(), MpcError> {
    let me = party.id;
    let flag = u8::from(res.is_err());
    let mut sync = RoundFrames::default();
    let mut tkts = Vec::with_capacity(2);
    for peer in 0..3 {
        if peer != me {
            sync.send(peer, vec![flag]);
            tkts.push((peer, sync.expect(peer)));
        }
    }
    let mut replies = party.net.exchange_frames(sync, Traffic::Offline);
    res?;
    for (peer, tkt) in tkts {
        let b = replies.take(tkt);
        if b.len() != 1 {
            return Err(MpcError::Wire(WireError::InvalidLength));
        }
        if b[0] != 0 {
            return Err(MpcError::MacCheckFailed {
                me,
                peer,
                stage: party.net.stage.clone(),
                flush: party.flushes.saturating_sub(1),
            });
        }
    }
    Ok(())
}

// Also keep check_layout referenced when needed by callers.
#[allow(dead_code)]
fn _keep_check_layout_import() {
    let _ = check_layout;
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::net::Mesh;
    use dark_nonlin::turboshake::turboshake128;

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("fliop/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    #[test]
    fn ext3_fields_inverses_and_interpolation_exact() {
        let mut st = Stream::new(&[7u8; 32], "ext3/test", 0);
        for _ in 0..256 {
            let a = Ext3P::rand(&mut st);
            let b = Ext3P::rand(&mut st);
            let c = Ext3P::rand(&mut st);
            assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
            if let Some(ai) = a.inv() {
                assert_eq!(a.mul(ai), Ext3P::ONE);
            }
            let aq = Ext3Q::rand(&mut st);
            let bq = Ext3Q::rand(&mut st);
            let cq = Ext3Q::rand(&mut st);
            assert_eq!(aq.mul(bq.add(cq)), aq.mul(bq).add(aq.mul(cq)));
            if let Some(aqi) = aq.inv() {
                assert_eq!(aq.mul(aqi), Ext3Q::ONE);
            }
        }
        // Check folding polynomial identity: sum_{r=0}^{R-1} h(r) == sum U_j V_j,
        // and h(tau) == sum_b f_b(tau) g_b(tau) over random tau in Ext3P and Ext3Q.
        let m = 250usize;
        let r = 17usize;
        let up: Vec<Ext3P> = (0..m).map(|_| Ext3P::rand(&mut st)).collect();
        let vp: Vec<Ext3P> = (0..m).map(|_| Ext3P::rand(&mut st)).collect();
        let hp = eval_folding_poly(&up, &vp, r);
        let direct: Ext3P = up.iter().zip(&vp).fold(Ext3P::ZERO, |acc, (&a, &b)| acc.add(a.mul(b)));
        let sum_h: Ext3P = (0..r).fold(Ext3P::ZERO, |acc, k| acc.add(hp[k]));
        assert_eq!(direct, sum_h);
        let tau = Ext3P::rand(&mut st);
        let lh = lagrange_at(2 * r - 1, tau);
        let h_tau: Ext3P = hp.iter().zip(&lh).fold(Ext3P::ZERO, |acc, (&hk, &lk)| acc.add(hk.mul(lk)));
        let lr = lagrange_at(r, tau);
        let fu = fold_clear(&up, r, &lr);
        let fv = fold_clear(&vp, r, &lr);
        let folded: Ext3P = fu.iter().zip(&fv).fold(Ext3P::ZERO, |acc, (&a, &b)| acc.add(a.mul(b)));
        assert_eq!(h_tau, folded);

        // Verify soundness error < 2^-121 even for 50 million quadratic checks.
        assert!(fliop_soundness_error_log2(17_408 * 19) < -121.9);
        assert!(fliop_soundness_error_log2(50_000_000) < -121.9);
    }

    #[test]
    fn fliop_standalone_bits_and_products_honest_and_tamper() {
        for mode in ["honest", "flip_bit_dealer", "flip_product_dealer", "flip_eval_share", "bad_poly", "equivocate_chal"] {
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(mode, id, j) });
                        let mut p = Party::new(mesh, pair, seed(mode, id, id + 10));
                        if mode == "bad_poly" && id == 0 {
                            p.tamper = Some("fliop_bad_poly".into());
                        }
                        if mode == "equivocate_chal" && id == 1 {
                            p.tamper = Some("fliop_equivocate_chal".into());
                        }
                        let mut acc = FlIopBatchAccumulator::new();
                        let n = 512usize;
                        let dealer = 0usize;
                        let (a, b) = (1usize, 2usize);
                        let c = p.next_call();
                        let mut bits_val: Vec<u64> = (0..n).map(|i| (i & 1) as u64).collect();
                        if mode == "flip_bit_dealer" {
                            // Non-bit value `2` dealt with consistent Ext2 MACs by dealer 0.
                            bits_val[137] = 2;
                        }
                        let (bits_wire, xp, xq) = if id == dealer {
                            let mut off = Vec::new();
                            p.deal2_dealer_ext2::<FP>(b, a, c, &bits_val, &mut off);
                            p.deal2_dealer_ext2::<FQ>(b, a, c, &bits_val, &mut off);
                            p.net.exchange(vec![(a, enc_u64(&off))], &[], Traffic::Offline);
                            (Au2Ext::zeros(n), Some(bits_val.clone()), Some(bits_val.clone()))
                        } else {
                            let words = if id == a {
                                dec_words(&p.net.exchange(Vec::new(), &[dealer], Traffic::Offline).pop().unwrap()).unwrap()
                            } else {
                                Vec::new()
                            };
                            let mut pos = 0;
                            let (dp, dp1) = p.deal2_eval_ext2::<FP>(dealer, c, n, &words, &mut pos);
                            let (dq, dq1) = p.deal2_eval_ext2::<FQ>(dealer, c, n, &words, &mut pos);
                            let mut w = Au2Ext { p: dp, q: dq, p_m1: dp1, q_m1: dq1 };
                            if mode == "flip_eval_share" && id == a {
                                // Evaluator `a` flips 1 share without a valid MAC.
                                w.p.v[77] = FP::add(w.p.v[77], 1);
                            }
                            (w, None, None)
                        };
                        acc.push_bit_checks(dealer, id, &bits_wire, xp.as_deref(), xq.as_deref());

                        // Also test general product check `u_i * v_i - z_i = 0` under dealer 1.
                        let d2 = 1usize;
                        let (a2, b2) = (2usize, 0usize);
                        let c2 = p.next_call();
                        let m = 128usize;
                        let u_vals: Vec<u64> = (0..m).map(|i| (i as u64) * 7 + 3).collect();
                        let v_vals: Vec<u64> = (0..m).map(|i| (i as u64) * 11 + 5).collect();
                        let mut z_vals: Vec<u64> = u_vals.iter().zip(&v_vals).map(|(&u, &v)| FP::mul(u, v)).collect();
                        if mode == "flip_product_dealer" {
                            z_vals[42] = FP::add(z_vals[42], 1);
                        }
                        let (uw, vw, zw, ucp, vcp, ucq, vcq) = if id == d2 {
                            let mut all = u_vals.clone();
                            all.extend_from_slice(&v_vals);
                            all.extend_from_slice(&z_vals);
                            let mut off = Vec::new();
                            p.deal2_dealer_ext2::<FP>(b2, a2, c2, &all, &mut off);
                            p.deal2_dealer_ext2::<FQ>(b2, a2, c2, &all, &mut off);
                            p.net.exchange(vec![(a2, enc_u64(&off))], &[], Traffic::Offline);
                            (Au2Ext::zeros(m), Au2Ext::zeros(m), Au2Ext::zeros(m), Some(u_vals.clone()), Some(v_vals.clone()), Some(u_vals), Some(v_vals))
                        } else {
                            let words = if id == a2 {
                                dec_words(&p.net.exchange(Vec::new(), &[d2], Traffic::Offline).pop().unwrap()).unwrap()
                            } else {
                                Vec::new()
                            };
                            let mut pos = 0;
                            let (dp, dp1) = p.deal2_eval_ext2::<FP>(d2, c2, 3 * m, &words, &mut pos);
                            let (dq, dq1) = p.deal2_eval_ext2::<FQ>(d2, c2, 3 * m, &words, &mut pos);
                            let slice = |lo: usize, hi: usize| Au2Ext {
                                p: dp.range(lo..hi),
                                q: dq.range(lo..hi),
                                p_m1: dp1[lo..hi].to_vec(),
                                q_m1: dq1[lo..hi].to_vec(),
                            };
                            (slice(0, m), slice(m, 2 * m), slice(2 * m, 3 * m), None, None, None, None)
                        };
                        let neg_z = scale_int_ext_local(&zw, -1);
                        acc.push_product_checks(d2, id, &uw, &vw, &neg_z, 1, ucp.as_deref(), vcp.as_deref(), ucq.as_deref(), vcq.as_deref());

                        acc.verify(&mut p)
                    })
                })
                .collect();
            let res: Vec<Result<FlIopVerifyStats, MpcError>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            match mode {
                "honest" => {
                    for r in &res {
                        let stats = r.as_ref().expect("honest FLIOP must succeed");
                        assert_eq!(stats.quadratic_checks, 512 + 128);
                        assert!(stats.soundness_error_log2 < -121.0);
                    }
                }
                "flip_bit_dealer" | "bad_poly" => {
                    assert!(
                        matches!(res[1], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                            && matches!(res[2], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                            && matches!(res[0], Err(MpcError::UnattributedAbort { .. })),
                        "{mode}: expected evaluators IdentifiableAbort(0) and dealer UnattributedAbort, got {res:?}"
                    );
                }
                "flip_product_dealer" => {
                    assert!(
                        matches!(res[0], Err(MpcError::IdentifiableAbort { culprit: 1, .. }))
                            && matches!(res[2], Err(MpcError::IdentifiableAbort { culprit: 1, .. }))
                            && matches!(res[1], Err(MpcError::UnattributedAbort { .. })),
                        "{mode}: expected evaluators IdentifiableAbort(1) and dealer UnattributedAbort, got {res:?}"
                    );
                }
                "flip_eval_share" => {
                    assert!(
                        res.iter().any(|r| matches!(r, Err(MpcError::MacCheckFailed { .. }))),
                        "{mode}: expected MacCheckFailed, got {res:?}"
                    );
                }
                "equivocate_chal" => {
                    assert!(
                        res.iter().all(|r| matches!(r, Err(MpcError::UnattributedAbort { .. }))),
                        "{mode}: expected UnattributedAbort on all 3 custodians, got {res:?}"
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn fliop_grief_repellence_corrupt_p2_bitflip_and_hearsay_never_blames_honest() {
        for attack in [
            "fliop_equivocate_chal_b",
            "fliop_equivocate_tau_b",
            "fliop_false_accuse_status",
            "fliop_false_accuse_status_2byte",
        ] {
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] =
                            std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(attack, id, j) });
                        let mut p = Party::new(mesh, pair, seed(attack, id, id + 10));
                        // Corrupt P_2 tries to frame honest P_0 or honest P_1!
                        if id == 2 {
                            p.tamper = Some(attack.into());
                        }
                        let mut acc = FlIopBatchAccumulator::new();
                        let n = 256usize;
                        let dealer = 0usize;
                        let (a, b) = (1usize, 2usize);
                        let c = p.next_call();
                        let bits_val: Vec<u64> = (0..n).map(|i| (i & 1) as u64).collect();
                        let (bits_wire, xp, xq) = if id == dealer {
                            let mut off = Vec::new();
                            p.deal2_dealer_ext2::<FP>(b, a, c, &bits_val, &mut off);
                            p.deal2_dealer_ext2::<FQ>(b, a, c, &bits_val, &mut off);
                            p.net.exchange(vec![(a, enc_u64(&off))], &[], Traffic::Offline);
                            (Au2Ext::zeros(n), Some(bits_val.clone()), Some(bits_val.clone()))
                        } else {
                            let words = if id == a {
                                dec_words(&p.net.exchange(Vec::new(), &[dealer], Traffic::Offline).pop().unwrap())
                                    .unwrap()
                            } else {
                                Vec::new()
                            };
                            let mut pos = 0;
                            let (dp, dp1) = p.deal2_eval_ext2::<FP>(dealer, c, n, &words, &mut pos);
                            let (dq, dq1) = p.deal2_eval_ext2::<FQ>(dealer, c, n, &words, &mut pos);
                            (Au2Ext { p: dp, q: dq, p_m1: dp1, q_m1: dq1 }, None, None)
                        };
                        acc.push_bit_checks(dealer, id, &bits_wire, xp.as_deref(), xq.as_deref());
                        acc.verify(&mut p)
                    })
                })
                .collect();
            let res: Vec<Result<FlIopVerifyStats, MpcError>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            assert!(
                res.iter().all(Result::is_err),
                "attack {attack}: all custodians must abort cleanly, got {res:?}"
            );
            for (party_idx, outcome) in res.iter().enumerate() {
                if let Err(MpcError::IdentifiableAbort { culprit, .. }) = outcome {
                    assert!(
                        *culprit != 0 && *culprit != 1,
                        "attack {attack}: custodian {party_idx} falsely convicted honest party {culprit}! ({res:?})"
                    );
                }
            }
            match attack {
                "fliop_equivocate_chal_b" | "fliop_equivocate_tau_b" => {
                    assert!(
                        matches!(
                            res[0],
                            Err(MpcError::UnattributedAbort { kind: AbortKind::DisputedPair(1, 2), .. })
                        ),
                        "attack {attack}: dealer P_0 must report DisputedPair(1, 2), got {:?}",
                        res[0]
                    );
                    assert!(
                        matches!(
                            res[1],
                            Err(MpcError::UnattributedAbort { kind: AbortKind::PeerSyncAbort { reporter: 0 }, .. })
                        ),
                        "attack {attack}: honest P_1 must report PeerSyncAbort(0), got {:?}",
                        res[1]
                    );
                }
                "fliop_false_accuse_status" => {
                    assert!(
                        matches!(
                            res[0],
                            Err(MpcError::UnattributedAbort { kind: AbortKind::PeerSyncAbort { reporter: 2 }, .. })
                        ) && matches!(
                            res[1],
                            Err(MpcError::UnattributedAbort { kind: AbortKind::PeerSyncAbort { reporter: 2 }, .. })
                        ),
                        "attack {attack}: honest P_0 & P_1 must report PeerSyncAbort(2), got {res:?}"
                    );
                }
                "fliop_false_accuse_status_2byte" => {
                    assert!(
                        matches!(res[0], Err(MpcError::Wire(WireError::InvalidLength)))
                            && matches!(res[1], Err(MpcError::Wire(WireError::InvalidLength))),
                        "attack {attack}: malformed 2-byte [1, 0] status frame must be rejected as InvalidLength, got {res:?}"
                    );
                }
                _ => unreachable!(),
            }
        }
    }

    #[test]
    fn fliop_zero_stride_dot_product_enforces_linear_zeros() {
        for nonzero in [false, true] {
            let tag = if nonzero { "zero_stride_bad" } else { "zero_stride_ok" };
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] =
                            std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(tag, id, j) });
                        let mut p = Party::new(mesh, pair, seed(tag, id, id + 10));
                        let mut acc = FlIopBatchAccumulator::new();
                        let dealer = 0usize;
                        let (a, b) = (1usize, 2usize);
                        let c = p.next_call();
                        let batch = 4usize;
                        let mut lin_vals = vec![0u64; batch];
                        if nonzero {
                            lin_vals[1] = 1;
                        }
                        let lin_wire = if id == dealer {
                            let mut off = Vec::new();
                            p.deal2_dealer_ext2::<FP>(b, a, c, &lin_vals, &mut off);
                            p.deal2_dealer_ext2::<FQ>(b, a, c, &lin_vals, &mut off);
                            p.net.exchange(vec![(a, enc_u64(&off))], &[], Traffic::Offline);
                            Au2Ext::zeros(batch)
                        } else {
                            let words = if id == a {
                                dec_words(&p.net.exchange(Vec::new(), &[dealer], Traffic::Offline).pop().unwrap())
                                    .unwrap()
                            } else {
                                Vec::new()
                            };
                            let mut pos = 0;
                            let (dp, dp1) = p.deal2_eval_ext2::<FP>(dealer, c, batch, &words, &mut pos);
                            let (dq, dq1) = p.deal2_eval_ext2::<FQ>(dealer, c, batch, &words, &mut pos);
                            Au2Ext { p: dp, q: dq, p_m1: dp1, q_m1: dq1 }
                        };
                        let empty_wire = Au2Ext::default();
                        let empty_clear: &[u64] = &[];
                        let clear_opt = (id == dealer).then_some(empty_clear);
                        acc.push_dot_product_checks(
                            dealer,
                            id,
                            0,
                            &empty_wire,
                            &empty_wire,
                            &lin_wire,
                            1,
                            clear_opt,
                            clear_opt,
                            clear_opt,
                            clear_opt,
                        );
                        acc.verify(&mut p)
                    })
                })
                .collect();
            let res: Vec<Result<FlIopVerifyStats, MpcError>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            if !nonzero {
                for r in &res {
                    let stats = r.as_ref().expect("stride=0 with zero lin must pass");
                    assert_eq!(stats.quadratic_checks, 0);
                    assert_eq!(stats.linear_checks, 4);
                }
            } else {
                assert!(
                    matches!(res[1], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                        && matches!(res[2], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                        && matches!(res[0], Err(MpcError::UnattributedAbort { .. })),
                    "stride=0 with nonzero lin must convict dealer 0 instead of silently passing, got {res:?}"
                );
            }
        }
    }
}
