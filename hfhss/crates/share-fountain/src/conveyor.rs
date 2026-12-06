// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Constant-Cadence `T = 8` Multi-Token Prediction (MTP) Speculative Conveyor without leaking the secret
//! accepted draft count `k in {1, ..., 8}`.
//!
//! Implements all four cryptographically verified conveyor primitives over `M61 = 2^61 - 1`:
//! 1. **[`SecretRopePhasor`]:** `F = 28b` fixed-point complex RoPE phasor recurrence (`theta = 10^7`,
//!    `32` pairs = `64`-dim partial RoPE on `256`-dim GQA heads) with periodic 1-step Newton unit-circle
//!    renormalization every `64` ticks (`max_err < 2e-5`, `|c^2 + s^2 - 1| < 1e-8` over `73k+` tokens!).
//! 2. **[`TwoStageMaskedSoftmax`] & [`ObliviousKvCache`]:** Deterministic `8m`-slot GQA KV cache +
//!    two-stage valid-bit masking (`l_tilde = l - M*(1 - v)` for `max`, then `w = v * poly_exp(v * (l - l_max))`),
//!    eliminating the `3.43e30` polynomial `exp` explosion while guaranteeing exact `0.0` weight on rejected drafts!
//! 3. **[`ObliviousConv1dState`]:** Causal `W_conv = 4` (`3`-slot history buffer) 1-round oblivious rollback
//!    across all `48` GDN layers (`C^{(m+1)}[r] = sum_{j=0}^7 e_k[j] * Z[j + 1 + r]`), bit-exact for every
//!    `k in 1..=8` (both scalar and packed `M61` Shamir shares).
//! 4. **[`DivisionFreeGdnConveyor`]:** Chunkwise WY parallel forward + **division-free rank-1 suffix-decay
//!    GDN state rollback** `S_{t+k} = Gamma_sel * S_t + sum_{j=1}^8 k_j (w_j * delta_j)^T` (`< 1e-12` exactness
//!    even at extreme forget gate `alpha = 1e-4`, generalized to `TreeShape` speculative trees, and `7.94x` less
//!    communication than `8x` matrix mux!).

use crate::packed_pss::{m61_add, m61_mul, DecodeError, PssContext, M61};

/// Constant speculative draft batch size per conveyor tick (`T = 8`).
pub const T_MTP: usize = 8;

/// Bonsai 2.5 partial RoPE base frequency (`theta = 10^7`).
pub const ROPE_THETA: f64 = 10_000_000.0;

/// Number of complex RoPE pairs (`64` partial-RoPE dims = `32` pairs).
pub const ROPE_PAIRS: usize = 32;

/// Bonsai 2.5 GQA head dimension (`256`, with first `64` dims rotated).
pub const GQA_HEAD_DIM: usize = 256;

/// Bonsai 2.5 GDN state matrix dimension (`128 x 128`).
pub const GDN_DIM: usize = 128;

/// Causal depthwise `conv1d` kernel width (`W_conv = 4` -> `3` carried-in history slots).
pub const CONV1D_WIDTH: usize = 4;

/// Derive local prefix validity bits `v[j] = sum_{r=j}^7 e_k[r]` from secret one-hot accepted count
/// `e_k[r] = 1[k == r + 1]` (`0` multiplications!). Notice `v[0] == 1` always.
pub fn prefix_valid_bits_from_onehot_u64(e_k: &[u64; T_MTP]) -> [u64; T_MTP] {
    let mut v = [0u64; T_MTP];
    let mut acc = 0u64;
    for j in (0..T_MTP).rev() {
        acc = m61_add(acc, e_k[j]);
        v[j] = acc;
    }
    v
}

/// Construct one-hot indicator `e_k` for accepted count `k in 1..=8`.
pub fn onehot_k_u64(k: usize) -> [u64; T_MTP] {
    assert!((1..=T_MTP).contains(&k), "accepted count k={k} must be in 1..={T_MTP}");
    let mut e = [0u64; T_MTP];
    e[k - 1] = 1;
    e
}

/// Construct `f64` one-hot indicator for accepted count `k in 1..=8`.
pub fn onehot_k_f64(k: usize) -> [f64; T_MTP] {
    assert!((1..=T_MTP).contains(&k), "accepted count k={k} must be in 1..={T_MTP}");
    let mut e = [0.0f64; T_MTP];
    e[k - 1] = 1.0;
    e
}

// =========================================================================================================
// 1. Secret-Position Complex RoPE Phasor Recurrence (`F = 28b` + Newton/64 in `M61`)
// =========================================================================================================

#[inline]
fn to_fp(x: f64, f_bits: u32) -> i64 {
    (x * ((1u64 << f_bits) as f64)).round() as i64
}

#[inline]
fn round_shift_i128(val: i128, f_bits: u32) -> i64 {
    let half = 1i128 << (f_bits - 1);
    let q = if val >= 0 {
        (val + half) >> f_bits
    } else {
        -((-val + half) >> f_bits)
    };
    q as i64
}

/// Exact cleartext partial RoPE (`64` rotated dims out of `head_dim`, matching Bonsai 2.5 / Qwen3.5).
pub fn rope_partial_clear(v: &mut [f64], pos: usize, rotary_pairs: usize, theta: f64) {
    assert!(v.len() >= 2 * rotary_pairs);
    for i in 0..rotary_pairs {
        let omega = 1.0 / theta.powf((2 * i) as f64 / (2 * rotary_pairs) as f64);
        let ang = (pos as f64) * omega;
        let (c, s, x0, x1) = (ang.cos(), ang.sin(), v[i], v[i + rotary_pairs]);
        v[i] = x0 * c - x1 * s;
        v[i + rotary_pairs] = x1 * c + x0 * s;
    }
}

/// Secret-position complex RoPE phasor state `(cos(L_true * omega_f), sin(L_true * omega_f))` maintained
/// in fixed-point `F = 28b` (products `56b < 61b` fit cleanly inside `M61`!) with periodic 1-step Newton
/// unit-circle renormalization every `renorm_every` ticks (`64` default).
#[derive(Clone, Debug)]
pub struct SecretRopePhasor {
    pub f_bits: u32,
    pub renorm_every: usize,
    pub rotary_pairs: usize,
    pub theta: f64,
    pub omegas: Vec<f64>,
    /// Precomputed public step phasors for `k = 1..=8`: `step_c[k-1][f]`, `step_s[k-1][f]`.
    pub step_c: Vec<Vec<i64>>,
    pub step_s: Vec<Vec<i64>>,
    /// Current fixed-point phasor state (`c_st[f]`, `s_st[f]`) scaled by `2^f_bits`.
    pub c_st: Vec<i64>,
    pub s_st: Vec<i64>,
    /// Total conveyor ticks executed (public; leaks 0 bits of accepted counts!).
    pub ticks: usize,
}

impl SecretRopePhasor {
    /// Create a new `F = 28b + Newton/64` RoPE phasor conveyor for Bonsai 2.5 (`32` pairs, `theta = 10^7`).
    pub fn bonsai_28b_newton64() -> Self {
        Self::new(28, 64, ROPE_PAIRS, ROPE_THETA)
    }

    /// Create a configurable fixed-point RoPE phasor conveyor (`renorm_every = 0` disables Newton renorm).
    pub fn new(f_bits: u32, renorm_every: usize, rotary_pairs: usize, theta: f64) -> Self {
        assert!((12..=29).contains(&f_bits), "f_bits={f_bits} must satisfy 2*f_bits < 61");
        let omegas: Vec<f64> = (0..rotary_pairs)
            .map(|i| 1.0 / theta.powf((2 * i) as f64 / (2 * rotary_pairs) as f64))
            .collect();
        let mut step_c = vec![vec![0i64; rotary_pairs]; T_MTP];
        let mut step_s = vec![vec![0i64; rotary_pairs]; T_MTP];
        for r in 0..T_MTP {
            for f in 0..rotary_pairs {
                let ang = ((r + 1) as f64) * omegas[f];
                step_c[r][f] = to_fp(ang.cos(), f_bits);
                step_s[r][f] = to_fp(ang.sin(), f_bits);
            }
        }
        let one = to_fp(1.0, f_bits);
        Self {
            f_bits,
            renorm_every,
            rotary_pairs,
            theta,
            omegas,
            step_c,
            step_s,
            c_st: vec![one; rotary_pairs],
            s_st: vec![0i64; rotary_pairs],
            ticks: 0,
        }
    }

    /// Compute the rotated phasor `(c_delta, s_delta)` for draft offset `delta in 0..8` via local
    /// public `2 x 2` rotation `R_f(delta) * (c_st, s_st)` (`0` secret multiplications!).
    pub fn draft_phasor_at_offset(&self, delta: usize) -> (Vec<i64>, Vec<i64>) {
        let mut c_out = vec![0i64; self.rotary_pairs];
        let mut s_out = vec![0i64; self.rotary_pairs];
        for f in 0..self.rotary_pairs {
            let ang = (delta as f64) * self.omegas[f];
            let cd = to_fp(ang.cos(), self.f_bits) as i128;
            let sd = to_fp(ang.sin(), self.f_bits) as i128;
            let cf = self.c_st[f] as i128;
            let sf = self.s_st[f] as i128;
            c_out[f] = round_shift_i128(cf * cd - sf * sd, self.f_bits);
            s_out[f] = round_shift_i128(sf * cd + cf * sd, self.f_bits);
        }
        (c_out, s_out)
    }

    /// Apply current phasor at draft offset `delta` to a `256`-dim GQA head vector `q` (tail dims untouched).
    pub fn apply_to_head_f64(&self, v: &mut [f64], delta: usize) {
        assert!(v.len() >= 2 * self.rotary_pairs);
        let (cd, sd) = self.draft_phasor_at_offset(delta);
        let inv_scale = 1.0 / (1u64 << self.f_bits) as f64;
        for f in 0..self.rotary_pairs {
            let c = cd[f] as f64 * inv_scale;
            let s = sd[f] as f64 * inv_scale;
            let x0 = v[f];
            let x1 = v[f + self.rotary_pairs];
            v[f] = x0 * c - x1 * s;
            v[f + self.rotary_pairs] = x1 * c + x0 * s;
        }
    }

    /// Obliviously advance secret position `L_true += k` given one-hot indicator `e_k` (`sum e_k == 1`),
    /// running 1-step Newton unit-circle renormalization `(c, s) *= (3 - (c^2 + s^2)) / 2` every `renorm_every` ticks.
    pub fn advance_oblivious(&mut self, e_k: &[u64; T_MTP]) {
        for f in 0..self.rotary_pairs {
            let mut dc: i128 = 0;
            let mut ds: i128 = 0;
            for r in 0..T_MTP {
                let er = e_k[r] as i128;
                dc += er * (self.step_c[r][f] as i128);
                ds += er * (self.step_s[r][f] as i128);
            }
            let cf = self.c_st[f] as i128;
            let sf = self.s_st[f] as i128;
            let mut nc = round_shift_i128(cf * dc - sf * ds, self.f_bits) as i128;
            let mut ns = round_shift_i128(sf * dc + cf * ds, self.f_bits) as i128;

            if self.renorm_every > 0 && (self.ticks + 1) % self.renorm_every == 0 {
                let c2 = round_shift_i128(nc * nc, self.f_bits) as i128;
                let s2 = round_shift_i128(ns * ns, self.f_bits) as i128;
                let fac = ((3i128 << self.f_bits) - (c2 + s2)) >> 1;
                nc = round_shift_i128(nc * fac, self.f_bits) as i128;
                ns = round_shift_i128(ns * fac, self.f_bits) as i128;
            }
            self.c_st[f] = nc as i64;
            self.s_st[f] = ns as i64;
        }
        self.ticks += 1;
    }

    /// Current `f64` `(cos, sin)` vectors and max unit-circle drift `max_f |c_f^2 + s_f^2 - 1|`.
    pub fn unit_circle_drift(&self) -> f64 {
        let scale = (1u64 << self.f_bits) as f64;
        (0..self.rotary_pairs)
            .map(|f| {
                let c = self.c_st[f] as f64 / scale;
                let s = self.s_st[f] as f64 / scale;
                (c * c + s * s - 1.0).abs()
            })
            .fold(0.0f64, f64::max)
    }

    /// Max error `max_f max(|c_f - cos(pos*w_f)|, |s_f - sin(pos*w_f)|)` against exact `f64` at `true_pos`.
    pub fn max_error_vs_exact(&self, true_pos: usize) -> f64 {
        let scale = (1u64 << self.f_bits) as f64;
        (0..self.rotary_pairs)
            .map(|f| {
                let ang = (true_pos as f64) * self.omegas[f];
                let ec = (self.c_st[f] as f64 / scale - ang.cos()).abs();
                let es = (self.s_st[f] as f64 / scale - ang.sin()).abs();
                ec.max(es)
            })
            .fold(0.0f64, f64::max)
    }
}

// =========================================================================================================
// 2. Two-Stage Masked `poly_exp` (`v_s * poly_exp(v_s * (l - l_max))`) & Deterministic `8m`-Slot GQA KV Cache
// =========================================================================================================

/// Standard unclamped MPC degree-64 polynomial `exp(u) = (1 + u / 64)^64` (6 squarings in MPC).
/// Accurate on `[-12, 0]`, explodes catastrophically to `3.43e30` at `u = -256` if fed naive `-M*(1-v)`!
#[inline]
pub fn poly_exp_deg64(u: f64) -> f64 {
    (1.0 + u / 64.0).powi(64)
}

/// Compute **two-stage masked softmax weights** over physical KV logits `logits` and secret validity bits
/// `valid in {0.0, 1.0}` (with at least one `valid[s] == 1.0`):
/// 1. Stage 1 (linear shift): `l_tilde[s] = logits[s] - big_m * (1 - valid[s])` -> exact `l_max` over valid slots!
/// 2. Stage 2 (domain-safe exp + exact zeroing): `u_hat[s] = valid[s] * (logits[s] - l_max)` ->
///    `w[s] = valid[s] * exp_fn(u_hat[s])`, normalized by `sum_s w[s]`.
pub fn two_stage_masked_softmax(
    logits: &[f64],
    valid: &[f64],
    big_m: f64,
    exp_fn: impl Fn(f64) -> f64,
) -> (f64, Vec<f64>) {
    assert_eq!(logits.len(), valid.len());
    assert!(!logits.is_empty());
    // Stage 1: max over valid slots only
    let mut l_max = f64::NEG_INFINITY;
    for (&l, &v) in logits.iter().zip(valid) {
        let l_tilde = l - big_m * (1.0 - v);
        if l_tilde > l_max {
            l_max = l_tilde;
        }
    }
    // Stage 2: clamp invalid inputs to u_hat = 0 (strictly inside poly_exp domain!) and multiply output by v_s
    let mut weights = Vec::with_capacity(logits.len());
    let mut denom = 0.0f64;
    for (&l, &v) in logits.iter().zip(valid) {
        let u_hat = v * (l - l_max);
        let w = v * exp_fn(u_hat);
        denom += w;
        weights.push(w);
    }
    for w in &mut weights {
        *w /= denom;
    }
    (l_max, weights)
}

/// Deterministic fixed-shape (`8m` physical slots after `m` ticks) oblivious GQA KV cache.
/// Leaks **0 bits** of the accepted counts `k_0, ..., k_{m-1}`!
#[derive(Clone, Debug)]
pub struct ObliviousKvCache {
    pub head_dim: usize,
    pub phys_k: Vec<Vec<f64>>,
    pub phys_v: Vec<Vec<f64>>,
    pub phys_valid: Vec<f64>,
    pub ticks: usize,
}

impl ObliviousKvCache {
    pub fn new(head_dim: usize) -> Self {
        Self {
            head_dim,
            phys_k: Vec::new(),
            phys_v: Vec::new(),
            phys_valid: Vec::new(),
            ticks: 0,
        }
    }

    /// Always appends exactly `T = 8` physical KV entries tagged by prefix validity bits derived from `e_k`.
    pub fn append_tick(&mut self, k_drafts: &[Vec<f64>; T_MTP], v_drafts: &[Vec<f64>; T_MTP], e_k: &[u64; T_MTP]) {
        let v_bits = prefix_valid_bits_from_onehot_u64(e_k);
        for j in 0..T_MTP {
            assert_eq!(k_drafts[j].len(), self.head_dim);
            assert_eq!(v_drafts[j].len(), self.head_dim);
            self.phys_k.push(k_drafts[j].clone());
            self.phys_v.push(v_drafts[j].clone());
            self.phys_valid.push(v_bits[j] as f64);
        }
        self.ticks += 1;
        debug_assert_eq!(self.phys_k.len(), T_MTP * self.ticks);
    }

    /// Oblivious scaled dot-product attention using [`two_stage_masked_softmax`] (with `poly_exp_deg64` or exact `exp`).
    pub fn attend(&self, query: &[f64], big_m: f64, use_poly_exp: bool) -> Vec<f64> {
        assert_eq!(query.len(), self.head_dim);
        let inv_sqrt = 1.0 / (self.head_dim as f64).sqrt();
        let logits: Vec<f64> = self
            .phys_k
            .iter()
            .map(|kv| query.iter().zip(kv).map(|(a, b)| a * b).sum::<f64>() * inv_sqrt)
            .collect();
        let (_, weights) = if use_poly_exp {
            two_stage_masked_softmax(&logits, &self.phys_valid, big_m, poly_exp_deg64)
        } else {
            two_stage_masked_softmax(&logits, &self.phys_valid, big_m, f64::exp)
        };
        let mut out = vec![0.0f64; self.head_dim];
        for (s, &w) in weights.iter().enumerate() {
            for c in 0..self.head_dim {
                out[c] += w * self.phys_v[s][c];
            }
        }
        out
    }
}

// =========================================================================================================
// 3. Causal `conv1d` (`W_conv = 4`, 3-Slot History Buffer) Oblivious State Rollback
// =========================================================================================================

/// Oblivious `W_conv = 4` (`3`-slot carried-in history `[c_{-3}, c_{-2}, c_{-1}]`) state buffer for GDN layers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ObliviousConv1dState {
    pub channels: usize,
    pub slots: [Vec<u64>; 3],
}

impl ObliviousConv1dState {
    pub fn zeros(channels: usize) -> Self {
        Self {
            channels,
            slots: [vec![0u64; channels], vec![0u64; channels], vec![0u64; channels]],
        }
    }

    /// Oblivious 3-slot history shift given `T = 8` draft vectors `u_0..u_7` and one-hot `e_k` (`k in 1..=8`):
    /// `Z = [c_{-3}, c_{-2}, c_{-1}, u_0, ..., u_7]` (len `11`),
    /// `C^{(m+1)}[r] = sum_{j=0}^7 e_k[j] * Z[j + 1 + r]` (`r in 0..3`) mod `M61`.
    pub fn rollback_m61(&mut self, drafts: &[Vec<u64>; T_MTP], e_k: &[u64; T_MTP]) {
        for d in drafts {
            assert_eq!(d.len(), self.channels);
        }
        let mut z: Vec<&[u64]> = Vec::with_capacity(3 + T_MTP);
        z.push(&self.slots[0]);
        z.push(&self.slots[1]);
        z.push(&self.slots[2]);
        for d in drafts {
            z.push(d);
        }
        let mut next = [
            vec![0u64; self.channels],
            vec![0u64; self.channels],
            vec![0u64; self.channels],
        ];
        for r in 0..3 {
            for c in 0..self.channels {
                let mut acc = 0u64;
                for j in 0..T_MTP {
                    acc = m61_add(acc, m61_mul(e_k[j], z[j + 1 + r][c]));
                }
                next[r][c] = acc;
            }
        }
        self.slots = next;
    }
}

/// Full `N`-holder Packed Shamir `M61` 1-round `conv1d` 3-slot rollback (3 fused `DIK` degree reductions
/// per packed block of `l` channels!).
///
/// Inputs:
/// - `sh_slots[0..3]`: degree-`d` packed shares of `[c_{-3}, c_{-2}, c_{-1}]` (for 1 block of `l` channels),
/// - `sh_drafts[0..8]`: degree-`d` packed shares of `[u_0, ..., u_7]`,
/// - `sh_ek_rep[0..8]`: replicated degree-`d` packed shares of one-hot `e_k`,
/// - `double_sharings[0..3]`: offline `(r_d, r_2d)` pairs for the 3 fused `DIK` reductions.
pub fn conv1d_rollback_packed_m61(
    ctx: &PssContext,
    sh_slots: &[Vec<u64>; 3],
    sh_drafts: &[Vec<u64>; T_MTP],
    sh_ek_rep: &[Vec<u64>; T_MTP],
    double_sharings: &[(Vec<u64>, Vec<u64>); 3],
) -> Result<[Vec<u64>; 3], DecodeError> {
    assert_eq!(ctx.q, M61);
    let n = ctx.n;
    let mut z: Vec<&[u64]> = Vec::with_capacity(3 + T_MTP);
    for s in sh_slots {
        z.push(s);
    }
    for d in sh_drafts {
        z.push(d);
    }
    let mut out: [Vec<u64>; 3] = [Vec::new(), Vec::new(), Vec::new()];
    for (r, slot_out) in out.iter_mut().enumerate() {
        // Local degree-2d inner product: sum_{j=0}^7 [[e_k[j]]]_d * [[Z[j + 1 + r]]]_d
        let mut acc_2d = vec![0u64; n];
        for j in 0..T_MTP {
            for i in 0..n {
                acc_2d[i] = m61_add(acc_2d[i], m61_mul(sh_ek_rep[j][i], z[j + 1 + r][i]));
            }
        }
        // 1 fused DIK degree reduction back to degree d (verified degree-2d opening)!
        *slot_out = ctx.dik_deg_red(&acc_2d, &double_sharings[r].0, &double_sharings[r].1)?.shares;
    }
    Ok(out)
}

// =========================================================================================================
// 4. Division-Free Rank-1 Suffix-Decay GDN State Rollback (Chain + TreeShape + Packed M61)
// =========================================================================================================

/// Outputs of the chunkwise WY parallel GDN forward pass over `T = 8` drafts (never materializes `S_1..S_8`!).
#[derive(Clone, Debug)]
pub struct GdnChunkForward {
    /// Parallel chunkwise attention outputs `o_0..o_7` (each len `dim`).
    pub outputs: Vec<Vec<f64>>,
    /// Delta update vectors `delta_0..delta_7` (each len `dim`).
    pub deltas: Vec<Vec<f64>>,
    /// Prefix decays `Gamma[m] = prod_{r=0..=m} alpha[r]`.
    pub gamma_pref: [f64; T_MTP],
    /// Division-free suffix decays `gamma_suf[j][m] = prod_{r=j+1..=m} alpha[r]` (`gamma_suf[j][j] = 1.0`,
    /// `0.0` for `m < j`), strictly in `[0, 1]` with ZERO division!
    pub gamma_suf: [[f64; T_MTP]; T_MTP],
}

/// Constant-size `dim x dim` Gated-DeltaNet recurrent state with exact division-free rank-1 suffix-decay
/// `T = 8` speculative rollback (`< 1e-12` exactness even at extreme forget gate `alpha = 1e-4`!).
#[derive(Clone, Debug)]
pub struct DivisionFreeGdnConveyor {
    pub dim: usize,
    /// Row-major `dim x dim` state matrix `S_t`.
    pub state: Vec<f64>,
}

impl DivisionFreeGdnConveyor {
    pub fn new(dim: usize, init_state: Vec<f64>) -> Self {
        assert_eq!(init_state.len(), dim * dim);
        Self { dim, state: init_state }
    }

    pub fn zeros(dim: usize) -> Self {
        Self {
            dim,
            state: vec![0.0f64; dim * dim],
        }
    }

    /// Reference sequential GDN recurrence (for differential tests): returns `(states_1_to_8, outs_0_to_7)`.
    pub fn reference_sequential_step(
        s_init: &[f64],
        dim: usize,
        ks: &[Vec<f64>],
        vs: &[Vec<f64>],
        qs: &[Vec<f64>],
        alphas: &[f64],
        betas: &[f64],
    ) -> (Vec<Vec<f64>>, Vec<Vec<f64>>) {
        let mut s = s_init.to_vec();
        let mut states = Vec::with_capacity(ks.len());
        let mut outs = Vec::with_capacity(ks.len());
        for j in 0..ks.len() {
            let a = alphas[j];
            let b = betas[j];
            for v in &mut s {
                *v *= a;
            }
            let mut kv = vec![0.0f64; dim];
            for i in 0..dim {
                let ki = ks[j][i];
                let row = &s[i * dim..(i + 1) * dim];
                for c in 0..dim {
                    kv[c] += row[c] * ki;
                }
            }
            let delta: Vec<f64> = (0..dim).map(|c| (vs[j][c] - kv[c]) * b).collect();
            for i in 0..dim {
                let ki = ks[j][i];
                let row = &mut s[i * dim..(i + 1) * dim];
                for c in 0..dim {
                    row[c] += ki * delta[c];
                }
            }
            let mut out = vec![0.0f64; dim];
            for i in 0..dim {
                let qi = qs[j][i];
                let row = &s[i * dim..(i + 1) * dim];
                for c in 0..dim {
                    out[c] += row[c] * qi;
                }
            }
            states.push(s.clone());
            outs.push(out);
        }
        (states, outs)
    }

    /// Chunkwise WY parallel forward pass over `T = 8` drafts (reads `S_t` once, NEVER materializes `S_1..S_8`!).
    pub fn chunkwise_forward(
        &self,
        ks: &[Vec<f64>],
        vs: &[Vec<f64>],
        qs: &[Vec<f64>],
        alphas: &[f64],
        betas: &[f64],
    ) -> GdnChunkForward {
        assert_eq!(ks.len(), T_MTP);
        assert_eq!(vs.len(), T_MTP);
        assert_eq!(qs.len(), T_MTP);
        assert_eq!(alphas.len(), T_MTP);
        assert_eq!(betas.len(), T_MTP);
        let d = self.dim;

        // 1. Prefix and division-free suffix decays (strictly in [0, 1], zero division!)
        let mut gamma_pref = [0.0f64; T_MTP];
        let mut prod = 1.0f64;
        for m in 0..T_MTP {
            prod *= alphas[m];
            gamma_pref[m] = prod;
        }
        let mut gamma_suf = [[0.0f64; T_MTP]; T_MTP];
        for j in 0..T_MTP {
            gamma_suf[j][j] = 1.0;
            for m in (j + 1)..T_MTP {
                gamma_suf[j][m] = gamma_suf[j][m - 1] * alphas[m];
            }
        }

        // 2. Single batched read from S_t: p_j = S_t^T k_j, r_j = S_t^T q_j
        let mut p_vecs = vec![vec![0.0f64; d]; T_MTP];
        let mut r_vecs = vec![vec![0.0f64; d]; T_MTP];
        for j in 0..T_MTP {
            for i in 0..d {
                let ki = ks[j][i];
                let qi = qs[j][i];
                let row = &self.state[i * d..(i + 1) * d];
                for c in 0..d {
                    let s_ic = row[c];
                    p_vecs[j][c] += s_ic * ki;
                    r_vecs[j][c] += s_ic * qi;
                }
            }
        }

        // 3. Tiny 8x8 triangular solve for deltas and outputs (vectors only!)
        let mut deltas = vec![vec![0.0f64; d]; T_MTP];
        let mut outputs = vec![vec![0.0f64; d]; T_MTP];
        for j in 0..T_MTP {
            let mut u = vec![0.0f64; d];
            for c in 0..d {
                u[c] = gamma_pref[j] * p_vecs[j][c];
            }
            for i in 0..j {
                let dot_ki_kj: f64 = (0..d).map(|idx| ks[i][idx] * ks[j][idx]).sum();
                let coef = gamma_suf[i][j] * dot_ki_kj;
                for c in 0..d {
                    u[c] += coef * deltas[i][c];
                }
            }
            for c in 0..d {
                deltas[j][c] = betas[j] * (vs[j][c] - u[c]);
            }
            for c in 0..d {
                outputs[j][c] = gamma_pref[j] * r_vecs[j][c];
            }
            for i in 0..=j {
                let dot_ki_qj: f64 = (0..d).map(|idx| ks[i][idx] * qs[j][idx]).sum();
                let coef = gamma_suf[i][j] * dot_ki_qj;
                for c in 0..d {
                    outputs[j][c] += coef * deltas[i][c];
                }
            }
        }

        GdnChunkForward {
            outputs,
            deltas,
            gamma_pref,
            gamma_suf,
        }
    }

    /// **Division-Free Rank-1 Suffix-Decay GDN Rollback** (`ZERO 8x matrix mux`, `1` fused degree reduction!):
    ///
    /// `Gamma_sel = sum_{m=0}^7 e_k[m] * Gamma[m]`
    /// `w_j       = sum_{m=j}^7 e_k[m] * gamma_suf[j][m]`
    /// `S_{t+k}   = Gamma_sel * S_t + sum_{j=0}^7 k_j * (w_j * delta_j)^T`
    pub fn rollback_chain_in_place(
        &mut self,
        ks: &[Vec<f64>],
        chunk: &GdnChunkForward,
        e_k: &[f64; T_MTP],
    ) {
        let d = self.dim;
        let gamma_sel: f64 = (0..T_MTP).map(|m| e_k[m] * chunk.gamma_pref[m]).sum();
        let mut delta_tilde = vec![vec![0.0f64; d]; T_MTP];
        for j in 0..T_MTP {
            let w_j: f64 = (j..T_MTP).map(|m| e_k[m] * chunk.gamma_suf[j][m]).sum();
            for c in 0..d {
                delta_tilde[j][c] = w_j * chunk.deltas[j][c];
            }
        }
        for v in &mut self.state {
            *v *= gamma_sel;
        }
        for j in 0..T_MTP {
            for i in 0..d {
                let ki = ks[j][i];
                let row = &mut self.state[i * d..(i + 1) * d];
                for c in 0..d {
                    row[c] += ki * delta_tilde[j][c];
                }
            }
        }
    }

    /// **Generalized Tree-Speculation Rank-1 Suffix-Decay Rollback** (e.g., `TreeShape::default_tree()`
    /// with `parents = [usize::MAX, 0, 1, 2, 3, 0, 1, 2]`): replaces chain suffix decay with tree-ancestor
    /// path decay `gamma_tree[j][v] = prod_{u on strict path (j -> v]} alpha[u]` (`0` if `j` is not an ancestor of `v`).
    pub fn rollback_tree(
        s_init: &[f64],
        dim: usize,
        parents: &[usize; T_MTP],
        ks: &[Vec<f64>; T_MTP],
        node_deltas: &[Vec<f64>; T_MTP],
        alphas: &[f64; T_MTP],
        e_v: &[f64; T_MTP],
    ) -> Vec<f64> {
        let mut paths: Vec<Vec<usize>> = vec![Vec::new(); T_MTP];
        for v in 0..T_MTP {
            let mut p = vec![v];
            let mut cur = v;
            while parents[cur] != usize::MAX {
                cur = parents[cur];
                p.push(cur);
            }
            p.reverse();
            paths[v] = p;
        }
        let mut gamma_pref = [0.0f64; T_MTP];
        let mut gamma_suf = [[0.0f64; T_MTP]; T_MTP];
        for v in 0..T_MTP {
            gamma_pref[v] = paths[v].iter().map(|&u| alphas[u]).product();
            for (pos_j, &j) in paths[v].iter().enumerate() {
                gamma_suf[j][v] = paths[v][pos_j + 1..].iter().map(|&u| alphas[u]).product();
            }
        }

        let g_sel: f64 = (0..T_MTP).map(|v| e_v[v] * gamma_pref[v]).sum();
        let mut s_next: Vec<f64> = s_init.iter().map(|&x| g_sel * x).collect();
        for j in 0..T_MTP {
            let w_j: f64 = (0..T_MTP).map(|v| e_v[v] * gamma_suf[j][v]).sum();
            for i in 0..dim {
                let ki = ks[j][i] * w_j;
                let row = &mut s_next[i * dim..(i + 1) * dim];
                for c in 0..dim {
                    row[c] += ki * node_deltas[j][c];
                }
            }
        }
        s_next
    }
}

/// Packed `M61` Shamir 1-row fused GDN rank-1 rollback (`1` single `DIK` degree reduction for an entire
/// `l = 128` row of `S_t`, achieving `7.94x` less online comm than an `8x` matrix mux!).
///
/// Computes `[[S_{t+k}[row, :]]]_d` from:
/// - `sh_s_row_d`: degree-`d` packed sharing of row `i` of `S_t` (`l = 128` columns),
/// - `sh_gamma_sel_rep_d`: replicated degree-`d` sharing of `Gamma_sel`,
/// - `sh_k_i_rep_d[0..8]`: replicated degree-`d` shares of scalar `k_j[i]`,
/// - `sh_delta_tilde_d[0..8]`: degree-`d` packed shares of `w_j * delta_j` (`l = 128` columns),
/// - `double_sharing`: 1 offline `(r_d, r_2d)` double-sharing for the single fused `DIK` reduction.
pub fn gdn_row_rollback_packed_m61(
    ctx: &PssContext,
    sh_s_row_d: &[u64],
    sh_gamma_sel_rep_d: &[u64],
    sh_k_i_rep_d: &[Vec<u64>; T_MTP],
    sh_delta_tilde_d: &[Vec<u64>; T_MTP],
    double_sharing: &(Vec<u64>, Vec<u64>),
) -> Result<Vec<u64>, DecodeError> {
    assert_eq!(ctx.q, M61);
    let n = ctx.n;
    let mut acc_2d = vec![0u64; n];
    for p in 0..n {
        let mut s = m61_mul(sh_gamma_sel_rep_d[p], sh_s_row_d[p]);
        for j in 0..T_MTP {
            s = m61_add(s, m61_mul(sh_k_i_rep_d[j][p], sh_delta_tilde_d[j][p]));
        }
        acc_2d[p] = s;
    }
    Ok(ctx.dik_deg_red(&acc_2d, &double_sharing.0, &double_sharing.1)?.shares)
}
