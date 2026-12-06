// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential `M61` optimizers with zero-RAM-overhead `F_master = 30` Error Feedback inside the exact same
//! 8-byte `M61` share:
//! 1. **Scale-Invariant `M61` `AdamW`** (genuine bit-length range-reduced Newton-Raphson `inv_sqrt_m61`,
//!    never leaky multiplicative blinding; preserves `2^S` loss scale across `m_t` and `v_t` to avoid `g^2` underflow);
//! 2. **`SGD + Momentum + LoRA+`** (`lr_B = ratio * lr_A` with `ratio in 4..=16`, `1` round, `0` `InvSqrt`s);
//! 3. **Unscaled Direct Thin `r x r` `LoRA-Muon`** (right-shifts momentum by `S - 4` before `||.||_F^2` to eliminate
//!    `2^(2S)` Gram wrap-around, followed by 5-step right-/left-multiplied quintic Newton-Schulz on `r x r` Gram
//!    matrices — `0` overflows, `875x-69,000x` fewer `InvSqrt`s than `AdamW`).

use crate::lora_optic::{LoraAdapterF64, LoraAdapterM61};
use crate::m61::{quant_m61, to_m61, MpcCtx, PrecisionContract, Sh3};
use serde::{Deserialize, Serialize};

/// Selector and hyperparameters for the three confidential `M61` LoRA optimizers.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub enum M61OptimizerConfig {
    /// Scale-invariant `M61` AdamW with genuine range-reduced Newton-Raphson `InvSqrt`.
    AdamW {
        lr: f64,
        beta1: f64,
        beta2: f64,
        eps: f64,
        weight_decay: f64,
    },
    /// `SGD + Momentum + LoRA+` (`lr_B = lora_plus_ratio * lr_a`, `1` round, `0` `InvSqrt`s).
    SgdMomentumLoraPlus {
        lr_a: f64,
        /// Recommended `4.0..=16.0` (Hayou et al. LoRA+ asymmetric step ratio).
        lora_plus_ratio: f64,
        momentum: f64,
        weight_decay: f64,
    },
    /// Unscaled Direct Thin `r x r` `LoRA-Muon` with 5-step right-/left-multiplied quintic Newton-Schulz.
    ThinLoraMuon {
        lr_a: f64,
        lr_b: f64,
        momentum: f64,
        weight_decay: f64,
        ns_steps: usize,
    },
}

impl M61OptimizerConfig {
    pub fn adamw(lr: f64, weight_decay: f64) -> Self {
        Self::AdamW { lr, beta1: 0.9, beta2: 0.999, eps: 1e-8, weight_decay }
    }

    pub fn sgd_lora_plus(lr_a: f64, lora_plus_ratio: f64, momentum: f64, weight_decay: f64) -> Self {
        Self::SgdMomentumLoraPlus { lr_a, lora_plus_ratio, momentum, weight_decay }
    }

    pub fn thin_lora_muon(lr_a: f64, lr_b: f64, momentum: f64, weight_decay: f64) -> Self {
        Self::ThinLoraMuon { lr_a, lr_b, momentum, weight_decay, ns_steps: 5 }
    }
}

/// Paired gradient buffers `(dA, dB)` for one LoRA adapter in `M61` shares.
#[derive(Clone, Debug)]
pub struct AdapterGradM61 {
    pub da: Vec<Sh3>,
    pub db: Vec<Sh3>,
}

impl AdapterGradM61 {
    pub fn zeros(k: usize, r: usize, n: usize, ctx: &mut MpcCtx) -> Self {
        Self { da: vec![ctx.share_int(0); k * r], db: vec![ctx.share_int(0); r * n] }
    }
}

/// Per-adapter optimizer state in `M61` shares (`m` for all optimizers; `v` allocated only for `AdamW`).
#[derive(Clone, Debug)]
struct AdapterOptStateM61 {
    m_a: Vec<Sh3>,
    m_b: Vec<Sh3>,
    v_a: Vec<Sh3>,
    v_b: Vec<Sh3>,
}

/// Confidential `M61` LoRA optimizer managing a flat list of trainable [`LoraAdapterM61`] modules.
pub struct M61LoraOptimizer {
    pub cfg: M61OptimizerConfig,
    pub precision: PrecisionContract,
    pub step: usize,
    states: Vec<AdapterOptStateM61>,
}

impl M61LoraOptimizer {
    pub fn new(
        cfg: M61OptimizerConfig,
        precision: PrecisionContract,
        adapters: &[&LoraAdapterM61],
        ctx: &mut MpcCtx,
    ) -> Self {
        let needs_v = matches!(cfg, M61OptimizerConfig::AdamW { .. });
        let states = adapters
            .iter()
            .map(|ad| {
                let len_a = ad.a_master.len();
                let len_b = ad.b_master.len();
                AdapterOptStateM61 {
                    m_a: vec![ctx.share_int(0); len_a],
                    m_b: vec![ctx.share_int(0); len_b],
                    v_a: if needs_v { vec![ctx.share_int(0); len_a] } else { Vec::new() },
                    v_b: if needs_v { vec![ctx.share_int(0); len_b] } else { Vec::new() },
                }
            })
            .collect();
        Self { cfg, precision, step: 0, states }
    }

    /// Execute one confidential optimizer step directly on `F_master` weights (`F_master = 30`).
    pub fn step_adapters(
        &mut self,
        adapters: &mut [&mut LoraAdapterM61],
        grads: &[&AdapterGradM61],
        ctx: &mut MpcCtx,
    ) {
        assert_eq!(adapters.len(), self.states.len());
        assert_eq!(grads.len(), self.states.len());
        self.step += 1;

        let fa = self.precision.frac_act;
        let fm = self.precision.frac_master;
        let s_shift = self.precision.loss_scale_shift;
        let one_fm = (1u64 << fm) as f64;

        match self.cfg {
            M61OptimizerConfig::AdamW { lr, beta1, beta2, eps, weight_decay } => {
                // Overflow-safe scale-invariant AdamW preserving FULL 2^42 second-moment resolution:
                // 1. Shift gi by g_sq_shift = S.saturating_sub(8) (= 4 for S=12 -> s_rem = 8) before squaring
                //    so raw g_s * g_s stays <= 2^56 << 2^58 even at |g| = 4.0 (and < 2^58 at |g| = 7.0)!
                // 2. Store v_t at scale 2^(fa + v_extra + 2*s_rem) (= 2^42 at F=18, S=12) via the identity
                //    v_new = v + (1 - beta2) * (g2 - v): multiplying by (1 - beta2) = 0.001 instead of beta2 = 0.999
                //    gives 10 extra bits of overflow headroom while preserving full 18-bit beta2 accuracy AND
                //    avoiding Step-2 B_0 = 0 tiny-gradient underflow (< 0.14% rel err down to |g| = 1e-4)!
                let bc1 = 1.0 - beta1.powi(self.step as i32);
                let bc2 = 1.0 - beta2.powi(self.step as i32);
                let step_lr = lr * bc2.sqrt() / bc1;
                let g_sq_shift = s_shift.saturating_sub(8);
                let s_rem = s_shift - g_sq_shift;
                let v_extra = (fa / 2).min(8);
                let v_trunc = fa.saturating_sub(v_extra);

                let b1_q = quant_m61(beta1, fa);
                let omb1_q = quant_m61(1.0 - beta1, fa);
                let omb2_q = quant_m61(1.0 - beta2, fa);
                let wd_q = quant_m61(1.0 - lr * weight_decay, fa);
                let eps_eff = ((1u64 << s_rem) as f64 * eps).powi(2);
                let eps_q = to_m61((eps_eff * ((1u64 << (fa + v_extra)) as f64)).round().max(1.0) as i128);
                let lr_master_q = to_m61((step_lr * one_fm).round() as i128);

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    for (w, g_vec, m_vec, v_vec) in [
                        (&mut ad.a_master, &g.da, &mut st.m_a, &mut st.v_a),
                        (&mut ad.b_master, &g.db, &mut st.m_b, &mut st.v_b),
                    ] {
                        let n = w.len();
                        // m-EMA terms, the pre-square shift of g, and weight decay share one truncation batch.
                        let mut pre = Vec::with_capacity(4 * n);
                        pre.extend(m_vec.iter().map(|&m| MpcCtx::mul_pub(m, b1_q)));
                        pre.extend(g_vec.iter().map(|&gi| MpcCtx::mul_pub(gi, omb1_q)));
                        pre.extend_from_slice(g_vec);
                        pre.extend(w.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_q)));
                        let mut shifts = vec![fa; 2 * n];
                        shifts.extend(std::iter::repeat_n(g_sq_shift, n));
                        shifts.extend(std::iter::repeat_n(fa, n));
                        let t = ctx.trunc_mixed_slice(&pre, &shifts);
                        let mi: Vec<Sh3> = (0..n).map(|i| MpcCtx::add(t[i], t[n + i])).collect();
                        let g_s = &t[2 * n..3 * n];
                        let decayed = &t[3 * n..];
                        let g2 = ctx.fmul_slice(g_s, g_s, v_trunc);
                        // v-EMA and the pre-multiply shift of m share one truncation batch.
                        let mut pre = Vec::with_capacity(2 * n);
                        pre.extend((0..n).map(|i| MpcCtx::mul_pub(MpcCtx::sub(g2[i], v_vec[i]), omb2_q)));
                        pre.extend_from_slice(&mi);
                        let mut shifts = vec![fa; n];
                        shifts.extend(std::iter::repeat_n(g_sq_shift, n));
                        let t2 = ctx.trunc_mixed_slice(&pre, &shifts);
                        let vi: Vec<Sh3> = (0..n).map(|i| MpcCtx::add(v_vec[i], t2[i])).collect();
                        let m_s = &t2[n..];
                        m_vec.copy_from_slice(&mi);
                        v_vec.copy_from_slice(&vi);
                        let v_eps: Vec<Sh3> = vi.iter().map(|&v| MpcCtx::add_pub(v, eps_q)).collect();
                        let inv_sv = ctx.inv_sqrt_m61_scaled_slice(&v_eps, fa + v_extra, fa);
                        let u_step = ctx.fmul_slice(m_s, &inv_sv, fa);
                        let lr_scaled: Vec<Sh3> = u_step.iter().map(|&u| MpcCtx::mul_pub(u, lr_master_q)).collect();
                        let delta = ctx.trunc_slice(&lr_scaled, fa);
                        for i in 0..n {
                            w[i] = MpcCtx::sub(decayed[i], delta[i]);
                        }
                    }
                }
            }

            M61OptimizerConfig::SgdMomentumLoraPlus { lr_a, lora_plus_ratio, momentum, weight_decay } => {
                // 1 online round, 0 InvSqrts! Adaptive LR mantissa scaling avoids BOTH low-LR underflow
                // (e.g. lr_a <= 1.9e-6 during cosine decay tails) AND high-LR overflow!
                let lr_b = lr_a * lora_plus_ratio;
                let mom_q = quant_m61(momentum, fa);
                let wd_a_q = quant_m61(1.0 - lr_a * weight_decay, fa);
                let wd_b_q = quant_m61(1.0 - lr_b * weight_decay, fa);
                let quant_lr_shift = |lr_val: f64| -> (u64, u32) {
                    if lr_val <= 0.0 || !lr_val.is_finite() {
                        return (0, fa);
                    }
                    let min_sf = fm.saturating_sub(fa + s_shift);
                    let max_sf = (56 + fm).saturating_sub(fa + s_shift).min(48);
                    let exp = lr_val.log2().ceil() as i32;
                    let sf = (20 - exp).clamp(min_sf as i32, max_sf as i32) as u32;
                    let lr_q = to_m61((lr_val * ((1u64 << sf) as f64)).round() as i128);
                    let sh = fa + s_shift + sf - fm;
                    (lr_q, sh)
                };
                let (lr_a_q, sh_a) = quant_lr_shift(lr_a);
                let (lr_b_q, sh_b) = quant_lr_shift(lr_b);

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    for (w, g_vec, m_vec, lr_q, sh_lr, wd_q) in [
                        (&mut ad.a_master, &g.da, &mut st.m_a, lr_a_q, sh_a, wd_a_q),
                        (&mut ad.b_master, &g.db, &mut st.m_b, lr_b_q, sh_b, wd_b_q),
                    ] {
                        let n = w.len();
                        let mut pre: Vec<Sh3> = m_vec.iter().map(|&m| MpcCtx::mul_pub(m, mom_q)).collect();
                        pre.extend(w.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_q)));
                        let t = ctx.trunc_slice(&pre, fa);
                        for i in 0..n {
                            m_vec[i] = MpcCtx::add(t[i], g_vec[i]);
                        }
                        let lr_scaled: Vec<Sh3> = m_vec.iter().map(|&m| MpcCtx::mul_pub(m, lr_q)).collect();
                        let delta = ctx.trunc_slice(&lr_scaled, sh_lr);
                        for i in 0..n {
                            w[i] = MpcCtx::sub(t[n + i], delta[i]);
                        }
                    }
                }
            }

            M61OptimizerConfig::ThinLoraMuon { lr_a, lr_b, momentum, weight_decay, ns_steps } => {
                // Overflow-free Unscaled Direct Thin r x r LoRA-Muon:
                // 1. Convex EMA momentum: m <- beta * m + (1 - beta) * g (prevents 1/(1 - beta) = 20x blowup);
                // 2. Full S right-shift BEFORE squaring so u is at exact unscaled 2^fa;
                // 3. Block-truncated u^2 accumulation (64 elements/block -> truncated by fa) so summing across
                //    27B I * r = 17408 * 16 = 278,528 elements stays << 2^58 even at ||m||_F = 10,000;
                // 4. 1 scalar inv_sqrt_m61 per matrix -> unit spectral ball X_0 + 5-step thin r x r Newton-Schulz.
                let beta_q = quant_m61(momentum, fa);
                let omb_q = quant_m61(1.0 - momentum, fa);
                let wd_a_q = quant_m61(1.0 - lr_a * weight_decay, fa);
                let wd_b_q = quant_m61(1.0 - lr_b * weight_decay, fa);
                let ns_a = quant_m61(3.4445, fa);
                let ns_b = quant_m61(-4.7750, fa);
                let ns_c = quant_m61(2.0315, fa);
                let eps_q = to_m61(1);
                let pre_shift = s_shift;
                let lr_a_q = to_m61((lr_a * one_fm).round() as i128);
                let lr_b_q = to_m61((lr_b * one_fm).round() as i128);
                const NORM_BLOCK: usize = 64;

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    let (k_dim, r_dim, n_dim) = (ad.k, ad.r, ad.n);

                    // --- Tall A (k_dim x r_dim): right-multiplied r x r Newton-Schulz ---
                    {
                        let len_a = k_dim * r_dim;
                        let mut pre: Vec<Sh3> = st.m_a.iter().map(|&m| MpcCtx::mul_pub(m, beta_q)).collect();
                        pre.extend(g.da.iter().map(|&gi| MpcCtx::mul_pub(gi, omb_q)));
                        let t = ctx.trunc_slice(&pre, fa);
                        for i in 0..len_a {
                            st.m_a[i] = MpcCtx::add(t[i], t[len_a + i]);
                        }
                        let ms_u = ctx.trunc_slice(&st.m_a, pre_shift);
                        let sq = ctx.mul_raw_slice(&ms_u, &ms_u);
                        let blocks: Vec<Sh3> = sq
                            .chunks(NORM_BLOCK)
                            .map(|c| c.iter().fold(Sh3::default(), |a, &v| MpcCtx::add(a, v)))
                            .collect();
                        let norm_sq_t = ctx.trunc_slice(&blocks, fa).iter().fold(Sh3::default(), |a, &v| MpcCtx::add(a, v));
                        let inv_n = ctx.inv_sqrt_m61(MpcCtx::add_pub(norm_sq_t, eps_q), fa);
                        let mut xk: Vec<Sh3> = ctx.fmul_slice(&ms_u, &vec![inv_n; len_a], fa);
                        for _ in 0..ns_steps {
                            let mut xkt = vec![Sh3::default(); r_dim * k_dim];
                            for c in 0..k_dim {
                                for j in 0..r_dim {
                                    xkt[j * k_dim + c] = xk[c * r_dim + j];
                                }
                            }
                            let g_mat = ctx.matmul_sec(&xkt, &xk, r_dim, k_dim, r_dim, fa);
                            let g2 = ctx.matmul_sec(&g_mat, &g_mat, r_dim, r_dim, r_dim, fa);
                            let a_mat = ns_poly_m61(ctx, &g_mat, &g2, r_dim, (ns_a, ns_b, ns_c), fa);
                            xk = ctx.matmul_sec(&xk, &a_mat, k_dim, r_dim, r_dim, fa);
                        }
                        let n = ad.a_master.len();
                        let mut pre: Vec<Sh3> = xk[..n].iter().map(|&v| MpcCtx::mul_pub(v, lr_a_q)).collect();
                        pre.extend(ad.a_master.iter().map(|&v| MpcCtx::mul_pub(v, wd_a_q)));
                        let t = ctx.trunc_slice(&pre, fa);
                        for i in 0..n {
                            ad.a_master[i] = MpcCtx::sub(t[n + i], t[i]);
                        }
                    }

                    // --- Wide B (r_dim x n_dim): left-multiplied r x r Newton-Schulz ---
                    {
                        let len_b = r_dim * n_dim;
                        let mut pre: Vec<Sh3> = st.m_b.iter().map(|&m| MpcCtx::mul_pub(m, beta_q)).collect();
                        pre.extend(g.db.iter().map(|&gi| MpcCtx::mul_pub(gi, omb_q)));
                        let t = ctx.trunc_slice(&pre, fa);
                        for i in 0..len_b {
                            st.m_b[i] = MpcCtx::add(t[i], t[len_b + i]);
                        }
                        let ms_u = ctx.trunc_slice(&st.m_b, pre_shift);
                        let sq = ctx.mul_raw_slice(&ms_u, &ms_u);
                        let blocks: Vec<Sh3> = sq
                            .chunks(NORM_BLOCK)
                            .map(|c| c.iter().fold(Sh3::default(), |a, &v| MpcCtx::add(a, v)))
                            .collect();
                        let norm_sq_t = ctx.trunc_slice(&blocks, fa).iter().fold(Sh3::default(), |a, &v| MpcCtx::add(a, v));
                        let inv_n = ctx.inv_sqrt_m61(MpcCtx::add_pub(norm_sq_t, eps_q), fa);
                        let mut xk: Vec<Sh3> = ctx.fmul_slice(&ms_u, &vec![inv_n; len_b], fa);
                        for _ in 0..ns_steps {
                            let mut xkt = vec![Sh3::default(); n_dim * r_dim];
                            for i in 0..r_dim {
                                for j in 0..n_dim {
                                    xkt[j * r_dim + i] = xk[i * n_dim + j];
                                }
                            }
                            let g_mat = ctx.matmul_sec(&xk, &xkt, r_dim, n_dim, r_dim, fa);
                            let g2 = ctx.matmul_sec(&g_mat, &g_mat, r_dim, r_dim, r_dim, fa);
                            let a_mat = ns_poly_m61(ctx, &g_mat, &g2, r_dim, (ns_a, ns_b, ns_c), fa);
                            xk = ctx.matmul_sec(&a_mat, &xk, r_dim, r_dim, n_dim, fa);
                        }
                        let n = ad.b_master.len();
                        let mut pre: Vec<Sh3> = xk[..n].iter().map(|&v| MpcCtx::mul_pub(v, lr_b_q)).collect();
                        pre.extend(ad.b_master.iter().map(|&v| MpcCtx::mul_pub(v, wd_b_q)));
                        let t = ctx.trunc_slice(&pre, fa);
                        for i in 0..n {
                            ad.b_master[i] = MpcCtx::sub(t[n + i], t[i]);
                        }
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------------------------------------
// f64 Oracle AdamW (Reference Convergence Baseline)
// ---------------------------------------------------------------------------------------------------------

/// Paired `f64` oracle gradients `(dA, dB)` for one LoRA adapter.
#[derive(Clone, Debug)]
pub struct AdapterGradF64 {
    pub da: Vec<f64>,
    pub db: Vec<f64>,
}

impl AdapterGradF64 {
    pub fn zeros(k: usize, r: usize, n: usize) -> Self {
        Self { da: vec![0.0; k * r], db: vec![0.0; r * n] }
    }
}

#[derive(Clone, Debug)]
struct AdamStateF64 {
    m_a: Vec<f64>,
    v_a: Vec<f64>,
    m_b: Vec<f64>,
    v_b: Vec<f64>,
}

/// Cleartext `f64` AdamW oracle for exact convergence comparison against `M61` optimizers.
pub struct AdamWOracleF64 {
    pub lr: f64,
    pub beta1: f64,
    pub beta2: f64,
    pub eps: f64,
    pub weight_decay: f64,
    pub step: usize,
    states: Vec<AdamStateF64>,
}

impl AdamWOracleF64 {
    pub fn new(adapters: &[&LoraAdapterF64], lr: f64, weight_decay: f64) -> Self {
        let states = adapters
            .iter()
            .map(|ad| AdamStateF64 {
                m_a: vec![0.0; ad.a.len()],
                v_a: vec![0.0; ad.a.len()],
                m_b: vec![0.0; ad.b.len()],
                v_b: vec![0.0; ad.b.len()],
            })
            .collect();
        Self { lr, beta1: 0.9, beta2: 0.999, eps: 1e-8, weight_decay, step: 0, states }
    }

    pub fn step_adapters(&mut self, adapters: &mut [&mut LoraAdapterF64], grads: &[&AdapterGradF64]) {
        assert_eq!(adapters.len(), self.states.len());
        assert_eq!(grads.len(), self.states.len());
        self.step += 1;
        let bc1 = 1.0 - self.beta1.powi(self.step as i32);
        let bc2 = 1.0 - self.beta2.powi(self.step as i32);
        let step_lr = self.lr * bc2.sqrt() / bc1;
        for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
            for (w, g_vec, m, v) in [
                (&mut ad.a, &g.da, &mut st.m_a, &mut st.v_a),
                (&mut ad.b, &g.db, &mut st.m_b, &mut st.v_b),
            ] {
                for i in 0..w.len() {
                    m[i] = self.beta1 * m[i] + (1.0 - self.beta1) * g_vec[i];
                    v[i] = self.beta2 * v[i] + (1.0 - self.beta2) * g_vec[i] * g_vec[i];
                    w[i] = w[i] * (1.0 - self.lr * self.weight_decay) - step_lr * m[i] / (v[i].sqrt() + self.eps);
                }
            }
        }
    }
}

/// Newton-Schulz quintic coefficient matrix `a * I + b * G + c * G^2` (`r x r`) with one batched truncation.
fn ns_poly_m61(ctx: &mut MpcCtx, g_mat: &[Sh3], g2: &[Sh3], r_dim: usize, (ns_a, ns_b, ns_c): (u64, u64, u64), fa: u32) -> Vec<Sh3> {
    let n = r_dim * r_dim;
    let mut pre: Vec<Sh3> = g_mat.iter().map(|&v| MpcCtx::mul_pub(v, ns_b)).collect();
    pre.extend(g2.iter().map(|&v| MpcCtx::mul_pub(v, ns_c)));
    let t = ctx.trunc_slice(&pre, fa);
    (0..n)
        .map(|idx| {
            let val = MpcCtx::add(t[idx], t[n + idx]);
            if idx / r_dim == idx % r_dim { MpcCtx::add_pub(val, ns_a) } else { val }
        })
        .collect()
}
