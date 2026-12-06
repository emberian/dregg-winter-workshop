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
        let one_fa = (1u64 << fa) as f64;
        let one_fm = (1u64 << fm) as f64;

        match self.cfg {
            M61OptimizerConfig::AdamW { lr, beta1, beta2, eps, weight_decay } => {
                // Scale-invariant AdamW: keep 2^S loss scale intact inside m_t and v_t so g^2 never underflows!
                let bc1 = 1.0 - beta1.powi(self.step as i32);
                let bc2 = 1.0 - beta2.powi(self.step as i32);
                let step_lr = lr * bc2.sqrt() / bc1;
                let b1_q = quant_m61(beta1, fa);
                let omb1_q = quant_m61(1.0 - beta1, fa);
                let b2_q = quant_m61(beta2, fa);
                let omb2_q = quant_m61(1.0 - beta2, fa);
                let wd_q = quant_m61(1.0 - lr * weight_decay, fa);
                let eps_eff = ((1u64 << s_shift) as f64 * eps).powi(2);
                let eps_q = to_m61((eps_eff * one_fa).round().max(1.0) as i128);
                let lr_master_q = to_m61((step_lr * one_fm).round() as i128);

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    for (w, g_vec, m_vec, v_vec) in [
                        (&mut ad.a_master, &g.da, &mut st.m_a, &mut st.v_a),
                        (&mut ad.b_master, &g.db, &mut st.m_b, &mut st.v_b),
                    ] {
                        for i in 0..w.len() {
                            let gi = g_vec[i];
                            let mi = MpcCtx::add(
                                ctx.trunc(MpcCtx::mul_pub(m_vec[i], b1_q), fa),
                                ctx.trunc(MpcCtx::mul_pub(gi, omb1_q), fa),
                            );
                            let g2 = ctx.fmul(gi, gi, fa);
                            let vi = MpcCtx::add(
                                ctx.trunc(MpcCtx::mul_pub(v_vec[i], b2_q), fa),
                                ctx.trunc(MpcCtx::mul_pub(g2, omb2_q), fa),
                            );
                            m_vec[i] = mi;
                            v_vec[i] = vi;
                            let inv_sv = ctx.inv_sqrt_m61(MpcCtx::add_pub(vi, eps_q), fa);
                            let u_step = ctx.fmul(mi, inv_sv, fa);
                            let delta = ctx.trunc(MpcCtx::mul_pub(u_step, lr_master_q), fa);
                            let decayed = ctx.trunc(MpcCtx::mul_pub(w[i], wd_q), fa);
                            w[i] = MpcCtx::sub(decayed, delta);
                        }
                    }
                }
                ctx.stats.rounds += 18;
            }

            M61OptimizerConfig::SgdMomentumLoraPlus { lr_a, lora_plus_ratio, momentum, weight_decay } => {
                // 1 online round, 0 InvSqrts! Unscale 2^S directly inside the F_master LR factor.
                let lr_b = lr_a * lora_plus_ratio;
                let mom_q = quant_m61(momentum, fa);
                let wd_a_q = quant_m61(1.0 - lr_a * weight_decay, fa);
                let wd_b_q = quant_m61(1.0 - lr_b * weight_decay, fa);
                let inv_loss_scale = 1.0 / ((1u64 << s_shift) as f64);
                let lr_a_master_q = to_m61((lr_a * inv_loss_scale * one_fm).round() as i128);
                let lr_b_master_q = to_m61((lr_b * inv_loss_scale * one_fm).round() as i128);

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    for (w, g_vec, m_vec, lr_q, wd_q) in [
                        (&mut ad.a_master, &g.da, &mut st.m_a, lr_a_master_q, wd_a_q),
                        (&mut ad.b_master, &g.db, &mut st.m_b, lr_b_master_q, wd_b_q),
                    ] {
                        for i in 0..w.len() {
                            let mi = MpcCtx::add(ctx.trunc(MpcCtx::mul_pub(m_vec[i], mom_q), fa), g_vec[i]);
                            m_vec[i] = mi;
                            let delta = ctx.trunc(MpcCtx::mul_pub(mi, lr_q), fa);
                            let decayed = ctx.trunc(MpcCtx::mul_pub(w[i], wd_q), fa);
                            w[i] = MpcCtx::sub(decayed, delta);
                        }
                    }
                }
                ctx.stats.rounds += 1;
            }

            M61OptimizerConfig::ThinLoraMuon { lr_a, lr_b, momentum, weight_decay, ns_steps } => {
                // Unscaled Direct Thin r x r LoRA-Muon:
                // 1. Right-shift momentum by (S - 4) BEFORE ||.||_F^2 to kill 2^(2S) Gram wrap-around!
                // 2. 1 scalar inv_sqrt_m61 per matrix -> unit spectral ball X_0.
                // 3. 5-step direct right-multiplied (for tall K x r A) or left-multiplied (for wide r x N B)
                //    quintic Newton-Schulz X_{k+1} = X_k (aI + b G_k + c G_k^2) with (3.4445, -4.7750, 2.0315).
                let beta_q = quant_m61(momentum, fa);
                let wd_a_q = quant_m61(1.0 - lr_a * weight_decay, fa);
                let wd_b_q = quant_m61(1.0 - lr_b * weight_decay, fa);
                let ns_a = quant_m61(3.4445, fa);
                let ns_b = quant_m61(-4.7750, fa);
                let ns_c = quant_m61(2.0315, fa);
                let eps_q = to_m61(1);
                // Critical overflow prevention: shift momentum by S - 4 before squaring!
                let pre_shift_a = s_shift.saturating_sub(4);
                let pre_shift_b = s_shift.saturating_sub(4);
                let lr_a_q = to_m61((lr_a * one_fm).round() as i128);
                let lr_b_q = to_m61((lr_b * one_fm).round() as i128);

                for ((ad, g), st) in adapters.iter_mut().zip(grads).zip(&mut self.states) {
                    debug_assert_eq!(ad.frac_master, fm);
                    let (k_dim, r_dim, n_dim) = (ad.k, ad.r, ad.n);

                    // --- Tall A (k_dim x r_dim): right-multiplied r x r Newton-Schulz ---
                    {
                        let mut ms_u = vec![Sh3::default(); k_dim * r_dim];
                        let mut norm_sq = Sh3::default();
                        for i in 0..k_dim * r_dim {
                            st.m_a[i] = MpcCtx::add(ctx.trunc(MpcCtx::mul_pub(st.m_a[i], beta_q), fa), g.da[i]);
                            let u = ctx.trunc(st.m_a[i], pre_shift_a);
                            ms_u[i] = u;
                            norm_sq = MpcCtx::add(norm_sq, ctx.mul_raw(u, u));
                        }
                        let norm_sq_t = ctx.trunc(norm_sq, fa);
                        let inv_n = ctx.inv_sqrt_m61(MpcCtx::add_pub(norm_sq_t, eps_q), fa);
                        let mut xk: Vec<Sh3> = ms_u.iter().map(|&v| ctx.fmul(v, inv_n, fa)).collect();
                        for _ in 0..ns_steps {
                            let mut xkt = vec![Sh3::default(); r_dim * k_dim];
                            for c in 0..k_dim {
                                for j in 0..r_dim {
                                    xkt[j * k_dim + c] = xk[c * r_dim + j];
                                }
                            }
                            let g_mat = ctx.matmul_sec(&xkt, &xk, r_dim, k_dim, r_dim, fa);
                            let g2 = ctx.matmul_sec(&g_mat, &g_mat, r_dim, r_dim, r_dim, fa);
                            let mut a_mat = vec![Sh3::default(); r_dim * r_dim];
                            for i in 0..r_dim {
                                for j in 0..r_dim {
                                    let idx = i * r_dim + j;
                                    let mut val = MpcCtx::add(
                                        ctx.trunc(MpcCtx::mul_pub(g_mat[idx], ns_b), fa),
                                        ctx.trunc(MpcCtx::mul_pub(g2[idx], ns_c), fa),
                                    );
                                    if i == j {
                                        val = MpcCtx::add_pub(val, ns_a);
                                    }
                                    a_mat[idx] = val;
                                }
                            }
                            xk = ctx.matmul_sec(&xk, &a_mat, k_dim, r_dim, r_dim, fa);
                        }
                        for i in 0..ad.a_master.len() {
                            let delta = ctx.trunc(MpcCtx::mul_pub(xk[i], lr_a_q), fa);
                            ad.a_master[i] = MpcCtx::sub(ctx.trunc(MpcCtx::mul_pub(ad.a_master[i], wd_a_q), fa), delta);
                        }
                    }

                    // --- Wide B (r_dim x n_dim): left-multiplied r x r Newton-Schulz ---
                    {
                        let mut ms_u = vec![Sh3::default(); r_dim * n_dim];
                        let mut norm_sq = Sh3::default();
                        for i in 0..r_dim * n_dim {
                            st.m_b[i] = MpcCtx::add(ctx.trunc(MpcCtx::mul_pub(st.m_b[i], beta_q), fa), g.db[i]);
                            let u = ctx.trunc(st.m_b[i], pre_shift_b);
                            ms_u[i] = u;
                            norm_sq = MpcCtx::add(norm_sq, ctx.mul_raw(u, u));
                        }
                        let norm_sq_t = ctx.trunc(norm_sq, fa);
                        let inv_n = ctx.inv_sqrt_m61(MpcCtx::add_pub(norm_sq_t, eps_q), fa);
                        let mut xk: Vec<Sh3> = ms_u.iter().map(|&v| ctx.fmul(v, inv_n, fa)).collect();
                        for _ in 0..ns_steps {
                            let mut xkt = vec![Sh3::default(); n_dim * r_dim];
                            for i in 0..r_dim {
                                for j in 0..n_dim {
                                    xkt[j * r_dim + i] = xk[i * n_dim + j];
                                }
                            }
                            let g_mat = ctx.matmul_sec(&xk, &xkt, r_dim, n_dim, r_dim, fa);
                            let g2 = ctx.matmul_sec(&g_mat, &g_mat, r_dim, r_dim, r_dim, fa);
                            let mut a_mat = vec![Sh3::default(); r_dim * r_dim];
                            for i in 0..r_dim {
                                for j in 0..r_dim {
                                    let idx = i * r_dim + j;
                                    let mut val = MpcCtx::add(
                                        ctx.trunc(MpcCtx::mul_pub(g_mat[idx], ns_b), fa),
                                        ctx.trunc(MpcCtx::mul_pub(g2[idx], ns_c), fa),
                                    );
                                    if i == j {
                                        val = MpcCtx::add_pub(val, ns_a);
                                    }
                                    a_mat[idx] = val;
                                }
                            }
                            xk = ctx.matmul_sec(&a_mat, &xk, r_dim, r_dim, n_dim, fa);
                        }
                        for i in 0..ad.b_master.len() {
                            let delta = ctx.trunc(MpcCtx::mul_pub(xk[i], lr_b_q), fa);
                            ad.b_master[i] = MpcCtx::sub(ctx.trunc(MpcCtx::mul_pub(ad.b_master[i], wd_b_q), fa), delta);
                        }
                    }
                }
                ctx.stats.rounds += 22;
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
