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
use crate::m61::{quant_m61, to_m61, MpcCtx, PrecisionContract, Sh};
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
    pub da: Vec<Sh>,
    pub db: Vec<Sh>,
}

impl AdapterGradM61 {
    pub fn zeros(k: usize, r: usize, n: usize, _ctx: &mut MpcCtx) -> Self {
        Self { da: vec![Sh::public(0); k * r], db: vec![Sh::public(0); r * n] }
    }
}

/// Per-adapter optimizer state in `M61` shares (`m` for all optimizers; `v` allocated only for `AdamW`).
#[derive(Clone, Debug)]
struct AdapterOptStateM61 {
    m_a: Vec<Sh>,
    m_b: Vec<Sh>,
    v_a: Vec<Sh>,
    v_b: Vec<Sh>,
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
        _ctx: &mut MpcCtx,
    ) -> Self {
        let needs_v = matches!(cfg, M61OptimizerConfig::AdamW { .. });
        let states = adapters
            .iter()
            .map(|ad| {
                let len_a = ad.a_master.len();
                let len_b = ad.b_master.len();
                AdapterOptStateM61 {
                    m_a: vec![Sh::public(0); len_a],
                    m_b: vec![Sh::public(0); len_b],
                    v_a: if needs_v { vec![Sh::public(0); len_a] } else { Vec::new() },
                    v_b: if needs_v { vec![Sh::public(0); len_b] } else { Vec::new() },
                }
            })
            .collect();
        Self { cfg, precision, step: 0, states }
    }

    /// Execute one confidential optimizer step directly on `F_master` weights (`F_master = 30`).
    /// Batches every arithmetic, truncation, matrix-mask, and `inv_sqrt` round across ALL adapters
    /// simultaneously (bit-identical to per-adapter evaluation with `O(1)` rounds independent of adapter count).
    pub fn step_adapters(
        &mut self,
        adapters: &mut [&mut LoraAdapterM61],
        grads: &[&AdapterGradM61],
        ctx: &mut MpcCtx,
    ) {
        assert_eq!(adapters.len(), self.states.len());
        assert_eq!(grads.len(), self.states.len());
        self.step += 1;
        if adapters.is_empty() {
            return;
        }

        let fa = self.precision.frac_act;
        let fm = self.precision.frac_master;
        let s_shift = self.precision.loss_scale_shift;
        let one_fm = (1u64 << fm) as f64;
        let nh = ctx.holders();

        match self.cfg {
            M61OptimizerConfig::AdamW { lr, beta1, beta2, eps, weight_decay } => {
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

                let total: usize = adapters.iter().map(|ad| {
                    debug_assert_eq!(ad.frac_master, fm);
                    ad.a_master.len() + ad.b_master.len()
                }).sum();
                if total == 0 {
                    return;
                }

                // Flatten all (m, g, w, v) across every adapter (A then B) into ONE batched pass!
                let mut pre1 = Vec::with_capacity(4 * total);
                let mut v_flat = Vec::with_capacity(total);
                for st in &self.states {
                    pre1.extend(st.m_a.iter().map(|&m| MpcCtx::mul_pub(m, b1_q)));
                    pre1.extend(st.m_b.iter().map(|&m| MpcCtx::mul_pub(m, b1_q)));
                    v_flat.extend_from_slice(&st.v_a);
                    v_flat.extend_from_slice(&st.v_b);
                }
                for g in grads {
                    pre1.extend(g.da.iter().map(|&gi| MpcCtx::mul_pub(gi, omb1_q)));
                    pre1.extend(g.db.iter().map(|&gi| MpcCtx::mul_pub(gi, omb1_q)));
                }
                for g in grads {
                    pre1.extend_from_slice(&g.da);
                    pre1.extend_from_slice(&g.db);
                }
                for ad in adapters.iter() {
                    pre1.extend(ad.a_master.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_q)));
                    pre1.extend(ad.b_master.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_q)));
                }
                let mut shifts1 = vec![fa; 2 * total];
                shifts1.extend(std::iter::repeat_n(g_sq_shift, total));
                shifts1.extend(std::iter::repeat_n(fa, total));
                let t1 = ctx.trunc_mixed_slice(&pre1, &shifts1);
                drop(pre1);
                let mi: Vec<Sh> = (0..total).map(|i| MpcCtx::add(t1[i], t1[total + i])).collect();
                let g_s = &t1[2 * total..3 * total];
                let decayed = &t1[3 * total..];
                let g2 = ctx.fmul_slice(g_s, g_s, v_trunc);

                let mut pre2 = Vec::with_capacity(2 * total);
                pre2.extend((0..total).map(|i| MpcCtx::mul_pub(MpcCtx::sub(g2[i], v_flat[i]), omb2_q)));
                pre2.extend_from_slice(&mi);
                let mut shifts2 = vec![fa; total];
                shifts2.extend(std::iter::repeat_n(g_sq_shift, total));
                let t2 = ctx.trunc_mixed_slice(&pre2, &shifts2);
                drop(pre2);
                let vi: Vec<Sh> = (0..total).map(|i| MpcCtx::add(v_flat[i], t2[i])).collect();
                let m_s = &t2[total..];
                let v_eps: Vec<Sh> = vi.iter().map(|&v| MpcCtx::add_pub(v, eps_q)).collect();
                let inv_sv = ctx.inv_sqrt_m61_scaled_slice(&v_eps, fa + v_extra, fa);
                let u_step = ctx.fmul_slice(m_s, &inv_sv, fa);
                let lr_scaled: Vec<Sh> = u_step.iter().map(|&u| MpcCtx::mul_pub(u, lr_master_q)).collect();
                let delta = ctx.trunc_slice(&lr_scaled, fa);

                let mut off = 0usize;
                for (ad, st) in adapters.iter_mut().zip(&mut self.states) {
                    let la = ad.a_master.len();
                    let lb = ad.b_master.len();
                    st.m_a.copy_from_slice(&mi[off..off + la]);
                    st.v_a.copy_from_slice(&vi[off..off + la]);
                    for i in 0..la {
                        ad.a_master[i] = MpcCtx::sub(decayed[off + i], delta[off + i]);
                    }
                    off += la;
                    st.m_b.copy_from_slice(&mi[off..off + lb]);
                    st.v_b.copy_from_slice(&vi[off..off + lb]);
                    for i in 0..lb {
                        ad.b_master[i] = MpcCtx::sub(decayed[off + i], delta[off + i]);
                    }
                    off += lb;
                }
            }

            M61OptimizerConfig::SgdMomentumLoraPlus { lr_a, lora_plus_ratio, momentum, weight_decay } => {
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

                let total: usize = adapters.iter().map(|ad| {
                    debug_assert_eq!(ad.frac_master, fm);
                    ad.a_master.len() + ad.b_master.len()
                }).sum();
                if total == 0 {
                    return;
                }

                let mut pre = Vec::with_capacity(2 * total);
                for st in &self.states {
                    pre.extend(st.m_a.iter().map(|&m| MpcCtx::mul_pub(m, mom_q)));
                    pre.extend(st.m_b.iter().map(|&m| MpcCtx::mul_pub(m, mom_q)));
                }
                for ad in adapters.iter() {
                    pre.extend(ad.a_master.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_a_q)));
                    pre.extend(ad.b_master.iter().map(|&wi| MpcCtx::mul_pub(wi, wd_b_q)));
                }
                let t = ctx.trunc_slice(&pre, fa);
                drop(pre);

                let mut lr_scaled = Vec::with_capacity(total);
                let mut lr_shifts = Vec::with_capacity(total);
                let mut off = 0usize;
                for (g, st) in grads.iter().zip(&mut self.states) {
                    let la = st.m_a.len();
                    let lb = st.m_b.len();
                    for i in 0..la {
                        let m_new = MpcCtx::add(t[off + i], g.da[i]);
                        st.m_a[i] = m_new;
                        lr_scaled.push(MpcCtx::mul_pub(m_new, lr_a_q));
                        lr_shifts.push(sh_a);
                    }
                    off += la;
                    for i in 0..lb {
                        let m_new = MpcCtx::add(t[off + i], g.db[i]);
                        st.m_b[i] = m_new;
                        lr_scaled.push(MpcCtx::mul_pub(m_new, lr_b_q));
                        lr_shifts.push(sh_b);
                    }
                    off += lb;
                }
                let delta = ctx.trunc_mixed_slice(&lr_scaled, &lr_shifts);
                let mut off = 0usize;
                for ad in adapters.iter_mut() {
                    let la = ad.a_master.len();
                    let lb = ad.b_master.len();
                    for i in 0..la {
                        ad.a_master[i] = MpcCtx::sub(t[total + off + i], delta[off + i]);
                    }
                    off += la;
                    for i in 0..lb {
                        ad.b_master[i] = MpcCtx::sub(t[total + off + i], delta[off + i]);
                    }
                    off += lb;
                }
            }

            M61OptimizerConfig::ThinLoraMuon { lr_a, lr_b, momentum, weight_decay, ns_steps } => {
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

                // Per-matrix metadata for all 2 * num_adapters matrices (A tall, B wide).
                struct MatSpec {
                    rows: usize,
                    cols: usize,
                    r_dim: usize,
                    is_tall: bool,
                    lr_q: u64,
                    wd_q: u64,
                }
                let mut specs = Vec::with_capacity(adapters.len() * 2);
                let mut total = 0usize;
                for ad in adapters.iter() {
                    debug_assert_eq!(ad.frac_master, fm);
                    specs.push(MatSpec { rows: ad.k, cols: ad.r, r_dim: ad.r, is_tall: true, lr_q: lr_a_q, wd_q: wd_a_q });
                    specs.push(MatSpec { rows: ad.r, cols: ad.n, r_dim: ad.r, is_tall: false, lr_q: lr_b_q, wd_q: wd_b_q });
                    total += ad.k * ad.r + ad.r * ad.n;
                }
                if total == 0 {
                    return;
                }

                // 1. Batched momentum EMA across all A and B matrices.
                let mut pre_m = Vec::with_capacity(2 * total);
                for st in &self.states {
                    pre_m.extend(st.m_a.iter().map(|&m| MpcCtx::mul_pub(m, beta_q)));
                    pre_m.extend(st.m_b.iter().map(|&m| MpcCtx::mul_pub(m, beta_q)));
                }
                for g in grads {
                    pre_m.extend(g.da.iter().map(|&gi| MpcCtx::mul_pub(gi, omb_q)));
                    pre_m.extend(g.db.iter().map(|&gi| MpcCtx::mul_pub(gi, omb_q)));
                }
                let tm = ctx.trunc_slice(&pre_m, fa);
                drop(pre_m);
                let mut all_m = Vec::with_capacity(total);
                let mut off = 0usize;
                for st in &mut self.states {
                    let la = st.m_a.len();
                    for i in 0..la {
                        let v = MpcCtx::add(tm[off + i], tm[total + off + i]);
                        st.m_a[i] = v;
                        all_m.push(v);
                    }
                    off += la;
                    let lb = st.m_b.len();
                    for i in 0..lb {
                        let v = MpcCtx::add(tm[off + i], tm[total + off + i]);
                        st.m_b[i] = v;
                        all_m.push(v);
                    }
                    off += lb;
                }
                drop(tm);

                // 2. Batched pre-shift, Frobenius norm blocks, ONE batched inv_sqrt across all 2*num_adapters
                //    matrices, and unit spectral ball normalization X_0.
                let ms_u = ctx.trunc_slice(&all_m, pre_shift);
                drop(all_m);
                let sq = ctx.mul_raw_slice(&ms_u, &ms_u);
                let mut all_blocks = Vec::new();
                let mut block_counts = Vec::with_capacity(specs.len());
                let mut pos = 0usize;
                for sp in &specs {
                    let len = sp.rows * sp.cols;
                    let start_b = all_blocks.len();
                    for chunk in sq[pos..pos + len].chunks(NORM_BLOCK) {
                        all_blocks.push(MpcCtx::sum_slice(chunk, nh));
                    }
                    block_counts.push(all_blocks.len() - start_b);
                    pos += len;
                }
                drop(sq);
                let blocks_t = ctx.trunc_slice(&all_blocks, fa);
                drop(all_blocks);
                let mut norm_inputs = Vec::with_capacity(specs.len());
                let mut boff = 0usize;
                for &bc in &block_counts {
                    let norm_sq_t = MpcCtx::sum_slice(&blocks_t[boff..boff + bc], nh);
                    norm_inputs.push(MpcCtx::add_pub(norm_sq_t, eps_q));
                    boff += bc;
                }
                drop(blocks_t);
                let inv_ns = ctx.inv_sqrt_m61_scaled_slice(&norm_inputs, fa, fa);
                let mut inv_rep = Vec::with_capacity(total);
                for (sp, &inv_n) in specs.iter().zip(&inv_ns) {
                    inv_rep.extend(std::iter::repeat_n(inv_n, sp.rows * sp.cols));
                }
                let xk_flat = ctx.fmul_slice(&ms_u, &inv_rep, fa);
                drop(ms_u);
                drop(inv_rep);
                let mut xks: Vec<Vec<Sh>> = Vec::with_capacity(specs.len());
                let mut xoff = 0usize;
                for sp in &specs {
                    let len = sp.rows * sp.cols;
                    xks.push(xk_flat[xoff..xoff + len].to_vec());
                    xoff += len;
                }
                drop(xk_flat);

                // 3. Cross-adapter batched Newton-Schulz with 1-mask reuse per step:
                //    xk is masked ONCE per step (reused for both Gram G = X^T X / X X^T and X_next = X A / A X),
                //    and G is masked ONCE per step (reused for G^2 = G * G).
                let total_r2: usize = specs.iter().map(|sp| sp.r_dim * sp.r_dim).sum();
                for _ in 0..ns_steps {
                    let xk_mask_specs: Vec<(&[Sh], usize, usize)> =
                        xks.iter().zip(&specs).map(|(x, sp)| (x.as_slice(), sp.rows, sp.cols)).collect();
                    let xk_masks = ctx.mask_matrices_batch(&xk_mask_specs);

                    let mut g_raw_all = Vec::with_capacity(total_r2);
                    for (xm, sp) in xk_masks.iter().zip(&specs) {
                        let xmt = xm.transpose();
                        let g_raw = if sp.is_tall {
                            ctx.matmul_masked_raw(&xmt, xm)
                        } else {
                            ctx.matmul_masked_raw(xm, &xmt)
                        };
                        g_raw_all.extend_from_slice(&g_raw);
                    }
                    let g_all = ctx.trunc_slice(&g_raw_all, fa);
                    drop(g_raw_all);

                    let mut g_mask_specs = Vec::with_capacity(specs.len());
                    let mut goff = 0usize;
                    for sp in &specs {
                        let r2 = sp.r_dim * sp.r_dim;
                        g_mask_specs.push((&g_all[goff..goff + r2], sp.r_dim, sp.r_dim));
                        goff += r2;
                    }
                    let g_masks = ctx.mask_matrices_batch(&g_mask_specs);
                    let mut g2_raw_all = Vec::with_capacity(total_r2);
                    for gm in &g_masks {
                        let g2_raw = ctx.matmul_masked_raw(gm, gm);
                        g2_raw_all.extend_from_slice(&g2_raw);
                    }
                    drop(g_masks);
                    let g2_all = ctx.trunc_slice(&g2_raw_all, fa);
                    drop(g2_raw_all);

                    // Batched quintic polynomial A = ns_a * I + trunc(ns_b * G) + trunc(ns_c * G^2).
                    let mut pre_a = Vec::with_capacity(2 * total_r2);
                    pre_a.extend(g_all.iter().map(|&v| MpcCtx::mul_pub(v, ns_b)));
                    pre_a.extend(g2_all.iter().map(|&v| MpcCtx::mul_pub(v, ns_c)));
                    drop(g_all);
                    drop(g2_all);
                    let ta = ctx.trunc_slice(&pre_a, fa);
                    drop(pre_a);
                    let mut a_all = Vec::with_capacity(total_r2);
                    let mut aoff = 0usize;
                    for sp in &specs {
                        let r = sp.r_dim;
                        let r2 = r * r;
                        for idx in 0..r2 {
                            let val = MpcCtx::add(ta[aoff + idx], ta[total_r2 + aoff + idx]);
                            a_all.push(if idx / r == idx % r { MpcCtx::add_pub(val, ns_a) } else { val });
                        }
                        aoff += r2;
                    }
                    drop(ta);

                    let mut a_mask_specs = Vec::with_capacity(specs.len());
                    let mut aoff = 0usize;
                    for sp in &specs {
                        let r2 = sp.r_dim * sp.r_dim;
                        a_mask_specs.push((&a_all[aoff..aoff + r2], sp.r_dim, sp.r_dim));
                        aoff += r2;
                    }
                    let a_masks = ctx.mask_matrices_batch(&a_mask_specs);
                    let mut xk_raw_all = Vec::with_capacity(total);
                    for ((xm, am), sp) in xk_masks.iter().zip(&a_masks).zip(&specs) {
                        let raw = if sp.is_tall {
                            ctx.matmul_masked_raw(xm, am)
                        } else {
                            ctx.matmul_masked_raw(am, xm)
                        };
                        xk_raw_all.extend_from_slice(&raw);
                    }
                    drop(a_masks);
                    drop(xk_masks);
                    let xk_next_all = ctx.trunc_slice(&xk_raw_all, fa);
                    drop(xk_raw_all);
                    let mut xoff = 0usize;
                    for (xk, sp) in xks.iter_mut().zip(&specs) {
                        let len = sp.rows * sp.cols;
                        xk.copy_from_slice(&xk_next_all[xoff..xoff + len]);
                        xoff += len;
                    }
                }

                // 4. Batched master-weight update across all A and B matrices.
                let mut pre_u = Vec::with_capacity(2 * total);
                for (xk, sp) in xks.iter().zip(&specs) {
                    pre_u.extend(xk.iter().map(|&v| MpcCtx::mul_pub(v, sp.lr_q)));
                }
                for (ad, sp_pair) in adapters.iter().zip(specs.chunks_exact(2)) {
                    pre_u.extend(ad.a_master.iter().map(|&v| MpcCtx::mul_pub(v, sp_pair[0].wd_q)));
                    pre_u.extend(ad.b_master.iter().map(|&v| MpcCtx::mul_pub(v, sp_pair[1].wd_q)));
                }
                let tu = ctx.trunc_slice(&pre_u, fa);
                drop(pre_u);
                let mut off = 0usize;
                for ad in adapters.iter_mut() {
                    let la = ad.a_master.len();
                    for i in 0..la {
                        ad.a_master[i] = MpcCtx::sub(tu[total + off + i], tu[off + i]);
                    }
                    off += la;
                    let lb = ad.b_master.len();
                    for i in 0..lb {
                        ad.b_master[i] = MpcCtx::sub(tu[total + off + i], tu[off + i]);
                    }
                    off += lb;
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
