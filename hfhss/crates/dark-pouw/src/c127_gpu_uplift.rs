// SPDX-License-Identifier: AGPL-3.0-or-later
//! The ordinary dense-key [`GpuCkks`] evaluator, the gap-rich `1`-limb uplift ([`crate::partial_uplift`]) and the `1`-scalar `RMSNorm` refresh on the 30-bit Vulkan
//! pipeline ([`crate::c127_gpu`]: `ntt32`, `slot32`, `pw32`, `auto32`, `ks_r32`, `xof_a32`).
//!
//! Every stage runs on device-resident residues ([`DevCt`]). The ingress ciphertext is uploaded once (one limb, or the
//! `18 n_sub` subring residues), the evaluation keys once ([`GpuUplift::new`]); the public plaintexts the stages need
//! (`CoeffToSlot_W` diagonals, bias encodings, graft integers) are computed on the host from public data only. Nothing
//! is read back until the caller downloads a result.
//!
//! Bookkeeping comes from the functions the CPU path itself uses (`CkksEngine::*_meta`,
//! `PartialUpliftServer::*_meta`), and every residue operation is canonical modular arithmetic or a deterministic
//! centred lift, so each device stage equals its CPU counterpart bit for bit, residues and bookkeeping
//! (`tests::gpu_uplift_and_1scalar_rmsnorm_match_cpu_bit_exact`).

use crate::c127_coeff_gemm::{CkksChannelCt, CkksEngine, CkksServerKeys, CtMeta};
use crate::c127_ctct_lora::{KsKey, RVecCt, DEG_W};
use crate::c127_gpu::{dev32_to_mont64, mont32_of, mont64_to_dev32, pw32, DVec32, DevRKey32, DevWeights, GpuFhe};
use crate::partial_uplift::{
    coeff_to_slot_w_diagonals, cts_w_diag_scale, embed_subring, eval_w_const_poly, expand_subring_a,
    promote_meta, public_subgaussian_round_factor, CoeffToSlotWPlan, IngressCiphertext1Limb, PartialUpliftServer,
    SubringIngress1Limb, WrapStripSpec, ANGLE_RADIX, P12_GUARD,
};
use crate::single_server_fhe::GatedFfnWeights;
use std::collections::BTreeMap;
use std::f64::consts::PI;

/// A device-resident `k`-channel ciphertext: `b[j]`, `a[j]` modulo ring prime `j` (32-bit Montgomery residues in the
/// CPU layout) and its bookkeeping.
pub struct DevCt {
    pub b: Vec<DVec32>,
    pub a: Vec<DVec32>,
    pub meta: CtMeta,
}

impl DevCt {
    pub fn level(&self) -> usize {
        self.b.len()
    }
}

/// One [`GatedFfnWeights`] layer with its three `int8` matrices resident on the device.
pub struct DevFfnWeights {
    pub d_model: usize,
    pub d_ff: usize,
    pub w1: DevWeights,
    pub w2: DevWeights,
    pub w_out: DevWeights,
    pub b1: Option<Vec<f64>>,
    pub b2: Option<Vec<f64>>,
    pub b_out: Option<Vec<f64>>,
    pub w_quant: f64,
}

/// `v mod p` in 32-bit Montgomery form (`PrimeRing::from_i128` on the device side).
fn int_mont32(v: i128, p: u64) -> u32 {
    mont32_of(v.rem_euclid(p as i128) as u64, p)
}

/// Dense 30-bit CKKS evaluator. Only the ordinary relinearization key
/// is needed for a sequence of bilinear FFNs. No uplift or rotation keys.
pub struct GpuCkks<'s, 'r> {
    eng: &'s CkksEngine<'r>,
    keys: &'s CkksServerKeys,
    relin: DevRKey32,
    // Only public plaintexts. The level and exact scale are part of the
    // key because residual alignment can change a layer's input scale.
    biases: std::cell::RefCell<BiasCache>,
}

#[derive(Default)]
struct BiasCache {
    limit: usize,
    bytes: usize,
    entries: BTreeMap<(usize, u64, Vec<u64>), Vec<DVec32>>,
}

impl<'s, 'r> GpuCkks<'s, 'r> {
    pub fn new(g: &mut GpuFhe<'_>, eng: &'s CkksEngine<'r>, keys: &'s CkksServerKeys) -> Result<Self, String> {
        if !g.ring.is_rns30() || g.ring.n != eng.ring.n || g.ring.l != eng.ring.l
            || !g.ring.pr.iter().map(|p| p.p).eq(eng.ring.pr.iter().map(|p| p.p))
        {
            return Err("GpuCkks needs the evaluator's 30-bit ring on the device".into());
        }
        Ok(Self { eng, keys, relin: g.upload_rkey32(&keys.relin)?, biases: Default::default() })
    }

    /// Keep up to `bytes` of compact public bias planes in VRAM for
    /// repeated evaluations. Disabled by default; uncached layers stream.
    pub fn set_bias_cache_limit(&mut self, bytes: usize) -> Result<(), String> {
        let cache = self.biases.get_mut();
        if bytes < cache.bytes {
            return Err("bias cache limit is below current occupancy".into());
        }
        cache.limit = bytes;
        Ok(())
    }

    pub fn bias_cache_bytes(&self) -> usize {
        self.biases.borrow().bytes
    }

    pub fn free(self, g: &mut GpuFhe<'_>) {
        g.free_rkey32(self.relin);
        for d in self.biases.into_inner().entries.into_values().flatten() {
            g.free32(d);
        }
    }

    fn rl(&self) -> usize {
        self.eng.ring.rlen()
    }

    fn p(&self, j: usize) -> u64 {
        self.eng.ring.pr[j].p
    }

    // ------------------------------------------------------------------------
    // Transfers
    // ------------------------------------------------------------------------

    pub fn upload_ct(&self, g: &mut GpuFhe<'_>, x: &CkksChannelCt) -> Result<DevCt, String> {
        let mut b = Vec::with_capacity(x.level());
        let mut a = Vec::with_capacity(x.level());
        for j in 0..x.level() {
            b.push(g.upload32(&mont64_to_dev32(&x.ct.b[j], self.p(j)))?);
            a.push(g.upload32(&mont64_to_dev32(&x.ct.a[j], self.p(j)))?);
        }
        Ok(DevCt { b, a, meta: x.meta() })
    }

    pub fn download_ct(&self, g: &mut GpuFhe<'_>, x: &DevCt) -> Result<CkksChannelCt, String> {
        let mut b = Vec::with_capacity(x.level());
        let mut a = Vec::with_capacity(x.level());
        for j in 0..x.level() {
            b.push(dev32_to_mont64(&g.download32(&x.b[j])?, self.p(j)));
            a.push(dev32_to_mont64(&g.download32(&x.a[j])?, self.p(j)));
        }
        Ok(CkksChannelCt::with_meta(RVecCt { k: x.meta.k, b, a, seed_a: None }, x.meta))
    }

    pub fn free_ct(&self, g: &mut GpuFhe<'_>, x: DevCt) {
        for v in x.b.into_iter().chain(x.a) {
            g.free32(v);
        }
    }

    fn copy_limbs(&self, g: &mut GpuFhe<'_>, v: &[DVec32], lvl: usize) -> Result<Vec<DVec32>, String> {
        v[..lvl].iter().map(|x| g.copy32(x)).collect()
    }

    // ------------------------------------------------------------------------
    // Engine operations (`CkksEngine` on the device)
    // ------------------------------------------------------------------------

    /// `CkksEngine::try_add_channels`.
    pub fn add(&self, g: &mut GpuFhe<'_>, x: &DevCt, y: &DevCt) -> Result<DevCt, String> {
        let m = self.eng.add_meta(&x.meta, &y.meta)?;
        let mut b = Vec::with_capacity(m.level);
        let mut a = Vec::with_capacity(m.level);
        for j in 0..m.level {
            let bj = g.copy32(&x.b[j])?;
            g.pw32("add32", pw32::ADD, &bj, Some(&y.b[j]), None, j, j, 0, 0, 0)?;
            let aj = g.copy32(&x.a[j])?;
            g.pw32("add32", pw32::ADD, &aj, Some(&y.a[j]), None, j, j, 0, 0, 0)?;
            b.push(bj);
            a.push(aj);
        }
        Ok(DevCt { b, a, meta: m })
    }

    /// `CkksEngine::drop_level_to`.
    pub fn drop_to(&self, g: &mut GpuFhe<'_>, x: &DevCt, lvl: usize) -> Result<DevCt, String> {
        let meta = self.eng.drop_meta(&x.meta, lvl)?;
        Ok(DevCt { b: self.copy_limbs(g, &x.b, lvl)?, a: self.copy_limbs(g, &x.a, lvl)?, meta })
    }

    /// `CkksEngine::rescale` of an owned ciphertext.
    pub fn rescale_owned(&self, g: &mut GpuFhe<'_>, x: DevCt) -> Result<DevCt, String> {
        self.rescale_limbs_owned(g, x, 1)
    }

    /// `CkksEngine::rescale_limbs` of an owned ciphertext: one `ModDown` dividing out the top `k_drop` primes.
    pub fn rescale_limbs_owned(&self, g: &mut GpuFhe<'_>, x: DevCt, k_drop: usize) -> Result<DevCt, String> {
        let eng = self.eng;
        eng.check_meta_budget(&x.meta).map_err(|e| format!("rescale_limbs input overflowed Q_lvl / 2: {e}"))?;
        let lvl = x.level();
        if k_drop == 0 || lvl <= k_drop {
            return Err(format!("cannot drop {k_drop} limbs from level {lvl}"));
        }
        let meta = eng.rescale_meta(&x.meta, k_drop);
        let drop_idx: Vec<usize> = (lvl - k_drop..lvl).collect();
        let b = g.mod_down32(x.b, &drop_idx, 1)?;
        let a = g.mod_down32(x.a, &drop_idx, 1)?;
        eng.check_meta_budget(&meta).map_err(|e| format!("rescale_limbs output overflowed Q / 2: {e}"))?;
        Ok(DevCt { b, a, meta })
    }

    pub fn rescale(&self, g: &mut GpuFhe<'_>, x: &DevCt) -> Result<DevCt, String> {
        let lvl = x.level();
        let c = DevCt { b: self.copy_limbs(g, &x.b, lvl)?, a: self.copy_limbs(g, &x.a, lvl)?, meta: x.meta };
        self.rescale_owned(g, c)
    }

    /// Multiplies every residue of `x` by the integer `s` in place (bookkeeping unchanged).
    fn scale_int_in_place(&self, g: &mut GpuFhe<'_>, x: &DevCt, s: i128) -> Result<(), String> {
        for j in 0..x.level() {
            let c = int_mont32(s, self.p(j));
            g.pw32("scale32", pw32::SCALE_C, &x.b[j], None, None, j, j, 0, c, 0)?;
            g.pw32("scale32", pw32::SCALE_C, &x.a[j], None, None, j, j, 0, c, 0)?;
        }
        Ok(())
    }

    /// `CkksEngine::add_bias_plain` with the same bias on every channel.
    pub fn add_bias(&self, g: &mut GpuFhe<'_>, x: DevCt, value: f64) -> Result<DevCt, String> {
        let k = x.meta.k;
        self.add_bias_channels(g, x, &vec![value; k])
    }

    /// `CkksEngine::add_bias_plain`: the public bias `bias[c]` on channel `c`. The encodings are public plaintexts
    /// computed on the host (one per distinct value) and uploaded; the ciphertext stays on the device.
    pub fn add_bias_channels(&self, g: &mut GpuFhe<'_>, x: DevCt, bias: &[f64]) -> Result<DevCt, String> {
        let eng = self.eng;
        let (k, lvl) = (x.meta.k, x.level());
        if bias.len() != k {
            return Err(format!("add_bias_plain: {} biases for {k} channels", bias.len()));
        }
        let meta = eng.bias_meta(&x.meta, bias);
        eng.check_meta_budget(&meta).map_err(|e| format!("add_bias_plain overflowed Q_lvl / 2: {e}"))?;
        let mut cache = self.biases.borrow_mut();
        let key = (cache.limit > 0).then(|| (lvl, x.meta.scale.to_bits(), bias.iter().map(|v| v.to_bits()).collect()));
        let add = |g: &mut GpuFhe<'_>, j: usize, d: &DVec32| {
            g.add_planes32(j, &x.b[j], d)
        };
        if let Some(hit) = key.as_ref().and_then(|k| cache.entries.get(k)) {
            for (j, d) in hit.iter().enumerate() {
                add(g, j, d)?;
            }
        } else {
            let mut enc = BTreeMap::new();
            for &v in bias {
                enc.entry(v.to_bits()).or_insert_with(|| eng.bias_planes(v, x.meta.scale, lvl));
            }
            let bytes = k * lvl * DEG_W * 4;
            let retain = key.filter(|_| bytes <= cache.limit - cache.bytes);
            let mut expanded = Vec::new();
            for j in 0..lvl {
                let per: BTreeMap<u64, Vec<u32>> = enc.iter().map(|(&bits, pt)| (bits, mont64_to_dev32(&pt[j], self.p(j)))).collect();
                let rep: Vec<u32> = bias.iter().flat_map(|v| per[&v.to_bits()].iter().copied()).collect();
                let d = g.upload32(&rep)?;
                add(g, j, &d)?;
                if retain.is_some() {
                    expanded.push(d);
                } else {
                    g.free32(d);
                }
            }
            if let Some(key) = retain {
                cache.entries.insert(key, expanded);
                cache.bytes += bytes;
            }
        }
        Ok(DevCt { meta, ..x })
    }

    /// Relinearization of `(d0, d1, d2)` over primes `0..lvl` into `(d0, d1)` with the `s^2` key (in place).
    fn relin_into(&self, g: &mut GpuFhe<'_>, d0: &[DVec32], d1: &[DVec32], d2: Vec<DVec32>) -> Result<(), String> {
        let lay = &self.keys.layout;
        let lvl = d2.len();
        let len = d2[0].len;
        let digits = g.mod_up32(&d2, lay)?;
        for v in d2 {
            g.free32(v);
        }
        let acc = g.zero_qp32(len, lvl, lay.specials.len())?;
        g.ks_acc_rkey32(&digits, lvl, (1, 0), &self.relin, &acc)?;
        g.free_digits32(digits);
        let [u0, u1] = acc;
        let ks0 = g.mod_down32(u0, &lay.specials, 1)?;
        let ks1 = g.mod_down32(u1, &lay.specials, 1)?;
        for j in 0..lvl {
            g.pw32("relin_add32", pw32::ADD, &d0[j], Some(&ks0[j]), None, j, j, 0, 0, 0)?;
            g.pw32("relin_add32", pw32::ADD, &d1[j], Some(&ks1[j]), None, j, j, 0, 0, 0)?;
        }
        for v in ks0.into_iter().chain(ks1) {
            g.free32(v);
        }
        Ok(())
    }

    /// `CkksEngine::bilinear_gate`.
    pub fn bilinear(&self, g: &mut GpuFhe<'_>, u: &DevCt, v: &DevCt) -> Result<DevCt, String> {
        self.bilinear_limbs(g, u, v, 1)
    }

    /// `CkksEngine::bilinear_gate_limbs`: Hadamard tensor, relinearization, `k_drop`-limb rescale.
    pub fn bilinear_limbs(&self, g: &mut GpuFhe<'_>, u: &DevCt, v: &DevCt, k_drop: usize) -> Result<DevCt, String> {
        let eng = self.eng;
        eng.check_meta_budget(&u.meta).map_err(|e| format!("bilinear_gate left operand overflowed Q / 2: {e}"))?;
        eng.check_meta_budget(&v.meta).map_err(|e| format!("bilinear_gate right operand overflowed Q / 2: {e}"))?;
        let lvl = u.level().min(v.level());
        if u.meta.k != v.meta.k || k_drop == 0 || lvl <= k_drop {
            return Err(format!("bilinear_gate: channels {} / {}, level {lvl}", u.meta.k, v.meta.k));
        }
        let (mut d0, mut d1, mut d2) = (Vec::new(), Vec::new(), Vec::new());
        for j in 0..lvl {
            let len = u.b[j].len;
            let x0 = g.alloc32(len)?;
            g.pw32("tensor32", pw32::MUL_V, &x0, Some(&u.b[j]), Some(&v.b[j]), j, j, 0, 0, 0)?;
            let x1 = g.alloc32(len)?;
            g.pw32("tensor32", pw32::MUL_V, &x1, Some(&u.b[j]), Some(&v.a[j]), j, j, 0, 0, 0)?;
            g.pw32("tensor32", pw32::MULADD_V, &x1, Some(&u.a[j]), Some(&v.b[j]), j, j, 0, 0, 0)?;
            let x2 = g.alloc32(len)?;
            g.pw32("tensor32", pw32::MUL_V, &x2, Some(&u.a[j]), Some(&v.a[j]), j, j, 0, 0, 0)?;
            d0.push(x0);
            d1.push(x1);
            d2.push(x2);
        }
        self.relin_into(g, &d0, &d1, d2)?;
        let raw = DevCt { b: d0, a: d1, meta: eng.bilinear_raw_meta(&u.meta, &v.meta, self.keys) };
        self.rescale_limbs_owned(g, raw, k_drop)
    }

    /// `CkksEngine::inner_product_hoisted_limbs` with `k_drop = 1` (`sum_c u_c v_c`, one channel).
    pub fn inner_product(&self, g: &mut GpuFhe<'_>, u: &DevCt, v: &DevCt) -> Result<DevCt, String> {
        let eng = self.eng;
        eng.check_meta_budget(&u.meta).map_err(|e| format!("inner_product_hoisted left operand overflowed Q / 2: {e}"))?;
        eng.check_meta_budget(&v.meta).map_err(|e| format!("inner_product_hoisted right operand overflowed Q / 2: {e}"))?;
        let (k, lvl, rl) = (u.meta.k, u.level().min(v.level()), self.rl());
        if v.meta.k != k || lvl <= 1 {
            return Err(format!("inner_product_hoisted: channels {k} / {}, level {lvl}", v.meta.k));
        }
        let (mut d0, mut d1, mut d2) = (Vec::new(), Vec::new(), Vec::new());
        for j in 0..lvl {
            let x0 = g.alloc32(rl)?;
            g.dot_ch32(j, &x0, &u.b[j], &v.b[j], k, false)?;
            let x1 = g.alloc32(rl)?;
            g.dot_ch32(j, &x1, &u.b[j], &v.a[j], k, false)?;
            g.dot_ch32(j, &x1, &u.a[j], &v.b[j], k, true)?;
            let x2 = g.alloc32(rl)?;
            g.dot_ch32(j, &x2, &u.a[j], &v.a[j], k, false)?;
            d0.push(x0);
            d1.push(x1);
            d2.push(x2);
        }
        self.relin_into(g, &d0, &d1, d2)?;
        let raw = DevCt { b: d0, a: d1, meta: eng.inner_product_raw_meta(&u.meta, &v.meta, self.keys) };
        self.rescale_owned(g, raw)
    }

    // ------------------------------------------------------------------------
    // Gated FFN (`SingleServerEvaluator::eval_ffn_layer` on the device)
    // ------------------------------------------------------------------------

    /// Uploads one layer's public `int8` weights for [`GpuFhe::gemm_pt32`] (once per model, not per token).
    pub fn upload_ffn(&self, g: &mut GpuFhe<'_>, w: &GatedFfnWeights) -> Result<DevFfnWeights, String> {
        Ok(DevFfnWeights {
            d_model: w.d_model,
            d_ff: w.d_ff,
            w1: g.upload_weights(&w.w1_i8, w.d_model, w.d_ff)?,
            w2: g.upload_weights(&w.w2_i8, w.d_model, w.d_ff)?,
            w_out: g.upload_weights(&w.w_out_i8, w.d_ff, w.d_model)?,
            b1: w.b1.clone(),
            b2: w.b2.clone(),
            b_out: w.b_out.clone(),
            w_quant: w.w_quant,
        })
    }

    pub fn free_ffn(&self, g: &mut GpuFhe<'_>, w: DevFfnWeights) {
        g.free_weights(w.w1);
        g.free_weights(w.w2);
        g.free_weights(w.w_out);
    }

    /// `CkksEngine::matmul_plain_grafted`: the plaintext-weight 30-bit RNS GEMM (`gemm_pt32`) on every limb of `b`
    /// and `a`, and with `rescale_spec = Some((k_drop, target_scale))` the graft integer
    /// `s_int = round(target_scale q_div / (scale w_quant))` and a `k_drop`-limb `ModDown` onto `target_scale`.
    pub fn matmul_plain_grafted(
        &self,
        g: &mut GpuFhe<'_>,
        x: &DevCt,
        w: &DevWeights,
        w_quant: f64,
        rescale_spec: Option<(usize, f64)>,
    ) -> Result<DevCt, String> {
        let eng = self.eng;
        eng.check_meta_budget(&x.meta).map_err(|e| format!("matmul_plain input overflowed Q_lvl / 2: {e}"))?;
        if x.meta.k != w.k {
            return Err(format!("matmul_plain: {} channels into a {} x {} weight", x.meta.k, w.k, w.n_out));
        }
        if let Some((k_drop, _)) = rescale_spec {
            if k_drop == 0 || x.level() <= k_drop {
                return Err(format!("matmul_plain_grafted needs lvl > {k_drop}, got {}", x.level()));
            }
        }
        let (graft, raw_meta) = eng.plain_gemm_meta(&x.meta, w.max_col_l1, w.n_out, w_quant, rescale_spec);
        let rl = self.rl();
        let (mut b, mut a) = (Vec::with_capacity(x.level()), Vec::with_capacity(x.level()));
        for j in 0..x.level() {
            let bj = g.alloc32(w.n_out * rl)?;
            g.gemm_pt32(j, &x.b[j], rl, w, &bj)?;
            let aj = g.alloc32(w.n_out * rl)?;
            g.gemm_pt32(j, &x.a[j], rl, w, &aj)?;
            b.push(bj);
            a.push(aj);
        }
        let raw = DevCt { b, a, meta: raw_meta };
        match (rescale_spec, graft) {
            (Some((k_drop, _)), Some(s_int)) => {
                self.scale_int_in_place(g, &raw, s_int as i128)?;
                self.rescale_limbs_owned(g, raw, k_drop)
            }
            _ => {
                if let Err(e) = eng.check_meta_budget(&raw.meta) {
                    self.free_ct(g, raw);
                    return Err(format!("unrescaled matmul_plain overflowed Q_lvl / 2: {e}"));
                }
                Ok(raw)
            }
        }
    }

    /// `SingleServerEvaluator::eval_ffn_layer` with `k_drop` limbs per rescale:
    /// `X -> (X W_1 + b_1) ⊙ (X W_2 + b_2) -> ModDown(k_drop) -> H W_out + b_out -> ModDown(k_drop) + X`.
    /// Every residue stays in device memory; the host supplies only the public bias encodings.
    pub fn eval_ffn_layer(&self, g: &mut GpuFhe<'_>, x: &DevCt, w: &DevFfnWeights, k_drop: usize) -> Result<DevCt, String> {
        let lvl_in = x.level();
        if lvl_in <= 2 * k_drop {
            return Err(format!("eval_ffn_layer requires level > {}, got level {lvl_in}", 2 * k_drop));
        }
        let target_scale = x.meta.scale;
        let mut u = self.matmul_plain_grafted(g, x, &w.w1, w.w_quant, None)?;
        if let Some(b1) = &w.b1 {
            u = self.add_bias_channels(g, u, b1)?;
        }
        let mut v = self.matmul_plain_grafted(g, x, &w.w2, w.w_quant, None)?;
        if let Some(b2) = &w.b2 {
            v = self.add_bias_channels(g, v, b2)?;
        }
        let gate = self.bilinear_limbs(g, &u, &v, k_drop)?;
        self.free_ct(g, u);
        self.free_ct(g, v);
        let mut p = self.matmul_plain_grafted(g, &gate, &w.w_out, w.w_quant, Some((k_drop, target_scale)))?;
        self.free_ct(g, gate);
        if let Some(bo) = &w.b_out {
            p = self.add_bias_channels(g, p, bo)?;
        }
        // Dropping levels keeps the low limbs of x. Add that borrowed
        // prefix to the owned projection without copying either operand.
        let aligned = self.eng.drop_meta(&x.meta, p.level())?;
        p.meta = self.eng.add_meta(&p.meta, &aligned)?;
        for j in 0..p.level() {
            g.pw32("residual32", pw32::ADD, &p.b[j], Some(&x.b[j]), None, j, j, 0, 0, 0)?;
            g.pw32("residual32", pw32::ADD, &p.a[j], Some(&x.a[j]), None, j, j, 0, 0, 0)?;
        }
        Ok(p)
    }
}

/// The uplift server's evaluation keys on the device, plus the CPU server whose bookkeeping and public plaintexts the
/// device path shares.
pub struct GpuUplift<'s, 'r> {
    pub srv: &'s PartialUpliftServer<'r>,
    encap: DevRKey32,
    dense: GpuCkks<'s, 'r>,
    trace_x: BTreeMap<usize, DevRKey32>,
    w_rot: BTreeMap<usize, DevRKey32>,
}

impl<'s, 'r> std::ops::Deref for GpuUplift<'s, 'r> {
    type Target = GpuCkks<'s, 'r>;

    fn deref(&self) -> &Self::Target {
        &self.dense
    }
}

impl<'s, 'r> GpuUplift<'s, 'r> {
    /// Uploads `srv.keys` (encapsulation, relinearization, `Trace_X`, and `W`-rotation keys).
    pub fn new(g: &mut GpuFhe<'_>, srv: &'s PartialUpliftServer<'r>) -> Result<Self, String> {
        let keys = srv.keys;
        let dense = GpuCkks::new(g, srv.eng, &keys.ckks)?;
        let encap = g.upload_rkey32(&keys.encap_ks)?;
        let mut trace_x = BTreeMap::new();
        for (&h, key) in &keys.trace_x_keys {
            trace_x.insert(h, g.upload_rkey32(key)?);
        }
        let mut w_rot = BTreeMap::new();
        for (&rot, key) in &keys.w_rot_keys {
            w_rot.insert(rot, g.upload_rkey32(key)?);
        }
        Ok(Self { srv, encap, dense, trace_x, w_rot })
    }

    pub fn free(self, g: &mut GpuFhe<'_>) {
        g.free_rkey32(self.encap);
        self.dense.free(g);
        for key in self.trace_x.into_values().chain(self.w_rot.into_values()) {
            g.free_rkey32(key);
        }
    }

    /// `PartialUpliftServer::apply_automorphism`: one key-switched `(h, rot)` automorphism.
    fn automorphism_ks(&self, g: &mut GpuFhe<'_>, x: &DevCt, (h, rot): (usize, usize), key: &DevRKey32, cpu_key: &KsKey) -> Result<DevCt, String> {
        let lay = &self.srv.keys.ckks.layout;
        let lvl = x.level();
        let digits = g.mod_up32(&x.a, lay)?;
        let acc = g.zero_qp32(x.a[0].len, lvl, lay.specials.len())?;
        g.ks_acc_rkey32(&digits, lvl, (h, rot), key, &acc)?;
        g.free_digits32(digits);
        let [u0, u1] = acc;
        let b = g.mod_down32(u0, &lay.specials, 1)?;
        let a = g.mod_down32(u1, &lay.specials, 1)?;
        for j in 0..lvl {
            g.auto32(j, &b[j], &x.b[j], (h, rot), true)?;
        }
        Ok(DevCt { b, a, meta: self.srv.automorphism_meta(&x.meta, cpu_key) })
    }

    /// `PartialUpliftServer::mul_const_rescale_to_scale`.
    pub fn mul_const_rescale_to_scale(&self, g: &mut GpuFhe<'_>, x: &DevCt, alpha: f64, beta: f64, target_scale: f64) -> Result<DevCt, String> {
        let (alpha_int, raw_meta) = self.srv.const_graft_meta(&x.meta, alpha, target_scale);
        let lvl = x.level();
        let raw = DevCt { b: self.copy_limbs(g, &x.b, lvl)?, a: self.copy_limbs(g, &x.a, lvl)?, meta: raw_meta };
        self.scale_int_in_place(g, &raw, alpha_int)?;
        let res = self.rescale_owned(g, raw)?;
        if beta != 0.0 {
            return self.add_bias(g, res, beta);
        }
        Ok(res)
    }

    // ------------------------------------------------------------------------
    // Uplift stages
    // ------------------------------------------------------------------------

    /// `ModRaise` of `k` channels given as coefficient-domain residues modulo `q_0` (`b0`, `a0`, consumed),
    /// `KS(sk_sparse -> sk_dense)`, and the `log2(trace_n)`-step `Trace_X`.
    fn raise_encap_trace_coeffs(&self, g: &mut GpuFhe<'_>, b0: DVec32, a0: DVec32, k: usize, h_hamming: usize, trace_n: usize) -> Result<DevCt, String> {
        let srv = self.srv;
        let ring = srv.eng.ring;
        let lay = &srv.keys.ckks.layout;
        let (n, lvl0) = (ring.n, ring.l);
        let one0 = mont32_of(1, ring.pr[0].p);
        let raise = |g: &mut GpuFhe<'_>, c: &DVec32| -> Result<Vec<DVec32>, String> {
            (0..lvl0)
                .map(|j| {
                    let d = g.alloc32(c.len)?;
                    g.pw32("raise32", pw32::CONVERT, &d, Some(c), None, j, 0, one0, mont32_of(1, ring.pr[j].p), 0)?;
                    g.fwd32(j, &d)?;
                    Ok(d)
                })
                .collect()
        };
        let b_raise = raise(g, &b0)?;
        let a_raise = raise(g, &a0)?;
        g.free32(b0);
        g.free32(a0);
        let digits = g.mod_up32(&a_raise, lay)?;
        for v in a_raise {
            g.free32(v);
        }
        let acc = g.zero_qp32(k * ring.rlen(), lvl0, lay.specials.len())?;
        g.ks_acc_rkey32(&digits, lvl0, (1, 0), &self.encap, &acc)?;
        g.free_digits32(digits);
        let [u0, u1] = acc;
        let b = g.mod_down32(u0, &lay.specials, 1)?;
        let a = g.mod_down32(u1, &lay.specials, 1)?;
        for j in 0..lvl0 {
            g.pw32("raise_add32", pw32::ADD, &b[j], Some(&b_raise[j]), None, j, j, 0, 0, 0)?;
        }
        for v in b_raise {
            g.free32(v);
        }
        let mut cur = DevCt { b, a, meta: srv.raise_meta(k, h_hamming, trace_n) };

        let two_n = 2 * n;
        let mut step_h = vec![two_n - 1];
        let (mut step, mut h_pow) = (1usize, 5usize % two_n);
        while step < trace_n / 2 {
            step_h.push(h_pow);
            h_pow = (h_pow * h_pow) % two_n;
            step <<= 1;
        }
        for h in step_h {
            let key = self.trace_x.get(&h).ok_or("missing Trace_X Galois key")?;
            let cpu_key = srv.keys.trace_x_keys.get(&h).ok_or("missing Trace_X Galois key")?;
            let shifted = self.automorphism_ks(g, &cur, (h, 0), key, cpu_key)?;
            let next = self.add(g, &cur, &shifted)?;
            self.free_ct(g, shifted);
            self.free_ct(g, std::mem::replace(&mut cur, next));
        }
        Ok(cur)
    }

    /// `PartialUpliftServer::raise_encap_trace_x`: the `1`-limb ingress is the only upload.
    pub fn raise_encap_trace_x(&self, g: &mut GpuFhe<'_>, ct1: &IngressCiphertext1Limb) -> Result<DevCt, String> {
        let ring = self.srv.eng.ring;
        let (k, rl) = (ct1.channels, ring.rlen());
        if ct1.q0 != ring.pr[0].p || ct1.b0_eval.len() != k * rl {
            return Err("1-limb ingress does not match ring.pr[0]".into());
        }
        let b0 = g.upload32(&mont64_to_dev32(&ct1.b0_eval, ct1.q0))?;
        let a0 = g.alloc32(k * rl)?;
        g.expand_rvec_a32(&ct1.seed_a, 0, k, &a0)?;
        // `xof_a32` writes the CPU's 64-bit-Montgomery numbers; one Montgomery product by `1` maps them to 32-bit form.
        g.pw32("xof_to_mont32", pw32::SCALE_C, &a0, None, None, 0, 0, 0, 1, 0)?;
        g.inv32(0, &b0)?;
        g.inv32(0, &a0)?;
        self.raise_encap_trace_coeffs(g, b0, a0, k, ct1.h_hamming, ring.n)
    }

    /// `PartialUpliftServer::raise_encap_trace_subring`: the `18 n_sub` subring residues per channel are the upload;
    /// the monomial embedding is a zero-padded scatter of that upload.
    pub fn raise_encap_trace_subring(&self, g: &mut GpuFhe<'_>, ct: &SubringIngress1Limb) -> Result<DevCt, String> {
        let ring = self.srv.eng.ring;
        let (k, n, n_sub) = (ct.channels, ring.n, ct.n_sub);
        let sub_len = DEG_W * n_sub;
        if ct.q0 != ring.pr[0].p || n_sub < 2 || !n_sub.is_power_of_two() || n % n_sub != 0 || ct.b0_coeffs.len() != k * sub_len {
            return Err("subring ingress does not match the ring".into());
        }
        let a_sub = expand_subring_a(&ct.seed_a, k, n_sub, ct.q0);
        let embed = |src: &[u64]| -> Vec<u32> {
            (0..k)
                .flat_map(|c| mont64_to_dev32(&embed_subring(&src[c * sub_len..(c + 1) * sub_len], n, n_sub), ct.q0))
                .collect()
        };
        let b0 = g.upload32(&embed(&ct.b0_coeffs))?;
        let a0 = g.upload32(&embed(&a_sub))?;
        self.raise_encap_trace_coeffs(g, b0, a0, k, ct.h_hamming, n_sub)
    }

    /// `PartialUpliftServer::coeff_to_slot_w`: double-hoisted baby-step/giant-step `CoeffToSlot_W`.
    pub fn coeff_to_slot_w(&self, g: &mut GpuFhe<'_>, cur: &DevCt, plan: CoeffToSlotWPlan, diag_scale_factor: f64) -> Result<DevCt, String> {
        let plan = CoeffToSlotWPlan::new(plan.baby, plan.giant)?;
        let srv = self.srv;
        let ring = srv.eng.ring;
        let lay = &srv.keys.ckks.layout;
        let (lvl, rl) = (cur.level(), ring.rlen());
        let len = cur.b[0].len;
        if lvl < 2 {
            return Err(format!("CoeffToSlot_W needs >= 2 limbs, ciphertext has {lvl}"));
        }
        let rots = plan.rotations();
        for rot in &rots {
            if !self.w_rot.contains_key(rot) || !srv.keys.w_rot_keys.contains_key(rot) {
                return Err(format!("missing W-rotation key {rot} for CoeffToSlot_W plan {plan:?}"));
            }
        }
        let qp = lay.qp(lvl);
        let n_sp = lay.specials.len();
        let pt_scale = srv.eng.default_scale() * ring.pr[lvl - 1].p as f64;
        let diags = coeff_to_slot_w_diagonals(diag_scale_factor);
        let mut pt_dev: Vec<Vec<DVec32>> = Vec::with_capacity(DEG_W);
        for diag in &diags {
            let pt = eval_w_const_poly(ring, diag, pt_scale, &qp);
            let row: Result<Vec<DVec32>, String> = qp.iter().zip(&pt).map(|(&j, v)| g.upload32(&mont64_to_dev32(v, ring.pr[j].p))).collect();
            pt_dev.push(row?);
        }
        let p_mod: Vec<u32> = (0..lvl)
            .map(|j| {
                let pj = ring.pr[j].p;
                let prod = lay.specials.iter().fold(1u64, |acc, &s| ((acc as u128 * (ring.pr[s].p % pj) as u128) % pj as u128) as u64);
                mont32_of(prod, pj)
            })
            .collect();

        let mut inner: Vec<[Vec<DVec32>; 2]> = Vec::with_capacity(plan.giant);
        for _ in 0..plan.giant {
            inner.push(g.zero_qp32(len, lvl, n_sp)?);
        }
        let a_digits = g.mod_up32(&cur.a, lay)?;
        for i in 0..plan.baby.min(DEG_W) {
            let baby = g.zero_qp32(len, lvl, n_sp)?;
            if i > 0 {
                g.ks_acc_rkey32(&a_digits, lvl, (1, i), &self.w_rot[&i], &baby)?;
            }
            for j in 0..lvl {
                if i == 0 {
                    g.pw32("cts_lift32", pw32::MULADD_C, &baby[0][j], Some(&cur.b[j]), None, j, j, 0, p_mod[j], 0)?;
                    g.pw32("cts_lift32", pw32::MULADD_C, &baby[1][j], Some(&cur.a[j]), None, j, j, 0, p_mod[j], 0)?;
                } else {
                    let rb = g.alloc32(len)?;
                    g.auto32(j, &rb, &cur.b[j], (1, i), false)?;
                    g.pw32("cts_lift32", pw32::MULADD_C, &baby[0][j], Some(&rb), None, j, j, 0, p_mod[j], 0)?;
                    g.free32(rb);
                }
            }
            for (gi, acc) in inner.iter().enumerate() {
                let r = plan.baby * gi + i;
                if r >= DEG_W {
                    continue;
                }
                let back = (DEG_W - (plan.baby * gi) % DEG_W) % DEG_W;
                for (pos, &j) in qp.iter().enumerate() {
                    let rotated = if back == 0 {
                        None
                    } else {
                        let t = g.alloc32(rl)?;
                        g.auto32(j, &t, &pt_dev[r][pos], (1, back), false)?;
                        Some(t)
                    };
                    let pt = rotated.as_ref().unwrap_or(&pt_dev[r][pos]);
                    for comp in 0..2 {
                        g.pw32("cts_diag32", pw32::MULADD_V, &acc[comp][pos], Some(&baby[comp][pos]), Some(pt), j, j, 0, 0, 0)?;
                    }
                    if let Some(t) = rotated {
                        g.free32(t);
                    }
                }
            }
            for v in baby.into_iter().flatten() {
                g.free32(v);
            }
        }
        g.free_digits32(a_digits);
        for v in pt_dev.into_iter().flatten() {
            g.free32(v);
        }

        let mut giants = inner.split_off(1);
        let acc = inner.pop().expect("giant step 0");
        for (gi, inner_g) in giants.iter_mut().enumerate() {
            let rot = plan.baby * (gi + 1);
            let [bg, ag] = std::mem::replace(inner_g, [Vec::new(), Vec::new()]);
            let a_q = g.mod_down32(ag, &lay.specials, 1)?;
            for (pos, &j) in qp.iter().enumerate() {
                g.auto32(j, &acc[0][pos], &bg[pos], (1, rot), true)?;
            }
            for v in bg {
                g.free32(v);
            }
            let g_digits = g.mod_up32(&a_q, lay)?;
            for v in a_q {
                g.free32(v);
            }
            g.ks_acc_rkey32(&g_digits, lvl, (1, rot), &self.w_rot[&rot], &acc)?;
            g.free_digits32(g_digits);
        }
        let [u0, u1] = acc;
        let b = g.mod_down32(u0, &lay.specials, 1)?;
        let a = g.mod_down32(u1, &lay.specials, 1)?;
        let first_key = &srv.keys.w_rot_keys[&rots[0]];
        let raw = DevCt { b, a, meta: srv.cts_raw_meta(&cur.meta, plan, first_key) };
        self.rescale_owned(g, raw)
    }

    /// `PartialUpliftServer::eval_poly_slots`.
    pub fn eval_poly(&self, g: &mut GpuFhe<'_>, x: &DevCt, coeffs: &[f64]) -> Result<DevCt, String> {
        let deg = coeffs.len().saturating_sub(1);
        if deg < 1 {
            return Err("eval_poly needs degree >= 1".into());
        }
        let ring = self.srv.eng.ring;
        let mut pows: Vec<Option<DevCt>> = (0..=deg).map(|_| None).collect();
        pows[1] = Some(self.drop_to(g, x, x.level())?);
        for d in 2..=deg {
            let a = (d / 2).next_power_of_two().min(d - 1);
            let b = d - a;
            let target_lvl = pows[a].as_ref().unwrap().level().min(pows[b].as_ref().unwrap().level());
            let pa_d = self.drop_to(g, pows[a].as_ref().unwrap(), target_lvl)?;
            let pb_d = self.drop_to(g, pows[b].as_ref().unwrap(), target_lvl)?;
            let prod = self.bilinear(g, &pa_d, &pb_d)?;
            self.free_ct(g, pa_d);
            self.free_ct(g, pb_d);
            pows[d] = Some(prod);
        }
        let min_lvl = (1..=deg)
            .filter(|&d| coeffs[d].abs() > 1e-15)
            .map(|d| pows[d].as_ref().unwrap().level())
            .min()
            .ok_or("eval_poly: zero polynomial")?;
        if min_lvl < 2 {
            return Err("eval_poly_slots needs >= 2 limbs remaining for final scalar combination".into());
        }
        let q_top = ring.pr[min_lvl - 1].p as f64;
        let k = x.meta.k;
        let ref_scale = pows[1].as_ref().unwrap().meta.scale;
        let len = x.b[0].len;
        let b_acc: Result<Vec<DVec32>, String> = (0..min_lvl).map(|_| g.zeros32(len)).collect();
        let a_acc: Result<Vec<DVec32>, String> = (0..min_lvl).map(|_| g.zeros32(len)).collect();
        let (b_acc, a_acc) = (b_acc?, a_acc?);
        let mut msg_sum = 0.0f64;
        let mut terms: Vec<(CtMeta, f64)> = Vec::new();
        for d in 1..=deg {
            let cd = coeffs[d];
            if cd.abs() <= 1e-15 {
                continue;
            }
            let pd = self.drop_to(g, pows[d].as_ref().unwrap(), min_lvl)?;
            let s_d = (cd * (ref_scale * q_top / pd.meta.scale)).round() as i128;
            let sf = s_d.unsigned_abs().max(1) as f64;
            for j in 0..min_lvl {
                let c = int_mont32(s_d, ring.pr[j].p);
                g.pw32("poly_comb32", pw32::MULADD_C, &b_acc[j], Some(&pd.b[j]), None, j, j, 0, c, 0)?;
                g.pw32("poly_comb32", pw32::MULADD_C, &a_acc[j], Some(&pd.a[j]), None, j, j, 0, c, 0)?;
            }
            msg_sum += cd.abs() * pd.meta.slot_msg_bound;
            terms.push((pd.meta, sf));
            self.free_ct(g, pd);
        }
        for p in pows.into_iter().flatten() {
            self.free_ct(g, p);
        }
        let meta = self.srv.lin_comb_raw_meta(&terms, k, min_lvl, x.meta.seq_len, ref_scale * q_top, msg_sum, x.meta.s_can_bound);
        let out = self.rescale_owned(g, DevCt { b: b_acc, a: a_acc, meta })?;
        if coeffs[0].abs() > 1e-15 {
            return self.add_bias(g, out, coeffs[0]);
        }
        Ok(out)
    }

    fn promote(&self, g: &mut GpuFhe<'_>, x: &DevCt, multiplier: i64) -> Result<DevCt, String> {
        let mut out = self.drop_to(g, x, x.level())?;
        self.scale_int_in_place(g, &out, multiplier as i128)?;
        out.meta = promote_meta(x.meta, multiplier);
        Ok(out)
    }

    /// Device counterpart of `PartialUpliftServer::reflected` for compensated squares.
    fn reflected(&self, g: &mut GpuFhe<'_>, x: &DevCt, y: &DevCt, ratio: i64) -> Result<DevCt, String> {
        let neg_y = self.promote(g, y, -ratio)?;
        assert_eq!(x.meta.scale, neg_y.meta.scale);
        let twice = self.add(g, x, x)?;
        let out = self.add(g, &twice, &neg_y)?;
        self.free_ct(g, twice);
        self.free_ct(g, neg_y);
        Ok(out)
    }

    /// `T_next = 2 a b - sub` (or `2 a b - 1`) of the Chebyshev ladder in `eval_wrap_strip`.
    fn cheb_step(&self, g: &mut GpuFhe<'_>, a: &DevCt, b: &DevCt, sub: Option<&DevCt>) -> Result<DevCt, String> {
        let lv = a.level().min(b.level());
        let aa = self.drop_to(g, a, lv)?;
        let bb = self.drop_to(g, b, lv)?;
        let p = self.bilinear(g, &aa, &bb)?;
        self.free_ct(g, aa);
        self.free_ct(g, bb);
        let two_p = self.add(g, &p, &p)?;
        self.free_ct(g, p);
        let mut res = match sub {
            Some(s) => {
                let neg_s = self.mul_const_rescale_to_scale(g, s, -1.0, 0.0, two_p.meta.scale)?;
                let s_al = self.drop_to(g, &neg_s, two_p.level())?;
                self.free_ct(g, neg_s);
                let r = self.add(g, &two_p, &s_al)?;
                self.free_ct(g, s_al);
                self.free_ct(g, two_p);
                r
            }
            None => self.add_bias(g, two_p, -1.0)?,
        };
        res.meta.slot_msg_bound = 1.02;
        Ok(res)
    }

    /// `PartialUpliftServer::eval_wrap_strip`.
    pub fn eval_wrap_strip(&self, g: &mut GpuFhe<'_>, x_slot: &DevCt, spec: &WrapStripSpec, gap_denom: f64) -> Result<DevCt, String> {
        let srv = self.srv;
        let ring = srv.eng.ring;
        let (k, n) = (x_slot.meta.k, ring.n);
        let s_can = public_subgaussian_round_factor();
        let work_scale = srv.eng.default_scale();
        match spec {
            WrapStripSpec::DirectOddPoly { odd_coeffs, .. } => {
                let mut full = vec![0.0f64; 2 * odd_coeffs.len()];
                for (j, &cj) in odd_coeffs.iter().enumerate() {
                    full[2 * j + 1] = cj * gap_denom;
                }
                let mut out = self.eval_poly(g, x_slot, &full)?;
                out.meta.slot_msg_bound = 1.05;
                Ok(out)
            }
            WrapStripSpec::CosDoubleAngle { squarings, bound, cheb_even_coeffs, .. } => {
                let shift = -0.25 / ((1u64 << squarings) as f64 * bound);
                let x_copy = self.drop_to(g, x_slot, x_slot.level())?;
                let mut t_ct = self.add_bias(g, x_copy, shift)?;
                t_ct.meta.slot_msg_bound = 1.02;
                let n_terms = cheb_even_coeffs.len();
                let guarded = n_terms == 7 && *squarings >= 3;
                let mut coarse = None;
                let mut c_ct = if n_terms == 4 {
                    let (d0, d2, d4, d6) = (cheb_even_coeffs[0], cheb_even_coeffs[1], cheb_even_coeffs[2], cheb_even_coeffs[3]);
                    let t2 = self.cheb_step(g, &t_ct, &t_ct, None)?;
                    let t4 = self.cheb_step(g, &t2, &t2, None)?;
                    let q_mul_drop = ring.pr[t4.level() - 1].p as f64;
                    let q_target_scale = (work_scale * q_mul_drop) / t4.meta.scale;
                    let mut q_ct = self.mul_const_rescale_to_scale(g, &t2, 2.0 * d6, d4, q_target_scale)?;
                    q_ct.meta.slot_msg_bound = d4.abs() + 2.0 * d6.abs() + 0.05;
                    let prod = self.bilinear(g, &t4, &q_ct)?;
                    let mut l_ct = self.mul_const_rescale_to_scale(g, &t2, d2 - d6, d0, prod.meta.scale)?;
                    l_ct.meta.slot_msg_bound = (d2 - d6).abs() + d0.abs() + 0.05;
                    let l_al = self.drop_to(g, &l_ct, prod.level())?;
                    let mut out = self.add(g, &prod, &l_al)?;
                    out.meta.slot_msg_bound = 1.02;
                    for c in [t2, t4, q_ct, prod, l_ct, l_al] {
                        self.free_ct(g, c);
                    }
                    out
                } else {
                    let mut basis: Vec<Option<DevCt>> = (0..n_terms).map(|_| None).collect();
                    if guarded {
                        let t2 = self.cheb_step(g, &t_ct, &t_ct, None)?;
                        let lifted = self.promote(g, &t_ct, P12_GUARD)?;
                        let hi2 = self.cheb_step(g, &lifted, &t_ct, None)?;
                        self.free_ct(g, lifted);
                        let t4 = self.cheb_step(g, &t2, &t2, None)?;
                        let r2 = self.reflected(g, &hi2, &t2, P12_GUARD)?;
                        let hi4 = self.cheb_step(g, &r2, &t2, None)?;
                        self.free_ct(g, r2);
                        self.free_ct(g, t2);
                        basis[3] = Some(self.cheb_step(g, &hi2, &hi4, Some(&hi2))?);
                        let r4 = self.reflected(g, &hi4, &t4, P12_GUARD)?;
                        basis[4] = Some(self.cheb_step(g, &r4, &t4, None)?);
                        self.free_ct(g, r4);
                        self.free_ct(g, t4);
                        basis[1] = Some(hi2);
                        basis[2] = Some(hi4);
                    } else {
                        basis[1] = Some(self.cheb_step(g, &t_ct, &t_ct, None)?);
                        if n_terms > 2 {
                            let b1 = basis[1].as_ref().unwrap();
                            basis[2] = Some(self.cheb_step(g, b1, b1, None)?);
                        }
                        if n_terms > 3 {
                            basis[3] = Some(self.cheb_step(g, basis[1].as_ref().unwrap(), basis[2].as_ref().unwrap(), basis[1].as_ref())?);
                        }
                        if n_terms > 4 {
                            let b2 = basis[2].as_ref().unwrap();
                            basis[4] = Some(self.cheb_step(g, b2, b2, None)?);
                        }
                    }
                    if n_terms > 5 {
                        basis[5] = Some(self.cheb_step(g, basis[1].as_ref().unwrap(), basis[4].as_ref().unwrap(), basis[3].as_ref())?);
                    }
                    if n_terms > 6 {
                        basis[6] = Some(self.cheb_step(g, basis[2].as_ref().unwrap(), basis[4].as_ref().unwrap(), basis[2].as_ref())?);
                    }
                    let min_lvl = (1..n_terms).map(|idx| basis[idx].as_ref().unwrap().level()).min().unwrap();
                    let q_comb = ring.pr[min_lvl - 1].p as f64;
                    let ref_scale = basis[1].as_ref().unwrap().meta.scale;
                    let combine = |g: &mut GpuFhe<'_>, ref_scale: f64| -> Result<DevCt, String> {
                        let len = x_slot.b[0].len;
                        let b_acc: Result<Vec<DVec32>, String> = (0..min_lvl).map(|_| g.zeros32(len)).collect();
                        let a_acc: Result<Vec<DVec32>, String> = (0..min_lvl).map(|_| g.zeros32(len)).collect();
                        let (b_acc, a_acc) = (b_acc?, a_acc?);
                        let mut terms: Vec<(CtMeta, f64)> = Vec::new();
                        for (idx, &dj) in cheb_even_coeffs.iter().enumerate().skip(1) {
                            if dj.abs() <= 1e-12 {
                                continue;
                            }
                            let pj = self.drop_to(g, basis[idx].as_ref().unwrap(), min_lvl)?;
                            let s_j = (dj * (ref_scale * q_comb / pj.meta.scale)).round() as i128;
                            let sf = s_j.unsigned_abs().max(1) as f64;
                            for j in 0..min_lvl {
                                let c = int_mont32(s_j, ring.pr[j].p);
                                g.pw32("cheb_comb32", pw32::MULADD_C, &b_acc[j], Some(&pj.b[j]), None, j, j, 0, c, 0)?;
                                g.pw32("cheb_comb32", pw32::MULADD_C, &a_acc[j], Some(&pj.a[j]), None, j, j, 0, c, 0)?;
                            }
                            terms.push((pj.meta, sf));
                            self.free_ct(g, pj);
                        }
                        let meta = srv.lin_comb_raw_meta(&terms, k, min_lvl, t_ct.meta.seq_len, ref_scale * q_comb, 1.05, s_can);
                        let out = self.rescale_owned(g, DevCt { b: b_acc, a: a_acc, meta })?;
                        let mut out = self.add_bias(g, out, cheb_even_coeffs[0])?;
                        out.meta.slot_msg_bound = 1.02;
                        Ok(out)
                    };
                    if guarded {
                        coarse = Some(combine(g, ref_scale / (P12_GUARD * ANGLE_RADIX) as f64)?);
                    }
                    let out = combine(g, ref_scale)?;
                    for b in basis.into_iter().flatten() {
                        self.free_ct(g, b);
                    }
                    out
                };
                self.free_ct(g, t_ct);

                let exact_int_gain = (gap_denom / (2.0 * PI)).round();
                let is_exact_int = (gap_denom / (2.0 * PI) - exact_int_gain).abs() < 1e-9 && exact_int_gain >= 1.0;
                for s_idx in 0..*squarings {
                    let sq = if let Some(low) = coarse.take() {
                        let ratio = if s_idx == 0 { P12_GUARD * ANGLE_RADIX } else { P12_GUARD };
                        let lhs = self.reflected(g, &c_ct, &low, ratio)?;
                        if s_idx == 0 {
                            let lifted = self.promote(g, &low, ANGLE_RADIX)?;
                            coarse = Some(self.cheb_step(g, &lifted, &low, None)?);
                            self.free_ct(g, lifted);
                        }
                        let sq = self.bilinear(g, &lhs, &low)?;
                        self.free_ct(g, lhs);
                        self.free_ct(g, low);
                        sq
                    } else {
                        self.bilinear(g, &c_ct, &c_ct)?
                    };
                    let next = if s_idx + 1 < *squarings {
                        let two_sq = self.add(g, &sq, &sq)?;
                        self.free_ct(g, sq);
                        let mut next = self.add_bias(g, two_sq, -1.0)?;
                        next.meta.slot_msg_bound = 1.02;
                        next
                    } else if is_exact_int {
                        let mult = (2.0 * exact_int_gain) as i64;
                        self.scale_int_in_place(g, &sq, mult as i128)?;
                        let mf = mult as f64;
                        let scaled_meta = CtMeta {
                            slot_msg_bound: 1.05 + exact_int_gain,
                            slot_err_bound: sq.meta.slot_err_bound * mf,
                            err_bound: sq.meta.err_bound * mf,
                            ..sq.meta
                        };
                        let scaled = DevCt { meta: scaled_meta, ..sq };
                        let mut next = self.add_bias(g, scaled, -exact_int_gain)?;
                        next.meta.slot_msg_bound = 1.05;
                        next
                    } else {
                        let two_sq = self.add(g, &sq, &sq)?;
                        self.free_ct(g, sq);
                        let mut next = self.add_bias(g, two_sq, -1.0)?;
                        next.meta.scale *= 2.0 * PI / gap_denom;
                        next.meta.slot_msg_bound = 1.05;
                        next
                    };
                    self.free_ct(g, std::mem::replace(&mut c_ct, next));
                }
                let chain_rule_se = gap_denom * x_slot.meta.slot_err_bound + 32.0 * (n as f64) * srv.eng.enc.phi_inf_norm() * (1.0 + s_can);
                c_ct.meta.slot_err_bound = c_ct.meta.slot_err_bound.min(chain_rule_se);
                c_ct.meta.err_bound = c_ct.meta.err_bound.min(srv.eng.enc.phi_inv_inf_norm() * c_ct.meta.slot_err_bound);
                Ok(c_ct)
            }
        }
    }

    /// `PartialUpliftServer::uplift_1limb_to_fast30` on the device.
    pub fn uplift_1limb_to_fast30(&self, g: &mut GpuFhe<'_>, ct1: &IngressCiphertext1Limb, spec: &WrapStripSpec) -> Result<DevCt, String> {
        let cur = self.raise_encap_trace_x(g, ct1)?;
        let x = self.coeff_to_slot_w(g, &cur, self.srv.keys.cts_plan, cts_w_diag_scale(self.srv.eng.ring.n, ct1.q0, spec))?;
        self.free_ct(g, cur);
        let out = self.eval_wrap_strip(g, &x, spec, ct1.gap_denom)?;
        self.free_ct(g, x);
        Ok(out)
    }

    /// `PartialUpliftServer::uplift_subring_to_fast30` on the device.
    pub fn uplift_subring_to_fast30(&self, g: &mut GpuFhe<'_>, ct: &SubringIngress1Limb, spec: &WrapStripSpec) -> Result<DevCt, String> {
        let cur = self.raise_encap_trace_subring(g, ct)?;
        let x = self.coeff_to_slot_w(g, &cur, self.srv.keys.cts_plan, cts_w_diag_scale(ct.n_sub, ct.q0, spec))?;
        self.free_ct(g, cur);
        let out = self.eval_wrap_strip(g, &x, spec, ct.gap_denom)?;
        self.free_ct(g, x);
        Ok(out)
    }

    // ------------------------------------------------------------------------
    // 1-scalar `RMSNorm`
    // ------------------------------------------------------------------------

    /// `PartialUpliftServer::mod_switch_egress_to_1limb`.
    pub fn mod_switch_egress_to_1limb(&self, g: &mut GpuFhe<'_>, ct: &DevCt) -> Result<DevCt, String> {
        let srv = self.srv;
        let mut cur = self.drop_to(g, ct, ct.level())?;
        if cur.level() == 1 {
            return Ok(cur);
        }
        let target_scale = srv.egress_target_scale(&cur.meta);
        while cur.level() > 2 {
            let candidate = CtMeta { level: cur.level() - 1, ..cur.meta };
            if srv.eng.check_meta_budget(&candidate).is_ok() {
                let top_b = cur.b.pop().expect("level > 2");
                let top_a = cur.a.pop().expect("level > 2");
                g.free32(top_b);
                g.free32(top_a);
                cur.meta = candidate;
            } else {
                cur = self.rescale_owned(g, cur)?;
            }
        }
        let (s_int, raw_meta) = srv.egress_graft_meta(&cur.meta, target_scale);
        if srv.eng.check_meta_budget(&raw_meta).is_err() {
            return self.rescale_owned(g, cur);
        }
        self.scale_int_in_place(g, &cur, s_int)?;
        cur.meta = raw_meta;
        self.rescale_owned(g, cur)
    }

    /// `PartialUpliftServer::prepare_blinded_1scalar_rmsnorm`.
    pub fn prepare_blinded_1scalar_rmsnorm(&self, g: &mut GpuFhe<'_>, u: &DevCt, eps: f64, alpha: f64) -> Result<DevCt, String> {
        if !(alpha > 0.0 && eps > 0.0) {
            return Err("prepare_blinded_1scalar_rmsnorm needs alpha > 0 and eps > 0".into());
        }
        let s = self.inner_product(g, u, u)?;
        let a2 = alpha * alpha;
        let scaled = self.mul_const_rescale_to_scale(g, &s, a2 / (u.meta.k as f64), a2 * eps, s.meta.scale)?;
        self.free_ct(g, s);
        let out = self.mod_switch_egress_to_1limb(g, &scaled)?;
        self.free_ct(g, scaled);
        Ok(out)
    }

    /// `PartialUpliftServer::apply_1scalar_inv_rms`.
    pub fn apply_1scalar_inv_rms(&self, g: &mut GpuFhe<'_>, u: &DevCt, inv: &DevCt, gamma: &[f64], unblind_alpha: f64) -> Result<DevCt, String> {
        let d_model = u.meta.k;
        if inv.meta.k != 1 || gamma.len() != d_model {
            return Err("apply_1scalar_inv_rms shape mismatch".into());
        }
        let (lvl, gis, inv_meta) = self.srv.inv_rms_broadcast_meta(&u.meta, &inv.meta, gamma, unblind_alpha)?;
        let mut b = Vec::with_capacity(lvl);
        let mut a = Vec::with_capacity(lvl);
        for j in 0..lvl {
            let consts: Vec<u32> = gis.iter().map(|&gi| int_mont32(gi, self.p(j))).collect();
            let cv = g.upload32(&consts)?;
            let bj = g.alloc32(d_model * self.rl())?;
            g.bcast32(j, &bj, &inv.b[j], &cv)?;
            let aj = g.alloc32(d_model * self.rl())?;
            g.bcast32(j, &aj, &inv.a[j], &cv)?;
            g.free32(cv);
            b.push(bj);
            a.push(aj);
        }
        let inv_broad = DevCt { b, a, meta: inv_meta };
        let u_al = self.drop_to(g, u, lvl)?;
        let mut out = self.bilinear(g, &u_al, &inv_broad)?;
        self.free_ct(g, u_al);
        self.free_ct(g, inv_broad);
        let max_gamma = gamma.iter().map(|x| x.abs()).fold(0.0f64, f64::max);
        let cs_bound = (d_model as f64).sqrt() * max_gamma.max(1e-6);
        out.meta.slot_msg_bound = out.meta.slot_msg_bound.min(cs_bound);
        Ok(out)
    }

    // ------------------------------------------------------------------------
    // Full block
    // ------------------------------------------------------------------------

    /// The server side of `partial_uplift::run_uplift_gdn_rmsnorm_block` on the device:
    /// `[1-limb uplift -> GDN_0 -> RMSNorm -> GDN_1 -> ... -> GDN_{L-1} -> 1-limb egress]`.
    ///
    /// The `d_model`-channel state never leaves VRAM. Between GDN layers the only traffic is the `1`-scalar
    /// `RMSNorm` protocol message itself: the blinded `1`-channel sum of squares goes out through `assist` (the
    /// client's role, `OneShotUpliftClient::assist_rmsnorm_1scalar` in the CPU block) and its `1`-channel
    /// `inv_rms` ciphertext comes back. `alphas[i]` is the server's blinding for refresh `i`.
    #[allow(clippy::too_many_arguments)]
    pub fn run_uplift_gdn_rmsnorm_block(
        &self,
        g: &mut GpuFhe<'_>,
        ct1: &IngressCiphertext1Limb,
        spec: &WrapStripSpec,
        layers: &[DevFfnWeights],
        gammas: &[Vec<f64>],
        alphas: &[f64],
        eps: f64,
        k_drop: usize,
        mut assist: impl FnMut(&CkksChannelCt, usize) -> Result<CkksChannelCt, String>,
    ) -> Result<DevCt, String> {
        if layers.is_empty() || gammas.len() + 1 < layers.len() || alphas.len() + 1 < layers.len() {
            return Err(format!("{} GDN layers need {} gammas and alphas", layers.len(), layers.len().saturating_sub(1)));
        }
        let mut cur = self.uplift_1limb_to_fast30(g, ct1, spec)?;
        for (idx, layer) in layers.iter().enumerate() {
            let next = self.eval_ffn_layer(g, &cur, layer, k_drop)?;
            self.free_ct(g, std::mem::replace(&mut cur, next));
            if idx + 1 < layers.len() {
                let s_blind = self.prepare_blinded_1scalar_rmsnorm(g, &cur, eps, alphas[idx])?;
                let msg = self.download_ct(g, &s_blind)?;
                self.free_ct(g, s_blind);
                let inv = self.upload_ct(g, &assist(&msg, cur.level())?)?;
                let next = self.apply_1scalar_inv_rms(g, &cur, &inv, &gammas[idx], alphas[idx])?;
                self.free_ct(g, inv);
                self.free_ct(g, std::mem::replace(&mut cur, next));
            }
        }
        let out = self.mod_switch_egress_to_1limb(g, &cur)?;
        self.free_ct(g, cur);
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::c127_coeff_gemm::CkksEngine;
    use crate::partial_uplift::{rmsnorm_clear_channels, OneShotUpliftClient, GAP_FULL_DENOM};
    use crate::single_server_fhe::{AccuracyMetrics, ProfilePolicy, SingleServerEvaluator, SingleServerProfile};
    use crate::xof::SeedSource;

    fn assert_same(stage: &str, gpu: &CkksChannelCt, cpu: &CkksChannelCt) {
        assert_eq!(gpu.meta(), cpu.meta(), "{stage}: bookkeeping differs");
        assert_eq!(gpu.ct.a.len(), gpu.level(), "{stage}: device a limb count");
        assert_eq!(cpu.ct.a.len(), cpu.level(), "{stage}: CPU a limb count");
        for j in 0..cpu.level() {
            assert_eq!(gpu.ct.b[j].len(), cpu.ct.b[j].len(), "{stage}: limb {j} b length");
            assert_eq!(gpu.ct.a[j].len(), cpu.ct.a[j].len(), "{stage}: limb {j} a length");
            let mb = gpu.ct.b[j].iter().zip(&cpu.ct.b[j]).filter(|(x, y)| x != y).count();
            let ma = gpu.ct.a[j].iter().zip(&cpu.ct.a[j]).filter(|(x, y)| x != y).count();
            assert_eq!((mb, ma), (0, 0), "{stage}: limb {j} has {mb} / {ma} mismatched b / a residues");
        }
    }

    #[test]
    #[should_panic(expected = "limb 0 a length")]
    fn parity_rejects_truncated_limb() {
        let cpu = CkksChannelCt {
            ct: RVecCt { k: 1, b: vec![vec![1, 2]], a: vec![vec![3, 4]], seed_a: None },
            seq_len: 1, scale: 1.0, slot_msg_bound: 1.0, slot_err_bound: 0.0, err_bound: 0.0, s_can_bound: 1.0,
        };
        let mut gpu = cpu.clone();
        gpu.ct.a[0].pop();
        assert_same("truncated", &gpu, &cpu);
    }

    #[test]
    fn parity_rejects_unavailable_device() {
        // Select a nonexistent device in a child so other Vulkan tests keep their environment.
        let out = std::process::Command::new(std::env::current_exe().unwrap())
            .args(["--exact", "c127_gpu_uplift::tests::gpu_uplift_and_1scalar_rmsnorm_match_cpu_bit_exact", "--nocapture"])
            .env("DSIG_VULKAN_REQUIRE_GPU", "1")
            .env("DPW_VK_DEVICE", usize::MAX.to_string())
            .output()
            .unwrap();
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && err.contains("uplift parity requires a Vulkan device"), "{out:?}");
    }

    fn int6_values(channels: usize, seed: u64) -> Vec<f64> {
        let mut st = seed;
        (0..channels * 9)
            .map(|_| {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (((st >> 33) as i64 % 49) - 24) as f64 / 32.0
            })
            .collect()
    }

    /// Every stage of the device uplift (full-ring and subring ingress, `ModRaise` + `KS` + `Trace_X`, BSGS
    /// `CoeffToSlot_W`, `P_6` and `P_12` wrap strips, the direct odd-polynomial strip) and of the `1`-scalar `RMSNorm`
    /// (blinded sum of squares + egress `ModSwitch`, `inv_rms` broadcast + gate) equals the CPU result bit for bit,
    /// residues and bookkeeping. The full block requires a Vulkan device with integer dot products.
    #[test]
    fn gpu_uplift_and_1scalar_rmsnorm_match_cpu_bit_exact() {
        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 64, l_data: 14, l_special: 3, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let mut g = GpuFhe::new(&ring).expect("uplift parity requires a Vulkan device");
        let eng = CkksEngine::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"gpu-uplift-parity");
        let policy = ProfilePolicy::AllowNonProductionForTestsAndBenchmarks;
        let (client, keys) = OneShotUpliftClient::new(&eng, profile, policy, 8, 1, &seeds).unwrap();
        let server = PartialUpliftServer::new(&eng, &keys);
        let gu = GpuUplift::new(&mut g, &server).unwrap();
        let channels = 2usize;
        let vals = int6_values(channels, 0x6F0_0064);
        let ct1 = client.encrypt_1limb_gap_rich(&vals, channels, GAP_FULL_DENOM, &seeds).unwrap();
        let spec = WrapStripSpec::for_sparse_h32_p6_clipping();

        let cur = server.raise_encap_trace_x(&ct1).unwrap();
        let d_cur = gu.raise_encap_trace_x(&mut g, &ct1).unwrap();
        assert_same("ModRaise + KS + Trace_X", &gu.download_ct(&mut g, &d_cur).unwrap(), &cur);

        let diag = cts_w_diag_scale(ring.n, ct1.q0, &spec);
        let x = server.coeff_to_slot_w(&cur, keys.cts_plan, diag).unwrap();
        let d_x = gu.coeff_to_slot_w(&mut g, &d_cur, keys.cts_plan, diag).unwrap();
        assert_same("BSGS CoeffToSlot_W", &gu.download_ct(&mut g, &d_x).unwrap(), &x);

        let y = server.eval_wrap_strip(&x, &spec, ct1.gap_denom).unwrap();
        let d_y = gu.eval_wrap_strip(&mut g, &d_x, &spec, ct1.gap_denom).unwrap();
        assert_same("P_6 EvalWrapStrip", &gu.download_ct(&mut g, &d_y).unwrap(), &y);

        // The Chebyshev basis up to `T_12`, with four squarings and with the six of the production floor.
        for wide in [WrapStripSpec::for_sparse_h32(), WrapStripSpec::for_ingress_floor_h264()] {
            let y_wide = server.eval_wrap_strip(&x, &wide, ct1.gap_denom).unwrap();
            let d_y_wide = gu.eval_wrap_strip(&mut g, &d_x, &wide, ct1.gap_denom).unwrap();
            assert_same("P_12 EvalWrapStrip", &gu.download_ct(&mut g, &d_y_wide).unwrap(), &y_wide);
            gu.free_ct(&mut g, d_y_wide);
        }

        let odd = WrapStripSpec::direct_deg7_k1();
        let y_odd = server.eval_wrap_strip(&x, &odd, ct1.gap_denom).unwrap();
        let d_y_odd = gu.eval_wrap_strip(&mut g, &d_x, &odd, ct1.gap_denom).unwrap();
        assert_same("direct odd EvalWrapStrip", &gu.download_ct(&mut g, &d_y_odd).unwrap(), &y_odd);

        let (eps, alpha) = (1e-4, 1.37);
        let s_blind = server.prepare_blinded_1scalar_rmsnorm(&y, eps, alpha).unwrap();
        let d_s_blind = gu.prepare_blinded_1scalar_rmsnorm(&mut g, &d_y, eps, alpha).unwrap();
        assert_same("blinded 1-scalar sum of squares + egress", &gu.download_ct(&mut g, &d_s_blind).unwrap(), &s_blind);

        let (ct_inv, _) = client.assist_rmsnorm_1scalar(&s_blind, y.level(), eng.default_scale() / 1024.0, &seeds).unwrap();
        let gamma = vec![0.95, 1.05];
        let out = server.apply_1scalar_inv_rms(&y, &ct_inv, &gamma, alpha).unwrap();
        let d_inv = gu.upload_ct(&mut g, &ct_inv).unwrap();
        let d_out = gu.apply_1scalar_inv_rms(&mut g, &d_y, &d_inv, &gamma, alpha).unwrap();
        assert_same("1-scalar inv_rms apply", &gu.download_ct(&mut g, &d_out).unwrap(), &out);

        let full = server.uplift_1limb_to_fast30(&ct1, &spec).unwrap();
        let d_full = gu.uplift_1limb_to_fast30(&mut g, &ct1, &spec).unwrap();
        assert_same("uplift_1limb_to_fast30", &gu.download_ct(&mut g, &d_full).unwrap(), &full);
        for c in [d_cur, d_x, d_y, d_y_odd, d_s_blind, d_inv, d_out, d_full] {
            gu.free_ct(&mut g, c);
        }
        gu.free(&mut g);

        let n_sub = 16usize;
        let plans = [CoeffToSlotWPlan::BSGS_5X4];
        let (sub_client, sub_keys) = OneShotUpliftClient::new_subring(&eng, profile, policy, 8, n_sub, 1, &plans, &seeds).unwrap();
        let sub_server = PartialUpliftServer::new(&eng, &sub_keys);
        let gs = GpuUplift::new(&mut g, &sub_server).unwrap();
        let ct_sub = sub_client.encrypt_1limb_subring(&vals, channels, GAP_FULL_DENOM, &seeds).unwrap();
        let sub = sub_server.uplift_subring_to_fast30(&ct_sub, &spec).unwrap();
        let d_sub = gs.uplift_subring_to_fast30(&mut g, &ct_sub, &spec).unwrap();
        assert_same("subring uplift (5 x 4 BSGS)", &gs.download_ct(&mut g, &d_sub).unwrap(), &sub);
        gs.free_ct(&mut g, d_sub);
        gs.free(&mut g);
        drop(g);

        full_block_uplift_gdn_rmsnorm_gdn_egress_matches_cpu();
    }

    /// The full device block `[1-limb uplift -> GDN_0 -> 1-scalar RMSNorm -> GDN_1 -> 1-limb egress]`
    /// (`gemm_pt32` GEMMs, grafted `mod_down32`, Hadamard relinearization) against the CPU block stage by stage,
    /// then [`GpuUplift::run_uplift_gdn_rmsnorm_block`] end to end: the only ciphertexts crossing the host boundary
    /// mid-block are the two `1`-channel `RMSNorm` protocol messages, and the egress decrypts to the cleartext block.
    fn full_block_uplift_gdn_rmsnorm_gdn_egress_matches_cpu() {
        // 15 data limbs: 15 -> 14 (CtS) -> 7 (P_6 + 4 squarings) -> 5 (GDN_0) -> 4 (RMSNorm) -> 2 (GDN_1) -> 1 (egress).
        let profile = SingleServerProfile::SmokeTestOnly { ring_n: 64, l_data: 15, l_special: 3, limbs_per_rescale: 1 };
        let ring = profile.build_ring();
        let mut g = GpuFhe::new(&ring).expect("full block parity requires a Vulkan device");
        assert!(g.has_int_dot(), "full block parity requires shaderIntegerDotProduct on {}: {:?}", g.device_name(), g.int8_unavailable);
        let eng = CkksEngine::new(&ring);
        let sc = eng.enc.slot_count();
        let half = eng.enc.seq_cap();
        let seeds = SeedSource::FixedForBenchmark(b"gpu-full-block-parity");
        let policy = ProfilePolicy::AllowNonProductionForTestsAndBenchmarks;
        let (client, keys) = OneShotUpliftClient::new(&eng, profile, policy, 8, 1, &seeds).unwrap();
        let server = PartialUpliftServer::new(&eng, &keys);
        let ffn = SingleServerEvaluator::new(&eng, &keys.ckks, 1);
        let gu = GpuUplift::new(&mut g, &server).unwrap();

        let (d_model, d_ff) = (4usize, 8usize);
        let layers: Vec<GatedFfnWeights> = (0..2)
            .map(|l| GatedFfnWeights::deterministic(d_model, d_ff, 64.0, 14, true, format!("gpu-block-gdn-{l}").as_bytes()))
            .collect();
        let gammas = vec![vec![0.95, 1.05, 0.90, 1.10]];
        let alphas = [1.37];
        let eps = 1e-4;
        let spec = WrapStripSpec::for_sparse_h32_p6_clipping();
        let vals = int6_values(d_model, 0x0B10_C127);
        let ct1 = client.encrypt_1limb_gap_rich(&vals, d_model, GAP_FULL_DENOM, &seeds).unwrap();
        let d_layers: Vec<DevFfnWeights> = layers.iter().map(|w| gu.upload_ffn(&mut g, w).unwrap()).collect();

        // Stage by stage: every residue and every bookkeeping field.
        let mut cur = server.uplift_1limb_to_fast30(&ct1, &spec).unwrap();
        let mut d_cur = gu.uplift_1limb_to_fast30(&mut g, &ct1, &spec).unwrap();
        assert_same("block: uplift", &gu.download_ct(&mut g, &d_cur).unwrap(), &cur);
        let mut inv_msgs = Vec::new();
        let mut blind_msgs = Vec::new();
        for (idx, (w, dw)) in layers.iter().zip(&d_layers).enumerate() {
            cur = ffn.eval_ffn_layer(&cur, w).unwrap();
            let next = gu.eval_ffn_layer(&mut g, &d_cur, dw, 1).unwrap();
            gu.free_ct(&mut g, std::mem::replace(&mut d_cur, next));
            assert_same(&format!("block: GDN_{idx} (gemm_pt32 + bilinear + grafted ModDown)"), &gu.download_ct(&mut g, &d_cur).unwrap(), &cur);
            if idx + 1 < layers.len() {
                let s_blind = server.prepare_blinded_1scalar_rmsnorm(&cur, eps, alphas[idx]).unwrap();
                let d_s = gu.prepare_blinded_1scalar_rmsnorm(&mut g, &d_cur, eps, alphas[idx]).unwrap();
                assert_same(&format!("block: blinded sum of squares {idx}"), &gu.download_ct(&mut g, &d_s).unwrap(), &s_blind);
                gu.free_ct(&mut g, d_s);
                let (ct_inv, _) = client.assist_rmsnorm_1scalar(&s_blind, cur.level(), eng.default_scale() / 1024.0, &seeds).unwrap();
                cur = server.apply_1scalar_inv_rms(&cur, &ct_inv, &gammas[idx], alphas[idx]).unwrap();
                let d_inv = gu.upload_ct(&mut g, &ct_inv).unwrap();
                let next = gu.apply_1scalar_inv_rms(&mut g, &d_cur, &d_inv, &gammas[idx], alphas[idx]).unwrap();
                gu.free_ct(&mut g, d_inv);
                gu.free_ct(&mut g, std::mem::replace(&mut d_cur, next));
                assert_same(&format!("block: RMSNorm apply {idx}"), &gu.download_ct(&mut g, &d_cur).unwrap(), &cur);
                blind_msgs.push(s_blind);
                inv_msgs.push(ct_inv);
            }
        }
        let egress = server.mod_switch_egress_to_1limb(&cur).unwrap();
        let d_egress = gu.mod_switch_egress_to_1limb(&mut g, &d_cur).unwrap();
        assert_same("block: 1-limb egress", &gu.download_ct(&mut g, &d_egress).unwrap(), &egress);
        assert_eq!(egress.level(), 1);
        gu.free_ct(&mut g, d_cur);
        gu.free_ct(&mut g, d_egress);

        // End to end: the assist sees exactly the CPU's blinded message and replies with the CPU's inv_rms.
        let mut calls = 0usize;
        let d_out = gu
            .run_uplift_gdn_rmsnorm_block(&mut g, &ct1, &spec, &d_layers, &gammas, &alphas, eps, 1, |msg, lvl| {
                assert_same("block e2e: RMSNorm message", msg, &blind_msgs[calls]);
                assert_eq!(msg.ct.k, 1, "only the 1-scalar message crosses to the host");
                assert!(lvl > 1);
                calls += 1;
                Ok(inv_msgs[calls - 1].clone())
            })
            .unwrap();
        assert_eq!(calls, layers.len() - 1);
        let got = gu.download_ct(&mut g, &d_out).unwrap();
        assert_same("block e2e: egress", &got, &egress);
        gu.free_ct(&mut g, d_out);
        for w in d_layers {
            gu.free_ffn(&mut g, w);
        }
        gu.free(&mut g);

        let mut want = vec![0.0f64; d_model * sc];
        for c in 0..d_model {
            for w in 0..9 {
                for t in 0..half {
                    want[c * sc + (2 * w) * half + t] = vals[c * 9 + w];
                    want[c * sc + (2 * w + 1) * half + t] = vals[c * 9 + w];
                }
            }
        }
        for (idx, w) in layers.iter().enumerate() {
            want = w.forward_clear(&want, sc);
            if idx + 1 < layers.len() {
                want = rmsnorm_clear_channels(&want, d_model, sc, &gammas[idx], eps);
            }
        }
        let dec = client.decrypt_once_egress(&got, d_model, got.level(), got.scale).unwrap();
        let acc = AccuracyMetrics::compute(&dec, &want);
        assert!(acc.cosine_similarity > 0.99, "GPU block cos = {:.6}, max_err = {:.3e}", acc.cosine_similarity, acc.max_abs_err);
    }
}
