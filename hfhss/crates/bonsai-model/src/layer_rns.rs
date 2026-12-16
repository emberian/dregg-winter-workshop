//! The Mode A block (public ternary weights) over a generic wire ring ([`super::mpc::ring`]): at `R = ZmExt2` the
//! two-plane block over `M = p61 * m61`, in which every truncation is the wrap-free pair-seeded `trunc_rns` (80 bytes
//! per element, no dealer) instead of the bit-dealt `trunc_v` (about 10 KB per element); at `R = Fp61` exactly
//! [`super::layer::run_block_tree`]'s default Mode A path (same calls, same order, same bytes), which
//! `--fp61-generic` runs as the end-to-end check of the port.
//!
//! The path covered is `run_block_tree` without secret weights, `--fold-norm`, `--norm-defer-in` or an outsourced
//! `out_proj` (Mode B); the token forest is handled as there. Fixed-point plan and stage names are `layer.rs`'s.
//!
//! ## Truncation error
//! `trunc_rns` errs in `(-2, 2)` output units (mean `-2^-s`), `trunc_v` in `{-1, 0, 1}`. Every truncation of this block
//! was checked for an assumption on that range:
//! - the rescales of products and projections and the `rsqrt` Newton steps only feed later arithmetic; a one-unit
//!   wider error changes accuracy, not any check;
//! - the gates `g` bound the decay window's upper side (`dlt < 4`, see [`BlockRing::decay_window`]): with the output
//!   truncation's error below `2 * 2^-20` the per-token slack is `dmax_g + 2^-19`, so `dlt < (t - 1) (7 dmax_g +
//!   2^-19) < 4` still holds for `t` below about 3500;
//! - the repeated squarings of the decay (`vb = 56`) and the forward substitution's `delta_int_bits`, `core_int_bits`
//!   are `vb` declarations: at `ZmExt2` a value past its `vb` costs privacy (`2^(log2|x| + 1 - 119)` per opening), never
//!   correctness, since `trunc_rns` is exact for any `|x| < M / 2 - 3 2^119`;
//! - nothing in the block compares a truncation output for equality (the `y_obs in {y, y - 1}` argument of
//!   `sarvam_moe_3proc/gates.rs` has no counterpart here).
//!
//! ## Range checks, kept and dropped (at `ZmExt2`)
//! - Dropped: the output range check `trunc_v` runs after every truncation (`[0, 2^(vb - s + 2))` on the shifted
//!   output). It exists because the bit-dealt truncation is only correct on `|x| < 2^vb`; `trunc_rns` is correct on the
//!   whole `|x| < M / 2 - 3 2^119` and no later gate of the block needs these outputs in a window, except the spline
//!   inputs below.
//! - Dropped with it: the same range check on each spline's input truncation inside `spline_v` (`|x| < 2^val_bits`
//!   with slack). It served the bit-dealt input truncation's correctness; `spline_v2` opens its input as `trunc_rns`
//!   does, exact for any size. The table window itself (`[x_min, x_min + width - h)`) is, as today, a calibration
//!   precondition that no gate enforces (vgates module doc: "nothing in the gate enforces the window"); outside it
//!   `spline_v2` reads the table at `tr mod 2^R` without an abort, as `spline_x` reads a wrapped bucket. Enforcing it
//!   would need a check whose accepted interval lies inside the window, i.e. honest inputs within about `0.57` of it
//!   (`range_check_rns_split` at `j = 3`), tighter than the calibrated `val_bits` of the activation tables.
//! - Kept: the decay window (`dlt > -8188`, the exp table's lower edge), as [`Party::range_check_rns_split`] with
//!   `j = 2` ([`BlockRing::decay_window`]): `range_check_rns`'s `3 2^k` slack below zero would admit `dlt` down to
//!   `-16380`.
//! - Not needed: binding the planes of dealt values. The custodians deal no value that enters the data path as an
//!   integer: Beaver masks and tuples are per-plane field elements, removed by each plane's own opening algebra and
//!   sacrificed per plane, so a dealer whose planes disagree breaks a per-plane relation, not the integer the planes
//!   name. The client's input mask `rho` is random per plane and checked per plane by the client.

use crate::backend::{LocalShareMatmul, OverrideProjection, ProjectionBackend};
use crate::config::{BonsaiConfig, ProjDescriptor, ProjKind};
use crate::hadamard::{signed_fwht_ring, HADAMARD_BLOCK};
use crate::layer::{Ancestry, IntProj, Plan, RsqrtSite, FCW, FDW, FGW, FN, FNW, FQ, FROT, FX, TREE_ROOT};
use crate::model::*;
use crate::trunk::{proj_r_from_packed_cfg, qi};
use dark_3pc_core::mpc::ring::linear::Codes;
use dark_3pc_core::mpc::ring::{linear, Arith, AuthRing, Aw, Fm61, Fp61, ZmExt2};
use dark_3pc_core::mpc::ringmpc::MaskedOperand;
use dark_3pc_core::mpc::rnsgates::TruncSeg;
use std::ops::Range;
use dark_3pc_core::mpc::*;

/// The operations of the block whose construction depends on the ring beyond [`Ring`].
pub trait BlockRing: AuthRing {
    /// Verified spline, then verified truncation of its output to `2^out_frac` (`|f| < 2^out_int_bits`):
    /// `spline_to_v` at `Fp61`, `spline_to_v2` at `ZmExt2`.
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self>;
    /// Batched `beta = sigmoid(b)` (at `2^24`) and `g = gtabs(a)` (at `2^20`), sharing one `spline_v2` + `trunc_rns`
    /// call at `ZmExt2`.
    fn gates_beta_g(p: &mut Party, plan: &Plan, b: &Aw<Self>, a: &Aw<Self>, t: usize, st: &Sites) -> (Aw<Self>, Aw<Self>);
    /// Wide-range `rsqrt(w)`: at `ZmExt2` with `s.newton > 2`, uses the multi-scale dual-output `spline_v2` exponent seed
    /// + 2 Newton steps (`rsqrt_exp_zm`); otherwise uses `s.table` + `s.newton` steps.
    fn rsqrt_wide(p: &mut Party, s: &RsqrtSite, w: &Aw<Self>) -> Aw<Self>;
    /// The decay window's lower side on `dlt` at `2^20`: abort unless `dlt > -8188` (the exp table covers `dlt / 8` on
    /// `[-1023.5, 0.5)`); honest sums above `-4092` pass. `layer.rs`'s check at `Fp61`, its two-plane form at `ZmExt2`.
    fn decay_window(p: &mut Party, dlt: &Aw<Self>);
    /// Evaluate `SiLU(gt)` (at `2^20`) and truncate `upv` (from `2^fproj` to `2^24`). On `ZmExt2`, batches the spline's
    /// output truncation with `upv`'s truncation into a single online `TruncBatch` round (-1 round/MLP layer).
    fn silu_and_up_trunc(
        p: &mut Party,
        spec: &SplineSpec,
        gt: &Aw<Self>,
        gate_out: u32,
        upv: &Aw<Self>,
        vb_up: u32,
        up_shift: u32,
    ) -> (Aw<Self>, Aw<Self>);
}

impl BlockRing for Fp61 {
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        p.spline_to_v(spec, &x.to_au(), out_frac, out_int_bits).into()
    }
    fn gates_beta_g(p: &mut Party, plan: &Plan, b: &Aw<Self>, a: &Aw<Self>, t: usize, st: &Sites) -> (Aw<Self>, Aw<Self>) {
        let nv = plan.gtabs.len();
        let tsg = [plan.sigmoid.clone()];
        let beta = spline_to(p, &SplineSpec { tables: &tsg, tab_of: None, in_frac: FN + FDW, val_bits: st.ab_vb }, b, 24, st.beta_out);
        let tab_of: Vec<u16> = (0..t * nv).map(|i| (i % nv) as u16).collect();
        let g = spline_to(p, &SplineSpec { tables: &plan.gtabs, tab_of: Some(&tab_of), in_frac: FN + FDW, val_bits: st.ab_vb }, a, 20, st.g_out);
        (beta, g)
    }
    fn rsqrt_wide(p: &mut Party, s: &RsqrtSite, w: &Aw<Self>) -> Aw<Self> {
        rsqrt_wide_fallback(p, s, w)
    }
    fn decay_window(p: &mut Party, dlt: &Aw<Self>) {
        // layer.rs: with w = dlt 2^20 + 4092 2^20 - 1, honest dlt in (-4092, 4) gives w in [0, 2^32), and anything
        // range_check(w, 32) accepts has w >= -2^32, i.e. dlt > -8188.
        if p.checks.range {
            let w = p.add_const(&dlt.to_au(), (4092u64 << 20) - 1);
            p.range_check(&w, 32);
        }
    }
    fn silu_and_up_trunc(
        p: &mut Party,
        spec: &SplineSpec,
        gt: &Aw<Self>,
        gate_out: u32,
        upv: &Aw<Self>,
        vb_up: u32,
        up_shift: u32,
    ) -> (Aw<Self>, Aw<Self>) {
        let sg = spline_to(p, spec, gt, 20, gate_out);
        let up24 = tv(p, upv, vb_up, up_shift);
        (sg, up24)
    }
}

impl BlockRing for ZmExt2 {
    /// `spline_to_v2` (rnsspline.rs): the input opened as `trunc_rns` opens it, the pair-seeded two-plane key, the output
    /// truncated by `trunc_rns`, with guard-bucket out-of-window abort.
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        (&p.spline_to_v2_ext2(spec, &x.to_au2_ext(), out_frac, out_int_bits)).into()
    }
    fn gates_beta_g(p: &mut Party, plan: &Plan, b: &Aw<Self>, a: &Aw<Self>, t: usize, st: &Sites) -> (Aw<Self>, Aw<Self>) {
        let nv = plan.gtabs.len();
        let n = t * nv;
        let mut tables = Vec::with_capacity(nv + 1);
        tables.push(plan.sigmoid.clone());
        tables.extend(plan.gtabs.iter().cloned());
        let mut tab_of = vec![0u16; 2 * n];
        for i in 0..n {
            tab_of[n + i] = (i % nv + 1) as u16;
        }
        let mut ba = b.clone();
        ba.extend(a);
        tally::<ZmExt2>(p, "spline", 2 * n, 0);
        let y_q = p.spline_v2_ext2(&SplineSpec { tables: &tables, tab_of: Some(&tab_of), in_frac: FN + FDW, val_bits: st.ab_vb }, &ba.to_au2_ext());
        let mut y_aw: Aw<ZmExt2> = (&y_q).into();
        // Scale `beta` (in `[0, 1]` at `Q46`) locally by `16` so both `beta -> 2^24` and `g -> 2^20` share one `>> 26` truncation.
        let s16 = ZmExt2::from_i128(16);
        for i in 0..n {
            y_aw.v[i] = ZmExt2::mul(y_aw.v[i], s16);
            y_aw.m[i] = ZmExt2::mac_scale(s16, y_aw.m[i]);
        }
        let ob = plan.sigmoid.out_bits;
        let vb = ob + (st.beta_out + 4).max(st.g_out);
        let y_tr = tv(p, &y_aw, vb, ob - 20);
        (y_tr.range(0..n), y_tr.range(n..2 * n))
    }
    fn rsqrt_wide(p: &mut Party, s: &RsqrtSite, w: &Aw<Self>) -> Aw<Self> {
        if s.newton > 2 {
            // Wide dynamic range (e.g. rs_qk, rs_g): exponent-seeded multi-scale spline_v2 + 2 Newton steps.
            let w_min = (2f64).powi(-2 * (s.y_int_bits as i32)) * 1.01;
            p.rsqrt_exp_zm_ext2(w, s.table.width, w_min, s.fw, s.w_val_bits, s.fy, s.y_int_bits, s.fwn)
        } else {
            rsqrt_wide_fallback(p, s, w)
        }
    }
    /// `w = dlt 2^20 + 4092 2^20 - 1`, `range_check_rns_split(w, 32, 2)`: honest `dlt in (-4092, 4)` gives
    /// `w in [0, 2^32)`, accepted for every mask; anything accepted has `w > -3 2^30`, i.e. `dlt > -4092 - 3072 = -7164`,
    /// inside the table's `-8188`. (`range_check_rns(w, 32)` would only give `w >= -3 2^32 + 3`, `dlt >= -16380`.)
    fn decay_window(p: &mut Party, dlt: &Aw<Self>) {
        if p.checks.range {
            let w = p.add_const_r::<ZmExt2>(dlt, ZmExt2::from_i128((4092i128 << 20) - 1));
            p.range_check_rns_split_ext2(&w, 32, 2);
        }
    }
    fn silu_and_up_trunc(
        p: &mut Party,
        spec: &SplineSpec,
        gt: &Aw<Self>,
        gate_out: u32,
        upv: &Aw<Self>,
        vb_up: u32,
        up_shift: u32,
    ) -> (Aw<Self>, Aw<Self>) {
        let ob = spec.tables[0].out_bits;
        tally::<ZmExt2>(p, "spline", gt.len(), 0);
        let sg_raw: Aw<ZmExt2> = (&p.spline_v2_ext2(spec, &gt.to_au2_ext())).into();
        let sg_shift = ob - 20;
        let sg_vb = ob + gate_out;
        if up_shift == 0 && sg_shift == 0 {
            return (sg_raw, upv.clone());
        }
        let mut tb = TruncBatch::with_capacity(sg_raw.len() + upv.len());
        let sg_at = if sg_shift > 0 { Some(tb.push(&sg_raw, sg_vb, sg_shift)) } else { None };
        let up_at = if up_shift > 0 { Some(tb.push(upv, vb_up, up_shift)) } else { None };
        let tr = tb.run(p, None);
        let sg = sg_at.map_or(sg_raw, |at| tr.range(at));
        let up24 = up_at.map_or_else(|| upv.clone(), |at| tr.range(at));
        (sg, up24)
    }
}

/// One public ternary projection in the plane-wise form: codes, integer group scales `round(s 2^16)` (`IntProj`'s
/// field values as integers), rotation signs.
pub struct ProjR {
    pub n: usize,
    pub k: usize,
    pub codes: Codes,
    pub q: Vec<i128>,
    pub signs: Vec<i8>,
}

impl ProjR {
    /// The projection with byte codes (a copy of `p`'s).
    pub fn of(p: &IntProj) -> Self {
        assert_eq!(p.codes.len(), p.n * p.k, "the ring-generic block needs the public projection");
        Self { n: p.n, k: p.k, codes: Codes::I8(p.codes.clone()), q: p.q.iter().map(|&x| fp_signed(x)).collect(), signs: p.signs.clone() }
    }
    /// The projection with packed codes; `p`'s byte codes are released.
    pub fn packed(p: &mut IntProj) -> Self {
        assert_eq!(p.codes.len(), p.n * p.k, "the ring-generic block needs the public projection");
        let codes = Codes::pack(&p.codes);
        p.codes = Vec::new();
        Self { n: p.n, k: p.k, codes, q: p.q.iter().map(|&x| fp_signed(x)).collect(), signs: p.signs.clone() }
    }
    /// Convert a [`PackedTernary`] projection into [`ProjR`] applying `cfg.hadamard_scale_adjust()`.
    pub fn from_packed_cfg(p: PackedTernary, cfg: &BonsaiConfig) -> Self {
        proj_r_from_packed_cfg(p, cfg)
    }
}

/// A token RMSNorm's scales: the input `x` (at `2^24`) is first truncated by `pre` bits (`|x| < 2^vb_x` there), its
/// squares summed at `2^(2 (24 - pre))` (the `rsqrt` site's `fw`), and `x y g` truncated to `2^FN` (`|.| < 2^vb_out` at
/// its scale). Layer 0: input norm `pre = 0`, `vb_out = 58`; post norm `pre = 4`, `vb_x = 30`, `vb_out = 55`.
#[derive(Clone, Copy, Debug)]
pub struct NormSite {
    pub pre: u32,
    pub vb_x: u32,
    pub vb_out: u32,
}

/// Per-layer input bounds (`val_bits`) and output integer bits of the block's spline sites, and its norm scales.
/// [`Sites::layer0`] is `layer.rs`'s layer-0 plan; the full model sets them per layer from the calibration.
#[derive(Clone, Copy, Debug)]
pub struct Sites {
    pub conv_vb: u32,
    pub conv_out: u32,
    pub ab_vb: u32,
    pub beta_out: u32,
    pub g_out: u32,
    pub z_vb: u32,
    pub z_out: u32,
    pub norm_in: NormSite,
    /// Bits dropped from the core (at `2^22`) before the gated norm.
    pub core_pre: u32,
    /// Declared bound (bits) of out_proj's output at `2^41`.
    pub vb_attn: u32,
}

impl Sites {
    pub fn layer0() -> Self {
        let cfrac = FN + FROT + FQ + FCW;
        Self {
            conv_vb: cfrac + 6,
            conv_out: 7,
            ab_vb: FN + FDW + 5,
            beta_out: 1,
            g_out: 6,
            z_vb: FN + FROT + FQ + 6,
            z_out: 7,
            norm_in: NormSite { pre: 0, vb_x: 0, vb_out: 58 },
            core_pre: 0,
            vb_attn: 47,
        }
    }
}

/// Every layer's post-norm + SwiGLU MLP (GDN and full-attention layers alike): projections, post-norm weight and site,
/// the SiLU table and its input bound.
pub struct MlpR {
    pub layer: usize,
    pub hadamard_block: usize,
    pub rms_norm_eps: f64,
    pub gate: ProjR,
    pub up: ProjR,
    pub down: ProjR,
    pub ln_post: Vec<i128>,
    pub rs_post: RsqrtSite,
    pub silu16: dark_nonlin::vec_spline3pc::VecSplineTable,
    pub norm_post: NormSite,
    pub gate_vb: u32,
    pub gate_out: u32,
    /// Declared bounds (bits, at their scales) of `up` (`2^(FN + frot + FQ)`), `act` (`2^44`) and `down` (`2^(20 + frot + FQ)`).
    pub vb_up: u32,
    pub vb_act: u32,
    pub vb_down: u32,
}

/// The plan's projections and field constants in plane-wise form, its architecture config, and its sites.
pub struct PlanR {
    pub layer: usize,
    pub cfg: BonsaiConfig,
    pub qkv: ProjR,
    pub z: ProjR,
    pub out: ProjR,
    pub mlp: MlpR,
    pub ln_in: Vec<i128>,
    pub norm_w: Vec<i128>,
    pub sites: Sites,
}

impl PlanR {
    /// From `plan` (byte codes copied), with layer 0's sites (27B defaults, honoring `plan.gdn_v_grouped`).
    pub fn new(plan: &Plan) -> Self {
        assert!(plan.secret.is_none(), "the ring-generic block takes public weights (mode a)");
        let mut cfg = BonsaiConfig::bonsai_27b();
        cfg.gdn_v_grouped = plan.gdn_v_grouped;
        Self::build(0, cfg, plan, [&plan.qkv, &plan.z, &plan.out, &plan.gate, &plan.up, &plan.down].map(ProjR::of))
    }

    /// From `plan`, packing its projections' codes and releasing the byte codes (the full model's form).
    pub fn packed(plan: &mut Plan, sites: Sites) -> Self {
        assert!(plan.secret.is_none(), "the ring-generic block takes public weights (mode a)");
        let ps = [ProjR::packed(&mut plan.qkv), ProjR::packed(&mut plan.z), ProjR::packed(&mut plan.out), ProjR::packed(&mut plan.gate), ProjR::packed(&mut plan.up), ProjR::packed(&mut plan.down)];
        let mut cfg = BonsaiConfig::bonsai_27b();
        cfg.gdn_v_grouped = plan.gdn_v_grouped;
        let mut r = Self::build(0, cfg, plan, ps);
        r.sites = sites;
        r
    }

    /// From the GDN projections and the MLP built elsewhere (the full model's packed loader); `plan` supplies the norm
    /// weights.
    pub fn from_parts(plan: &Plan, qkv: ProjR, z: ProjR, out: ProjR, mlp: MlpR, sites: Sites) -> Self {
        let mut cfg = BonsaiConfig::bonsai_27b();
        cfg.gdn_v_grouped = plan.gdn_v_grouped;
        Self::from_parts_cfg(mlp.layer, cfg, plan, qkv, z, out, mlp, sites)
    }

    /// Config-driven constructor supporting 27B (`H_1024`), 2B (`H_512`), or synthetic configs.
    #[allow(clippy::too_many_arguments)]
    pub fn from_parts_cfg(layer: usize, cfg: BonsaiConfig, plan: &Plan, qkv: ProjR, z: ProjR, out: ProjR, mut mlp: MlpR, sites: Sites) -> Self {
        let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| fp_signed(x)).collect() };
        mlp.layer = layer;
        mlp.hadamard_block = cfg.hadamard_block;
        mlp.rms_norm_eps = cfg.rms_norm_eps;
        Self { layer, cfg, qkv, z, out, mlp, ln_in: ints(&plan.ln_in), norm_w: ints(&plan.norm_w), sites }
    }

    fn build(layer: usize, cfg: BonsaiConfig, plan: &Plan, ps: [ProjR; 6]) -> Self {
        let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| fp_signed(x)).collect() };
        let [qkv, z, out, gate, up, down] = ps;
        let frot = cfg.hadamard_frot();
        let fproj = FN + frot + FQ;
        let mlp = MlpR {
            layer,
            hadamard_block: cfg.hadamard_block,
            rms_norm_eps: cfg.rms_norm_eps,
            gate,
            up,
            down,
            ln_post: ints(&plan.ln_post),
            rs_post: plan.rs_post.clone(),
            silu16: plan.silu16.clone(),
            norm_post: NormSite { pre: 4, vb_x: 30, vb_out: 55 },
            gate_vb: fproj + 4,
            gate_out: 5,
            vb_up: fproj + 5,
            vb_act: 49,
            vb_down: 20 + frot + FQ + 6,
        };
        Self { layer, cfg, qkv, z, out, mlp, ln_in: ints(&plan.ln_in), norm_w: ints(&plan.norm_w), sites: Sites::layer0() }
    }
}

pub fn rotate_r<R: AuthRing>(x: &Aw<R>, t: usize, signs: &[i8]) -> Aw<R> {
    signed_fwht_ring(x, t, signs, HADAMARD_BLOCK)
}

pub fn rotate_r_block<R: AuthRing>(x: &Aw<R>, t: usize, signs: &[i8], block: usize) -> Aw<R> {
    signed_fwht_ring(x, t, signs, block)
}

pub fn gemm_r<R: AuthRing>(proj: &ProjR, x: &Aw<R>, t: usize) -> Aw<R> {
    R::ternary_gemm_w(&proj.codes, &proj.q, proj.n, proj.k, x, t)
}

fn dense_r<R: AuthRing>(x: &Aw<R>, t: usize, w: &[i64], rows: usize, cols: usize) -> Aw<R> {
    x.lin(|v| linear::dense::<Fp61>(v, t, w, rows, cols), |v| linear::dense::<Fm61>(v, t, w, rows, cols))
}

fn scale_cols_r<R: AuthRing>(x: &Aw<R>, w: &[i128]) -> Aw<R> {
    x.lin(|v| linear::scale_cols::<Fp61>(v, w), |v| linear::scale_cols::<Fm61>(v, w))
}

fn row_sums_r<R: AuthRing>(x: &Aw<R>, group: usize) -> Aw<R> {
    x.lin(|v| linear::row_sums::<Fp61>(v, group), |v| linear::row_sums::<Fm61>(v, group))
}

/// Causal depthwise conv over the token forest in plane `F` (parameterized by `qkv_dim` and `conv_k`).
fn conv1d_cfg<F: dark_3pc_core::mpc::ring::Plane>(qkv: &[u64], t: usize, taps: &[i64], anc: &Ancestry, qkv_dim: usize, conv_k: usize) -> Vec<u64> {
    let mut conv = vec![0u64; t * qkv_dim];
    for r in 0..t {
        for ch in 0..qkv_dim {
            let mut acc: i128 = 0;
            for j in 0..conv_k {
                if let Some(src) = anc.conv_src(r, j) {
                    acc += taps[ch * conv_k + j] as i128 * qkv[src * qkv_dim + ch] as i128;
                }
            }
            conv[r * qkv_dim + ch] = F::from_i128(acc);
        }
    }
    conv
}

/// The decay prefix sums in plane `F`: `dlt[h, (ti, si)] = c_ti - c_si`, `c` the gate sums along each root path.
fn decay_dlt_cfg<F: dark_3pc_core::mpc::ring::Plane>(g: &[u64], t: usize, anc: &Ancestry, nv: usize) -> Vec<u64> {
    let mut cum = vec![0u64; t * nv];
    for r in 0..t {
        let pa = anc.parents[r];
        for h in 0..nv {
            cum[r * nv + h] = if pa == TREE_ROOT { g[r * nv + h] } else { F::add(cum[pa as usize * nv + h], g[r * nv + h]) };
        }
    }
    let mut dlt = Vec::with_capacity(nv * anc.pairs.len());
    for h in 0..nv {
        for &(ti, si) in &anc.pairs {
            dlt.push(F::sub(cum[ti * nv + h], cum[si * nv + h]));
        }
    }
    dlt
}

/// Per stage and operation: `(elements, protocol-ideal peer bytes summed over the three custodians)` of this process's
/// block, for the roofline (`--json` custodian stats, `ops`). The ideal counts every word a primitive's construction
/// sends (dealt correlations, hand-overs, opening halves) and nothing else (no flush digests); splines are counted by
/// elements only. Each element is `R::BYTES` per word. The truncation, window-check and forward-substitution formulas are
/// the two-plane constructions' (`trunc_rns`, `range_check_rns_split`, the three-way opening); at `Fp61` those lines
/// count operations but their bytes are not `trunc_v`'s.
static OPS: std::sync::Mutex<std::collections::BTreeMap<String, std::collections::BTreeMap<&'static str, (u64, u64)>>> = std::sync::Mutex::new(std::collections::BTreeMap::new());

fn tally<R: AuthRing>(p: &Party, op: &'static str, n: usize, words: usize) {
    let mut g = OPS.lock().unwrap();
    let e = g.entry(p.net.stage.clone()).or_default().entry(op).or_insert((0, 0));
    e.0 += n as u64;
    e.1 += (words * R::BYTES) as u64;
}

/// The tallies as JSON: `{"stage": {"op": [elements, ideal_bytes], ...}, ...}`.
pub fn ops_json() -> String {
    let g = OPS.lock().unwrap();
    let st: Vec<String> = g.iter().map(|(s, m)| format!("\"{s}\":{{{}}}", m.iter().map(|(k, v)| format!("\"{k}\":[{},{}]", v.0, v.1)).collect::<Vec<_>>().join(","))).collect();
    format!("{{{}}}", st.join(","))
}

/// Ideal words of the ring-generic primitives (ringmpc.rs), summed over the custodians, at `n` outputs (`m` second
/// inputs): a product sends `4n + m` dealt words to `b`, `2n + 2m` hand-over words to `a`, and `2n + m` opening words
/// each way; a square `4n + 2n + 2 * 2n`; a hand-over to the pair `2n`; a three-way opening (`open_any`) `2n + n + 2n`;
/// `trunc_rns` the same five per element (rnsgates' `rns_cost_per_element`: 80 bytes at two planes).
const fn mul_words(n: usize, m: usize) -> usize {
    10 * n + 5 * m
}

fn mul<R: BlockRing>(p: &mut Party, x: &Aw<R>, y: &Aw<R>) -> Aw<R> {
    tally::<R>(p, "mul", x.len(), mul_words(x.len(), y.len()));
    Party::mul_r(p, x, y)
}

fn mul_map<R: BlockRing>(p: &mut Party, x: &Aw<R>, y: &Aw<R>, map: &[u32]) -> Aw<R> {
    tally::<R>(p, "mul", x.len(), mul_words(x.len(), y.len()));
    Party::mul_map_r(p, x, y, map)
}

fn mul_rows<R: BlockRing>(p: &mut Party, x: &Aw<R>, y: &Aw<R>, group: usize) -> Aw<R> {
    tally::<R>(p, "mul", x.len(), mul_words(x.len(), y.len()));
    Party::mul_rows_r(p, x, y, group)
}

fn square<R: BlockRing>(p: &mut Party, x: &Aw<R>) -> Aw<R> {
    tally::<R>(p, "square", x.len(), 10 * x.len());
    Party::square_r(p, x)
}

fn spline_to<R: BlockRing>(p: &mut Party, spec: &SplineSpec, x: &Aw<R>, out_frac: u32, out_int_bits: u32) -> Aw<R> {
    tally::<R>(p, "spline", x.len(), 0);
    <R as BlockRing>::spline_to(p, spec, x, out_frac, out_int_bits)
}

/// `layer.rs`'s `tv`: verified truncation ([`Ring::trunc`]), nothing for `s = 0`.
pub fn tv<R: AuthRing>(p: &mut Party, x: &Aw<R>, vb: u32, s: u32) -> Aw<R> {
    tvd(p, x, vb, s, None)
}

/// `layer.rs`'s `tvd`: [`tv`] with the dealer fixed.
fn tvd<R: AuthRing>(p: &mut Party, x: &Aw<R>, vb: u32, s: u32, d: Option<usize>) -> Aw<R> {
    if s == 0 {
        return x.clone();
    }
    tally::<R>(p, "trunc", x.len(), 5 * x.len());
    R::trunc_w(p, x, vb, s, d)
}

/// Independent truncations queued into one segmented round ([`AuthRing::trunc_segs_w`]), each at its own `(vb, s)`.
struct TruncBatch<R: AuthRing> {
    x: Aw<R>,
    segs: Vec<TruncSeg>,
}

impl<R: AuthRing> TruncBatch<R> {
    fn with_capacity(n: usize) -> Self {
        Self { x: Aw::with_capacity(n), segs: Vec::new() }
    }

    /// Queue `x` (`|x| < 2^vb`, shifted right by `s`); returns where its outputs land.
    fn push(&mut self, x: &Aw<R>, vb: u32, s: u32) -> Range<usize> {
        let at = self.x.len();
        if x.len() > 0 {
            self.x.extend(x);
            self.segs.push(TruncSeg { len: x.len(), vb, s });
        }
        at..at + x.len()
    }

    /// One round for every queued segment, none if nothing is queued.
    fn run(self, p: &mut Party, d: Option<usize>) -> Aw<R> {
        if self.segs.is_empty() {
            return Aw::default();
        }
        tally::<R>(p, "trunc", self.x.len(), 5 * self.x.len());
        R::trunc_segs_w(p, &self.x, &self.segs, d)
    }
}

/// Independent products `x_i y_map(i)` queued into one [`Party::mul_map_r`] round.
struct MulBatch<R: AuthRing> {
    x: Aw<R>,
    y: Aw<R>,
    map: Vec<u32>,
}

impl<R: BlockRing> MulBatch<R> {
    fn new() -> Self {
        Self { x: Aw::default(), y: Aw::default(), map: Vec::new() }
    }

    /// Append right operands; returns the index of the first.
    fn rhs(&mut self, y: &Aw<R>) -> u32 {
        let at = self.y.len() as u32;
        self.y.extend(y);
        at
    }

    /// Queue left operands `x`, element `i` times right operand `map(i)`; returns where the products land.
    fn lhs(&mut self, x: &Aw<R>, map: impl Fn(usize) -> u32) -> Range<usize> {
        self.lhs_parts([x], map)
    }

    /// [`MulBatch::lhs`] of the concatenation of `parts`.
    fn lhs_parts<'a>(&mut self, parts: impl IntoIterator<Item = &'a Aw<R>>, map: impl Fn(usize) -> u32) -> Range<usize>
    where
        R: 'a,
    {
        let at = self.x.len();
        for x in parts {
            self.x.extend(x);
        }
        self.map.extend((0..self.x.len() - at).map(map));
        at..self.x.len()
    }

    fn run(self, p: &mut Party) -> Aw<R> {
        mul_map(p, &self.x, &self.y, &self.map)
    }
}

/// `layer::rsqrt_wide`: spline initial guess (or exponent-seeded multi-scale `rsqrt_exp_zm` for wide sites on `ZmExt2`),
/// then Newton steps `y <- y (3 - w y^2) / 2`.
pub fn rsqrt_wide_r<R: BlockRing>(p: &mut Party, s: &RsqrtSite, w: &Aw<R>) -> Aw<R> {
    R::rsqrt_wide(p, s, w)
}

fn rsqrt_wide_fallback<R: BlockRing>(p: &mut Party, s: &RsqrtSite, w: &Aw<R>) -> Aw<R> {
    let tables = [s.table.clone()];
    let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: s.fw, val_bits: s.w_val_bits };
    let mut y = spline_to(p, &spec, w, s.fy, s.y_int_bits);
    if s.newton == 0 {
        return y;
    }
    let wn = tv(p, w, s.w_val_bits, s.fw - s.fwn);
    const FS: u32 = 20;
    for _ in 0..s.newton {
        let sq = square(p, &y);
        let sq = tv(p, &sq, 2 * s.fy + 2 * s.y_int_bits + 1, 2 * s.fy - FS);
        let pr = mul(p, &wn, &sq);
        let pr = tv(p, &pr, s.fwn + FS + 2, s.fwn);
        let t = p.add_const_r(&pr.neg(), R::from_i128(3i128 << FS));
        let yt = mul(p, &y, &t);
        y = tv(p, &yt, s.fy + FS + s.y_int_bits + 2, FS + 1);
    }
    y
}

fn trc<R: BlockRing>(p: &mut Party, trace: bool, name: &str, frac: u32, v: &Aw<R>) {
    if trace {
        p.open_to_client_r::<R>(name, frac, &v.v);
    }
}

/// A token RMSNorm (`layer.rs`'s input and post norms) with explicit `eps`: `x` at `2^24` (`t x dim`),
/// weights `g` (`dim`) at `2^FNW`, output at `2^FN` ([`NormSite`]). Works for any `dim`.
pub fn rmsnorm_r_eps<R: BlockRing>(p: &mut Party, rs: &RsqrtSite, site: &NormSite, x: &Aw<R>, g: &[i128], eps: f64) -> Aw<R> {
    let dim = g.len();
    let fx = FX - site.pre;
    assert_eq!(rs.fw, 2 * fx, "rsqrt site reads the squares at 2^{} but the norm makes them at 2^{}", rs.fw, 2 * fx);
    let xs = tv(p, x, site.vb_x, site.pre);
    let sq = square(p, &xs);
    let ss = row_sums_r(&sq, dim);
    let w = p.add_const_r(&ss, R::from_i128(qi(dim as f64 * eps, 2 * fx)));
    let y = rsqrt_wide_r(p, rs, &w); // 2^fy
    let prd = mul_rows(p, &xs, &y, dim); // 2^(fx + fy)
    let prd = scale_cols_r(&prd, g); // 2^(fx + fy + FNW)
    tv(p, &prd, site.vb_out, fx + rs.fy + FNW - FN)
}

/// Token RMSNorm using default [`EPS`] (`1e-6`); prefer [`rmsnorm_r_eps`] with `cfg.rms_norm_eps`.
pub fn rmsnorm_r<R: BlockRing>(p: &mut Party, rs: &RsqrtSite, site: &NormSite, x: &Aw<R>, g: &[i128]) -> Aw<R> {
    rmsnorm_r_eps(p, rs, site, x, g, EPS)
}

/// The GDN mixer's per-token front: input norm, projections, conv (`conv` maps the pre-conv `qkv` rows to the conv
/// output rows), SiLU, q/k L2 norms, gates.
pub struct GdnFront<R: AuthRing> {
    pub qkv: Aw<R>,
    pub z: Aw<R>,
    pub qkn: Aw<R>,
    pub v: Aw<R>,
    pub beta: Aw<R>,
    pub g: Aw<R>,
}

fn gdn_front_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    x0: &Aw<R>,
    t: usize,
    conv: &dyn Fn(&Aw<R>) -> Aw<R>,
    unit_norm_q: bool,
    trace: bool,
    backend: &mut B,
) -> GdnFront<R> {
    let cfg = &pr.cfg;
    let (d_model, nv, hd) = (cfg.hidden_size, cfg.linear_num_value_heads, cfg.linear_head_dim);
    let (key_dim, qkv_dim) = (cfg.key_dim(), cfg.qkv_dim());
    let frot = cfg.hadamard_frot();
    let fproj = FN + frot + FQ;
    let st = &pr.sites;

    // ---- input RMSNorm ----
    p.stage("rmsnorm_in");
    let xn1 = rmsnorm_r_eps(p, &plan.rs_in, &st.norm_in, x0, &pr.ln_in, cfg.rms_norm_eps);
    trc(p, trace, "xn1", FN, &xn1);

    // ---- projections through ProjectionBackend seam ----
    p.stage("linear_gdn_in");
    let desc_qkv = ProjDescriptor {
        layer: pr.layer,
        kind: ProjKind::GdnQkv,
        in_dim: d_model,
        out_dim: qkv_dim,
        hadamard_block: cfg.hadamard_block,
        in_frac: FN,
        out_frac: fproj,
        out_vb: fproj + 6,
        out_shift: 0,
    };
    let desc_z = ProjDescriptor {
        layer: pr.layer,
        kind: ProjKind::GdnZ,
        in_dim: d_model,
        out_dim: cfg.val_dim(),
        hadamard_block: cfg.hadamard_block,
        in_frac: FN,
        out_frac: fproj,
        out_vb: st.z_vb,
        out_shift: 0,
    };
    let (mut qkv, z) = backend.project_pair(p, desc_qkv, &pr.qkv, desc_z, &pr.z, &xn1, t);
    if p.fire("linear") {
        qkv.v[0] = R::add(qkv.v[0], R::from_i128(TAMPER_DELTA as i128));
    }
    let a = dense_r(&xn1, t, &plan.wa, nv, d_model); // 2^32
    let b = dense_r(&xn1, t, &plan.wb, nv, d_model);
    trc(p, trace, "qkv", fproj, &qkv);
    // conv1d (causal, depthwise), 2^(fproj + FCW)
    let cv = conv(&qkv);
    p.stage("silu_conv");
    let t64 = [plan.silu64.clone()];
    let cfrac = fproj + FCW;
    let conv_act = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: cfrac, val_bits: st.conv_vb }, &cv, 16, st.conv_out);
    trc(p, trace, "conv_act", 16, &conv_act);
    let qk_idx: Vec<usize> = (0..t).flat_map(|r| r * qkv_dim..r * qkv_dim + 2 * key_dim).collect();
    let v_idx: Vec<usize> = (0..t).flat_map(|r| r * qkv_dim + 2 * key_dim..(r + 1) * qkv_dim).collect();
    let (qk, v) = (conv_act.gather(&qk_idx), conv_act.gather(&v_idx));

    // ---- q/k L2 norms ----
    p.stage("l2norm_qk");
    let sq = square(p, &qk); // 2^32
    let ss = row_sums_r(&sq, hd); // t x (2 * NK) heads
    let w = p.add_const_r(&ss, R::from_i128(qi(cfg.rms_norm_eps, 32)));
    let y = rsqrt_wide_r(p, &plan.rs_qk, &w); // 2^20
    let prd = mul_rows(p, &qk, &y, hd); // 2^36
    let qkn = if unit_norm_q {
        // ChunkBuf mode: keep unit-norm `q_tilde = sqrt(hd) * q` and `k` directly at `2^{CHUNKBUF_F_K = 16}`;
        // the `sqrt(hd)` factor is absorbed into `eps_scaled = hd * eps` inside downstream `ssm_norm`.
        let qk16 = tv(p, &prd, 37, 36 - CHUNKBUF_F_K);
        trc(p, trace, "qkn", CHUNKBUF_F_K, &qk16);
        qk16
    } else {
        let (qscale, kscale) = (R::from_i128(qi(1.0 / (hd as f64).sqrt(), 12)), R::from_i128(1 << 12));
        let prd = Aw::<R> {
            v: prd.v.iter().enumerate().map(|(i, &e)| R::mul(e, if (i % (2 * key_dim)) < key_dim { qscale } else { kscale })).collect(),
            m: prd.m.iter().enumerate().map(|(i, &m)| R::mac_scale(if (i % (2 * key_dim)) < key_dim { qscale } else { kscale }, m)).collect(),
        }; // 2^48
        let qkn = tv(p, &prd, 49, 24);
        trc(p, trace, "qkn", 24, &qkn);
        qkn
    };

    // ---- gates ----
    p.stage("gates_beta_g");
    let (beta, g) = R::gates_beta_g(p, plan, &b, &a, t, st);
    trc(p, trace, "beta", 24, &beta);
    trc(p, trace, "g", 20, &g);
    GdnFront { qkv, z, qkn, v, beta, g }
}

/// The decay exponentials `Gamma = exp(dlt) = exp(dlt / 8)^8` of the pairs' gate-sum differences `dlt` (at `2^20`), with
/// the window check ([`BlockRing::decay_window`]).
fn decay_r<R: BlockRing>(p: &mut Party, plan: &Plan, dlt: &Aw<R>) -> Aw<R> {
    if p.checks.range {
        // range_check_rns_split(w, 32, 2): trunc_rns (5), 7-root power tuples (4 * 7 - 2 = 26 dealt), their opening (7).
        tally::<R>(p, "window_check", dlt.len(), 38 * dlt.len());
    }
    R::decay_window(p, dlt);
    let texp = [plan.exp.clone()];
    // in_frac 23 reads the 2^20-scaled dlt as dlt / 8.
    let mut gam = spline_to(p, &SplineSpec { tables: &texp, tab_of: None, in_frac: 23, val_bits: 33 }, dlt, 24, 2);
    for _ in 0..3 {
        // 2^48; |.| < 2^8 for any dlt < 4 (exp(dlt / 8)^8 <= e^4 < 2^6).
        let sq = square(p, &gam);
        gam = tv(p, &sq, 56, 24);
    }
    gam
}

/// Optional outsourced `out_proj` hook (Mode B): takes rotated `gated` at `2^(20 + frot)` (`t x K`) and returns `attn` at `2^24`.
pub type OutProjHookR<'a, R> = Option<&'a mut dyn FnMut(&mut Party, &Aw<R>, usize) -> Aw<R>>;

/// The GDN mixer's per-token back: gated RMSNorm against `SiLU(z)`, `out_proj` through `backend`, residual.
/// When `unit_norm_q` is true, `core` carries `o_tilde = sqrt(hd) * o` at `2^22`, so `eps_scaled = hd * EPS` is
/// folded into the RMSNorm variance and `sqrt(hd)` cancels cleanly without precision loss on small-norm reset heads.
/// Returns `h1 = x0 + attn`.
#[allow(clippy::too_many_arguments)]
fn gdn_back_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    core: &Aw<R>,
    z: &Aw<R>,
    x0: &Aw<R>,
    t: usize,
    unit_norm_q: bool,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    let cfg = &pr.cfg;
    let hd = cfg.linear_head_dim;
    let frot = cfg.hadamard_frot();
    let fproj = FN + frot + FQ;
    let f_out_raw = 20 + frot + FQ;
    let st = &pr.sites;

    // ---- gated RMSNorm ----
    p.stage("gated_norm");
    let fc = 22 - st.core_pre;
    assert_eq!(plan.rs_g.fw, 2 * fc, "gated-norm rsqrt site scale");
    let o = if unit_norm_q {
        debug_assert!(hd.is_power_of_two());
        let log_hd = hd.trailing_zeros();
        let cs = tv(p, core, 22 + 7, st.core_pre); // o_tilde = sqrt(hd) * o at 2^fc
        let sq = square(p, &cs); // hd * o_i^2 at 2^(2 fc)
        let ss = row_sums_r(&sq, hd); // hd * sum o_i^2 at 2^(2 fc)
        // Absorb `eps_scaled = hd * cfg.rms_norm_eps` into the variance: w_tilde = hd * (sum o_i^2 + hd * eps).
        let eps_scaled = (hd as f64) * cfg.rms_norm_eps;
        let w_tilde = p.add_const_r(&ss, R::from_i128(qi((hd as f64) * eps_scaled, 2 * fc)));
        // Exact power-of-two shift by `log2(hd)` maps `w_tilde` back to `plan.rs_g`'s calibrated window `sum o_i^2 + hd * eps`.
        let w = tv(p, &w_tilde, (plan.rs_g.w_val_bits + log_hd).min(58), log_hd);
        let y = rsqrt_wide_r(p, &plan.rs_g, &w); // 1 / sqrt(sum o_i^2 + hd * eps) at 2^fy
        // `cs * y = (sqrt(hd) * o) / sqrt(sum o_i^2 + hd * eps)` already carries the `sqrt(hd)` RMSNorm factor,
        // so scale by `w_plain = norm_w / sqrt(hd)` at `2^FGW`.
        let o = mul_rows(p, &cs, &y, hd); // 2^(fc + fy)
        let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
        let norm_w_plain: Vec<i128> = pr.norm_w.iter().map(|&w| (w as f64 * inv_sqrt_hd).round() as i128).collect();
        let o = scale_cols_r(&o, &norm_w_plain); // 2^(fc + fy + FGW)
        tv(p, &o, 56, fc + plan.rs_g.fy + FGW - 20) // 2^20
    } else {
        let cs = tv(p, core, 22 + 3, st.core_pre);
        let sq = square(p, &cs); // 2^(2 fc)
        let ss = row_sums_r(&sq, hd);
        let w = p.add_const_r(&ss, R::from_i128(qi(hd as f64 * cfg.rms_norm_eps, 2 * fc)));
        let y = rsqrt_wide_r(p, &plan.rs_g, &w); // 2^fy
        let o = mul_rows(p, &cs, &y, hd); // 2^(fc + fy)
        let o = scale_cols_r(&o, &pr.norm_w); // 2^(fc + fy + FGW)
        tv(p, &o, 56, fc + plan.rs_g.fy + FGW - 20) // 2^20
    };
    let t64 = [plan.silu64.clone()];
    let sz = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: fproj, val_bits: st.z_vb }, z, 20, st.z_out);
    let gated = mul(p, &o, &sz); // 2^40
    let gated = tv(p, &gated, 49, 20);
    trc(p, trace, "gated", 20, &gated);

    // ---- out_proj (via ProjectionBackend) + residual ----
    p.stage("out_proj");
    // Reorder tiled value heads (`r * nk + kh`) to grouped order (`kh * ratio + r`) when `ssm_out`
    // is stored grouped (`prism.hadamard.gdn_v_grouped` on 27B; no-op when `ratio == 1` as on 2B).
    let gated_out = if cfg.gdn_v_grouped && cfg.gdn_gqa_ratio() > 1 {
        let nv = cfg.linear_num_value_heads;
        let val_dim = cfg.val_dim();
        let mut perm = Vec::with_capacity(t * val_dim);
        for r in 0..t {
            let row_base = r * val_dim;
            for dh in 0..nv {
                let sh = cfg.gdn_ssm_out_src_head(dh);
                let src_base = row_base + sh * hd;
                perm.extend(src_base..src_base + hd);
            }
        }
        gated.gather(&perm)
    } else {
        gated
    };
    let desc_out = ProjDescriptor {
        layer: pr.layer,
        kind: ProjKind::GdnOut,
        in_dim: cfg.val_dim(),
        out_dim: cfg.hidden_size,
        hadamard_block: cfg.hadamard_block,
        in_frac: 20,
        out_frac: FX,
        out_vb: st.vb_attn,
        out_shift: f_out_raw - FX,
    };
    let attn24 = backend.project(p, desc_out, &pr.out, &gated_out, t);
    let h1 = x0.add(&attn24);
    trc(p, trace, "attn", FX, &attn24);
    trc(p, trace, "h1", FX, &h1);
    h1
}

/// The shared post-norm + SwiGLU MLP of every layer routed through `backend` using explicit `rms_norm_eps`:
/// `h1 -> y = h1 + down(SiLU(gate) up)` at `2^24`.
pub fn mlp_with_backend_eps<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    m: &MlpR,
    h1: &Aw<R>,
    t: usize,
    rms_norm_eps: f64,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    let st = m;
    let frot = m.hadamard_block.trailing_zeros() / 2;
    let fproj = FN + frot + FQ;
    let f_down_raw = 20 + frot + FQ;
    // ---- post RMSNorm ----
    p.stage("rmsnorm_post");
    let xn2 = rmsnorm_r_eps(p, &m.rs_post, &m.norm_post, h1, &m.ln_post, rms_norm_eps);
    trc(p, trace, "xn2", FN, &xn2);

    // ---- SwiGLU MLP ----
    p.stage("linear_mlp_gate_up");
    let desc_gate = ProjDescriptor {
        layer: m.layer,
        kind: ProjKind::MlpGate,
        in_dim: m.gate.k,
        out_dim: m.gate.n,
        hadamard_block: m.hadamard_block,
        in_frac: FN,
        out_frac: fproj,
        out_vb: st.gate_vb,
        out_shift: 0,
    };
    let desc_up = ProjDescriptor {
        layer: m.layer,
        kind: ProjKind::MlpUp,
        in_dim: m.up.k,
        out_dim: m.up.n,
        hadamard_block: m.hadamard_block,
        in_frac: FN,
        out_frac: fproj,
        out_vb: st.vb_up,
        out_shift: 0,
    };
    let (gt, upv) = backend.project_pair(p, desc_gate, &m.gate, desc_up, &m.up, &xn2, t);
    trc(p, trace, "gate", fproj, &gt);
    p.stage("silu_mlp");
    let t16 = [m.silu16.clone()];
    let (sg, up24) = R::silu_and_up_trunc(
        p,
        &SplineSpec { tables: &t16, tab_of: None, in_frac: fproj, val_bits: st.gate_vb },
        &gt,
        st.gate_out,
        &upv,
        st.vb_up,
        fproj - 24,
    );
    let act = mul(p, &sg, &up24); // 2^44
    let act = tv(p, &act, st.vb_act, 24); // 2^20
    trc(p, trace, "act", 20, &act);
    p.stage("linear_mlp_down");
    let desc_down = ProjDescriptor {
        layer: m.layer,
        kind: ProjKind::MlpDown,
        in_dim: m.down.k,
        out_dim: m.down.n,
        hadamard_block: m.hadamard_block,
        in_frac: 20,
        out_frac: FX,
        out_vb: st.vb_down,
        out_shift: f_down_raw - FX,
    };
    let dn24 = backend.project(p, desc_down, &m.down, &act, t);
    p.stage("residual_out");
    trc(p, trace, "down", FX, &dn24);
    let y = h1.add(&dn24);
    p.stage("done");
    y
}

/// The shared post-norm + SwiGLU MLP of every layer routed through `backend`, using `m.rms_norm_eps`.
pub fn mlp_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    m: &MlpR,
    h1: &Aw<R>,
    t: usize,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    mlp_with_backend_eps(p, m, h1, t, m.rms_norm_eps, trace, backend)
}

/// Default local-matmul wrapper around [`mlp_with_backend`].
pub fn mlp_r<R: BlockRing>(p: &mut Party, m: &MlpR, h1: &Aw<R>, t: usize, trace: bool) -> Aw<R> {
    mlp_with_backend(p, m, h1, t, trace, &mut LocalShareMatmul)
}

/// [`crate::layer::run_block_tree`]'s Mode A/B path over ring `R` routed through any [`ProjectionBackend`].
pub fn run_block_tree_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    x0: &Aw<R>,
    anc: &Ancestry,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    assert!(plan.secret.is_none() && !plan.fold_norm && plan.norm_defer_in.is_none(), "the ring-generic block covers mode a without --fold-norm and --norm-defer-in");
    let cfg = &pr.cfg;
    let (d_model, nk, nv, hd, qkv_dim, conv_k) = (
        cfg.hidden_size,
        cfg.linear_num_key_heads,
        cfg.linear_num_value_heads,
        cfg.linear_head_dim,
        cfg.qkv_dim(),
        cfg.linear_conv_kernel_dim,
    );
    let (key_dim, val_dim) = (cfg.key_dim(), cfg.val_dim());
    let t = anc.parents.len();
    assert_eq!(x0.len(), t * d_model);
    let conv = |qkv: &Aw<R>| qkv.lin(|v| conv1d_cfg::<Fp61>(v, t, &plan.conv, anc, qkv_dim, conv_k), |v| conv1d_cfg::<Fm61>(v, t, &plan.conv, anc, qkv_dim, conv_k));
    let GdnFront { qkv: _, z, qkn, v, beta, g } = gdn_front_with_backend(p, plan, pr, x0, t, &conv, false, trace, backend);

    // ---- decay matrix Gamma_ts = exp(c_t - c_s), s a strict ancestor of t ----
    p.stage("decay_exp");
    let np = anc.pairs.len();
    let dlt = g.lin(|v| decay_dlt_cfg::<Fp61>(v, t, anc, nv), |v| decay_dlt_cfg::<Fm61>(v, t, anc, nv));
    let gam = decay_r(p, plan, &dlt);
    let pair_idx = |h: usize, ti: usize, si: usize| h * np + anc.pidx[ti * t + si];

    // ---- GDN core (dealer 0 for the pair-held matrix work) ----
    p.stage("gdn_gram");
    tally::<R>(p, "to_pair", qkn.len(), 2 * qkn.len());
    let qkp = p.to_pair_r(&qkn, D0);
    let heads = |off: usize| -> Vec<Aw<R>> {
        (0..nk).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * key_dim + off + h * hd..r * 2 * key_dim + off + (h + 1) * hd).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(key_dim));
    let kt: Vec<Aw<R>> = kh.iter().map(|m| m.gather(&(0..hd * t).map(|i| (i % t) * hd + i / t).collect::<Vec<_>>())).collect();
    tally::<R>(p, "matmul", nk * t * t, mm_words(nk, t, hd, t, true));
    let kk = p.matmul_pair_r(D0, &kh, &kh, t, hd, t, true);
    tally::<R>(p, "matmul", nk * t * t, mm_words(nk, t, hd, t, false));
    let qkm = p.matmul_pair_r(D0, &qh, &kt, t, hd, t, false);
    let mut flat = Aw::<R>::default();
    for x in kk.iter().chain(qkm.iter()) {
        flat.extend(x);
    }
    let flat = tvd(p, &flat, 49, 24, Some(D0)); // 2^24
    let (kk24, qk24) = (flat.range(0..nk * t * t), flat.range(nk * t * t..flat.len()));
    trc(p, trace, "qk24", 24, &qk24);

    p.stage("gdn_mix");
    let npairs = gam.len();
    let mut gidx = Vec::with_capacity(npairs);
    for h in 0..nv {
        let kh_ = h % nk;
        for &(ti, si) in &anc.pairs {
            gidx.push(kh_ * t * t + ti * t + si);
        }
    }
    let mut gk = kk24.gather(&gidx);
    gk.extend(&qk24.gather(&gidx));
    let mut gg = gam.clone();
    gg.extend(&gam);
    let prod = mul(p, &gg, &gk); // 2^48
    let (pk, pq) = (prod.range(0..npairs), prod.range(npairs..2 * npairs));
    let pk = tv(p, &pk, 49, 24);
    let bmap: Vec<u32> = {
        let mut m = Vec::with_capacity(npairs);
        for h in 0..nv {
            for &(ti, _si) in &anc.pairs {
                m.push((ti * nv + h) as u32);
            }
        }
        m
    };
    let vmap: Vec<u32> = (0..t * val_dim).map(|i| ((i / val_dim) * nv + (i % val_dim) / hd) as u32).collect();
    let (lb, pq, bv) = if R::BYTES == 16 {
        let mut mb = MulBatch::<R>::new();
        let beta_y = mb.rhs(&beta);
        let lb_at = mb.lhs(&pk, |i| beta_y + bmap[i]);
        let bv_at = mb.lhs(&v, |i| beta_y + vmap[i]);
        let mb_out = mb.run(p);
        let mut tb = TruncBatch::with_capacity(mb_out.len() + pq.len());
        let lb_t = tb.push(&mb_out.range(lb_at), 49, 24);
        let pq_t = tb.push(&pq, 49, 20);
        let bv_t = tb.push(&mb_out.range(bv_at), 46, 18);
        let tr = tb.run(p, Some(D0));
        (tr.range(lb_t), tr.range(pq_t), tr.range(bv_t))
    } else {
        let lb = mul_map(p, &pk, &beta, &bmap); // 2^48
        let lb = tvd(p, &lb, 49, 24, Some(D0)); // L at 2^24
        let pq = tvd(p, &pq, 49, 20, Some(D0)); // P off-diagonal at 2^28
        let bv = mul_map(p, &v, &beta, &vmap); // 2^40
        let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
        (lb, pq, bv)
    };
    let diag_idx: Vec<usize> = (0..nk).flat_map(|kh_| (0..t).map(move |ti| kh_ * t * t + ti * t + ti)).collect();
    let mut cat = lb.clone();
    for x in [&pq, &bv, &qk24.gather(&diag_idx)] {
        cat.extend(x);
    }
    tally::<R>(p, "to_pair", cat.len(), if R::BYTES == 16 { 2 * cat.len() } else { 0 });
    let cat = R::pair_held_w(p, &cat, D0);
    let (o1, o2, o3) = (lb.len(), lb.len() + pq.len(), lb.len() + pq.len() + bv.len());
    let (lb, pq, bv, qkd) = (cat.range(0..o1), cat.range(o1..o2), cat.range(o2..o3), cat.range(o3..cat.len()));
    let sixteen = R::from_i128(1 << 4);
    let mut lmat = vec![Aw::<R>::zeros(t * t); nv];
    let mut pmat = vec![Aw::<R>::zeros(t * t); nv];
    let mut bvh = vec![Aw::<R>::zeros(t * hd); nv];
    for h in 0..nv {
        let kh_ = h % nk;
        for &(ti, si) in &anc.pairs {
            let pi = pair_idx(h, ti, si);
            (lmat[h].v[ti * t + si], lmat[h].m[ti * t + si]) = (lb.v[pi], lb.m[pi]);
            (pmat[h].v[ti * t + si], pmat[h].m[ti * t + si]) = (pq.v[pi], pq.m[pi]);
        }
        for ti in 0..t {
            let di = kh_ * t + ti;
            (pmat[h].v[ti * t + ti], pmat[h].m[ti * t + ti]) = (R::mul(qkd.v[di], sixteen), R::mac_scale(sixteen, qkd.m[di]));
            for j in 0..hd {
                let bi = ti * val_dim + h * hd + j;
                (bvh[h].v[ti * hd + j], bvh[h].m[ti * hd + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    p.stage("gdn_forward_sub");
    tally::<R>(p, "forward_sub", nv * t * hd, fs_words_cfg(t, nv, hd));
    let core_h = p.gdn_forward_sub_r(D0, &lmat, &pmat, &bvh, t, hd, 24, 28, 22, 22, 6, 3);
    let core = heads_to_rows_cfg(&core_h, t, nv, hd);
    trc(p, trace, "core", 22, &core);
    let h1 = gdn_back_with_backend(p, plan, pr, &core, &z, x0, t, false, trace, backend);
    mlp_with_backend(p, &pr.mlp, &h1, t, trace, backend)
}

/// [`crate::layer::run_block_tree`]'s Mode A/B path over ring `R` (`LocalShareMatmul`, or [`OverrideProjection`] on
/// `(pr.layer, ProjKind::GdnOut)` when `out_hook` is supplied).
pub fn run_block_tree_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, anc: &Ancestry, trace: bool, out_hook: OutProjHookR<'_, R>) -> Aw<R> {
    match out_hook {
        Some(h) => {
            let mut backend = OverrideProjection::new(
                LocalShareMatmul,
                pr.layer,
                ProjKind::GdnOut,
                |p: &mut Party, _desc: ProjDescriptor, gr: &Aw<R>, t: usize| h(p, gr, t),
            );
            run_block_tree_with_backend(p, plan, pr, x0, anc, trace, &mut backend)
        }
        None => run_block_tree_with_backend(p, plan, pr, x0, anc, trace, &mut LocalShareMatmul),
    }
}

/// Dealer of the pair-held matrix work of every GDN core.
const D0: usize = 0;

/// Ideal words of a batch of `h` pair-held matrix products `m x k` by `k x n`.
fn mm_words(h: usize, m: usize, k: usize, n: usize, gram: bool) -> usize {
    let b = if gram { 0 } else { k * n };
    h * (2 * m * n + m * k + b + m * n + 2 * (2 * m * k + b))
}

fn fs_words_cfg(t: usize, nv: usize, hd: usize) -> usize {
    let (tt, thd) = (t * t, t * hd);
    nv * (7 * thd + 2 * tt) + 8 * nv * tt + t * 10 * nv * hd + 5 * nv * thd
}

/// Per-head `t x hd` blocks to `t x (nv * hd)` rows.
fn heads_to_rows_cfg<R: AuthRing>(hs: &[Aw<R>], t: usize, nv: usize, hd: usize) -> Aw<R> {
    let val_dim = nv * hd;
    let mut core = Aw::<R>::zeros(t * val_dim);
    for (h, ch) in hs.iter().enumerate() {
        for ti in 0..t {
            core.v[ti * val_dim + h * hd..ti * val_dim + (h + 1) * hd].copy_from_slice(&ch.v[ti * hd..(ti + 1) * hd]);
            core.m[ti * val_dim + h * hd..ti * val_dim + (h + 1) * hd].copy_from_slice(&ch.m[ti * hd..(ti + 1) * hd]);
        }
    }
    core
}

/// Default oblivious chunk cadence `W` for reciprocal-free lazy-flush GDN (`W in {8, 16, 32}`).
pub const CHUNKBUF_DEFAULT_W: usize = 32;
/// Base state `M_0` fractional precision bits (`2^24`).
pub const CHUNKBUF_F_S: u32 = 24;
/// Normalized key / unit-norm query fractional precision bits (`2^16`).
pub const CHUNKBUF_F_K: u32 = 16;
/// Delta write / value / unit-norm readout fractional precision bits (`2^22`).
pub const CHUNKBUF_F_D: u32 = 22;
/// Decay / beta gate scalar fractional precision bits (`2^20`).
pub const CHUNKBUF_F_A: u32 = 20;
/// Free local left-shift aligning `K^T D_tilde` (`2^(F_K + F_D) = 2^38`) to `Gamma * M_0` (`2^(F_S + F_A) = 2^44`).
pub const CHUNKBUF_FLUSH_LSHIFT: u32 = (CHUNKBUF_F_S + CHUNKBUF_F_A) - (CHUNKBUF_F_K + CHUNKBUF_F_D);
/// Right-shift mapping `k^T k` / `k^T q_tilde` (`2^(2 * F_K) = 2^32`) to `2^F_A` (`2^20`).
pub const CHUNKBUF_KK_SHIFT: u32 = 2 * CHUNKBUF_F_K - CHUNKBUF_F_A;
/// Right-shift mapping `M_0^T k` / `M_0^T q_tilde` (`2^(F_S + F_K) = 2^40`) to `2^F_D` (`2^22`).
pub const CHUNKBUF_M0_K_SHIFT: u32 = CHUNKBUF_F_S + CHUNKBUF_F_K - CHUNKBUF_F_D;

/// Configuration for Chunk-Buffered Reciprocal-Free Lazy-Flush GDN (`ChunkBuf`).
///
/// Uses a strictly **public, oblivious** chunk cadence `chunk_size` (`W in {8, 16, 32}`, default `32`; zero
/// secret-dependent rescale timing) and optional **Decayed Error Feedback** (`Gamma_{W-1} R_prev`, never
/// undecayed `R_prev`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChunkBufConfig {
    /// Fixed public flush cadence `W` (`8`, `16`, or `32`; default `32`).
    pub chunk_size: usize,
    /// Enable Decayed Error Feedback (`R_dec = Trunc_{f_a}(Gamma_{W-1} R_prev)`) on chunk flush.
    pub decayed_ef: bool,
}

impl Default for ChunkBufConfig {
    fn default() -> Self {
        Self { chunk_size: CHUNKBUF_DEFAULT_W, decayed_ef: true }
    }
}

impl ChunkBufConfig {
    pub fn with_chunk_size(chunk_size: usize) -> Self {
        assert!(
            matches!(chunk_size, 8 | 16 | 32),
            "ChunkBufConfig::chunk_size must be in {{8, 16, 32}}, got {chunk_size}"
        );
        Self { chunk_size, decayed_ef: true }
    }

    pub fn with_decayed_ef(mut self, decayed_ef: bool) -> Self {
        self.decayed_ef = decayed_ef;
        self
    }
}

/// Optional truncation-noise model for [`ChunkBufClear`] torture tests (mirrors `ZmExt2` `trunc_rns` `±1 ULP` jitter).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ClearTruncMode {
    Exact,
    /// Deterministic `{-1, 0, +1}` `trunc_rns` jitter (`p = 0.25, 0.50, 0.25`).
    TruncRns { seed: u64 },
}

/// Cleartext fixed-point `ChunkBuf` implementation (`f_S = 24, f_k = 16, f_d = 22, f_a = 20`) matching the 3PC
/// [`GdnChunkBufState`] algebra exactly.
///
/// Tracks `peak_bits` across every pre-truncation integer intermediate and `wraps` against `M61 / 2` so long-horizon
/// tests can prove zero wrap-arounds over 4,096+ steps and reset torture (`alpha_t -> 0`, bimodal heads).
#[derive(Clone, Debug)]
pub struct ChunkBufClear {
    pub cfg: ChunkBufConfig,
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    pub tokens: usize,
    pub flushes: usize,
    /// Peak bit-length of any intermediate before truncation (stays `<= 47b < 58b`).
    pub peak_bits: u32,
    /// Count of intermediates exceeding `M61 / 2 = 2^60 - 1` (always `0` for honest inputs).
    pub wraps: usize,
    /// Per value head `h`: `hd x hd` frozen base state `M_0` (row = key dim `i`, col = val dim `j`) at `2^F_S`.
    pub m0: Vec<Vec<i64>>,
    /// Per value head `h`: optional Decayed Error Feedback remainder `R_prev` at `2^(F_S + F_A)`.
    pub r_ef: Vec<Vec<i64>>,
    /// Per key head `kh`: up to `W` buffered keys at `2^F_K`.
    pub k_buf: Vec<Vec<Vec<i64>>>,
    /// Per value head `h`: up to `W` buffered delta writes at `2^F_D`.
    pub d_buf: Vec<Vec<Vec<i64>>>,
    /// Running base decay `Gamma_tau[h]` at `2^F_A` (`1 << F_A` immediately after flush).
    pub gamma_base: Vec<i64>,
    /// Running intra-chunk decays `gamma_buf[s][h]` at `2^F_A` for buffered steps `s`.
    pub gamma_buf: Vec<Vec<i64>>,
    noise_state: u64,
    trunc_mode: ClearTruncMode,
}

const M61_HALF_U128: u128 = (1u128 << 60) - 1;

impl ChunkBufClear {
    pub fn new(nk: usize, nv: usize, hd: usize, cfg: ChunkBufConfig) -> Self {
        assert!(nk >= 1 && nv >= nk && nv % nk == 0 && hd >= 1);
        let hh = hd * hd;
        let r_ef = if cfg.decayed_ef { vec![vec![0i64; hh]; nv] } else { Vec::new() };
        Self {
            cfg,
            nk,
            nv,
            hd,
            tokens: 0,
            flushes: 0,
            peak_bits: 0,
            wraps: 0,
            m0: vec![vec![0i64; hh]; nv],
            r_ef,
            k_buf: vec![Vec::with_capacity(cfg.chunk_size); nk],
            d_buf: vec![Vec::with_capacity(cfg.chunk_size); nv],
            gamma_base: vec![1i64 << CHUNKBUF_F_A; nv],
            gamma_buf: Vec::with_capacity(cfg.chunk_size),
            noise_state: 0x9E37_79B9_7F4A_7C15,
            trunc_mode: ClearTruncMode::Exact,
        }
    }

    pub fn for_config(model_cfg: &BonsaiConfig, cb_cfg: ChunkBufConfig) -> Self {
        Self::new(model_cfg.linear_num_key_heads, model_cfg.linear_num_value_heads, model_cfg.linear_head_dim, cb_cfg)
    }

    pub fn with_trunc_mode(mut self, mode: ClearTruncMode) -> Self {
        self.trunc_mode = mode;
        if let ClearTruncMode::TruncRns { seed } = mode {
            self.noise_state = seed ^ 0x9E37_79B9_7F4A_7C15;
            if self.noise_state == 0 {
                self.noise_state = 1;
            }
        }
        self
    }

    #[inline]
    fn next_rns_jitter(&mut self) -> i64 {
        self.noise_state = self.noise_state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.noise_state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^= z >> 31;
        match z & 3 {
            0 => -1,
            3 => 1,
            _ => 0,
        }
    }

    #[inline]
    fn trunc(&mut self, x: i128, shift: u32) -> i64 {
        let mag = x.unsigned_abs();
        let bits = if mag == 0 { 0 } else { 128 - mag.leading_zeros() };
        if bits > self.peak_bits {
            self.peak_bits = bits;
        }
        if mag > M61_HALF_U128 {
            self.wraps += 1;
        }
        if shift == 0 {
            return x as i64;
        }
        let half = 1i128 << (shift - 1);
        let mut q = ((x + half) >> shift) as i64;
        if matches!(self.trunc_mode, ClearTruncMode::TruncRns { .. }) {
            q += self.next_rns_jitter();
        }
        q
    }

    /// Advance all `nv` heads by one token.
    /// - `q_tilde`: `nk * hd` **unit-norm** queries (`sqrt(hd) * q_t`).
    /// - `k`: `nk * hd` unit-norm keys.
    /// - `v`: `nv * hd` values.
    /// - `alpha`: `nv` per-head decay scalars in `[0, 1]` (exact `0.0` supported!).
    /// - `beta`: `nv` per-head write strengths in `[0, 1]`.
    ///
    /// Returns `nv * hd` unit-norm readouts `o_tilde_t = sqrt(hd) * S_{t+1}^T q_t` ready for `ssm_norm` with
    /// `eps_scaled = hd * eps`.
    pub fn step_layer_f64(&mut self, q_tilde: &[f64], k: &[f64], v: &[f64], alpha: &[f64], beta: &[f64]) -> Vec<f64> {
        self.step_layer_with_flush_policy(q_tilde, k, v, alpha, beta, false)
    }

    /// A speculative batch may end exactly on the flush boundary. Its last
    /// readout precedes the flush, so leave the full buffer intact until the
    /// caller resolves its checkpoint. No following read may skip the flush.
    pub(crate) fn step_layer_with_flush_policy(
        &mut self,
        q_tilde: &[f64],
        k: &[f64],
        v: &[f64],
        alpha: &[f64],
        beta: &[f64],
        defer_flush: bool,
    ) -> Vec<f64> {
        assert!(self.k_buf[0].len() < self.cfg.chunk_size, "resolve the pending speculative flush first");
        let (nk, nv, hd) = (self.nk, self.nv, self.hd);
        assert_eq!(q_tilde.len(), nk * hd);
        assert_eq!(k.len(), nk * hd);
        assert_eq!(v.len(), nv * hd);
        assert_eq!(alpha.len(), nv);
        assert_eq!(beta.len(), nv);

        let scale_k = (1u64 << CHUNKBUF_F_K) as f64;
        let scale_d = (1u64 << CHUNKBUF_F_D) as f64;
        let scale_a = (1u64 << CHUNKBUF_F_A) as f64;

        let q_int: Vec<Vec<i64>> = (0..nk)
            .map(|kh| q_tilde[kh * hd..(kh + 1) * hd].iter().map(|&x| (x * scale_k).round() as i64).collect())
            .collect();
        let k_int: Vec<Vec<i64>> = (0..nk)
            .map(|kh| k[kh * hd..(kh + 1) * hd].iter().map(|&x| (x * scale_k).round() as i64).collect())
            .collect();
        let v_int: Vec<Vec<i64>> = (0..nv)
            .map(|h| v[h * hd..(h + 1) * hd].iter().map(|&x| (x * scale_d).round() as i64).collect())
            .collect();
        let a_int: Vec<i64> = alpha.iter().map(|&x| (x * scale_a).round() as i64).collect();
        let b_int: Vec<i64> = beta.iter().map(|&x| (x * scale_a).round() as i64).collect();

        let tau = self.k_buf[0].len();

        // 1. Decay running scalars: Gamma_tau and gamma_{tau, s} (zero reciprocals!).
        if tau == 0 {
            self.gamma_base.copy_from_slice(&a_int);
        } else {
            for h in 0..nv {
                let prod = self.gamma_base[h] as i128 * a_int[h] as i128;
                self.gamma_base[h] = self.trunc(prod, CHUNKBUF_F_A);
            }
            for s in 0..tau - 1 {
                for h in 0..nv {
                    let prod = self.gamma_buf[s][h] as i128 * a_int[h] as i128;
                    self.gamma_buf[s][h] = self.trunc(prod, CHUNKBUF_F_A);
                }
            }
            self.gamma_buf.push(a_int.clone());
        }

        // Precompute intra-chunk key dots `k_s^T k_t` once per key head `kh`.
        let mut kk_buf = vec![vec![0i64; tau]; nk];
        for kh in 0..nk {
            for s in 0..tau {
                let mut dot = 0i128;
                for i in 0..hd {
                    dot += self.k_buf[kh][s][i] as i128 * k_int[kh][i] as i128;
                }
                kk_buf[kh][s] = self.trunc(dot, CHUNKBUF_KK_SHIFT);
            }
        }

        // 2-4. Retrieve u_t and compute write vector d_t per tiled value head (paired with key head `h % nk`).
        let mut d_new = Vec::with_capacity(nv);
        for h in 0..nv {
            let kh = h % nk;
            let gam_h = self.gamma_base[h] as i128;
            let mut u_acc = vec![0i128; hd];
            if self.flushes > 0 {
                let mut mk = vec![0i128; hd];
                let m0h = &self.m0[h];
                let kvec = &k_int[kh];
                for i in 0..hd {
                    let ki = kvec[i] as i128;
                    let row = &m0h[i * hd..(i + 1) * hd];
                    for j in 0..hd {
                        mk[j] = mk[j].wrapping_add((row[j] as i128).wrapping_mul(ki));
                    }
                }
                for j in 0..hd {
                    let u_base_hat = self.trunc(mk[j], CHUNKBUF_M0_K_SHIFT) as i128;
                    u_acc[j] = u_base_hat.wrapping_mul(gam_h);
                }
            }
            for s in 0..tau {
                let c_s = self.trunc(self.gamma_buf[s][h] as i128 * kk_buf[kh][s] as i128, CHUNKBUF_F_A) as i128;
                let ds = &self.d_buf[h][s];
                for j in 0..hd {
                    u_acc[j] += c_s * ds[j] as i128;
                }
            }
            let mut d_h = vec![0i64; hd];
            let bh = b_int[h] as i128;
            for j in 0..hd {
                let u_j = self.trunc(u_acc[j], CHUNKBUF_F_A);
                let diff = v_int[h][j] as i128 - u_j as i128;
                d_h[j] = self.trunc(diff * bh, CHUNKBUF_F_A);
            }
            d_new.push(d_h);
        }

        for kh in 0..nk {
            self.k_buf[kh].push(k_int[kh].clone());
        }
        for h in 0..nv {
            self.d_buf[h].push(d_new[h].clone());
        }
        let tau_next = tau + 1;

        // 5. Readout `o_tilde_t = S_{t+1}^T q_tilde_t` at `2^F_D`.
        let mut kq_buf = vec![vec![0i64; tau_next]; nk];
        for kh in 0..nk {
            for s in 0..tau_next {
                let mut dot = 0i128;
                for i in 0..hd {
                    dot += self.k_buf[kh][s][i] as i128 * q_int[kh][i] as i128;
                }
                kq_buf[kh][s] = self.trunc(dot, CHUNKBUF_KK_SHIFT);
            }
        }
        let mut out = vec![0f64; nv * hd];
        let inv_scale_d = 1.0 / scale_d;
        for h in 0..nv {
            let kh = h % nk;
            let gam_h = self.gamma_base[h] as i128;
            let mut o_acc = vec![0i128; hd];
            if self.flushes > 0 {
                let mut mq = vec![0i128; hd];
                let m0h = &self.m0[h];
                let qvec = &q_int[kh];
                for i in 0..hd {
                    let qi = qvec[i] as i128;
                    let row = &m0h[i * hd..(i + 1) * hd];
                    for j in 0..hd {
                        mq[j] = mq[j].wrapping_add((row[j] as i128).wrapping_mul(qi));
                    }
                }
                for j in 0..hd {
                    let o_base_hat = self.trunc(mq[j], CHUNKBUF_M0_K_SHIFT) as i128;
                    o_acc[j] = o_base_hat.wrapping_mul(gam_h);
                }
            }
            for s in 0..tau_next {
                let cq = if s < tau {
                    self.trunc(self.gamma_buf[s][h] as i128 * kq_buf[kh][s] as i128, CHUNKBUF_F_A) as i128
                } else {
                    kq_buf[kh][s] as i128
                };
                let ds = &self.d_buf[h][s];
                for j in 0..hd {
                    o_acc[j] += cq * ds[j] as i128;
                }
            }
            for j in 0..hd {
                let o_j = self.trunc(o_acc[j], CHUNKBUF_F_A);
                out[h * hd + j] = (o_j as f64) * inv_scale_d;
            }
        }
        self.tokens += 1;

        // 6. Oblivious chunk flush on exact public cadence `W`.
        if tau_next == self.cfg.chunk_size && !defer_flush {
            self.flush_chunk();
        }

        out
    }

    /// Convenience single-token `f32` layer step taking unit-norm `q_tilde` and returning `o_tilde` (`nv * hd`).
    pub fn step_layer_f32(&mut self, q_tilde: &[f32], k: &[f32], v: &[f32], alpha: &[f32], beta: &[f32]) -> Vec<f32> {
        let q64: Vec<f64> = q_tilde.iter().map(|&x| x as f64).collect();
        let k64: Vec<f64> = k.iter().map(|&x| x as f64).collect();
        let v64: Vec<f64> = v.iter().map(|&x| x as f64).collect();
        let a64: Vec<f64> = alpha.iter().map(|&x| x as f64).collect();
        let b64: Vec<f64> = beta.iter().map(|&x| x as f64).collect();
        self.step_layer_f64(&q64, &k64, &v64, &a64, &b64).into_iter().map(|x| x as f32).collect()
    }

    /// Convenience single-head step (`nk = nv = 1`) accepting standard `q` (`||q||_2 = 1 / sqrt(hd)`) and returning
    /// standard `o = S_{t+1}^T q` (scaled internally via `q_tilde = sqrt(hd) * q`).
    pub fn step_single_head_scaled_q(&mut self, q: &[f64], k: &[f64], v: &[f64], alpha: f64, beta: f64) -> Vec<f64> {
        assert_eq!((self.nk, self.nv), (1, 1));
        let sqrt_hd = (self.hd as f64).sqrt();
        let q_tilde: Vec<f64> = q.iter().map(|&x| x * sqrt_hd).collect();
        let o_tilde = self.step_layer_f64(&q_tilde, k, v, &[alpha], &[beta]);
        o_tilde.into_iter().map(|x| x / sqrt_hd).collect()
    }

    pub(crate) fn flush_chunk(&mut self) {
        let (nk, nv, hd, w) = (self.nk, self.nv, self.hd, self.k_buf[0].len());
        let had_m0 = self.flushes > 0;
        let use_ef = self.cfg.decayed_ef;
        for h in 0..nv {
            let kh = h % nk;
            let gam_h = self.gamma_base[h] as i128;
            let mut d_tilde: Vec<Vec<i64>> = Vec::with_capacity(w);
            for s in 0..w {
                if s + 1 < w {
                    let gs = self.gamma_buf[s][h] as i128;
                    let mut dt = vec![0i64; hd];
                    for j in 0..hd {
                        let prod = gs * self.d_buf[h][s][j] as i128;
                        dt[j] = self.trunc(prod, CHUNKBUF_F_A);
                    }
                    d_tilde.push(dt);
                } else {
                    d_tilde.push(self.d_buf[h][s].clone());
                }
            }
            let mut upd_row = vec![0i128; hd];
            for i in 0..hd {
                upd_row.fill(0);
                for s in 0..w {
                    let ksi = self.k_buf[kh][s][i] as i128;
                    let dts = &d_tilde[s];
                    for j in 0..hd {
                        upd_row[j] = upd_row[j].wrapping_add(ksi.wrapping_mul(dts[j] as i128));
                    }
                }
                let row_off = i * hd;
                for j in 0..hd {
                    let idx = row_off + j;
                    let mut m_raw = upd_row[j] << CHUNKBUF_FLUSH_LSHIFT;
                    if had_m0 {
                        m_raw = m_raw.wrapping_add((self.m0[h][idx] as i128).wrapping_mul(gam_h));
                        if use_ef {
                            let r_dec = self.trunc((self.r_ef[h][idx] as i128).wrapping_mul(gam_h), CHUNKBUF_F_A) as i128;
                            m_raw = m_raw.wrapping_add(r_dec);
                        }
                    }
                    let m_next = self.trunc(m_raw, CHUNKBUF_F_A);
                    if use_ef {
                        self.r_ef[h][idx] = m_raw.wrapping_sub((m_next as i128) << CHUNKBUF_F_A) as i64;
                    }
                    self.m0[h][idx] = m_next;
                }
            }
        }
        for kh in 0..nk {
            self.k_buf[kh].clear();
        }
        for h in 0..nv {
            self.d_buf[h].clear();
        }
        self.gamma_buf.clear();
        self.gamma_base.fill(1i64 << CHUNKBUF_F_A);
        self.flushes += 1;
    }

    /// Reconstruct real-valued `hd x hd` state matrix `S_t` for value head `h` (diagnostics & tests).
    pub fn materialize_state(&self, h: usize) -> Vec<f64> {
        let kh = h % self.nk;
        let hd = self.hd;
        let scale_s = (1u64 << CHUNKBUF_F_S) as f64;
        let scale_k = (1u64 << CHUNKBUF_F_K) as f64;
        let scale_d = (1u64 << CHUNKBUF_F_D) as f64;
        let scale_a = (1u64 << CHUNKBUF_F_A) as f64;
        let gam = self.gamma_base[h] as f64 / scale_a;
        let mut s_real = vec![0f64; hd * hd];
        if self.flushes > 0 {
            for idx in 0..hd * hd {
                s_real[idx] = (self.m0[h][idx] as f64 / scale_s) * gam;
            }
        }
        let tau = self.k_buf[kh].len();
        for s in 0..tau {
            let gs = if s + 1 < tau { self.gamma_buf[s][h] as f64 / scale_a } else { 1.0 };
            let ks = &self.k_buf[kh][s];
            let ds = &self.d_buf[h][s];
            for i in 0..hd {
                let ki = ks[i] as f64 / scale_k;
                for j in 0..hd {
                    s_real[i * hd + j] += gs * ki * (ds[j] as f64 / scale_d);
                }
            }
        }
        s_real
    }
}

/// Ideal words of a batch of `h` masked matrix products `m x k` by pre-masked `k x n` (`MaskedOperand`).
fn mm_masked_words(h: usize, m: usize, k: usize, n: usize) -> usize {
    h * (3 * m * n + 5 * m * k)
}

/// Chunk-Buffered Reciprocal-Free Lazy-Flush GDN state over authenticated 3PC wire ring `R` (`ChunkBuf`).
///
/// Holds the `NV x HD x HD` frozen base state `M_0` at `2^24` (masked **once** per `W` steps via
/// [`MaskedOperand`] on `ZmExt2`, cutting GDN traffic `15.3x` vs naive per-step recurrent and `266x` vs
/// `GdnPast` at `T = 4,096`), buffering at most `W` step vectors `(k_s, d_s)` and running decay scalars
/// `(Gamma_tau, gamma_{tau, s})` with **zero reciprocals anywhere** and a strictly public oblivious flush cadence.
pub struct GdnChunkBufState<R: AuthRing> {
    pub cfg: ChunkBufConfig,
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    pub qkv_dim: usize,
    pub conv_k: usize,
    pub tokens: usize,
    pub flushes: usize,
    pub m0_nonzero: bool,
    /// Per value head `h in 0..nv`: frozen `hd x hd` base state `M_0` at `2^{CHUNKBUF_F_S = 24}`, pair-held by `D0`.
    pub m0: Vec<Aw<R>>,
    /// Per value head `h in 0..nv`: `M_0` pre-masked once per chunk flush for [`Party::matmul_masked_a`].
    pub m0_masked: Vec<MaskedOperand<R>>,
    /// Optional Decayed Error Feedback remainder `R_prev` (`nv` matrices of `hd x hd` at `2^(F_S + F_A)`).
    pub r_ef: Vec<Aw<R>>,
    /// Per key head `kh in 0..nk`: buffered keys `k_s` (`tau < W` vectors of length `hd` at `2^16`, pair-held by `D0`).
    pub k_buf: Vec<Vec<Aw<R>>>,
    /// Per value head `h in 0..nv`: buffered delta writes `d_s` (`tau < W` vectors of length `hd` at `2^22`, pair-held by `D0`).
    pub d_buf: Vec<Vec<Aw<R>>>,
    /// Running chunk base decay `Gamma_tau` (`nv` elements at `2^20`); `None` denotes public `1.0 = 1 << F_A`.
    pub gamma_base: Option<Aw<R>>,
    /// Running intra-chunk decays `gamma_{tau, s}` (`s < tau`, each length `nv` at `2^20`); latest step has implicit `1.0`.
    pub gamma_buf: Vec<Aw<R>>,
    /// The last `min(tokens, conv_k - 1)` pre-conv `qkv` rows, oldest first.
    pub qkv_tail: Aw<R>,
}

/// Alias matching the `ChunkBufRns` name used in specifications and benchmarks.
pub type ChunkBufRns<R> = GdnChunkBufState<R>;

impl<R: AuthRing> GdnChunkBufState<R> {
    pub fn for_config(cfg: &BonsaiConfig) -> Self {
        Self::for_config_with(cfg, ChunkBufConfig::default())
    }

    pub fn for_config_with(cfg: &BonsaiConfig, cb_cfg: ChunkBufConfig) -> Self {
        let (nk, nv, hd) = (cfg.linear_num_key_heads, cfg.linear_num_value_heads, cfg.linear_head_dim);
        let hh = hd * hd;
        let r_ef = if cb_cfg.decayed_ef { vec![Aw::zeros(hh); nv] } else { Vec::new() };
        Self {
            cfg: cb_cfg,
            nk,
            nv,
            hd,
            qkv_dim: cfg.qkv_dim(),
            conv_k: cfg.linear_conv_kernel_dim,
            tokens: 0,
            flushes: 0,
            m0_nonzero: false,
            m0: vec![Aw::zeros(hh); nv],
            m0_masked: Vec::new(),
            r_ef,
            k_buf: (0..nk).map(|_| Vec::with_capacity(cb_cfg.chunk_size)).collect(),
            d_buf: (0..nv).map(|_| Vec::with_capacity(cb_cfg.chunk_size)).collect(),
            gamma_base: None,
            gamma_buf: Vec::with_capacity(cb_cfg.chunk_size),
            qkv_tail: Aw::default(),
        }
    }

    pub fn new() -> Self {
        Self::for_config(&BonsaiConfig::bonsai_27b())
    }

    /// Total authenticated base-state matrix elements stored in `m0` (`nv * hd * hd`, strictly constant for all `tokens`).
    pub fn state_matrix_elems(&self) -> usize {
        self.m0.iter().map(|m| m.len()).sum()
    }

    /// Current buffered chunk occupancy (`0 <= len < W`).
    pub fn buffered_steps(&self) -> usize {
        self.k_buf.first().map_or(0, Vec::len)
    }

    /// Run `t` sequential tokens through the authenticated 3PC `ChunkBuf` GDN recurrence core:
    /// - `q_tilde_pair`: `t * nk * hd` pair-held unit-norm queries (`sqrt(hd) * q_t`) at `2^{CHUNKBUF_F_K = 16}`.
    /// - `k_pair`: `t * nk * hd` pair-held unit-norm keys at `2^{CHUNKBUF_F_K = 16}`.
    /// - `v22`: `t * nv * hd` values at `2^{CHUNKBUF_F_D = 22}`.
    /// - `alpha20`: `t * nv` per-head decay scalars `exp(g_t)` at `2^{CHUNKBUF_F_A = 20}` (zero reciprocals!).
    /// - `beta20`: `t * nv` per-head write strengths `sigmoid(b_t)` at `2^{CHUNKBUF_F_A = 20}`.
    ///
    /// Returns `t * nv * hd` authenticated unit-norm readouts `o_tilde_t` at `2^{CHUNKBUF_F_D = 22}`.
    ///
    /// Every step runs its mutually independent products in one round each (on `ZmExt2`: 12 online rounds with a
    /// nonzero `M_0` and buffered steps, 8 at a chunk start), and the chunk flush rides on the step's last product,
    /// truncation and hand-over, adding four rounds:
    /// 1. `Gamma` decay products `g_prev * alpha_r` (`tau > 0`).
    /// 2. `[k_r; q_tilde_r] * M_0` against the frozen `MaskedOperand` (`M_0 != 0`).
    /// 3. `K * [k_r, q_tilde_r]` for the chunk's keys `K = [k_0 .. k_tau]`, one product for both columns.
    /// 4. One segmented truncation of 1-3 (each at its own `(vb, s)`).
    /// 5. One product round: `Gamma_tau [u; o]_base`, `gamma_{tau,s} (k_s . k_r)`, `gamma_{tau,s} (k_s . q_r)` and
    ///    `beta_r (k_r . q_r)` (the readout weight of this step's own write).
    /// 6. Truncation of the scalar weights, hand-over of `[c; c_q]` to `D0`'s evaluators, and one product
    ///    `[c; c_q] * D` giving the buffered parts of `u_r` and `o_r` together (`tau > 0`).
    /// 7. `u_r`, then `[d_r; w_r] = (v_r - u_r) * [beta_r; beta_r (k_r . q_r)]`, so `o_r` never waits for `d_r`.
    /// 8. One truncation of `d_r` and `o_r`, and the hand-over of `d_r` to the buffer.
    pub fn step_core(
        &mut self,
        p: &mut Party,
        q_tilde_pair: &Aw<R>,
        k_pair: &Aw<R>,
        v22: &Aw<R>,
        alpha20: &Aw<R>,
        beta20: &Aw<R>,
        t: usize,
    ) -> Aw<R>
    where
        R: BlockRing,
    {
        let (nk, nv, hd) = (self.nk, self.nv, self.hd);
        let key_dim = nk * hd;
        let val_dim = nv * hd;
        let hh = hd * hd;
        let w = self.cfg.chunk_size;
        assert_eq!(q_tilde_pair.len(), t * key_dim);
        assert_eq!(k_pair.len(), t * key_dim);
        assert_eq!(v22.len(), t * val_dim);
        assert_eq!(alpha20.len(), t * nv);
        assert_eq!(beta20.len(), t * nv);

        let use_masked_m0 = R::IS_TWO_PLANE || p.dealer_free;
        let mut core_all = Aw::<R>::with_capacity(t * val_dim);

        for r in 0..t {
            let tau = self.k_buf[0].len();
            let tn = tau + 1;
            let flush = tn == w;
            let m0 = self.m0_nonzero;
            let alpha_r = alpha20.range(r * nv..(r + 1) * nv); // nv at 2^20
            let beta_r = beta20.range(r * nv..(r + 1) * nv); // nv at 2^20
            let v_r = v22.range(r * val_dim..(r + 1) * val_dim); // nv * hd at 2^22
            let head = |x: &Aw<R>, kh: usize| x.range(r * key_dim + kh * hd..r * key_dim + (kh + 1) * hd);
            let q_nk: Vec<Aw<R>> = (0..nk).map(|kh| head(q_tilde_pair, kh)).collect();
            let k_nk: Vec<Aw<R>> = (0..nk).map(|kh| head(k_pair, kh)).collect();
            for kh in 0..nk {
                self.k_buf[kh].push(k_nk[kh].clone());
            }

            // 1. Decay products `Gamma_{tau-1} alpha_r` and `gamma_{tau-1,s} alpha_r` (2^40) — zero reciprocals!
            let g_prod = (tau > 0).then(|| {
                let g_prev = Aw::concat(std::iter::once(self.gamma_base.as_ref().expect("gamma_base set for tau > 0")).chain(&self.gamma_buf));
                let g_map: Vec<u32> = (0..tau * nv).map(|i| (i % nv) as u32).collect();
                mul_map(p, &g_prev, &alpha_r, &g_map)
            });

            // 2. Base projection `[k_r; q_tilde_r] * M_0` (2^40) against the frozen `M_0`, rows `u` then `o` per head.
            let base = m0.then(|| {
                let kq_vh: Vec<Aw<R>> = (0..nv).map(|h| Aw::concat([&k_nk[h % nk], &q_nk[h % nk]])).collect();
                let mk_mq_h = if use_masked_m0 {
                    debug_assert_eq!(self.m0_masked.len(), nv);
                    let m0_refs: Vec<&MaskedOperand<R>> = self.m0_masked.iter().collect();
                    tally::<R>(p, "matmul_masked", nv * 2 * hd, mm_masked_words(nv, 2, hd, hd));
                    p.matmul_masked_a(D0, &kq_vh, &m0_refs, 2, hd, hd, false)
                } else {
                    tally::<R>(p, "matmul", nv * 2 * hd, mm_words(nv, 2, hd, hd, false));
                    p.matmul_pair_r(D0, &kq_vh, &self.m0, 2, hd, hd, false)
                };
                let mut both = Aw::<R>::with_capacity(2 * val_dim);
                for row in 0..2 {
                    for mh in &mk_mq_h {
                        both.extend_range(mh, row * hd..(row + 1) * hd);
                    }
                }
                both
            });

            // 3. `K [k_r, q_tilde_r]` (2^32) for the chunk's keys `K = [k_0 .. k_tau]`: column 0 holds `k_s . k_r`,
            //    column 1 holds `k_s . q_tilde_r`.
            let k_mat_nk: Vec<Aw<R>> = (0..nk).map(|kh| Aw::concat(&self.k_buf[kh])).collect();
            let kq_cols: Vec<Aw<R>> = (0..nk)
                .map(|kh| {
                    let mut y = Aw::<R>::with_capacity(2 * hd);
                    for i in 0..hd {
                        y.extend_range(&k_nk[kh], i..i + 1);
                        y.extend_range(&q_nk[kh], i..i + 1);
                    }
                    y
                })
                .collect();
            tally::<R>(p, "matmul", nk * tn * 2, mm_words(nk, tn, hd, 2, false));
            let kkq_h = p.matmul_pair_r(D0, &k_mat_nk, &kq_cols, tn, hd, 2, false);
            let mut kkq = Aw::<R>::with_capacity(nk * (tau + tn));
            for col in 0..2 {
                let rows = if col == 0 { tau } else { tn };
                for x in &kkq_h {
                    for s in 0..rows {
                        kkq.extend_range(x, 2 * s + col..2 * s + col + 1);
                    }
                }
            }

            // 4. One segmented truncation of 1-3.
            let mut tb = TruncBatch::with_capacity(tau * nv + 2 * val_dim + kkq.len());
            let g_at = g_prod.as_ref().map(|g| tb.push(g, 42, CHUNKBUF_F_A)); // 2^20
            let base_at = base.as_ref().map(|b| tb.push(b, 47, CHUNKBUF_M0_K_SHIFT)); // 2^22
            let kkq_at = tb.push(&kkq, 34, CHUNKBUF_KK_SHIFT); // 2^20: nk * tau `kk`, then nk * tn `kq`
            let t1 = tb.run(p, None);
            match g_at {
                None => self.gamma_base = Some(alpha_r),
                Some(at) => {
                    self.gamma_base = Some(t1.range(at.start..at.start + nv));
                    for s in 0..tau - 1 {
                        self.gamma_buf[s] = t1.range(at.start + (s + 1) * nv..at.start + (s + 2) * nv);
                    }
                    self.gamma_buf.push(alpha_r);
                }
            }
            let gamma_base = self.gamma_base.clone().unwrap();

            // 5. One product round over everything that only needs step 4.
            let mut mb = MulBatch::<R>::new();
            let gb_y = m0.then(|| mb.rhs(&gamma_base));
            // `k_s . k_r` of key head `kh` at `kk_y + kh * tau + s`, `k_s . q_r` at `kq_y + kh * tn + s`.
            let kk_y = mb.rhs(&t1.range(kkq_at));
            let kq_y = kk_y + (nk * tau) as u32;
            let uo_at = base_at.map(|at| mb.lhs(&t1.range(at), |i| gb_y.unwrap() + ((i % val_dim) / hd) as u32)); // 2^42
            let g_flat = (tau > 0).then(|| {
                let mut g = Aw::<R>::with_capacity(nv * tau);
                for h in 0..nv {
                    for s in 0..tau {
                        g.extend_range(&self.gamma_buf[s], h..h + 1);
                    }
                }
                g
            });
            let cc_at = g_flat.as_ref().map(|g| {
                let c = mb.lhs(g, |i| kk_y + (((i / tau) % nk) * tau + i % tau) as u32);
                let cq = mb.lhs(g, |i| kq_y + (((i / tau) % nk) * tn + i % tau) as u32);
                c.start..cq.end
            });
            let w_at = mb.lhs(&beta_r, |h| kq_y + ((h % nk) * tn + tau) as u32);
            let t5 = mb.run(p);

            // 6. Truncate `[c; c_q; w]` (2^20) under `D0`; at a chunk start `u_r` is already complete and joins it.
            let mut tb = TruncBatch::with_capacity(2 * nv * tau + nv + val_dim);
            let cc_t = cc_at.as_ref().map(|at| tb.push(&t5.range(at.clone()), 42, CHUNKBUF_F_A));
            let w_t = tb.push(&t5.range(w_at), 42, CHUNKBUF_F_A);
            let u_t = match (&uo_at, tau) {
                (Some(at), 0) => Some(tb.push(&t5.range(at.start..at.start + val_dim), 47, CHUNKBUF_F_A)), // 2^22
                _ => None,
            };
            let t6 = tb.run(p, Some(D0));
            let o_base = uo_at.clone().map(|at| t5.range(at.start + val_dim..at.end));
            let (u_r, o_acc) = match cc_t {
                Some(at) => {
                    // Hand `[c; c_q]` to `D0`'s evaluators and take both buffered sums against `D = [d_0 .. d_{tau-1}]`.
                    let cc_pair = R::pair_held_w(p, &t6.range(at), D0);
                    let x_vh: Vec<Aw<R>> = (0..nv)
                        .map(|h| {
                            let mut x = Aw::<R>::with_capacity(2 * tau);
                            x.extend_range(&cc_pair, h * tau..(h + 1) * tau);
                            x.extend_range(&cc_pair, (nv + h) * tau..(nv + h + 1) * tau);
                            x
                        })
                        .collect();
                    let d_mat_vh: Vec<Aw<R>> = (0..nv).map(|h| Aw::concat(&self.d_buf[h])).collect();
                    tally::<R>(p, "matmul", nv * 2 * hd, mm_words(nv, 2, tau, hd, false));
                    let delta_h = p.matmul_pair_r(D0, &x_vh, &d_mat_vh, 2, tau, hd, false); // 2^42
                    let mut delta_u = Aw::<R>::with_capacity(val_dim);
                    let mut delta_o = Aw::<R>::with_capacity(val_dim);
                    for dh in &delta_h {
                        delta_u.extend_range(dh, 0..hd);
                        delta_o.extend_range(dh, hd..2 * hd);
                    }
                    let (u_acc, o_acc) = match uo_at {
                        Some(at) => (t5.range(at.start..at.start + val_dim).add(&delta_u), o_base.unwrap().add(&delta_o)),
                        None => (delta_u, delta_o),
                    };
                    (Some(tv(p, &u_acc, 47, CHUNKBUF_F_A)), o_acc) // 2^22
                }
                None => (u_t.map(|at| t6.range(at)), o_base.unwrap_or_else(|| Aw::zeros(val_dim))),
            };
            let w20 = t6.range(w_t);

            // 7. `[d_r; w_r (v_r - u_r)] = (v_r - u_r) * [beta_r; w]` (2^42), with the flush's decay products riding along.
            let diff = match &u_r {
                Some(u) => v_r.sub(u),
                None => v_r,
            };
            let mut mb = MulBatch::<R>::new();
            let beta_y = mb.rhs(&beta_r);
            let w_y = mb.rhs(&w20);
            let d_at = mb.lhs(&diff, |i| beta_y + (i / hd) as u32);
            let ol_at = mb.lhs(&diff, |i| w_y + (i / hd) as u32);
            let ef = self.cfg.decayed_ef && m0;
            let (mut d_old_at, mut m0_at, mut r_at) = (None, None, None);
            if flush {
                if w > 1 {
                    let g_y = mb.rhs(&Aw::concat(&self.gamma_buf[..w - 1]));
                    let per = (w - 1) * hd;
                    d_old_at = Some(mb.lhs_parts((0..nv).flat_map(|h| &self.d_buf[h][..w - 1]), |i| g_y + ((i % per) / hd * nv + i / per) as u32));
                }
                if m0 {
                    let gf_y = mb.rhs(&gamma_base);
                    m0_at = Some(mb.lhs_parts(&self.m0, |i| gf_y + (i / hh) as u32)); // 2^(24 + 20) = 2^44
                    if ef {
                        r_at = Some(mb.lhs_parts(&self.r_ef, |i| gf_y + (i / hh) as u32)); // |R_prev| < 2^20 -> < 2^40
                    }
                }
            }
            let t7 = mb.run(p);

            // 8. One truncation of `d_r`, `o_r` (and the flush's decayed writes and remainder), one hand-over to `D0`.
            let mut tb = TruncBatch::with_capacity(t7.len());
            let d_t = tb.push(&t7.range(d_at), 47, CHUNKBUF_F_A); // 2^22
            let o_t = tb.push(&o_acc.add(&t7.range(ol_at)), 47, CHUNKBUF_F_A); // 2^22
            let d_old_t = d_old_at.map(|at| tb.push(&t7.range(at), 47, CHUNKBUF_F_A)); // 2^22
            let r_t = r_at.clone().map(|at| tb.push(&t7.range(at), 42, CHUNKBUF_F_A)); // 2^(F_S + F_A) remainder scale
            let t8 = tb.run(p, Some(D0));
            let mut to_pair = Aw::<R>::with_capacity(val_dim + d_old_t.as_ref().map_or(0, |a| a.len()));
            to_pair.extend_range(&t8, d_t);
            if let Some(at) = &d_old_t {
                to_pair.extend_range(&t8, at.clone());
            }
            let pairs = R::pair_held_w(p, &to_pair, D0);
            for h in 0..nv {
                self.d_buf[h].push(pairs.range(h * hd..(h + 1) * hd));
            }
            core_all.extend_range(&t8, o_t);
            self.tokens += 1;

            // 9. Oblivious Chunk Flush on exact public cadence `W`.
            if flush {
                let d_tilde_vh: Vec<Aw<R>> = (0..nv)
                    .map(|h| {
                        let mut mat = Aw::<R>::with_capacity(w * hd);
                        if w > 1 {
                            let per = (w - 1) * hd;
                            mat.extend_range(&pairs, val_dim + h * per..val_dim + (h + 1) * per);
                        }
                        mat.extend(&self.d_buf[h][w - 1]);
                        mat
                    })
                    .collect();
                let kt_nk: Vec<Aw<R>> = (0..nk).map(|kh| transpose(&k_mat_nk[kh], w, hd)).collect();
                let kt_vh: Vec<Aw<R>> = (0..nv).map(|h| kt_nk[h % nk].clone()).collect();
                tally::<R>(p, "matmul", nv * hh, mm_words(nv, hd, w, hd, false));
                let upd_h = p.matmul_pair_r(D0, &kt_vh, &d_tilde_vh, hd, w, hd, false); // 2^38
                let lshift = R::from_i128(1i128 << CHUNKBUF_FLUSH_LSHIFT);
                let mut m_raw = Aw::<R>::with_capacity(nv * hh);
                for u in &upd_h {
                    m_raw.extend(&u.scale(lshift)); // free local << 6 -> 2^44
                }
                if let Some(at) = m0_at {
                    m_raw = m_raw.add(&t7.range(at));
                }
                if let Some(at) = r_t {
                    m_raw = m_raw.add(&t8.range(at));
                }

                let m_next = tvd(p, &m_raw, 49, CHUNKBUF_F_A, Some(D0)); // 2^24
                if self.cfg.decayed_ef {
                    let scale_a = R::from_i128(1i128 << CHUNKBUF_F_A);
                    let r_next = m_raw.sub(&m_next.scale(scale_a)); // local remainder: 0 bytes!
                    for h in 0..nv {
                        self.r_ef[h] = r_next.range(h * hh..(h + 1) * hh);
                    }
                }
                let m_next_pair = R::pair_held_w(p, &m_next, D0);
                for h in 0..nv {
                    self.m0[h] = m_next_pair.range(h * hh..(h + 1) * hh);
                }
                self.m0_nonzero = true;
                self.flushes += 1;

                // Pre-mask frozen `M_0` ONCE for the next `W` steps via `MaskedOperand`!
                if use_masked_m0 {
                    tally::<R>(p, "mask_m0", nv * hh, 2 * nv * hh);
                    self.m0_masked = (0..nv).map(|_| MaskedOperand::new(hd)).collect();
                    p.mask_append_a(D0, &self.m0, &mut self.m0_masked);
                }

                for kh in 0..nk {
                    self.k_buf[kh].clear();
                }
                for h in 0..nv {
                    self.d_buf[h].clear();
                }
                self.gamma_buf.clear();
                self.gamma_base = None;
            }
        }

        core_all
    }
}

impl<R: AuthRing> Default for GdnChunkBufState<R> {
    fn default() -> Self {
        Self::new()
    }
}

/// One GDN layer's mixer using **Chunk-Buffered Reciprocal-Free Lazy Flush** ([`GdnChunkBufState`]),
/// routing every projection through `backend`. Returns `h1 = x0 + attn(x0)` at `2^24`.
pub fn gdn_mixer_chunkbuf_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    x0: &Aw<R>,
    state: &mut GdnChunkBufState<R>,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    let cfg = &pr.cfg;
    let (d_model, nk, nv, hd, qkv_dim, conv_k) = (
        cfg.hidden_size,
        cfg.linear_num_key_heads,
        cfg.linear_num_value_heads,
        cfg.linear_head_dim,
        cfg.qkv_dim(),
        cfg.linear_conv_kernel_dim,
    );
    let key_dim = cfg.key_dim();
    assert_eq!(state.nk, nk);
    assert_eq!(state.nv, nv);
    assert_eq!(state.hd, hd);
    let t = x0.len() / d_model;
    assert!(t >= 1 && x0.len() == t * d_model);

    // Causal depthwise conv over `[qkv_tail, new_qkv]`.
    let tail_rows = state.qkv_tail.len() / qkv_dim;
    let tail = state.qkv_tail.clone();
    let anc_c = Ancestry::new(&crate::layer::chain(tail_rows + t)).expect("chain");
    let conv = |qkv: &Aw<R>| {
        let mut all = tail.clone();
        all.extend(qkv);
        let c = all.lin(
            |v| conv1d_cfg::<Fp61>(v, tail_rows + t, &plan.conv, &anc_c, qkv_dim, conv_k),
            |v| conv1d_cfg::<Fm61>(v, tail_rows + t, &plan.conv, &anc_c, qkv_dim, conv_k),
        );
        c.range(tail_rows * qkv_dim..c.len())
    };
    // Unit-norm `q_tilde` and `k` directly at `2^{CHUNKBUF_F_K = 16}`.
    let GdnFront { qkv, z, qkn, v, beta, g } = gdn_front_with_backend(p, plan, pr, x0, t, &conv, true, trace, backend);

    // ---- per-token decay factors `alpha_r = exp(g_r)` and `beta_r` at `2^{CHUNKBUF_F_A = 20}` ----
    p.stage("decay_exp");
    let dec24 = decay_r(p, plan, &g); // t * nv at 2^24
    let mut ab24 = dec24;
    ab24.extend(&beta);
    let ab20 = tv(p, &ab24, 24 + 2, 24 - CHUNKBUF_F_A); // 2^20
    let (alpha20, beta20) = (ab20.range(0..t * nv), ab20.range(t * nv..2 * t * nv));

    // ---- ChunkBuf reciprocal-free lazy-flush GDN core ----
    p.stage("gdn_chunkbuf");
    tally::<R>(p, "to_pair", qkn.len(), 2 * qkn.len());
    let qkp = p.to_pair_r(&qkn, D0);
    let q_idx: Vec<usize> = (0..t).flat_map(|r| r * 2 * key_dim..r * 2 * key_dim + key_dim).collect();
    let k_idx: Vec<usize> = (0..t).flat_map(|r| r * 2 * key_dim + key_dim..(r + 1) * 2 * key_dim).collect();
    let q_tilde_pair = qkp.gather(&q_idx);
    let k_pair = qkp.gather(&k_idx);
    // Lift `v` from `2^16` to `2^{CHUNKBUF_F_D = 22}` locally (`<< 6`, 0 bytes).
    let v22 = v.scale(R::from_i128(1i128 << (CHUNKBUF_F_D - 16)));

    let core_all = state.step_core(p, &q_tilde_pair, &k_pair, &v22, &alpha20, &beta20, t);
    trc(p, trace, "core_tilde", CHUNKBUF_F_D, &core_all);

    // Keep strictly at most `conv_k - 1` trailing pre-conv rows (constant size).
    let mut tl = tail;
    tl.extend(&qkv);
    let keep = (tail_rows + t).min(conv_k.saturating_sub(1));
    state.qkv_tail = tl.range((tail_rows + t - keep) * qkv_dim..tl.len());

    gdn_back_with_backend(p, plan, pr, &core_all, &z, x0, t, true, trace, backend)
}

/// Default local-matmul wrapper around [`gdn_mixer_chunkbuf_with_backend`].
pub fn gdn_mixer_chunkbuf_r<R: BlockRing>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    x0: &Aw<R>,
    state: &mut GdnChunkBufState<R>,
    trace: bool,
) -> Aw<R> {
    gdn_mixer_chunkbuf_with_backend(p, plan, pr, x0, state, trace, &mut LocalShareMatmul)
}

/// Unified GDN carried state: **Chunk-Buffered Reciprocal-Free Lazy Flush** ([`GdnChunkBufState`], `W = 32` default!)
/// or history-backed [`GdnPast`] (for short-context comparison / tree verification).
pub enum GdnState<R: AuthRing> {
    ChunkBuf(GdnChunkBufState<R>),
    Past(GdnPast<R>),
}

impl<R: AuthRing> GdnState<R> {
    pub fn chunkbuf(cfg: &BonsaiConfig) -> Self {
        Self::ChunkBuf(GdnChunkBufState::for_config(cfg))
    }

    pub fn chunkbuf_with(cfg: &BonsaiConfig, cb_cfg: ChunkBufConfig) -> Self {
        Self::ChunkBuf(GdnChunkBufState::for_config_with(cfg, cb_cfg))
    }

    pub fn recurrent(cfg: &BonsaiConfig) -> Self {
        Self::chunkbuf(cfg)
    }

    pub fn past(cfg: &BonsaiConfig) -> Self {
        Self::Past(GdnPast::for_config(cfg))
    }
}

/// The secret state one GDN layer carries in history-backed chunk mode (`O(n NV HD)`).
/// Prefer [`GdnRecurrentState`] for constant-size `NV x 128 x 128` decode!
pub struct GdnPast<R: AuthRing> {
    pub n: usize,
    /// Per key head: `n x HD` at `2^24`, pair-held.
    pub k: Vec<Aw<R>>,
    /// Per value head: `n x HD` at `2^22`, pair-held.
    pub delta: Vec<Aw<R>>,
    /// `n x NV` cumulative gate sums `c_s` at `2^20`.
    pub cum: Aw<R>,
    /// The last `min(n, CONV_K - 1)` tokens' pre-conv `qkv` rows (`QKV` each), oldest first.
    pub qkv_tail: Aw<R>,
}

impl<R: AuthRing> GdnPast<R> {
    pub fn for_config(cfg: &BonsaiConfig) -> Self {
        Self {
            n: 0,
            k: vec![Aw::default(); cfg.linear_num_key_heads],
            delta: vec![Aw::default(); cfg.linear_num_value_heads],
            cum: Aw::default(),
            qkv_tail: Aw::default(),
        }
    }

    pub fn new() -> Self {
        Self::for_config(&BonsaiConfig::bonsai_27b())
    }
}

impl<R: AuthRing> Default for GdnPast<R> {
    fn default() -> Self {
        Self::new()
    }
}

/// Rows `r` of an `rows x w` matrix stored row-major, transposed to `w x rows`.
fn transpose<R: AuthRing>(x: &Aw<R>, rows: usize, w: usize) -> Aw<R> {
    x.gather(&(0..w * rows).map(|i| (i % rows) * w + i / rows).collect::<Vec<_>>())
}

/// History-backed GDN mixer routed through `backend` (retained for short-context comparison / tree verification).
pub fn gdn_mixer_with_backend<R: BlockRing, B: ProjectionBackend<R> + ?Sized>(
    p: &mut Party,
    plan: &Plan,
    pr: &PlanR,
    x0: &Aw<R>,
    past: &mut GdnPast<R>,
    trace: bool,
    backend: &mut B,
) -> Aw<R> {
    let cfg = &pr.cfg;
    let (d_model, nk, nv, hd, qkv_dim, conv_k) = (
        cfg.hidden_size,
        cfg.linear_num_key_heads,
        cfg.linear_num_value_heads,
        cfg.linear_head_dim,
        cfg.qkv_dim(),
        cfg.linear_conv_kernel_dim,
    );
    let (key_dim, val_dim) = (cfg.key_dim(), cfg.val_dim());
    let t = x0.len() / d_model;
    assert!(t >= 1 && x0.len() == t * d_model);
    let pn = past.n;
    let tn = pn + t;
    let tail_rows = past.qkv_tail.len() / qkv_dim;
    let tail = past.qkv_tail.clone();
    let anc_c = Ancestry::new(&crate::layer::chain(tail_rows + t)).expect("a chain is a forest");
    let conv = |qkv: &Aw<R>| {
        let mut all = tail.clone();
        all.extend(qkv);
        let c = all.lin(
            |v| conv1d_cfg::<Fp61>(v, tail_rows + t, &plan.conv, &anc_c, qkv_dim, conv_k),
            |v| conv1d_cfg::<Fm61>(v, tail_rows + t, &plan.conv, &anc_c, qkv_dim, conv_k),
        );
        c.range(tail_rows * qkv_dim..c.len())
    };
    let GdnFront { qkv, z, qkn, v, beta, g } = gdn_front_with_backend(p, plan, pr, x0, t, &conv, false, trace, backend);

    // ---- decay over (new token, earlier token) pairs ----
    p.stage("decay_exp");
    let last: Vec<usize> = if pn > 0 { ((pn - 1) * nv..pn * nv).collect() } else { Vec::new() };
    let c_prev = if pn > 0 { past.cum.gather(&last) } else { Aw::zeros(nv) };
    let mut cum_new = Aw::<R>::zeros(t * nv);
    for r in 0..t {
        for h in 0..nv {
            let (pv, pm) = if r == 0 { (c_prev.v[h], c_prev.m[h]) } else { (cum_new.v[(r - 1) * nv + h], cum_new.m[(r - 1) * nv + h]) };
            cum_new.v[r * nv + h] = R::add(pv, g.v[r * nv + h]);
            cum_new.m[r * nv + h] = R::mac_add(pm, g.m[r * nv + h]);
        }
    }
    let mut c_all = past.cum.clone();
    c_all.extend(&cum_new);
    let pairs: Vec<(usize, usize)> = (0..t).flat_map(|r| (0..pn + r).map(move |s| (r, s))).collect();
    let np = pairs.len();
    let mut dlt = Aw::<R>::zeros(nv * np);
    for h in 0..nv {
        for (k, &(r, s)) in pairs.iter().enumerate() {
            let (ti, si) = ((pn + r) * nv + h, s * nv + h);
            dlt.v[h * np + k] = R::sub(c_all.v[ti], c_all.v[si]);
            dlt.m[h * np + k] = R::mac_sub(c_all.m[ti], c_all.m[si]);
        }
    }
    let gam = if np > 0 { decay_r(p, plan, &dlt) } else { Aw::zeros(0) };

    // ---- Gram and query rows against every key ----
    p.stage("gdn_gram");
    tally::<R>(p, "to_pair", qkn.len(), 2 * qkn.len());
    let qkp = p.to_pair_r(&qkn, D0);
    let heads = |off: usize| -> Vec<Aw<R>> {
        (0..nk).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * key_dim + off + h * hd..r * 2 * key_dim + off + (h + 1) * hd).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(key_dim));
    let k_all: Vec<Aw<R>> = (0..nk)
        .map(|h| {
            let mut a = past.k[h].clone();
            a.extend(&kh[h]);
            a
        })
        .collect();
    let kt_all: Vec<Aw<R>> = k_all.iter().map(|m| transpose(m, tn, hd)).collect();
    let mut lhs = kh.clone();
    lhs.extend(qh.iter().cloned());
    let mut rhs = kt_all.clone();
    rhs.extend(kt_all.iter().cloned());
    tally::<R>(p, "matmul", 2 * nk * t * tn, mm_words(2 * nk, t, hd, tn, false));
    let mm = p.matmul_pair_r(D0, &lhs, &rhs, t, hd, tn, false);
    let mut flat = Aw::<R>::default();
    for x in &mm {
        flat.extend(x);
    }
    let flat = tvd(p, &flat, 49, 24, Some(D0)); // 2^24
    let ntt = nk * t * tn;
    let (kk24, qk24) = (flat.range(0..ntt), flat.range(ntt..2 * ntt));

    // ---- L, P rows ----
    p.stage("gdn_mix");
    let npairs = gam.len();
    let mut gidx = Vec::with_capacity(npairs);
    let mut bmap: Vec<u32> = Vec::with_capacity(npairs);
    for h in 0..nv {
        let kh_ = h % nk;
        for &(r, s) in &pairs {
            gidx.push(kh_ * t * tn + r * tn + s);
            bmap.push((r * nv + h) as u32);
        }
    }
    let vmap: Vec<u32> = (0..t * val_dim).map(|i| ((i / val_dim) * nv + (i % val_dim) / hd) as u32).collect();
    let (lb, pq, bv) = if npairs > 0 {
        let mut gk = kk24.gather(&gidx);
        gk.extend(&qk24.gather(&gidx));
        let mut gg = gam.clone();
        gg.extend(&gam);
        let prod = mul(p, &gg, &gk); // 2^48
        let (pk, pq) = (prod.range(0..npairs), prod.range(npairs..2 * npairs));
        let pk = tv(p, &pk, 49, 24);
        if R::BYTES == 16 {
            let mut mb = MulBatch::<R>::new();
            let beta_y = mb.rhs(&beta);
            let lb_at = mb.lhs(&pk, |i| beta_y + bmap[i]);
            let bv_at = mb.lhs(&v, |i| beta_y + vmap[i]);
            let mb_out = mb.run(p);
            let mut tb = TruncBatch::with_capacity(mb_out.len() + pq.len());
            let lb_t = tb.push(&mb_out.range(lb_at), 49, 24);
            let pq_t = tb.push(&pq, 49, 20);
            let bv_t = tb.push(&mb_out.range(bv_at), 46, 18);
            let tr = tb.run(p, Some(D0));
            (tr.range(lb_t), tr.range(pq_t), tr.range(bv_t))
        } else {
            let lb = mul_map(p, &pk, &beta, &bmap); // 2^48
            let lb = tvd(p, &lb, 49, 24, Some(D0));
            let pq = tvd(p, &pq, 49, 20, Some(D0));
            let bv = mul_map(p, &v, &beta, &vmap); // 2^40
            let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
            (lb, pq, bv)
        }
    } else {
        let bv = mul_map(p, &v, &beta, &vmap); // 2^40
        let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
        (Aw::zeros(0), Aw::zeros(0), bv)
    };
    let diag_idx: Vec<usize> = (0..nk).flat_map(|kh_| (0..t).map(move |r| kh_ * t * tn + r * tn + pn + r)).collect();
    let mut cat = lb.clone();
    for x in [&pq, &bv, &qk24.gather(&diag_idx)] {
        cat.extend(x);
    }
    tally::<R>(p, "to_pair", cat.len(), if R::BYTES == 16 { 2 * cat.len() } else { 0 });
    let cat = R::pair_held_w(p, &cat, D0);
    let (o1, o2, o3) = (lb.len(), lb.len() + pq.len(), lb.len() + pq.len() + bv.len());
    let (lb, pq, bv, qkd) = (cat.range(0..o1), cat.range(o1..o2), cat.range(o2..o3), cat.range(o3..cat.len()));
    let sixteen = R::from_i128(1 << 4);
    let mut lnn = vec![Aw::<R>::zeros(t * t); nv];
    let mut pnn = vec![Aw::<R>::zeros(t * t); nv];
    let mut lnp = vec![Aw::<R>::zeros(t * pn); nv];
    let mut pnp = vec![Aw::<R>::zeros(t * pn); nv];
    let mut bvh = vec![Aw::<R>::zeros(t * hd); nv];
    for h in 0..nv {
        let kh_ = h % nk;
        for (k, &(r, s)) in pairs.iter().enumerate() {
            let pi = h * np + k;
            if s >= pn {
                let c = r * t + (s - pn);
                (lnn[h].v[c], lnn[h].m[c]) = (lb.v[pi], lb.m[pi]);
                (pnn[h].v[c], pnn[h].m[c]) = (pq.v[pi], pq.m[pi]);
            } else {
                let c = r * pn + s;
                (lnp[h].v[c], lnp[h].m[c]) = (lb.v[pi], lb.m[pi]);
                (pnp[h].v[c], pnp[h].m[c]) = (pq.v[pi], pq.m[pi]);
            }
        }
        for r in 0..t {
            let di = kh_ * t + r;
            (pnn[h].v[r * t + r], pnn[h].m[r * t + r]) = (R::mul(qkd.v[di], sixteen), R::mac_scale(sixteen, qkd.m[di]));
            for j in 0..hd {
                let bi = r * val_dim + h * hd + j;
                (bvh[h].v[r * hd + j], bvh[h].m[r * hd + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    let ypast = if pn > 0 {
        p.stage("gdn_carry");
        let mut l2 = lnp.clone();
        l2.extend(pnp.iter().cloned());
        let mut d2 = past.delta.clone();
        d2.extend(past.delta.iter().cloned());
        tally::<R>(p, "matmul", 2 * nv * t * hd, mm_words(2 * nv, t, pn, hd, false));
        let xy = p.matmul_pair_r(D0, &l2, &d2, t, pn, hd, false);
        let mut xs = Aw::<R>::default();
        let mut ys = Aw::<R>::default();
        for (h, m) in xy.iter().enumerate() {
            if h < nv { xs.extend(m) } else { ys.extend(m) }
        }
        let xs = tvd(p, &xs, 24 + 22 + 6, 24, Some(D0));
        let ys = tvd(p, &ys, 28 + 22 + 3, 28, Some(D0));
        let mut bcat = Aw::<R>::default();
        for x in &bvh {
            bcat.extend(x);
        }
        let bcat = R::pair_held_w(p, &bcat.sub(&xs), D0);
        tally::<R>(p, "to_pair", bcat.len(), if R::BYTES == 16 { 2 * bcat.len() } else { 0 });
        for (h, b) in bvh.iter_mut().enumerate() {
            *b = bcat.range(h * t * hd..(h + 1) * t * hd);
        }
        Some(ys)
    } else {
        None
    };
    p.stage("gdn_forward_sub");
    tally::<R>(p, "forward_sub", nv * t * hd, fs_words_cfg(t, nv, hd));
    let (core_h, deltas) = p.gdn_forward_sub_deltas_r(D0, &lnn, &pnn, &bvh, t, hd, 24, 28, 22, 22, 6, 3);
    let mut core_cat = Aw::<R>::default();
    for c in &core_h {
        core_cat.extend(c);
    }
    if let Some(ys) = ypast {
        core_cat = core_cat.add(&ys);
    }
    let core_h: Vec<Aw<R>> = (0..nv).map(|h| core_cat.range(h * t * hd..(h + 1) * t * hd)).collect();
    let core = heads_to_rows_cfg(&core_h, t, nv, hd);
    trc(p, trace, "core", 22, &core);

    let mut dcat = Aw::<R>::default();
    for d in &deltas {
        dcat.extend(d);
    }
    tally::<R>(p, "to_pair", dcat.len(), if R::BYTES == 16 { 2 * dcat.len() } else { 0 });
    let dcat = R::pair_held_w(p, &dcat, D0);
    for h in 0..nv {
        let rows: Vec<usize> = (0..t).flat_map(|r| (r * nv * hd + h * hd)..(r * nv * hd + (h + 1) * hd)).collect();
        past.delta[h].extend(&dcat.gather(&rows));
    }
    for h in 0..nk {
        past.k[h].extend(&kh[h]);
    }
    past.cum = c_all;
    let mut tl = tail;
    tl.extend(&qkv);
    let keep = (tail_rows + t).min(conv_k.saturating_sub(1));
    past.qkv_tail = tl.range((tail_rows + t - keep) * qkv_dim..tl.len());
    past.n = tn;
    gdn_back_with_backend(p, plan, pr, &core, &z, x0, t, false, trace, backend)
}

/// Default local-matmul wrapper around [`gdn_mixer_with_backend`].
pub fn gdn_mixer_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, past: &mut GdnPast<R>, trace: bool) -> Aw<R> {
    gdn_mixer_with_backend(p, plan, pr, x0, past, trace, &mut LocalShareMatmul)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_3pc_core::net::Stream;

    #[test]
    fn plane_gemm_at_fp61_is_intproj_gemm() {
        let (n, k, t) = (37, 2 * HADAMARD_BLOCK, 3);
        let mut s = Stream::new(&[5u8; 32], "test/gemm", 0);
        let qint: Vec<i128> = (0..n * k / crate::hadamard::GROUP).map(|_| s.below(1 << 17) as i128 - (1 << 16)).collect();
        let proj = IntProj { codes: (0..n * k).map(|_| s.below(3) as i8 - 1).collect(), q: qint.iter().map(|&v| fp_from_i128(v)).collect(), signs: vec![1; k], n, k };
        let x = s.fps(t * k);
        assert_eq!(linear::gemm::<Fp61>(&Codes::I8(proj.codes.clone()), &qint, n, k, &x, t), proj.gemm(&x, t));
        assert_eq!(linear::gemm::<Fp61>(&Codes::pack(&proj.codes), &qint, n, k, &x, t), proj.gemm(&x, t));
        let signs: Vec<i8> = (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect();
        assert_eq!(linear::rotate::<Fp61>(&x, t, &signs, HADAMARD_BLOCK), crate::layer::rotate(&x, t, &signs));
    }
}
