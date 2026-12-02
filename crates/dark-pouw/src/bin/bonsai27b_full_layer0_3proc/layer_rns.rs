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

use super::layer::{Ancestry, IntProj, Plan, RsqrtSite, FCW, FDW, FN, FNW, FQ, FROT, FX, TREE_ROOT};
use super::mpc::ring::linear::Codes;
use super::model::*;
use super::mpc::ring::{linear, Arith, Aw, Fm61, Fp61, AuthRing, ZmExt2};
use super::mpc::*;
use dark_pouw::bonsai_ternary_pouw::HADAMARD_BLOCK;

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
}

impl BlockRing for Fp61 {
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        p.spline_to_v(spec, &x.to_au(), out_frac, out_int_bits).into()
    }
    fn gates_beta_g(p: &mut Party, plan: &Plan, b: &Aw<Self>, a: &Aw<Self>, t: usize, st: &Sites) -> (Aw<Self>, Aw<Self>) {
        let tsg = [plan.sigmoid.clone()];
        let beta = spline_to(p, &SplineSpec { tables: &tsg, tab_of: None, in_frac: FN + FDW, val_bits: st.ab_vb }, b, 24, st.beta_out);
        let tab_of: Vec<u16> = (0..t * NV).map(|i| (i % NV) as u16).collect();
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
}

impl BlockRing for ZmExt2 {
    /// `spline_to_v2` (rnsspline.rs): the input opened as `trunc_rns` opens it, the pair-seeded two-plane key, the output
    /// truncated by `trunc_rns`, with guard-bucket out-of-window abort.
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        (&p.spline_to_v2_ext2(spec, &x.to_au2_ext(), out_frac, out_int_bits)).into()
    }
    fn gates_beta_g(p: &mut Party, plan: &Plan, b: &Aw<Self>, a: &Aw<Self>, t: usize, st: &Sites) -> (Aw<Self>, Aw<Self>) {
        let n = t * NV;
        let mut tables = Vec::with_capacity(NV + 1);
        tables.push(plan.sigmoid.clone());
        tables.extend(plan.gtabs.iter().cloned());
        let mut tab_of = vec![0u16; 2 * n];
        for i in 0..n {
            tab_of[n + i] = (i % NV + 1) as u16;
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
}

/// Integer `round(v 2^frac)` (`layer::qint` before its reduction into a field).
fn qi(v: f64, frac: u32) -> i128 {
    (v * (2f64).powi(frac as i32)).round() as i128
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
    pub gate: ProjR,
    pub up: ProjR,
    pub down: ProjR,
    pub ln_post: Vec<i128>,
    pub rs_post: RsqrtSite,
    pub silu16: dark_nonlin::vec_spline3pc::VecSplineTable,
    pub norm_post: NormSite,
    pub gate_vb: u32,
    pub gate_out: u32,
    /// Declared bounds (bits, at their scales) of `up` (`2^37`), `act` (`2^44`) and `down` (`2^41`): `vb` of their
    /// truncations (at `ZmExt2` the privacy bound's size, at `Fp61` `trunc_v`'s range).
    pub vb_up: u32,
    pub vb_act: u32,
    pub vb_down: u32,
}

/// The plan's projections and field constants in plane-wise form, and its sites.
pub struct PlanR {
    pub qkv: ProjR,
    pub z: ProjR,
    pub out: ProjR,
    pub mlp: MlpR,
    ln_in: Vec<i128>,
    norm_w: Vec<i128>,
    pub sites: Sites,
}

impl PlanR {
    /// From `plan` (byte codes copied), with layer 0's sites.
    pub fn new(plan: &Plan) -> Self {
        assert!(plan.secret.is_none(), "the ring-generic block takes public weights (mode a)");
        Self::build(plan, [&plan.qkv, &plan.z, &plan.out, &plan.gate, &plan.up, &plan.down].map(ProjR::of))
    }

    /// From `plan`, packing its projections' codes and releasing the byte codes (the full model's form).
    pub fn packed(plan: &mut Plan, sites: Sites) -> Self {
        assert!(plan.secret.is_none(), "the ring-generic block takes public weights (mode a)");
        let ps = [ProjR::packed(&mut plan.qkv), ProjR::packed(&mut plan.z), ProjR::packed(&mut plan.out), ProjR::packed(&mut plan.gate), ProjR::packed(&mut plan.up), ProjR::packed(&mut plan.down)];
        let mut r = Self::build(plan, ps);
        r.sites = sites;
        r
    }

    /// From the GDN projections and the MLP built elsewhere (the full model's packed loader); `plan` supplies the norm
    /// weights.
    pub fn from_parts(plan: &Plan, qkv: ProjR, z: ProjR, out: ProjR, mlp: MlpR, sites: Sites) -> Self {
        let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| fp_signed(x)).collect() };
        Self { qkv, z, out, mlp, ln_in: ints(&plan.ln_in), norm_w: ints(&plan.norm_w), sites }
    }

    fn build(plan: &Plan, ps: [ProjR; 6]) -> Self {
        let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| fp_signed(x)).collect() };
        let [qkv, z, out, gate, up, down] = ps;
        let mlp = MlpR { gate, up, down, ln_post: ints(&plan.ln_post), rs_post: plan.rs_post.clone(), silu16: plan.silu16.clone(), norm_post: NormSite { pre: 4, vb_x: 30, vb_out: 55 }, gate_vb: FN + FROT + FQ + 4, gate_out: 5, vb_up: 37 + 5, vb_act: 49, vb_down: 47 };
        Self { qkv, z, out, mlp, ln_in: ints(&plan.ln_in), norm_w: ints(&plan.norm_w), sites: Sites::layer0() }
    }
}

pub fn rotate_r<R: AuthRing>(x: &Aw<R>, t: usize, signs: &[i8]) -> Aw<R> {
    x.lin(|v| linear::rotate::<Fp61>(v, t, signs, HADAMARD_BLOCK), |v| linear::rotate::<Fm61>(v, t, signs, HADAMARD_BLOCK))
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

/// Causal depthwise conv over the token forest (`layer.rs`'s conv1d) in plane `F`.
fn conv1d<F: super::mpc::ring::Plane>(qkv: &[u64], t: usize, taps: &[i64], anc: &Ancestry) -> Vec<u64> {
    let mut conv = vec![0u64; t * QKV];
    for r in 0..t {
        for ch in 0..QKV {
            let mut acc: i128 = 0;
            for j in 0..CONV_K {
                if let Some(src) = anc.conv_src(r, j) {
                    acc += taps[ch * CONV_K + j] as i128 * qkv[src * QKV + ch] as i128;
                }
            }
            conv[r * QKV + ch] = F::from_i128(acc);
        }
    }
    conv
}

/// The decay prefix sums in plane `F`: `dlt[h, (ti, si)] = c_ti - c_si`, `c` the gate sums along each root path.
fn decay_dlt<F: super::mpc::ring::Plane>(g: &[u64], t: usize, anc: &Ancestry) -> Vec<u64> {
    let mut cum = vec![0u64; t * NV];
    for r in 0..t {
        let pa = anc.parents[r];
        for h in 0..NV {
            cum[r * NV + h] = if pa == TREE_ROOT { g[r * NV + h] } else { F::add(cum[pa as usize * NV + h], g[r * NV + h]) };
        }
    }
    let mut dlt = Vec::with_capacity(NV * anc.pairs.len());
    for h in 0..NV {
        for &(ti, si) in &anc.pairs {
            dlt.push(F::sub(cum[ti * NV + h], cum[si * NV + h]));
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

/// A token RMSNorm (`layer.rs`'s input and post norms): `x` at `2^24` (`t x D`), weights `g` at `2^FNW`, output at
/// `2^FN` ([`NormSite`]).
pub fn rmsnorm_r<R: BlockRing>(p: &mut Party, rs: &RsqrtSite, site: &NormSite, x: &Aw<R>, g: &[i128]) -> Aw<R> {
    let fx = FX - site.pre;
    assert_eq!(rs.fw, 2 * fx, "rsqrt site reads the squares at 2^{} but the norm makes them at 2^{}", rs.fw, 2 * fx);
    let xs = tv(p, x, site.vb_x, site.pre);
    let sq = square(p, &xs);
    let ss = row_sums_r(&sq, D);
    let w = p.add_const_r(&ss, R::from_i128(qi(D as f64 * EPS, 2 * fx)));
    let y = rsqrt_wide_r(p, rs, &w); // 2^fy
    let prd = mul_rows(p, &xs, &y, D); // 2^(fx + fy)
    let prd = scale_cols_r(&prd, g); // 2^(fx + fy + FNW)
    tv(p, &prd, site.vb_out, fx + rs.fy + FNW - FN)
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

fn gdn_front_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, t: usize, conv: &dyn Fn(&Aw<R>) -> Aw<R>, trace: bool) -> GdnFront<R> {
    let st = &pr.sites;
    // ---- input RMSNorm ----
    p.stage("rmsnorm_in");
    let xn1 = rmsnorm_r(p, &plan.rs_in, &st.norm_in, x0, &pr.ln_in);
    trc(p, trace, "xn1", FN, &xn1);

    // ---- projections (local) ----
    p.stage("linear_gdn_in");
    let xr = rotate_r(&xn1, t, &pr.qkv.signs);
    let mut qkv = gemm_r(&pr.qkv, &xr, t); // 2^37
    if p.fire("linear") {
        qkv.v[0] = R::add(qkv.v[0], R::from_i128(TAMPER_DELTA as i128));
    }
    let xz = if pr.z.signs == pr.qkv.signs { xr } else { rotate_r(&xn1, t, &pr.z.signs) };
    let z = gemm_r(&pr.z, &xz, t);
    let a = dense_r(&xn1, t, &plan.wa, NV, D); // 2^32
    let b = dense_r(&xn1, t, &plan.wb, NV, D);
    trc(p, trace, "qkv", FN + FROT + FQ, &qkv);
    // conv1d (causal, depthwise), 2^49
    let cv = conv(&qkv);
    p.stage("silu_conv");
    let t64 = [plan.silu64.clone()];
    let cfrac = FN + FROT + FQ + FCW;
    let conv_act = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: cfrac, val_bits: st.conv_vb }, &cv, 16, st.conv_out);
    trc(p, trace, "conv_act", 16, &conv_act);
    let qk_idx: Vec<usize> = (0..t).flat_map(|r| r * QKV..r * QKV + 2 * KEY_DIM).collect();
    let v_idx: Vec<usize> = (0..t).flat_map(|r| r * QKV + 2 * KEY_DIM..(r + 1) * QKV).collect();
    let (qk, v) = (conv_act.gather(&qk_idx), conv_act.gather(&v_idx));

    // ---- q/k L2 norms ----
    p.stage("l2norm_qk");
    let sq = square(p, &qk); // 2^32
    let ss = row_sums_r(&sq, HD); // t x 32 heads
    let w = p.add_const_r(&ss, R::from_i128(qi(EPS, 32)));
    let y = rsqrt_wide_r(p, &plan.rs_qk, &w); // 2^20
    let prd = mul_rows(p, &qk, &y, HD); // 2^36
    let (qscale, kscale) = (R::from_i128(qi(1.0 / (HD as f64).sqrt(), 12)), R::from_i128(1 << 12));
    let prd = Aw::<R> {
        v: prd.v.iter().enumerate().map(|(i, &e)| R::mul(e, if (i % (2 * KEY_DIM)) < KEY_DIM { qscale } else { kscale })).collect(),
        m: prd.m.iter().enumerate().map(|(i, &m)| R::mac_scale(if (i % (2 * KEY_DIM)) < KEY_DIM { qscale } else { kscale }, m)).collect(),
    }; // 2^48
    let qkn = tv(p, &prd, 49, 24);
    trc(p, trace, "qkn", 24, &qkn);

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

/// Optional outsourced `out_proj` hook (Mode B): takes rotated `gated` at `2^25` (`t x K`) and returns `attn` at `2^24`.
pub type OutProjHookR<'a, R> = Option<&'a mut dyn FnMut(&mut Party, &Aw<R>, usize) -> Aw<R>>;

/// The GDN mixer's per-token back: gated RMSNorm against `SiLU(z)`, out_proj, residual. Returns `h1 = x0 + attn`.
fn gdn_back_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, core: &Aw<R>, z: &Aw<R>, x0: &Aw<R>, t: usize, trace: bool, out_hook: OutProjHookR<'_, R>) -> Aw<R> {
    let st = &pr.sites;
    // ---- gated RMSNorm ----
    p.stage("gated_norm");
    let fc = 22 - st.core_pre;
    assert_eq!(plan.rs_g.fw, 2 * fc, "gated-norm rsqrt site scale");
    let cs = tv(p, core, 22 + 3, st.core_pre);
    let sq = square(p, &cs); // 2^(2 fc)
    let ss = row_sums_r(&sq, HD);
    let w = p.add_const_r(&ss, R::from_i128(qi(HD as f64 * EPS, 2 * fc)));
    let y = rsqrt_wide_r(p, &plan.rs_g, &w); // 2^fy
    let o = mul_rows(p, &cs, &y, HD); // 2^(fc + fy)
    let o = scale_cols_r(&o, &pr.norm_w); // 2^(fc + fy + FGW)
    let o = tv(p, &o, 56, fc + plan.rs_g.fy + super::layer::FGW - 20); // 2^20
    let t64 = [plan.silu64.clone()];
    let sz = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: FN + FROT + FQ, val_bits: st.z_vb }, z, 20, st.z_out);
    let gated = mul(p, &o, &sz); // 2^40
    let gated = tv(p, &gated, 49, 20);
    trc(p, trace, "gated", 20, &gated);

    // ---- out_proj + residual ----
    p.stage("out_proj");
    let gr = rotate_r(&gated, t, &pr.out.signs); // 2^25
    let attn24 = match out_hook {
        Some(h) => h(p, &gr, t),
        None => {
            let attn = gemm_r(&pr.out, &gr, t); // 2^41
            tv(p, &attn, st.vb_attn, 17)
        }
    };
    let h1 = x0.add(&attn24);
    trc(p, trace, "attn", 24, &attn24);
    trc(p, trace, "h1", 24, &h1);
    h1
}

/// The shared post-norm + SwiGLU MLP of every layer: `h1 -> y = h1 + down(SiLU(gate) up)`, at `2^24`.
pub fn mlp_r<R: BlockRing>(p: &mut Party, m: &MlpR, h1: &Aw<R>, t: usize, trace: bool) -> Aw<R> {
    let st = m;
    // ---- post RMSNorm ----
    p.stage("rmsnorm_post");
    let xn2 = rmsnorm_r(p, &m.rs_post, &m.norm_post, h1, &m.ln_post);
    trc(p, trace, "xn2", FN, &xn2);

    // ---- SwiGLU MLP ----
    p.stage("linear_mlp_gate_up");
    let xr2 = rotate_r(&xn2, t, &m.gate.signs);
    let gt = gemm_r(&m.gate, &xr2, t); // 2^37
    let upv = gemm_r(&m.up, &xr2, t);
    trc(p, trace, "gate", FN + FROT + FQ, &gt);
    p.stage("silu_mlp");
    let t16 = [m.silu16.clone()];
    let sg = spline_to(p, &SplineSpec { tables: &t16, tab_of: None, in_frac: FN + FROT + FQ, val_bits: st.gate_vb }, &gt, 20, st.gate_out);
    let up24 = tv(p, &upv, st.vb_up, 13);
    let act = mul(p, &sg, &up24); // 2^44
    let act = tv(p, &act, st.vb_act, 24); // 2^20
    trc(p, trace, "act", 20, &act);
    p.stage("linear_mlp_down");
    let ar = rotate_r(&act, t, &m.down.signs); // 2^25
    let dn = gemm_r(&m.down, &ar, t); // 2^41
    p.stage("residual_out");
    let dn24 = tv(p, &dn, st.vb_down, 17);
    trc(p, trace, "down", 24, &dn24);
    let y = h1.add(&dn24);
    p.stage("done");
    y
}

/// [`super::layer::run_block_tree`]'s Mode A/B path over ring `R` (module doc): `x0` at `2^24` (`t x D`), `trace`
/// opens the named intermediates to the client in `R`'s encoding.
pub fn run_block_tree_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, anc: &Ancestry, trace: bool, out_hook: OutProjHookR<'_, R>) -> Aw<R> {
    assert!(plan.secret.is_none() && !plan.fold_norm && plan.norm_defer_in.is_none(), "the ring-generic block covers mode a without --fold-norm and --norm-defer-in");
    let t = anc.parents.len();
    assert_eq!(x0.len(), t * D);
    let conv = |qkv: &Aw<R>| qkv.lin(|v| conv1d::<Fp61>(v, t, &plan.conv, anc), |v| conv1d::<Fm61>(v, t, &plan.conv, anc));
    let GdnFront { qkv: _, z, qkn, v, beta, g } = gdn_front_r(p, plan, pr, x0, t, &conv, trace);

    // ---- decay matrix Gamma_ts = exp(c_t - c_s), s a strict ancestor of t ----
    p.stage("decay_exp");
    let np = anc.pairs.len();
    let dlt = g.lin(|v| decay_dlt::<Fp61>(v, t, anc), |v| decay_dlt::<Fm61>(v, t, anc));
    let gam = decay_r(p, plan, &dlt);
    let pair_idx = |h: usize, ti: usize, si: usize| h * np + anc.pidx[ti * t + si];

    // ---- GDN core (dealer 0 for the pair-held matrix work) ----
    p.stage("gdn_gram");
    tally::<R>(p, "to_pair", qkn.len(), 2 * qkn.len());
    let qkp = p.to_pair_r(&qkn, D0);
    let heads = |off: usize| -> Vec<Aw<R>> {
        (0..NK).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * KEY_DIM + off + h * HD..r * 2 * KEY_DIM + off + (h + 1) * HD).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(KEY_DIM));
    let kt: Vec<Aw<R>> = kh.iter().map(|m| m.gather(&(0..HD * t).map(|i| (i % t) * HD + i / t).collect::<Vec<_>>())).collect();
    tally::<R>(p, "matmul", NK * t * t, mm_words(NK, t, HD, t, true));
    let kk = p.matmul_pair_r(D0, &kh, &kh, t, HD, t, true);
    tally::<R>(p, "matmul", NK * t * t, mm_words(NK, t, HD, t, false));
    let qkm = p.matmul_pair_r(D0, &qh, &kt, t, HD, t, false);
    let mut flat = Aw::<R>::default();
    for x in kk.iter().chain(qkm.iter()) {
        flat.extend(x);
    }
    let flat = tvd(p, &flat, 49, 24, Some(D0)); // 2^24
    let (kk24, qk24) = (flat.range(0..NK * t * t), flat.range(NK * t * t..flat.len()));
    trc(p, trace, "qk24", 24, &qk24);

    p.stage("gdn_mix");
    let npairs = gam.len();
    let mut gidx = Vec::with_capacity(npairs);
    for h in 0..NV {
        let kh_ = h / (NV / NK);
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
        for h in 0..NV {
            for &(ti, _si) in &anc.pairs {
                m.push((ti * NV + h) as u32);
            }
        }
        m
    };
    let lb = mul_map(p, &pk, &beta, &bmap); // 2^48
    let lb = tvd(p, &lb, 49, 24, Some(D0)); // L at 2^24
    let pq = tvd(p, &pq, 49, 20, Some(D0)); // P off-diagonal at 2^28
    let vmap: Vec<u32> = (0..t * VAL_DIM).map(|i| ((i / VAL_DIM) * NV + (i % VAL_DIM) / HD) as u32).collect();
    let bv = mul_map(p, &v, &beta, &vmap); // 2^40
    let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
    // The forward substitution reads pair-held inputs. At Fp61 the truncations above already are (dealer D0); at ZmExt2 their
    // outputs are three-way and D0 hands its shares of all four over in one message.
    let diag_idx: Vec<usize> = (0..NK).flat_map(|kh_| (0..t).map(move |ti| kh_ * t * t + ti * t + ti)).collect();
    let mut cat = lb.clone();
    for x in [&pq, &bv, &qk24.gather(&diag_idx)] {
        cat.extend(x);
    }
    tally::<R>(p, "to_pair", cat.len(), if R::BYTES == 16 { 2 * cat.len() } else { 0 });
    let cat = R::pair_held_w(p, &cat, D0);
    let (o1, o2, o3) = (lb.len(), lb.len() + pq.len(), lb.len() + pq.len() + bv.len());
    let (lb, pq, bv, qkd) = (cat.range(0..o1), cat.range(o1..o2), cat.range(o2..o3), cat.range(o3..cat.len()));
    let sixteen = R::from_i128(1 << 4);
    let mut lmat = vec![Aw::<R>::zeros(t * t); NV];
    let mut pmat = vec![Aw::<R>::zeros(t * t); NV];
    let mut bvh = vec![Aw::<R>::zeros(t * HD); NV];
    // L and P off the token's root path stay an authenticated 0: the forward substitution for token ti then reads only
    // its ancestors' rows, which read only theirs, i.e. the chain over its path.
    for h in 0..NV {
        let kh_ = h / (NV / NK);
        for &(ti, si) in &anc.pairs {
            let pi = pair_idx(h, ti, si);
            (lmat[h].v[ti * t + si], lmat[h].m[ti * t + si]) = (lb.v[pi], lb.m[pi]);
            (pmat[h].v[ti * t + si], pmat[h].m[ti * t + si]) = (pq.v[pi], pq.m[pi]);
        }
        for ti in 0..t {
            let di = kh_ * t + ti;
            (pmat[h].v[ti * t + ti], pmat[h].m[ti * t + ti]) = (R::mul(qkd.v[di], sixteen), R::mac_scale(sixteen, qkd.m[di]));
            for j in 0..HD {
                let bi = ti * VAL_DIM + h * HD + j;
                (bvh[h].v[ti * HD + j], bvh[h].m[ti * HD + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    p.stage("gdn_forward_sub");
    tally::<R>(p, "forward_sub", NV * t * HD, fs_words(t));
    let core_h = p.gdn_forward_sub_r(D0, &lmat, &pmat, &bvh, t, HD, 24, 28, 22, 22, 6, 3);
    let core = heads_to_rows(&core_h, t);
    trc(p, trace, "core", 22, &core);
    let h1 = gdn_back_r(p, plan, pr, &core, &z, x0, t, trace, out_hook);
    mlp_r(p, &pr.mlp, &h1, t, trace)
}

/// Dealer of the pair-held matrix work of every GDN core.
const D0: usize = 0;

/// Ideal words of a batch of `h` pair-held matrix products `m x k` by `k x n` (dealt `C`, sacrifice `C'` and the MACs of
/// `A`, `B`, `C`; the opened `E`, `F` and sacrifice mask each way).
fn mm_words(h: usize, m: usize, k: usize, n: usize, gram: bool) -> usize {
    let b = if gram { 0 } else { k * n };
    h * (2 * m * n + m * k + b + m * n + 2 * (2 * m * k + b))
}

/// Ideal words of the forward substitution over `t` tokens (dealt C, C' and MACs of A, A', B, C, C'; the four opened
/// blocks each way; per step a truncation and a three-way opening of `NV HD` elements; the core's truncation).
fn fs_words(t: usize) -> usize {
    let (tt, thd) = (t * t, t * HD);
    NV * (7 * thd + 2 * tt) + 8 * NV * tt + t * 10 * NV * HD + 5 * NV * thd
}

/// Per-head `t x HD` blocks to `t x VAL_DIM` rows.
fn heads_to_rows<R: AuthRing>(hs: &[Aw<R>], t: usize) -> Aw<R> {
    let mut core = Aw::<R>::zeros(t * VAL_DIM);
    for (h, ch) in hs.iter().enumerate() {
        for ti in 0..t {
            core.v[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&ch.v[ti * HD..(ti + 1) * HD]);
            core.m[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&ch.m[ti * HD..(ti + 1) * HD]);
        }
    }
    core
}

/// The secret state one GDN layer carries from token to token (decode): for every past token, its normalized key and
/// its `delta` (pair-held by `D0`'s evaluators, ready for the next step's matrix products), its cumulative gate sum,
/// and the last `CONV_K - 1` pre-conv `qkv` rows. With it a step of `t` new tokens computes only their rows: the Gram
/// and query rows against every key, the decay of every (new token, earlier token) pair, one Beaver matrix product
/// with the carried deltas, and the forward substitution among the new tokens. Cost per new token
/// `O(n NV HD)` for `n` carried tokens, against the recurrent state's `O(NV HD^2)` (below it for `n < HD = 128`).
pub struct GdnPast<R: AuthRing> {
    pub n: usize,
    /// Per key head: `n x HD` at `2^24`, pair-held.
    pub k: Vec<Aw<R>>,
    /// Per value head: `n x HD` at `2^22`, pair-held.
    pub delta: Vec<Aw<R>>,
    /// `n x NV` cumulative gate sums `c_s` at `2^20`.
    pub cum: Aw<R>,
    /// The last `min(n, CONV_K - 1)` tokens' pre-conv `qkv` rows (`QKV` each), oldest first, at `2^37`.
    pub qkv_tail: Aw<R>,
}

impl<R: AuthRing> GdnPast<R> {
    pub fn new() -> Self {
        Self { n: 0, k: vec![Aw::default(); NK], delta: vec![Aw::default(); NV], cum: Aw::default(), qkv_tail: Aw::default() }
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

/// One GDN layer's mixer on `t` new tokens of a chain, after the `past.n` tokens `past` carries (prefill: `past` empty;
/// decode: one token), updating `past`. Returns `h1 = x0 + attn(x0)` at `2^24`.
pub fn gdn_mixer_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, past: &mut GdnPast<R>, trace: bool) -> Aw<R> {
    let t = x0.len() / D;
    assert!(t >= 1 && x0.len() == t * D);
    let pn = past.n;
    let tn = pn + t;
    // conv over [tail, new] as a chain; only the new rows are kept
    let tail_rows = past.qkv_tail.len() / QKV;
    let tail = past.qkv_tail.clone();
    let anc_c = Ancestry::new(&super::layer::chain(tail_rows + t)).expect("a chain is a forest");
    let conv = |qkv: &Aw<R>| {
        let mut all = tail.clone();
        all.extend(qkv);
        let c = all.lin(|v| conv1d::<Fp61>(v, tail_rows + t, &plan.conv, &anc_c), |v| conv1d::<Fm61>(v, tail_rows + t, &plan.conv, &anc_c));
        c.range(tail_rows * QKV..c.len())
    };
    let GdnFront { qkv, z, qkn, v, beta, g } = gdn_front_r(p, plan, pr, x0, t, &conv, trace);

    // ---- decay over (new token, earlier token) pairs ----
    p.stage("decay_exp");
    // c_t = c_(t-1) + g_t along the chain
    let last: Vec<usize> = if pn > 0 { ((pn - 1) * NV..pn * NV).collect() } else { Vec::new() };
    let c_prev = if pn > 0 { past.cum.gather(&last) } else { Aw::zeros(NV) };
    let mut cum_new = Aw::<R>::zeros(t * NV);
    for r in 0..t {
        for h in 0..NV {
            let (pv, pm) = if r == 0 { (c_prev.v[h], c_prev.m[h]) } else { (cum_new.v[(r - 1) * NV + h], cum_new.m[(r - 1) * NV + h]) };
            cum_new.v[r * NV + h] = R::add(pv, g.v[r * NV + h]);
            cum_new.m[r * NV + h] = R::mac_add(pm, g.m[r * NV + h]);
        }
    }
    let mut c_all = past.cum.clone();
    c_all.extend(&cum_new);
    let pairs: Vec<(usize, usize)> = (0..t).flat_map(|r| (0..pn + r).map(move |s| (r, s))).collect();
    let np = pairs.len();
    let mut dlt = Aw::<R>::zeros(NV * np);
    for h in 0..NV {
        for (k, &(r, s)) in pairs.iter().enumerate() {
            let (ti, si) = ((pn + r) * NV + h, s * NV + h);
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
        (0..NK).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * KEY_DIM + off + h * HD..r * 2 * KEY_DIM + off + (h + 1) * HD).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(KEY_DIM));
    let k_all: Vec<Aw<R>> = (0..NK)
        .map(|h| {
            let mut a = past.k[h].clone();
            a.extend(&kh[h]);
            a
        })
        .collect();
    let kt_all: Vec<Aw<R>> = k_all.iter().map(|m| transpose(m, tn, HD)).collect();
    let mut lhs = kh.clone();
    lhs.extend(qh.iter().cloned());
    let mut rhs = kt_all.clone();
    rhs.extend(kt_all.iter().cloned());
    tally::<R>(p, "matmul", 2 * NK * t * tn, mm_words(2 * NK, t, HD, tn, false));
    let mm = p.matmul_pair_r(D0, &lhs, &rhs, t, HD, tn, false);
    let mut flat = Aw::<R>::default();
    for x in &mm {
        flat.extend(x);
    }
    let flat = tvd(p, &flat, 49, 24, Some(D0)); // 2^24
    let ntt = NK * t * tn;
    let (kk24, qk24) = (flat.range(0..ntt), flat.range(ntt..2 * ntt));

    // ---- L, P rows ----
    p.stage("gdn_mix");
    let npairs = gam.len();
    let mut gidx = Vec::with_capacity(npairs);
    let mut bmap: Vec<u32> = Vec::with_capacity(npairs);
    for h in 0..NV {
        let kh_ = h / (NV / NK);
        for &(r, s) in &pairs {
            gidx.push(kh_ * t * tn + r * tn + s);
            bmap.push((r * NV + h) as u32);
        }
    }
    let (lb, pq) = if npairs > 0 {
        let mut gk = kk24.gather(&gidx);
        gk.extend(&qk24.gather(&gidx));
        let mut gg = gam.clone();
        gg.extend(&gam);
        let prod = mul(p, &gg, &gk); // 2^48
        let (pk, pq) = (prod.range(0..npairs), prod.range(npairs..2 * npairs));
        let pk = tv(p, &pk, 49, 24);
        let lb = mul_map(p, &pk, &beta, &bmap); // 2^48
        (tvd(p, &lb, 49, 24, Some(D0)), tvd(p, &pq, 49, 20, Some(D0))) // L at 2^24, P off-diagonal at 2^28
    } else {
        (Aw::zeros(0), Aw::zeros(0))
    };
    let vmap: Vec<u32> = (0..t * VAL_DIM).map(|i| ((i / VAL_DIM) * NV + (i % VAL_DIM) / HD) as u32).collect();
    let bv = mul_map(p, &v, &beta, &vmap); // 2^40
    let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
    let diag_idx: Vec<usize> = (0..NK).flat_map(|kh_| (0..t).map(move |r| kh_ * t * tn + r * tn + pn + r)).collect();
    let mut cat = lb.clone();
    for x in [&pq, &bv, &qk24.gather(&diag_idx)] {
        cat.extend(x);
    }
    tally::<R>(p, "to_pair", cat.len(), if R::BYTES == 16 { 2 * cat.len() } else { 0 });
    let cat = R::pair_held_w(p, &cat, D0);
    let (o1, o2, o3) = (lb.len(), lb.len() + pq.len(), lb.len() + pq.len() + bv.len());
    let (lb, pq, bv, qkd) = (cat.range(0..o1), cat.range(o1..o2), cat.range(o2..o3), cat.range(o3..cat.len()));
    let sixteen = R::from_i128(1 << 4);
    // Per value head: L and P among the new tokens (t x t), against the carried tokens (t x pn), bv (t x HD).
    let mut lnn = vec![Aw::<R>::zeros(t * t); NV];
    let mut pnn = vec![Aw::<R>::zeros(t * t); NV];
    let mut lnp = vec![Aw::<R>::zeros(t * pn); NV];
    let mut pnp = vec![Aw::<R>::zeros(t * pn); NV];
    let mut bvh = vec![Aw::<R>::zeros(t * HD); NV];
    for h in 0..NV {
        let kh_ = h / (NV / NK);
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
            for j in 0..HD {
                let bi = r * VAL_DIM + h * HD + j;
                (bvh[h].v[r * HD + j], bvh[h].m[r * HD + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    // The carried tokens' contribution: X = L_np Delta_past (2^46), Y = P_np Delta_past (2^50), one batched product.
    let ypast = if pn > 0 {
        p.stage("gdn_carry");
        let mut l2 = lnp.clone();
        l2.extend(pnp.iter().cloned());
        let mut d2 = past.delta.clone();
        d2.extend(past.delta.iter().cloned());
        tally::<R>(p, "matmul", 2 * NV * t * HD, mm_words(2 * NV, t, pn, HD, false));
        let xy = p.matmul_pair_r(D0, &l2, &d2, t, pn, HD, false);
        let mut xs = Aw::<R>::default();
        let mut ys = Aw::<R>::default();
        for (h, m) in xy.iter().enumerate() {
            if h < NV { xs.extend(m) } else { ys.extend(m) }
        }
        let xs = tvd(p, &xs, 24 + 22 + 6, 24, Some(D0)); // 2^22
        let ys = tvd(p, &ys, 28 + 22 + 3, 28, Some(D0)); // 2^22
        let mut bcat = Aw::<R>::default();
        for x in &bvh {
            bcat.extend(x);
        }
        let bcat = R::pair_held_w(p, &bcat.sub(&xs), D0);
        tally::<R>(p, "to_pair", bcat.len(), if R::BYTES == 16 { 2 * bcat.len() } else { 0 });
        for (h, b) in bvh.iter_mut().enumerate() {
            *b = bcat.range(h * t * HD..(h + 1) * t * HD);
        }
        Some(ys)
    } else {
        None
    };
    p.stage("gdn_forward_sub");
    tally::<R>(p, "forward_sub", NV * t * HD, fs_words(t));
    let (core_h, deltas) = p.gdn_forward_sub_deltas_r(D0, &lnn, &pnn, &bvh, t, HD, 24, 28, 22, 22, 6, 3);
    let mut core_cat = Aw::<R>::default();
    for c in &core_h {
        core_cat.extend(c);
    }
    if let Some(ys) = ypast {
        core_cat = core_cat.add(&ys);
    }
    let core_h: Vec<Aw<R>> = (0..NV).map(|h| core_cat.range(h * t * HD..(h + 1) * t * HD)).collect();
    let core = heads_to_rows(&core_h, t);
    trc(p, trace, "core", 22, &core);

    // ---- carry: keys, deltas (pair-held for the next step's products), gate sums, conv tail ----
    let mut dcat = Aw::<R>::default();
    for d in &deltas {
        dcat.extend(d);
    }
    tally::<R>(p, "to_pair", dcat.len(), if R::BYTES == 16 { 2 * dcat.len() } else { 0 });
    let dcat = R::pair_held_w(p, &dcat, D0); // step-major: step r holds NV x HD
    for h in 0..NV {
        let rows: Vec<usize> = (0..t).flat_map(|r| (r * NV * HD + h * HD)..(r * NV * HD + (h + 1) * HD)).collect();
        past.delta[h].extend(&dcat.gather(&rows));
    }
    for h in 0..NK {
        past.k[h].extend(&kh[h]);
    }
    past.cum = c_all;
    let mut tl = tail;
    tl.extend(&qkv);
    let keep = (tail_rows + t).min(CONV_K - 1);
    past.qkv_tail = tl.range((tail_rows + t - keep) * QKV..tl.len());
    past.n = tn;
    gdn_back_r(p, plan, pr, &core, &z, x0, t, trace, None)
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::net::Stream;

    /// The plane-generic GEMM at `Fp61` is `IntProj::gemm`, on random field shares (not small integers: every share entry
    /// uses all eight byte planes), with signed group scales.
    #[test]
    fn plane_gemm_at_fp61_is_intproj_gemm() {
        let (n, k, t) = (37, 2 * HADAMARD_BLOCK, 3);
        let mut s = Stream::new(&[5u8; 32], "test/gemm", 0);
        let qint: Vec<i128> = (0..n * k / dark_pouw::bonsai_ternary_pouw::GROUP).map(|_| s.below(1 << 17) as i128 - (1 << 16)).collect();
        let proj = IntProj { codes: (0..n * k).map(|_| s.below(3) as i8 - 1).collect(), q: qint.iter().map(|&v| fp_from_i128(v)).collect(), signs: vec![1; k], n, k };
        let x = s.fps(t * k);
        assert_eq!(linear::gemm::<Fp61>(&Codes::I8(proj.codes.clone()), &qint, n, k, &x, t), proj.gemm(&x, t));
        // Packed codes give the same products.
        assert_eq!(linear::gemm::<Fp61>(&Codes::pack(&proj.codes), &qint, n, k, &x, t), proj.gemm(&x, t));
        let signs: Vec<i8> = (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect();
        assert_eq!(linear::rotate::<Fp61>(&x, t, &signs, HADAMARD_BLOCK), super::super::layer::rotate(&x, t, &signs));
    }
}
