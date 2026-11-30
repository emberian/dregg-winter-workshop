//! The Mode A block (public ternary weights) over a generic wire ring ([`super::mpc::ring`]): at `R = Zm` the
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
//!   are `vb` declarations: at `Zm` a value past its `vb` costs privacy (`2^(log2|x| + 1 - 119)` per opening), never
//!   correctness, since `trunc_rns` is exact for any `|x| < M / 2 - 3 2^119`;
//! - nothing in the block compares a truncation output for equality (the `y_obs in {y, y - 1}` argument of
//!   `sarvam_moe_3proc/gates.rs` has no counterpart here).
//!
//! ## Range checks, kept and dropped (at `Zm`)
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
use super::model::*;
use super::mpc::ring::{linear, Arith, Aw, Fm61, Fp61, Ring, Zm};
use super::mpc::*;
use dark_pouw::bonsai_ternary_pouw::HADAMARD_BLOCK;

/// The two operations of the block whose construction depends on the ring beyond [`Ring`].
pub trait BlockRing: Ring {
    /// Verified spline, then verified truncation of its output to `2^out_frac` (`|f| < 2^out_int_bits`):
    /// `spline_to_v` at `Fp61`, `spline_to_v2` at `Zm`.
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self>;
    /// The decay window's lower side on `dlt` at `2^20`: abort unless `dlt > -8188` (the exp table covers `dlt / 8` on
    /// `[-1023.5, 0.5)`); honest sums above `-4092` pass. `layer.rs`'s check at `Fp61`, its two-plane form at `Zm`.
    fn decay_window(p: &mut Party, dlt: &Aw<Self>);
}

impl BlockRing for Fp61 {
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        p.spline_to_v(spec, &x.to_au(), out_frac, out_int_bits).into()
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

impl BlockRing for Zm {
    /// `spline_to_v2` (rnsspline.rs): the input opened as `trunc_rns` opens it, the pair-seeded two-plane key, the output
    /// truncated by `trunc_rns`. No input check is added: see the module doc on spline windows.
    fn spline_to(p: &mut Party, spec: &SplineSpec, x: &Aw<Self>, out_frac: u32, out_int_bits: u32) -> Aw<Self> {
        (&p.spline_to_v2(spec, &x.to_au2(), out_frac, out_int_bits)).into()
    }
    /// `w = dlt 2^20 + 4092 2^20 - 1`, `range_check_rns_split(w, 32, 2)`: honest `dlt in (-4092, 4)` gives
    /// `w in [0, 2^32)`, accepted for every mask; anything accepted has `w > -3 2^30`, i.e. `dlt > -4092 - 3072 = -7164`,
    /// inside the table's `-8188`. (`range_check_rns(w, 32)` would only give `w >= -3 2^32 + 3`, `dlt >= -16380`.)
    fn decay_window(p: &mut Party, dlt: &Aw<Self>) {
        if p.checks.range {
            let w = p.add_const_r::<Zm>(dlt, Zm::from_i128((4092i128 << 20) - 1));
            p.range_check_rns_split(&w, 32, 2);
        }
    }
}

/// Integer `round(v 2^frac)` (`layer::qint` before its reduction into a field).
fn qi(v: f64, frac: u32) -> i128 {
    (v * (2f64).powi(frac as i32)).round() as i128
}

/// The plan's field constants as integers, for the plane-wise linear maps.
pub struct PlanR {
    q_qkv: Vec<i128>,
    q_z: Vec<i128>,
    q_out: Vec<i128>,
    q_gate: Vec<i128>,
    q_up: Vec<i128>,
    q_down: Vec<i128>,
    ln_in: Vec<i128>,
    ln_post: Vec<i128>,
    norm_w: Vec<i128>,
}

impl PlanR {
    pub fn new(plan: &Plan) -> Self {
        assert!(plan.secret.is_none(), "the ring-generic block takes public weights (mode a)");
        let ints = |v: &[u64]| -> Vec<i128> { v.iter().map(|&x| fp_signed(x)).collect() };
        Self {
            q_qkv: ints(&plan.qkv.q),
            q_z: ints(&plan.z.q),
            q_out: ints(&plan.out.q),
            q_gate: ints(&plan.gate.q),
            q_up: ints(&plan.up.q),
            q_down: ints(&plan.down.q),
            ln_in: ints(&plan.ln_in),
            ln_post: ints(&plan.ln_post),
            norm_w: ints(&plan.norm_w),
        }
    }
}

fn rotate_r<R: Ring>(x: &Aw<R>, t: usize, signs: &[i8]) -> Aw<R> {
    x.lin(|v| linear::rotate::<Fp61>(v, t, signs, HADAMARD_BLOCK), |v| linear::rotate::<Fm61>(v, t, signs, HADAMARD_BLOCK))
}

fn gemm_r<R: Ring>(proj: &IntProj, q: &[i128], x: &Aw<R>, t: usize) -> Aw<R> {
    assert_eq!(proj.codes.len(), proj.n * proj.k, "the ring-generic block needs the public projection");
    x.lin(|v| linear::gemm::<Fp61>(&proj.codes, q, proj.n, proj.k, v, t), |v| linear::gemm::<Fm61>(&proj.codes, q, proj.n, proj.k, v, t))
}

fn dense_r<R: Ring>(x: &Aw<R>, t: usize, w: &[i64], rows: usize, cols: usize) -> Aw<R> {
    x.lin(|v| linear::dense::<Fp61>(v, t, w, rows, cols), |v| linear::dense::<Fm61>(v, t, w, rows, cols))
}

fn scale_cols_r<R: Ring>(x: &Aw<R>, w: &[i128]) -> Aw<R> {
    x.lin(|v| linear::scale_cols::<Fp61>(v, w), |v| linear::scale_cols::<Fm61>(v, w))
}

fn row_sums_r<R: Ring>(x: &Aw<R>, group: usize) -> Aw<R> {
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

fn tally<R: Ring>(p: &Party, op: &'static str, n: usize, words: usize) {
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
fn tv<R: Ring>(p: &mut Party, x: &Aw<R>, vb: u32, s: u32) -> Aw<R> {
    tvd(p, x, vb, s, None)
}

/// `layer.rs`'s `tvd`: [`tv`] with the dealer fixed.
fn tvd<R: Ring>(p: &mut Party, x: &Aw<R>, vb: u32, s: u32, d: Option<usize>) -> Aw<R> {
    if s == 0 {
        return x.clone();
    }
    tally::<R>(p, "trunc", x.len(), 5 * x.len());
    R::trunc(p, x, vb, s, d)
}

/// `layer::rsqrt_wide`: spline initial guess, then Newton steps `y <- y (3 - w y^2) / 2`.
pub fn rsqrt_wide_r<R: BlockRing>(p: &mut Party, s: &RsqrtSite, w: &Aw<R>) -> Aw<R> {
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

/// [`super::layer::run_block_tree`]'s default Mode A path over ring `R` (module doc): `x0` at `2^24` (`t x D`), `trace`
/// opens the named intermediates to the client in `R`'s encoding.
pub fn run_block_tree_r<R: BlockRing>(p: &mut Party, plan: &Plan, pr: &PlanR, x0: &Aw<R>, anc: &Ancestry, trace: bool) -> Aw<R> {
    assert!(plan.secret.is_none() && !plan.fold_norm && plan.norm_defer_in.is_none(), "the ring-generic block covers mode a without --fold-norm and --norm-defer-in");
    let t = anc.parents.len();
    assert_eq!(x0.len(), t * D);
    let tr = |p: &mut Party, name: &str, frac: u32, v: &Aw<R>| {
        if trace {
            p.open_to_client_r::<R>(name, frac, &v.v);
        }
    };
    // ---- input RMSNorm ----
    p.stage("rmsnorm_in");
    let sq = square(p, x0);
    let ss = row_sums_r(&sq, D);
    let w = p.add_const_r(&ss, R::from_i128(qi(D as f64 * EPS, 2 * FX)));
    let y = rsqrt_wide_r(p, &plan.rs_in, &w);
    let prd = mul_rows(p, x0, &y, D); // 2^(24+20)
    let prd = scale_cols_r(&prd, &pr.ln_in); // 2^52
    let xn1 = tv(p, &prd, 58, 44 + FNW - FN);
    tr(p, "xn1", FN, &xn1);

    // ---- projections (local) ----
    p.stage("linear_gdn_in");
    let xr = rotate_r(&xn1, t, &plan.qkv.signs);
    let mut qkv = gemm_r(&plan.qkv, &pr.q_qkv, &xr, t); // 2^37
    if p.fire("linear") {
        qkv.v[0] = R::add(qkv.v[0], R::from_i128(TAMPER_DELTA as i128));
    }
    let xz = if plan.z.signs == plan.qkv.signs { xr } else { rotate_r(&xn1, t, &plan.z.signs) };
    let z = gemm_r(&plan.z, &pr.q_z, &xz, t);
    let a = dense_r(&xn1, t, &plan.wa, NV, D); // 2^32
    let b = dense_r(&xn1, t, &plan.wb, NV, D);
    tr(p, "qkv", FN + FROT + FQ, &qkv);
    // conv1d (causal, depthwise), 2^49
    let conv = qkv.lin(|v| conv1d::<Fp61>(v, t, &plan.conv, anc), |v| conv1d::<Fm61>(v, t, &plan.conv, anc));
    p.stage("silu_conv");
    let t64 = [plan.silu64.clone()];
    let cfrac = FN + FROT + FQ + FCW;
    let conv_act = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: cfrac, val_bits: cfrac + 6 }, &conv, 16, 7);
    tr(p, "conv_act", 16, &conv_act);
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
        m: prd.m.iter().enumerate().map(|(i, &e)| R::mul(e, if (i % (2 * KEY_DIM)) < KEY_DIM { qscale } else { kscale })).collect(),
    }; // 2^48
    let qkn = tv(p, &prd, 49, 24);
    tr(p, "qkn", 24, &qkn);

    // ---- gates ----
    p.stage("gates_beta_g");
    let tsg = [plan.sigmoid.clone()];
    let beta = spline_to(p, &SplineSpec { tables: &tsg, tab_of: None, in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &b, 24, 1);
    let tab_of: Vec<u16> = (0..t * NV).map(|i| (i % NV) as u16).collect();
    let g = spline_to(p, &SplineSpec { tables: &plan.gtabs, tab_of: Some(&tab_of), in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &a, 20, 6);
    tr(p, "beta", 24, &beta);
    tr(p, "g", 20, &g);

    // ---- decay matrix Gamma_ts = exp(c_t - c_s), s a strict ancestor of t ----
    p.stage("decay_exp");
    let np = anc.pairs.len();
    let dlt = g.lin(|v| decay_dlt::<Fp61>(v, t, anc), |v| decay_dlt::<Fm61>(v, t, anc));
    if p.checks.range {
        // range_check_rns_split(w, 32, 2): trunc_rns (5), 7-root power tuples (4 * 7 - 2 = 26 dealt), their opening (7).
        tally::<R>(p, "window_check", dlt.len(), 38 * dlt.len());
    }
    R::decay_window(p, &dlt);
    let texp = [plan.exp.clone()];
    // in_frac 23 reads the 2^20-scaled dlt as dlt / 8.
    let mut gam = spline_to(p, &SplineSpec { tables: &texp, tab_of: None, in_frac: 23, val_bits: 33 }, &dlt, 24, 2);
    for _ in 0..3 {
        // 2^48; |.| < 2^8 for any dlt < 4 (exp(dlt / 8)^8 <= e^4 < 2^6).
        let sq = square(p, &gam);
        gam = tv(p, &sq, 56, 24);
    }
    let pair_idx = |h: usize, ti: usize, si: usize| h * np + anc.pidx[ti * t + si];

    // ---- GDN core (dealer 0 for the pair-held matrix work) ----
    p.stage("gdn_gram");
    const D0: usize = 0;
    tally::<R>(p, "to_pair", qkn.len(), 2 * qkn.len());
    let qkp = p.to_pair_r(&qkn, D0);
    let heads = |off: usize| -> Vec<Aw<R>> {
        (0..NK).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * KEY_DIM + off + h * HD..r * 2 * KEY_DIM + off + (h + 1) * HD).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(KEY_DIM));
    let kt: Vec<Aw<R>> = kh.iter().map(|m| m.gather(&(0..HD * t).map(|i| (i % t) * HD + i / t).collect::<Vec<_>>())).collect();
    let mm_words = |gram: bool| NK * (2 * t * t + t * HD + if gram { 0 } else { HD * t } + t * t + 2 * (2 * t * HD + if gram { 0 } else { HD * t }));
    tally::<R>(p, "matmul", NK * t * t, mm_words(true));
    let kk = p.matmul_pair_r(D0, &kh, &kh, t, HD, t, true);
    tally::<R>(p, "matmul", NK * t * t, mm_words(false));
    let qkm = p.matmul_pair_r(D0, &qh, &kt, t, HD, t, false);
    let mut flat = Aw::<R>::default();
    for x in kk.iter().chain(qkm.iter()) {
        flat.extend(x);
    }
    let flat = tvd(p, &flat, 49, 24, Some(D0)); // 2^24
    let (kk24, qk24) = (flat.range(0..NK * t * t), flat.range(NK * t * t..flat.len()));
    tr(p, "qk24", 24, &qk24);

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
    // The forward substitution reads pair-held inputs. At Fp61 the truncations above already are (dealer D0); at Zm their
    // outputs are three-way and D0 hands its shares of all four over in one message.
    let diag_idx: Vec<usize> = (0..NK).flat_map(|kh_| (0..t).map(move |ti| kh_ * t * t + ti * t + ti)).collect();
    let mut cat = lb.clone();
    for x in [&pq, &bv, &qk24.gather(&diag_idx)] {
        cat.extend(x);
    }
    tally::<R>(p, "to_pair", cat.len(), if R::BYTES == 16 { 2 * cat.len() } else { 0 });
    let cat = R::pair_held(p, &cat, D0);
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
            (pmat[h].v[ti * t + ti], pmat[h].m[ti * t + ti]) = (R::mul(qkd.v[di], sixteen), R::mul(qkd.m[di], sixteen));
            for j in 0..HD {
                let bi = ti * VAL_DIM + h * HD + j;
                (bvh[h].v[ti * HD + j], bvh[h].m[ti * HD + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    p.stage("gdn_forward_sub");
    {
        // Dealt C, C' and MACs of A, A', B, C, C'; the four opened blocks each way; per step a truncation and a three-way
        // opening of h hd elements (five words each); the core's truncation.
        let (tt, thd) = (t * t, t * HD);
        tally::<R>(p, "forward_sub", NV * thd, NV * (7 * thd + 2 * tt) + 8 * NV * tt + t * 10 * NV * HD + 5 * NV * thd);
    }
    let core_h = p.gdn_forward_sub_r(D0, &lmat, &pmat, &bvh, t, HD, 24, 28, 22, 22, 6, 3);
    let mut core = Aw::<R>::zeros(t * VAL_DIM);
    for h in 0..NV {
        for ti in 0..t {
            core.v[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&core_h[h].v[ti * HD..(ti + 1) * HD]);
            core.m[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&core_h[h].m[ti * HD..(ti + 1) * HD]);
        }
    }
    tr(p, "core", 22, &core);

    // ---- gated RMSNorm ----
    p.stage("gated_norm");
    let sq = square(p, &core); // 2^44
    let ss = row_sums_r(&sq, HD);
    let w = p.add_const_r(&ss, R::from_i128(qi(HD as f64 * EPS, 44)));
    let y = rsqrt_wide_r(p, &plan.rs_g, &w); // 2^20
    let o = mul_rows(p, &core, &y, HD); // 2^42
    let o = scale_cols_r(&o, &pr.norm_w); // 2^52
    let o = tv(p, &o, 56, 32); // 2^20
    let sz = spline_to(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 6 }, &z, 20, 7);
    let gated = mul(p, &o, &sz); // 2^40
    let gated = tv(p, &gated, 49, 20);
    tr(p, "gated", 20, &gated);

    // ---- out_proj + residual ----
    p.stage("out_proj");
    let gr = rotate_r(&gated, t, &plan.out.signs); // 2^25
    let attn = gemm_r(&plan.out, &pr.q_out, &gr, t); // 2^41
    let attn24 = tv(p, &attn, 47, 17);
    let h1 = x0.add(&attn24);
    tr(p, "attn", 24, &attn24);
    tr(p, "h1", 24, &h1);

    // ---- post RMSNorm ----
    p.stage("rmsnorm_post");
    let h20 = tv(p, &h1, 30, 4);
    let sq = square(p, &h20); // 2^40
    let ss = row_sums_r(&sq, D);
    let w = p.add_const_r(&ss, R::from_i128(qi(D as f64 * EPS, 40)));
    let y = rsqrt_wide_r(p, &plan.rs_post, &w); // 2^24
    let prd = mul_rows(p, &h20, &y, D); // 2^44
    let prd = scale_cols_r(&prd, &pr.ln_post); // 2^52
    let xn2 = tv(p, &prd, 55, 52 - FN);
    tr(p, "xn2", FN, &xn2);

    // ---- SwiGLU MLP ----
    p.stage("linear_mlp_gate_up");
    let xr2 = rotate_r(&xn2, t, &plan.gate.signs);
    let gt = gemm_r(&plan.gate, &pr.q_gate, &xr2, t); // 2^37
    let upv = gemm_r(&plan.up, &pr.q_up, &xr2, t);
    tr(p, "gate", FN + FROT + FQ, &gt);
    p.stage("silu_mlp");
    let t16 = [plan.silu16.clone()];
    let sg = spline_to(p, &SplineSpec { tables: &t16, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 4 }, &gt, 20, 5);
    let up24 = tv(p, &upv, 37 + 5, 13);
    let act = mul(p, &sg, &up24); // 2^44
    let act = tv(p, &act, 49, 24); // 2^20
    tr(p, "act", 20, &act);
    p.stage("linear_mlp_down");
    let ar = rotate_r(&act, t, &plan.down.signs); // 2^25
    let dn = gemm_r(&plan.down, &pr.q_down, &ar, t); // 2^41
    p.stage("residual_out");
    let dn24 = tv(p, &dn, 47, 17);
    tr(p, "down", 24, &dn24);
    let y = h1.add(&dn24);
    p.stage("done");
    y
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::net::Stream;

    /// The plane-generic GEMM at `Fp61` is `IntProj::gemm`, on random field shares (not small integers: every share entry
    /// uses all eight byte planes), with signed group scales.
    #[test]
    fn plane_gemm_at_fp61_is_intproj_gemm() {
        let (n, k, t) = (37, 2 * dark_pouw::bonsai_ternary_pouw::GROUP, 3);
        let mut s = Stream::new(&[5u8; 32], "test/gemm", 0);
        let qint: Vec<i128> = (0..n * k / dark_pouw::bonsai_ternary_pouw::GROUP).map(|_| s.below(1 << 17) as i128 - (1 << 16)).collect();
        let proj = IntProj { codes: (0..n * k).map(|_| s.below(3) as i8 - 1).collect(), q: qint.iter().map(|&v| fp_from_i128(v)).collect(), signs: vec![1; k], n, k };
        let x = s.fps(t * k);
        assert_eq!(linear::gemm::<Fp61>(&proj.codes, &qint, n, k, &x, t), proj.gemm(&x, t));
        let signs: Vec<i8> = (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect();
        assert_eq!(linear::rotate::<Fp61>(&x, t, &signs, HADAMARD_BLOCK), super::super::layer::rotate(&x, t, &signs));
    }
}
