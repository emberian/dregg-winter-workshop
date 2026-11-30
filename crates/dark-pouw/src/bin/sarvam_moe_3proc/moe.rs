//! The MoE layer on three custodians: router, top-k, and the routed experts behind a selectable [`ExpertAccess`].
//!
//! Input: the post-attention RMSNorm output `x` (`t x d`, authenticated, at `2^FX`). Output: `routed + shared` (`t x d`,
//! authenticated, at `2^FY`), the MoE block's contribution to the residual stream (Sarvam-30B `SarvamMoESparseMoeBlock`
//! with `n_group = 1`).
//!
//! ## Router (common to every strategy, [`route`])
//! `l = W_r x` (local, public `W_r`), `s = sigmoid(l)` (verified spline, `2^FS`), `c = s + bias` (public bias, selection
//! only), `O = top-k(c)` by [`gates::topk_tournament`] (secret one-hot rows, exact), `w_i = sum_e O_ie s_e`,
//! `g_i = 2.5 w_i / sum_i w_i` with `1 / sum` from the verified Newton rsqrt squared (public precondition
//! `sum >= 2^-ROUTE_SUM_MIN_LOG2`).
//!
//! ## Strategies ([`ExpertAccess::routed`], all return `sum_i g_i W_down_(e_i) SwiGLU(W_gu_(e_i) x)` at `2^(FA + FW)`)
//! - [`Leaky`]: opens `O` to every custodian (the routing leaks) and evaluates the `k` selected experts locally.
//! - [`Dense`]: evaluates every expert, SwiGLU on `E f` elements per token, combines with `c_e = sum_i O_ie g_i`.
//! - [`Dlsn`] (dense linear, sparse nonlinear): every expert's gate and up pre-activations are computed locally on a
//!   replicated copy of `x` (`G_t`, `E x 2f`); the selection `O_t G_t` (`k x 2f`) is a product of replicated `O` and
//!   `G` with one `auth3`, checked by [`check::LinCheck`] against the authenticated `O` and `x`; SwiGLU on `k` rows; the
//!   scatter `S_t = O_t^T diag(g) H_t` (`E x f`) is a replicated product checked by `rep::ProdCheck`; the down
//!   projection over all experts is local. Optionally restricted to a public expert subset (used by [`Union`]).
//! - [`Union`] (batch-union routing): opens the union `U` of the batch's selected experts (an exact `[n_e >= 1]` gate
//!   on the selection counts, then one opening) and runs [`Dlsn`] over `U` only.

use super::check::{bilin_into, LinCheck};
use super::gates::{int_table, topk_tournament, CmpTables};
use super::mpc::{fp_from_i128, Au, Party, SplineSpec};
use super::ops::Rsqrt;
use super::rep::{local_product, replicate, transpose, vadd, Item, Layout, ProdCheck, Rep, RepSeeds};
use super::weights::{MoeWeights, QMat};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, P61};
use dark_nonlin::vec_spline3pc::VecSplineTable;

/// Input `x` fraction bits.
pub const FX: u32 = 16;
/// Weight fraction bits (experts, shared expert, router).
pub const FW: u32 = 20;
/// Projection outputs (`W x`).
pub const FG: u32 = FX + FW;
/// Router scores and bias.
pub const FS: u32 = 16;
/// Activations (`silu`, `up`, `act`, weighted rows) and gate weights.
pub const FA: u32 = 20;
/// Output.
pub const FY: u32 = 24;

/// Public magnitude bounds (integer bits of the real value): violating one aborts in a range check.
#[derive(Clone, Copy, Debug)]
pub struct Bounds {
    /// `|l| < 2^logit` (router logits; the sigmoid table covers `[-32, 32)`)
    pub logit: u32,
    /// `|gate| < 2^gate` (the SiLU table covers `[-64, 64)`)
    pub gate: u32,
    pub up: u32,
    pub act: u32,
    pub hw: u32,
    pub y: u32,
}

impl Default for Bounds {
    fn default() -> Self {
        Self { logit: 5, gate: 6, up: 7, act: 13, hw: 15, y: 12 }
    }
}

/// `sum_i w_i >= 2^-ROUTE_SUM_MIN_LOG2` is the router normalizer's public precondition.
pub const ROUTE_SUM_MIN_LOG2: u32 = 7;
/// Amount the tournament lowers a selected score by (real units): larger than any score spread (sigmoid in `[0, 1]`
/// plus a bias spread below 1).
pub const TOPK_BIG: f64 = 2.0;

/// Spline tables, built once per custodian.
pub struct Tables {
    pub sigmoid: [VecSplineTable; 1],
    pub silu: [VecSplineTable; 1],
    pub cmp: CmpTables,
    /// `[v >= 1]` on doubled counts (`Union`)
    pub nonzero: [VecSplineTable; 1],
}

impl Tables {
    /// The SiLU table covers `[-2^b.gate, 2^b.gate)` with 256 quadratic buckets; the sigmoid table `[-32, 32)`.
    pub fn new(b: &Bounds) -> Self {
        let g = (1u64 << b.gate) as f64;
        assert!(b.logit <= 5, "the sigmoid table covers |logit| < 32");
        Self {
            sigmoid: [VecSplineTable::quad256(-32.0, 64.0, sigmoid)],
            silu: [VecSplineTable::quad256(-g, 2.0 * g, silu)],
            cmp: CmpTables::new(),
            nonzero: [int_table(-2048, |v| (v >= 1) as i64)],
        }
    }
}

pub fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

pub fn silu(x: f64) -> f64 {
    x * sigmoid(x)
}

// ---------------------------------------------------------------------------------------------------------------
// Local linear algebra with public integer weights
// ---------------------------------------------------------------------------------------------------------------

fn to_fp(acc: i128) -> u64 {
    let r = acc.rem_euclid(P61 as i128);
    r as u64
}

/// `out[r][j] = sum_c w[j][c] x[r][c]` for public `w` (`rows x d`) and field `x` (`t x d`), over `Fp61`. Exact: each
/// term is below `2^(61 + 31)`, so an `i128` accumulator holds `2^35` of them.
pub fn gemm_pub(w: &[i32], rows: usize, d: usize, x: &[u64], t: usize) -> Vec<u64> {
    assert_eq!(w.len(), rows * d);
    assert_eq!(x.len(), t * d);
    const RB: usize = 64;
    let blocks = rows.div_ceil(RB);
    let parts = dark_pouw::par::par_map(blocks * t, |bi| {
        let (r, b) = (bi / blocks, bi % blocks);
        let xr = &x[r * d..(r + 1) * d];
        let hi = ((b + 1) * RB).min(rows);
        (b * RB..hi)
            .map(|j| {
                let wr = &w[j * d..(j + 1) * d];
                let mut acc: i128 = 0;
                for c in 0..d {
                    acc += wr[c] as i128 * xr[c] as i128;
                }
                to_fp(acc)
            })
            .collect::<Vec<u64>>()
    });
    let mut out = Vec::with_capacity(t * rows);
    for p in parts {
        out.extend(p);
    }
    out
}

/// [`gemm_pub`] on value and MAC shares.
pub fn gemm_au(w: &[i32], rows: usize, d: usize, x: &Au, t: usize) -> Au {
    Au { v: gemm_pub(w, rows, d, &x.v, t), m: gemm_pub(w, rows, d, &x.m, t) }
}

/// `sum_c lut[codes[c]] x[c]` exactly, as an `i128`, for field elements `x` (`< 2^61`) and table entries
/// `|lut| < 2^wbits`: each `x` is split into 32-bit halves, and each half's products are summed in an `i64` over runs of
/// `2^(62 - 32 - wbits)` terms (`|sum| < 2^62`) before they are folded into the `i128`. Two `i64` multiply-adds per
/// term instead of one `i128` multiply.
#[inline]
pub fn dot_q_split(codes: &[u8], lut: &[i32; 256], x: &[u64], wbits: u32) -> i128 {
    assert!(wbits <= 29, "dot_q_split: table entries need {wbits} bits");
    let run = 1usize << (30 - wbits);
    let mut total: i128 = 0;
    for (cc, xc) in codes.chunks(run).zip(x.chunks(run)) {
        let (mut lo, mut hi) = (0i64, 0i64);
        for (&q, &xv) in cc.iter().zip(xc) {
            let w = lut[q as usize] as i64;
            lo += w * (xv & 0xFFFF_FFFF) as i64;
            hi += w * (xv >> 32) as i64;
        }
        total += ((hi as i128) << 32) + lo as i128;
    }
    total
}

/// Bits of the largest table entry of a [`QMat`] (`|lut| < 2^bits`).
pub fn qmat_bits(m: &QMat) -> u32 {
    let mx = m.luts.iter().flat_map(|l| l.iter()).map(|&v| v.unsigned_abs()).max().unwrap_or(0) as u64;
    64 - mx.leading_zeros()
}

/// `out[r][j] = sum_c W[rows[j], c] x[r][c]` for the listed rows of a [`QMat`] and field `x` (`t x cols`), exact
/// ([`dot_q_split`]).
pub fn gemm_q(m: &QMat, rows: &[usize], x: &[u64], t: usize) -> Vec<u64> {
    let c = m.cols;
    assert_eq!(x.len(), t * c);
    const RB: usize = 64;
    let n = rows.len();
    let wb = qmat_bits(m);
    let blocks = n.div_ceil(RB);
    let parts = dark_pouw::par::par_map(blocks * t, |bi| {
        let (r, b) = (bi / blocks, bi % blocks);
        let xr = &x[r * c..(r + 1) * c];
        let hi = ((b + 1) * RB).min(n);
        rows[b * RB..hi]
            .iter()
            .map(|&row| {
                let (codes, lut) = m.row(row);
                to_fp(dot_q_split(codes, lut, xr, wb))
            })
            .collect::<Vec<u64>>()
    });
    let mut out = Vec::with_capacity(t * n);
    for p in parts {
        out.extend(p);
    }
    out
}

/// [`gemm_q`] on value and MAC shares.
pub fn gemm_q_au(m: &QMat, rows: &[usize], x: &Au, t: usize) -> Au {
    Au { v: gemm_q(m, rows, &x.v, t), m: gemm_q(m, rows, &x.m, t) }
}

/// The gate and up rows of the experts `cols`, in order (`cols.len() 2f` row indices of `w.gate_up`).
pub fn gu_rows(w: &MoeWeights, cols: &[usize]) -> Vec<usize> {
    let f2 = 2 * w.sh.f;
    cols.iter().flat_map(|&x| x * f2..(x + 1) * f2).collect()
}

/// `y_t = sum_(i < u) W_down_(cols[i]) s_t[i]` for `s` (`t x u x f`): `t x d`, over value and MAC shares.
pub fn down_sum_au(w: &MoeWeights, cols: &[usize], s: &Au, t: usize) -> Au {
    let (d, f) = (w.sh.d, w.sh.f);
    let u = cols.len();
    assert_eq!(s.len(), t * u * f);
    let wb = qmat_bits(&w.down);
    let one = |v: &[u64]| -> Vec<u64> {
        let rows = dark_pouw::par::par_map(t * d, |q| {
            let (r, j) = (q / d, q % d);
            let mut acc: i128 = 0;
            for (i, &x) in cols.iter().enumerate() {
                let (codes, lut) = w.down.row(x * d + j);
                acc += dot_q_split(codes, lut, &v[(r * u + i) * f..(r * u + i + 1) * f], wb);
            }
            to_fp(acc)
        });
        rows
    };
    Au { v: one(&s.v), m: one(&s.m) }
}

/// `sum_j r_j W[rows[j], :]` for public rows of a [`QMat`] and field `r`: `cols` entries. As [`dot_q_split`]: each
/// `r_j` in 32-bit halves, `i64` column sums over runs of `2^(30 - wbits)` rows folded into `i128`. Columns in parallel
/// blocks.
fn qt_r(m: &QMat, rows: &[usize], r: &[u64]) -> Vec<u64> {
    let wb = qmat_bits(m);
    assert!(wb <= 29);
    let run = 1usize << (30 - wb);
    const CB: usize = 512;
    let parts = dark_pouw::par::par_map(m.cols.div_ceil(CB), |bi| {
        let (c0, c1) = (bi * CB, ((bi + 1) * CB).min(m.cols));
        let mut tot = vec![0i128; c1 - c0];
        for (rr, rv) in rows.chunks(run).zip(r.chunks(run)) {
            let mut lo = vec![0i64; c1 - c0];
            let mut hi = vec![0i64; c1 - c0];
            for (&row, &rj) in rr.iter().zip(rv) {
                let (rl, rh) = ((rj & 0xFFFF_FFFF) as i64, (rj >> 32) as i64);
                let (codes, lut) = m.row(row);
                for (c, &q) in codes[c0..c1].iter().enumerate() {
                    let wv = lut[q as usize] as i64;
                    lo[c] += wv * rl;
                    hi[c] += wv * rh;
                }
            }
            for c in 0..c1 - c0 {
                tot[c] += ((hi[c] as i128) << 32) + lo[c] as i128;
            }
        }
        tot.into_iter().map(to_fp).collect::<Vec<u64>>()
    });
    parts.concat()
}

fn dot_fp(a: &[u64], b: &[u64]) -> u64 {
    let mut res = 0u64;
    for c0 in (0..a.len()).step_by(32) {
        let acc: u128 = (c0..(c0 + 32).min(a.len())).map(|c| a[c] as u128 * b[c] as u128).sum();
        res = fp61_add(res, fp61_reduce128(acc));
    }
    res
}

fn scale_au(x: &Au, c: u64) -> Au {
    x.lin(|v| v.iter().map(|&a| fp61_mul(a, c)).collect())
}

/// Row sums of groups of `g`.
fn group_sums(x: &Au, g: usize) -> Au {
    x.lin(|v| v.chunks_exact(g).map(|c| c.iter().fold(0, |s, &a| fp61_add(s, a))).collect())
}

/// Verified truncation by `s` of `|x| < 2^vb`.
fn tv(p: &mut Party, x: &Au, vb: u32, s: u32) -> Au {
    if s == 0 || x.len() == 0 {
        x.clone()
    } else {
        p.trunc_v(x, vb, s, true, None)
    }
}

thread_local! {
    /// Calls of [`open_all`] by this thread (the tests' count of routing openings).
    pub static OPEN_ALL_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// Every custodian learns the value of `x` (two MAC-checked pair openings, flushed before return).
pub fn open_all(p: &mut Party, x: &Au) -> Vec<u64> {
    OPEN_ALL_CALLS.with(|c| c.set(c.get() + 1));
    let a = p.to_pair(x, 0);
    let v1 = p.open_pair(0, &a, "open_all");
    let b = p.to_pair(x, 1);
    let v2 = p.open_pair(1, &b, "open_all");
    p.flush();
    match p.id {
        0 => v2,
        1 => v1,
        _ => {
            assert_eq!(v1, v2, "custodian 2: the two openings of the same value differ");
            v1
        }
    }
}

// ---------------------------------------------------------------------------------------------------------------
// Router
// ---------------------------------------------------------------------------------------------------------------

/// The router's secret outputs.
pub struct Routing {
    /// one-hot rows, `t x k x e`, exactly 0/1
    pub o: Au,
    /// gate weights `g_i`, `t x k`, at `2^FA`
    pub g: Au,
}

pub fn route(p: &mut Party, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, t: usize) -> Routing {
    let sh = w.sh;
    let (d, e, k) = (sh.d, sh.e, sh.k);
    p.stage("router_logits");
    let l = gemm_au(&w.router, e, d, x, t); // 2^FG
    p.stage("router_sigmoid");
    let spec = SplineSpec { tables: &tabs.sigmoid, tab_of: None, in_frac: FG, val_bits: FG + b.logit };
    let s = p.spline_to_v(&spec, &l, FS, 1); // [0, 1] at 2^FS
    let bias: Vec<u64> = (0..t * e).map(|i| fp_from_i128(w.bias[i % e] as i128)).collect();
    let c = p.add_public_vec(&s, &bias);
    p.stage("router_topk");
    let big = (TOPK_BIG * (1u64 << FS) as f64) as i64;
    // greater()'s domain, from public bounds: a score is a verified sigmoid-table output (in [0, 1] up to one output
    // ulp), the bias is public, and a selected score is lowered by `big`. Every compared difference is at most
    // 2^FS + 2 + (bias spread) + big, so |delta| <= 2 (that) + 1.
    let (bmin, bmax) = (*w.bias.iter().min().unwrap(), *w.bias.iter().max().unwrap());
    let spread = (1i64 << FS) + 2 + (bmax - bmin) + big;
    assert!(2 * spread + 1 <= super::gates::CMP_DELTA_MAX, "router: score spread {spread} leaves greater()'s domain");
    assert!(big > (1i64 << FS) + 2 + (bmax - bmin), "router: TOPK_BIG must exceed the score spread");
    let o = topk_tournament(p, &tabs.cmp, &c, t, e, k, big);
    p.stage("router_weights");
    // w_i = sum_e O_ie s_e
    let map: Vec<u32> = (0..t * k * e).map(|i| ((i / (k * e)) * e + i % e) as u32).collect();
    let ws = p.mul_map(&o, &s, &map);
    let wr = group_sums(&ws, e); // t x k at 2^FS
    let sum = group_sums(&wr, k); // t at 2^FS
    // v = sum / 8 at 2^(FS + 3) is the rsqrt's input; 1 / v = y^2
    let rs = Rsqrt::new(FS + 3, ROUTE_SUM_MIN_LOG2 + 3);
    let y = rs.eval(p, &sum);
    let sq = p.square(&y);
    let inv = tv(p, &sq, 2 * rs.fy + 2 * rs.y_int + 1, 2 * rs.fy - FA); // 1 / v at 2^FA
    let pr = p.mul_rows(&wr, &inv, k); // w / v at 2^(FS + FA), at most 8 (w <= sum = 8 v)
    // g = (scale16 / 16) w / sum = scale16 (w / v) / 128, at 2^FA: scale16 pr / 2^(FS + 7)
    let prs = scale_au(&pr, w.scale16 as u64);
    let g = tv(p, &prs, FS + FA + 3 + 64 - (w.scale16 as u64).leading_zeros(), FS + 7);
    Routing { o, g }
}

// ---------------------------------------------------------------------------------------------------------------
// Shared expert tail
// ---------------------------------------------------------------------------------------------------------------

/// SwiGLU of `gate`, `up` (both at `2^FG`) -> `act` at `2^FA`.
pub fn swiglu(p: &mut Party, tabs: &Tables, b: &Bounds, gate: &Au, up: &Au) -> Au {
    let spec = SplineSpec { tables: &tabs.silu, tab_of: None, in_frac: FG, val_bits: FG + b.gate };
    let sg = p.spline_to_v(&spec, gate, FA, b.gate + 1);
    let u = tv(p, up, FG + b.up, FG - FA);
    let a = p.mul(&sg, &u); // 2^(2 FA)
    tv(p, &a, 2 * FA + b.act, FA)
}

/// `act` rows (`n x f`) times their gate weight (`n`), at `2^FA`.
pub fn weigh(p: &mut Party, b: &Bounds, act: &Au, g: &Au, f: usize) -> Au {
    let pr = p.mul_rows(act, g, f);
    tv(p, &pr, 2 * FA + b.hw, FA)
}

/// Split `n x 2f` rows into gate and up halves.
pub fn split_gu(z: &Au, n: usize, f: usize) -> (Au, Au) {
    let gi: Vec<usize> = (0..n).flat_map(|r| (0..f).map(move |j| r * 2 * f + j)).collect();
    let ui: Vec<usize> = gi.iter().map(|&i| i + f).collect();
    (z.gather(&gi), z.gather(&ui))
}

// ---------------------------------------------------------------------------------------------------------------
// Strategies
// ---------------------------------------------------------------------------------------------------------------

/// What a strategy did that the client should see in the report.
#[derive(Default, Debug, Clone)]
pub struct AccessReport {
    /// experts each custodian learned were used (Leaky: per token; Union: the union), as opened
    pub opened_experts: Vec<Vec<usize>>,
    /// products checked by Freivalds tests
    pub checked: usize,
}

pub trait ExpertAccess {
    fn name(&self) -> &'static str;
    /// `sum_i g_i W_down_(e_i) SwiGLU(W_gu_(e_i) x)` for every token (`t x d` at `2^(FA + FW)`).
    fn routed(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport);
}

/// The Amdahl stub: the routed experts' output is zero (no traffic, no work), so a run measures everything else.
pub struct Stub;

impl ExpertAccess for Stub {
    fn name(&self) -> &'static str {
        "stub"
    }
    fn routed(&mut self, _p: &mut Party, _seeds: &mut RepSeeds, _tabs: &Tables, w: &MoeWeights, _b: &Bounds, _x: &Au, _r: &Routing, t: usize) -> (Au, AccessReport) {
        (Au::zeros(t * w.sh.d), AccessReport::default())
    }
}

/// Opens the routing.
pub struct Leaky;

impl ExpertAccess for Leaky {
    fn name(&self) -> &'static str {
        "leaky"
    }
    fn routed(&mut self, p: &mut Party, _seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (d, f, e, k) = (sh.d, sh.f, sh.e, sh.k);
        p.stage("leaky_open");
        let ov = open_all(p, &r.o);
        let mut sel = vec![0usize; t * k];
        for (ri, s) in sel.iter_mut().enumerate() {
            let row = &ov[ri * e..(ri + 1) * e];
            let ones: Vec<usize> = (0..e).filter(|&j| row[j] == 1).collect();
            assert!(ones.len() == 1 && row.iter().all(|&v| v <= 1), "custodian {}: opened selection row {ri} is not one-hot", p.id);
            *s = ones[0];
        }
        p.stage("leaky_gate_up");
        // per (token, slot): the selected expert's 2f gate/up rows times x_t
        let mut z = Au { v: Vec::with_capacity(t * k * 2 * f), m: Vec::with_capacity(t * k * 2 * f) };
        for ti in 0..t {
            let xt = x.range(ti * d..(ti + 1) * d);
            for i in 0..k {
                let ex = sel[ti * k + i];
                z.extend(&gemm_q_au(&w.gate_up, &gu_rows(w, &[ex]), &xt, 1));
            }
        }
        p.stage("leaky_swiglu");
        let (gate, up) = split_gu(&z, t * k, f);
        let act = swiglu(p, tabs, b, &gate, &up);
        let hw = weigh(p, b, &act, &r.g, f);
        p.stage("leaky_down");
        let mut y = Au::zeros(t * d);
        for ti in 0..t {
            for i in 0..k {
                let ex = sel[ti * k + i];
                let h = hw.range((ti * k + i) * f..(ti * k + i + 1) * f);
                // W_down_ex (d x f) h
                let rows: Vec<usize> = (ex * d..(ex + 1) * d).collect();
                let yo = gemm_q_au(&w.down, &rows, &h, 1);
                for j in 0..d {
                    y.v[ti * d + j] = fp61_add(y.v[ti * d + j], yo.v[j]);
                    y.m[ti * d + j] = fp61_add(y.m[ti * d + j], yo.m[j]);
                }
            }
        }
        let opened = (0..t).map(|ti| sel[ti * k..(ti + 1) * k].to_vec()).collect();
        (y, AccessReport { opened_experts: opened, checked: 0 })
    }
}

/// Every expert, every SwiGLU.
pub struct Dense;

impl ExpertAccess for Dense {
    fn name(&self) -> &'static str {
        "dense"
    }
    fn routed(&mut self, p: &mut Party, _seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (f, e, k) = (sh.f, sh.e, sh.k);
        p.stage("dense_gate_up");
        let all: Vec<usize> = (0..e).collect();
        let z = gemm_q_au(&w.gate_up, &gu_rows(w, &all), x, t); // t x e x 2f
        p.stage("dense_swiglu");
        let (gate, up) = split_gu(&z, t * e, f);
        let act = swiglu(p, tabs, b, &gate, &up);
        // c_e = sum_i O_ie g_i
        let map: Vec<u32> = (0..t * k * e).map(|i| (i / e) as u32).collect();
        let og = p.mul_map(&r.o, &r.g, &map); // t x k x e
        let mut c = Au::zeros(t * e);
        for ti in 0..t {
            for i in 0..k {
                for j in 0..e {
                    let s = (ti * k + i) * e + j;
                    c.v[ti * e + j] = fp61_add(c.v[ti * e + j], og.v[s]);
                    c.m[ti * e + j] = fp61_add(c.m[ti * e + j], og.m[s]);
                }
            }
        }
        let hw = weigh(p, b, &act, &c, f); // t x e x f
        p.stage("dense_down");
        (down_sum_au(w, &all, &hw, t), AccessReport::default())
    }
}

/// Dense linear, sparse nonlinear; `cols`: the public expert subset it runs over (`None`: all).
pub struct Dlsn {
    pub cols: Option<Vec<usize>>,
}

impl Dlsn {
    /// The core: `cols` the experts it runs over (ascending), `o` the one-hot rows restricted to them.
    fn run(&self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, o: &Au, g: &Au, cols: &[usize], t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (d, f, k) = (sh.d, sh.f, sh.k);
        let u = cols.len();
        assert_eq!(o.len(), t * k * u);
        let rows = gu_rows(w, cols);
        // ---- selection O_t G_t ----
        p.stage("dlsn_select");
        let check = LinCheck::new(p, "moe/select");
        let xr = replicate(p, seeds, x, "x_forward", 1 << FX);
        let or = replicate(p, seeds, o, "onehot_forward", 1);
        let g_own = gemm_q(&w.gate_up, &rows, &xr.own, t);
        let g_next = gemm_q(&w.gate_up, &rows, &xr.next, t);
        let g_sum = vadd(&g_own, &g_next);
        let mut zl = Vec::with_capacity(t * k * 2 * f);
        let gw = u * 2 * f;
        for ti in 0..t {
            let ot = Rep { own: or.own[ti * k * u..(ti + 1) * k * u].to_vec(), next: or.next[ti * k * u..(ti + 1) * k * u].to_vec(), sum: or.sum[ti * k * u..(ti + 1) * k * u].to_vec() };
            let gt = Rep { own: g_own[ti * gw..(ti + 1) * gw].to_vec(), next: g_next[ti * gw..(ti + 1) * gw].to_vec(), sum: g_sum[ti * gw..(ti + 1) * gw].to_vec() };
            zl.extend(local_product(p, seeds, &ot, &gt, Layout::Rows, k, u, 2 * f, "select_local", 1 << FG, 0));
        }
        let z = p.auth3(&zl); // t x k x 2f at 2^FG
        p.stage("dlsn_select_check");
        // coins: s_t (k per token), then one r (2f) shared by every token
        let coin = check.reveal(p, t * k + 2 * f);
        let checked = if p.checks.freivalds {
            let r = &coin[t * k..];
            // M[c] = sum_j r_j W_c[j, :] over the 2f gate/up rows of expert c (u x d)
            let m: Vec<u64> = (0..u).flat_map(|c| qt_r(&w.gate_up, &rows[c * 2 * f..(c + 1) * 2 * f], r)).collect();
            let mut uu = Au::default();
            let mut ww = Au::default();
            let mut zs = Au::zeros(1);
            for ti in 0..t {
                let s = &coin[ti * k..(ti + 1) * k];
                let ot = o.range(ti * k * u..(ti + 1) * k * u);
                uu.v.extend(super::rep::vec_mat(s, &ot.v, k, u));
                uu.m.extend(super::rep::vec_mat(s, &ot.m, k, u));
                let xt = x.range(ti * d..(ti + 1) * d);
                ww.v.extend((0..u).map(|c| dot_fp(&m[c * d..(c + 1) * d], &xt.v)));
                ww.m.extend((0..u).map(|c| dot_fp(&m[c * d..(c + 1) * d], &xt.m)));
                let zt = z.range(ti * k * 2 * f..(ti + 1) * k * 2 * f);
                bilin_into(&mut zs.v[0], s, &zt.v, r, k, 2 * f);
                bilin_into(&mut zs.m[0], s, &zt.m, r, k, 2 * f);
            }
            LinCheck::finish(p, &uu, &ww, &zs) as usize * t
        } else {
            LinCheck::finish(p, &Au::default(), &Au::default(), &Au::zeros(1));
            0
        };
        // ---- SwiGLU on the k selected rows ----
        p.stage("dlsn_swiglu");
        let (gate, up) = split_gu(&z, t * k, f);
        let act = swiglu(p, tabs, b, &gate, &up);
        let hw = weigh(p, b, &act, g, f); // t x k x f
        // ---- scatter S_t = O_t^T hw_t ----
        p.stage("dlsn_scatter");
        let pc_coin = ProdCheck::new(p, "moe/scatter");
        let hr = replicate(p, seeds, &hw, "hw_forward", 1 << FA);
        let mut sl = Vec::with_capacity(t * u * f);
        for ti in 0..t {
            let ot = Rep { own: or.own[ti * k * u..(ti + 1) * k * u].to_vec(), next: or.next[ti * k * u..(ti + 1) * k * u].to_vec(), sum: or.sum[ti * k * u..(ti + 1) * k * u].to_vec() }.transpose(k, u);
            let ht = Rep { own: hr.own[ti * k * f..(ti + 1) * k * f].to_vec(), next: hr.next[ti * k * f..(ti + 1) * k * f].to_vec(), sum: hr.sum[ti * k * f..(ti + 1) * k * f].to_vec() };
            sl.extend(local_product(p, seeds, &ot, &ht, Layout::Rows, u, k, f, "scatter_local", 1 << FA, 0));
        }
        let s = p.auth3(&sl); // t x u x f at 2^FA
        p.stage("dlsn_scatter_check");
        let ots: Vec<Au> = (0..t).map(|ti| o.range(ti * k * u..(ti + 1) * k * u).lin(|v| transpose(v, k, u))).collect();
        let hts: Vec<Au> = (0..t).map(|ti| hw.range(ti * k * f..(ti + 1) * k * f)).collect();
        let mut pc = pc_coin;
        for ti in 0..t {
            pc.items.push(Item { x: &ots[ti], y: &hts[ti], layout: Layout::Rows, z: s.range(ti * u * f..(ti + 1) * u * f), m: u, k, n: f });
        }
        let checked2 = pc.verify(p);
        // ---- down projection over the subset (local) ----
        p.stage("dlsn_down");
        let y = down_sum_au(w, cols, &s, t);
        (y, AccessReport { opened_experts: Vec::new(), checked: checked + checked2 })
    }
}

impl ExpertAccess for Dlsn {
    fn name(&self) -> &'static str {
        "dlsn"
    }
    fn routed(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport) {
        let e = w.sh.e;
        let all: Vec<usize> = (0..e).collect();
        let cols = self.cols.clone().unwrap_or(all);
        let o = restrict_cols(&r.o, t * w.sh.k, e, &cols);
        self.run(p, seeds, tabs, w, b, x, &o, &r.g, &cols, t)
    }
}

/// `o` (`rows x e`) restricted to the columns `cols`.
fn restrict_cols(o: &Au, rows: usize, e: usize, cols: &[usize]) -> Au {
    let idx: Vec<usize> = (0..rows).flat_map(|r| cols.iter().map(move |&c| r * e + c)).collect();
    o.gather(&idx)
}

/// Opens the union of the batch's experts, then [`Dlsn`] over it.
pub struct Union;

impl ExpertAccess for Union {
    fn name(&self) -> &'static str {
        "union"
    }
    fn routed(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (e, k) = (sh.e, sh.k);
        p.stage("union_open");
        // n_e = sum over tokens and slots of O; [n_e >= 1] read on 2 n_e (exact under the one-tick shift)
        let mut n2 = Au::zeros(e);
        for row in 0..t * k {
            for j in 0..e {
                n2.v[j] = fp61_add(n2.v[j], fp61_mul(2, r.o.v[row * e + j]));
                n2.m[j] = fp61_add(n2.m[j], fp61_mul(2, r.o.m[row * e + j]));
            }
        }
        assert!(2 * t * k < 2048, "union: 2 t k must fit the count table");
        let spec = SplineSpec { tables: &tabs.nonzero, tab_of: None, in_frac: 0, val_bits: 11 };
        let ind = p.spline_v(&spec, &n2);
        let uv = open_all(p, &ind);
        assert!(uv.iter().all(|&v| v <= 1), "custodian {}: opened union indicator is not 0/1", p.id);
        let cols: Vec<usize> = (0..e).filter(|&j| uv[j] == 1).collect();
        let o = restrict_cols(&r.o, t * k, e, &cols);
        let (y, mut rep) = Dlsn { cols: Some(cols.clone()) }.run(p, seeds, tabs, w, b, x, &o, &r.g, &cols, t);
        rep.opened_experts = vec![cols];
        (y, rep)
    }
}

/// The layer: router, routed experts by `access`, shared expert, final truncation to `2^FY`.
pub fn moe_forward(p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, access: &mut dyn ExpertAccess, x: &Au, t: usize) -> (Au, AccessReport) {
    let sh = w.sh;
    let d = sh.d;
    let r = route(p, tabs, w, b, x, t);
    let (mut y, rep) = access.routed(p, seeds, tabs, w, b, x, &r, t);
    if sh.fs > 0 {
        p.stage("shared");
        let z = gemm_q_au(&w.sh_gate_up, &(0..2 * sh.fs).collect::<Vec<_>>(), x, t);
        let (gate, up) = split_gu(&z, t, sh.fs);
        let act = swiglu(p, tabs, b, &gate, &up);
        let ys = gemm_q_au(&w.sh_down, &(0..d).collect::<Vec<_>>(), &act, t);
        y = y.add(&ys);
    }
    p.stage("output");
    let out = tv(p, &y, FA + FW + b.y, FA + FW - FY);
    (out, rep)
}

/// DPF-PIR expert fetch: each selected expert's weight block is read by [`super::pir::pir_lookup`] at its secret index
/// `sum_e e O_ie` (an authenticated row of the `E x (2f d + d f)` expert table, from a local scan of every block), then
/// replicated (`k (3 f d)` elements per token, the reshare the cost model prices) so that the gate/up and down
/// products of a secret weight with a secret activation are local; each is checked by `rep::ProdCheck` against the
/// authenticated fetched block and activation. Lookups rotate over the three dealers. `E` must be a power of two.
pub struct PirExperts {
    pub own: super::net::Stream,
}

impl PirExperts {
    pub fn new(seed: [u8; 32]) -> Self {
        Self { own: super::net::Stream::new(&seed, "pir/own", 0) }
    }
}

impl ExpertAccess for PirExperts {
    fn name(&self) -> &'static str {
        "pir"
    }
    fn routed(&mut self, p: &mut Party, seeds: &mut RepSeeds, tabs: &Tables, w: &MoeWeights, b: &Bounds, x: &Au, r: &Routing, t: usize) -> (Au, AccessReport) {
        let sh = w.sh;
        let (d, f, e, k) = (sh.d, sh.f, sh.e, sh.k);
        assert!(e.is_power_of_two(), "pir: E must be a power of two");
        let n = e.trailing_zeros() as usize;
        let width = 3 * f * d;
        // index of slot (t, i): sum_e e O[t, i, e]
        let idx = r.o.lin(|v| v.chunks_exact(e).map(|row| row.iter().enumerate().fold(0u64, |acc, (j, &o)| fp61_add(acc, fp61_mul(j as u64, o)))).collect());
        let l = t * k;
        let mut blocks = Au { v: vec![0; l * width], m: vec![0; l * width] };
        for dealer in 0..3 {
            let sel: Vec<usize> = (0..l).filter(|q| q % 3 == dealer).collect();
            if sel.is_empty() {
                continue;
            }
            let (us, _) = super::pir::pir_select(p, n, &idx.gather(&sel), dealer, &mut self.own);
            if p.id == dealer {
                continue;
            }
            // the scan over the expert table, straight from the FP8 codes: block = sum_x u[x] [gate_up_x | down_x]
            for (z, &q) in sel.iter().enumerate() {
                let (bv, bm) = expert_scan(w, &us[z]);
                blocks.v[q * width..(q + 1) * width].copy_from_slice(&bv);
                blocks.m[q * width..(q + 1) * width].copy_from_slice(&bm);
            }
        }
        // ---- gate / up: W_gu_sel (2f x d) x_t ----
        p.stage("pir_gate_up");
        let gu_of = |q: usize| -> Au { blocks.range(q * width..q * width + 2 * f * d) };
        let dn_of = |q: usize| -> Au { blocks.range(q * width + 2 * f * d..(q + 1) * width) };
        let gus: Vec<Au> = (0..l).map(gu_of).collect();
        let xs: Vec<Au> = (0..t).map(|ti| x.range(ti * d..(ti + 1) * d)).collect();
        let mut pc = ProdCheck::new(p, "moe/pir-gate-up");
        let mut gu_all = Au::default();
        for g in &gus {
            gu_all.extend(g);
        }
        let wr = replicate(p, seeds, &gu_all, "pir_block_forward", 1 << FW);
        let xr = replicate(p, seeds, x, "x_forward", 1 << FX);
        let mut zl = Vec::with_capacity(l * 2 * f);
        for q in 0..l {
            let ti = q / k;
            let wq = wr.range(q * 2 * f * d..(q + 1) * 2 * f * d);
            let xq = xr.range(ti * d..(ti + 1) * d);
            zl.extend(local_product(p, seeds, &wq, &xq, Layout::Rows, 2 * f, d, 1, "pir_gate_up_local", 1 << FG, 0));
        }
        let z = p.auth3(&zl); // l x 2f at 2^FG
        for q in 0..l {
            pc.items.push(Item { x: &gus[q], y: &xs[q / k], layout: Layout::Rows, z: z.range(q * 2 * f..(q + 1) * 2 * f), m: 2 * f, k: d, n: 1 });
        }
        p.stage("pir_gate_up_check");
        let c1 = pc.verify(p);
        p.stage("pir_swiglu");
        let (gate, up) = split_gu(&z, l, f);
        let act = swiglu(p, tabs, b, &gate, &up);
        let hw = weigh(p, b, &act, &r.g, f); // l x f
        // ---- down: W_down_sel (d x f) hw_q ----
        p.stage("pir_down");
        let dns: Vec<Au> = (0..l).map(dn_of).collect();
        let hs: Vec<Au> = (0..l).map(|q| hw.range(q * f..(q + 1) * f)).collect();
        let mut pc2 = ProdCheck::new(p, "moe/pir-down");
        let mut dn_all = Au::default();
        for g in &dns {
            dn_all.extend(g);
        }
        let dr = replicate(p, seeds, &dn_all, "pir_block_forward", 1 << FW);
        let hr = replicate(p, seeds, &hw, "hw_forward", 1 << FA);
        let mut yl = Vec::with_capacity(l * d);
        for q in 0..l {
            let dq = dr.range(q * d * f..(q + 1) * d * f);
            let hq = hr.range(q * f..(q + 1) * f);
            yl.extend(local_product(p, seeds, &dq, &hq, Layout::Rows, d, f, 1, "pir_down_local", 1 << (FA + FW), 0));
        }
        let yq = p.auth3(&yl); // l x d at 2^(FA + FW)
        for q in 0..l {
            pc2.items.push(Item { x: &dns[q], y: &hs[q], layout: Layout::Rows, z: yq.range(q * d..(q + 1) * d), m: d, k: f, n: 1 });
        }
        p.stage("pir_down_check");
        let c2 = pc2.verify(p);
        // sum the k slots of each token
        let y = yq.lin(|v| (0..t).flat_map(|ti| (0..d).map(move |j| (0..k).fold(0u64, |acc, i| fp61_add(acc, v[(ti * k + i) * d + j])))).collect());
        (y, AccessReport { opened_experts: Vec::new(), checked: c1 + c2 })
    }
}

/// `sum_x u[x] [gate_up_x | down_x]` (`3 f d` entries) for an authenticated unit vector `u` over the experts, on value
/// and MAC shares, reading each expert's FP8 codes once (columns in parallel blocks, experts outer).
fn expert_scan(w: &MoeWeights, u: &Au) -> (Vec<u64>, Vec<u64>) {
    let (d, f, e) = (w.sh.d, w.sh.f, w.sh.e);
    let gu_len = 2 * f * d;
    let width = gu_len + d * f;
    const CB: usize = 1 << 14;
    let parts = dark_pouw::par::par_map(width.div_ceil(CB), |bi| {
        let (c0, c1) = (bi * CB, ((bi + 1) * CB).min(width));
        let mut av = vec![0i128; c1 - c0];
        let mut am = vec![0i128; c1 - c0];
        for x in 0..e {
            let (uv, um) = (u.v[x] as i128, u.m[x] as i128);
            for c in c0..c1 {
                let wv = if c < gu_len { w.gate_up.get(x * 2 * f + c / d, c % d) } else { let q = c - gu_len; w.down.get(x * d + q / f, q % f) } as i128;
                av[c - c0] += uv * wv;
                am[c - c0] += um * wv;
            }
        }
        let red = |a: i128| to_fp(a);
        (av.into_iter().map(red).collect::<Vec<_>>(), am.into_iter().map(red).collect::<Vec<_>>())
    });
    let (mut ov, mut om) = (Vec::with_capacity(width), Vec::with_capacity(width));
    for (a, b) in parts {
        ov.extend(a);
        om.extend(b);
    }
    (ov, om)
}
