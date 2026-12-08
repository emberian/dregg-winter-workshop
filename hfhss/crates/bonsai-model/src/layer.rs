//! The custodian program: the full layer-0 block on additive `Fp61` shares.
//!
//! Fixed-point plan (fraction bits): residual `2^24`; normed activations `2^16`; ternary group scales `2^16`;
//! unnormalized `H_1024` adds `2^5`; conv weights `2^12`; dense `a`/`b` weights `2^16`. Every linear map is
//! local on each custodian's value and MAC shares (zero bytes); every product or nonlinearity goes through
//! [`Party`]. Each stage ends with the batched MAC check of its openings ([`Party::stage`]).

use crate::hadamard::{signed_fwht_fp61, GROUP, HADAMARD_BLOCK};
use crate::model::*;
use dark_3pc_core::mpc::rss::{RssBatch, RssDeal, RssWeight};
use dark_3pc_core::mpc::*;
use dark_3pc_core::par::par_map;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub, P61};
use dark_nonlin::vec_spline3pc::VecSplineTable;

pub const FX: u32 = 24;
pub const FN: u32 = 16;
pub const FQ: u32 = 16;
pub const FROT: u32 = 5;
pub const FCW: u32 = 12;
pub const FDW: u32 = 16;
pub const FNW: u32 = 8; // RMSNorm weights (times sqrt(dim))
pub const FGW: u32 = 10; // gated-norm weight (times sqrt(HD))
/// `--fold-norm`: the token norms' outputs keep `x / (rms sqrt(D)) <= 1` (`g sqrt(D)` is in the weights) at `2^(FN +
/// FOLD_X)`, and the gated norm's `core / (rms sqrt(HD)) <= 1` at `2^(20 + FOLD_G)`, so they lose no precision to the
/// moved `sqrt(dim)`; the folded weights are divided by the same powers ([`secret_deals_with`]).
pub const FOLD_X: u32 = 6;
pub const FOLD_G: u32 = 4;

/// Elementwise products by a secret norm weight ([`scale_cols_sw`] in mode s), counted so a `--fold-norm` run can
/// show it made none.
pub static NORM_WEIGHT_PRODUCTS: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn qint(v: f64, frac: u32) -> u64 {
    fp_from_i128((v * (2f64).powi(frac as i32)).round() as i128)
}

/// Ternary projection with integer group scales `q = round(s * 2^16)`.
pub struct IntProj {
    pub codes: Vec<i8>,
    pub q: Vec<u64>,
    pub signs: Vec<i8>,
    pub n: usize,
    pub k: usize,
}

impl IntProj {
    pub fn from(p: &TernaryProj) -> Self {
        Self { codes: p.codes.clone(), q: p.scales.iter().map(|&s| qint(s as f64, FQ)).collect(), signs: p.signs.clone(), n: p.rows, k: p.cols }
    }

    /// `[X] W^T` on one share: each 61-bit share entry is split into 8 unsigned byte planes; per
    /// `(row, 128-group)` the eight `u8 x s8` dot products accumulate exactly in `i32` (`|.| <= 128 * 255`),
    /// recombine by shifts into an `i128`, reduce once into `Fp61`, and take the group scale.
    pub fn gemm(&self, x: &[u64], t: usize) -> Vec<u64> {
        let (n, k) = (self.n, self.k);
        let g = k / GROUP;
        assert_eq!(x.len(), t * k);
        assert_eq!(self.codes.len(), n * k, "IntProj::gemm on a projection this custodian does not hold (--mode s)");
        let mut planes = vec![0u8; t * 8 * k];
        for r in 0..t {
            for c in 0..k {
                let v = x[r * k + c];
                for l in 0..8 {
                    planes[(r * 8 + l) * k + c] = (v >> (8 * l)) as u8;
                }
            }
        }
        const NB: usize = 32;
        let blocks = par_map(n.div_ceil(NB), |cb| {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            let mut out = vec![0u64; t * (n1 - n0)];
            for j in n0..n1 {
                let cr = &self.codes[j * k..(j + 1) * k];
                let qr = &self.q[j * g..(j + 1) * g];
                for r in 0..t {
                    let mut acc = 0u64;
                    for gi in 0..g {
                        let cs = &cr[gi * GROUP..(gi + 1) * GROUP];
                        let mut p: i128 = 0;
                        for l in 0..8 {
                            let pl = &planes[(r * 8 + l) * k + gi * GROUP..(r * 8 + l) * k + (gi + 1) * GROUP];
                            let mut s = 0i32;
                            for c in 0..GROUP {
                                s += cs[c] as i32 * pl[c] as i32;
                            }
                            p += (s as i128) << (8 * l);
                        }
                        acc = fp61_add(acc, fp61_mul(fp_from_i128(p), qr[gi]));
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc;
                }
            }
            out
        });
        let mut y = vec![0u64; t * n];
        for (cb, blk) in blocks.into_iter().enumerate() {
            let (n0, n1) = (cb * NB, ((cb + 1) * NB).min(n));
            for r in 0..t {
                y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
            }
        }
        y
    }

    /// The matrix the secret-weight path multiplies by (`n x k`): `W_eff[j] = signs * H(W_int[j])` with
    /// `W_int[j][c] = codes[j][c] q[j][c / 128]`. Since `rotate(x) = H(signs * x)` blockwise and `H` is symmetric,
    /// `x W_eff^T = gemm(rotate(x))` exactly over `Fp61`, so the rotation signs stay with the owner as well.
    pub fn folded(&self) -> Vec<u64> {
        let (n, k) = (self.n, self.k);
        let g = k / GROUP;
        let ones = vec![1i8; k];
        let rows = par_map(n, |j| {
            let mut row: Vec<u64> = (0..k).map(|c| fp61_mul(fp_from_i128(self.codes[j * k + c] as i128), self.q[j * g + c / GROUP])).collect();
            signed_fwht_fp61(&mut row, &ones, HADAMARD_BLOCK);
            for (v, &s) in row.iter_mut().zip(&self.signs) {
                if s < 0 {
                    *v = fp61_sub(0, *v);
                }
            }
            row
        });
        rows.concat()
    }

    /// Exact reference for one output entry (`i128` over the full share value), used by the self-check.
    pub fn entry_ref(&self, x: &[u64], r: usize, j: usize) -> u64 {
        let k = self.k;
        let mut acc = 0u64;
        for gi in 0..k / GROUP {
            let mut p: i128 = 0;
            for c in gi * GROUP..(gi + 1) * GROUP {
                p += self.codes[j * k + c] as i128 * x[r * k + c] as i128;
            }
            acc = fp61_add(acc, fp61_mul(fp_from_i128(p), self.q[j * (k / GROUP) + gi]));
        }
        acc
    }
}

pub fn rotate(x: &[u64], t: usize, signs: &[i8]) -> Vec<u64> {
    let k = signs.len();
    let mut y = x.to_vec();
    for r in 0..t {
        signed_fwht_fp61(&mut y[r * k..(r + 1) * k], signs, HADAMARD_BLOCK);
    }
    y
}

/// `in_proj_a` / `in_proj_b` weights at `2^FDW`.
pub fn quant_dense(w: &[f32]) -> Vec<i64> {
    w.iter().map(|&v| (v as f64 * (1u64 << FDW) as f64).round() as i64).collect()
}

/// The block's secret weights (`--mode s`), as this custodian's replicated shares: the six ternary projections
/// with their rotations folded in ([`IntProj::folded`]) and the dense `a`, `b` maps (`n x k`), and as `1 x k`
/// vectors the two RMSNorm weights, the gated-norm weight and the conv taps (`conv[ch * 4 + j]`), all at the
/// fixed-point scales of the public path, so every product is the same field value.
/// Not secret in this version, and loaded by every custodian: `A_log` and `dt_bias` (96 scalars), which sit
/// inside the per-head gate spline tables; moving them out changes the decay stage's range argument.
pub struct SecretWeights {
    pub qkv: RssWeight,
    pub z: RssWeight,
    pub a: RssWeight,
    pub b: RssWeight,
    pub out: RssWeight,
    pub gate: RssWeight,
    pub up: RssWeight,
    pub down: RssWeight,
    pub ln_in: RssWeight,
    pub ln_post: RssWeight,
    pub norm_w: RssWeight,
    pub conv: RssWeight,
}

/// Dealing order and shapes `(name, n, k)` of [`SecretWeights`].
pub const SECRET_SHAPES: [(&str, usize, usize); 12] = [
    ("qkv", QKV, D),
    ("z", VAL_DIM, D),
    ("a", NV, D),
    ("b", NV, D),
    ("out", D, VAL_DIM),
    ("gate", I, D),
    ("up", I, D),
    ("down", D, I),
    ("ln_in", 1, D),
    ("ln_post", 1, D),
    ("norm_w", 1, HD),
    ("conv", 1, QKV * CONV_K),
];

impl SecretWeights {
    /// From the owner's messages in [`SECRET_SHAPES`] order; errors on a shape mismatch.
    pub fn from_messages(msgs: &[Vec<u8>]) -> Result<Self, String> {
        if msgs.len() != SECRET_SHAPES.len() {
            return Err(format!("{} secret weight messages, expected {}", msgs.len(), SECRET_SHAPES.len()));
        }
        let mut ws = Vec::with_capacity(SECRET_SHAPES.len());
        for (msg, &(name, n, k)) in msgs.iter().zip(&SECRET_SHAPES) {
            let w = RssWeight::from_message(msg)?;
            if (w.n, w.k) != (n, k) {
                return Err(format!("secret weight {name} is {} x {}, expected {n} x {k}", w.n, w.k));
            }
            ws.push(w);
        }
        let mut it = ws.into_iter();
        let mut next = || it.next().unwrap();
        Ok(Self { qkv: next(), z: next(), a: next(), b: next(), out: next(), gate: next(), up: next(), down: next(), ln_in: next(), ln_post: next(), norm_w: next(), conv: next() })
    }
}

/// Owner side of `--mode s`: the dealing of every secret matrix of `m`, in [`SECRET_SHAPES`] order.
pub fn secret_deals(m: &Layer0, seed: &mut dyn FnMut() -> [u8; 32]) -> Vec<RssDeal> {
    secret_deals_with(m, seed, false)
}

/// `W'[j][c] = round(W[j][c] g[c mod |g|] / 2^gfrac)` over signed field values: a secret norm weight `g` (at
/// `2^gfrac`) folded into the columns of the projection that reads the norm's output, so the projection's output
/// scale is unchanged and the norm needs no product by `g`.
pub fn fold_cols(w: &[u64], k: usize, g: &[u64], gfrac: u32) -> Vec<u64> {
    let half = 1i128 << (gfrac - 1);
    par_map(w.len() / k, |j| {
        (0..k)
            .map(|c| {
                let v = fp_signed(w[j * k + c]) as i128 * fp_signed(g[c % g.len()]) as i128;
                fp_from_i128((v + half).div_euclid(1i128 << gfrac))
            })
            .collect::<Vec<u64>>()
    })
    .concat()
}

/// [`secret_deals`]; with `fold_norm` the two RMSNorm weights are folded into the projections they feed (qkv, z, a,
/// b and gate, up) and the gated-norm weight into out_proj's columns ([`fold_cols`]), the `--fold-norm` path of
/// [`run_block_tree`]. The three norm-weight vectors are still dealt (the message count is fixed) and unused.
pub fn secret_deals_with(m: &Layer0, seed: &mut dyn FnMut() -> [u8; 32], fold_norm: bool) -> Vec<RssDeal> {
    let dense_field = |w: &[f32]| -> Vec<u64> { quant_dense(w).iter().map(|&v| fp_from_i128(v as i128)).collect() };
    let pl = Plan::new(m);
    let conv: Vec<u64> = pl.conv.iter().map(|&v| fp_from_i128(v as i128)).collect();
    let (fi, fp_, fo) = if fold_norm { (Some(&pl.ln_in), Some(&pl.ln_post), Some(&pl.norm_w)) } else { (None, None, None) };
    let f = |w: Vec<u64>, k: usize, g: Option<&Vec<u64>>, gfrac: u32| match g {
        Some(g) => fold_cols(&w, k, g, gfrac),
        None => w,
    };
    let mats: [(Vec<u64>, usize, usize); 12] = [
        (f(IntProj::from(&m.qkv).folded(), D, fi, FNW + FOLD_X), QKV, D),
        (f(IntProj::from(&m.z).folded(), D, fi, FNW + FOLD_X), VAL_DIM, D),
        (f(dense_field(&m.a.w), D, fi, FNW + FOLD_X), NV, D),
        (f(dense_field(&m.b.w), D, fi, FNW + FOLD_X), NV, D),
        (f(IntProj::from(&m.out).folded(), VAL_DIM, fo, FGW + FOLD_G), D, VAL_DIM),
        (f(IntProj::from(&m.gate).folded(), D, fp_, FNW + FOLD_X), I, D),
        (f(IntProj::from(&m.up).folded(), D, fp_, FNW + FOLD_X), I, D),
        (IntProj::from(&m.down).folded(), D, I),
        (pl.ln_in.clone(), 1, D),
        (pl.ln_post.clone(), 1, D),
        (pl.norm_w.clone(), 1, HD),
        (conv, 1, QKV * CONV_K),
    ];
    mats.into_iter().map(|(w, n, k)| RssDeal::new(&w, n, k, [seed(), seed()])).collect()
}

fn dense(x: &[u64], t: usize, w: &[i64], rows: usize, cols: usize) -> Vec<u64> {
    let mut y = vec![0u64; t * rows];
    for r in 0..t {
        for o in 0..rows {
            let mut acc: i128 = 0;
            for c in 0..cols {
                acc += w[o * cols + c] as i128 * x[r * cols + c] as i128;
            }
            y[r * rows + o] = fp_from_i128(acc);
        }
    }
    y
}

fn scale_cols(x: &[u64], w: &[u64]) -> Vec<u64> {
    let n = w.len();
    x.iter().enumerate().map(|(i, &v)| fp61_mul(v, w[i % n])).collect()
}

/// `x * w` per column (`w` of length `width`): local for a public `w`, one elementwise Beaver product with the
/// re-randomized shares of the secret vector in mode s.
fn scale_cols_sw(p: &mut Party, plan: &Plan, x: &Au, pick: impl Fn(&SecretWeights) -> &RssWeight, public: &[u64], width: usize) -> Au {
    match &plan.secret {
        Some(sw) => {
            assert!(!plan.fold_norm, "--fold-norm: the norm weight is in the projection, not a product");
            NORM_WEIGHT_PRODUCTS.fetch_add(x.len() as u64, std::sync::atomic::Ordering::Relaxed);
            let w = p.rss_au(pick(sw));
            let map: Vec<u32> = (0..x.len()).map(|i| (i % width) as u32).collect();
            p.mul_map(x, &w, &map)
        }
        None => x.lin(|v| scale_cols(v, public)),
    }
}

fn row_sums(x: &[u64], group: usize) -> Vec<u64> {
    x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| fp61_add(s, v))).collect()
}

/// Verified truncation `round(x / 2^s) + e`, `e in {-1, 0, 1}`, of `|x| < 2^vb` ([`Party::trunc_v`]: bit-dealt mask, bit
/// check, range check; `--trunc-dual`: two dealers and a carry check).
fn tv(p: &mut Party, x: &Au, vb: u32, s: u32) -> Au {
    if s == 0 { x.clone() } else { p.trunc_v(x, vb, s, true, None) }
}

/// [`tv`] with the first dealer fixed to `d` (output pair-held by `d`'s evaluators).
fn tvd(p: &mut Party, x: &Au, vb: u32, s: u32, d: Option<usize>) -> Au {
    if s == 0 { x.clone() } else { p.trunc_v(x, vb, s, true, d) }
}

/// Verified spline + truncation ([`Party::spline_to_v`]); with `--dealer-free` its correlations come from the
/// preprocessing phase.
fn sto(p: &mut Party, spec: &SplineSpec, x: &Au, out_frac: u32, out_int_bits: u32) -> Au {
    p.spline_to_v(spec, x, out_frac, out_int_bits)
}

/// Wide-range `rsqrt` site: spline initial guess `rsqrt(max(w, W/64))` on `[-W/64, W - W/64)`, then Newton
/// steps `y <- y (3 - w y^2) / 2`, which increase monotonically towards `w^-1/2` from below.
#[derive(Clone)]
pub struct RsqrtSite {
    pub table: VecSplineTable,
    pub fw: u32,
    pub w_val_bits: u32,
    pub fy: u32,
    pub y_int_bits: u32,
    pub newton: usize,
    pub fwn: u32,
}

impl RsqrtSite {
    pub fn new(w_max_pow2: f64, fw: u32, w_val_bits: u32, fy: u32, y_int_bits: u32, newton: usize, fwn: u32) -> Self {
        let floor = w_max_pow2 / 64.0;
        let table = VecSplineTable::quad256(-floor, w_max_pow2, move |w| 1.0 / w.max(floor).sqrt());
        Self { table, fw, w_val_bits, fy, y_int_bits, newton, fwn }
    }
}

pub fn rsqrt_wide(p: &mut Party, s: &RsqrtSite, w: &Au) -> Au {
    let tables = [s.table.clone()];
    let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: s.fw, val_bits: s.w_val_bits };
    let mut y = sto(p, &spec, w, s.fy, s.y_int_bits);
    if s.newton == 0 {
        return y;
    }
    let wn = tv(p, w, s.w_val_bits, s.fw - s.fwn);
    const FS: u32 = 20;
    for _ in 0..s.newton {
        let sq = p.square(&y);
        let sq = tv(p, &sq, 2 * s.fy + 2 * s.y_int_bits + 1, 2 * s.fy - FS);
        let pr = p.mul(&wn, &sq);
        let pr = tv(p, &pr, s.fwn + FS + 2, s.fwn);
        let neg = pr.lin(|v| v.iter().map(|&x| fp61_sub(0, x)).collect());
        let t = p.add_const(&neg, 3u64 << FS);
        let yt = p.mul(&y, &t);
        y = tv(p, &yt, s.fy + FS + s.y_int_bits + 2, FS + 1);
    }
    y
}

/// The post-norm `rsqrt` site of layer 0 (sum of squares of `h1` at `2^40`, table top 2048).
pub fn rs_post_site() -> RsqrtSite {
    RsqrtSite::new(2048.0, 40, 52, 24, 1, 2, 30)
}

/// The MLP's SiLU table on `[-16, 16)`.
pub fn silu16_table() -> VecSplineTable {
    VecSplineTable::quad256(-16.0, 32.0, silu)
}

/// Public per-custodian configuration of the block.
pub struct Plan {
    pub silu64: VecSplineTable,
    pub silu16: VecSplineTable,
    pub sigmoid: VecSplineTable,
    pub gtabs: Vec<VecSplineTable>,
    pub exp: VecSplineTable,
    pub rs_in: RsqrtSite,
    pub rs_qk: RsqrtSite,
    pub rs_g: RsqrtSite,
    pub rs_post: RsqrtSite,
    pub qkv: IntProj,
    pub z: IntProj,
    pub out: IntProj,
    pub gate: IntProj,
    pub up: IntProj,
    pub down: IntProj,
    pub wa: Vec<i64>,
    pub wb: Vec<i64>,
    pub conv: Vec<i64>,
    pub ln_in: Vec<u64>,
    pub ln_post: Vec<u64>,
    pub norm_w: Vec<u64>,
    /// `--mode s`: this custodian's shares of the secret matrices; the projections above are then empty.
    pub secret: Option<SecretWeights>,
    /// `--mode s --fold-norm`: the owner folded the norm weights into the projections ([`secret_deals_with`]).
    pub fold_norm: bool,
    /// `--norm-defer-in`: the input RMSNorm's scalar is applied after the projections ([`NormDefer`]).
    pub norm_defer_in: Option<NormDefer>,
    /// Whether `out` (`ssm_out.weight`) stores value heads in grouped order (`kh * ratio + r`)
    /// rather than tiled order (`r * NK + kh`), matching `prism.hadamard.gdn_v_grouped`.
    pub gdn_v_grouped: bool,
}

/// Deferred-scalar input RMSNorm (mode a): the projections read `x~ = x g sqrt(D)` (public `g`, a local scale and one
/// truncation per element to `2^fi`) and the per-token `y = 1 / (sqrt(D) rms)` multiplies their outputs, `qkv = (x~ W)
/// y`, one product per output (QKV + VAL_DIM + 2 NV = 16,480 per token) instead of `mul_rows`' D = 5,120 on the input.
/// Field headroom: `(x~ W) y` is the normalized projection at `2^(fi + 41)`, and the verified truncation that brings it
/// back takes values below `2^58` ([`Party::trunc_v`]). With `|qkv|, |z|, |a|, |b| < 2^qbits` (a public calibration
/// bound, not the conv window: that bounds the taps' sum, not each element) the product needs `fi + 42 + qbits <= 58`,
/// so `qbits = 6` leaves `fi <= 10` fraction bits on `x~`, against 16 on the normalized input today; `x~` loses
/// `log2(sqrt(D) rms)` more bits for small-norm tokens. `vbx` bounds `|x~| 2^32` (public calibration).
#[derive(Clone, Copy, Debug)]
pub struct NormDefer {
    pub fi: u32,
    pub vbx: u32,
    /// Bound bits of the deferred product's truncation: `fi + 41 + qbits + 1`.
    pub vbp: u32,
}

impl NormDefer {
    pub fn new(fi: u32, vbx: u32, qbits: u32) -> Result<Self, String> {
        let vbp = fi + 42 + qbits;
        if vbp > 58 {
            return Err(format!("--norm-defer-in: {fi} fraction bits with projections below 2^{qbits} put the deferred product at 2^{vbp}, past the truncation's 2^58 (at most {} bits)", 58u32.saturating_sub(42 + qbits)));
        }
        if vbx > 58 {
            return Err(format!("--norm-defer-in: |x g sqrt(D)| bound 2^{vbx} at 2^32 exceeds the truncation's 2^58"));
        }
        Ok(Self { fi, vbx, vbp })
    }
}

impl Plan {
    pub fn new(m: &Layer0) -> Self {
        Self::from_layer(m, IntProj::from)
    }

    /// [`Plan::new`] for a layer with any projection type: the tables, sites and dense weights from `m`, each
    /// projection through `proj` (the full model passes empty projections and keeps packed codes in `layer_rns::PlanR`).
    pub fn from_layer<P: Proj>(m: &Layer0<P>, proj: impl Fn(&P) -> IntProj) -> Self {
        let gtabs = (0..NV)
            .map(|h| {
                let (al, dt) = (m.a_log[h] as f64, m.dt_bias[h] as f64);
                VecSplineTable::quad256(-32.0, 64.0, move |a| -al.exp() * softplus(a + dt))
            })
            .collect();
        let sd = (D as f64).sqrt();
        Self {
            silu64: VecSplineTable::quad256(-64.0, 128.0, silu),
            silu16: silu16_table(),
            sigmoid: VecSplineTable::quad256(-32.0, 64.0, sigmoid),
            gtabs,
            // exp on [-1023.5, 0.5), evaluated at dlt / 8 (see the decay stage). A smooth function on the whole window
            // keeps the verified spline's adjacent-bucket tolerance at the interpolation error (the earlier
            // exp(min(x, 0.5)) had a kink at 0.5 that set the tolerance for every input).
            exp: VecSplineTable::from_fn(12, 10, 2, 46, -1023.5, 1024.0, |x: f64| x.exp()),
            //                 W      fw  val  fy int newton fwn
            rs_in: RsqrtSite::new(4.0, 48, 51, 20, 3, 2, 30),
            rs_qk: RsqrtSite::new(4096.0, 32, 45, 20, 4, 16, 30),
            rs_g: RsqrtSite::new(128.0, 44, 52, 20, 7, 16, 36),
            rs_post: rs_post_site(),
            qkv: proj(&m.qkv),
            z: proj(&m.z),
            out: proj(&m.out),
            gate: proj(&m.gate),
            up: proj(&m.up),
            down: proj(&m.down),
            wa: quant_dense(&m.a.w),
            wb: quant_dense(&m.b.w),
            conv: m.conv.iter().map(|&v| (v as f64 * (1u64 << FCW) as f64).round() as i64).collect(),
            ln_in: m.ln_in.iter().map(|&w| qint(w as f64 * sd, FNW)).collect(),
            ln_post: m.ln_post.iter().map(|&w| qint(w as f64 * sd, FNW)).collect(),
            norm_w: m.norm_w.iter().map(|&w| qint(w as f64 * (HD as f64).sqrt(), FGW)).collect(),
            secret: None,
            fold_norm: false,
            norm_defer_in: None,
            gdn_v_grouped: m.gdn_v_grouped,
        }
    }
}

/// Hook for the outsourced projection (Mode B); `None` evaluates `out_proj` locally.
/// Input and output are authenticated; Mode B checks its decrypted product with a Freivalds zero test.
pub type OutProjHook<'a> = Option<&'a mut dyn FnMut(&mut Party, &Au, usize) -> Au>;

/// No parent: the token starts the sequence (its conv taps and its recurrence start from the zero state).
pub const TREE_ROOT: u32 = u32::MAX;

/// Parents of `t` tokens in one sequence: token `i` follows token `i - 1`.
pub fn chain(t: usize) -> Vec<u32> {
    (0..t).map(|i| if i == 0 { TREE_ROOT } else { (i - 1) as u32 }).collect()
}

/// Token positions as a forest (`parents[i] < i` or [`TREE_ROOT`]): a prompt chain followed by a draft tree, verified
/// in one pass. Every token-mixing step of the block reads only the token's own root path: the conv taps read its
/// first `CONV_K - 1` ancestors, the cumulative gate sums along the path, and the decay pairs (and with them `L`, `P`
/// and the forward substitution) are the (token, strict ancestor) pairs, so each token's output is the chain
/// computation over its path ([`Ancestry::pairs`]).
pub struct Ancestry {
    pub parents: Vec<u32>,
    /// `(ti, si)` with `si` a strict ancestor of `ti`, by `ti` then `si` ascending: for a chain, every `si < ti` in the
    /// order of the dense lower triangle.
    pub pairs: Vec<(usize, usize)>,
    /// `pidx[ti * t + si]`: index of `(ti, si)` in `pairs`, `usize::MAX` if `si` is not an ancestor.
    pub pidx: Vec<usize>,
}

impl Ancestry {
    pub fn new(parents: &[u32]) -> Result<Self, String> {
        let t = parents.len();
        let mut anc: Vec<Vec<usize>> = Vec::with_capacity(t);
        for (i, &pa) in parents.iter().enumerate() {
            let mut a = Vec::new();
            if pa != TREE_ROOT {
                let pa = pa as usize;
                if pa >= i {
                    return Err(format!("token {i} has parent {pa}, not an earlier token"));
                }
                a = anc[pa].clone();
                a.push(pa);
            }
            anc.push(a); // ascending: a parent's ancestors precede it
        }
        let mut pairs = Vec::new();
        let mut pidx = vec![usize::MAX; t * t];
        for (ti, a) in anc.iter().enumerate() {
            for &si in a {
                pidx[ti * t + si] = pairs.len();
                pairs.push((ti, si));
            }
        }
        Ok(Self { parents: parents.to_vec(), pairs, pidx })
    }

    /// Test hook for the per-path reference comparison: adds the pair (last token, the latest earlier token that is not
    /// its ancestor), as a mask construction that let a row see a sibling branch would.
    pub fn leak_one_non_ancestor(&mut self) -> Result<(), String> {
        let t = self.parents.len();
        let ti = t - 1;
        let si = (0..ti).rev().find(|&s| self.pidx[ti * t + s] == usize::MAX).ok_or("no non-ancestor to leak: the forest is a chain")?;
        let mut pairs: Vec<(usize, usize)> = self.pairs.clone();
        pairs.push((ti, si));
        pairs.sort();
        self.pidx = vec![usize::MAX; t * t];
        for (k, &(a, b)) in pairs.iter().enumerate() {
            self.pidx[a * t + b] = k;
        }
        self.pairs = pairs;
        Ok(())
    }

    /// The `k`-th ancestor of `r` (`k = 0`: `r` itself).
    pub fn up(&self, r: usize, k: usize) -> Option<usize> {
        let mut r = r;
        for _ in 0..k {
            let pa = self.parents[r];
            if pa == TREE_ROOT {
                return None;
            }
            r = pa as usize;
        }
        Some(r)
    }

    /// Source token of conv tap `j` (`x[t - 3 + j]` on a chain) for token `r`.
    pub fn conv_src(&self, r: usize, j: usize) -> Option<usize> {
        self.up(r, CONV_K - 1 - j)
    }
}

/// Run the block on `x0` (shares at `2^24`, `t x D`). `trace` opens named intermediates to the client.
pub fn run_block(p: &mut Party, plan: &Plan, x0: &Au, t: usize, trace: bool, out_hook: OutProjHook) -> Au {
    let anc = Ancestry::new(&chain(t)).expect("a chain is a forest");
    run_block_tree(p, plan, x0, &anc, trace, out_hook)
}

/// [`run_block`] over the token forest `anc` (`t = anc.parents.len()` tokens): a draft tree verified in one pass.
pub fn run_block_tree(p: &mut Party, plan: &Plan, x0: &Au, anc: &Ancestry, trace: bool, mut out_hook: OutProjHook) -> Au {
    let t = anc.parents.len();
    assert_eq!(x0.len(), t * D);
    let tr = |p: &mut Party, name: &str, frac: u32, v: &Au| {
        if trace {
            p.open_to_client(name, frac, &v.v);
        }
    };
    // ---- input RMSNorm ----
    p.stage("rmsnorm_in");
    let sq = p.square(x0);
    let ss = sq.lin(|v| row_sums(v, D));
    let w = p.add_const(&ss, qint(D as f64 * EPS, 2 * FX));
    let y = rsqrt_wide(p, &plan.rs_in, &w);
    let fold = plan.fold_norm && plan.secret.is_some();
    if plan.norm_defer_in.is_some() {
        assert!(plan.secret.is_none() && out_hook.is_none(), "--norm-defer-in is built for mode a");
    }
    let xn1 = if let Some(nd) = plan.norm_defer_in {
        // x~ = x g sqrt(D) (public g, local), one truncation per element; y waits for the projections
        let xt = x0.lin(|v| scale_cols(v, &plan.ln_in)); // 2^(24 + 8)
        tv(p, &xt, nd.vbx, FX + FNW - nd.fi)
    } else if fold {
        let pr = p.mul_rows(x0, &y, D); // 2^(24+20)
        // x y = x / (rms sqrt(D)), |.| <= 1, at 2^44 -> 2^(FN + FOLD_X); g sqrt(D) is in the projections
        tv(p, &pr, 46, 44 - FN - FOLD_X)
    } else {
        let pr = p.mul_rows(x0, &y, D); // 2^(24+20)
        let pr = scale_cols_sw(p, plan, &pr, |s| &s.ln_in, &plan.ln_in, D); // 2^52
        tv(p, &pr, 58, 44 + FNW - FN)
    };
    if !fold && plan.norm_defer_in.is_none() {
        tr(p, "xn1", FN, &xn1);
    }

    // ---- projections (local) ----
    p.stage("linear_gdn_in");
    // Secret weights: the same field values (the rotation is folded into the weight), checked by one batched
    // Freivalds test before the conv and the splines read them.
    let (qkv, z, a, b) = if let Some(sw) = &plan.secret {
        let mut batch = RssBatch::new(p);
        let qkv = batch.matmul(p, &xn1, &sw.qkv, t);
        let z = batch.matmul(p, &xn1, &sw.z, t);
        let a = batch.matmul(p, &xn1, &sw.a, t);
        let b = batch.matmul(p, &xn1, &sw.b, t);
        batch.verify(p);
        (qkv, z, a, b)
    } else {
        let xr = xn1.lin(|v| rotate(v, t, &plan.qkv.signs));
        let mut qkv = xr.lin(|v| plan.qkv.gemm(v, t)); // 2^37
        if p.fire("linear") {
            qkv.v[0] = fp61_add(qkv.v[0], TAMPER_DELTA);
        }
        let xz = if plan.z.signs == plan.qkv.signs { xr } else { xn1.lin(|v| rotate(v, t, &plan.z.signs)) };
        let z = xz.lin(|v| plan.z.gemm(v, t));
        let a = xn1.lin(|v| dense(v, t, &plan.wa, NV, D)); // 2^32
        let b = xn1.lin(|v| dense(v, t, &plan.wb, NV, D));
        (qkv, z, a, b)
    };
    // Deferred input norm: every projection output times its token's y (2^20), back to the scales of the plain path
    // (qkv, z at 2^37, a, b at 2^32): one product and one truncation per output.
    let (qkv, z, a, b) = match plan.norm_defer_in {
        None => (qkv, z, a, b),
        Some(nd) => {
            p.stage("rmsnorm_in_deferred");
            let mut cat = qkv.clone();
            for x in [&z, &a, &b] {
                cat.extend(x);
            }
            let mut map: Vec<u32> = Vec::with_capacity(cat.len());
            for w in [QKV, VAL_DIM, NV, NV] {
                map.extend((0..t * w).map(|i| (i / w) as u32));
            }
            let pr = p.mul_map(&cat, &y, &map); // the normalized projections, |.| < 2^qbits, at 2^(fi + 41)
            let pr = tv(p, &pr, nd.vbp, nd.fi + 4);
            let (o1, o2, o3) = (t * QKV, t * QKV + t * VAL_DIM, t * QKV + t * VAL_DIM + t * NV);
            (pr.range(0..o1), pr.range(o1..o2), pr.range(o2..o3), pr.range(o3..pr.len()))
        }
    };
    tr(p, "qkv", FN + FROT + FQ, &qkv);
    // conv1d (causal, depthwise), 2^49
    let conv = if let Some(sw) = &plan.secret {
        // Secret taps: one elementwise Beaver product per (token, channel, tap) with a causal source, summed locally.
        let mut src_idx = Vec::new();
        let mut tap_idx = Vec::new();
        let mut dst = Vec::new();
        for r in 0..t {
            for ch in 0..QKV {
                for j in 0..CONV_K {
                    if let Some(src) = anc.conv_src(r, j) {
                        src_idx.push(src * QKV + ch);
                        tap_idx.push((ch * CONV_K + j) as u32);
                        dst.push(r * QKV + ch);
                    }
                }
            }
        }
        let taps = p.rss_au(&sw.conv);
        let prod = p.mul_map(&qkv.gather(&src_idx), &taps, &tap_idx);
        let mut conv = Au::zeros(t * QKV);
        for (i, &o) in dst.iter().enumerate() {
            conv.v[o] = fp61_add(conv.v[o], prod.v[i]);
            conv.m[o] = fp61_add(conv.m[o], prod.m[i]);
        }
        conv
    } else {
        qkv.lin(|qkv| {
        let mut conv = vec![0u64; t * QKV];
        for r in 0..t {
            for ch in 0..QKV {
                let mut acc: i128 = 0;
                for j in 0..CONV_K {
                    if let Some(src) = anc.conv_src(r, j) {
                        acc += plan.conv[ch * CONV_K + j] as i128 * qkv[src * QKV + ch] as i128;
                    }
                }
                conv[r * QKV + ch] = fp_from_i128(acc);
            }
        }
        conv
    })
    };
    p.stage("silu_conv");
    let t64 = [plan.silu64.clone()];
    let cfrac = FN + FROT + FQ + FCW;
    let conv_act = sto(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: cfrac, val_bits: cfrac + 6 }, &conv, 16, 7);
    tr(p, "conv_act", 16, &conv_act);
    let qk_idx: Vec<usize> = (0..t).flat_map(|r| r * QKV..r * QKV + 2 * KEY_DIM).collect();
    let v_idx: Vec<usize> = (0..t).flat_map(|r| r * QKV + 2 * KEY_DIM..(r + 1) * QKV).collect();
    let (qk, v) = (conv_act.gather(&qk_idx), conv_act.gather(&v_idx));

    // ---- q/k L2 norms ----
    p.stage("l2norm_qk");
    let sq = p.square(&qk); // 2^32
    let ss = sq.lin(|v| row_sums(v, HD)); // t x 32 heads
    let w = p.add_const(&ss, qint(EPS, 32));
    let y = rsqrt_wide(p, &plan.rs_qk, &w); // 2^20
    let pr = p.mul_rows(&qk, &y, HD); // 2^36
    let qscale = qint(1.0 / (HD as f64).sqrt(), 12);
    let pr = pr.lin(|pr| pr.iter().enumerate().map(|(i, &v)| if (i % (2 * KEY_DIM)) < KEY_DIM { fp61_mul(v, qscale) } else { fp61_mul(v, 1 << 12) }).collect()); // 2^48
    let qkn = tv(p, &pr, 49, 24);
    tr(p, "qkn", 24, &qkn);

    // ---- gates ----
    p.stage("gates_beta_g");
    let tsg = [plan.sigmoid.clone()];
    let beta = sto(p, &SplineSpec { tables: &tsg, tab_of: None, in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &b, 24, 1);
    let tab_of: Vec<u16> = (0..t * NV).map(|i| (i % NV) as u16).collect();
    let g = sto(p, &SplineSpec { tables: &plan.gtabs, tab_of: Some(&tab_of), in_frac: FN + FDW, val_bits: FN + FDW + 5 }, &a, 20, 6);
    tr(p, "beta", 24, &beta);
    tr(p, "g", 20, &g);

    // ---- decay matrix Gamma_ts = exp(c_t - c_s), s a strict ancestor of t (s < t on a chain) ----
    p.stage("decay_exp");
    let np = anc.pairs.len();
    let dlt = g.lin(|g| {
        let mut cum = vec![0u64; t * NV];
        for r in 0..t {
            let pa = anc.parents[r];
            for h in 0..NV {
                cum[r * NV + h] = if pa == TREE_ROOT { g[r * NV + h] } else { fp61_add(cum[pa as usize * NV + h], g[r * NV + h]) };
            }
        }
        let mut dlt = Vec::with_capacity(NV * np);
        for h in 0..NV {
            for &(ti, si) in &anc.pairs {
                dlt.push(fp61_sub(cum[ti * NV + h], cum[si * NV + h]));
            }
        }
        dlt
    });
    // Gamma = exp(dlt) = exp(dlt / 8)^8. The table covers exp on [-1023.5, 0.5), i.e. dlt in [-8188, 4).
    // - Lower side, enforced here: dlt is a sum of up to t - 1 negative gates and nothing else bounds it below. With
    //   w = dlt 2^20 + 4092 2^20 - 1, honest dlt in (-4092, 4) gives w in [0, 2^32) and passes, and anything the check
    //   accepts has w >= -2^32 (range_check_sound), i.e. dlt > -8188. Completeness: every gate is > -64 (its spline's
    //   output range), so honest sums stay above -4092 for t <= 64 tokens; longer prompts abort here.
    // - Upper side, not checked here: it follows from the verified gate splines. Each gate is a table evaluation
    //   (bucket b, or b + 1 extrapolated: within dmax_g) of -exp(A) softplus(.) < 0 with the bit-dealt spline, or within
    //   7 dmax_g (the tolerance interval) under --spline-dual, plus at most 2^-19 from its two truncations, so
    //   dlt < (t - 1) (7 dmax_g + 2^-19) < 4 for any t below about 3500 (dmax_g <= 1.6e-4).
    // An out-of-window decay sum therefore aborts instead of wrapping to a wrong bucket.
    if p.checks.range {
        let w = p.add_const(&dlt, (4092u64 << 20) - 1);
        p.range_check(&w, 32);
    }
    let texp = [plan.exp.clone()];
    // in_frac 23 reads the 2^20-scaled dlt as dlt / 8.
    let mut gam = sto(p, &SplineSpec { tables: &texp, tab_of: None, in_frac: 23, val_bits: 33 }, &dlt, 24, 2);
    for _ in 0..3 {
        // 2^48; |.| < 2^8 for any dlt < 4 (exp(dlt / 8)^8 <= e^4 < 2^6), so vb = 56 is exact on the whole window.
        let sq = p.square(&gam);
        gam = tv(p, &sq, 56, 24);
    }
    let pair_idx = |h: usize, ti: usize, si: usize| h * np + anc.pidx[ti * t + si];

    // ---- GDN core (dealer 0 for the pair-held matrix work) ----
    p.stage("gdn_gram");
    const D0: usize = 0;
    let qkp = p.to_pair(&qkn, D0);
    let heads = |off: usize| -> Vec<Au> {
        (0..NK).map(|h| qkp.gather(&(0..t).flat_map(|r| r * 2 * KEY_DIM + off + h * HD..r * 2 * KEY_DIM + off + (h + 1) * HD).collect::<Vec<_>>())).collect()
    };
    let (qh, kh) = (heads(0), heads(KEY_DIM));
    let kt: Vec<Au> = kh.iter().map(|m| m.gather(&(0..HD * t).map(|i| (i % t) * HD + i / t).collect::<Vec<_>>())).collect();
    let kk = p.matmul_pair(D0, &kh, &kh, t, HD, t, true);
    let qkm = p.matmul_pair(D0, &qh, &kt, t, HD, t, false);
    let mut flat = Au::default();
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
        let kh_ = h % NK;
        for &(ti, si) in &anc.pairs {
            gidx.push(kh_ * t * t + ti * t + si);
        }
    }
    let mut gk = kk24.gather(&gidx);
    gk.extend(&qk24.gather(&gidx));
    let mut gg = gam.clone();
    gg.extend(&gam);
    let prod = p.mul(&gg, &gk); // 2^48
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
    let lb = p.mul_map(&pk, &beta, &bmap); // 2^48
    let lb = tvd(p, &lb, 49, 24, Some(D0)); // L at 2^24
    let pq = tvd(p, &pq, 49, 20, Some(D0)); // P off-diagonal at 2^28
    let vmap: Vec<u32> = (0..t * VAL_DIM).map(|i| ((i / VAL_DIM) * NV + (i % VAL_DIM) / HD) as u32).collect();
    let bv = p.mul_map(&v, &beta, &vmap); // 2^40
    let bv = tvd(p, &bv, 46, 18, Some(D0)); // 2^22
    let mut lmat = vec![Au::zeros(t * t); NV];
    let mut pmat = vec![Au::zeros(t * t); NV];
    let mut bvh = vec![Au::zeros(t * HD); NV];
    // L and P off the token's root path stay an authenticated 0: the forward substitution for token ti then reads only
    // its ancestors' rows, which read only theirs, i.e. the chain over its path.
    for h in 0..NV {
        let kh_ = h % NK;
        for &(ti, si) in &anc.pairs {
            let pi = pair_idx(h, ti, si);
            (lmat[h].v[ti * t + si], lmat[h].m[ti * t + si]) = (lb.v[pi], lb.m[pi]);
            (pmat[h].v[ti * t + si], pmat[h].m[ti * t + si]) = (pq.v[pi], pq.m[pi]);
        }
        for ti in 0..t {
            let di = kh_ * t * t + ti * t + ti;
            (pmat[h].v[ti * t + ti], pmat[h].m[ti * t + ti]) = (fp61_mul(qk24.v[di], 1 << 4), fp61_mul(qk24.m[di], 1 << 4));
            for j in 0..HD {
                let bi = ti * VAL_DIM + h * HD + j;
                (bvh[h].v[ti * HD + j], bvh[h].m[ti * HD + j]) = (bv.v[bi], bv.m[bi]);
            }
        }
    }
    p.stage("gdn_forward_sub");
    let core_h = p.gdn_forward_sub(D0, &lmat, &pmat, &bvh, t, HD, 24, 28, 22, 22, 6, 3);
    let mut core = Au::zeros(t * VAL_DIM);
    for h in 0..NV {
        for ti in 0..t {
            core.v[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&core_h[h].v[ti * HD..(ti + 1) * HD]);
            core.m[ti * VAL_DIM + h * HD..ti * VAL_DIM + (h + 1) * HD].copy_from_slice(&core_h[h].m[ti * HD..(ti + 1) * HD]);
        }
    }
    tr(p, "core", 22, &core);

    // ---- gated RMSNorm ----
    p.stage("gated_norm");
    let sq = p.square(&core); // 2^44
    let ss = sq.lin(|v| row_sums(v, HD));
    let w = p.add_const(&ss, qint(HD as f64 * EPS, 44));
    let y = rsqrt_wide(p, &plan.rs_g, &w); // 2^20
    let o = p.mul_rows(&core, &y, HD); // 2^42
    let o = if fold {
        // core y = core / (rms sqrt(HD)), |.| <= 1, at 2^42 -> 2^(20 + FOLD_G); w sqrt(HD) is in out_proj's columns
        tv(p, &o, 44, 22 - FOLD_G)
    } else {
        let o = scale_cols_sw(p, plan, &o, |s| &s.norm_w, &plan.norm_w, HD); // 2^52
        tv(p, &o, 56, 32) // 2^20
    };
    let sz = sto(p, &SplineSpec { tables: &t64, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 6 }, &z, 20, 7);
    let gated = p.mul(&o, &sz); // 2^40 (fold: 2^(40 + FOLD_G))
    // fold: |o sz| < 64 at 2^44, kept at 2^(20 + FOLD_G) for the folded out_proj
    let gated = if fold { tv(p, &gated, 51, 20) } else { tv(p, &gated, 49, 20) };
    if !fold {
        tr(p, "gated", 20, &gated);
    }

    // ---- out_proj + residual ----
    p.stage("out_proj");
    let gated_out = if plan.gdn_v_grouped && NV > NK {
        let ratio = NV / NK;
        let mut perm = Vec::with_capacity(t * VAL_DIM);
        for r in 0..t {
            let row_base = r * VAL_DIM;
            for kh in 0..NK {
                for rr in 0..ratio {
                    let src_base = row_base + (rr * NK + kh) * HD;
                    perm.extend(src_base..src_base + HD);
                }
            }
        }
        gated.gather(&perm)
    } else {
        gated
    };
    let attn24 = if let Some(hook) = out_hook.as_mut() {
        assert!(plan.secret.is_none(), "Mode B outsources a public out_proj");
        let gr = gated_out.lin(|v| rotate(v, t, &plan.out.signs)); // 2^25
        hook(p, &gr, t)
    } else if let Some(sw) = &plan.secret {
        let mut batch = RssBatch::new(p);
        let attn = batch.matmul(p, &gated_out, &sw.out, t); // 2^41
        batch.verify(p);
        tv(p, &attn, 47, 17)
    } else {
        let gr = gated_out.lin(|v| rotate(v, t, &plan.out.signs)); // 2^25
        let attn = gr.lin(|v| plan.out.gemm(v, t)); // 2^41
        tv(p, &attn, 47, 17)
    };
    let h1 = x0.add(&attn24);
    tr(p, "attn", 24, &attn24);
    tr(p, "h1", 24, &h1);

    // ---- post RMSNorm ----
    p.stage("rmsnorm_post");
    let h20 = tv(p, &h1, 30, 4);
    let sq = p.square(&h20); // 2^40
    let ss = sq.lin(|v| row_sums(v, D));
    let w = p.add_const(&ss, qint(D as f64 * EPS, 40));
    let y = rsqrt_wide(p, &plan.rs_post, &w); // 2^24
    let pr = p.mul_rows(&h20, &y, D); // 2^44
    let xn2 = if fold {
        tv(p, &pr, 46, 44 - FN - FOLD_X)
    } else {
        let pr = scale_cols_sw(p, plan, &pr, |s| &s.ln_post, &plan.ln_post, D); // 2^52
        tv(p, &pr, 55, 52 - FN)
    };
    if !fold {
        tr(p, "xn2", FN, &xn2);
    }

    // ---- SwiGLU MLP ----
    p.stage("linear_mlp_gate_up");
    let (gt, upv) = if let Some(sw) = &plan.secret {
        let mut batch = RssBatch::new(p);
        let gt = batch.matmul(p, &xn2, &sw.gate, t);
        let upv = batch.matmul(p, &xn2, &sw.up, t);
        batch.verify(p);
        (gt, upv)
    } else {
        let xr2 = xn2.lin(|v| rotate(v, t, &plan.gate.signs));
        let gt = xr2.lin(|v| plan.gate.gemm(v, t)); // 2^37
        let upv = xr2.lin(|v| plan.up.gemm(v, t));
        (gt, upv)
    };
    tr(p, "gate", FN + FROT + FQ, &gt);
    p.stage("silu_mlp");
    let t16 = [plan.silu16.clone()];
    let sg = sto(p, &SplineSpec { tables: &t16, tab_of: None, in_frac: FN + FROT + FQ, val_bits: FN + FROT + FQ + 4 }, &gt, 20, 5);
    let up24 = tv(p, &upv, 37 + 5, 13);
    let act = p.mul(&sg, &up24); // 2^44
    let act = tv(p, &act, 49, 24); // 2^20
    tr(p, "act", 20, &act);
    p.stage("linear_mlp_down");
    let dn = if let Some(sw) = &plan.secret {
        let mut batch = RssBatch::new(p);
        let dn = batch.matmul(p, &act, &sw.down, t);
        batch.verify(p);
        dn
    } else {
        let ar = act.lin(|v| rotate(v, t, &plan.down.signs)); // 2^25
        ar.lin(|v| plan.down.gemm(v, t)) // 2^41
    };
    p.stage("residual_out");
    let dn24 = tv(p, &dn, 47, 17);
    tr(p, "down", 24, &dn24);
    let y = h1.add(&dn24);
    p.stage("done");
    let _ = P61;
    y
}

/// Every spline call [`run_block`] makes for `t` tokens, in order: `(table shape, gate count)`. The dealer-free
/// preprocessing phase generates exactly these correlations before the input exists; `Party::spline` pops one entry
/// per call and aborts if the call does not match it.
pub fn spline_schedule(plan: &Plan, t: usize) -> Vec<(dark_nonlin::dpf_dkg3::Shape, usize)> {
    spline_schedule_tree(plan, &Ancestry::new(&chain(t)).expect("a chain is a forest"))
}

/// [`spline_schedule`] for a token forest: only the decay count depends on the shape (one entry per head and
/// (token, strict ancestor) pair).
pub fn spline_schedule_tree(plan: &Plan, anc: &Ancestry) -> Vec<(dark_nonlin::dpf_dkg3::Shape, usize)> {
    use dark_nonlin::dpf_dkg3::Shape;
    let t = anc.parents.len();
    let sh = Shape::of;
    vec![
        (sh(&plan.rs_in.table), t),                    // input RMSNorm: one row sum per token
        (sh(&plan.silu64), t * QKV),                   // conv SiLU
        (sh(&plan.rs_qk.table), t * 2 * KEY_DIM / HD), // q/k L2 norms, one per head
        (sh(&plan.sigmoid), t * NV),                   // beta
        (sh(&plan.gtabs[0]), t * NV),                  // g (one table per head, one shape)
        (sh(&plan.exp), NV * anc.pairs.len()),         // decay matrix
        (sh(&plan.rs_g.table), t * VAL_DIM / HD),      // gated RMSNorm
        (sh(&plan.silu64), t * plan.z.n),              // SiLU(z)
        (sh(&plan.rs_post.table), t),                  // post RMSNorm
        (sh(&plan.silu16), t * plan.gate.n),           // MLP SiLU
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_3pc_core::mpc::rss::gemm2_nt;

    #[test]
    fn folded_weight_times_x_equals_gemm_of_rotated_x() {
        let (n, k, t) = (5, 2 * HADAMARD_BLOCK, 3);
        let mut s = dark_3pc_core::net::Stream::new(&[3u8; 32], "test/fold", 0);
        let proj = IntProj {
            codes: (0..n * k).map(|_| s.below(3) as i8 - 1).collect(),
            q: (0..n * k / GROUP).map(|_| s.below(1 << 16)).collect(),
            signs: (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect(),
            n,
            k,
        };
        let x = s.fps(t * k);
        let want = proj.gemm(&rotate(&x, t, &proj.signs), t);
        let zero = vec![0u64; n * k];
        assert_eq!(gemm2_nt(&x, &proj.folded(), &x, &zero, t, k, n), want);
    }
}
