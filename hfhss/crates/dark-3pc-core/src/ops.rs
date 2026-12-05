//! The nonlinear ops a client hands to the custodians, on authenticated additive `Fp61` shares with the verified
//! gates of `bonsai27b_full_layer0_3proc/vgates.rs` (every truncation and spline under two dealers, range-checked).
//!
//! Client preconditions (checked by the client on its own values before sharing; a violation aborts there):
//! - `rms_norm`: rows pre-scaled by a power of two `2^-e` (secret to the custodians) with `max |x'| <= 1`; the row value
//!   `c = D eps 2^(-2e)` is shared with the row, so `x' rsqrt(sum x'^2 / D + eps 2^(-2e)) = x rsqrt(mean x^2 + eps)`
//!   exactly. `e` is the larger of the exponent that puts `max |x'|` in `(1/2, 1]` and the smallest with `c < D/2`
//!   (then `c >= D/8`), so `w = sum x'^2 + c` lies in `(min(1/4, D/8), 3 D / 2)` and `v = w / W < 3/4` for
//!   `W = next_pow2(2 D)` (the rsqrt's public seed `1` is below `v^-1/2`).
//! - `silu`, `swiglu`: `|gate| < 63.5` (two buckets inside the table); `swiglu`: `|up| < 256`.
//! - `soft_max`: rows shifted by their maximum and clamped below at `-32` (`softmax(s - m) = softmax(s)`;
//!   `exp(-32) < 1.3e-14`), so every entry is in `[-32, 0]`; masked entries are named by a public bitmap; every row has
//!   an unmasked entry (its maximum, `exp(0) = 1`), so the row sum is in `[1, len]` and `v = sum / W <= 1/2`.
//! - shapes: `rows, cols >= 1`, `cols <= 8192` (the rsqrt bound keeps 20 fraction bits up to there).
//!
//! Fixed point (fraction bits): inputs `x'` at `2^24` and `2^20`, gate at `2^17`, up at `2^18`, scores at `2^18`; every output at
//! `2^24`.

use super::mpc::ring::{Arith, Aw, Fm61, Fp61, Plane, AuthRing, ZmExt2};
use super::mpc::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub};
use dark_nonlin::vec_spline3pc::VecSplineTable;

pub const OUT_FRAC: u32 = 24;
pub const X_FRAC: u32 = 24;
pub const GATE_FRAC: u32 = 17; // the SiLU table tick: the spline needs no input truncation
pub const UP_FRAC: u32 = 18;
pub const SCORE_FRAC: u32 = 18; // the exp table tick
pub const GATE_ABS: f64 = 64.0; // the SiLU table's half-width
/// Client window for gates: two buckets (of `1/4`) inside the table, so neither window case reaches the last bucket
/// (whose `b + 1` wraps to bucket 0). [`silu_table`] asserts the margin.
pub const GATE_WINDOW: f64 = 63.5;
pub const UP_ABS: f64 = 256.0;
pub const SCORE_MIN: f64 = -32.0;

pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

/// `SiLU` on `[-64, 64)`: 512 quadratic buckets of width `1/4` (24-bit ring, tick `2^-17`), `Q46`. Worst case over
/// both window cases (a run evaluates bucket `b` or `b + 1`), whole domain: `2.0e-4` (`VecSplineTable::sup_error`;
/// 2048 buckets give `3.6e-6` at 4x the cost). Every SiLU / SwiGLU output in the forward pass feeds a dark matmul that
/// quantizes its input row to int8 (step `max / 127`), which this error stays far below; a malicious dealer can move an
/// output by up to the dual-dealer tolerance, at most `6 sup` (`notes/bonsai27b-3proc-malicious.md`).
pub fn silu_table() -> VecSplineTable {
    let t = VecSplineTable::from_fn(9, 15, 2, 46, -GATE_ABS, 2.0 * GATE_ABS, silu);
    let bucket = t.width / t.buckets() as f64;
    assert!(GATE_WINDOW <= GATE_ABS - 2.0 * bucket, "gate window reaches the table's last bucket");
    t
}

/// `exp` on `[-63, 1)`: 2048 quadratic buckets of width `1/32` (24-bit ring, tick `2^-18`), `Q46`. Inputs are in
/// `[-32, 0]`, more than a bucket from either end. `exp` is smooth on the whole domain, so the dual-dealer tolerance
/// (the largest adjacent-bucket discrepancy over every bucket pair) stays at the table's own error.
pub fn exp_table() -> VecSplineTable {
    VecSplineTable::from_fn(11, 13, 2, 46, -63.0, 64.0, f64::exp)
}

fn row_sums(x: &[u64], group: usize) -> Vec<u64> {
    x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| fp61_add(s, v))).collect()
}

/// Verified truncation `round(x / 2^s)` of `|x| < 2^vb`.
fn tv(p: &mut Party, x: &Au, vb: u32, s: u32) -> Au {
    if s == 0 { x.clone() } else { p.trunc_v(x, vb, s, true, None) }
}

/// `rsqrt(v)` for `v` at `2^fv` with `0 < v < 1` and `v > vmin` (callers pass `w / W` for a power of two `W` by
/// reading `w`'s integer at `log2 W` more fraction bits). Newton steps `y <- y (3 - v y^2) / 2` from the public seed
/// `y_0 = 1 <= v^-1/2`: the iterates increase towards `v^-1/2` from below, with no dealt correlation in the seed (a
/// spline seed would let a corrupt dealer shift it by the table's adjacent-bucket tolerance). `y` at `2^fy`,
/// `y < 2^y_int` with one bit of slack over `vmin^-1/2`.
pub struct Rsqrt {
    pub fv: u32,
    pub fy: u32,
    pub y_int: u32,
    pub newton: usize,
    pub log2_inv_vmin: u32,
}

impl Rsqrt {
    /// `log2_inv_vmin`: `-log2 vmin` (`vmin = 2^-log2_inv_vmin`).
    pub fn new(fv: u32, log2_inv_vmin: u32) -> Self {
        let y_int = log2_inv_vmin.div_ceil(2) + 1;
        let fy = ((57 - 2 * y_int) / 2).min(24);
        assert!(fy >= 18, "rsqrt: y bound 2^{y_int} leaves fewer than 18 fraction bits");
        // from y_0 = 1 to within 1/3 of v^-1/2 <= 2^(log2_inv_vmin / 2): factor >= 4/3 per step while y^2 v <= 1/3...
        // conservatively log_{1.5}(2^(y_int)) steps of growth, then quadratic convergence (e <- 1.5 e^2) from e <= 1/3
        let grow = ((y_int as f64) / 1.5f64.log2()).ceil() as usize;
        Self { fv, fy, y_int, newton: grow + 6, log2_inv_vmin }
    }

    /// Two-plane exponent-seeded `rsqrt(v)` over `ZmExt2`: multi-scale `spline_v2_with_flag` seed + 2 Newton steps
    /// (`~16-22` online rounds instead of up to 443+ rounds of unseeded Newton).
    pub fn eval_zm(&self, p: &mut Party, v: &Aw<ZmExt2>) -> Aw<ZmExt2> {
        let w_min = (2f64).powi(-(self.log2_inv_vmin as i32));
        p.rsqrt_exp_zm_ext2(v, 1.0, w_min, self.fv, self.fv + 1, self.fy, self.y_int, 36)
    }

    pub fn eval_legacy_zm(&self, p: &mut Party, v: &Aw<super::mpc::ring::Zm>) -> Aw<super::mpc::ring::Zm> {
        let w_min = (2f64).powi(-(self.log2_inv_vmin as i32));
        p.rsqrt_exp_zm(v, 1.0, w_min, self.fv, self.fv + 1, self.fy, self.y_int, 36)
    }

    pub fn eval(&self, p: &mut Party, v: &Au) -> Au {
        let fy = self.fy;
        // v at 2^36: v >= 2^-16 keeps >= 20 significant bits; v y^2 <= 1 keeps v y^2 at 2^(36 + 20) inside 2^58
        const FS: u32 = 20;
        const FVN: u32 = 36;
        let vn = if self.fv > FVN { tv(p, v, self.fv + 1, self.fv - FVN) } else { v.lin(|x| x.iter().map(|&a| fp61_mul(a, 1u64 << (FVN - self.fv))).collect()) };
        let one = p.add_const(&Au::zeros(v.len()), 1u64 << fy);
        let mut y = one;
        for _ in 0..self.newton {
            let sq = p.square(&y); // y^2 < 2^(2 y_int), at 2^(2 fy)
            let sq = tv(p, &sq, 2 * fy + 2 * self.y_int + 1, 2 * fy - FS);
            // v y^2 <= 1 (+ rounding) while the iteration approaches from below
            let pr = p.mul(&vn, &sq);
            let pr = tv(p, &pr, FVN + FS + 2, FVN);
            let neg = pr.lin(|x| x.iter().map(|&a| fp61_sub(0, a)).collect());
            let t = p.add_const(&neg, 3u64 << FS);
            let yt = p.mul(&y, &t);
            y = tv(p, &yt, fy + FS + self.y_int + 2, FS + 1);
        }
        y
    }
}

/// The per-row scalar of RMSNorm, `rsqrt(sum_j x'_j^2 / D + c / D)` (`rows x d` in, `rows` out): `x'` at `2^20`, `c` at
/// `2^32`, output at `2^24`, at most `2 sqrt(d)`. This is all of [`rms_norm`] but its last product: a client that
/// defers the norm (`RMS_SCALE`) multiplies its own `x` by this after its projection, `RMSNorm(x) W = s (x * g) W`, so
/// the `d` products per row of `mul_rows`, their truncations and the `d`-wide opening are gone.
pub fn rms_scale(p: &mut Party, x20: &Au, c: &Au, d: usize) -> Au {
    let rows = x20.len() / d;
    assert_eq!(c.len(), rows);
    let sq = p.square(x20); // x'^2 <= 1, at 2^40
    let ss = sq.lin(|v| row_sums(v, d)); // <= d 2^40 <= 2^53, at 2^40
    let ss = tv(p, &ss, 54, 8); // at 2^32, c's scale (one truncation per row)
    let w = ss.add(c);
    // w = sum x'^2 + c in (min(1/4, d/8), 3d/2) (client precondition); v = w / W in (vmin, 3/4)
    let lw = (2 * d).next_power_of_two().trailing_zeros();
    let inv_wmin_log2 = if d >= 2 { 2 } else { 3 }; // 1/4 for d >= 2, d/8 = 1/8 for d = 1
    let rs = Rsqrt::new(32 + lw, lw + inv_wmin_log2); // v > wmin / W
    let y = rs.eval(p, &w); // rsqrt(w / W) < 2^y_int, at 2^fy
    // per row: ys = y sqrt(d / W) (the constant at 2^24) = rsqrt(mean x'^2 + c / d) <= 2 sqrt(d), at 2^24
    let sd = ((d as f64 / (1u64 << lw) as f64).sqrt() * (1u64 << 24) as f64).round() as u64;
    let ys = y.lin(|v| v.iter().map(|&a| fp61_mul(a, sd)).collect());
    tv(p, &ys, rs.y_int + rs.fy + 24 + 1, rs.fy)
}

/// `x' rsqrt(sum_j x'_j^2 / D + c / D)` per row (`rows x d`): `x'` at `2^24` (for the output) and at `2^20` (for the
/// sum of squares; the client sends both encodings of its own values), `c` at `2^32`; output at `2^24`.
pub fn rms_norm(p: &mut Party, x: &Au, x20: &Au, c: &Au, d: usize) -> Au {
    assert_eq!(x20.len(), x.len());
    let ys = rms_scale(p, x20, c, d);
    // x' ys = x / rms, |.| <= sqrt(d); |x'| <= 1 at 2^24 times ys < 2^(log2(2 sqrt d) + 24)
    let pr = p.mul_rows(x, &ys, d);
    let ob = 48 + (((d as f64).sqrt() * 2.0).log2().ceil() as u32) + 1;
    tv(p, &pr, ob, 24)
}

/// `GELU` with the tanh approximation (`gelu_pytorch_tanh`, Gemma's MLP activation).
pub fn gelu_tanh(x: f64) -> f64 {
    0.5 * x * (1.0 + ((2.0 / std::f64::consts::PI).sqrt() * (x + 0.044715 * x * x * x)).tanh())
}

/// `GELU` (tanh form) on `[-64, 64)` with the SiLU table's layout (512 quadratic buckets of width `1/4`, `Q46`), so
/// the client window and the input tick are the same as for `SILU`.
pub fn gelu_table() -> VecSplineTable {
    let t = VecSplineTable::from_fn(9, 15, 2, 46, -GATE_ABS, 2.0 * GATE_ABS, gelu_tanh);
    let bucket = t.width / t.buckets() as f64;
    assert!(GATE_WINDOW <= GATE_ABS - 2.0 * bucket, "gate window reaches the table's last bucket");
    t
}

/// `GELU(g) u` (Gemma's GeGLU), with [`swiglu_op`]'s windows and scales.
pub fn geglu_op(p: &mut Party, g: &Au, u: &Au) -> Au {
    let t = [gelu_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: GATE_FRAC, val_bits: GATE_FRAC + 6 };
    let s = p.spline_to_v(&spec, g, OUT_FRAC, 7); // |gelu| < 64, at 2^24
    let pr = p.mul(&s, u);
    tv(p, &pr, 42 + 15, 42 - OUT_FRAC)
}

/// No parent: the node hangs off the cached prefix (a root of the draft tree).
pub const TREE_ROOT: u32 = u32::MAX;

/// The tree-attention mask of a draft tree of `b = parents.len()` nodes appended after `cached` tokens, for
/// `rows = heads b` score rows of `cols = cached + b` entries (row `r` is node `r % b`): node `i` sees every cached
/// token and exactly the nodes on its own root path, itself included (`true` = masked). A node's parent must come
/// before it (`parents[i] < i` or [`TREE_ROOT`]); the rows of a chain (`parents[i] = i - 1`) are the causal mask.
pub fn tree_mask(parents: &[u32], cached: usize, rows: usize, cols: usize) -> Result<Vec<bool>, String> {
    let b = parents.len();
    if b == 0 || rows % b != 0 || cols != cached + b {
        return Err(format!("tree mask: {b} nodes do not fit {rows} rows of {cols} = {cached} cached + nodes"));
    }
    let mut on_path = vec![false; b * b]; // on_path[i * b + j]: node j is on node i's root path
    for i in 0..b {
        let pa = parents[i];
        if pa != TREE_ROOT {
            let pa = pa as usize;
            if pa >= i {
                return Err(format!("tree mask: node {i} has parent {pa}, not an earlier node"));
            }
            for j in 0..b {
                on_path[i * b + j] = on_path[pa * b + j];
            }
        }
        on_path[i * b + i] = true;
    }
    let mut m = vec![false; rows * cols];
    for r in 0..rows {
        let i = r % b;
        for j in 0..b {
            m[r * cols + cached + j] = !on_path[i * b + j];
        }
    }
    Ok(m)
}

pub fn silu_op(p: &mut Party, g: &Au) -> Au {
    let t = [silu_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: GATE_FRAC, val_bits: GATE_FRAC + 6 };
    p.spline_to_v(&spec, g, OUT_FRAC, 7)
}

pub fn swiglu_op(p: &mut Party, g: &Au, u: &Au) -> Au {
    let s = silu_op(p, g); // |s| < 64, at 2^24
    let pr = p.mul(&s, u); // |s u| < 2^14, at 2^(24 + UP_FRAC) = 2^42
    tv(p, &pr, 42 + 15, 42 - OUT_FRAC)
}

/// `softmax` per row (`rows x len`, scores at `2^18` in `[-32, 0]`; `masked[i]` entries contribute 0).
pub fn soft_max(p: &mut Party, s: &Au, masked: &[bool], len: usize) -> Au {
    assert_eq!(masked.len(), s.len());
    let t = [exp_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: SCORE_FRAC, val_bits: SCORE_FRAC + 6 };
    // the mask is public: evaluate exp only on unmasked entries; masked ones are an authenticated 0
    let idx: Vec<usize> = (0..s.len()).filter(|&i| !masked[i]).collect();
    let eu = p.spline_to_v(&spec, &s.gather(&idx), OUT_FRAC, 2); // (0, 1] (+ table error), at 2^24
    let mut e = Au::zeros(s.len());
    for (k, &i) in idx.iter().enumerate() {
        e.v[i] = eu.v[k];
        e.m[i] = eu.m[k];
    }
    let sum = e.lin(|v| row_sums(v, len)); // [1, len] (the row maximum contributes exp(0) = 1), at 2^24
    // v = sum / W in [1/W, 1), rsqrt(v) <= sqrt(W); 1 / sum = rsqrt(v)^2 / W
    let lw = (2 * len).next_power_of_two().max(2).trailing_zeros();
    let rs = Rsqrt::new(OUT_FRAC + lw, lw); // v >= 1/W
    let y = rs.eval(p, &sum); // at 2^fy
    let inv = p.square(&y); // W / sum, at 2^(2 fy)
    let inv = tv(p, &inv, 2 * rs.fy + lw + 1, 2 * rs.fy - 24 + lw); // 1 / sum, at 2^24
    let pr = p.mul_rows(&e, &inv, len); // <= 1, at 2^48
    tv(p, &pr, 49, 24)
}

// ------------------------------------------------------------------------------------------------------
// Two-plane ZmExt2 ops (`trunc_rns` at 80 B/elem + guard-bucket `spline_v2` + 2-step exponent-seeded `rsqrt_exp_zm`)
// ------------------------------------------------------------------------------------------------------

fn tv_zm(p: &mut Party, x: &Aw<ZmExt2>, vb: u32, s: u32) -> Aw<ZmExt2> {
    if s == 0 { x.clone() } else { ZmExt2::trunc_w(p, x, vb, s, None) }
}

fn row_sums_p<F: Plane>(x: &[u64], group: usize) -> Vec<u64> {
    x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| F::add(s, v))).collect()
}

fn row_sums_zm(x: &Aw<ZmExt2>, group: usize) -> Aw<ZmExt2> {
    x.lin(|v| row_sums_p::<Fp61>(v, group), |v| row_sums_p::<Fm61>(v, group))
}

fn scale_zm(x: &Aw<ZmExt2>, c: i128) -> Aw<ZmExt2> {
    let cf = ZmExt2::from_i128(c);
    x.scale(cf)
}

/// Two-plane `RMS_SCALE` (`trunc_rns` + 2-step exponent-seeded `Rsqrt::eval_zm`).
pub fn rms_scale_zm(p: &mut Party, x20: &Aw<ZmExt2>, c: &Aw<ZmExt2>, d: usize) -> Aw<ZmExt2> {
    let rows = x20.len() / d;
    assert_eq!(c.len(), rows);
    let sq = p.square_r(x20); // x'^2 <= 1, at 2^40
    let ss = row_sums_zm(&sq, d); // <= d 2^40 <= 2^53, at 2^40
    let ss = tv_zm(p, &ss, 54, 8); // at 2^32, c's scale
    let w = ss.add(c);
    let lw = (2 * d).next_power_of_two().trailing_zeros();
    let inv_wmin_log2 = if d >= 2 { 2 } else { 3 };
    let rs = Rsqrt::new(32 + lw, lw + inv_wmin_log2);
    let y = rs.eval_zm(p, &w);
    let sd = ((d as f64 / (1u64 << lw) as f64).sqrt() * (1u64 << 24) as f64).round() as i128;
    let ys = scale_zm(&y, sd);
    tv_zm(p, &ys, rs.y_int + rs.fy + 24 + 1, rs.fy)
}

/// Two-plane `RMS_NORM` (`trunc_rns` + 2-step exponent-seeded `Rsqrt::eval_zm`).
pub fn rms_norm_zm(p: &mut Party, x: &Aw<ZmExt2>, x20: &Aw<ZmExt2>, c: &Aw<ZmExt2>, d: usize) -> Aw<ZmExt2> {
    assert_eq!(x20.len(), x.len());
    let ys = rms_scale_zm(p, x20, c, d);
    let pr = p.mul_rows_r(x, &ys, d);
    let ob = 48 + (((d as f64).sqrt() * 2.0).log2().ceil() as u32) + 1;
    tv_zm(p, &pr, ob, 24)
}

/// Two-plane `SILU` (`spline_to_v2` + `trunc_rns`).
pub fn silu_op_zm(p: &mut Party, g: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let t = [silu_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: GATE_FRAC, val_bits: GATE_FRAC + 6 };
    (&p.spline_to_v2_ext2(&spec, &g.to_au2_ext(), OUT_FRAC, 7)).into()
}

/// Two-plane `SWIGLU` (`spline_to_v2` + 1-round `mul_r` + `trunc_rns`).
pub fn swiglu_op_zm(p: &mut Party, g: &Aw<ZmExt2>, u: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let s = silu_op_zm(p, g);
    let pr = p.mul_r(&s, u);
    tv_zm(p, &pr, 42 + 15, 42 - OUT_FRAC)
}

/// Two-plane `GEGLU` (`spline_to_v2` + 1-round `mul_r` + `trunc_rns`).
pub fn geglu_op_zm(p: &mut Party, g: &Aw<ZmExt2>, u: &Aw<ZmExt2>) -> Aw<ZmExt2> {
    let t = [gelu_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: GATE_FRAC, val_bits: GATE_FRAC + 6 };
    let s: Aw<ZmExt2> = (&p.spline_to_v2_ext2(&spec, &g.to_au2_ext(), OUT_FRAC, 7)).into();
    let pr = p.mul_r(&s, u);
    tv_zm(p, &pr, 42 + 15, 42 - OUT_FRAC)
}

/// Two-plane `SOFT_MAX` (`spline_to_v2` + 2-step exponent-seeded `Rsqrt::eval_zm` + `trunc_rns`).
pub fn soft_max_zm(p: &mut Party, s: &Aw<ZmExt2>, masked: &[bool], len: usize) -> Aw<ZmExt2> {
    assert_eq!(masked.len(), s.len());
    let t = [exp_table()];
    let spec = SplineSpec { tables: &t, tab_of: None, in_frac: SCORE_FRAC, val_bits: SCORE_FRAC + 6 };
    let idx: Vec<usize> = (0..s.len()).filter(|&i| !masked[i]).collect();
    let eu: Aw<ZmExt2> = (&p.spline_to_v2_ext2(&spec, &s.gather(&idx).to_au2_ext(), OUT_FRAC, 2)).into();
    let mut e = Aw::<ZmExt2>::zeros(s.len());
    for (k, &i) in idx.iter().enumerate() {
        e.v[i] = eu.v[k];
        e.m[i] = eu.m[k];
    }
    let sum = row_sums_zm(&e, len);
    let lw = (2 * len).next_power_of_two().max(2).trailing_zeros();
    let rs = Rsqrt::new(OUT_FRAC + lw, lw);
    let y = rs.eval_zm(p, &sum);
    let inv = p.square_r(&y);
    let inv = tv_zm(p, &inv, 2 * rs.fy + lw + 1, 2 * rs.fy - 24 + lw);
    let pr = p.mul_rows_r(&e, &inv, len);
    tv_zm(p, &pr, 49, 24)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Node `i`'s root path by walking parents (independent of [`tree_mask`]'s row propagation).
    fn path(parents: &[u32], i: usize) -> Vec<usize> {
        let mut v = vec![i];
        let mut k = parents[i];
        while k != TREE_ROOT {
            v.push(k as usize);
            k = parents[k as usize];
        }
        v
    }

    #[test]
    fn tree_mask_of_a_chain_is_the_causal_mask() {
        let (b, cached, heads) = (6usize, 5usize, 3usize);
        let parents: Vec<u32> = (0..b).map(|i| if i == 0 { TREE_ROOT } else { (i - 1) as u32 }).collect();
        let m = tree_mask(&parents, cached, heads * b, cached + b).unwrap();
        for r in 0..heads * b {
            for j in 0..cached + b {
                assert_eq!(m[r * (cached + b) + j], j > cached + r % b, "row {r} col {j}");
            }
        }
    }

    #[test]
    fn tree_mask_hides_every_other_branch() {
        // two roots; node 1 and 2 are siblings under 0, 5 a sibling subtree of 3 under 1
        let parents = [TREE_ROOT, 0, 0, 1, 2, 1, TREE_ROOT, 6];
        let (b, cached) = (parents.len(), 4usize);
        let m = tree_mask(&parents, cached, 2 * b, cached + b).unwrap();
        for r in 0..2 * b {
            let p = path(&parents, r % b);
            for j in 0..cached {
                assert!(!m[r * (cached + b) + j]);
            }
            for j in 0..b {
                assert_eq!(m[r * (cached + b) + cached + j], !p.contains(&j), "node {} sees node {j}", r % b);
            }
        }
        // a sibling's row differs from its sibling's in exactly the two siblings' columns
        let (r1, r2) = (1usize, 2usize);
        let diff: Vec<usize> = (0..cached + b).filter(|&j| m[r1 * (cached + b) + j] != m[r2 * (cached + b) + j]).collect();
        assert_eq!(diff, vec![cached + 1, cached + 2]);
    }

    #[test]
    fn rejects_parent_at_or_after_its_child() {
        assert!(tree_mask(&[TREE_ROOT, 1], 3, 2, 5).is_err()); // a node as its own parent
        assert!(tree_mask(&[TREE_ROOT, 2, 0], 3, 3, 6).is_err()); // a forward edge (cycle candidate)
        assert!(tree_mask(&[TREE_ROOT, 0, 1], 3, 3, 6).is_ok());
    }

    #[test]
    fn rejects_tree_that_does_not_fit_the_rows() {
        assert!(tree_mask(&[TREE_ROOT, 0, 0], 4, 4, 7).is_err()); // 4 rows for 3 nodes
        assert!(tree_mask(&[TREE_ROOT, 0, 0], 4, 6, 8).is_err()); // cols != cached + nodes
        assert!(tree_mask(&[], 4, 1, 4).is_err());
    }
}
