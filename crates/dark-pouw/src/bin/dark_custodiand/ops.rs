//! The nonlinear ops a client hands to the custodians, on authenticated additive `Fp61` shares with the verified
//! gates of `bonsai27b_full_layer0_3proc/vgates.rs` (every truncation and spline under two dealers, range-checked).
//!
//! Client preconditions (checked by the client on its own values before sharing; a violation aborts there):
//! - `rms_norm`: rows pre-scaled by a power of two `2^-e` (secret to the custodians) with `max |x'| <= 1`; the row value
//!   `c = D eps 2^(-2e)` is shared with the row, so `x' rsqrt(sum x'^2 / D + eps 2^(-2e)) = x rsqrt(mean x^2 + eps)`
//!   exactly. `e` is the larger of the exponent that puts `max |x'|` in `(1/2, 1]` and the smallest with `c < D` (then
//!   `c >= D/4`), so `w = sum x'^2 + c` lies in `(1/4, 2 D)`.
//! - `silu`, `swiglu`: `|gate| < 64`; `swiglu`: `|up| < 256`.
//! - `soft_max`: rows shifted by their maximum and clamped below at `-32` (`softmax(s - m) = softmax(s)`;
//!   `exp(-32) < 1.3e-14`), so every entry is in `[-32, 0]`; masked entries are named by a public bitmap.
//!
//! Fixed point (fraction bits): inputs `x'` at `2^24`, gate at `2^17`, up at `2^18`, scores at `2^18`; every output at
//! `2^24`.

use super::mpc::*;
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub};
use dark_nonlin::vec_spline3pc::VecSplineTable;

pub const OUT_FRAC: u32 = 24;
pub const X_FRAC: u32 = 24;
pub const GATE_FRAC: u32 = 17; // the SiLU table tick: the spline needs no input truncation
pub const UP_FRAC: u32 = 18;
pub const SCORE_FRAC: u32 = 18; // the exp table tick
pub const GATE_ABS: f64 = 64.0;
pub const UP_ABS: f64 = 256.0;
pub const SCORE_MIN: f64 = -32.0;

pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

/// `SiLU` on `[-64, 64)`: 2048 quadratic buckets of width `1/16` (24-bit ring, tick `2^-17`), `Q46`. Worst case over
/// both window cases (a run evaluates bucket `b` or `b + 1`): `3.6e-6` (`VecSplineTable::sup_error`).
pub fn silu_table() -> VecSplineTable {
    VecSplineTable::from_fn(11, 13, 2, 46, -GATE_ABS, 2.0 * GATE_ABS, silu)
}

/// `exp(min(x, 1))` on `[-32, 32)`: 2048 quadratic buckets of width `1/32` (24-bit ring, tick `2^-18`), `Q46`. Inputs
/// are `<= 0`; the clamp's kink at 1 is more than a bucket away from every input, so both window cases are smooth.
pub fn exp_table() -> VecSplineTable {
    VecSplineTable::from_fn(11, 13, 2, 46, SCORE_MIN, -2.0 * SCORE_MIN, |x| x.min(1.0).exp())
}

fn row_sums(x: &[u64], group: usize) -> Vec<u64> {
    x.chunks_exact(group).map(|c| c.iter().fold(0, |s, &v| fp61_add(s, v))).collect()
}

/// Verified truncation `round(x / 2^s)` of `|x| < 2^vb`.
fn tv(p: &mut Party, x: &Au, vb: u32, s: u32) -> Au {
    if s == 0 { x.clone() } else { p.trunc_v(x, vb, s, true, None) }
}

/// `rsqrt(v)` for `v` at `2^fv` with `0 < v < 1` (callers pass `w / W` for a power of two `W` by reading `w`'s
/// integer at `log2 W` more fraction bits): spline seed `rsqrt(max(v, 1/64))`, then `newton` steps
/// `y <- y (3 - v y^2) / 2`, which increase towards `v^-1/2` from below. `y >= 1` keeps `y^2` at full relative
/// precision. `y` at `2^fy`, `y < 2^y_int`, `fy` the largest (up to 24) that keeps `y^2` inside the truncation domain.
pub struct Rsqrt {
    pub table: VecSplineTable,
    pub fv: u32,
    pub fy: u32,
    pub y_int: u32,
    pub newton: usize,
}

impl Rsqrt {
    pub fn new(fv: u32, y_int: u32, newton: usize) -> Self {
        let table = VecSplineTable::quad256(-1.0 / 64.0, 1.0, |v| 1.0 / v.max(1.0 / 64.0).sqrt());
        let fy = ((57 - 2 * y_int) / 2).min(24);
        assert!(fy >= 20, "rsqrt: y bound 2^{y_int} leaves fewer than 20 fraction bits");
        Self { table, fv, fy, y_int, newton }
    }

    pub fn eval(&self, p: &mut Party, v: &Au) -> Au {
        let tables = [self.table.clone()];
        let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: self.fv, val_bits: self.fv + 1 };
        let fy = self.fy;
        let mut y = p.spline_to_v(&spec, v, fy, self.y_int);
        const FS: u32 = 20;
        const FVN: u32 = 30;
        let vn = if self.fv > FVN { tv(p, v, self.fv + 1, self.fv - FVN) } else { v.lin(|x| x.iter().map(|&a| fp61_mul(a, 1u64 << (FVN - self.fv))).collect()) };
        for _ in 0..self.newton {
            let sq = p.square(&y); // y^2 < 2^(2 y_int), at 2^(2 fy)
            let sq = tv(p, &sq, 2 * fy + 2 * self.y_int + 1, 2 * fy - FS);
            // v y^2 <= 1 (+ the seed's error) while the iteration approaches from below.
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

/// `x' rsqrt(sum_j x'_j^2 / D + c / D)` per row (`rows x d`, `x'` at `2^24`, `c` at `2^32`), output at `2^24`.
pub fn rms_norm(p: &mut Party, x: &Au, c: &Au, d: usize) -> Au {
    let rows = x.len() / d;
    assert_eq!(c.len(), rows);
    // sum of squares from x' at 2^16 (|x'| <= 1): <= d 2^32 < 2^45
    let xs = tv(p, x, X_FRAC + 1, X_FRAC - 16);
    let sq = p.square(&xs);
    let ss = sq.lin(|v| row_sums(v, d));
    let w = ss.add(c);
    // w = sum x'^2 + c in (1/4, 2 d) (client precondition); v = w / W in (1/(4W), 1)
    let lw = (2 * d).next_power_of_two().trailing_zeros();
    let y_int = (lw + 2).div_ceil(2); // v > 1/(4W): rsqrt(v) < 2 sqrt(W) <= 2^y_int
    let rs = Rsqrt::new(32 + lw, y_int, 14);
    let y = rs.eval(p, &w); // rsqrt(w / W), at 2^fy
    let pr = p.mul_rows(x, &y, d); // |x' y| <= sqrt(W), at 2^(24 + fy)
    let pr = tv(p, &pr, 24 + rs.fy + y_int + 1, rs.fy); // at 2^24
    // x rsqrt(mean x^2 + eps) = x' y sqrt(d / W); |result| <= sqrt(d). The constant at 2^24 (relative rounding 2^-25).
    let sd = ((d as f64 / (1u64 << lw) as f64).sqrt() * (1u64 << 24) as f64).round() as u64;
    let out = pr.lin(|v| v.iter().map(|&a| fp61_mul(a, sd)).collect());
    let ob = 48 + (((d as f64).sqrt()).log2().ceil() as u32) + 1;
    tv(p, &out, ob, 24)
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
    let mut e = p.spline_to_v(&spec, s, OUT_FRAC, 1); // (0, 1], at 2^24
    for (i, &mk) in masked.iter().enumerate() {
        if mk {
            e.v[i] = 0;
            e.m[i] = 0;
        }
    }
    let sum = e.lin(|v| row_sums(v, len)); // [1, len] (the row maximum contributes exp(0) = 1), at 2^24
    // v = sum / W in [1/W, 1), rsqrt(v) <= sqrt(W); 1 / sum = rsqrt(v)^2 / W
    let lw = (2 * len).next_power_of_two().max(2).trailing_zeros();
    let y_int = lw.div_ceil(2) + 1;
    let rs = Rsqrt::new(OUT_FRAC + lw, y_int, 10);
    let y = rs.eval(p, &sum); // at 2^fy
    let inv = p.square(&y); // W / sum, at 2^(2 fy)
    let inv = tv(p, &inv, 2 * rs.fy + lw + 1, 2 * rs.fy - 24 + lw); // 1 / sum, at 2^24
    let pr = p.mul_rows(&e, &inv, len); // <= 1, at 2^48
    tv(p, &pr, 49, 24)
}
