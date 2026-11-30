//! Cleartext reference of [`super::moe::moe_forward`] on the same integer weights and input: exact integer
//! projections, `f64` sigmoid, SiLU and normalizer, and the router's order "higher `round(sigmoid 2^FS) + bias`, then
//! lower expert index". The custodians differ from it only through the gates' approximations (spline interpolation and
//! the verified truncations' `+-1`), which can also flip a selection whose two scores lie within those errors; the
//! report counts such tokens instead of hiding them.

use super::moe::{FG, FS, FW, FX};
use super::weights::MoeWeights;

fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

fn silu(x: f64) -> f64 {
    x * sigmoid(x)
}

/// `w x` exactly, for one row of `i32` weights and integer `x`.
fn dot_i(w: &[i32], x: &[i64]) -> i128 {
    w.iter().zip(x).map(|(&a, &b)| a as i128 * b as i128).sum()
}

pub struct RefOut {
    /// `t x d`
    pub y: Vec<f64>,
    /// per token, the selected experts in selection order
    pub sel: Vec<Vec<usize>>,
    /// per token, the gap between the `k`-th and the `k+1`-th selection score (real units)
    pub gap: Vec<f64>,
    /// largest `|logit|`, `|gate|`, `|up|`, `|act|`, `|y|` seen (for the public bounds)
    pub maxima: [f64; 5],
    /// smallest `sum_i w_i`
    pub min_sum: f64,
}

/// `x`: `t x d` integers at `2^FX`.
pub fn reference(w: &MoeWeights, x: &[i64], t: usize) -> RefOut {
    let sh = w.sh;
    let (d, f, e, k) = (sh.d, sh.f, sh.e, sh.k);
    assert_eq!(x.len(), t * d);
    let g_scale = 2f64.powi(-(FG as i32));
    let w_scale = 2f64.powi(-(FW as i32));
    let mut y = vec![0f64; t * d];
    let mut sel = Vec::with_capacity(t);
    let mut gap = Vec::with_capacity(t);
    let mut mx = [0f64; 5];
    let mut min_sum = f64::INFINITY;
    for ti in 0..t {
        let xt = &x[ti * d..(ti + 1) * d];
        let s: Vec<i64> = (0..e)
            .map(|j| {
                let l = dot_i(&w.router[j * d..(j + 1) * d], xt) as f64 * g_scale;
                mx[0] = mx[0].max(l.abs());
                (sigmoid(l) * (1u64 << FS) as f64).round() as i64
            })
            .collect();
        let c: Vec<i64> = (0..e).map(|j| s[j] + w.bias[j]).collect();
        let mut order: Vec<usize> = (0..e).collect();
        order.sort_by(|&a, &b| c[b].cmp(&c[a]).then(a.cmp(&b)));
        let chosen: Vec<usize> = order[..k].to_vec();
        gap.push(if k < e { (c[order[k - 1]] - c[order[k]]) as f64 / (1u64 << FS) as f64 } else { f64::INFINITY });
        let ws: Vec<f64> = chosen.iter().map(|&j| s[j] as f64 / (1u64 << FS) as f64).collect();
        let sum: f64 = ws.iter().sum();
        min_sum = min_sum.min(sum);
        let scale = w.scale16 as f64 / 16.0;
        let yt = &mut y[ti * d..(ti + 1) * d];
        let mut ffn = |gate_up: &[i32], down: &dyn Fn(usize, usize) -> i32, ff: usize, gw: f64, mx: &mut [f64; 5]| {
            let mut h = vec![0f64; ff];
            for j in 0..ff {
                let g = dot_i(&gate_up[j * d..(j + 1) * d], xt) as f64 * g_scale;
                let u = dot_i(&gate_up[(ff + j) * d..(ff + j + 1) * d], xt) as f64 * g_scale;
                mx[1] = mx[1].max(g.abs());
                mx[2] = mx[2].max(u.abs());
                let a = silu(g) * u;
                mx[3] = mx[3].max(a.abs());
                h[j] = gw * a;
            }
            for (o, yo) in yt.iter_mut().enumerate() {
                let acc: f64 = (0..ff).map(|j| down(o, j) as f64 * h[j]).sum();
                *yo += acc * w_scale;
            }
        };
        for (i, &ex) in chosen.iter().enumerate() {
            let gw = scale * ws[i] / sum;
            let gu = &w.gate_up[ex * 2 * f * d..(ex + 1) * 2 * f * d];
            let dn = |o: usize, j: usize| w.down[o * e * f + ex * f + j];
            ffn(gu, &dn, f, gw, &mut mx);
        }
        if sh.fs > 0 {
            let dn = |o: usize, j: usize| w.sh_down[o * sh.fs + j];
            ffn(&w.sh_gate_up, &dn, sh.fs, 1.0, &mut mx);
        }
        for &v in yt.iter() {
            mx[4] = mx[4].max(v.abs());
        }
        sel.push(chosen);
    }
    let _ = FX;
    RefOut { y, sel, gap, maxima: mx, min_sum }
}
