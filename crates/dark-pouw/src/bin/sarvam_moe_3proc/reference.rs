//! Cleartext reference of [`super::moe::moe_forward`] on the same integer weights and input, with a propagated bound
//! on how far the custodians' output may lie from it.
//!
//! The reference computes exact integer projections, `f64` sigmoid, SiLU and normalizer, and the router's order
//! "higher `round(sigmoid 2^FS) + bias`, then lower expert index". The custodians differ from it only through the gates:
//! the spline tables' interpolation (their `sup_error` over both window cases), the truncation of a spline's input to
//! its tick, and the verified truncations' error at each output scale (`tu` output ulps: `1.5` for the bit-dealt
//! `trunc_v`, `round + {-1, 0, 1}`, and `2` for `trunc_rns`, `MoeRing::TRUNC_ULPS`). [`RefOut::err`] carries those errors through
//! the products to every output element (first- and second-order terms); a selection is compared only when its k-th
//! gap exceeds twice [`RefOut::score_err`] (otherwise two orders are both within the gates' error).

use super::moe::{sigmoid, silu, Tables, FA, FG, FS, FW, FY};
use super::weights::{MoeWeights, QMat};

/// `w x` exactly, for one row of `i32` weights and integer `x`.
fn dot_i(w: &[i32], x: &[i64]) -> i128 {
    w.iter().zip(x).map(|(&a, &b)| a as i128 * b as i128).sum()
}

/// Row `r` of a [`QMat`] times integer `x`, exactly.
fn dot_q(m: &QMat, r: usize, x: &[i64]) -> i128 {
    let (codes, lut) = m.row(r);
    codes.iter().zip(x).map(|(&c, &b)| lut[c as usize] as i128 * b as i128).sum()
}

pub struct RefOut {
    /// `t x d`
    pub y: Vec<f64>,
    /// `t x d`: bound on `|y_custodians - y|`
    pub err: Vec<f64>,
    /// per token, the selected experts in selection order
    pub sel: Vec<Vec<usize>>,
    /// per token, the gap between the `k`-th and the `k+1`-th selection score (real units)
    pub gap: Vec<f64>,
    /// bound on a custodian score's distance from `sigmoid(l)`
    pub score_err: f64,
    /// largest `|logit|`, `|gate|`, `|up|`, `|act|`, `|y|` seen (for the public bounds)
    pub maxima: [f64; 5],
    /// smallest `sum_i w_i`
    pub min_sum: f64,
}

pub fn reference(w: &MoeWeights, x: &[i64], t: usize, tabs: &Tables, tu: f64) -> RefOut {
    let sh = w.sh;
    let (d, f, e, k) = (sh.d, sh.f, sh.e, sh.k);
    assert_eq!(x.len(), t * d);
    let g_scale = 2f64.powi(-(FG as i32));
    let w_scale = 2f64.powi(-(FW as i32));
    // one truncation's error at the activation scale
    let ua = tu * 2f64.powi(-(FA as i32));
    let st = &tabs.sigmoid[0];
    let sl = &tabs.silu[0];
    // score: table error, input truncated to the tick (|sigmoid'| <= 1/4), output truncated to 2^-FS
    let score_err = st.sup_error(sigmoid) + st.tick() / 4.0 + tu * 2f64.powi(-(FS as i32));
    // silu: table error, input tick (|silu'| <= 1.1), output truncated to 2^-FA
    let silu_err = sl.sup_error(silu) + 1.1 * sl.tick() + ua;
    let mut y = vec![0f64; t * d];
    let mut err = vec![tu * 2f64.powi(-(FY as i32)); t * d];
    let mut sel = Vec::with_capacity(t);
    let mut gap = Vec::with_capacity(t);
    let mut mx = [0f64; 5];
    let mut min_sum = f64::INFINITY;
    for ti in 0..t {
        let xt = &x[ti * d..(ti + 1) * d];
        let sig: Vec<f64> = (0..e)
            .map(|j| {
                let l = dot_i(&w.router[j * d..(j + 1) * d], xt) as f64 * g_scale;
                mx[0] = mx[0].max(l.abs());
                sigmoid(l)
            })
            .collect();
        let s: Vec<i64> = sig.iter().map(|&v| (v * (1u64 << FS) as f64).round() as i64).collect();
        let c: Vec<i64> = (0..e).map(|j| s[j] + w.bias[j]).collect();
        let mut order: Vec<usize> = (0..e).collect();
        order.sort_by(|&a, &b| c[b].cmp(&c[a]).then(a.cmp(&b)));
        let chosen: Vec<usize> = order[..k].to_vec();
        gap.push(if k < e { (c[order[k - 1]] - c[order[k]]) as f64 / (1u64 << FS) as f64 } else { f64::INFINITY });
        let ws: Vec<f64> = chosen.iter().map(|&j| s[j] as f64 / (1u64 << FS) as f64).collect();
        let sum: f64 = ws.iter().sum();
        min_sum = min_sum.min(sum);
        let scale = w.scale16 as f64 / 16.0;
        let dw = score_err + 2f64.powi(-(FS as i32 + 1));
        let yt = &mut y[ti * d..(ti + 1) * d];
        let et = &mut err[ti * d..(ti + 1) * d];
        // one FFN: gate weight gw with error dg; adds its output and its error bound
        // gate_up rows g0.. (ff gate rows then ff up rows); down(o, j) the down weight
        let mut ffn = |gate_up: &QMat, g0: usize, down: &dyn Fn(usize, usize) -> i32, ff: usize, gw: f64, dg: f64, mx: &mut [f64; 5]| {
            let mut h = vec![0f64; ff];
            let mut dh = vec![0f64; ff];
            for j in 0..ff {
                let g = dot_q(gate_up, g0 + j, xt) as f64 * g_scale;
                let u = dot_q(gate_up, g0 + ff + j, xt) as f64 * g_scale;
                mx[1] = mx[1].max(g.abs());
                mx[2] = mx[2].max(u.abs());
                let sv = silu(g);
                let a = sv * u;
                mx[3] = mx[3].max(a.abs());
                let da = u.abs() * silu_err + sv.abs() * ua + silu_err * ua + ua;
                h[j] = gw * a;
                dh[j] = if dg == 0.0 && gw == 1.0 { da } else { gw.abs() * da + a.abs() * dg + da * dg + ua };
            }
            for (o, (yo, eo)) in yt.iter_mut().zip(et.iter_mut()).enumerate() {
                let (mut acc, mut ae) = (0f64, 0f64);
                for j in 0..ff {
                    let wd = down(o, j) as f64;
                    acc += wd * h[j];
                    ae += wd.abs() * dh[j];
                }
                *yo += acc * w_scale;
                *eo += ae * w_scale;
            }
        };
        for (i, &ex) in chosen.iter().enumerate() {
            let gw = scale * ws[i] / sum;
            let dg = gw * (dw / ws[i] + k as f64 * dw / sum + 4.0 * ua) + ua;
            let dn = |o: usize, j: usize| w.down.get(ex * d + o, j);
            ffn(&w.gate_up, ex * 2 * f, &dn, f, gw, dg, &mut mx);
        }
        if sh.fs > 0 {
            let dn = |o: usize, j: usize| w.sh_down.get(o, j);
            ffn(&w.sh_gate_up, 0, &dn, sh.fs, 1.0, 0.0, &mut mx);
        }
        for &v in yt.iter() {
            mx[4] = mx[4].max(v.abs());
        }
        sel.push(chosen);
    }
    RefOut { y, err, sel, gap, score_err, maxima: mx, min_sum }
}
