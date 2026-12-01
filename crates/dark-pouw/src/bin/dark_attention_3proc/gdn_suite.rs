//! The GDN suite's client side: data, the `f64` reference of the recurrence, the three-process runs and the
//! deviation classes (moved out of `gdn.rs`, which other binaries include for the protocol alone).

use super::*;
use gdn::*;

// ------------------------------------------------------------------------------------------------------

/// Client data at the fixed-point scales: `S_0` (from a cleartext warm-up of `warm` tokens from zero), then per step
/// `k`, `q`, `v`, `a`, `b`; and the `f64` reference outputs of the recurrence from those integers.
pub struct GdnData {
    pub flat: Vec<i64>,
    pub max_v: f64,
    pub reference: Vec<f64>,
    pub max_state: f64,
    pub max_row: f64,
}

pub fn draw(sh: &GdnShape, seed: &[u8; 32], warm: usize) -> GdnData {
    let (h, dk, dv) = (sh.heads, sh.dk, sh.dv);
    let mut s = Stream::new(seed, "client/gdn/data", 0);
    let unit = |s: &mut Stream, n: usize, scale: f64| -> Vec<f64> {
        let x: Vec<f64> = (0..n).map(|_| gauss(s)).collect();
        let nn = x.iter().map(|y| y * y).sum::<f64>().sqrt();
        x.iter().map(|y| y / nn * scale).collect()
    };
    let qs = 1.0 / (dk as f64).sqrt();
    let token = |s: &mut Stream| -> (Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<Vec<f64>>, Vec<f64>, Vec<f64>) {
        let k: Vec<Vec<f64>> = (0..h).map(|_| unit(s, dk, 1.0)).collect();
        let q: Vec<Vec<f64>> = (0..h).map(|_| unit(s, dk, qs)).collect();
        let v: Vec<Vec<f64>> = (0..h).map(|_| (0..dv).map(|_| (2.0 * gauss(s)).clamp(-30.0, 30.0)).collect()).collect();
        let a: Vec<f64> = (0..h).map(|_| (gauss(s) * 2.0 - 1.0).clamp(-sh.gate_bound, sh.gate_bound)).collect();
        let b: Vec<f64> = (0..h).map(|_| (gauss(s) * 2.0).clamp(-sh.gate_bound, sh.gate_bound)).collect();
        (k, q, v, a, b)
    };
    let q_fx = |x: f64, f: u32| (x * 2f64.powi(f as i32)).round() as i64;
    let back = |x: i64, f: u32| x as f64 / 2f64.powi(f as i32);
    // recurrence on the dequantized integers
    let mut st: Vec<Vec<f64>> = vec![vec![0.0; dk * dv]; h];
    let mut max_state = 0.0f64;
    let mut max_row = 0.0f64;
    let stepf = |st: &mut Vec<Vec<f64>>, k: &[Vec<f64>], q: &[Vec<f64>], v: &[Vec<f64>], a: &[f64], b: &[f64], max_state: &mut f64, max_row: &mut f64| -> Vec<f64> {
        let mut o = Vec::with_capacity(h * dv);
        for i in 0..h {
            let al = (-sh.a_coef[i] * softplus(a[i])).exp();
            let be = 1.0 / (1.0 + (-b[i]).exp());
            let s = &mut st[i];
            s.iter_mut().for_each(|x| *x *= al);
            let mut u = vec![0.0f64; dv];
            for r in 0..dk {
                for c in 0..dv {
                    u[c] += s[r * dv + c] * k[i][r];
                }
            }
            let delta: Vec<f64> = (0..dv).map(|c| be * (v[i][c] - u[c])).collect();
            for r in 0..dk {
                for c in 0..dv {
                    s[r * dv + c] += k[i][r] * delta[c];
                }
            }
            let mut oi = vec![0.0f64; dv];
            for r in 0..dk {
                for c in 0..dv {
                    oi[c] += s[r * dv + c] * q[i][r];
                }
            }
            *max_state = s.iter().fold(*max_state, |m, x| m.max(x.abs()));
            *max_row = u.iter().chain(&delta).chain(&oi).fold(*max_row, |m, x| m.max(x.abs()));
            o.extend(oi);
        }
        o
    };
    let quant = |x: &[Vec<f64>], f: u32| -> Vec<Vec<f64>> { x.iter().map(|r| r.iter().map(|&y| back(q_fx(y, f), f)).collect()).collect() };
    for _ in 0..warm {
        let (k, q, v, a, b) = token(&mut s);
        stepf(&mut st, &quant(&k, FK), &quant(&q, FK), &quant(&v, FV), &a.iter().map(|&y| back(q_fx(y, FG), FG)).collect::<Vec<_>>(), &b.iter().map(|&y| back(q_fx(y, FG), FG)).collect::<Vec<_>>(), &mut max_state, &mut max_row);
    }
    // S_0 at 2^FS, and the reference continues from the quantized S_0
    let mut flat: Vec<i64> = Vec::with_capacity(sh.input_len());
    for si in st.iter_mut() {
        for x in si.iter_mut() {
            let qi = q_fx(*x, FS);
            flat.push(qi);
            *x = back(qi, FS);
        }
    }
    let mut reference = Vec::with_capacity(sh.steps * h * dv);
    for _ in 0..sh.steps {
        let (k, q, v, a, b) = token(&mut s);
        let (kq, qq, vq) = (quant(&k, FK), quant(&q, FK), quant(&v, FV));
        let aq: Vec<i64> = a.iter().map(|&y| q_fx(y, FG)).collect();
        let bq: Vec<i64> = b.iter().map(|&y| q_fx(y, FG)).collect();
        for r in &k {
            flat.extend(r.iter().map(|&y| q_fx(y, FK)));
        }
        for r in &q {
            flat.extend(r.iter().map(|&y| q_fx(y, FK)));
        }
        for r in &v {
            flat.extend(r.iter().map(|&y| q_fx(y, FV)));
        }
        flat.extend(&aq);
        flat.extend(&bq);
        let af: Vec<f64> = aq.iter().map(|&y| back(y, FG)).collect();
        let bf: Vec<f64> = bq.iter().map(|&y| back(y, FG)).collect();
        reference.extend(stepf(&mut st, &kq, &qq, &vq, &af, &bf, &mut max_state, &mut max_row));
    }
    let max_v = flat[h * dk * dv..].chunks(sh.tok_len()).flat_map(|t| t[2 * h * dk..2 * h * dk + h * dv].iter()).fold(0.0f64, |m, &x| m.max(back(x, FV).abs()));
    GdnData { flat, max_v, reference, max_state, max_row }
}

pub struct GdnRun {
    pub online_ms: f64,
    pub err: f64,
    pub max_out: f64,
    pub max_state: f64,
    pub client_mac_ok: bool,
    pub custodians: Vec<String>,
}

pub fn run(sh: &GdnShape, threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<GdnRun, String> {
    let data = draw(sh, &urandom32(), 48);
    if data.max_v >= 2f64.powi(VB as i32) || data.max_state >= 2f64.powi(SB as i32) || data.max_row >= 2f64.powi(RB as i32) {
        return Err(format!("client: v {:.3}, state {:.3} or rows {:.3} outside the public bounds 2^{VB}, 2^{SB}, 2^{RB}", data.max_v, data.max_state, data.max_row));
    }
    let (o, client_mac_ok, stats, online_ms) = run_procs(&sh.args(), &data.flat, sh.steps * sh.heads * sh.dv, "gdn_o", threads, tamper, weaken)?;
    let of: Vec<f64> = o.iter().map(|&x| fp_signed(x) as f64 / 2f64.powi(FV as i32)).collect();
    let err = of.iter().zip(&data.reference).fold(0.0f64, |m, (a, b)| m.max((a - b).abs()));
    let max_out = data.reference.iter().fold(0.0f64, |m, x| m.max(x.abs()));
    let mac_checked = !weaken.unwrap_or("").split(',').any(|w| w == "mac");
    if mac_checked && !client_mac_ok {
        return Err("CLIENT_MAC_REJECT".into());
    }
    Ok(GdnRun { online_ms, err, max_out, max_state: data.max_state, client_mac_ok, custodians: stats })
}

/// GDN deviation classes: (tamper class, deviating custodian, what it does).
pub const CLASSES: [(&str, usize, &str); 13] = [
    ("gdn_setup_forward", 0, "forwards its re-randomized share of the initial state with 16 added to one entry"),
    ("gdn_key_forward", 1, "forwards its re-randomized share of [k; q] with 1/4 added to one entry"),
    ("gdn_state_local", 2, "adds 64 to one entry of its local [k; q] S_0 product before authenticating it"),
    ("gdn_inner_local", 0, "adds 1/4 to q_j . k_1 in its local [k; q] K_c^T product before authenticating it"),
    ("gdn_row_forward", 1, "forwards its re-randomized share of the rows [S_0^T k; S_0^T q] with 64 added to one entry"),
    ("gdn_coef_forward", 0, "forwards its re-randomized share of the u coefficients with 1/4 added to one entry"),
    ("gdn_sum_local", 2, "adds 4 to one entry of its local u product before authenticating it"),
    ("gdn_delta_forward", 1, "forwards its re-randomized share of delta_j with 1 added to one entry"),
    ("gdn_coef_forward_o", 2, "forwards its re-randomized share of the o coefficients with 1/4 added to one entry"),
    ("gdn_out_local", 0, "adds 4 to one entry of its local o product before authenticating it"),
    ("gdn_update_forward", 1, "forwards its re-randomized share of the chunk-end rows w_r delta_r with 64 added to one entry"),
    ("gdn_update_local", 2, "adds 128 to one entry of its local chunk-end K^T delta' product before authenticating it"),
    ("gdn_state_forward", 0, "forwards its re-randomized share of the new state with 16 added to one entry (caught when the next chunk uses it)"),
];
