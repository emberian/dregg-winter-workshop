//! Gated DeltaNet decode on three custodians: the state is touched once per chunk of `C` tokens, so the per-token
//! traffic is `O(d_k + d_v + C)` per head and independent of the context length.
//!
//! ## The recurrence (Qwen3.5 linear attention, per head)
//! `S <- alpha S`, `u = S^T k`, `delta = beta (v - u)`, `S <- S + k delta^T`, `o = S^T q`, with `S` (`d_k x d_v`)
//! secret, and the token's `k`, `q` (L2-normalized), `v`, `alpha = exp(-A softplus(a))`, `beta = sigmoid(b)` secret
//! (`a`, `b` are projections of the token; `A = exp(A_log)` is a public per-head weight).
//!
//! ## Chunked form
//! Inside a chunk that starts from `S_0`, write `E_j = alpha_j [E_{j-1}, 1]` (length `j`; `E_1 = [alpha_1]`), so
//! `E_j[0] = alpha_1 ... alpha_j` and `E_j[r] = alpha_{r+1} ... alpha_j` for `1 <= r < j`. Unrolling the recurrence:
//!
//! * `u_j = E_j[0] S_0^T k_j + sum_{r<j} E_j[r] (k_r . k_j) delta_r`,
//! * `delta_j = beta_j (v_j - u_j)`,
//! * `o_j = E_j[0] S_0^T q_j + sum_{r<j} E_j[r] (k_r . q_j) delta_r + (k_j . q_j) delta_j`,
//! * at the chunk end, `S_C = E_C[0] S_0 + sum_{r<C} E_C[r] k_r delta_r^T + k_C delta_C^T`.
//!
//! A secret scalar times the `d_k x d_v` state appears only at the chunk end. Per token the products are
//! `[k; q] S_0` (`2 x d_v` outputs), `[k; q] K_c^T` (`2 j`), the coefficients (`2 j` Beaver products), two weighted
//! sums of the rows `[S_0^T k or q; delta_1 ..]` (`d_v` each) and `beta (v - u)` (`d_v`): `O(d_k + d_v + j)` elements.
//! The chunk end costs `O(d_k d_v)`, once per `C` tokens. The decay vector `E_j` is a running product of values in
//! `(0, 1]`: no exponential of a difference of log-decays, whose range would be unbounded.
//!
//! ## Security
//! As `rep.rs` and `mpc.rs`: three custodians, at most one actively malicious, abort. Every product of two
//! replicated operands is authenticated by `auth3` and checked by a Freivalds test against the authenticated
//! operands before any gate opens a value computed from it; the coefficient and gate products are the verified
//! Beaver products, truncations and splines of `mpc.rs` / `vgates.rs`.
//!
//! ## Fixed point
//! `k`, `q` at `2^FK`; `v`, `u`, `delta`, `o` and the rows `S_0^T k` at `2^FV`; `S` at `2^FS`; `alpha`, `beta`, `E`,
//! the inner products and the coefficients at `2^FA`; `a`, `b` at `2^FG`. Public magnitude bounds (checked by the
//! client on its data): `|v| < 2^VB`, `|S_ij| < 2^SB` throughout. The gate inputs `a`, `b` are within the public
//! `gate_bound`, which `projection_in_table` (`lean/Hfhss/MaxFreeSoftmax.lean`) proves from the projection weights and
//! the RMSNorm's norm bound (Qwen3.5-0.8B: at most 106, printed by `attention_falsifiers`).

use super::mpc::ring::{Arith, Aw, Ring, Zm};
use super::mpc::{Au, Party, SplineSpec};
use super::rep::{local_product, replicate, transpose, vadd, vsub, Item, Layout, ProdCheck, Rep, RepSeeds};
use super::rep_r::{local_product_r, replicate_r, transpose as transpose_r, ItemR, ProdCheckR, RepR};
use dark_nonlin::field61::fp61_mul;
use dark_nonlin::vec_spline3pc::VecSplineTable;

pub const FK: u32 = 20;
pub const FV: u32 = 16;
pub const FS: u32 = 20;
pub const FA: u32 = 28;
pub const FG: u32 = 20;
pub const VB: u32 = 6;
pub const SB: u32 = 8;
/// `|S^T k|, |S^T q|, |u|, |delta|, |o| < 2^RB`: `|S^T k|_j <= |S e_j| |k| <= sqrt(d_k) 2^SB = 2^(SB + 3.5)` with
/// `d_k <= 128`, and `|delta| <= |v| + |u| < 2^VB + 2^(SB + 3.5) < 2^(SB + 4)`. The client checks its data against it.
pub const RB: u32 = SB + 4;

/// Public shape of a GDN run.
#[derive(Clone, Debug)]
pub struct GdnShape {
    pub heads: usize,
    pub dk: usize,
    pub dv: usize,
    pub chunk: usize,
    /// tokens decoded
    pub steps: usize,
    /// per-head `A = exp(A_log)`
    pub a_coef: Vec<f64>,
    /// public bound on `|a|`, `|b|` (the gate splines' inputs)
    pub gate_bound: f64,
}

impl GdnShape {
    pub fn args(&self) -> Vec<String> {
        vec![
            "--gdn-shape".into(),
            format!("{},{},{},{},{},{},{}", self.heads, self.dk, self.dv, self.chunk, self.steps, self.a_coef.iter().map(|a| format!("{a:.17e}")).collect::<Vec<_>>().join(":"), self.gate_bound),
        ]
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        let p: Vec<&str> = s.split(',').collect();
        if p.len() != 7 {
            return Err(format!("bad gdn shape {s}"));
        }
        let u = |x: &str| x.parse::<usize>().map_err(|e| format!("gdn shape {s}: {e}"));
        let a_coef = p[5].split(':').map(|x| x.parse::<f64>().map_err(|e| format!("gdn shape {s}: {e}"))).collect::<Result<Vec<_>, _>>()?;
        let gate_bound = p[6].parse::<f64>().map_err(|e| format!("gdn shape {s}: {e}"))?;
        let sh = GdnShape { heads: u(p[0])?, dk: u(p[1])?, dv: u(p[2])?, chunk: u(p[3])?, steps: u(p[4])?, a_coef, gate_bound };
        if sh.a_coef.len() != sh.heads || sh.chunk == 0 || sh.dk > 128 || !(sh.gate_bound > 0.0 && sh.gate_bound < 1000.0) {
            return Err(format!("bad gdn shape {s}"));
        }
        Ok(sh)
    }
    /// Per token: `k`, `q` (`H d_k` each), `v` (`H d_v`), `a`, `b` (`H` each).
    pub fn tok_len(&self) -> usize {
        self.heads * (2 * self.dk + self.dv + 2)
    }
    pub fn input_len(&self) -> usize {
        self.heads * self.dk * self.dv + self.steps * self.tok_len()
    }
    /// The gate tables' width: the power of two that holds `[-gate_bound, gate_bound]` with two buckets to spare on
    /// each side (4,096 buckets).
    pub fn gate_width(&self) -> f64 {
        let mut w = 1.0f64;
        while 2.0 * self.gate_bound + 4.0 * w / 4096.0 > w {
            w *= 2.0;
        }
        w
    }
    /// One table per head for `alpha` and one for `beta`, on `[-W/2, W/2)` (`gate_width`): 4,096 quadratic buckets,
    /// a 24-bit ring, `Q46` output.
    pub fn gate_tables(&self) -> Vec<VecSplineTable> {
        let w = self.gate_width();
        let mut t: Vec<VecSplineTable> = self.a_coef.iter().map(|&a| VecSplineTable::from_fn(12, 12, 2, 46, -w / 2.0, w, move |x| (-a * softplus(x)).exp())).collect();
        t.push(VecSplineTable::from_fn(12, 12, 2, 46, -w / 2.0, w, |x| 1.0 / (1.0 + (-x).exp())));
        t
    }
    /// `|a|, |b| <= gate_bound < 2^gate_val_bits` at `2^FG`.
    pub fn gate_val_bits(&self) -> u32 {
        FG + (self.gate_bound.log2().floor() as u32) + 1
    }
}

pub fn softplus(x: f64) -> f64 {
    if x > 30.0 { x } else { x.exp().ln_1p() }
}

/// What a deviation of the GDN suite adds, at the scale of the element it hits (visible, inside every gate's range).
pub fn tamper_delta(class: &str) -> u64 {
    match class {
        // a state entry at 2^FS: +16
        "gdn_setup_forward" | "gdn_state_forward" => 1 << (FS + 4),
        // an S_0^T k or S_0^T q row entry at 2^FV, or a scaled delta' row entry: +64
        "gdn_row_forward" | "gdn_update_forward" => 1 << (FV + 6),
        // an inner product k_r . k_j at 2^(2 FK): +1/4
        "gdn_inner_local" => 1 << (2 * FK - 2),
        // a weighted-sum entry (u or o) at 2^(FA + FV): +4
        "gdn_sum_local" | "gdn_out_local" => 1 << (FA + FV + 2),
        // a k or q entry at 2^FK: +1/4
        "gdn_key_forward" => 1 << (FK - 2),
        // a state product entry at 2^(FK + FS): +64, scaled down by the token's decay E_j[0] before it reaches u
        "gdn_state_local" => 1 << (FK + FS + 6),
        // a coefficient at 2^FA: +1/4
        "gdn_coef_forward" | "gdn_coef_forward_o" => 1 << (FA - 2),
        // a delta entry at 2^FV: +1
        "gdn_delta_forward" => 1 << FV,
        // a state-update entry at 2^(FK + FV): +128 (the size of the state bound 2^SB; it reaches o through q only)
        "gdn_update_local" => 1 << (FK + FV + 7),
        _ => panic!("gdn tamper_delta: no delta for class {class}"),
    }
}

fn tv(p: &mut Party, x: &Au, vb: u32, s: u32) -> Au {
    if s == 0 { x.clone() } else { p.trunc_v(x, vb, s, true, None) }
}

fn cat(parts: &[&Au]) -> Au {
    let mut a = Au { v: Vec::new(), m: Vec::new() };
    for p in parts {
        a.extend(p);
    }
    a
}

fn au_transpose(x: &Au, m: usize, n: usize) -> Au {
    Au { v: transpose(&x.v, m, n), m: transpose(&x.m, m, n) }
}

/// Per-head chunk state of one custodian.
struct HeadChunk {
    /// chunk keys `k_1..k_j` (`j x d_k`)
    k_au: Au,
    k_rep: Rep,
    /// `delta_1..delta_j` (`j x d_v`)
    d_au: Au,
    d_rep: Rep,
}

/// The decode state of one layer at one custodian: the chunk's starting state `S_0` (authenticated and replicated,
/// per head), the chunk's keys and deltas, and the decay vector `E_{j-1}`.
pub struct GdnDecoder {
    s0: Vec<Au>,
    s0_rep: Vec<Rep>,
    chunks: Vec<HeadChunk>,
    e_prev: Au,
    /// tokens decoded so far
    pub step: usize,
}

impl GdnDecoder {
    /// Starts from the state `s0_all` (`H x d_k x d_v` at `2^FS`, authenticated), which it replicates.
    pub fn new(p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, s0_all: &Au) -> Self {
        let (h, dk, dv) = (sh.heads, sh.dk, sh.dv);
        assert_eq!(s0_all.len(), h * dk * dv);
        let s0_rep_all = replicate(p, seeds, s0_all, "gdn_setup_forward", tamper_delta("gdn_setup_forward"));
        let s0: Vec<Au> = (0..h).map(|i| s0_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
        let s0_rep: Vec<Rep> = (0..h).map(|i| s0_rep_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
        let chunks = (0..h).map(|_| HeadChunk { k_au: Au::zeros(0), k_rep: Rep::default(), d_au: Au::zeros(0), d_rep: Rep::default() }).collect();
        GdnDecoder { s0, s0_rep, chunks, e_prev: Au::zeros(0), step: 0 }
    }

    /// One token (the caller sets the stage first): `tok` is its authenticated `k`, `q` (`H d_k` each, at `2^FK`), `v` (`H d_v`, at `2^FV`), `a`, `b`
    /// (`H` each, at `2^FG`). Returns `o` (`H d_v`, at `2^FV`). Every `C`-th token also ends the chunk. `last` arms the
    /// suite's late bit-dealer deviation before the output truncation.
    pub fn step(&mut self, p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, tok: &Au, last: bool) -> Au {
        let (h, dk, dv, c) = (sh.heads, sh.dk, sh.dv, sh.chunk);
        assert_eq!(tok.len(), sh.tok_len());
        let tables = sh.gate_tables();
        let tab_of: Vec<u16> = (0..h).map(|i| i as u16).chain(std::iter::repeat(h as u16).take(h)).collect();
        let spec = SplineSpec { tables: &tables, tab_of: Some(&tab_of), in_frac: FG, val_bits: sh.gate_val_bits() };
        let one = p.add_const(&Au::zeros(1), 1u64 << FA);
        let GdnDecoder { s0, s0_rep, chunks, e_prev, step } = self;
        let step = *step;
        let late_bit = last;
        let mut outs = Au { v: Vec::new(), m: Vec::new() };
        let j = step % c + 1;
        let (o_k, o_q, o_v, o_a) = (0, h * dk, 2 * h * dk, 2 * h * dk + h * dv);
        let kq: Vec<Au> = (0..h).map(|i| cat(&[&tok.range(o_k + i * dk..o_k + (i + 1) * dk), &tok.range(o_q + i * dk..o_q + (i + 1) * dk)])).collect();
        let v = tok.range(o_v..o_v + h * dv);
        // gates: alpha (per-head table) and beta, at 2^FA
        let gates = p.spline_to_v(&spec, &tok.range(o_a..o_a + 2 * h), FA, 1);
        let (alpha, beta) = (gates.range(0..h), gates.range(h..2 * h));
        // E_j = alpha [E_{j-1}, 1]
        let mut ext = Au { v: Vec::new(), m: Vec::new() };
        for i in 0..h {
            ext.extend(&e_prev.range(i * (j - 1)..(i + 1) * (j - 1)));
            ext.extend(&one);
        }
        let e = p.mul_rows(&ext, &alpha, j);
        let e = tv(p, &e, 2 * FA + 1, FA);
        // replicate [k; q] and append k to the chunk keys
        let kq_all = cat(&kq.iter().collect::<Vec<_>>());
        let kq_rep_all = replicate(p, seeds, &kq_all, "gdn_key_forward", tamper_delta("gdn_key_forward"));
        let kq_rep: Vec<Rep> = (0..h).map(|i| kq_rep_all.range(i * 2 * dk..(i + 1) * 2 * dk)).collect();
        for i in 0..h {
            chunks[i].k_au.extend(&kq[i].range(0..dk));
            chunks[i].k_rep.extend(&kq_rep[i].range(0..dk));
        }
        // products A: y = [k; q] S_0 (2 x d_v) and g = [k; q] K_c^T (2 x j), per head, one auth3
        let mut chk_a = ProdCheck::new(p, "gdn/a");
        let mut zl = Vec::new();
        for i in 0..h {
            zl.extend(local_product(p, seeds, &kq_rep[i], &s0_rep[i], Layout::Rows, 2, dk, dv, "gdn_state_local", tamper_delta("gdn_state_local"), 0));
            zl.extend(local_product(p, seeds, &kq_rep[i], &chunks[i].k_rep, Layout::Transposed, 2, dk, j, "gdn_inner_local", tamper_delta("gdn_inner_local"), j));
        }
        let za = p.auth3(&zl);
        let per = 2 * dv + 2 * j;
        let ys: Vec<Au> = (0..h).map(|i| za.range(i * per..i * per + 2 * dv)).collect();
        let gs: Vec<Au> = (0..h).map(|i| za.range(i * per + 2 * dv..(i + 1) * per)).collect();
        for i in 0..h {
            chk_a.items.push(Item { x: &kq[i], y: &s0[i], layout: Layout::Rows, z: ys[i].clone(), m: 2, k: dk, n: dv });
            chk_a.items.push(Item { x: &kq[i], y: &chunks[i].k_au, layout: Layout::Transposed, z: gs[i].clone(), m: 2, k: dk, n: j });
        }
        p.net.set_stage("gdn_tok_check");
        chk_a.verify(p);
        p.net.set_stage("gdn_tok");
        // y at 2^FV (|y| < 2^RB), g at 2^FA (|k.k|, |k.q| <= 1)
        let y = tv(p, &cat(&ys.iter().collect::<Vec<_>>()), FK + FS + RB + 1, FK + FS - FV);
        let g = tv(p, &cat(&gs.iter().collect::<Vec<_>>()), 2 * FK + 2, 2 * FK - FA);
        // coefficients: c_u = [E[0], E[r] g_k[r] (r < j)], c_o = [E[0], E[r] g_q[r] (r < j), g_q[j]]
        let mut ea = Au { v: Vec::new(), m: Vec::new() };
        let mut gb = Au { v: Vec::new(), m: Vec::new() };
        for i in 0..h {
            let (gk, gq) = (g.range(i * 2 * j..i * 2 * j + j), g.range(i * 2 * j + j..(i + 1) * 2 * j));
            let er = e.range(i * j + 1..(i + 1) * j);
            ea.extend(&er);
            ea.extend(&er);
            gb.extend(&gk.range(0..j - 1));
            gb.extend(&gq.range(0..j - 1));
        }
        let prod = if j > 1 {
            let pr = p.mul(&ea, &gb);
            tv(p, &pr, 2 * FA + 1, FA)
        } else {
            Au::zeros(0)
        };
        let mut c_u: Vec<Au> = Vec::new();
        let mut c_o: Vec<Au> = Vec::new();
        for i in 0..h {
            let e0 = e.range(i * j..i * j + 1);
            let pr = prod.range(i * 2 * (j - 1)..(i + 1) * 2 * (j - 1));
            c_u.push(cat(&[&e0, &pr.range(0..j - 1)]));
            c_o.push(cat(&[&e0, &pr.range(j - 1..2 * (j - 1)), &g.range(i * 2 * j + 2 * j - 1..i * 2 * j + 2 * j)]));
        }
        // rows: replicate y = [S_0^T k; S_0^T q] per head
        let y_rep_all = replicate(p, seeds, &y, "gdn_row_forward", tamper_delta("gdn_row_forward"));
        // u_j = c_u . [y_k; delta_1..delta_{j-1}]
        let mut chk_u = ProdCheck::new(p, "gdn/u");
        let cu_all = cat(&c_u.iter().collect::<Vec<_>>());
        let cu_rep_all = replicate(p, seeds, &cu_all, "gdn_coef_forward", tamper_delta("gdn_coef_forward"));
        let mut mu_au: Vec<Au> = Vec::new();
        let mut zl = Vec::new();
        for i in 0..h {
            let mut rows = y_rep_all.range(i * 2 * dv..i * 2 * dv + dv);
            rows.extend(&chunks[i].d_rep);
            mu_au.push(cat(&[&y.range(i * 2 * dv..i * 2 * dv + dv), &chunks[i].d_au]));
            zl.extend(local_product(p, seeds, &cu_rep_all.range(i * j..(i + 1) * j), &rows, Layout::Rows, 1, j, dv, "gdn_sum_local", tamper_delta("gdn_sum_local"), 0));
        }
        let zu = p.auth3(&zl);
        for i in 0..h {
            chk_u.items.push(Item { x: &c_u[i], y: &mu_au[i], layout: Layout::Rows, z: zu.range(i * dv..(i + 1) * dv), m: 1, k: j, n: dv });
        }
        p.net.set_stage("gdn_tok_check");
        chk_u.verify(p);
        p.net.set_stage("gdn_tok");
        let u = tv(p, &zu, FA + FV + RB + 1, FA);
        // delta_j = beta (v - u), replicated and appended
        let vmu = Au { v: vsub(&v.v, &u.v), m: vsub(&v.m, &u.m) };
        let delta = p.mul_rows(&vmu, &beta, dv);
        let delta = tv(p, &delta, FA + FV + RB + 1, FA);
        let d_rep_all = replicate(p, seeds, &delta, "gdn_delta_forward", tamper_delta("gdn_delta_forward"));
        for i in 0..h {
            chunks[i].d_au.extend(&delta.range(i * dv..(i + 1) * dv));
            chunks[i].d_rep.extend(&d_rep_all.range(i * dv..(i + 1) * dv));
        }
        // o_j = c_o . [y_q; delta_1..delta_j]
        let mut chk_o = ProdCheck::new(p, "gdn/o");
        let co_all = cat(&c_o.iter().collect::<Vec<_>>());
        let co_rep_all = replicate(p, seeds, &co_all, "gdn_coef_forward_o", tamper_delta("gdn_coef_forward_o"));
        let mut mo_au: Vec<Au> = Vec::new();
        let mut zl = Vec::new();
        for i in 0..h {
            let mut rows = y_rep_all.range(i * 2 * dv + dv..(i + 1) * 2 * dv);
            rows.extend(&chunks[i].d_rep);
            mo_au.push(cat(&[&y.range(i * 2 * dv + dv..(i + 1) * 2 * dv), &chunks[i].d_au]));
            zl.extend(local_product(p, seeds, &co_rep_all.range(i * (j + 1)..(i + 1) * (j + 1)), &rows, Layout::Rows, 1, j + 1, dv, "gdn_out_local", tamper_delta("gdn_out_local"), 0));
        }
        let zo = p.auth3(&zl);
        for i in 0..h {
            chk_o.items.push(Item { x: &c_o[i], y: &mo_au[i], layout: Layout::Rows, z: zo.range(i * dv..(i + 1) * dv), m: 1, k: j + 1, n: dv });
        }
        p.net.set_stage("gdn_tok_check");
        chk_o.verify(p);
        p.net.set_stage("gdn_tok");
        if late_bit {
            p.tamper = Some("bit_dealer".into());
        }
        outs.extend(&tv(p, &zo, FA + FV + RB + 1, FA));
        *e_prev = e;
        if j == c {
            // chunk end: S_C = E_C[0] S_0 + sum_r w_r k_r delta_r^T, w = [E_C[1..C], 1]
            p.net.set_stage("gdn_end");
            let mut wv = Au { v: Vec::new(), m: Vec::new() };
            let mut gam = Au { v: Vec::new(), m: Vec::new() };
            let mut dall = Au { v: Vec::new(), m: Vec::new() };
            for i in 0..h {
                wv.extend(&e_prev.range(i * c + 1..(i + 1) * c));
                wv.extend(&one);
                gam.extend(&e_prev.range(i * c..i * c + 1));
                dall.extend(&chunks[i].d_au);
            }
            // delta'_r = w_r delta_r (H C rows of d_v)
            let dw = p.mul_rows(&dall, &wv, dv);
            let dw = tv(p, &dw, FA + FV + RB + 1, FA);
            let dw_rep_all = replicate(p, seeds, &dw, "gdn_update_forward", tamper_delta("gdn_update_forward"));
            let mut chk_s = ProdCheck::new(p, "gdn/s");
            let kt_au: Vec<Au> = (0..h).map(|i| au_transpose(&chunks[i].k_au, c, dk)).collect();
            let dw_au: Vec<Au> = (0..h).map(|i| dw.range(i * c * dv..(i + 1) * c * dv)).collect();
            let mut zl = Vec::new();
            for i in 0..h {
                let kt_rep = chunks[i].k_rep.transpose(c, dk);
                zl.extend(local_product(p, seeds, &kt_rep, &dw_rep_all.range(i * c * dv..(i + 1) * c * dv), Layout::Rows, dk, c, dv, "gdn_update_local", tamper_delta("gdn_update_local"), 0));
            }
            let zs = p.auth3(&zl);
            for i in 0..h {
                chk_s.items.push(Item { x: &kt_au[i], y: &dw_au[i], layout: Layout::Rows, z: zs.range(i * dk * dv..(i + 1) * dk * dv), m: dk, k: c, n: dv });
            }
            p.net.set_stage("gdn_end_check");
            chk_s.verify(p);
            p.net.set_stage("gdn_end");
            // S_C = E_C[0] S_0 + K^T delta' with one truncation: E_C[0] S_0 is at 2^(FA + FS), K^T delta' at
            // 2^(FK + FV) is lifted by the public 2^(FA + FS - FK - FV) (a local linear map), and |S_C| < 2^SB.
            let s_all = cat(&s0.iter().collect::<Vec<_>>());
            let gs0 = p.mul_rows(&s_all, &gam, dk * dv);
            let lift = 1u64 << (FA + FS - FK - FV);
            let kd = zs.lin(|x| x.iter().map(|&a| fp61_mul(a, lift)).collect());
            let raw = Au { v: vadd(&gs0.v, &kd.v), m: vadd(&gs0.m, &kd.m) };
            let s_new = tv(p, &raw, FA + FS + SB + 1, FA);
            let s_rep_all = replicate(p, seeds, &s_new, "gdn_state_forward", tamper_delta("gdn_state_forward"));
            *s0 = (0..h).map(|i| s_new.range(i * dk * dv..(i + 1) * dk * dv)).collect();
            *s0_rep = (0..h).map(|i| s_rep_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
            for ch in chunks.iter_mut() {
                *ch = HeadChunk { k_au: Au::zeros(0), k_rep: Rep::default(), d_au: Au::zeros(0), d_rep: Rep::default() };
            }
            *e_prev = Au::zeros(0);
        }
        self.step += 1;
        outs
    }
}

/// Runs the decode of `sh.steps` tokens from `inp` (`S_0`, then the tokens, already authenticated via `RHOS` masked
/// client input); returns the authenticated outputs (`steps x H x d_v`, at `2^FV`). Stages: `gdn_tok*` (every token;
/// `gdn_tok_check` is its Freivalds checks), `gdn_end*` (every `C`-th token).
pub fn custodian(p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, inp: &Au, late_bit: bool, final_flush: bool) -> Result<Au, String> {
    let (h, dk, dv) = (sh.heads, sh.dk, sh.dv);
    if inp.len() != sh.input_len() {
        return Err(format!("gdn input has {} elements, expected {}", inp.len(), sh.input_len()));
    }
    // setup: the state S_0 (H x d_k x d_v at 2^FS), authenticated and replicated
    p.net.set_stage("gdn_setup");
    let s0_all = inp.range(0..h * dk * dv);
    let mut dec = GdnDecoder::new(p, seeds, sh, &s0_all);
    p.flush();
    let mut outs = Au { v: Vec::new(), m: Vec::new() };
    let base = h * dk * dv;
    for step in 0..sh.steps {
        p.net.set_stage("gdn_tok");
        let tok = inp.range(base + step * sh.tok_len()..base + (step + 1) * sh.tok_len());
        outs.extend(&dec.step(p, seeds, sh, &tok, late_bit && step + 1 == sh.steps));
    }
    // the last gates' bit checks and sacrifices are compared only at a flush: flush before the caller opens
    p.net.set_stage("gdn_output");
    if final_flush {
        p.flush();
    }
    Ok(outs)
}

// ------------------------------------------------------------------------------------------------------
// Two-plane Zm chunked GDN decode (`trunc_rns` at 80 B/elem + guard-bucket `spline_v2` + 1-round muls)
// ------------------------------------------------------------------------------------------------------

fn tv_zm(p: &mut Party, x: &Aw<Zm>, vb: u32, s: u32) -> Aw<Zm> {
    if s == 0 { x.clone() } else { Zm::trunc(p, x, vb, s, None) }
}

fn cat_zm(parts: &[&Aw<Zm>]) -> Aw<Zm> {
    let mut a = Aw::<Zm>::default();
    for p in parts {
        a.extend(p);
    }
    a
}

fn aw_transpose(x: &Aw<Zm>, m: usize, n: usize) -> Aw<Zm> {
    Aw { v: transpose_r(&x.v, m, n), m: transpose_r(&x.m, m, n) }
}

struct HeadChunkZm {
    k_au: Aw<Zm>,
    k_rep: RepR<Zm>,
    d_au: Aw<Zm>,
    d_rep: RepR<Zm>,
}

pub struct GdnDecoderZm {
    s0: Vec<Aw<Zm>>,
    s0_rep: Vec<RepR<Zm>>,
    chunks: Vec<HeadChunkZm>,
    e_prev: Aw<Zm>,
    pub step: usize,
}

impl GdnDecoderZm {
    pub fn new(p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, s0_all: &Aw<Zm>) -> Self {
        let (h, dk, dv) = (sh.heads, sh.dk, sh.dv);
        assert_eq!(s0_all.len(), h * dk * dv);
        let s0_rep_all = replicate_r(p, seeds, s0_all, "gdn_setup_forward", tamper_delta("gdn_setup_forward"));
        let s0: Vec<Aw<Zm>> = (0..h).map(|i| s0_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
        let s0_rep: Vec<RepR<Zm>> = (0..h).map(|i| s0_rep_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
        let chunks = (0..h).map(|_| HeadChunkZm { k_au: Aw::zeros(0), k_rep: RepR::default(), d_au: Aw::zeros(0), d_rep: RepR::default() }).collect();
        Self { s0, s0_rep, chunks, e_prev: Aw::zeros(0), step: 0 }
    }

    pub fn step(&mut self, p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, tok: &Aw<Zm>, last: bool) -> Aw<Zm> {
        let (h, dk, dv, c) = (sh.heads, sh.dk, sh.dv, sh.chunk);
        assert_eq!(tok.len(), sh.tok_len());
        let tables = sh.gate_tables();
        let tab_of: Vec<u16> = (0..h).map(|i| i as u16).chain(std::iter::repeat(h as u16).take(h)).collect();
        let spec = SplineSpec { tables: &tables, tab_of: Some(&tab_of), in_frac: FG, val_bits: sh.gate_val_bits() };
        let one = p.add_const_r(&Aw::<Zm>::zeros(1), Zm::from_i128(1i128 << FA));
        let GdnDecoderZm { s0, s0_rep, chunks, e_prev, step } = self;
        let step = *step;
        let late_bit = last;
        let mut outs = Aw::<Zm>::default();
        let j = step % c + 1;
        let (o_k, o_q, o_v, o_a) = (0, h * dk, 2 * h * dk, 2 * h * dk + h * dv);
        let kq: Vec<Aw<Zm>> = (0..h).map(|i| cat_zm(&[&tok.range(o_k + i * dk..o_k + (i + 1) * dk), &tok.range(o_q + i * dk..o_q + (i + 1) * dk)])).collect();
        let v = tok.range(o_v..o_v + h * dv);
        let gates: Aw<Zm> = (&p.spline_to_v2(&spec, &tok.range(o_a..o_a + 2 * h).to_au2(), FA, 1)).into();
        let (alpha, beta) = (gates.range(0..h), gates.range(h..2 * h));
        let mut ext = Aw::<Zm>::default();
        for i in 0..h {
            ext.extend(&e_prev.range(i * (j - 1)..(i + 1) * (j - 1)));
            ext.extend(&one);
        }
        let e = p.mul_rows_r(&ext, &alpha, j);
        let e = tv_zm(p, &e, 2 * FA + 1, FA);
        let kq_all = cat_zm(&kq.iter().collect::<Vec<_>>());
        let kq_rep_all = replicate_r(p, seeds, &kq_all, "gdn_key_forward", tamper_delta("gdn_key_forward"));
        let kq_rep: Vec<RepR<Zm>> = (0..h).map(|i| kq_rep_all.range(i * 2 * dk..(i + 1) * 2 * dk)).collect();
        for i in 0..h {
            chunks[i].k_au.extend(&kq[i].range(0..dk));
            chunks[i].k_rep.extend(&kq_rep[i].range(0..dk));
        }
        let mut chk_a = ProdCheckR::<Zm>::new(p, "gdn/a");
        let mut zl = Vec::new();
        for i in 0..h {
            zl.extend(local_product_r(p, seeds, &kq_rep[i], &s0_rep[i], Layout::Rows, 2, dk, dv, "gdn_state_local", tamper_delta("gdn_state_local"), 0));
            zl.extend(local_product_r(p, seeds, &kq_rep[i], &chunks[i].k_rep, Layout::Transposed, 2, dk, j, "gdn_inner_local", tamper_delta("gdn_inner_local"), j));
        }
        let za = p.auth3_r::<Zm>(&zl);
        let per = 2 * dv + 2 * j;
        let ys: Vec<Aw<Zm>> = (0..h).map(|i| za.range(i * per..i * per + 2 * dv)).collect();
        let gs: Vec<Aw<Zm>> = (0..h).map(|i| za.range(i * per + 2 * dv..(i + 1) * per)).collect();
        for i in 0..h {
            chk_a.items.push(ItemR { x: &kq[i], y: &s0[i], layout: Layout::Rows, z: ys[i].clone(), m: 2, k: dk, n: dv });
            chk_a.items.push(ItemR { x: &kq[i], y: &chunks[i].k_au, layout: Layout::Transposed, z: gs[i].clone(), m: 2, k: dk, n: j });
        }
        p.net.set_stage("gdn_tok_check");
        chk_a.verify(p);
        p.net.set_stage("gdn_tok");
        let y = tv_zm(p, &cat_zm(&ys.iter().collect::<Vec<_>>()), FK + FS + RB + 1, FK + FS - FV);
        let g = tv_zm(p, &cat_zm(&gs.iter().collect::<Vec<_>>()), 2 * FK + 2, 2 * FK - FA);
        let mut ea = Aw::<Zm>::default();
        let mut gb = Aw::<Zm>::default();
        for i in 0..h {
            let (gk, gq) = (g.range(i * 2 * j..i * 2 * j + j), g.range(i * 2 * j + j..(i + 1) * 2 * j));
            let er = e.range(i * j + 1..(i + 1) * j);
            ea.extend(&er);
            ea.extend(&er);
            gb.extend(&gk.range(0..j - 1));
            gb.extend(&gq.range(0..j - 1));
        }
        let prod = if j > 1 {
            let pr = p.mul_r(&ea, &gb);
            tv_zm(p, &pr, 2 * FA + 1, FA)
        } else {
            Aw::zeros(0)
        };
        let mut c_u: Vec<Aw<Zm>> = Vec::new();
        let mut c_o: Vec<Aw<Zm>> = Vec::new();
        for i in 0..h {
            let e0 = e.range(i * j..i * j + 1);
            let pr = prod.range(i * 2 * (j - 1)..(i + 1) * 2 * (j - 1));
            c_u.push(cat_zm(&[&e0, &pr.range(0..j - 1)]));
            c_o.push(cat_zm(&[&e0, &pr.range(j - 1..2 * (j - 1)), &g.range(i * 2 * j + 2 * j - 1..i * 2 * j + 2 * j)]));
        }
        let y_rep_all = replicate_r(p, seeds, &y, "gdn_row_forward", tamper_delta("gdn_row_forward"));
        let mut chk_u = ProdCheckR::<Zm>::new(p, "gdn/u");
        let cu_all = cat_zm(&c_u.iter().collect::<Vec<_>>());
        let cu_rep_all = replicate_r(p, seeds, &cu_all, "gdn_coef_forward", tamper_delta("gdn_coef_forward"));
        let mut mu_au: Vec<Aw<Zm>> = Vec::new();
        let mut zl = Vec::new();
        for i in 0..h {
            let mut rows = y_rep_all.range(i * 2 * dv..i * 2 * dv + dv);
            rows.extend(&chunks[i].d_rep);
            mu_au.push(cat_zm(&[&y.range(i * 2 * dv..i * 2 * dv + dv), &chunks[i].d_au]));
            zl.extend(local_product_r(p, seeds, &cu_rep_all.range(i * j..(i + 1) * j), &rows, Layout::Rows, 1, j, dv, "gdn_sum_local", tamper_delta("gdn_sum_local"), 0));
        }
        let zu = p.auth3_r::<Zm>(&zl);
        for i in 0..h {
            chk_u.items.push(ItemR { x: &c_u[i], y: &mu_au[i], layout: Layout::Rows, z: zu.range(i * dv..(i + 1) * dv), m: 1, k: j, n: dv });
        }
        p.net.set_stage("gdn_tok_check");
        chk_u.verify(p);
        p.net.set_stage("gdn_tok");
        let u = tv_zm(p, &zu, FA + FV + RB + 1, FA);
        let vmu = v.sub(&u);
        let delta = p.mul_rows_r(&vmu, &beta, dv);
        let delta = tv_zm(p, &delta, FA + FV + RB + 1, FA);
        let d_rep_all = replicate_r(p, seeds, &delta, "gdn_delta_forward", tamper_delta("gdn_delta_forward"));
        for i in 0..h {
            chunks[i].d_au.extend(&delta.range(i * dv..(i + 1) * dv));
            chunks[i].d_rep.extend(&d_rep_all.range(i * dv..(i + 1) * dv));
        }
        let mut chk_o = ProdCheckR::<Zm>::new(p, "gdn/o");
        let co_all = cat_zm(&c_o.iter().collect::<Vec<_>>());
        let co_rep_all = replicate_r(p, seeds, &co_all, "gdn_coef_forward_o", tamper_delta("gdn_coef_forward_o"));
        let mut mo_au: Vec<Aw<Zm>> = Vec::new();
        let mut zl = Vec::new();
        for i in 0..h {
            let mut rows = y_rep_all.range(i * 2 * dv + dv..(i + 1) * 2 * dv);
            rows.extend(&chunks[i].d_rep);
            mo_au.push(cat_zm(&[&y.range(i * 2 * dv + dv..(i + 1) * 2 * dv), &chunks[i].d_au]));
            zl.extend(local_product_r(p, seeds, &co_rep_all.range(i * (j + 1)..(i + 1) * (j + 1)), &rows, Layout::Rows, 1, j + 1, dv, "gdn_out_local", tamper_delta("gdn_out_local"), 0));
        }
        let zo = p.auth3_r::<Zm>(&zl);
        for i in 0..h {
            chk_o.items.push(ItemR { x: &c_o[i], y: &mo_au[i], layout: Layout::Rows, z: zo.range(i * dv..(i + 1) * dv), m: 1, k: j + 1, n: dv });
        }
        p.net.set_stage("gdn_tok_check");
        chk_o.verify(p);
        p.net.set_stage("gdn_tok");
        if late_bit {
            p.tamper = Some("rns_pair_mask".into());
        }
        outs.extend(&tv_zm(p, &zo, FA + FV + RB + 1, FA));
        *e_prev = e;
        if j == c {
            p.net.set_stage("gdn_end");
            let mut wv = Aw::<Zm>::default();
            let mut gam = Aw::<Zm>::default();
            let mut dall = Aw::<Zm>::default();
            for i in 0..h {
                wv.extend(&e_prev.range(i * c + 1..(i + 1) * c));
                wv.extend(&one);
                gam.extend(&e_prev.range(i * c..i * c + 1));
                dall.extend(&chunks[i].d_au);
            }
            let dw = p.mul_rows_r(&dall, &wv, dv);
            let dw = tv_zm(p, &dw, FA + FV + RB + 1, FA);
            let dw_rep_all = replicate_r(p, seeds, &dw, "gdn_update_forward", tamper_delta("gdn_update_forward"));
            let mut chk_s = ProdCheckR::<Zm>::new(p, "gdn/s");
            let kt_au: Vec<Aw<Zm>> = (0..h).map(|i| aw_transpose(&chunks[i].k_au, c, dk)).collect();
            let dw_au: Vec<Aw<Zm>> = (0..h).map(|i| dw.range(i * c * dv..(i + 1) * c * dv)).collect();
            let mut zl = Vec::new();
            for i in 0..h {
                let kt_rep = chunks[i].k_rep.transpose(c, dk);
                zl.extend(local_product_r(p, seeds, &kt_rep, &dw_rep_all.range(i * c * dv..(i + 1) * c * dv), Layout::Rows, dk, c, dv, "gdn_update_local", tamper_delta("gdn_update_local"), 0));
            }
            let zs = p.auth3_r::<Zm>(&zl);
            for i in 0..h {
                chk_s.items.push(ItemR { x: &kt_au[i], y: &dw_au[i], layout: Layout::Rows, z: zs.range(i * dk * dv..(i + 1) * dk * dv), m: dk, k: c, n: dv });
            }
            p.net.set_stage("gdn_end_check");
            chk_s.verify(p);
            p.net.set_stage("gdn_end");
            let s_all = cat_zm(&s0.iter().collect::<Vec<_>>());
            let gs0 = p.mul_rows_r(&s_all, &gam, dk * dv);
            let lift = Zm::from_i128(1i128 << (FA + FS - FK - FV));
            let kd = Aw::<Zm> {
                v: zs.v.iter().map(|&a| Zm::mul(a, lift)).collect(),
                m: zs.m.iter().map(|&a| Zm::mul(a, lift)).collect(),
            };
            let raw = gs0.add(&kd);
            let s_new = tv_zm(p, &raw, FA + FS + SB + 1, FA);
            let s_rep_all = replicate_r(p, seeds, &s_new, "gdn_state_forward", tamper_delta("gdn_state_forward"));
            *s0 = (0..h).map(|i| s_new.range(i * dk * dv..(i + 1) * dk * dv)).collect();
            *s0_rep = (0..h).map(|i| s_rep_all.range(i * dk * dv..(i + 1) * dk * dv)).collect();
            for ch in chunks.iter_mut() {
                *ch = HeadChunkZm { k_au: Aw::zeros(0), k_rep: RepR::default(), d_au: Aw::zeros(0), d_rep: RepR::default() };
            }
            *e_prev = Aw::zeros(0);
        }
        self.step += 1;
        outs
    }
}

pub fn custodian_zm(p: &mut Party, seeds: &mut RepSeeds, sh: &GdnShape, inp: &Aw<Zm>, late_bit: bool, final_flush: bool) -> Result<Aw<Zm>, String> {
    let (h, dk, dv) = (sh.heads, sh.dk, sh.dv);
    if inp.len() != sh.input_len() {
        return Err(format!("gdn input has {} elements, expected {}", inp.len(), sh.input_len()));
    }
    p.net.set_stage("gdn_setup");
    let s0_all = inp.range(0..h * dk * dv);
    let mut dec = GdnDecoderZm::new(p, seeds, sh, &s0_all);
    p.flush();
    let mut outs = Aw::<Zm>::default();
    let base = h * dk * dv;
    for step in 0..sh.steps {
        p.net.set_stage("gdn_tok");
        let tok = inp.range(base + step * sh.tok_len()..base + (step + 1) * sh.tok_len());
        outs.extend(&dec.step(p, seeds, sh, &tok, late_bit && step + 1 == sh.steps));
    }
    p.net.set_stage("gdn_output");
    if final_flush {
        p.flush();
    }
    Ok(outs)
}

