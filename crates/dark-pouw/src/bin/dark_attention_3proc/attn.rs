// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One decode step of softmax attention on three custodians (moved out of `dark_attention_3proc.rs`, whose module
//! documentation describes the protocol), so that other binaries can run it inside a model: [`Shape`], the cache
//! [`KvCache`] and [`decode`].

use super::mpc::ring::{Arith, Aw, Fm61, Fp61, Plane, Ring, Zm};
use super::mpc::{fp_from_i128, Au, Party, SplineSpec};
use super::ops;
use super::rep::{self, local_product, replicate, Item, Layout, ProdCheck, Rep, RepSeeds};
use super::rep_r::{local_product_r, replicate_r, ItemR, ProdCheckR, RepR};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub};
use dark_nonlin::vec_spline3pc::VecSplineTable;

pub const FQ: u32 = 11;
pub const FR: u32 = 11;
/// `z = q.k` (rotated) is at `2^ZF`; `s = z / 16` is at `2^(ZF + 4)`.
pub const ZF: u32 = 2 * (FQ + FR);
pub const OF: u32 = 28;
pub const INV_F: u32 = 24;
pub const OUT_F: u32 = 24;
pub const ROPE_THETA: f64 = 10_000_000.0;

/// What a deviation of the suite adds to one element, per class, at that element's scale: large enough to move the
/// output visibly, small enough to stay inside every gate's range (a deviation that leaves a range is caught by the
/// gate's own range check, which would hide whether the Freivalds check sees it).
pub fn tamper_delta(class: &str) -> u64 {
    match class {
        // a rotated key or query entry at 2^(FQ + FR): +8
        "key_forward" | "query_forward" | "prefill_key_forward" => 1 << (FQ + FR + 3),
        // a value entry at 2^FQ: +8
        "value_forward" | "prefill_value_forward" => 1 << (FQ + 3),
        // z = 16 s at 2^ZF: s + 1/4
        "score_local" => 1 << (ZF + 2),
        // an exp weight at 2^OF: +1
        "weight_forward" => 1 << OF,
        // o' at 2^(OF + FQ): +2
        "value_local" => 1 << (OF + FQ + 1),
        _ => panic!("tamper_delta: no delta for class {class}"),
    }
}

/// `|v| < 2^VMAX_LOG2` for every value the client shares (checked by the client).
pub const VMAX_LOG2: u32 = 4;


/// Public shape and constants of one run.
#[derive(Clone, Debug)]
pub struct Shape {
    /// cached keys before the new token (the new token sits at position `t`)
    pub t: usize,
    pub g: usize,
    pub d: usize,
    /// rotated dimensions (pairs `(i, i + rope / 2)`)
    pub rope: usize,
    /// public bounds on the squared norms of the fixed-point `q`, `k` rows (at `2^(2 FQ)`), before RoPE
    pub nq: u64,
    pub nk: u64,
    /// public shift `c` (public-shift mode only)
    pub shift: f64,
    pub sum_min_log2: u32,
    /// per-row shift from a tree of verified ReLU splines (the default); `false`: the public shift `c`
    pub rowmax: bool,
    /// `|v| < 2^vmax_log2` for every value row (the suite's client checks its data against 4)
    pub vmax_log2: u32,
}

impl Shape {
    pub fn args(&self) -> Vec<String> {
        vec![
            "--shape".into(),
            format!("{},{},{},{},{},{},{},{},{},{}", self.t, self.g, self.d, self.rope, self.nq, self.nk, self.shift, self.sum_min_log2, self.rowmax as u8, self.vmax_log2),
        ]
    }
    pub fn parse(s: &str) -> Result<Self, String> {
        let p: Vec<&str> = s.split(',').collect();
        if p.len() != 9 && p.len() != 10 {
            return Err(format!("bad shape {s}"));
        }
        let u = |x: &str| x.parse::<usize>().map_err(|e| format!("shape {s}: {e}"));
        let f = |x: &str| x.parse::<f64>().map_err(|e| format!("shape {s}: {e}"));
        Ok(Shape { t: u(p[0])?, g: u(p[1])?, d: u(p[2])?, rope: u(p[3])?, nq: u(p[4])? as u64, nk: u(p[5])? as u64, shift: f(p[6])?, sum_min_log2: u(p[7])? as u32, rowmax: u(p[8])? == 1, vmax_log2: if p.len() == 10 { u(p[9])? as u32 } else { VMAX_LOG2 } })
    }
    pub fn rows(&self) -> usize {
        self.t + 1
    }
    /// `log2` of the power of two `W >= 2 (t + 1)` the normalizer divides by.
    pub fn lw(&self) -> u32 {
        (2 * self.rows()).next_power_of_two().trailing_zeros()
    }
    /// The bit budgets every gate of the decode needs, checked before anything runs (the gates would otherwise
    /// abort deep inside, or, for the exp table, read a wrapped input): truncation and spline inputs below `2^58`, and
    /// the rsqrt's 18 fraction bits.
    pub fn validate(&self) -> Result<(), String> {
        // the RoPE layout of `rope_rows` is the Lean `RopeVec` (pairs `(i, i + rope / 2)`, the rest times `2^FR`) only
        // for an even `rope <= d`
        if self.rope % 2 != 0 || self.rope > self.d {
            return Err(format!("shape {self:?}: rope must be even and at most d"));
        }
        let log2_rows = (self.rows() as f64).log2().ceil() as u32;
        if self.rowmax && 2f64.powi(-(self.sum_min_log2 as i32)) > (-self.row_margin()).exp() {
            return Err(format!("shape {self:?}: row-maximum mode guarantees a row sum >= exp(-{:.3}), below the public 2^-{}", self.row_margin(), self.sum_min_log2));
        }
        let checks = [
            ("exp spline input", self.score_val_bits()),
            ("relu spline input", self.relu_val_bits()),
            ("o' truncation", OF + FQ + log2_rows + self.vmax_log2 + 1),
            ("o truncation", 20 + INV_F + self.vmax_log2 + 2),
        ];
        for (what, vb) in checks {
            if vb > 58 {
                return Err(format!("shape {self:?}: {what} needs {vb} bits, more than the gates' 58"));
            }
        }
        let y_int = (self.lw() + self.sum_min_log2).div_ceil(2) + 1;
        if 57u32.saturating_sub(2 * y_int) / 2 < 18 {
            return Err(format!("shape {self:?}: the rsqrt of a row sum >= 2^-{} over 2^{} keys keeps fewer than 18 fraction bits", self.sum_min_log2, self.lw()));
        }
        Ok(())
    }
    /// `rho = max(c^2 + s^2, (2^FR)^2)` over the RoPE coefficients of every position `0..=t` (`cos_sin`).
    pub fn rho(&self) -> u128 {
        let mut r = 1u128 << (2 * FR);
        for pos in 0..=self.t {
            for i in 0..self.rope / 2 {
                let (c, s) = cos_sin(pos, i, self.rope);
                r = r.max((c * c + s * s) as u128);
            }
        }
        r
    }
    /// The proved score bound `T = rho ceil(sqrt(nq nk))`: every integer score `z` of rows within the norm bounds has
    /// `|z| <= T` (`lean/Hfhss/MaxFreeSoftmax.lean`, `score_in_table`, with `T^2 >= rho^2 nq nk`).
    pub fn bound_int(&self) -> u128 {
        let p = self.nq as u128 * self.nk as u128;
        let mut r = (p as f64).sqrt() as u128;
        while r * r < p {
            r += 1;
        }
        while r > 0 && (r - 1) * (r - 1) >= p {
            r -= 1;
        }
        self.rho() * r
    }
    /// `T` in units of `s = z / 16`.
    pub fn bound(&self) -> f64 {
        self.bound_int() as f64 / 2f64.powi((ZF + 4) as i32)
    }
    /// Depth of the row-maximum tree over `t + 1` scores.
    pub fn levels(&self) -> u32 {
        (self.rows() as f64).log2().ceil() as u32
    }
    /// The ReLU table of the row-maximum tree: `max(x, 0)` on `[-W/2, W/2)`, 4,096 one-tick linear buckets, `W` the
    /// power of two holding every difference of two scores (`|a - b| <= 2B` plus the tree's accumulated
    /// underestimate) with a bucket to spare. Linear pieces reproduce ReLU exactly on each side of its knot at 0; the
    /// spline's other window case reads the neighbouring bucket one tick away, so each level underestimates the
    /// maximum by at most one tick and never overestimates it.
    pub fn relu_table(&self) -> VecSplineTable {
        let need = 2.0 * self.bound() + 64.0;
        let mut w = 1.0f64;
        while w / 2.0 < need + w / 4096.0 {
            w *= 2.0;
        }
        VecSplineTable::from_fn(12, 0, 1, 46, -w / 2.0, w, |x| x.max(0.0))
    }
    /// The shift margin of the row-maximum mode: the tree's largest underestimate (one tick per level) plus one tick,
    /// so `c_row = m + margin` is at least the row's maximum and every exp input is at most 0.
    pub fn row_margin(&self) -> f64 {
        (self.levels() + 1) as f64 * self.relu_table().tick()
    }
    /// The exp table, 2,048 quadratic buckets with two to spare on each side, `x_min` on a bucket boundary.
    /// Public shift: `f(x) = exp(min(x, 0))` on `[-(B + c), B - c]` (saturating above `c`, a kink at 0).
    /// Row maximum: `f(x) = exp(x)` on `[-(2B + margin), 0]` (no kink: every input is at most 0).
    pub fn exp_table(&self) -> VecSplineTable {
        let b = self.bound();
        let (lo, hi) = if self.rowmax { (-(2.0 * b + self.row_margin()), 0.0) } else { (-(b + self.shift), b - self.shift) };
        let mut width = 1.0f64;
        loop {
            let bucket = width / 2048.0;
            if hi - lo + 4.0 * bucket <= width {
                break;
            }
            width *= 2.0;
        }
        let bucket = width / 2048.0;
        let x_min = ((lo - 2.0 * bucket) / bucket).floor() * bucket;
        assert!(x_min + width >= hi + 2.0 * bucket);
        if self.rowmax {
            VecSplineTable::from_fn(11, 13, 2, 46, x_min, width, f64::exp)
        } else {
            VecSplineTable::from_fn(11, 13, 2, 46, x_min, width, |x| x.min(0.0).exp())
        }
    }
    /// `|exp input| < 2^val_bits` at `2^(ZF + 4)`. Public shift: `|z - C| <= T + |C|` (`score_in_table`). Row
    /// maximum: `|z - c_row| <= 2T + margin`.
    pub fn score_val_bits(&self) -> u32 {
        let c = if self.rowmax { 2 * self.bound_int() + (self.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as u128 } else { self.bound_int() + (self.shift.abs() * 2f64.powi((ZF + 4) as i32)).round() as u128 };
        128 - c.leading_zeros()
    }
    /// `|a - b| < 2^val_bits` for two scores (the ReLU spline's input).
    pub fn relu_val_bits(&self) -> u32 {
        128 - (2 * self.bound_int() + (self.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as u128).leading_zeros()
    }
}

pub fn cos_sin(pos: usize, i: usize, rope: usize) -> (i64, i64) {
    let ang = pos as f64 / ROPE_THETA.powf((2 * i) as f64 / rope as f64);
    ((ang.cos() * (1u64 << FR) as f64).round() as i64, (ang.sin() * (1u64 << FR) as f64).round() as i64)
}

/// RoPE at `pos` on rows of `d` (values mod `p61`, at `2^FQ`): output at `2^(FQ + FR)`. Linear, so it applies to value
/// shares, MAC shares and replicated copies alike.
pub fn rope_rows(x: &[u64], d: usize, rope: usize, pos_of: impl Fn(usize) -> usize) -> Vec<u64> {
    let h = rope / 2;
    let one = 1u64 << FR;
    let mut out = vec![0u64; x.len()];
    for (r, (xr, or)) in x.chunks_exact(d).zip(out.chunks_exact_mut(d)).enumerate() {
        let pos = pos_of(r);
        for i in 0..h {
            let (c, s) = cos_sin(pos, i, rope);
            let (c, s) = (fp_from_i128(c as i128), fp_from_i128(s as i128));
            let (x0, x1) = (xr[i], xr[i + h]);
            or[i] = fp61_sub(fp61_mul(x0, c), fp61_mul(x1, s));
            or[i + h] = fp61_add(fp61_mul(x1, c), fp61_mul(x0, s));
        }
        for i in rope..d {
            or[i] = fp61_mul(xr[i], one);
        }
    }
    out
}

pub fn rope_au(x: &Au, d: usize, rope: usize, pos_of: impl Fn(usize) -> usize + Copy) -> Au {
    Au { v: rope_rows(&x.v, d, rope, pos_of), m: rope_rows(&x.m, d, rope, pos_of) }
}


/// One KV head's cache at one custodian: the rotated keys and the values, authenticated and replicated.
#[derive(Default)]
pub struct KvCache {
    pub k_au: Au,
    pub v_au: Au,
    pub k_rep: Rep,
    pub v_rep: Rep,
}

/// The decode step of the token at position `sh.t`: `q` (`g x d`), `k`, `v` (`d` each), pre-RoPE at `2^FQ`, all
/// authenticated; appends `k`, `v` to `cache` (which holds `sh.t` rows) and returns `o` (`g x d`, at `2^OUT_F`) before
/// the final flush. `late_bit` arms the suite's late bit-dealer deviation before the output truncations.
pub fn decode(p: &mut Party, seeds: &mut RepSeeds, sh: &Shape, cache: &mut KvCache, q: &Au, k: &Au, v: &Au, late_bit: bool) -> Au {
    let (t, g, d, rope) = (sh.t, sh.g, sh.d, sh.rope);
    assert_eq!(cache.k_au.len(), t * d, "cache rows != sh.t");
    assert_eq!((q.len(), k.len(), v.len()), (g * d, d, d));
    let rows = sh.rows();
    let q = rope_au(q, d, rope, |_| t);
    let k_new = rope_au(k, d, rope, |_| t);
    let v_new = v.clone();
    p.net.set_stage("dec_append");
    let kr = replicate(p, seeds, &k_new, "key_forward", tamper_delta("key_forward"));
    let vr = replicate(p, seeds, &v_new, "value_forward", tamper_delta("value_forward"));
    cache.k_au.extend(&k_new);
    cache.v_au.extend(&v_new);
    cache.k_rep.extend(&kr);
    cache.v_rep.extend(&vr);
    p.net.set_stage("dec_scores");
    let mut check1 = ProdCheck::new(p, "attn/scores");
    let qr = replicate(p, seeds, &q, "query_forward", tamper_delta("query_forward"));
    let zl = local_product(p, seeds, &qr, &cache.k_rep, Layout::Transposed, g, d, rows, "score_local", tamper_delta("score_local"), 0);
    let z = p.auth3(&zl);
    check1.items.push(Item { x: &q, y: &cache.k_au, layout: Layout::Transposed, z: z.clone(), m: g, k: d, n: rows });
    p.net.set_stage("dec_check_scores");
    let checked1 = check1.verify(p);
    p.net.set_stage("dec_exp");
    // x = z / 16 - c at 2^(ZF + 4): z is at 2^ZF as 16 s, i.e. s at 2^(ZF + 4)
    let x = if sh.rowmax {
        // the row maximum by a tree of verified ReLU splines: max(a, b) = b + relu(a - b), the ReLU read at Q46 and
        // lifted to the scores' 2^(ZF + 4) by the public factor 4 (no truncation)
        p.net.set_stage("dec_rowmax");
        let relu = [sh.relu_table()];
        let rspec = SplineSpec { tables: &relu, tab_of: None, in_frac: ZF + 4, val_bits: sh.relu_val_bits() };
        let lift = 1u64 << (ZF + 4 - 46);
        let mut cur: Vec<Au> = (0..g).map(|h| z.range(h * rows..(h + 1) * rows)).collect();
        let mut n = rows;
        while n > 1 {
            let half = n / 2;
            let (mut a, mut b) = (Au { v: Vec::new(), m: Vec::new() }, Au { v: Vec::new(), m: Vec::new() });
            for r in &cur {
                a.extend(&r.gather(&(0..half).map(|i| 2 * i).collect::<Vec<_>>()));
                b.extend(&r.gather(&(0..half).map(|i| 2 * i + 1).collect::<Vec<_>>()));
            }
            let dif = Au { v: rep::vsub(&a.v, &b.v), m: rep::vsub(&a.m, &b.m) };
            let rl = p.spline_v(&rspec, &dif);
            let rl = rl.lin(|v| v.iter().map(|&e| fp61_mul(e, lift)).collect());
            let mx = Au { v: rep::vadd(&b.v, &rl.v), m: rep::vadd(&b.m, &rl.m) };
            cur = cur
                .iter()
                .enumerate()
                .map(|(h, r)| {
                    let mut next = mx.range(h * half..(h + 1) * half);
                    if n % 2 == 1 {
                        next.extend(&r.range(n - 1..n));
                    }
                    next
                })
                .collect();
            n = n.div_ceil(2);
        }
        // c_row = m + margin >= the row's maximum; x = z - c_row (z is 16 s at 2^ZF, i.e. s at 2^(ZF + 4))
        let margin = fp_from_i128((sh.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as i128);
        let mut cz = Au { v: Vec::new(), m: Vec::new() };
        for c in &cur {
            let c = p.add_const(c, margin);
            for _ in 0..rows {
                cz.extend(&c);
            }
        }
        p.net.set_stage("dec_exp");
        Au { v: rep::vsub(&z.v, &cz.v), m: rep::vsub(&z.m, &cz.m) }
    } else {
        let c_fx = fp_from_i128(-((sh.shift * 2f64.powi((ZF + 4) as i32)).round() as i128));
        p.add_const(&z, c_fx)
    };
    let table = [sh.exp_table()];
    let spec = SplineSpec { tables: &table, tab_of: None, in_frac: ZF + 4, val_bits: sh.score_val_bits() };
    let w = p.spline_to_v(&spec, &x, OF, 2); // [0, 1] (+ table error), at 2^OF
    p.net.set_stage("dec_norm");
    let sums = w.lin(|v| v.chunks_exact(rows).map(|c| c.iter().fold(0, |s, &e| fp61_add(s, e))).collect());
    let lw = sh.lw();
    let rs = ops::Rsqrt::new(OF + lw, lw + sh.sum_min_log2);
    let y = rs.eval(p, &sums); // rsqrt(S / W) at 2^fy
    let inv = p.square(&y); // W / S at 2^(2 fy)
    // 1 / S <= 2^m at 2^INV_F
    let inv = p.trunc_v(&inv, 2 * rs.fy + lw + sh.sum_min_log2 + 1, 2 * rs.fy - INV_F + lw, true, None);
    p.net.set_stage("dec_values");
    let mut check2 = ProdCheck::new(p, "attn/values");
    let wrep = replicate(p, seeds, &w, "weight_forward", tamper_delta("weight_forward"));
    let ol = local_product(p, seeds, &wrep, &cache.v_rep, Layout::Rows, g, rows, d, "value_local", tamper_delta("value_local"), 0);
    let o1 = p.auth3(&ol); // sum_t w_t v_t at 2^(OF + FQ)
    check2.items.push(Item { x: &w, y: &cache.v_au, layout: Layout::Rows, z: o1.clone(), m: g, k: rows, n: d });
    p.net.set_stage("dec_check_values");
    let checked2 = check2.verify(p);
    p.net.set_stage("dec_output");
    if late_bit {
        p.tamper = Some("bit_dealer".into());
    }
    // o' / S: o' at 2^(OF + FQ) -> 2^20 first (|o'| <= S max|v| <= rows 2^VMAX), then times 1 / S at 2^INV_F
    let o20 = p.trunc_v(&o1, OF + FQ + (rows as f64).log2().ceil() as u32 + sh.vmax_log2 + 1, OF + FQ - 20, true, None);
    let pr = p.mul_rows(&o20, &inv, d); // |o| <= max|v| at 2^(20 + INV_F)
    let o = p.trunc_v(&pr, 20 + INV_F + sh.vmax_log2 + 2, 20 + INV_F - OUT_F, true, None);
    // The output gates' bit checks and the product's sacrifice are compared only at a flush: flush before opening.
    let _ = (checked1, checked2);
    o
}

// ------------------------------------------------------------------------------------------------------
// Two-plane Zm decode (`trunc_rns` at 80 B/elem + guard-bucket `spline_v2` + 2-step exponent-seeded `rsqrt_exp_zm`)
// ------------------------------------------------------------------------------------------------------

fn rope_rows_p<F: Plane>(x: &[u64], d: usize, rope: usize, pos_of: impl Fn(usize) -> usize) -> Vec<u64> {
    let h = rope / 2;
    let one = 1u64 << FR;
    let mut out = vec![0u64; x.len()];
    for (r, (xr, or)) in x.chunks_exact(d).zip(out.chunks_exact_mut(d)).enumerate() {
        let pos = pos_of(r);
        for i in 0..h {
            let (c, s) = cos_sin(pos, i, rope);
            let (c, s) = (F::from_i128(c as i128), F::from_i128(s as i128));
            let (x0, x1) = (xr[i], xr[i + h]);
            or[i] = F::sub(F::mul(x0, c), F::mul(x1, s));
            or[i + h] = F::add(F::mul(x1, c), F::mul(x0, s));
        }
        for i in rope..d {
            or[i] = F::mul(xr[i], one);
        }
    }
    out
}

pub fn rope_zm(x: &Aw<Zm>, d: usize, rope: usize, pos_of: impl Fn(usize) -> usize + Copy) -> Aw<Zm> {
    x.lin(|v| rope_rows_p::<Fp61>(v, d, rope, pos_of), |v| rope_rows_p::<Fm61>(v, d, rope, pos_of))
}

#[derive(Default)]
pub struct KvCacheZm {
    pub k_au: Aw<Zm>,
    pub v_au: Aw<Zm>,
    pub k_rep: RepR<Zm>,
    pub v_rep: RepR<Zm>,
}

/// Two-plane `Zm` counterpart of [`decode`]: `trunc_rns` (`80 B/elem`), guard-bucket `spline_v2`, 2-step
/// exponent-seeded `Rsqrt::eval_zm`, and 1-round `square_r`/`mul_rows_r`.
#[allow(clippy::too_many_arguments)]
pub fn decode_zm(p: &mut Party, seeds: &mut RepSeeds, sh: &Shape, cache: &mut KvCacheZm, q: &Aw<Zm>, k: &Aw<Zm>, v: &Aw<Zm>, late_bit: bool) -> Aw<Zm> {
    let (t, g, d, rope) = (sh.t, sh.g, sh.d, sh.rope);
    assert_eq!(cache.k_au.len(), t * d, "cache rows != sh.t");
    assert_eq!((q.len(), k.len(), v.len()), (g * d, d, d));
    let rows = sh.rows();
    let q = rope_zm(q, d, rope, |_| t);
    let k_new = rope_zm(k, d, rope, |_| t);
    let v_new = v.clone();
    p.net.set_stage("dec_append");
    let kr = replicate_r(p, seeds, &k_new, "key_forward", tamper_delta("key_forward"));
    let vr = replicate_r(p, seeds, &v_new, "value_forward", tamper_delta("value_forward"));
    cache.k_au.extend(&k_new);
    cache.v_au.extend(&v_new);
    cache.k_rep.extend(&kr);
    cache.v_rep.extend(&vr);
    p.net.set_stage("dec_scores");
    let mut check1 = ProdCheckR::<Zm>::new(p, "attn/scores");
    let qr = replicate_r(p, seeds, &q, "query_forward", tamper_delta("query_forward"));
    let zl = local_product_r(p, seeds, &qr, &cache.k_rep, Layout::Transposed, g, d, rows, "score_local", tamper_delta("score_local"), 0);
    let z = p.auth3_r::<Zm>(&zl);
    check1.items.push(ItemR { x: &q, y: &cache.k_au, layout: Layout::Transposed, z: z.clone(), m: g, k: d, n: rows });
    p.net.set_stage("dec_check_scores");
    let checked1 = check1.verify(p);
    p.net.set_stage("dec_exp");
    let x = if sh.rowmax {
        p.net.set_stage("dec_rowmax");
        let relu = [sh.relu_table()];
        let rspec = SplineSpec { tables: &relu, tab_of: None, in_frac: ZF + 4, val_bits: sh.relu_val_bits() };
        let lift = Zm::from_i128(1i128 << (ZF + 4 - 46));
        let mut cur: Vec<Aw<Zm>> = (0..g).map(|h| z.range(h * rows..(h + 1) * rows)).collect();
        let mut n = rows;
        while n > 1 {
            let half = n / 2;
            let (mut a, mut b) = (Aw::<Zm>::default(), Aw::<Zm>::default());
            for r in &cur {
                a.extend(&r.gather(&(0..half).map(|i| 2 * i).collect::<Vec<_>>()));
                b.extend(&r.gather(&(0..half).map(|i| 2 * i + 1).collect::<Vec<_>>()));
            }
            let dif = a.sub(&b);
            let rl: Aw<Zm> = (&p.spline_v2(&rspec, &dif.to_au2())).into();
            let rl = Aw::<Zm> {
                v: rl.v.iter().map(|&e| Zm::mul(e, lift)).collect(),
                m: rl.m.iter().map(|&e| Zm::mul(e, lift)).collect(),
            };
            let mx = b.add(&rl);
            cur = cur
                .iter()
                .enumerate()
                .map(|(h, r)| {
                    let mut next = mx.range(h * half..(h + 1) * half);
                    if n % 2 == 1 {
                        next.extend(&r.range(n - 1..n));
                    }
                    next
                })
                .collect();
            n = n.div_ceil(2);
        }
        let margin = Zm::from_i128((sh.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as i128);
        let mut cz = Aw::<Zm>::default();
        for c in &cur {
            let c = p.add_const_r(c, margin);
            for _ in 0..rows {
                cz.extend(&c);
            }
        }
        p.net.set_stage("dec_exp");
        z.sub(&cz)
    } else {
        let c_fx = Zm::from_i128(-((sh.shift * 2f64.powi((ZF + 4) as i32)).round() as i128));
        p.add_const_r(&z, c_fx)
    };
    let table = [sh.exp_table()];
    let spec = SplineSpec { tables: &table, tab_of: None, in_frac: ZF + 4, val_bits: sh.score_val_bits() };
    let w: Aw<Zm> = (&p.spline_to_v2(&spec, &x.to_au2(), OF, 2)).into();
    p.net.set_stage("dec_norm");
    let sums = w.lin(
        |v| v.chunks_exact(rows).map(|c| c.iter().fold(0, |s, &e| Fp61::add(s, e))).collect(),
        |v| v.chunks_exact(rows).map(|c| c.iter().fold(0, |s, &e| Fm61::add(s, e))).collect(),
    );
    let lw = sh.lw();
    let rs = ops::Rsqrt::new(OF + lw, lw + sh.sum_min_log2);
    let y = rs.eval_legacy_zm(p, &sums);
    let inv = p.square_r(&y);
    let inv = Zm::trunc(p, &inv, 2 * rs.fy + lw + sh.sum_min_log2 + 1, 2 * rs.fy - INV_F + lw, None);
    p.net.set_stage("dec_values");
    let mut check2 = ProdCheckR::<Zm>::new(p, "attn/values");
    let wrep = replicate_r(p, seeds, &w, "weight_forward", tamper_delta("weight_forward"));
    let ol = local_product_r(p, seeds, &wrep, &cache.v_rep, Layout::Rows, g, rows, d, "value_local", tamper_delta("value_local"), 0);
    let o1 = p.auth3_r::<Zm>(&ol);
    check2.items.push(ItemR { x: &w, y: &cache.v_au, layout: Layout::Rows, z: o1.clone(), m: g, k: rows, n: d });
    p.net.set_stage("dec_check_values");
    let checked2 = check2.verify(p);
    p.net.set_stage("dec_output");
    if late_bit {
        p.tamper = Some("rns_pair_mask".into());
    }
    let o20 = Zm::trunc(p, &o1, OF + FQ + (rows as f64).log2().ceil() as u32 + sh.vmax_log2 + 1, OF + FQ - 20, None);
    let pr = p.mul_rows_r(&o20, &inv, d);
    let o = Zm::trunc(p, &pr, 20 + INV_F + sh.vmax_log2 + 2, 20 + INV_F - OUT_F, None);
    let _ = (checked1, checked2);
    o
}
