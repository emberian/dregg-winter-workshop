// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One decode step of softmax attention on three custodian OS processes, with the KV cache held as 2-of-3
//! replicated shares, so that the score of each cached key costs one reshared scalar.
//!
//! ## Security model
//! Three custodians, at most one corrupt, actively malicious, security with abort: the model of
//! `bonsai27b_full_layer0_3proc/mpc.rs`, whose authenticated additive `Fp61` shares (`Au`), truncations, splines,
//! Beaver products, coins and zero tests this file uses unchanged. The client owns the token's `q`, `k`, `v` and the
//! cached keys and values, and sees only the opened output and its MAC.
//!
//! ## Protocol (per KV head; `G` query heads share it; `T` cached keys; head dimension `D`)
//! 1. **Cache rows** are kept twice per custodian `p`: the authenticated additive share (value and MAC, as `auth3`
//!    made it) and a replicated copy `(X'_p, X'_{p+1})`, where `X'_p = X_p + F(s_{p,p+1}) - F(s_{p+2,p})` is `p`'s
//!    share re-randomized by a zero sharing from pair seeds and sent once to `p - 1` when the row is appended
//!    (`D` elements per row). RoPE is applied before the append: a public rotation, so a local linear map on both
//!    copies (cos and sin at `2^FR`, no truncation; the scale is carried into the score).
//! 2. **Scores** `z = q K^T`: `q` (`G x D`) is replicated the same way (`G D` elements), every custodian computes
//!    its three cross terms `q'_p K'_p^T + q'_p K'_{p+1}^T + q'_{p+1} K'_p^T` locally (the nine terms `q'_i K'_j`
//!    once each over the three custodians), adds a second zero sharing and authenticates the result with one
//!    `auth3`: `G T` elements, one scalar per key and query head.
//! 3. **Check 1** (before anything computed from the scores is opened): a coin committed before the products is
//!    revealed and the Freivalds identity `s^T z r = (s^T q) (K^T r)` is tested by one Beaver inner product and one
//!    zero test. `K^T r` is a linear map of the *authenticated additive* cache rows, not of the replicated copies, so
//!    a custodian that forwarded a wrong copy at append time (or used a wrong local product) shifts `z` away from
//!    `q K^T` for the authenticated `K` and is caught except with probability `<= 2 / p61` (the argument of
//!    `rss.rs`). The replicated MAC that `rss.rs` uses for owner-dealt weights would not be sound here: the copies
//!    are made by the custodians themselves, and an honest receiver's MAC terms follow its (wrong) copy.
//! 4. **Max-free exponent**: `x = z / 16 - c` (a public constant `c`) and `w = exp(min(x, 0))` from a 2,048-bucket
//!    quadratic spline (the verified bit-dealt spline of `vgates.rs`). The table covers `[-(B + c), B - c]` with two
//!    buckets to spare on each side, where `B = T / 2^(ZF + 4)` and `T = rho ceil(sqrt(nq nk))` is the score bound
//!    proved in `lean/Hfhss/MaxFreeSoftmax.lean` (`score_in_table`) from public bounds `nq`, `nk` on the squared norms
//!    of the fixed-point `q`, `k` rows and `rho >= c_i^2 + s_i^2` over the RoPE coefficients; so the spline's ring never
//!    wraps for any input within the norm bounds. No comparison tree, no row maximum.
//! 5. **Normalizer**: the row sum `S = sum_t w_t` is local. `1 / S` comes from the verified Newton rsqrt of
//!    `dark_custodiand/ops.rs` squared, under the public precondition `S >= 2^-m` (`--sum-min-log2 m`).
//! 6. **Values** `o' = w V`: `w` (`G x T`) is replicated (`G T` elements), the cross terms against the replicated `V`
//!    are local, one `auth3` of `G D` elements. **Check 2** as in 3, with `V r` from the authenticated `V`.
//! 7. `o = o' / S` (one product per element against the row's `1 / S`, then a verified truncation), opened to the
//!    client with its MAC.
//!
//! Who learns what: every message a custodian receives is a zero-shared re-randomized share (uniform given its view),
//! an `auth3` opening (uniform), a coin, or a masked opening inside a gate (uniform masks); the client sees `o`.
//! Whether a run aborts depends on the coin and on the corrupt custodian's deviation, not on the data, except through
//! the gates' own range and MAC checks (see `vgates.rs`).
//!
//! ## Fixed point
//! `q`, `k`, `v` at `2^FQ`, cos and sin at `2^FR`; rotated `q`, `k` at `2^(FQ + FR)`; `z` at `2^(2 FQ + 2 FR)` is
//! `16 s`, so `s` is at `2^(2 FQ + 2 FR + 4)`; `w` at `2^OF`; `o'` at `2^(OF + FQ)`; `1 / S` at `2^24`; `o` at `2^24`.
//!
//! Usage: `dark_attention_3proc [--threads N] [--ts 64,256,1024] [--g 4] [--d 256] [--shift C|bound]
//! [--sum-min-log2 M] [--suite] [--json PATH]`. The client draws `q`, `k` of norm at most `16 max|1 + g|` with public
//! RMSNorm gains `g` and computes the bound from them; it checks the opened `o` against an `f64` evaluation of the
//! same max-free softmax (and reports the error against exact softmax).

// The framework modules are shared with other binaries, which use parts this one does not.
#[allow(dead_code, unused_imports)]
#[path = "bonsai27b_full_layer0_3proc/mpc.rs"]
mod mpc;
#[allow(dead_code)]
#[path = "bonsai27b_full_layer0_3proc/net.rs"]
mod net;
#[allow(dead_code)]
#[path = "dark_custodiand/ops.rs"]
mod ops;
#[path = "dark_attention_3proc/rep.rs"]
mod rep;
#[path = "dark_attention_3proc/gdn.rs"]
mod gdn;

use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_sub};
use dark_nonlin::vec_spline3pc::VecSplineTable;
use rep::{local_product, replicate, Item, Layout, ProdCheck, RepSeeds};
use mpc::{fp_from_i128, fp_signed, Au, Party, SplineSpec};
use net::*;
use std::os::unix::net::UnixListener;
use std::path::{Path, PathBuf};
use std::process::{Child, Command};
use std::time::Instant;

const FQ: u32 = 11;
const FR: u32 = 11;
/// `z = q.k` (rotated) is at `2^ZF`; `s = z / 16` is at `2^(ZF + 4)`.
const ZF: u32 = 2 * (FQ + FR);
const OF: u32 = 28;
const INV_F: u32 = 24;
const OUT_F: u32 = 24;
const ROPE_THETA: f64 = 10_000_000.0;
/// What a deviation of the suite adds to one element, per class, at that element's scale: large enough to move the
/// output visibly, small enough to stay inside every gate's range (a deviation that leaves a range is caught by the
/// gate's own range check, which would hide whether the Freivalds check sees it).
fn tamper_delta(class: &str) -> u64 {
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

fn urandom32() -> [u8; 32] {
    use std::io::Read;
    let mut b = [0u8; 32];
    std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut b)).expect("urandom");
    b
}

fn arg(args: &[String], k: &str) -> Option<String> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).cloned()
}

/// Public shape and constants of one run.
#[derive(Clone, Debug)]
struct Shape {
    /// cached keys before the new token (the new token sits at position `t`)
    t: usize,
    g: usize,
    d: usize,
    /// rotated dimensions (pairs `(i, i + rope / 2)`)
    rope: usize,
    /// public bounds on the squared norms of the fixed-point `q`, `k` rows (at `2^(2 FQ)`), before RoPE
    nq: u64,
    nk: u64,
    /// public shift `c` (public-shift mode only)
    shift: f64,
    sum_min_log2: u32,
    /// per-row shift from a tree of verified ReLU splines (the default); `false`: the public shift `c`
    rowmax: bool,
}

impl Shape {
    fn args(&self) -> Vec<String> {
        vec![
            "--shape".into(),
            format!("{},{},{},{},{},{},{},{},{}", self.t, self.g, self.d, self.rope, self.nq, self.nk, self.shift, self.sum_min_log2, self.rowmax as u8),
        ]
    }
    fn parse(s: &str) -> Result<Self, String> {
        let p: Vec<&str> = s.split(',').collect();
        if p.len() != 9 {
            return Err(format!("bad shape {s}"));
        }
        let u = |x: &str| x.parse::<usize>().map_err(|e| format!("shape {s}: {e}"));
        let f = |x: &str| x.parse::<f64>().map_err(|e| format!("shape {s}: {e}"));
        Ok(Shape { t: u(p[0])?, g: u(p[1])?, d: u(p[2])?, rope: u(p[3])?, nq: u(p[4])? as u64, nk: u(p[5])? as u64, shift: f(p[6])?, sum_min_log2: u(p[7])? as u32, rowmax: u(p[8])? == 1 })
    }
    fn rows(&self) -> usize {
        self.t + 1
    }
    /// `log2` of the power of two `W >= 2 (t + 1)` the normalizer divides by.
    fn lw(&self) -> u32 {
        (2 * self.rows()).next_power_of_two().trailing_zeros()
    }
    /// The bit budgets every gate of the decode needs, checked before anything runs (the gates would otherwise
    /// abort deep inside, or, for the exp table, read a wrapped input): truncation and spline inputs below `2^58`, and
    /// the rsqrt's 18 fraction bits.
    fn validate(&self) -> Result<(), String> {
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
            ("o' truncation", OF + FQ + log2_rows + VMAX_LOG2 + 1),
            ("o truncation", 20 + INV_F + VMAX_LOG2 + 2),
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
    fn rho(&self) -> u128 {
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
    fn bound_int(&self) -> u128 {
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
    fn bound(&self) -> f64 {
        self.bound_int() as f64 / 2f64.powi((ZF + 4) as i32)
    }
    /// Depth of the row-maximum tree over `t + 1` scores.
    fn levels(&self) -> u32 {
        (self.rows() as f64).log2().ceil() as u32
    }
    /// The ReLU table of the row-maximum tree: `max(x, 0)` on `[-W/2, W/2)`, 4,096 one-tick linear buckets, `W` the
    /// power of two holding every difference of two scores (`|a - b| <= 2B` plus the tree's accumulated
    /// underestimate) with a bucket to spare. Linear pieces reproduce ReLU exactly on each side of its knot at 0; the
    /// spline's other window case reads the neighbouring bucket one tick away, so each level underestimates the
    /// maximum by at most one tick and never overestimates it.
    fn relu_table(&self) -> VecSplineTable {
        let need = 2.0 * self.bound() + 64.0;
        let mut w = 1.0f64;
        while w / 2.0 < need + w / 4096.0 {
            w *= 2.0;
        }
        VecSplineTable::from_fn(12, 0, 1, 46, -w / 2.0, w, |x| x.max(0.0))
    }
    /// The shift margin of the row-maximum mode: the tree's largest underestimate (one tick per level) plus one tick,
    /// so `c_row = m + margin` is at least the row's maximum and every exp input is at most 0.
    fn row_margin(&self) -> f64 {
        (self.levels() + 1) as f64 * self.relu_table().tick()
    }
    /// The exp table, 2,048 quadratic buckets with two to spare on each side, `x_min` on a bucket boundary.
    /// Public shift: `f(x) = exp(min(x, 0))` on `[-(B + c), B - c]` (saturating above `c`, a kink at 0).
    /// Row maximum: `f(x) = exp(x)` on `[-(2B + margin), 0]` (no kink: every input is at most 0).
    fn exp_table(&self) -> VecSplineTable {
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
    fn score_val_bits(&self) -> u32 {
        let c = if self.rowmax { 2 * self.bound_int() + (self.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as u128 } else { self.bound_int() + (self.shift.abs() * 2f64.powi((ZF + 4) as i32)).round() as u128 };
        128 - c.leading_zeros()
    }
    /// `|a - b| < 2^val_bits` for two scores (the ReLU spline's input).
    fn relu_val_bits(&self) -> u32 {
        128 - (2 * self.bound_int() + (self.row_margin() * 2f64.powi((ZF + 4) as i32)).ceil() as u128).leading_zeros()
    }
}

fn cos_sin(pos: usize, i: usize, rope: usize) -> (i64, i64) {
    let ang = pos as f64 / ROPE_THETA.powf((2 * i) as f64 / rope as f64);
    ((ang.cos() * (1u64 << FR) as f64).round() as i64, (ang.sin() * (1u64 << FR) as f64).round() as i64)
}

/// RoPE at `pos` on rows of `d` (values mod `p61`, at `2^FQ`): output at `2^(FQ + FR)`. Linear, so it applies to value
/// shares, MAC shares and replicated copies alike.
fn rope_rows(x: &[u64], d: usize, rope: usize, pos_of: impl Fn(usize) -> usize) -> Vec<u64> {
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

fn rope_au(x: &Au, d: usize, rope: usize, pos_of: impl Fn(usize) -> usize + Copy) -> Au {
    Au { v: rope_rows(&x.v, d, rope, pos_of), m: rope_rows(&x.m, d, rope, pos_of) }
}

fn custodian_main(args: &[String]) -> Result<(), String> {
    let id: usize = arg(args, "--custodian").unwrap().parse().map_err(|_| "bad --custodian")?;
    let dir = PathBuf::from(arg(args, "--dir").ok_or("--dir missing")?);
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let sh = arg(args, "--shape").map(|x| Shape::parse(&x)).transpose()?;
    let gsh = arg(args, "--gdn-shape").map(|x| gdn::GdnShape::parse(&x)).transpose()?;
    if sh.is_none() && gsh.is_none() {
        return Err("--shape or --gdn-shape missing".into());
    }
    dark_pouw::par::set_num_threads(threads);
    let mut net = Mesh::start(id, &dir, false).map_err(|e| format!("mesh: {e}"))?;
    let (mut pair, mut kvpair) = ([[0u8; 32]; 3], [[0u8; 32]; 3]);
    for j in 0..3 {
        if j == id {
            continue;
        }
        if id < j {
            pair[j] = urandom32();
            kvpair[j] = urandom32();
            net.send_to(j, [pair[j], kvpair[j]].concat(), Traffic::Offline);
        } else {
            let b = net.recv_from(j, Traffic::Offline);
            pair[j].copy_from_slice(&b[..32]);
            kvpair[j].copy_from_slice(&b[32..64]);
        }
    }
    let mut p = Party::new(net, pair, urandom32());
    let mut seeds = RepSeeds { id, pair: kvpair, call: 0 };
    p.tamper = arg(args, "--tamper");
    // `final_flush`: the construction before the output gates were flushed (the opening follows them unchecked)
    let mut final_flush = true;
    for w in arg(args, "--weaken").iter().flat_map(|w| w.split(',')) {
        match w {
            "freivalds" => p.checks.freivalds = false,
            "mac" => p.checks.mac = false,
            "range" => p.checks.range = false,
            "bits" => p.checks.bits = false,
            "final_flush" => final_flush = false,
            _ => return Err(format!("unknown --weaken {w}")),
        }
    }
    // `final_bit_dealer` (suite): the truncation dealer deviation `bit_dealer` of vgates.rs, armed only for the gates
    // after the last Freivalds check, which only the final flush can catch
    let late_bit = p.tamper.as_deref() == Some("final_bit_dealer");
    if late_bit {
        p.tamper = None;
    }
    if let Some(gs) = &gsh {
        let inp = dec_u64(&p.net.client.recv().map_err(|e| e.to_string())?);
        p.net.client.send(b"READY").map_err(|e| e.to_string())?;
        if p.net.client.recv().map_err(|e| e.to_string())? != b"GO" {
            return Err("expected GO".into());
        }
        let t_on = Instant::now();
        let o = gdn::custodian(&mut p, &mut seeds, gs, &inp, late_bit, final_flush)?;
        let mut ov = o.v.clone();
        if p.fire("output") {
            ov[0] = fp61_add(ov[0], 1 << gdn::FV);
        }
        p.open_to_client("gdn_o", gdn::FV, &ov);
        p.send_output_macs(&o);
        let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
        p.net.set_stage("done");
        return send_stats(&mut p, id, threads, online_ms, 0.0, "gdn_");
    }
    let sh = sh.expect("--shape");
    sh.validate()?;
    let (t, g, d, rope) = (sh.t, sh.g, sh.d, sh.rope);
    // Inputs: cached K, V (t x d, pre-RoPE), and the token's q (g x d), k, v (d), all at 2^FQ.
    let inp = dec_u64(&p.net.client.recv().map_err(|e| e.to_string())?);
    let want = 2 * t * d + g * d + 2 * d;
    if inp.len() != want {
        return Err(format!("input share has {} elements, expected {want}", inp.len()));
    }
    // Prefill: authenticate the cache and append it (RoPE at positions 0..t, then replicate). Not the decode step.
    p.net.set_stage("prefill");
    let t_pre = Instant::now();
    let kv = p.auth3(&inp[..2 * t * d]);
    let mut k_au = rope_au(&kv.range(0..t * d), d, rope, |r| r);
    let mut v_au = kv.range(t * d..2 * t * d);
    let mut k_rep = replicate(&mut p, &mut seeds, &k_au, "prefill_key_forward", tamper_delta("prefill_key_forward"));
    let mut v_rep = replicate(&mut p, &mut seeds, &v_au, "prefill_value_forward", tamper_delta("prefill_value_forward"));
    p.flush();
    let prefill_ms = t_pre.elapsed().as_secs_f64() * 1e3;
    p.net.client.send(b"READY").map_err(|e| e.to_string())?;
    let go = p.net.client.recv().map_err(|e| e.to_string())?;
    if go != b"GO" {
        return Err("expected GO".into());
    }

    // ---- decode step for the token at position t ----
    let t_on = Instant::now();
    let rows = sh.rows();
    p.net.set_stage("dec_input");
    let tok = p.auth3(&inp[2 * t * d..]);
    let q = rope_au(&tok.range(0..g * d), d, rope, |_| t);
    let k_new = rope_au(&tok.range(g * d..g * d + d), d, rope, |_| t);
    let v_new = tok.range(g * d + d..g * d + 2 * d);
    p.net.set_stage("dec_append");
    let kr = replicate(&mut p, &mut seeds, &k_new, "key_forward", tamper_delta("key_forward"));
    let vr = replicate(&mut p, &mut seeds, &v_new, "value_forward", tamper_delta("value_forward"));
    k_au.extend(&k_new);
    v_au.extend(&v_new);
    k_rep.extend(&kr);
    v_rep.extend(&vr);
    p.net.set_stage("dec_scores");
    let mut check1 = ProdCheck::new(&mut p, "attn/scores");
    let qr = replicate(&mut p, &mut seeds, &q, "query_forward", tamper_delta("query_forward"));
    let zl = local_product(&mut p, &mut seeds, &qr, &k_rep, Layout::Transposed, g, d, rows, "score_local", tamper_delta("score_local"), 0);
    let z = p.auth3(&zl);
    check1.items.push(Item { x: &q, y: &k_au, layout: Layout::Transposed, z: z.clone(), m: g, k: d, n: rows });
    p.net.set_stage("dec_check_scores");
    let checked1 = check1.verify(&mut p);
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
    let y = rs.eval(&mut p, &sums); // rsqrt(S / W) at 2^fy
    let inv = p.square(&y); // W / S at 2^(2 fy)
    // 1 / S <= 2^m at 2^INV_F
    let inv = p.trunc_v(&inv, 2 * rs.fy + lw + sh.sum_min_log2 + 1, 2 * rs.fy - INV_F + lw, true, None);
    p.net.set_stage("dec_values");
    let mut check2 = ProdCheck::new(&mut p, "attn/values");
    let wrep = replicate(&mut p, &mut seeds, &w, "weight_forward", tamper_delta("weight_forward"));
    let ol = local_product(&mut p, &mut seeds, &wrep, &v_rep, Layout::Rows, g, rows, d, "value_local", tamper_delta("value_local"), 0);
    let o1 = p.auth3(&ol); // sum_t w_t v_t at 2^(OF + FQ)
    check2.items.push(Item { x: &w, y: &v_au, layout: Layout::Rows, z: o1.clone(), m: g, k: rows, n: d });
    p.net.set_stage("dec_check_values");
    let checked2 = check2.verify(&mut p);
    p.net.set_stage("dec_output");
    if late_bit {
        p.tamper = Some("bit_dealer".into());
    }
    // o' / S: o' at 2^(OF + FQ) -> 2^20 first (|o'| <= S max|v| <= rows 2^VMAX), then times 1 / S at 2^INV_F
    let o20 = p.trunc_v(&o1, OF + FQ + (rows as f64).log2().ceil() as u32 + VMAX_LOG2 + 1, OF + FQ - 20, true, None);
    let pr = p.mul_rows(&o20, &inv, d); // |o| <= max|v| at 2^(20 + INV_F)
    let o = p.trunc_v(&pr, 20 + INV_F + VMAX_LOG2 + 2, 20 + INV_F - OUT_F, true, None);
    // The output gates' bit checks and the product's sacrifice are compared only at a flush: flush before opening.
    p.net.set_stage("dec_output_check");
    if final_flush {
        p.flush();
    }
    let mut ov = o.v.clone();
    if p.fire("output") {
        ov[0] = fp61_add(ov[0], 1 << OUT_F);
    }
    p.open_to_client("o", OUT_F, &ov);
    p.send_output_macs(&o);
    let online_ms = t_on.elapsed().as_secs_f64() * 1e3;
    p.net.set_stage("done");
    let _ = (checked1, checked2);
    send_stats(&mut p, id, threads, online_ms, prefill_ms, "dec_")
}

/// Per-custodian stats to the client: totals over the stages named `prefix*`, and every stage.
fn send_stats(p: &mut Party, id: usize, threads: usize, online_ms: f64, prefill_ms: f64, prefix: &str) -> Result<(), String> {
    let stages: Vec<String> = p
        .net
        .stats
        .iter()
        .map(|(k, s)| format!("\"{k}\":{{\"ms\":{:.2},\"online_sent\":{},\"offline_sent\":{},\"rounds\":{},\"calls\":{}}}", s.ms, s.online_sent, s.offline_sent, s.rounds, s.calls))
        .collect();
    let tot = |f: &dyn Fn(&net::StageStat) -> u64| -> u64 { p.net.stats.iter().filter(|(k, _)| k.starts_with(prefix)).map(|(_, s)| f(s)).sum() };
    let json = format!(
        "{{\"id\":{id},\"threads\":{threads},\"prefill_ms\":{prefill_ms:.1},\"online_ms\":{online_ms:.2},\"decode_online_sent\":{},\"decode_offline_sent\":{},\"decode_rounds\":{},\"spline_gates\":{},\
\"checks\":{{\"mac\":{},\"freivalds\":{}}},\"tamper\":{:?},\"tamper_fired\":{},\"stages\":{{{}}}}}",
        tot(&|s| s.online_sent),
        tot(&|s| s.offline_sent),
        tot(&|s| s.rounds),
        p.spline_gates,
        p.checks.mac,
        p.checks.freivalds,
        p.tamper.clone().unwrap_or_default(),
        p.tamper_fired(),
        stages.join(","),
    );
    p.net.client.send(format!("STATS{json}").as_bytes()).map_err(|e| e.to_string())?;
    Ok(())
}

/// `|v| < 2^VMAX_LOG2` for every value the client shares (checked by the client).
const VMAX_LOG2: u32 = 4;

// ------------------------------------------------------------------------------------------------------
// Client
// ------------------------------------------------------------------------------------------------------

fn client_delta(macs: &[Vec<u8>]) -> Option<u64> {
    let parts: Vec<(u64, u64)> = macs.iter().map(|m| (u64::from_le_bytes(m[4..12].try_into().unwrap()), u64::from_le_bytes(m[12..20].try_into().unwrap()))).collect();
    let mut delta = 0u64;
    for j in 0..3 {
        let (from1, from2) = (parts[(j + 1) % 3].1, parts[(j + 2) % 3].0);
        if from1 != from2 {
            return None;
        }
        delta = fp61_add(delta, from1);
    }
    Some(delta)
}

fn client_mac_check(y: &[u64], macs: &[Vec<u8>]) -> bool {
    let Some(delta) = client_delta(macs) else { return false };
    let shares: Vec<Vec<u64>> = macs.iter().map(|m| dec_u64(&m[20..])).collect();
    if shares.iter().any(|s| s.len() != y.len()) {
        return false;
    }
    (0..y.len()).all(|i| fp61_add(fp61_add(shares[0][i], shares[1][i]), shares[2][i]) == fp61_mul(delta, y[i]))
}

/// The public logit bound of `attention_falsifiers.rs` for gains `1 + g`: `16 max_block sigma_max(D_q R D_k)` over all
/// RoPE angles.
fn logit_bound(a: &[f64], b: &[f64], d: usize, rope: usize) -> f64 {
    let h = rope / 2;
    let mut sig = 0.0f64;
    for i in 0..h {
        let (a1, a2, b1, b2) = (a[i], a[i + h], b[i], b[i + h]);
        let det = (a1 * a2 * b1 * b2).abs();
        for fro2 in [a1 * a1 * b1 * b1 + a2 * a2 * b2 * b2, a1 * a1 * b2 * b2 + a2 * a2 * b1 * b1] {
            sig = sig.max(((fro2 + (fro2 * fro2 - 4.0 * det * det).max(0.0).sqrt()) / 2.0).sqrt());
        }
    }
    for i in rope..d {
        sig = sig.max((a[i] * b[i]).abs());
    }
    d as f64 / 16.0 * sig
}

/// Client data: q, k (norm `sqrt(d)` before the gains, as after RMSNorm), v; the public squared-norm bounds of the
/// fixed-point rows from the gains, `(sqrt(d) max|1 + g| 2^FQ + sqrt(d) / 2)^2` (the rounding moves each coordinate by
/// at most 1/2); and the tight bound of `attention_falsifiers.rs` for comparison.
struct Data {
    q: Vec<f64>,
    k: Vec<f64>,
    v: Vec<f64>,
    nq: u64,
    nk: u64,
    tight: f64,
}

fn gauss(s: &mut Stream) -> f64 {
    let u1 = (s.below(1 << 52) as f64 + 0.5) / (1u64 << 52) as f64;
    let u2 = s.below(1 << 52) as f64 / (1u64 << 52) as f64;
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

/// Rows of norm `sqrt(d)` times the gains. `align` mixes a shared direction into the queries, a sink key (key 0) and
/// every 97th key, so every row has a large score near the same value and a few others score high.
fn draw(sh: &Shape, seed: &[u8; 32]) -> Data {
    let (t, g, d) = (sh.t, sh.g, sh.d);
    let mut s = Stream::new(seed, "client/attn/data", 0);
    let ga: Vec<f64> = (0..d).map(|_| 1.0 + 0.25 * gauss(&mut s)).collect();
    let gb: Vec<f64> = (0..d).map(|_| 1.0 + 0.25 * gauss(&mut s)).collect();
    let dir: Vec<f64> = (0..d).map(|_| gauss(&mut s)).collect();
    let row = |s: &mut Stream, gains: &[f64], align: f64| -> Vec<f64> {
        let mut u: Vec<f64> = (0..d).map(|i| gauss(s) + align * dir[i]).collect();
        let n = (u.iter().map(|x| x * x).sum::<f64>() / d as f64).sqrt();
        for (x, gi) in u.iter_mut().zip(gains) {
            *x = *x / n * gi;
        }
        u
    };
    let mut k = Vec::with_capacity((t + 1) * d);
    for r in 0..=t {
        // key 0 is a sink (strongly aligned with every query), and a few keys are aligned with the query direction
        let al = if r == 0 { 6.0 } else if r % 97 == 5 { 3.0 } else { 0.0 };
        k.extend(row(&mut s, &gb, al));
    }
    let mut q = Vec::with_capacity(g * d);
    for _ in 0..g {
        q.extend(row(&mut s, &ga, 6.0));
    }
    let v: Vec<f64> = (0..(t + 1) * d).map(|_| (gauss(&mut s) * 2.0).clamp(-15.0, 15.0)).collect();
    let tight = logit_bound(&ga, &gb, d, sh.rope);
    let nb = |g: &[f64]| -> u64 {
        let m = g.iter().fold(0.0f64, |m, x| m.max(x.abs()));
        ((d as f64).sqrt() * m * (1u64 << FQ) as f64 + (d as f64).sqrt() / 2.0).powi(2).ceil() as u64
    };
    Data { q, k, v, nq: nb(&ga), nk: nb(&gb), tight }
}

fn fx(x: f64, f: u32) -> i64 {
    (x * (1u64 << f) as f64).round() as i64
}

/// `f64` reference from the fixed-point inputs: (max-free with the table function, exact softmax), each `g x d`; and
/// the smallest row sum of the max-free weights.
fn reference(sh: &Shape, q: &[i64], k: &[i64], v: &[i64]) -> (Vec<f64>, Vec<f64>, f64, f64) {
    let (t, g, d, rope) = (sh.t, sh.g, sh.d, sh.rope);
    let rows = t + 1;
    let h = rope / 2;
    let rot = |x: &[i64], pos: usize| -> Vec<f64> {
        let mut o = vec![0.0f64; d];
        for i in 0..h {
            let (c, s) = cos_sin(pos, i, rope);
            o[i] = (x[i] * c - x[i + h] * s) as f64;
            o[i + h] = (x[i + h] * c + x[i] * s) as f64;
        }
        for i in rope..d {
            o[i] = (x[i] << FR) as f64;
        }
        o.iter().map(|y| y / 2f64.powi((FQ + FR) as i32)).collect()
    };
    let kr: Vec<Vec<f64>> = (0..rows).map(|r| rot(&k[r * d..(r + 1) * d], r)).collect();
    let mut mf = vec![0.0f64; g * d];
    let mut ex = vec![0.0f64; g * d];
    let mut min_sum = f64::INFINITY;
    let mut max_abs_s = 0.0f64;
    for hq in 0..g {
        let qv = rot(&q[hq * d..(hq + 1) * d], t);
        let s: Vec<f64> = kr.iter().map(|kv| qv.iter().zip(kv).map(|(a, b)| a * b).sum::<f64>() / 16.0).collect();
        max_abs_s = s.iter().fold(max_abs_s, |m, x| m.max(x.abs()));
        // row-maximum mode is exact softmax (shift invariance); public-shift mode saturates above `c`
        let mx0 = s.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let w: Vec<f64> = if sh.rowmax { s.iter().map(|&x| (x - mx0).exp()).collect() } else { s.iter().map(|&x| (x - sh.shift).min(0.0).exp()).collect() };
        let sum: f64 = w.iter().sum();
        min_sum = min_sum.min(sum);
        let mx = s.iter().cloned().fold(f64::NEG_INFINITY, f64::max);
        let e: Vec<f64> = s.iter().map(|&x| (x - mx).exp()).collect();
        let es: f64 = e.iter().sum();
        for r in 0..rows {
            for j in 0..d {
                let vv = v[r * d + j] as f64 / (1u64 << FQ) as f64;
                mf[hq * d + j] += w[r] / sum * vv;
                ex[hq * d + j] += e[r] / es * vv;
            }
        }
    }
    (mf, ex, min_sum, max_abs_s)
}

struct Run {
    bound_proved: f64,
    bound_tight: f64,
    online_ms: f64,
    err_maxfree: f64,
    err_exact: f64,
    min_sum: f64,
    max_abs_s: f64,
    client_mac_ok: bool,
    custodians: Vec<String>,
}

fn json_num(s: &str, key: &str) -> f64 {
    let pat = format!("\"{key}\":");
    let i = s.find(&pat).unwrap_or_else(|| panic!("stats lack {key}")) + pat.len();
    let e = s[i..].find(|c: char| !(c.is_ascii_digit() || c == '.' || c == '-' || c == 'e')).map(|e| i + e).unwrap_or(s.len());
    s[i..e].parse().unwrap_or_else(|_| panic!("stats {key} not numeric"))
}

/// One client + three custodian processes. The norm bounds come from the drawn gains; the shift is the proved bound
/// when `sh.shift` is NaN. `Err("CUSTODIAN_ABORT ...")` when a custodian aborts, `Err("CLIENT_MAC_REJECT")`
/// when the output MAC fails and MAC checks are not weakened.
fn run(sh0: &Shape, threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<Run, String> {
    let data = draw(sh0, &urandom32());
    let mut sh = sh0.clone();
    sh.nq = data.nq;
    sh.nk = data.nk;
    if sh.shift.is_nan() {
        sh.shift = sh.bound();
    }
    sh.validate()?;
    let (t, g, d) = (sh.t, sh.g, sh.d);
    let q: Vec<i64> = data.q.iter().map(|&x| fx(x, FQ)).collect();
    let k: Vec<i64> = data.k.iter().map(|&x| fx(x, FQ)).collect();
    let v: Vec<i64> = data.v.iter().map(|&x| fx(x, FQ)).collect();
    if v.iter().any(|&x| x.unsigned_abs() >= 1u64 << (VMAX_LOG2 + FQ)) {
        return Err("client: a value exceeds 2^VMAX_LOG2".into());
    }
    // the norm preconditions of the proved bound, on every row
    let sqn = |x: &[i64]| x.iter().map(|&a| (a as i128 * a as i128) as u128).sum::<u128>();
    if q.chunks(d).any(|r| sqn(r) > sh.nq as u128) || k.chunks(d).any(|r| sqn(r) > sh.nk as u128) {
        return Err("client: a q or k row exceeds its public norm bound".into());
    }
    let (mf, ex, min_sum, max_abs_s) = reference(&sh, &q, &k, &v);
    if max_abs_s > sh.bound() {
        return Err(format!("client: a score {max_abs_s:.3} exceeds the proved bound {:.3}", sh.bound()));
    }
    if min_sum < 2f64.powi(-(sh.sum_min_log2 as i32)) {
        return Err(format!("client: row sum {min_sum:.3e} below the public 2^-{}", sh.sum_min_log2));
    }
    // Input order: K (t x d), V (t x d), q (g x d), k_new, v_new.
    let mut flat: Vec<i64> = Vec::with_capacity(2 * t * d + g * d + 2 * d);
    flat.extend_from_slice(&k[..t * d]);
    flat.extend_from_slice(&v[..t * d]);
    flat.extend_from_slice(&q);
    flat.extend_from_slice(&k[t * d..]);
    flat.extend_from_slice(&v[t * d..]);
    let (o, client_mac_ok, stats, online_ms) = run_procs(&sh.args(), &flat, g * d, "o", threads, tamper, weaken)?;
    let of: Vec<f64> = o.iter().map(|&x| fp_signed(x) as f64 / (1u64 << OUT_F) as f64).collect();
    let err = |r: &[f64]| of.iter().zip(r).fold(0.0f64, |m, (a, b)| m.max((a - b).abs()));
    let mac_checked = !weaken.unwrap_or("").split(',').any(|w| w == "mac");
    if mac_checked && !client_mac_ok {
        return Err("CLIENT_MAC_REJECT".into());
    }
    Ok(Run { bound_proved: sh.bound(), bound_tight: data.tight, online_ms, err_maxfree: err(&mf), err_exact: err(&ex), min_sum, max_abs_s, client_mac_ok, custodians: stats })
}

/// Share `flat` 3-way to three custodian processes started with `custodian_args`, release them (`GO`) after `READY`,
/// receive the opening tagged `tag` (`out_len` elements), its MACs and the custodians' stats. `Err("CUSTODIAN_ABORT
/// ...")` when a custodian aborts (its stderr tail is included).
fn run_procs(custodian_args: &[String], flat: &[i64], out_len: usize, tag: &str, threads: usize, tamper: Option<(&str, usize)>, weaken: Option<&str>) -> Result<(Vec<u64>, bool, Vec<String>, f64), String> {
    let mut s0 = Stream::new(&urandom32(), "client/share0", 0);
    let mut s1 = Stream::new(&urandom32(), "client/share1", 0);
    let mut shares: [Vec<u64>; 3] = std::array::from_fn(|_| Vec::with_capacity(flat.len()));
    for &x in flat {
        let (a, b) = (s0.fp(), s1.fp());
        shares[0].push(a);
        shares[1].push(b);
        shares[2].push(fp61_sub(fp61_sub(fp_from_i128(x as i128), a), b));
    }
    let dir = std::env::temp_dir().join(format!("dark3p-{}-{}", std::process::id(), urandom32()[..6].iter().map(|b| format!("{b:02x}")).collect::<String>()));
    std::fs::create_dir(&dir).map_err(|e| e.to_string())?;
    let listener = UnixListener::bind(dir.join("client.sock")).map_err(|e| e.to_string())?;
    let exe = std::env::current_exe().map_err(|e| e.to_string())?;
    let mut children: Vec<Child> = Vec::new();
    let errs: Vec<PathBuf> = (0..3).map(|i| dir.join(format!("custodian{i}.err"))).collect();
    for i in 0..3 {
        let mut c = Command::new(&exe);
        c.args(["--custodian", &i.to_string(), "--dir"]).arg(&dir).args(custodian_args).args(["--threads", &threads.to_string()]);
        if let Some((class, who)) = tamper {
            if who == i {
                c.args(["--tamper", class]);
            }
        }
        if let Some(w) = weaken {
            c.args(["--weaken", w]);
        }
        c.stderr(std::fs::File::create(&errs[i]).map_err(|e| e.to_string())?);
        children.push(c.spawn().map_err(|e| e.to_string())?);
    }
    let cleanup = |dir: &Path| {
        let _ = std::fs::remove_dir_all(dir);
    };
    let abort = |children: &mut Vec<Child>, what: String| -> String {
        let mut codes = Vec::new();
        for c in children.iter_mut() {
            if c.try_wait().ok().flatten().is_none() {
                let _ = c.kill();
            }
            codes.push(c.wait().map(|s| s.code()).unwrap_or(None));
        }
        let tails: Vec<String> = errs.iter().map(|e| std::fs::read_to_string(e).unwrap_or_default().lines().filter(|l| l.contains("panicked") || l.contains("failed") || l.contains("MAC") || l.contains("Error") || l.contains("error")).take(3).collect::<Vec<_>>().join(" | ")).collect();
        cleanup(&dir);
        format!("CUSTODIAN_ABORT ({what}) exit codes {codes:?} stderr {tails:?}")
    };
    let mut links: Vec<Option<Link>> = vec![None, None, None];
    for _ in 0..3 {
        let (s, _) = listener.accept().map_err(|e| e.to_string())?;
        let mut l = Link::new(s).map_err(|e| e.to_string())?;
        let id = l.recv().map_err(|e| e.to_string())?[0] as usize;
        links[id] = Some(l);
    }
    let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
    for (i, l) in links.iter_mut().enumerate() {
        if let Err(e) = l.send(&enc_u64(&shares[i])) {
            return Err(abort(&mut children, format!("input send: {e}")));
        }
    }
    for l in links.iter_mut() {
        match l.recv() {
            Ok(m) if m == b"READY" => {}
            Ok(_) => return Err(abort(&mut children, "custodian sent something other than READY".into())),
            Err(e) => return Err(abort(&mut children, format!("before READY: {e}"))),
        }
    }
    let t_online = Instant::now();
    for l in links.iter_mut() {
        if let Err(e) = l.send(b"GO") {
            return Err(abort(&mut children, format!("GO: {e}")));
        }
    }
    let recv_all = |links: &mut Vec<Link>| -> Result<Vec<Vec<u8>>, String> { links.iter_mut().map(|l| l.recv().map_err(|e| e.to_string())).collect() };
    let outs = match recv_all(&mut links) {
        Ok(m) => m,
        Err(e) => return Err(abort(&mut children, format!("output: {e}"))),
    };
    let mut o = vec![0u64; out_len];
    for m in &outs {
        let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
        if &m[4..4 + tl] != tag.as_bytes() {
            return Err(abort(&mut children, "unexpected opening tag".into()));
        }
        let sv = dec_u64(&m[8 + tl..]);
        if sv.len() != o.len() {
            return Err(abort(&mut children, format!("output share has {} elements, expected {}", sv.len(), o.len())));
        }
        for (acc, x) in o.iter_mut().zip(sv) {
            *acc = fp61_add(*acc, x);
        }
    }
    let macs = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"MACS")) => m,
        Ok(_) => return Err(abort(&mut children, "expected MACS".into())),
        Err(e) => return Err(abort(&mut children, format!("MACS: {e}"))),
    };
    let client_mac_ok = client_mac_check(&o, &macs);
    let online_ms = t_online.elapsed().as_secs_f64() * 1e3;
    let stats = match recv_all(&mut links) {
        Ok(m) if m.iter().all(|x| x.starts_with(b"STATS")) => m.iter().map(|x| String::from_utf8_lossy(&x[5..]).to_string()).collect::<Vec<_>>(),
        Ok(_) => return Err(abort(&mut children, "expected STATS".into())),
        Err(e) => return Err(abort(&mut children, format!("STATS: {e}"))),
    };
    for c in children.iter_mut() {
        let st = c.wait().map_err(|e| e.to_string())?;
        if !st.success() {
            cleanup(&dir);
            return Err(format!("custodian exited with {st}"));
        }
    }
    cleanup(&dir);
    Ok((o, client_mac_ok, stats, online_ms))
}

/// Deviation classes: (tamper class, deviating custodian, what it does).
const CLASSES: [(&str, usize, &str); 8] = [
    ("prefill_key_forward", 0, "forwards its re-randomized share of the cached (rotated) keys with 8 added to one entry at append time"),
    ("prefill_value_forward", 2, "forwards its re-randomized share of the cached values with 8 added to one entry at append time"),
    ("value_forward", 0, "forwards its re-randomized share of the new value with 8 added to one entry"),
    ("key_forward", 1, "forwards its re-randomized share of the new rotated key with 8 added to one entry (the honest receiver's copy is wrong)"),
    ("query_forward", 2, "forwards its re-randomized share of the rotated q with 8 added to one entry"),
    ("score_local", 0, "adds 1/4 (in s) to one entry of its local score product before authenticating it"),
    ("weight_forward", 1, "forwards its re-randomized share of the exp weights with 1 added to one entry"),
    ("value_local", 2, "adds 2 to one entry of its local value product before authenticating it"),
];

/// The `final_bit_dealer` class: the custodian that deals the last truncation deals a non-bit mask bit with
/// consistent MACs (vgates.rs `bit_dealer`), armed only after the last Freivalds check. The real checker must abort at
/// the final flush before the opening; without that flush (`--weaken final_flush`, the construction before it
/// existed) the run must complete with the deviation fired, and the client's output MAC accepts. The dealer of that
/// truncation is found by trying each custodian under the weakened checker. Returns (report line, JSON, ok).
fn final_gate_class(threads: usize, mut go: impl FnMut(usize, Option<&str>) -> Result<(Vec<String>, f64), String>) -> (String, String, bool) {
    let _ = threads;
    let fired = |c: &[String]| c.iter().any(|x| x.contains("\"tamper_fired\":true"));
    let mut found = None;
    for who in 0..3 {
        // `go` returns Ok only when the client's output MAC check passed (run_procs / run reject otherwise)
        if let Ok((c, err)) = go(who, Some("final_flush")) {
            if fired(&c) {
                found = Some((who, err));
                break;
            }
        }
    }
    let Some((who, weak_err)) = found else {
        return ("final_bit_dealer: no custodian's deviation fired under the weakened checker -> FAIL".into(), "{\"class\":\"final_bit_dealer\",\"ok\":false}".into(), false);
    };
    let strong = go(who, None);
    // the abort must come from the final flush's stage (attention: dec_output_check; GDN: gdn_output)
    let strong_by_check = matches!(&strong, Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian") && (e.contains("stage dec_output_check") || e.contains("stage gdn_output")));
    let ok = strong_by_check;
    let line = format!(
        "final_bit_dealer (custodian {who}): real checker {}; without the final flush accepts (client MAC ok) with output error {weak_err:.3e} -> {}",
        if strong_by_check { "rejects at the final flush".to_string() } else { format!("{:?}", strong.as_ref().err().map(|e| e.chars().take(200).collect::<String>())) },
        if ok { "ok" } else { "FAIL" }
    );
    let js = format!("{{\"class\":\"final_bit_dealer\",\"custodian\":{who},\"deviation\":\"deals a non-bit mask bit with consistent MACs in a truncation after the last Freivalds check\",\"real_checker_rejects_at_final_flush\":{strong_by_check},\"weakened\":\"final_flush\",\"weakened_output_error\":{weak_err:.4e},\"ok\":{ok}}}");
    (line, js, ok)
}

/// `--layer gdn`: the chunked Gated-DeltaNet decode (`gdn.rs`), per-token traffic and time, and its suite.
fn gdn_bench(args: &[String]) -> Result<(), String> {
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let heads: usize = arg(args, "--heads").map(|s| s.parse().unwrap()).unwrap_or(16);
    let dk: usize = arg(args, "--dk").map(|s| s.parse().unwrap()).unwrap_or(128);
    let chunks: Vec<usize> = arg(args, "--chunks").unwrap_or_else(|| "16,32,64".into()).split(',').map(|x| x.parse().unwrap()).collect();
    let mut st = Stream::new(&urandom32(), "client/gdn/a", 0);
    let a_coef: Vec<f64> = (0..heads).map(|_| (st.below(1 << 20) as f64 / (1u64 << 20) as f64 * 3.0 - 1.0).exp()).collect();
    // the public gate-input bound: Qwen3.5-0.8B's weights give at most 106 (projection_in_table, attention_falsifiers)
    let gate_bound: f64 = arg(args, "--gate-bound").map(|s| s.parse().unwrap()).unwrap_or(106.05);
    let shape = |c: usize, steps: usize| gdn::GdnShape { heads, dk, dv: dk, chunk: c, steps, a_coef: a_coef.clone(), gate_bound };
    // largest over the custodians of the sum over the stages named `prefix*`
    let per = |r: &gdn::GdnRun, prefix: &str, key: &str| -> f64 {
        r.custodians
            .iter()
            .map(|c| {
                let mut tot = 0.0;
                let mut from = 0;
                while let Some(i) = c[from..].find(&format!("\"{prefix}")) {
                    let at = from + i;
                    let obj = at + c[at..].find('{').unwrap();
                    let end = obj + c[obj..].find('}').unwrap();
                    tot += json_num(&c[obj..=end], key);
                    from = end;
                }
                tot
            })
            .fold(0.0, f64::max)
    };
    let mut rows = Vec::new();
    println!("{:>4} {:>6} {:>12} {:>14} {:>9} {:>14} {:>16} {:>12} {:>10}", "C", "steps", "tok sent (B)", "chunk end (B)", "tok rnds", "amortized (B)", "amortized ms/tok", "max |err|", "max |o|");
    for &c in &chunks {
        let steps = c + c / 2;
        let sh = shape(c, steps);
        let r = gdn::run(&sh, threads, None, None)?;
        let (tok_b, tok_r, tok_ms) = (per(&r, "gdn_tok", "online_sent"), per(&r, "gdn_tok", "rounds"), per(&r, "gdn_tok", "ms"));
        let (end_b, end_ms) = (per(&r, "gdn_end", "online_sent"), per(&r, "gdn_end", "ms"));
        let amort_b = (tok_b + end_b) / steps as f64;
        let amort_ms = (tok_ms + end_ms) / steps as f64;
        println!("{c:>4} {steps:>6} {:>12.0} {:>14.0} {:>9.0} {:>14.0} {:>16.2} {:>12.3e} {:>10.3}", tok_b / steps as f64, end_b, tok_r / steps as f64, amort_b, amort_ms, r.err, r.max_out);
        if !r.client_mac_ok || r.err > 2e-2 * r.max_out.max(1.0) {
            return Err(format!("honest gdn run C = {c}: client MAC {}, error {:.3e} against the f64 recurrence", r.client_mac_ok, r.err));
        }
        rows.push(format!(
            "{{\"chunk\":{c},\"steps\":{steps},\"heads\":{heads},\"dk\":{dk},\"dv\":{dk},\"online_ms\":{:.2},\"per_token_sent_in_chunk\":{:.0},\"chunk_end_sent\":{end_b:.0},\"amortized_sent_per_token\":{amort_b:.0},\"amortized_ms_per_token\":{amort_ms:.3},\"rounds_per_token\":{:.1},\"max_abs_err\":{:.4e},\"max_abs_out\":{:.4},\"max_abs_state\":{:.4},\"custodians\":[{}]}}",
            r.online_ms, tok_b / steps as f64, tok_r / steps as f64, r.err, r.max_out, r.max_state, r.custodians.join(",")
        ));
    }
    let mut suite = Vec::new();
    let mut all_ok = true;
    if args.iter().any(|a| a == "--suite") {
        let c = chunks[0];
        let sd = shape(c, c + 1);
        let fired = |r: &gdn::GdnRun| r.custodians.iter().any(|x| x.contains("\"tamper_fired\":true"));
        for (class, who, what) in gdn::CLASSES {
            let strong = gdn::run(&sd, threads, Some((class, who)), None);
            let strong_by_check = matches!(&strong, Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian") && e.contains("_check, flush"));
            let weak = gdn::run(&sd, threads, Some((class, who)), Some("freivalds,range"));
            let (weak_ok, weak_fired, weak_err) = match &weak {
                Ok(w) => (true, fired(w), w.err),
                Err(e) => {
                    println!("  {class} weakened run: {}", e.chars().take(300).collect::<String>());
                    (false, false, f64::NAN)
                }
            };
            // The output effect is reported, not required: a forged S_0^T k entry reaches u scaled by the token's
            // cumulative decay, which a strongly decaying head makes negligible (observed: 3e-5 in one run, 3 in another).
            let ok = strong_by_check && weak_ok && weak_fired;
            all_ok &= ok;
            let stage = strong.as_ref().err().and_then(|e| e.find("(stage ").map(|i| e[i + 7..].split(',').next().unwrap_or("").to_string())).unwrap_or_default();
            println!(
                "{class} (custodian {who}): real checker {} (stage {stage}); without the Freivalds and range checks {} with output error {weak_err:.3e} -> {}",
                if strong_by_check { "rejects at a Freivalds check" } else { "DOES NOT reject at a Freivalds check" },
                if weak_ok { "accepts" } else { "rejects" },
                if ok { "ok" } else { "FAIL" }
            );
            suite.push(format!(
                "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_rejects_by_check\":{strong_by_check},\"abort_stage\":\"{stage}\",\"weakened\":\"freivalds,range\",\"weakened_accepts\":{weak_ok},\"weakened_fired\":{weak_fired},\"weakened_output_error\":{weak_err:.4e},\"ok\":{ok}}}"
            ));
        }
    }
    if args.iter().any(|a| a == "--suite") {
        let c = chunks[0];
        let (line, js, ok) = final_gate_class(threads, |who, weaken| gdn::run(&shape(c, c + 1), threads, Some(("final_bit_dealer", who)), weaken).map(|r| (r.custodians, r.err)));
        println!("{line}");
        suite.push(js);
        all_ok &= ok;
    }
    if let Some(path) = arg(args, "--json") {
        let json = format!(
            "{{\n\"benchmark\":\"dark_attention_3proc --layer gdn\",\n\"computation\":\"Gated-DeltaNet decode (S <- alpha S, u = S^T k, delta = beta (v - u), S += k delta^T, o = S^T q) for H heads of d_k = d_v, chunked: the state is touched once per C tokens\",\n\
\"protocol\":\"3 custodian OS processes over UnixStream, at most one actively malicious, abort; replicated copies for every product of secrets, each checked by a Freivalds test against the authenticated operands; alpha, beta by verified splines; coefficient and gate products by verified Beaver products\",\n\"threads_per_custodian\":{threads},\n\
\"notes\":[\"per_token_sent_in_chunk averages the gdn_tok* stages over all steps; chunk_end_sent is the gdn_end* stages total (one chunk end per run); amortized = both over steps\",\"bytes include 8-byte frame headers\",\"single machine, Unix sockets: add rounds x RTT for a network\"],\n\
\"runs\":[\n{}\n],\n\"suite\":[\n{}\n]\n}}\n",
            rows.join(",\n"),
            suite.join(",\n")
        );
        std::fs::write(&path, json).map_err(|e| e.to_string())?;
        println!("wrote {path}");
    }
    if all_ok { Ok(()) } else { Err("gdn suite: a deviation class was not rejected by the real checker or not accepted without it".into()) }
}

fn bench_main(args: &[String]) -> Result<(), String> {
    if arg(args, "--layer").as_deref() == Some("gdn") {
        return gdn_bench(args);
    }
    let threads: usize = arg(args, "--threads").map(|s| s.parse().unwrap()).unwrap_or(2);
    let g: usize = arg(args, "--g").map(|s| s.parse().unwrap()).unwrap_or(4);
    let d: usize = arg(args, "--d").map(|s| s.parse().unwrap()).unwrap_or(256);
    let rope: usize = arg(args, "--rope").map(|s| s.parse().unwrap()).unwrap_or(64.min(d));
    // default: the row-maximum tree; `--shift C|bound` selects the public-shift (max-free) softmax
    let shift_arg = arg(args, "--shift");
    let rowmax = shift_arg.is_none();
    let shift: f64 = shift_arg.map(|s| if s == "bound" { f64::NAN } else { s.parse().unwrap() }).unwrap_or(0.0);
    let m: u32 = arg(args, "--sum-min-log2").map(|s| s.parse().unwrap()).unwrap_or(3);
    let ts: Vec<usize> = arg(args, "--ts").unwrap_or_else(|| "64,256,1024".into()).split(',').map(|x| x.parse().unwrap()).collect();
    let shape = |t: usize| Shape { t, g, d, rope, nq: 0, nk: 0, shift, sum_min_log2: m, rowmax };
    let per = |r: &Run, key: &str| -> Vec<f64> { r.custodians.iter().map(|c| json_num(c, key)).collect() };
    let mut rows = Vec::new();
    println!("{:>6} {:>10} {:>26} {:>9} {:>11} {:>11} {:>10} {:>9} {:>15}", "T", "online ms", "decode sent/custodian (B)", "rounds", "err maxfree", "err exact", "min sum", "max |s|", "B proved/tight");
    for &t in &ts {
        let r = run(&shape(t), threads, None, None)?;
        let (on, rd) = (per(&r, "decode_online_sent"), per(&r, "decode_rounds"));
        println!(
            "{t:>6} {:>10.1} {:>26} {:>9} {:>11.3e} {:>11.3e} {:>10.3e} {:>9.3} {:>7.2}/{:<7.2}",
            r.online_ms,
            on.iter().map(|x| format!("{x:.0}")).collect::<Vec<_>>().join(","),
            rd.iter().map(|x| format!("{x:.0}")).collect::<Vec<_>>().join(","),
            r.err_maxfree,
            r.err_exact,
            r.min_sum,
            r.max_abs_s,
            r.bound_proved,
            r.bound_tight
        );
        if !r.client_mac_ok || r.err_maxfree > 2e-3 {
            return Err(format!("honest run T = {t}: client MAC {}, error against the max-free reference {:.3e}", r.client_mac_ok, r.err_maxfree));
        }
        rows.push(format!(
            "{{\"T\":{t},\"G\":{g},\"D\":{d},\"online_ms\":{:.2},\"err_maxfree\":{:.4e},\"err_exact\":{:.4e},\"min_row_sum\":{:.4e},\"max_abs_score\":{:.4},\"bound_proved\":{:.4},\"bound_tight\":{:.4},\"custodians\":[{}]}}",
            r.online_ms, r.err_maxfree, r.err_exact, r.min_sum, r.max_abs_s, r.bound_proved, r.bound_tight, r.custodians.join(",")
        ));
    }
    let mut suite = Vec::new();
    let mut all_ok = true;
    if args.iter().any(|a| a == "--suite") {
        // The suite runs at the first (small) T, where the rsqrt admits row sums down to 2^-(18 - lw): use that floor, so
        // the synthetic data's row sums never stop a run at the client's precondition before the deviation fires.
        let mut sd = shape(*ts.first().unwrap());
        sd.sum_min_log2 = sd.sum_min_log2.max(18u32.saturating_sub(sd.lw()));
        let fired = |r: &Run| r.custodians.iter().any(|c| c.contains("\"tamper_fired\":true"));
        for (class, who, what) in CLASSES {
            let strong = run(&sd, threads, Some((class, who)), None);
            // the abort must come from the Freivalds check (its zero test feeds the flush of a dec_check_* stage)
            let strong_by_check = matches!(&strong, Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian") && e.contains("stage dec_check_"));
            // Without the Freivalds check and the gates' range checks the deviation must go through with a visibly
            // wrong output. Without the Freivalds check alone, a wrong forwarded copy still meets a uniform share in a
            // cross term, so its score error is uniform and the exp gate's range check usually aborts: recorded.
            let weak = run(&sd, threads, Some((class, who)), Some("freivalds,range"));
            let (weak_ok, weak_fired, weak_err) = match &weak {
                Ok(w) => (true, fired(w), w.err_maxfree),
                Err(e) => {
                    println!("  {class} weakened run: {e}");
                    (false, false, f64::NAN)
                }
            };
            let only_freivalds = match run(&sd, threads, Some((class, who)), Some("freivalds")) {
                Ok(w) => format!("accepted (output error {:.3e})", w.err_maxfree),
                Err(e) if e.starts_with("CUSTODIAN_ABORT") && e.contains("MAC check with custodian") => "rejected by a gate check".to_string(),
                Err(e) => format!("failed otherwise: {}", e.chars().take(120).collect::<String>()),
            };
            // the weakened run must accept an output that is visibly wrong
            let ok = strong_by_check && weak_ok && weak_fired && weak_err > 1e-2;
            all_ok &= ok;
            println!(
                "{class} (custodian {who}): real checker {}; without the Freivalds and range checks {} with output error {weak_err:.3e} -> {}; without the Freivalds check only: {only_freivalds}",
                if strong_by_check { "rejects at a Freivalds check".to_string() } else { format!("{:?}", strong.as_ref().err()) },
                if weak_ok { "accepts" } else { "rejects" },
                if ok { "ok" } else { "FAIL" }
            );
            suite.push(format!(
                "{{\"class\":\"{class}\",\"custodian\":{who},\"deviation\":\"{what}\",\"real_checker_rejects_by_check\":{strong_by_check},\"weakened\":\"freivalds,range\",\"weakened_accepts\":{weak_ok},\"without_freivalds_only\":{only_freivalds:?},\"weakened_fired\":{weak_fired},\"weakened_output_error\":{weak_err:.4e},\"ok\":{ok}}}"
            ));
        }
    }
    if args.iter().any(|a| a == "--suite") {
        let mut sd = shape(*ts.first().unwrap());
        sd.sum_min_log2 = sd.sum_min_log2.max(18u32.saturating_sub(sd.lw()));
        let (line, js, ok) = final_gate_class(threads, |who, weaken| run(&sd, threads, Some(("final_bit_dealer", who)), weaken).map(|r| (r.custodians, r.err_maxfree)));
        println!("{line}");
        suite.push(js);
        all_ok &= ok;
    }
    if let Some(path) = arg(args, "--json") {
        let json = format!(
            "{{\n\"benchmark\":\"dark_attention_3proc\",\n\"computation\":\"one decode step of softmax attention for G query heads sharing one KV head, T cached keys, head dimension D, RoPE on the first 64 dimensions; max-free exp (public shift c = the logit bound unless --shift), 2048-bucket quadratic spline, rsqrt normalizer\",\n\
\"protocol\":\"3 custodian OS processes over UnixStream, at most one actively malicious, abort; KV cache as authenticated additive shares plus 2-of-3 replicated copies; scores and values by local cross terms and one auth3 per output; one Freivalds check against the authenticated cache after each product\",\n\
\"threads_per_custodian\":{threads},\n\"notes\":[\"decode_* counts the decode step only (stages dec_*); prefill (cache authentication and replication) is excluded\",\"bytes include 8-byte frame headers\",\"single machine, Unix sockets: add rounds x RTT for a network\"],\n\
\"runs\":[\n{}\n],\n\"suite\":[\n{}\n]\n}}\n",
            rows.join(",\n"),
            suite.join(",\n")
        );
        std::fs::write(&path, json).map_err(|e| e.to_string())?;
        println!("wrote {path}");
    }
    if all_ok { Ok(()) } else { Err("attention suite: a deviation class was not rejected by the real checker or not accepted without it".into()) }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let res = if args.iter().any(|a| a == "--custodian") { custodian_main(&args) } else { bench_main(&args) };
    if let Err(e) = res {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}
