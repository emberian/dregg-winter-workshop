//! Pair-seeded two-plane spline ([`Party::spline_v2`], [`Party::spline_to_v2`]): the spline of the two-plane
//! 3-custodian path, with its input opening, masks and key bound to the pair masks of `trunc_rns`
//! (`notes/rns-truncation.md` section 6, option 2; proofs in `lean/Hfhss/RnsSpline.lean`).
//!
//! ## Opening
//! The input `[x]` (two planes, `|v| < 2^vb`, `v / 2^in_frac`) is opened exactly as [`Party::trunc_rns`] opens it: each
//! pair `{i, j}` expands from its seed (label `"rns/mask"`, this call's index) a word `w` of `K = 119` uniform bits; with
//! the shift `s = in_frac - tick_frac` to the table's tick, `s >= 1` gives the mask `r = w - 2^(s-1)` and quotient
//! `q = floor(w / 2^s)` (`pair_mask`), and `s = 0` gives `r = q = w`. The dealer `d`'s evaluators open
//! `xhat = x + r_01 + r_12 + r_20` in both planes (MAC-checked, `d` hands its shares over padded) and lift it by CRT
//! (wrap-free, `xhat_wrap_free`). `cpub = floor((xhat + 2^(s-1)) / 2^s)` (`s = 0`: `cpub = xhat`) is public to them, and
//! `cpub = t + Q`, `Q = q_01 + q_12 + q_20`, with `t = floor((v + rho_01 + rho_12 + rho_20 + 2^(s-1)) / 2^s)` the
//! truncation of the input (`|2^s t - v| < 2^(s+1)`, `trunc_error_bound`), or `t = v` exactly for `s = 0`.
//! `tr = t - x_min_ticks` is the table input; the dealer never sees the opening.
//!
//! ## Masks of the key
//! With `R = k_bits + F` the table's ring, the evaluators take `hat = (cpub - x_min_ticks - q_ab) mod 2^R
//! = (tr + A + B) mod 2^R`, where `A = q_da mod 2^R` and `B = q_db mod 2^R` are known to `d` (both) and to `a`
//! (resp. `b`) alone. `q` is uniform on `[0, 2^(K - s))` and `K - s >= R`, so `A` and `B` are uniform and each evaluator
//! misses one of them. Writing `A = A_top 2^F + A_low` (and `B` alike), the dealer's mask is `r = A + B mod 2^R`
//! with low part `r_low = S mod 2^F` and carry `c = floor(S / 2^F)`, `S = A_low + B_low < 2^(F+1)`, and bucket
//! `r_top = (A_top + B_top + c) mod K`. It deals a two-plane vector-payload key ([`dark_nonlin::vdpf2`]) for the point
//! `alpha = -r_top mod K` with payload `(1, r_low, r_low^2)` and MAC half `(Delta_a + Delta_b) (1, r_low, r_low^2)` in
//! each plane, and the evaluators read `p_(hat_top - r_top)(hl - r_low)` exactly as `spline_x` does. For `tr = b 2^F + o`
//! in the window `[0, 2^R - 2^F)` the output is `p_b(o)` when `o + r_low < 2^F` and `p_(b+1)(o - 2^F)` otherwise
//! (`rns_spline_eval_point`); the borrow is a function of the pair masks only, which no custodian chooses.
//!
//! ## Binding the carry exactly (design point 1)
//! `A_top`, `A_low`, `B_top`, `B_low` are pair-known, so they are authenticated for free ([`Party::pair_value`]: a pair
//! member that uses another value leaves a MAC error it cannot cancel). The carry is not pair-known; a wrong `c` with
//! a consistent key and payload would read two buckets away. So the dealer deals the `F + 1` bits of `S` in both
//! planes (authenticated, pair-held by `a`, `b`) and the checks are
//! - `b_i^2 = b_i` per bit and plane, and
//! - `sum_(i <= F) 2^i b_i = A_low + B_low` per plane (zero test against the pair values).
//!
//! In each plane the bits are then integers in `{0, 1}` and the sum is an integer below `2^(F+1) < p61, m61`, so the
//! zero test is an integer equation: the plane's bits are the binary representation of `S`, which is unique. Both
//! planes therefore hold the same bits, `c` is the exact carry and `r_low = sum_(i < F) 2^i b_i` the exact low part
//! (`carry_bits_exact`, `carry_planes_agree`). A plane-mixed carry (`0` mod `p61`, `1` mod `m61`) is a bit in each plane
//! but not the representation of `S` in one of them, and the zero test of that plane rejects it.
//!
//! ## Point check (quadratic, with a hint bit)
//! `r' = A_top + B_top + c` lies in `[0, 2K)`. The dealer also deals one hint bit `c2` (honestly `[r' >= K]`) and the
//! check is `(I + r_top)(I + r_top - K) = 0` per plane with `r_top = r' - K c2`, `I = sum_i i u_i` of the key's unit
//! vector. For any `c2` in `{0, 1}` (even plane-mixed), `I + r_top` is an integer in `[-K, 3K)` and the product is below
//! `12 K^2 < 2^28` in size, so the field equation is the integer one and forces `I = -r' mod K` (`point_check_hint`);
//! `c2` needs no binding beyond the bit check. The alternative is the cubic
//! `(I + r')(I + r' - K)(I + r' - 2K) = 0` (`point_check_cubic`), built here as [`PointCheck::Cubic`] through
//! [`Party::poly_check2`], whose power tuples are sacrificed. An unsacrificed degree-3 tuple would not do: a corrupt
//! tuple dealer's error in `alpha^2`, `alpha^3` reaches the residual as `3 e delta_2 + delta_3`, a function of
//! `e = (I + r') - alpha`, i.e. of the masks `A`, `B` that hide the input (selective failure). Every square below is a
//! degree-2 evaluation, whose residual error is the constant `delta_2`.
//!
//! ## The checks
//! As `spline_x` (vgates module doc, checks 1, 3, 4, 5), run in each plane with that plane's challenges from the
//! evaluator pair's seed: the MAC-half check, the one-hot sketch, the support and unit tests, the point check above,
//! the payload check `gamma_1 (C_1 - r_low) + s^2 (C_2 - r_low^2) = 0` with `r_low` from the bits, and the two carry
//! checks. All of them are batched over the call:
//! - the MAC-half check opens one value per plane, `sum_i gamma'_i X_i + rho`, with coins `gamma'` from the evaluator
//!   pair's seed (the key dealer, who chose the MAC halves, never sees them);
//! - every zero test is one combination `Z = sum_k gamma_k w_k`, checked by one single-element zero test
//!   ([`Party::batch_zero2`]). The squares the `w_k` contain come from masks `alpha` dealt by `b = d + 2`, not the key
//!   dealer: the evaluators open `e = x - alpha` per squared value (MAC-checked) and `b`, who knows the coins, deals the
//!   one combined term `sum_j omega_j alpha_j^2`. The key dealer receives the coin seed only in the round its last
//!   contribution (its half of `e`) is sent, so a nonzero `w` survives with probability `1 / p` per plane; a corrupt
//!   `b` can only shift `Z` by a constant (its key dealer is honest), an abort that depends on nothing. A degree-2
//!   square is what makes that constant: no `alpha^2` error reaches `Z` through `e`.
//! The zero test's dealer hands its MAC share over padded ([`Party::zero_test2`]; the unpadded hand-over of
//! `Party::zero_test` gives an evaluator its missing key part, test `spline_zero_test_hands_evaluator_its_missing_mac_key_part`).
//! A one-tick table (`F = 0`) reads offset `0` only: its key carries the payload `(1)`, there are no carry bits (`S = 0`),
//! and the support and payload tests vanish.
//!
//! Every abort is data-independent (design point 3): the checked values are functions of the dealer's key and dealt
//! values, the pair values (functions of the pair seeds), the tuples and the challenges; the key's linear forms do not
//! depend on `hat`. An evaluator's deviation in an opening is caught by its plane's MAC check whatever the values are.
//!
//! ## Window (design point 2)
//! Precondition as `spline_x`: `tr in [0, 2^R - 2^F)` (the inputs `sup_error` covers). Outside it the output is still a
//! table evaluation of `tr mod 2^R` (bucket `K` wraps to `0`), with no abort. Two things improve on `spline_x`: the
//! borrow into the next bucket is `[o + r_low >= 2^F]` for a pair-seeded `r_low` that no custodian can choose (a corrupt
//! `spline_x` dealer forces it with `r_low = 2^F - 1`), and `hat` is computed from the exact integer `cpub`, so there
//! is no one-tick field-wrap error. With `s > 0` the table input `t` is within two units of `v / 2^s`; with `s = 0` it is
//! `v`, and a one-tick table (`F = 0`) is read exactly at `tr`.
//!
//! ## Privacy (design point 4)
//! The dealer receives no opening: its incoming messages are padded hand-overs and openings of uniformly masked values.
//! An evaluator sees `xhat` (one pair mask missing, `opening_stat_dist`), from which `cpub` and `hat` are computed with
//! its own seeds; its key share (computationally hiding, fixed-key AES as in `aes_ggm`); and openings of values masked
//! by fresh uniform field elements it does not hold (`X + rho`, `e = x - alpha`, the padded hand-overs). So its view
//! has the statistical distance of `xhat`'s, `< 2^(vb + 1 - K)` (`evaluator_view_l1`), and [`Party::rns_stat_dist`]
//! accumulates it per element as `trunc_rns` does. Nothing reveals `A + B` beyond `cpub`.

use super::rnsgates::{check_layout, Au2, Au2Ext, Fld, FP, FQ};
use crate::net::RoundFrames;
use super::*;
use dark_nonlin::field61::{fp61_dot_lazy, fp61_dot_rot};
use dark_nonlin::rns_trunc::{crt_centered, m61_from_i128, m61_reduce128, output_public, p61_inv_mod_m61, pair_mask, RnsTruncParams, MASK_BITS, M61, MODULUS};
use dark_nonlin::vdpf2::{vdpf2_eval_full_into, vdpf2_gen_split, Vdpf2Key, Vdpf2Scratch};

/// The three custodian pairs, in the order their masks are expanded.
const PAIRS: [(usize, usize); 3] = [(0, 1), (1, 2), (0, 2)];

fn pidx(i: usize, j: usize) -> usize {
    let (i, j) = (i.min(j), i.max(j));
    PAIRS.iter().position(|&p| p == (i, j)).unwrap()
}

/// How the point check binds the key's index to `-r' mod K`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PointCheck {
    /// `(I + r_top)(I + r_top - K) = 0`, `r_top = r' - K c2` with a dealt hint bit `c2` (the default).
    Hint,
    /// `(I + r')(I + r' - K)(I + r' - 2K) = 0` through [`Party::poly_check2`] (sacrificed degree-3 tuples).
    Cubic,
}

/// `sum a_i b_i mod m61`, reduced every 32 terms (each product `< 2^122`).
fn m61_dot_lazy(a: &[u64], b: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (ca, cb) in a.chunks(32).zip(b.chunks(32)) {
        let mut s = 0u128;
        for (&x, &y) in ca.iter().zip(cb) {
            s += (x as u128) * (y as u128);
        }
        acc = FQ::add(acc, m61_reduce128(s));
    }
    acc
}

fn dot<F: Fld>(a: &[u64], b: &[u64]) -> u64 {
    if F::TAG == "p" { fp61_dot_lazy(a, b) } else { m61_dot_lazy(a, b) }
}

/// `sum_i v_i tab[(i + rot) mod K]`.
fn dot_rot<F: Fld>(v: &[u64], tab: &[u64], rot: usize) -> u64 {
    if F::TAG == "p" {
        return fp61_dot_rot(v, tab, rot);
    }
    let k = tab.len();
    let rot = rot % k;
    let (head, tail) = tab.split_at(rot);
    let (lo, hi) = v.split_at(k - rot);
    FQ::add(m61_dot_lazy(lo, tail), m61_dot_lazy(hi, head))
}

fn sub2(x: &Au2, y: &Au2) -> Au2 {
    Au2 { p: Au { v: FP::vsub(&x.p.v, &y.p.v), m: FP::vsub(&x.p.m, &y.p.m) }, q: Au { v: FQ::vsub(&x.q.v, &y.q.v), m: FQ::vsub(&x.q.m, &y.q.m) } }
}

/// `x` times the per-plane scalars `(cp, cq)`.
fn scale2(x: &Au2, cp: u64, cq: u64) -> Au2 {
    let f = |v: &[u64], c: u64, q: bool| -> Vec<u64> { v.iter().map(|&t| if q { FQ::mul(c, t) } else { FP::mul(c, t) }).collect() };
    Au2 { p: Au { v: f(&x.p.v, cp, false), m: f(&x.p.m, cp, false) }, q: Au { v: f(&x.q.v, cq, true), m: f(&x.q.m, cq, true) } }
}

/// `x` times the integer `k` in both planes.
fn scale_int(x: &Au2, k: i128) -> Au2 {
    scale2(x, FP::from_i128(k), FQ::from_i128(k))
}

// Legacy inline square-opening sub-batch cap (used only on `Au2` or when inline `spline_checks_ext2`
// runs on small batches). The FLIOP path removes inline square openings and sizes batches dynamically
// against `MAX_FRAME` (~47,000+ gates/batch for `quad256`), so `17,408`-wide Bonsai MLP layers execute
// in ONE single wide vectorized batch instead of 5 sequential sub-batches.
const GATES_PER_BATCH: usize = 4096;

/// Dynamic frame-safe batch cap for the wide FLIOP spline path (`to_a` carries only VDPF2 correction
/// words + dealt bits, with zero inline square tuples/openings). Sized to `48 MiB < MAX_FRAME = 64 MiB`.
pub(super) fn max_gates_for_fliop_frame(kb_cw: usize, nbit: usize) -> usize {
    const SAFE_FRAME_BUDGET: usize = 48 << 20;
    let bytes_per_gate = kb_cw + 48 * nbit;
    (SAFE_FRAME_BUDGET / bytes_per_gate.max(1)).max(1)
}

fn spline_batches_sized<W>(
    spec: &SplineSpec,
    n: usize,
    batch_cap: usize,
    mut eval: impl FnMut(&SplineSpec, std::ops::Range<usize>) -> (W, W),
    concat: impl Fn(&[&W]) -> W,
) -> (W, W) {
    let mut values = Vec::new();
    let mut flags = Vec::new();
    for start in (0..n).step_by(batch_cap) {
        let r = start..(start + batch_cap).min(n);
        let spec = SplineSpec { tab_of: spec.tab_of.map(|tabs| &tabs[r.clone()]), ..*spec };
        let (value, flag) = eval(&spec, r);
        values.push(value);
        flags.push(flag);
    }
    (concat(&values.iter().collect::<Vec<_>>()), concat(&flags.iter().collect::<Vec<_>>()))
}

fn spline_batches<W>(
    spec: &SplineSpec, n: usize, eval: impl FnMut(&SplineSpec, std::ops::Range<usize>) -> (W, W),
    concat: impl Fn(&[&W]) -> W,
) -> (W, W) {
    spline_batches_sized(spec, n, GATES_PER_BATCH, eval, concat)
}

fn part2(x: &Au2, r: std::ops::Range<usize>) -> Au2 {
    Au2 { p: x.p.range(r.clone()), q: x.q.range(r) }
}

fn cat2(parts: &[&Au2]) -> Au2 {
    let mut o = Au2::default();
    for x in parts {
        o.p.extend(&x.p);
        o.q.extend(&x.q);
    }
    o
}

/// `sum_(i in lo..hi) 2^(i - lo) w[e nb + i]` per element `e`, in both planes.
fn bit_comb(w: &Au2, nb: usize, lo: usize, hi: usize) -> Au2 {
    let f = |v: &[u64], q: bool| -> Vec<u64> {
        v.chunks_exact(nb)
            .map(|ch| {
                ch[lo..hi].iter().enumerate().fold(0u64, |acc, (j, &b)| if q { FQ::add(acc, FQ::mul(1u64 << j, b)) } else { FP::add(acc, FP::mul(1u64 << j, b)) })
            })
            .collect()
    };
    Au2 { p: Au { v: f(&w.p.v, false), m: f(&w.p.m, false) }, q: Au { v: f(&w.q.v, true), m: f(&w.q.m, true) } }
}

/// One plane's evaluator challenges for the checks (from the evaluator pair's seed).
struct Chal {
    /// `chi^i`, `chi^(2i)` for `i < K`, `chi'^(j + 1)` for `j < l K`, `lambda_1`, `lambda_2`, `gamma_1`, `s`.
    pw: Vec<u64>,
    pw2: Vec<u64>,
    xp: Vec<u64>,
    lam: [u64; 3],
    g1: u64,
    s: u64,
}

impl Chal {
    /// Independent quadratic-extension weights for every bucket and MAC
    /// coordinate. Evaluate affine representatives at 0, 1 and -1. The
    /// quadratic identities hold in the extension if all three evaluations
    /// vanish, since interpolation determines every coefficient.
    fn extension_views<F: Fld>(st: &mut Stream, kb: usize, l: usize) -> [Self; 4] {
        let len = kb + l * kb + 4;
        let base = F::rands(st, len);
        let imag = F::rands(st, len);
        // An independent fourth evaluation also covers the degree-two root bound.
        let extra = F::rands(st, len);
        std::array::from_fn(|view| {
            let at = |i: usize| match view {
                0 => base[i],
                1 => F::add(base[i], imag[i]),
                2 => F::sub(base[i], imag[i]),
                _ => extra[i],
            };
            let pw: Vec<_> = (0..kb).map(at).collect();
            let pw2 = pw.iter().map(|&x| F::mul(x, x)).collect();
            let end = kb + l * kb;
            Self { pw, pw2, xp: (kb..end).map(at).collect(), lam: [0, at(end), at(end+1)], g1: at(end+2), s: at(end+3) }
        })
    }

}

/// One plane of an evaluator's key output for one element: `(value part, MAC share)` of the output `y`, the check
/// forms `X`, `A_0`, `B_0`, `C_0`, `I`, `A_lambda`, `C_lambda`, `C_1`, `C_2`, the guard-bucket forms
/// `u_0[0]`, `g_wrap = [hat_top < r_top]`, `g_guard = [b' in {0, K+1..2K-1}]`, and the optional low-bucket indicator
/// `g_flag = [b' in 1..=flag_cut]` (exact `{0, 1}` in both planes, sharing the identical `b_eff` with `y`). `full` is
/// the plane's `EvalFull` over the doubled domain `K_dpf = 2 K`, component-major over `2 l` components (value half,
/// then MAC half); `coef[j]` is the plane's padded table column `j` of length `K_dpf` (valid buckets at `1..=K`,
/// zeros at guard slots).
#[allow(clippy::too_many_arguments)]
fn key_forms<F: Fld>(full: &[u64], kb_dpf: usize, kb: usize, l: usize, coef: &[Vec<u64>], top: usize, hl: u64, ch: &Chal, kd: u64, flag_cut: usize) -> [(u64, u64); 14] {
    let hp: Vec<u64> = (0..l).map(|e| F::pow(hl, e)).collect();
    let idx: Vec<u64> = (0..kb_dpf as u64).collect();
    let mut out = [(0u64, 0u64); 14];
    for half in 0..2 {
        let comp = |m: usize| &full[(half * l + m) * kb_dpf..(half * l + m + 1) * kb_dpf];
        let mut y = 0u64;
        for m in 0..l {
            for j in m..l {
                let cf = F::mul(F::from_i128(binom_i(j, m)), hp[j - m]);
                let cf = if m % 2 == 1 { F::sub(0, cf) } else { cf };
                y = F::add(y, F::mul(cf, dot_rot::<F>(comp(m), &coef[j], top)));
            }
        }
        let mut x = 0u64;
        for m in 0..l {
            x = F::add(x, dot::<F>(comp(m), &ch.xp[m * kb_dpf..(m + 1) * kb_dpf]));
        }
        let u0 = comp(0);
        let sum = |v: &[u64]| v.iter().fold(0u64, |s, &e| F::add(s, e));
        let (mut al, mut cl) = (0u64, 0u64);
        let mut cm = [0u64; 3];
        for m in 1..l {
            cm[m] = sum(comp(m));
            al = F::add(al, F::mul(ch.lam[m], dot::<F>(comp(m), &ch.pw)));
            cl = F::add(cl, F::mul(ch.lam[m], cm[m]));
        }
        let u0_zero = u0[0];
        // `r_top = (K_dpf - i) mod K_dpf > top` iff `1 <= i < K_dpf - top`.
        let wrap_end = kb_dpf - top;
        let g_wrap = if wrap_end > 1 { sum(&u0[1..wrap_end]) } else { 0 };
        // Guard slots `b' in {0, K+1..2K-1}`, where `b' = (top + i) mod K_dpf` iff `i = (b' + K_dpf - top) mod K_dpf`.
        let mut g_guard = u0[(kb_dpf - top) % kb_dpf];
        for bp in kb + 1..kb_dpf {
            g_guard = F::add(g_guard, u0[(bp + kb_dpf - top) % kb_dpf]);
        }
        let mut g_flag = 0u64;
        for bp in 1..=flag_cut {
            g_flag = F::add(g_flag, u0[(bp + kb_dpf - top) % kb_dpf]);
        }
        let vals = [y, x, dot::<F>(u0, &ch.pw), dot::<F>(u0, &ch.pw2), sum(u0), dot::<F>(u0, &idx), al, cl, cm[1], cm[2], u0_zero, g_wrap, g_guard, g_flag];
        for k in 0..14 {
            if half == 0 {
                out[k].0 = vals[k];
            } else {
                out[k].1 = vals[k];
            }
        }
    }
    // MAC share of each linear form: its MAC-half part plus `Delta_d` times its value part.
    for o in out.iter_mut() {
        o.1 = F::add(o.1, F::mul(kd, o.0));
    }
    out
}

fn binom_i(n: usize, k: usize) -> i128 {
    (0..k).fold(1i128, |acc, i| acc * (n - i) as i128 / (i as i128 + 1))
}

/// The dealer's view of one element: the key's point and payload base, and the dealt bits (`F + 1` bits of `S`, then
/// the hint bit `c2` under [`PointCheck::Hint`]), per plane.
struct DealtElem {
    alpha: usize,
    alpha_q: usize,
    rlow_p: i128,
    rlow_q: i128,
    bits_p: Vec<i128>,
    bits_q: Vec<i128>,
}

/// The honest decomposition of `A + B` for one element (`fb = F`, `kb = K`).
/// Payload length of the key for table `t`: `(1, r_low, .., r_low^d)`, or `(1)` alone for a one-tick table (`F = 0`),
/// where the offset is always `0` and only the constant column is read.
pub(super) fn payload_len(t: &VecSplineTable) -> usize {
    if t.frac_bits == 0 { 1 } else { t.payload_len() }
}

/// Dealt bits per element: the `F + 1` bits of `S` (none for `F = 0`, where `S = 0`), then the hint `c2`.
#[cfg(test)]
fn dealt_bits(fb: usize) -> usize {
    if fb == 0 { 1 } else { fb + 2 }
}

/// Squared values per element in the batched check: the bits, `A_0`, `C_lambda +- A_0` (payload length above 1),
/// and `s r_low` (degree 2). The point check `I + r_top = K_dpf (1 - u_0[0])` is linear, saving one square per element.
#[cfg(test)]
fn squared_per_elem(t: &VecSplineTable) -> usize {
    let l = payload_len(t);
    dealt_bits(t.frac_bits) + 1 + if l > 1 { 2 } else { 0 } + (l == 3) as usize
}

/// Exact bytes (all custodians, flush digests excluded) of one [`Party::spline_v2`] call on `n` elements of table `t`,
/// itemized: the two evaluators' key correction words (doubled domain `k_bits + 1` with guard buckets); the dealt bits
/// (per element) and the MAC-half mask `rho` (per call); the input opening; the batched MAC-half opening (per call);
/// the square tuples' MAC corrections (per squared value) and the combined `alpha^2` term (per call); the squares'
/// openings (6 words for a dealt bit, whose share at the square dealer the key dealer computes, 10 for the others) with
/// the coin seed riding in that round (per call); the single-element zero test's hand-over (per call).
#[cfg(test)]
pub(super) fn gate_bytes(t: &VecSplineTable, n: usize) -> Vec<(&'static str, u64)> {
    let l = payload_len(t);
    let n = n as u64;
    let nbit = dealt_bits(t.frac_bits) as u64;
    let nsq = squared_per_elem(t) as u64;
    let views = 4;
    let batches = 2 * views;
    vec![
        ("keys", 2 * (Vdpf2Key::key_bytes(t.k_bits + 1, spline_leaf_bits(), 2 * l, 2 * l) as u64 - 16) * n),
        ("dealt", 8 * 4 * nbit * n + views * 8 * 4),
        ("opening", 80 * n),
        ("mac_half", views * 8 * 4),
        ("sq_tuples", batches * (8 * 2 * nsq * n + 8 * 4)),
        ("sq_openings", batches * (8 * (6 * nbit + 10 * (nsq - nbit)) * n + 8 * 4)),
        ("zero_test", batches * 8 * 2),
    ]
}

fn decompose(a: u64, b: u64, fb: usize, kb: usize, hint: bool) -> DealtElem {
    let h = 1u64 << fb;
    let s = (a & (h - 1)) + (b & (h - 1));
    let c = s >> fb;
    let rlow = s & (h - 1);
    let rp = (a >> fb) + (b >> fb) + c;
    let c2 = (rp >= kb as u64) as u64;
    let rtop = rp - kb as u64 * c2;
    let alpha = (kb - rtop as usize) % kb;
    let mut bits: Vec<i128> = if fb == 0 { Vec::new() } else { (0..=fb).map(|i| ((s >> i) & 1) as i128).collect() };
    if hint {
        bits.push(c2 as i128);
    }
    DealtElem { alpha, alpha_q: alpha, rlow_p: rlow as i128, rlow_q: rlow as i128, bits_p: bits.clone(), bits_q: bits }
}

#[cfg(test)]
thread_local! {
    /// Test only: every batch coin is `1` (a fixed combination), for the deviations aimed at the batching.
    pub(super) static FIXED_COINS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// Test only: keys with eight slots per leaf (the `aes_ggm` layout), for the deviations that need slots in a leaf.
    pub(super) static LEAF8: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// Slots per key leaf, as `log2`: one slot (`0`). A leaf correction costs `8 S (4 l)` bytes and a tree level `16`, so
/// with the spline's `4 l`-word payload one slot per leaf is the smallest key (eight slots cost `64 (4 l) - 48` more
/// bytes per evaluator: `1,248` per gate at `l = 3`). With one slot the two planes' points cannot differ inside one key.
fn spline_leaf_bits() -> usize {
    #[cfg(test)]
    if LEAF8.with(|f| f.get()) {
        return 3;
    }
    0
}

/// `n` coins per plane from a stream (uniform `Fp61`, uniform `m61`).
fn coins(st: &mut Stream, n: usize) -> (Vec<u64>, Vec<u64>) {
    let (gp, gq) = (FP::rands(st, n), FQ::rands(st, n));
    #[cfg(test)]
    if FIXED_COINS.with(|f| f.get()) {
        return (vec![1; n], vec![1; n]);
    }
    (gp, gq)
}

/// `sum_i g_i x_i` per plane, as a one-element wire.
fn comb2(x: &Au2, gp: &[u64], gq: &[u64]) -> Au2 {
    let f = |v: &[u64], g: &[u64], q: bool| -> Vec<u64> { vec![if q { m61_dot_lazy(v, g) } else { fp61_dot_lazy(v, g) }] };
    Au2 { p: Au { v: f(&x.p.v, gp, false), m: f(&x.p.m, gp, false) }, q: Au { v: f(&x.q.v, gq, true), m: f(&x.q.m, gq, true) } }
}

/// The values a batched zero test combines: `w_k = lin_k + sum_(j : tgt_j = k) coef_j sq_j^2`, every `w_k` of an
/// honest run zero ([`Party::batch_zero2`]).
#[derive(Default)]
pub(super) struct Batch {
    pub lin: Au2,
    pub sq: Au2,
    pub tgt: Vec<usize>,
    pub coef: Vec<i64>,
    /// The suite's `rs_batch_open`: a known squared value equal to `1` (a dealt bit), where the lead's half moves by
    /// `-2` without moving `Z`.
    pub open_tamper: Option<usize>,
}

impl Batch {
    /// Append the linear parts of a block of checks; returns the index of its first check.
    pub fn term(&mut self, lin: &Au2) -> usize {
        let base = self.lin.len();
        self.lin = cat2(&[&self.lin, lin]);
        base
    }
    /// Add `coef x_i^2` to check `base + i` for every element `i` of `x`.
    pub fn square(&mut self, x: &Au2, base: usize, coef: i64) {
        self.tgt.extend((0..x.len()).map(|i| base + i));
        self.coef.extend(std::iter::repeat_n(coef, x.len()));
        self.sq = cat2(&[&self.sq, x]);
    }
}

/// The coin seed of a batch as two words below `p61` (so they pass the reduced-word checks of the opening round).
fn coin_words(st: &mut Stream) -> [u64; 2] {
    [st.fp(), st.fp()]
}

/// A batch's square coefficients `omega_j = gamma_tgt(j) coef_j` in one plane.
fn batch_omega(bt: &BatchExt, g: &[u64], q: bool) -> Vec<u64> {
    bt.tgt.iter().zip(&bt.coef).map(|(&k, &cf)| if q { FQ::mul(g[k], FQ::from_i128(cf as i128)) } else { FP::mul(g[k], FP::from_i128(cf as i128)) }).collect()
}

/// The batch coins `gamma` (per plane) from the coin seed's words.
fn batch_coins(w: &[u64], call: u64, n: usize) -> (Vec<u64>, Vec<u64>) {
    let mut seed = [0u8; 32];
    seed[..8].copy_from_slice(&w[0].to_le_bytes());
    seed[8..16].copy_from_slice(&w[1].to_le_bytes());
    coins(&mut Stream::new(&seed, "rs2/bgamma", call), n)
}

impl Party {
    /// Two-plane counterpart of `spline_v`: same `SplineSpec` meaning (input `v / 2^in_frac`, `|v| < 2^val_bits`), same
    /// output scale (the table's `Q_out`), output in both planes, pair-held by the call dealer's evaluators.
    pub fn spline_v2(&mut self, spec: &SplineSpec, x: &Au2) -> Au2 {
        self.spline_rns_with_flag(spec, x, PointCheck::Hint, 0).0
    }

    /// [`Party::spline_v2`] that also returns the authenticated exact `{0, 1}` bucket indicator
    /// `flag = [b_eff < flag_cut]` computed from the identical `Vdpf2` key evaluation (`0` extra keys or rounds).
    pub fn spline_v2_with_flag(&mut self, spec: &SplineSpec, x: &Au2, flag_cut: usize) -> (Au2, Au2) {
        self.spline_rns_with_flag(spec, x, PointCheck::Hint, flag_cut)
    }

    /// Two-plane counterpart of `spline_to_v` (spline, then `trunc_rns` of its output to `2^out_frac`,
    /// `|f| < 2^out_int_bits`): within two output units (`trunc_error_bound`).
    pub fn spline_to_v2(&mut self, spec: &SplineSpec, x: &Au2, out_frac: u32, out_int_bits: u32) -> Au2 {
        let y = self.spline_v2(spec, x);
        let ob = spec.tables[0].out_bits;
        assert!(out_frac <= ob, "spline_to_v2: out_frac {out_frac} above the table's {ob}");
        if out_frac == ob {
            return y;
        }
        self.trunc_rns(&y, ob + out_int_bits, ob - out_frac, None)
    }

    /// The pair-seeded spline with the chosen point check (module doc).
    pub fn spline_rns(&mut self, spec: &SplineSpec, x: &Au2, pc: PointCheck) -> Au2 {
        self.spline_rns_with_flag(spec, x, pc, 0).0
    }

    /// [`Party::spline_rns`] with optional exact `{0, 1}` low-bucket indicator `flag = [b_eff < flag_cut]`.
    pub fn spline_rns_with_flag(&mut self, spec: &SplineSpec, x: &Au2, pc: PointCheck, flag_cut: usize) -> (Au2, Au2) {
        if x.len() > GATES_PER_BATCH {
            return spline_batches(spec, x.len(), |batch, range| {
                self.spline_rns_with_flag(batch, &part2(x, range), pc, flag_cut)
            }, cat2);
        }
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let s = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let vb = spec.val_bits;
        let (fb, kbits, kb, rb) = (t0.frac_bits, t0.k_bits, t0.buckets(), t0.ring_bits());
        // Doubled DPF domain (`K_dpf = 2 K`, `R_dpf = R + 1`) with `tr' = tr + 2^F`: valid buckets occupy `1..=K`,
        // while `{0, K+1..2K-1}` are spare guard buckets. Together with the exact integer quotient check `w = g_wrap`,
        // any out-of-window input aborts instead of wrapping silently across the ring (0 extra rounds).
        let (kbits_dpf, kb_dpf, rb_dpf) = (kbits + 1, 2 * kb, rb + 1);
        // A one-tick table (`F = 0`) reads offset `0` only, so its key carries the payload `(1)` (the degree-0 key).
        let l = payload_len(t0);
        assert!(fb == 0 || (2..=3).contains(&l), "spline_v2: degree 1 or 2 tables only (payload check by one square)");
        // The bit sum and `A_low + B_low` are below `2^(F + 1)`, so the carry zero test cannot wrap either plane.
        assert!(fb + 2 <= 58, "spline_v2: frac bits {fb}");
        assert!(vb <= 58 && (1u128 << vb) + 3 * (1u128 << MASK_BITS) <= MODULUS / 2, "spline_v2: value bits {vb}");
        // `q mod 2^R_dpf` is uniform only if `q` has at least `R_dpf` uniform bits.
        assert!(MASK_BITS >= s + rb_dpf as u32 + 1, "spline_v2: shift {s} leaves fewer than R_dpf = {rb_dpf} mask bits");
        let prm = (s >= 1).then(|| RnsTruncParams::deployed(vb, s));
        let hint = pc == PointCheck::Hint;
        let nbit = if fb == 0 { 0 } else { fb + 1 } + hint as usize;
        let n = x.len();
        let tab = |i: usize| -> usize { spec.tab_of.map(|v| v[i] as usize).unwrap_or(0) };
        self.spline_gates += n as u64;
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let rmask = (1u64 << rb_dpf) - 1;

        // Pair masks (as `trunc_rns`), and the opening's mask sum as pair values.
        let mut qv: [Vec<i128>; 3] = [vec![0; n], vec![0; n], vec![0; n]];
        let mut rsum = Au2::zeros(n);
        for (pi, &(i, j)) in PAIRS.iter().enumerate() {
            if me == i || me == j {
                let peer = if me == i { j } else { i };
                let mut st = Stream::new(&self.pair[peer], "rns/mask", c);
                let mut rs = Vec::with_capacity(n);
                for k in 0..n {
                    let w = st.u128();
                    let (r, q) = match &prm {
                        Some(p) => {
                            let m = pair_mask(w, p);
                            (m.r, m.q)
                        }
                        None => {
                            let w = (w & ((1u128 << MASK_BITS) - 1)) as i128;
                            (w, w)
                        }
                    };
                    rs.push(r);
                    qv[pi][k] = q;
                }
                rsum = rsum.add(&self.pair_value(i, j, &rs));
            } else {
                rsum = rsum.add(&self.pair_value(i, j, &vec![0; n]));
            }
        }
        let xhat = x.add(&rsum);

        // `A = q_da mod 2^R_dpf` (known to `d`, `a`), `B = q_db mod 2^R_dpf` (known to `d`, `b`); high quotients
        // `q_da >> R_dpf`, `q_db >> R_dpf` are pair-known too and feed the exact out-of-window check `w = g_wrap`.
        let mut av: Vec<u64> = qv[pidx(d, a)].iter().map(|&q| (q as u64) & rmask).collect();
        let bv: Vec<u64> = qv[pidx(d, b)].iter().map(|&q| (q as u64) & rmask).collect();
        let qda_hi: Vec<i128> = qv[pidx(d, a)].iter().map(|&q| q >> rb_dpf).collect();
        let qdb_hi: Vec<i128> = qv[pidx(d, b)].iter().map(|&q| q >> rb_dpf).collect();
        if me == d && n > 0 && self.fire("rs_dealer_q") {
            // The dealer uses `A + 2^F` (one bucket) for the pair `{d, a}`, in its key and in its pair-value shares.
            av[0] = (av[0] + (1u64 << fb)) & rmask;
        }
        let ints = |v: &[u64], f: &dyn Fn(u64) -> u64| -> Vec<i128> { v.iter().map(|&w| f(w) as i128).collect() };
        let lowf = |w: u64| w & ((1u64 << fb) - 1);
        let topf = |w: u64| w >> fb;
        let pv_top = self.pair_value(d, a, &ints(&av, &topf)).add(&self.pair_value(d, b, &ints(&bv, &topf)));
        let pv_low = self.pair_value(d, a, &ints(&av, &lowf)).add(&self.pair_value(d, b, &ints(&bv, &lowf)));
        let pv_qhi = self.pair_value(d, a, &qda_hi).add(&self.pair_value(d, b, &qdb_hi));

        let lbits = spline_leaf_bits();
        let kb_cw = Vdpf2Key::key_bytes(kbits_dpf, lbits, 2 * l, 2 * l) - 16;
        const CH: usize = 256;
        let chunks = n.div_ceil(CH);
        // Padded plane-`p` and plane-`q` table columns of length `K_dpf = 2 K`: valid buckets at `1..=K`, guard slots 0.
        let pad_col = |col: &[u64], q: bool| -> Vec<u64> {
            let mut v = vec![0u64; kb_dpf];
            for (j, &cval) in col.iter().enumerate() {
                v[j + 1] = if q { m61_from_i128(fp_signed(cval)) } else { cval };
            }
            v
        };
        let coef_p: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| t.c.iter().map(|col| pad_col(col, false)).collect()).collect();
        let coef_q: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| t.c.iter().map(|col| pad_col(col, true)).collect()).collect();
        // The bits per element, then one MAC-half mask `rho` per plane for the whole call.
        const VIEWS: usize = 4;
        let nd = n * nbit + VIEWS;

        let zero_chal = || Chal { pw: vec![], pw2: vec![], xp: vec![], lam: [0; 3], g1: 0, s: 0 };
        let (dealt, views, zhi_wire) = if me == d {
            let mut el: Vec<DealtElem> = (0..n).map(|i| decompose(av[i], bv[i], fb, kb_dpf, hint)).collect();
            self.dealer_deviations(&mut el, &av, &bv, fb, kb_dpf);
            // `tamper_onehot` is the driver's built-in malicious-dealer test (`--mode a` runs it on four tokens): the
            // first key of this custodian's first dealt spline call has support on two points.
            // On one-slot keys a blend of two slots of a leaf does not exist; `rs_blend` (the driver's two-plane
            // malicious-dealer test) is then the two-point key, its one-slot counterpart.
            let blend_as_two = lbits == 0 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            let live_two = (self.tamper.as_deref() == Some("rs_two_point") && !self.tamper_fired) || blend_as_two || self.tamper_onehot;
            if blend_as_two {
                self.fire("rs_blend");
            } else if live_two && !self.tamper_onehot {
                self.fire("rs_two_point");
            }
            self.tamper_onehot = false;
            let live_blend = lbits == 3 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            if live_blend {
                self.fire("rs_blend");
            }
            let live_blend_valid_mac = lbits == 3 && self.tamper.as_deref() == Some("fliop_onehot_valid_mac") && !self.tamper_fired;
            if live_blend_valid_mac {
                self.fire("fliop_onehot_valid_mac");
            }
            let live_mac = self.tamper.as_deref() == Some("rs_mac") && !self.tamper_fired;
            if live_mac {
                self.fire("rs_mac");
            }
            let (pa, pb) = (self.pair[a], self.pair[b]);
            let kdp = FP::add(self.dk[a], self.dk[b]);
            let kdq = FQ::add(self.dk_q[a], self.dk_q[b]);
            let g = &self.ggm;
            let el_ref = &el;
            let per: Vec<Vec<u8>> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "rs2/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "rs2/b", (c << 20) | ch as u64);
                let mut cws = Vec::new();
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let e = &el_ref[i];
                    let pay = |rl: i128, kd: u64, q: bool| -> Vec<u64> {
                        let base: Vec<i128> = (0..l).map(|m| rl.pow(m as u32)).collect();
                        let mut v: Vec<u64> = base.iter().map(|&t| if q { FQ::from_i128(t) } else { FP::from_i128(t) }).collect();
                        let mac: Vec<u64> = v.iter().map(|&t| if q { FQ::mul(kd, t) } else { FP::mul(kd, t) }).collect();
                        v.extend(mac);
                        v
                    };
                    let mut bp = pay(e.rlow_p, kdp, false);
                    let bq = pay(e.rlow_q, kdq, true);
                    if live_mac && i == 0 {
                        // The MAC half only (plane `p`): the value half is honest.
                        bp[l] = FP::add(bp[l], 1);
                    }
                    let (mut ka, _kb) = vdpf2_gen_split(g, kbits_dpf, lbits, e.alpha, e.alpha_q, &bp, &bq, seed_a, seed_b);
                    if live_two && i == 0 {
                        // Flip the last level's control-bit correction on the side away from `alpha`: `alpha`'s sibling
                        // leaf then also takes the leaf correction, a key with support on two points.
                        let lvl = kbits_dpf - lbits - 1;
                        let side = 1 - ((e.alpha >> lbits) & 1);
                        ka.t_cw_packed ^= 1u64 << (2 * lvl + side);
                    }
                    if live_blend && i == 0 {
                        // `e_alpha + delta e_j - delta e_(j+1)` on plane `p`'s value component 0 (`j = alpha mod 8`); the
                        // vector still sums to one, and the MAC half is left as it was.
                        let (j0, j1) = (e.alpha % 8, (e.alpha + 1) % 8);
                        ka.leaf_cw_p[j0 * 2 * l] = FP::add(ka.leaf_cw_p[j0 * 2 * l], 0x1234_5678);
                        ka.leaf_cw_p[j1 * 2 * l] = FP::sub(ka.leaf_cw_p[j1 * 2 * l], 0x1234_5678);
                    }
                    cws.extend_from_slice(&ka.cw_bytes());
                }
                cws
            });
            let cws: Vec<u8> = per.concat();
            // Dealt values per plane: the bits, then the MAC-half check's mask `rho` (own randomness).
            let mut off = Vec::with_capacity(4 * nd);
            for q in [false, true] {
                let mut own = self.os(if q { "rs2/rho/q" } else { "rs2/rho/p" }, c);
                let mut vals: Vec<u64> = Vec::with_capacity(nd);
                for e in &el {
                    let bits = if q { &e.bits_q } else { &e.bits_p };
                    vals.extend(bits.iter().map(|&t| if q { FQ::from_i128(t) } else { FP::from_i128(t) }));
                }
                if q {
                    vals.extend(FQ::rands(&mut own, VIEWS));
                    self.deal2_dealer::<FQ>(b, a, c, &vals, &mut off);
                } else {
                    vals.extend(FP::rands(&mut own, VIEWS));
                    self.deal2_dealer::<FP>(b, a, c, &vals, &mut off);
                }
            }
            self.dealt_elements.fetch_add((2 * nd) as u64, std::sync::atomic::Ordering::Relaxed);
            let mut to_a = cws.clone();
            to_a.extend(enc_u64(&off));
            self.net.exchange(vec![(a, to_a), (b, cws)], &[], Traffic::Offline);
            self.open2(d, &xhat);
            // The challenges are zero at `d`, whose shares of every challenged form are zero.
            let views = std::array::from_fn::<_, VIEWS, _>(|_| (vec![Au2::zeros(n); 14], zero_chal(), zero_chal()));
            (Au2::zeros(nd), views, Au2::zeros(n))
        } else {
            let lead = me == a;
            let other = if lead { b } else { a };
            let msg = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert!(msg.len() >= n * kb_cw, "malformed spline keys: {} bytes", msg.len());
            let (cws, rest) = msg.split_at(n * kb_cw);
            let words = if !lead {
                assert!(rest.is_empty(), "malformed spline keys: {} bytes", msg.len());
                Vec::new()
            } else {
                let w = wire_value(dec_words(rest));
                check_layout(&w, &[(2 * nd, P61), (2 * nd, M61)], "spline dealt values");
                w
            };
            let mut pos = 0;
            let dp = self.deal2_eval::<FP>(d, c, nd, &words, &mut pos);
            let dq = self.deal2_eval::<FQ>(d, c, nd, &words, &mut pos);
            assert_eq!(pos, words.len());
            let dealt = Au2 { p: dp, q: dq };
            let (zp, mzp, zq, mzq) = self.open2(d, &xhat);
            self.record(d, &zp, &mzp);
            self.record_q(d, &zq, &mzq);
            let pinv = p61_inv_mod_m61();
            let qab = &qv[pidx(a, b)];
            let shift_one_bucket = 1i128 << fb;
            let mod_dpf = 1i128 << rb_dpf;
            let mut hats = Vec::with_capacity(n);
            let mut zhis = Vec::with_capacity(n);
            for i in 0..n {
                let xh = crt_centered(zp[i], zq[i], pinv);
                let cpub = if s >= 1 { output_public(xh, s) } else { xh };
                let z_prime = cpub - xmin_ticks as i128 + shift_one_bucket - qab[i];
                zhis.push(z_prime.div_euclid(mod_dpf));
                hats.push(z_prime.rem_euclid(mod_dpf) as u64);
            }
            if lead && n > 0 && self.fire("rs_eval_q") {
                // A pair member of `{a, b}` shifts by `q_ab + 2^F`: its own share is read one bucket off.
                hats[0] = (hats[0] + rmask + 1 - (1u64 << fb)) & rmask;
            }
            let zhi_wire = self.add_pair_public(d, &Au2::zeros(n), &zhis);
            let mut chs = Stream::new(&self.pair[other], "rs2/chal", c);
            let (chp, chq) = (Chal::extension_views::<FP>(&mut chs, kb_dpf, l), Chal::extension_views::<FQ>(&mut chs, kb_dpf, l));
            let party_bit = if lead { 0u8 } else { 1u8 };
            let roots: Vec<[u8; 16]> = {
                let pd = self.pair[d];
                let lbl = if lead { "rs2/a" } else { "rs2/b" };
                let per: Vec<Vec<[u8; 16]>> = par_map(chunks, |chn| {
                    let mut st = Stream::new(&pd, lbl, (c << 20) | chn as u64);
                    (chn * CH..((chn + 1) * CH).min(n)).map(|_| st.seed16()).collect()
                });
                per.concat()
            };
            let (kdp, kdq) = (self.dk[d], self.dk_q[d]);
            let g = &self.ggm;
            let res: Vec<Vec<[[[(u64, u64); 14]; 2]; VIEWS]>> = par_map(chunks, |chn| {
                let mut scr = Vdpf2Scratch::new();
                let (mut fp_, mut fq_) = (vec![0u64; kb_dpf * 2 * l], vec![0u64; kb_dpf * 2 * l]);
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let ti = tab(i);
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = Vdpf2Key::from_cw_bytes(kbits_dpf, lbits, 2 * l, 2 * l, party_bit, root, &cws[i * kb_cw..(i + 1) * kb_cw]).expect("malformed spline key");
                        vdpf2_eval_full_into(g, &key, &mut fp_, &mut fq_, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fb) as usize;
                        let hl = hat & ((1u64 << fb) - 1);
                        std::array::from_fn(|trial| [
                            key_forms::<FP>(&fp_, kb_dpf, kb, l, &coef_p[ti], top, hl, &chp[trial], kdp, flag_cut),
                            key_forms::<FQ>(&fq_, kb_dpf, kb, l, &coef_q[ti], top, hl, &chq[trial], kdq, flag_cut),
                        ])
                    })
                    .collect()
            });
            let res: Vec<_> = res.into_iter().flatten().collect();
            let mut challenges = chp.into_iter().zip(chq);
            let views = std::array::from_fn(|trial| {
                let forms = (0..14).map(|k| Au2 {
                    p: Au { v: res.iter().map(|r| r[trial][0][k].0).collect(), m: res.iter().map(|r| r[trial][0][k].1).collect() },
                    q: Au { v: res.iter().map(|r| r[trial][1][k].0).collect(), m: res.iter().map(|r| r[trial][1][k].1).collect() },
                }).collect();
                let (cp, cq) = challenges.next().unwrap();
                (forms, cp, cq)
            });
            (dealt, views, zhi_wire)
        };
        let y = views[0].0[0].clone();
        let flag = views[0].0[13].clone();
        let bits = part2(&dealt, 0..n * nbit);

        let tested = self.checks.bind;

        for (trial, (forms, chp, chq)) in views.into_iter().enumerate() {
            let sc = &forms[1..13];
            let offset = n * nbit + trial;
            let rho = part2(&dealt, offset..offset+1);
            let (gxp, gxq) = if me == d {
                (vec![0; n], vec![0; n])
            } else {
                let other = if me == a { b } else { a };
                let mut st = Stream::new(&self.pair[other], ["rs2/xcoin/0", "rs2/xcoin/1", "rs2/xcoin/2", "rs2/xcoin/3"][trial], c);
                coins(&mut st, n)
            };
            let bk = self.checks.mac;
            self.checks.mac = bk && tested;
            self.open_pair2(d, &comb2(&sc[0], &gxp, &gxq).add(&rho));
            self.checks.mac = bk;

            let (sbits, rlow, cbit) = if fb == 0 {
                (Au2::zeros(n), Au2::zeros(n), Au2::zeros(n))
            } else {
                (bit_comb(&bits, nbit, 0, fb + 1), bit_comb(&bits, nbit, 0, fb), bit_comb(&bits, nbit, fb, fb + 1))
            };
            let (a0, b0, c0, ii, al, cl, c1, c2) = (&sc[1], &sc[2], &sc[3], &sc[4], &sc[5], &sc[6], &sc[7], &sc[8]);
            let (u0_zero, g_wrap, g_guard) = (&sc[9], &sc[10], &sc[11]);
            let rprime = pv_top.add(&cbit);
            let c2bit = if hint { bit_comb(&bits, nbit, nbit - 1, nbit) } else { Au2::zeros(n) };
            let ir = if hint { ii.add(&sub2(&rprime, &scale_int(&c2bit, kb_dpf as i128))) } else { ii.add(&rprime) };

            if !hint {
                self.poly_check2(&ir, &[0, kb_dpf as i64, 2 * kb_dpf as i64], (d + 2) % 3, "rs_point_tuple", tested);
            }

            let mut bt = Batch::default();
            if self.checks.bits && nbit > 0 {
                let base = bt.term(&scale_int(&bits, -1));
                bt.square(&bits, base, 1);
                self.bit_checked += n as u64;
            }
            if tested {
                let base = bt.term(&scale_int(b0, -1));
                bt.square(a0, base, 1);
                if l > 1 {
                    let base = bt.term(&scale_int(al, 4));
                    bt.square(&cl.add(a0), base, -1);
                    bt.square(&sub2(cl, a0), base, 1);
                }
                bt.term(&self.add_const2(c0, -1));
                if hint {
                    bt.term(&self.add_const2(&ir.add(&scale_int(u0_zero, kb_dpf as i128)), -(kb_dpf as i128)));
                }
                if l > 1 {
                    let mut t5 = scale2(&sub2(c1, &rlow), chp.g1, chq.g1);
                    if l == 3 {
                        let s2 = (FP::mul(chp.s, chp.s), FQ::mul(chq.s, chq.s));
                        t5 = t5.add(&scale2(c2, s2.0, s2.1));
                    }
                    let base = bt.term(&t5);
                    if l == 3 {
                        bt.square(&scale2(&rlow, chp.s, chq.s), base, -1);
                    }
                }
                if fb > 0 {
                    bt.term(&sub2(&sbits, &pv_low));
                }
                if self.checks.range {
                    bt.term(g_guard);
                    if hint {
                        let w_wire = sub2(&sub2(&zhi_wire, &pv_qhi), &c2bit);
                        bt.term(&sub2(&w_wire, g_wrap));
                    }
                }
            }
            if bt.lin.len() > 0 {
                let known = if self.checks.bits { n * nbit } else { 0 };
                let kv = (me == d && known > 0).then(|| (FP::rands(&mut self.ps(b, "rs2/deal/p", c), known), FQ::rands(&mut self.ps(b, "rs2/deal/q", c), known)));
                if me == d && known > 0 && self.tamper.as_deref() == Some("rs_batch_open") {
                    bt.open_tamper = (0..n).flat_map(|i| decompose(av[i], bv[i], fb, kb_dpf, hint).bits_p.into_iter().enumerate().map(move |(k, v)| (i * nbit + k, v))).find(|&(_, v)| v == 1).map(|(j, _)| j);
                }
                // A linear combination of base values by an extension vector has
                // two base coordinates. Check both with fresh square masks.
                self.batch_zero2(&bt, (d + 2) % 3, known, kv.clone());
                self.batch_zero2(&bt, (d + 2) % 3, known, kv);
            }
        }
        self.spline_bound += n as u64;
        // Union bound over this run's openings, as `trunc_rns` (`opening_stat_dist`).
        self.rns_stat_dist += n as f64 * 2f64.powi(vb as i32 + 1 - MASK_BITS as i32);
        (y, flag)
    }

    /// Exponent-seeded two-plane `rsqrt(w)` on `w in [w_min, w_max_pow2)` at `2^fw` (`|w| < 2^w_val_bits`, output at
    /// `2^fy` with `y < 2^y_int_bits`): multi-scale `spline_v2_with_flag` cascade (1 stage for ratio `<= 2^10`, 2 stages
    /// for up to `2^21`, 3 stages for up to `2^31`, zero extra DPF keys or boundary desync) followed by exactly 2
    /// Newton-Raphson steps `y <- y (3 - w y^2) / 2` reaching `< 2^-24` relative error across the whole dynamic range.
    #[allow(clippy::too_many_arguments)]
    pub fn rsqrt_exp_zm(
        &mut self,
        w: &ring::Aw<ring::Zm>,
        w_max_pow2: f64,
        w_min: f64,
        fw: u32,
        w_val_bits: u32,
        fy: u32,
        y_int_bits: u32,
        fwn: u32,
    ) -> ring::Aw<ring::Zm> {
        use super::ring::{Arith, Aw, Ring, Zm};
        let n = w.len();
        assert!(w_max_pow2 > 0.0 && w_min > 0.0 && w_min < w_max_pow2);
        let out_bits = 46u32.min(56u32.saturating_sub(y_int_bits));
        assert!(out_bits >= fy && out_bits >= 20, "rsqrt_exp_zm: out_bits={out_bits}, fy={fy}, y_int={y_int_bits}");

        let mut seed_acc = Au2::zeros(n);
        let mut cur_w = w.clone();
        let mut cur_fw = fw;
        let mut cur_width = w_max_pow2;
        let mut cur_vb = w_val_bits;
        let mut is_first = true;
        const KBITS: usize = 12;
        const K: usize = 1 << KBITS; // 4096
        const B_CUT: usize = 7; // valid buckets 0..7 cover [-4h, 3h); next stage width = 4h = cur_width / 1024

        loop {
            let h = cur_width / K as f64;
            let h_neg_log2 = (-h.log2()).round() as i32;
            // Ensure at least 8 fraction bits (up to 10) for smooth quadratic interpolation without exceeding cur_fw.
            if cur_fw as i32 - h_neg_log2 < 8 {
                let lift = (h_neg_log2 + 8 - cur_fw as i32) as u32;
                let sf = Zm::from_i128(1i128 << lift);
                cur_w = Aw {
                    v: cur_w.v.iter().map(|&v| Zm::mul(v, sf)).collect(),
                    m: cur_w.m.iter().map(|&m| Zm::mul(m, sf)).collect(),
                };
                cur_fw += lift;
                cur_vb += lift;
            }
            let frac_bits = ((cur_fw as i32 - h_neg_log2).min(10).min((out_bits as usize / 2) as i32)) as usize;
            let is_last = if is_first { w_min >= 4.0 * h } else { w_min >= 2.01 * h };
            if is_last {
                let x_min = if is_first { -4.0 * h } else { -2.0 * h };
                let floor_mul = if is_first { 2.0 } else { 1.0 };
                let mut tab = VecSplineTable::from_fn(KBITS, frac_bits, 2, out_bits, x_min, cur_width, move |x| 1.0 / x.max(floor_mul * h).sqrt());
                if !is_first {
                    // Zero buckets 0..=3 so w1 = 0 (with up to +-2 ticks of trunc_rns error) evaluates to exact 0.
                    for j in 0..=2 {
                        for b in 0..=3 {
                            tab.c[j][b] = 0;
                        }
                    }
                }
                let tables = [tab];
                let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: cur_fw, val_bits: cur_vb.min(58) };
                let seed_k = self.spline_v2(&spec, &cur_w.to_au2());
                seed_acc = seed_acc.add(&seed_k);
                break;
            } else {
                let x_min = -4.0 * h;
                let mut tab = VecSplineTable::from_fn(KBITS, frac_bits, 2, out_bits, x_min, cur_width, move |x| 1.0 / x.max(1.5 * h).sqrt());
                for j in 0..=2 {
                    for b in 0..B_CUT {
                        tab.c[j][b] = 0;
                    }
                }
                let tables = [tab];
                let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: cur_fw, val_bits: cur_vb.min(58) };
                let (seed_k, is_lo) = self.spline_v2_with_flag(&spec, &cur_w.to_au2(), B_CUT);
                seed_acc = seed_acc.add(&seed_k);
                let is_lo_w: Aw<Zm> = (&is_lo).into();
                cur_w = self.mul_r(&is_lo_w, &cur_w);
                cur_width = 4.0 * h;
                cur_vb = ((cur_fw as i32) + (cur_width.log2().ceil() as i32) + 1).clamp(2, 58) as u32;
                is_first = false;
            }
        }

        let mut y: Aw<Zm> = if out_bits == fy {
            (&seed_acc).into()
        } else {
            (&self.trunc_rns(&seed_acc, out_bits + y_int_bits, out_bits - fy, None)).into()
        };

        // 2 Newton steps: y <- y (3 - w y^2) / 2. With |e0| <= 1.1%, 2 steps reach < 2^-24 relative error.
        let wn = if fw > fwn {
            Zm::trunc(self, w, w_val_bits, fw - fwn, None)
        } else if fw < fwn {
            let sf = Zm::from_i128(1i128 << (fwn - fw));
            Aw { v: w.v.iter().map(|&v| Zm::mul(v, sf)).collect(), m: w.m.iter().map(|&m| Zm::mul(m, sf)).collect() }
        } else {
            w.clone()
        };
        let fs = 56u32.saturating_sub(fwn).min(56u32.saturating_sub(fy + y_int_bits)).min(2 * fy);
        for _ in 0..2 {
            let sq = self.square_r(&y);
            let sq = if 2 * fy > fs { Zm::trunc(self, &sq, 2 * fy + 2 * y_int_bits + 1, 2 * fy - fs, None) } else { sq };
            let pr = self.mul_r(&wn, &sq);
            let pr = Zm::trunc(self, &pr, fwn + fs + 2, fwn, None);
            let t = self.add_const_r(&pr.neg(), Zm::from_i128(3i128 << fs));
            let yt = self.mul_r(&y, &t);
            y = Zm::trunc(self, &yt, fy + fs + y_int_bits + 2, fs + 1, None);
        }
        y
    }

    /// The suite's dealer deviations on the honest decompositions (each fires once, on the first eligible element),
    /// every one with a key, payload and MAC half consistent with what it deals.
    fn dealer_deviations(&mut self, el: &mut [DealtElem], av: &[u64], bv: &[u64], fb: usize, kb: usize) {
        let live = |p: &Party, cls: &str| p.tamper.as_deref() == Some(cls) && !p.tamper_fired;
        if el.is_empty() {
            return;
        }
        if live(self, "rs_point") {
            // The point one bucket off; payload and MAC half honest.
            self.fire("rs_point");
            el[0].alpha = (el[0].alpha + 1) % kb;
            el[0].alpha_q = el[0].alpha;
        }
        if live(self, "rs_payload") {
            // The payload `(1, r_low + 1, (r_low + 1)^2)` in both planes (consistent MAC half): one tick off.
            self.fire("rs_payload");
            el[0].rlow_p += 1;
            el[0].rlow_q += 1;
        }
        if live(self, "rs_payload_q") {
            // Plane-mixed payload: plane `q` reads `r_low + 1`, plane `p` the honest `r_low`.
            self.fire("rs_payload_q");
            el[0].rlow_q += 1;
        }
        let h = 1i128 << fb;
        if live(self, "rs_point_mid") {
            // The point one bucket off on the middle element of the call only.
            self.fire("rs_point_mid");
            let i = el.len() / 2;
            el[i].alpha = (el[i].alpha + 1) % kb;
            el[i].alpha_q = el[i].alpha;
        }
        let hh = 1u64 << fb;
        let sum = |i: usize| (av[i] & (hh - 1)) + (bv[i] & (hh - 1));
        if fb > 0 && live(self, "rs_cancel") {
            // Two errors that cancel in a fixed combination: element `i0` deals the bits of `S + 1`, element `i1` those of
            // `S - 1` (both still bits, carries unchanged), each with the payload that follows; only the carry checks see
            // them, as `+1` and `-1`.
            let i0 = (0..el.len()).find(|&i| (sum(i) & (hh - 1)) + 1 < hh);
            let i1 = (0..el.len()).find(|&i| Some(i) != i0 && sum(i) & (hh - 1) >= 1);
            if let (Some(i0), Some(i1)) = (i0, i1) {
                self.fire("rs_cancel");
                for (i, dlt) in [(i0, 1i128), (i1, -1)] {
                    let sv = sum(i) as i128 + dlt;
                    let hint = el[i].bits_p.len() > fb + 1;
                    let mut bits: Vec<i128> = (0..=fb).map(|k| (sv >> k) & 1).collect();
                    if hint {
                        bits.push(el[i].bits_p[fb + 1]);
                    }
                    el[i].bits_p = bits.clone();
                    el[i].bits_q = bits;
                    el[i].rlow_p += dlt;
                    el[i].rlow_q += dlt;
                }
            }
        }
        for (cls, planes) in [("rs_carry", (true, true)), ("rs_carry_q", (false, true))] {
            if fb == 0 || !live(self, cls) {
                continue;
            }
            // The wrong carry `c' = 1 - c` with the key and payload that follow it: point `-(T + c') mod K` and payload
            // powers of `r_low' = S - 2^F c'`. The dealt bits still sum to `S` with `b_F = c'`, so `b_0` absorbs
            // `r_low' - r_low = 2^F (c - c')` and is not a bit: only the bit check of the plane sees it. Plane-mixed
            // (`rs_carry_q`): plane `q` only, with its point in `alpha`'s leaf.
            let pick = (0..el.len()).find(|&i| {
                let s = (av[i] & (h as u64 - 1)) + (bv[i] & (h as u64 - 1));
                let c = (s >> fb) as i128;
                let rp = ((av[i] >> fb) + (bv[i] >> fb)) as i128 + (1 - c);
                let alpha_w = (kb as i128 - rp.rem_euclid(kb as i128)).rem_euclid(kb as i128) as usize;
                planes.0 || (alpha_w >> spline_leaf_bits() == el[i].alpha >> spline_leaf_bits() && alpha_w != el[i].alpha)
            });
            let Some(i) = pick else { continue };
            self.fire(cls);
            let s = ((av[i] & (h as u64 - 1)) + (bv[i] & (h as u64 - 1))) as i128;
            let c = s >> fb;
            let cw = 1 - c;
            let rp = ((av[i] >> fb) + (bv[i] >> fb)) as i128 + cw;
            let c2 = (rp >= kb as i128) as i128;
            let alpha_w = (kb as i128 - rp.rem_euclid(kb as i128)).rem_euclid(kb as i128) as usize;
            let rlw = s - h * cw;
            let mut bits = el[i].bits_p.clone();
            bits[fb] = cw;
            bits[0] += rlw - (s & (h - 1));
            if bits.len() > fb + 1 {
                bits[fb + 1] = c2;
            }
            if planes.0 {
                el[i].alpha = alpha_w;
                el[i].rlow_p = rlw;
                el[i].bits_p = bits.clone();
            }
            el[i].alpha_q = alpha_w;
            el[i].rlow_q = rlw;
            el[i].bits_q = bits;
        }
    }

    /// Dealer side of a two-plane dealing to its evaluators (one plane): the seeded evaluator `a`'s value shares and MAC
    /// bases come from `seed(d, a)`, the other (`b`) receives the value and MAC corrections (appended to `off`). The
    /// spline seeds `d + 2`, so the dealer can compute that evaluator's value shares (the batched check uses them).
    fn deal2_dealer<F: Fld>(&self, a: usize, b: usize, c: u64, vals: &[u64], off: &mut Vec<u64>) {
        let nd = vals.len();
        let sa = F::rands(&mut self.ps(a, &format!("rs2/deal/{}", F::TAG), c), nd);
        let mu = F::rands(&mut self.ps(a, &format!("rs2/dmac/{}", F::TAG), c), nd);
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        off.extend(F::vsub(vals, &sa));
        off.extend(vals.iter().zip(&mu).map(|(&v, &u)| F::sub(F::mul(kd, v), u)));
    }

    /// Evaluator side of [`Party::deal2_dealer`] with `d + 2` seeded: the authenticated dealt values (one plane),
    /// pair-held by `d`'s evaluators; `d + 1` reads its part of `msg` at `pos`.
    fn deal2_eval<F: Fld>(&self, d: usize, c: u64, nd: usize, msg: &[u64], pos: &mut usize) -> Au {
        let seeded = self.id == (d + 2) % 3;
        let (sh, base) = if seeded {
            (F::rands(&mut self.ps(d, &format!("rs2/deal/{}", F::TAG), c), nd), F::rands(&mut self.ps(d, &format!("rs2/dmac/{}", F::TAG), c), nd))
        } else {
            let v = msg[*pos..*pos + nd].to_vec();
            let m = msg[*pos + nd..*pos + 2 * nd].to_vec();
            *pos += 2 * nd;
            (v, m)
        };
        let kd = self.dkf::<F>(d);
        let m = base.iter().zip(&sh).map(|(&u, &v)| F::add(u, F::mul(kd, v))).collect();
        Au { v: sh, m }
    }

    /// Opening, in both planes, of `w` held 2-of-2 by `d`'s evaluators (`d` passes zeros and returns), MAC-checked.
    fn open_pair2(&mut self, d: usize, w: &Au2) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            return;
        }
        let n = w.len();
        let other = if me == a { b } else { a };
        let mut mine = w.p.v.clone();
        mine.extend_from_slice(&w.q.v);
        let th = wire_value(dec_words(&self.net.exchange(vec![(other, enc_u64(&mine))], &[other], Traffic::Online).pop().unwrap()));
        check_layout(&th, &[(n, P61), (n, M61)], "pair opening half");
        let op = FP::vadd(&w.p.v, &th[..n]);
        let oq = FQ::vadd(&w.q.v, &th[n..]);
        self.record(d, &op, &w.p.m);
        self.record_q(d, &oq, &w.q.m);
    }

    /// Batched zero test of `w_k = lin_k + sum_(tgt_j = k) coef_j sq_j^2` over a whole call, in both planes: the check
    /// is `Z = sum_k gamma_k w_k = 0` for coins `gamma` that the key dealer learns only when its contributions are fixed.
    ///
    /// `dealer` (`T`, the spline's `d + 2`) deals a random mask `alpha_j` per squared value (shares from the seeds,
    /// dealt MACs) and, since it knows the coins (they come from `seed(T, b')`, `b'` its second evaluator, the
    /// spline's `a`), the combined term `s = sum_j omega_j alpha_j^2`, `omega_j = gamma_(tgt_j) coef_j`, as one dealt
    /// value. The evaluators `a'` (the spline's key dealer `d`) and `b'` open `e = sq - alpha` (MAC-checked per
    /// element); `b'` sends `a'` the coin seed in that same round. With `sq_j = e_j + alpha_j`,
    /// `sum_j omega_j sq_j^2 = sum_j omega_j (e_j^2 + 2 e_j alpha_j) + s`, linear in the shares, so every custodian holds a
    /// share of `Z` and one single-element zero test ([`Party::zero_test2`]) closes the call.
    ///
    /// Soundness (`batch_coin_count`, `batch_square_identity` in `RnsSpline.lean`): a corrupt `a'` fixes everything it
    /// contributes (key, dealt values, its shares of `e`) before it sees `gamma` (its half of `e` is MAC-checked per
    /// element, so seeing the coin while sending it changes nothing), and a nonzero `w` then passes with probability
    /// `1 / p` per plane. A corrupt `T` only shifts `Z` by `s' - s` (or breaks a MAC), a constant: an abort that depends
    /// on nothing, and the key it would be hiding is the honest `d`'s. A corrupt `b'` knows `gamma` early but cannot move
    /// any `w_k` away from zero without a MAC error; a wrong coin seed to `a'` only makes the zero test fail.
    ///
    /// The first `known` squared values have a share at `T` that `a'` can compute (`kv`, its value shares there): for
    /// those `T` hands over only its MAC share and `a'` adds `T`'s value to its own half, so the opening costs 3 words
    /// per plane instead of 5.
    pub(super) fn batch_zero2(&mut self, bt: &Batch, dealer: usize, known: usize, kv: Option<(Vec<u64>, Vec<u64>)>) {
        let (m, nw) = (bt.sq.len(), bt.lin.len());
        if self.dealer_free {
            // Dealer-free batched zero test: compute `sq^2` with a PCG square (`0 dealt`), combine every check
            // `w_k = lin_k + sum_{tgt_j = k} coef_j sq_j^2` locally, draw fresh public batch coins after every share
            // is fixed, and close with one single-element `zero_test2`.
            let sq_aw: ring::Aw<ring::Zm> = (&bt.sq).into();
            let sq2 = self.square_r::<ring::Zm>(&sq_aw).to_au2();
            let mut w = bt.lin.clone();
            for (j, (&k, &cf)) in bt.tgt.iter().zip(&bt.coef).enumerate() {
                let (cp, cq) = (FP::from_i128(cf as i128), FQ::from_i128(cf as i128));
                w.p.v[k] = FP::add(w.p.v[k], FP::mul(cp, sq2.p.v[j]));
                w.p.m[k] = FP::add(w.p.m[k], FP::mul(cp, sq2.p.m[j]));
                w.q.v[k] = FQ::add(w.q.v[k], FQ::mul(cq, sq2.q.v[j]));
                w.q.m[k] = FQ::add(w.q.m[k], FQ::mul(cq, sq2.q.m[j]));
            }
            let com = self.coin_commit("rs2/df-batch");
            let cseed = self.coin_reveal(com, 2);
            let (gp, gq) = batch_coins(&cseed, self.call, nw);
            let z = comb2(&w, &gp, &gq);
            self.zero_test2(&z);
            return;
        }
        let (c, t, a1, b1) = self.begin(Some(dealer));
        let me = self.id;
        let omega = |g: &[u64], q: bool| -> Vec<u64> {
            bt.tgt.iter().zip(&bt.coef).map(|(&k, &cf)| if q { FQ::mul(g[k], FQ::from_i128(cf as i128)) } else { FP::mul(g[k], FP::from_i128(cf as i128)) }).collect()
        };
        // Z's linear part, `sum_k gamma_k lin_k`, from this custodian's shares.
        let lin_part = |g: (&[u64], &[u64])| -> Au2 { comb2(&bt.lin, g.0, g.1) };
        if me == t {
            let w = coin_words(&mut Stream::new(&self.pair[b1], "rs2/bcoin", c));
            let (gp, gq) = batch_coins(&w, c, nw);
            let mut off = Vec::with_capacity(2 * (m + 2));
            self.deal_batch_sq::<FP>(a1, b1, c, &omega(&gp, false), &mut off);
            self.deal_batch_sq::<FQ>(a1, b1, c, &omega(&gq, true), &mut off);
            self.dealt_elements.fetch_add((2 * (m + 1)) as u64, std::sync::atomic::Ordering::Relaxed);
            self.net.exchange(vec![(b1, enc_u64(&off))], &[], Traffic::Offline);
            self.batch_open_dealer(a1, b1, &bt.sq, known);
            let z = lin_part((&gp, &gq));
            self.zero_test2(&z);
            return;
        }
        let lead = me == a1;
        let msg = if lead {
            Vec::new()
        } else {
            let v = wire_value(dec_words(&self.net.exchange(Vec::new(), &[t], Traffic::Offline).pop().unwrap()));
            check_layout(&v, &[(m + 2, P61), (m + 2, M61)], "batched square tuples");
            v
        };
        let mut pos = 0;
        let (alp, malp, sp, msp) = self.recv_batch_sq::<FP>(t, c, m, &msg, &mut pos);
        let (alq, malq, sq_, msq) = self.recv_batch_sq::<FQ>(t, c, m, &msg, &mut pos);
        assert_eq!(pos, msg.len());
        let mine = if lead { [0, 0] } else { coin_words(&mut Stream::new(&self.pair[t], "rs2/bcoin", c)) };
        let xma = Au2 { p: Au { v: FP::vsub(&bt.sq.p.v, &alp), m: FP::vsub(&bt.sq.p.m, &malp) }, q: Au { v: FQ::vsub(&bt.sq.q.v, &alq), m: FQ::vsub(&bt.sq.q.m, &malq) } };
        let (ep, mep, eq, meq, ex) = self.batch_open(t, &xma, known, kv, &mine, bt.open_tamper);
        self.record(t, &ep, &mep);
        self.record_q(t, &eq, &meq);
        let w = if lead { [ex[0], ex[1]] } else { mine };
        let (gp, gq) = batch_coins(&w, c, nw);
        let mut z = lin_part((&gp, &gq));
        let (op, oq) = (omega(&gp, false), omega(&gq, true));
        let (vp, mp) = self.batch_sq_plane::<FP>(t, lead, &op, &ep, &alp, &malp, sp, msp);
        let (vq, mq) = self.batch_sq_plane::<FQ>(t, lead, &oq, &eq, &alq, &malq, sq_, msq);
        z.p.v[0] = FP::add(z.p.v[0], vp);
        z.p.m[0] = FP::add(z.p.m[0], mp);
        z.q.v[0] = FQ::add(z.q.v[0], vq);
        z.q.m[0] = FQ::add(z.q.m[0], mq);
        self.zero_test2(&z);
    }

    /// `T`'s side of [`Party::batch_open`]: for the squared values past `known`, its value share padded to each
    /// evaluator (as `open2`); for all, its MAC share to `a'` padded with `kappa` from `seed(T, b')`.
    fn batch_open_dealer(&mut self, a1: usize, b1: usize, x: &Au2, known: usize) {
        let m = x.len();
        let hc = self.next_hand();
        let mut to_a = Vec::with_capacity(2 * (2 * m - known));
        let mut to_b = Vec::with_capacity(2 * (m - known));
        for q in [false, true] {
            let tag = if q { "q" } else { "p" };
            let (xv, xm) = if q { (&x.q.v, &x.q.m) } else { (&x.p.v, &x.p.m) };
            let pad = |j: usize, lbl: &str| -> Vec<u64> {
                let mut st = Stream::new(&self.pair[j], &format!("rs2/bo/{lbl}/{tag}"), hc);
                if q { FQ::rands(&mut st, if lbl == "kappa" { m } else { m - known }) } else { FP::rands(&mut st, if lbl == "kappa" { m } else { m - known }) }
            };
            let (ka, kb, kappa) = (pad(a1, "k"), pad(b1, "k"), pad(b1, "kappa"));
            let sub = |a: &[u64], b: &[u64]| if q { FQ::vsub(a, b) } else { FP::vsub(a, b) };
            to_a.extend(sub(&xv[known..], &kb));
            to_a.extend(sub(xm, &kappa));
            to_b.extend(sub(&xv[known..], &ka));
        }
        self.net.exchange(vec![(a1, enc_u64(&to_a)), (b1, enc_u64(&to_b))], &[], Traffic::Online);
    }

    /// The evaluators' opening of `e = x - alpha` (`x` here already minus the mask) in both planes for
    /// [`Party::batch_zero2`], with `b'` sending `a'` the coin seed `extra` in the same round. Returns, per plane, the
    /// opened values and this side's MAC shares of them, then the other evaluator's extra words.
    #[allow(clippy::type_complexity)]
    fn batch_open(&mut self, t: usize, x: &Au2, known: usize, kv: Option<(Vec<u64>, Vec<u64>)>, extra: &[u64], open_tamper: Option<usize>) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let m = x.len();
        let (a1, b1) = ((t + 1) % 3, (t + 2) % 3);
        let lead = self.id == a1;
        let other = if lead { b1 } else { a1 };
        let hc = self.next_hand();
        let mut send = Vec::with_capacity(2 * m + 2);
        let mut own = [Vec::new(), Vec::new()];
        for (pi, q) in [false, true].into_iter().enumerate() {
            let tag = if q { "q" } else { "p" };
            let xv = if q { &x.q.v } else { &x.p.v };
            let mut v = xv.clone();
            if lead && known > 0 {
                let kvv = kv.as_ref().expect("the known shares at a'");
                let tv = if q { &kvv.1 } else { &kvv.0 };
                for j in 0..known {
                    v[j] = if q { FQ::add(v[j], tv[j]) } else { FP::add(v[j], tv[j]) };
                }
            }
            if let (true, false, Some(j)) = (lead, q, open_tamper) {
                if self.fire("rs_batch_open") {
                    // `e_j - 2` for `x_j = 1`: `omega_j (e^2 + 2 e alpha)` is unchanged (`(x - 2)^2 = x^2` at `x = 1`), so only
                    // the per-element MAC check of `e` can see it.
                    v[j] = FP::sub(v[j], 2);
                }
            }
            let mut st = Stream::new(&self.pair[t], &format!("rs2/bo/k/{tag}"), hc);
            let k = if q { FQ::rands(&mut st, m - known) } else { FP::rands(&mut st, m - known) };
            let mut sv = v[..known].to_vec();
            sv.extend((known..m).map(|j| if q { FQ::add(v[j], k[j - known]) } else { FP::add(v[j], k[j - known]) }));
            send.extend(sv);
            own[pi] = v;
        }
        send.extend_from_slice(extra);
        let from: Vec<usize> = vec![t, other];
        let r = self.net.exchange(vec![(other, enc_u64(&send))], &from, Traffic::Online);
        let (fd, th) = (wire_value(dec_words(&r[0])), wire_value(dec_words(&r[1])));
        check_layout(&th, &[(m, P61), (m, M61), (extra.len(), P61)], "batch opening half");
        let fdl = if lead { 2 * m - known } else { m - known };
        check_layout(&fd, &[(fdl, P61), (fdl, M61)], "batch opening hand-over");
        let mut out: Vec<Vec<u64>> = Vec::new();
        for (pi, q) in [false, true].into_iter().enumerate() {
            let tag = if q { "q" } else { "p" };
            let f = &fd[pi * fdl..(pi + 1) * fdl];
            let h = &th[pi * m..(pi + 1) * m];
            let add = |a: u64, b: u64| if q { FQ::add(a, b) } else { FP::add(a, b) };
            let e: Vec<u64> = (0..m).map(|j| { let s = add(own[pi][j], h[j]); if j < known { s } else { add(s, f[j - known]) } }).collect();
            let xm = if q { &x.q.m } else { &x.p.m };
            let me_ = if lead {
                xm.iter().zip(&f[m - known..]).map(|(&a, &b)| add(a, b)).collect::<Vec<u64>>()
            } else {
                let mut st = Stream::new(&self.pair[t], &format!("rs2/bo/kappa/{tag}"), hc);
                let kappa = if q { FQ::rands(&mut st, m) } else { FP::rands(&mut st, m) };
                xm.iter().zip(&kappa).map(|(&a, &b)| add(a, b)).collect()
            };
            out.push(e);
            out.push(me_);
        }
        let ex = th[2 * m..].to_vec();
        (out[0].clone(), out[1].clone(), out[2].clone(), out[3].clone(), ex)
    }

    /// Dealer side of one plane of [`Party::batch_zero2`]'s tuple: masks `alpha` (shares from `seed(T, a')` and
    /// `seed(T, b')`), their MAC corrections to `b'`, and the combined `s = sum_j omega_j alpha_j^2` (share of `a'` from
    /// `seed(T, a')`, value and MAC corrections to `b'`). `rs_sq_tuple`: `s + TAMPER_DELTA` (consistent MAC). Returns `s`.
    fn deal_batch_sq<F: Fld>(&mut self, a: usize, b: usize, c: u64, omega: &[u64], off: &mut Vec<u64>) -> u64 {
        let m = omega.len();
        let al_a = F::rands(&mut self.ps(a, &format!("rs2/bsq/a/{}", F::TAG), c), m);
        let al_b = F::rands(&mut self.ps(b, &format!("rs2/bsq/b/{}", F::TAG), c), m);
        let al = F::vadd(&al_a, &al_b);
        let mut s = omega.iter().zip(&al).fold(0u64, |acc, (&w, &x)| F::add(acc, F::mul(w, F::mul(x, x))));
        if F::TAG == "p" && self.fire("rs_sq_tuple") {
            s = F::add(s, TAMPER_DELTA);
        }
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        let mut mu = self.ps(a, &format!("rs2/bsq/mac/{}", F::TAG), c);
        let u = F::rands(&mut mu, m);
        off.extend(al.iter().zip(&u).map(|(&x, &w)| F::sub(F::mul(kd, x), w)));
        let (s_a, mu_s) = (F::rand(&mut mu), F::rand(&mut mu));
        off.push(F::sub(s, s_a));
        off.push(F::sub(F::mul(kd, s), mu_s));
        s
    }

    /// Evaluator side of [`Party::deal_batch_sq`]: shares and MAC shares of `alpha` and of `s`.
    #[allow(clippy::type_complexity)]
    fn recv_batch_sq<F: Fld>(&self, t: usize, c: u64, m: usize, msg: &[u64], pos: &mut usize) -> (Vec<u64>, Vec<u64>, u64, u64) {
        let lead = self.id == (t + 1) % 3;
        let al = F::rands(&mut self.ps(t, &format!("rs2/bsq/{}/{}", if lead { "a" } else { "b" }, F::TAG), c), m);
        let kd = self.dkf::<F>(t);
        let (base, s, base_s) = if lead {
            let mut mu = self.ps(t, &format!("rs2/bsq/mac/{}", F::TAG), c);
            let u = F::rands(&mut mu, m);
            let (s_a, mu_s) = (F::rand(&mut mu), F::rand(&mut mu));
            (u, s_a, mu_s)
        } else {
            let v = msg[*pos..*pos + m].to_vec();
            let (s_b, ms) = (msg[*pos + m], msg[*pos + m + 1]);
            *pos += m + 2;
            (v, s_b, ms)
        };
        let mal = base.iter().zip(&al).map(|(&u, &x)| F::add(u, F::mul(kd, x))).collect();
        (al, mal, s, F::add(base_s, F::mul(kd, s)))
    }

    /// One plane of an evaluator's share of `sum_j omega_j sq_j^2 = sum_j omega_j (e_j^2 + 2 e_j alpha_j) + s`:
    /// `(value share, MAC share)`.
    #[allow(clippy::too_many_arguments)]
    fn batch_sq_plane<F: Fld>(&self, t: usize, lead: bool, omega: &[u64], e: &[u64], al: &[u64], mal: &[u64], s: u64, ms: u64) -> (u64, u64) {
        let k = self.kpf::<F>(t);
        let (mut v, mut m) = (s, ms);
        for j in 0..e.len() {
            let ee = F::mul(e[j], e[j]);
            let te = F::mul(omega[j], F::add(e[j], e[j]));
            if lead {
                v = F::add(v, F::mul(omega[j], ee));
            }
            v = F::add(v, F::mul(te, al[j]));
            m = F::add(m, F::add(F::mul(F::mul(omega[j], k), ee), F::mul(te, mal[j])));
        }
        (v, m)
    }

    /// MAC-only zero test of a two-plane value under any sharing: the call's dealer hands its MAC shares to `a` padded
    /// with pads from `seed(d, b)`, which `b` adds to its own; the pair appends its MAC shares to the stream as an
    /// opening of `0`, per plane. `a` never sees the dealer's raw MAC share (which for a public constant term is
    /// `-Delta_a` times the constant).
    pub(super) fn zero_test2(&mut self, w: &Au2) {
        let (_c, d, a, b) = self.begin(None);
        let hc = self.next_hand();
        let me = self.id;
        let n = w.len();
        if me == d {
            let mut s = Stream::new(&self.pair[b], "rs2/zt", hc);
            #[allow(unused_mut)]
            let (mut kp, mut kq) = (FP::rands(&mut s, n), FQ::rands(&mut s, n));
            #[cfg(test)]
            if self.raw_handover {
                (kp, kq) = (vec![0; n], vec![0; n]);
            }
            let mut msg = FP::vsub(&w.p.m, &kp);
            msg.extend(FQ::vsub(&w.q.m, &kq));
            self.net.exchange(vec![(a, enc_u64(&msg))], &[], Traffic::Online);
            return;
        }
        let (mp, mq) = if me == a {
            let md = wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            check_layout(&md, &[(n, P61), (n, M61)], "zero-test hand-over");
            #[cfg(test)]
            self.zero_test_seen.push(md.clone());
            (FP::vadd(&w.p.m, &md[..n]), FQ::vadd(&w.q.m, &md[n..]))
        } else {
            let mut s = Stream::new(&self.pair[d], "rs2/zt", hc);
            #[allow(unused_mut)]
            let (mut kp, mut kq) = (FP::rands(&mut s, n), FQ::rands(&mut s, n));
            #[cfg(test)]
            if self.raw_handover {
                (kp, kq) = (vec![0; n], vec![0; n]);
            }
            (FP::vadd(&w.p.m, &kp), FQ::vadd(&w.q.m, &kq))
        };
        self.record_test_f::<FP>(d, &mp);
        self.record_test_f::<FQ>(d, &mq);
    }
}

// =====================================================================================================================
// Ext2(p61) x Ext2(m61) two-plane spline, batched zero test, and exponent-seeded rsqrt (>= 121.97-bit MAC security)
// =====================================================================================================================

fn sub2_ext(x: &Au2Ext, y: &Au2Ext) -> Au2Ext {
    Au2Ext {
        p: Au { v: FP::vsub(&x.p.v, &y.p.v), m: FP::vsub(&x.p.m, &y.p.m) },
        q: Au { v: FQ::vsub(&x.q.v, &y.q.v), m: FQ::vsub(&x.q.m, &y.q.m) },
        p_m1: FP::vsub(&x.p_m1, &y.p_m1),
        q_m1: FQ::vsub(&x.q_m1, &y.q_m1),
    }
}

fn scale2_ext(x: &Au2Ext, cp: u64, cq: u64) -> Au2Ext {
    let f = |v: &[u64], c: u64, q: bool| -> Vec<u64> { v.iter().map(|&t| if q { FQ::mul(c, t) } else { FP::mul(c, t) }).collect() };
    Au2Ext {
        p: Au { v: f(&x.p.v, cp, false), m: f(&x.p.m, cp, false) },
        q: Au { v: f(&x.q.v, cq, true), m: f(&x.q.m, cq, true) },
        p_m1: f(&x.p_m1, cp, false),
        q_m1: f(&x.q_m1, cq, true),
    }
}

fn scale_int_ext(x: &Au2Ext, k: i128) -> Au2Ext {
    scale2_ext(x, FP::from_i128(k), FQ::from_i128(k))
}

fn part2_ext(x: &Au2Ext, r: std::ops::Range<usize>) -> Au2Ext {
    Au2Ext { p: x.p.range(r.clone()), q: x.q.range(r.clone()), p_m1: x.p_m1[r.clone()].to_vec(), q_m1: x.q_m1[r].to_vec() }
}

fn cat2_ext(parts: &[&Au2Ext]) -> Au2Ext {
    let mut o = Au2Ext::default();
    for x in parts {
        o.p.extend(&x.p);
        o.q.extend(&x.q);
        o.p_m1.extend_from_slice(&x.p_m1);
        o.q_m1.extend_from_slice(&x.q_m1);
    }
    o
}

fn bit_comb_ext(w: &Au2Ext, nb: usize, lo: usize, hi: usize) -> Au2Ext {
    let f = |v: &[u64], q: bool| -> Vec<u64> {
        v.chunks_exact(nb)
            .map(|ch| {
                ch[lo..hi].iter().enumerate().fold(0u64, |acc, (j, &b)| if q { FQ::add(acc, FQ::mul(1u64 << j, b)) } else { FP::add(acc, FP::mul(1u64 << j, b)) })
            })
            .collect()
    };
    Au2Ext {
        p: Au { v: f(&w.p.v, false), m: f(&w.p.m, false) },
        q: Au { v: f(&w.q.v, true), m: f(&w.q.m, true) },
        p_m1: f(&w.p_m1, false),
        q_m1: f(&w.q_m1, true),
    }
}

fn comb2_ext(x: &Au2Ext, gp: &[u64], gq: &[u64]) -> Au2Ext {
    let f = |v: &[u64], g: &[u64], q: bool| -> Vec<u64> { vec![if q { m61_dot_lazy(v, g) } else { fp61_dot_lazy(v, g) }] };
    Au2Ext {
        p: Au { v: f(&x.p.v, gp, false), m: f(&x.p.m, gp, false) },
        q: Au { v: f(&x.q.v, gq, true), m: f(&x.q.m, gq, true) },
        p_m1: f(&x.p_m1, gp, false),
        q_m1: f(&x.q_m1, gq, true),
    }
}

#[derive(Default)]
struct BatchExt {
    lin: Au2Ext,
    sq: Au2Ext,
    tgt: Vec<usize>,
    coef: Vec<i64>,
    open_tamper: Option<usize>,
}

impl BatchExt {
    fn term(&mut self, lin: &Au2Ext) -> usize {
        let base = self.lin.len();
        self.lin = cat2_ext(&[&self.lin, lin]);
        base
    }
    fn square(&mut self, x: &Au2Ext, base: usize, coef: i64) {
        self.tgt.extend((0..x.len()).map(|i| base + i));
        self.coef.extend(std::iter::repeat_n(coef, x.len()));
        self.sq = cat2_ext(&[&self.sq, x]);
    }
}

/// One plane of an evaluator's `Ext2`-MAC key output: `(value, MAC0, MAC1)` for all 14 linear forms,
/// from `3 * l` DPF components (`l` values, `l` real-MAC bases, `l` imaginary-MAC bases).
#[allow(clippy::too_many_arguments)]
fn key_forms_ext2<F: Fld>(
    full: &[u64],
    kb_dpf: usize,
    kb: usize,
    l: usize,
    coef: &[Vec<u64>],
    top: usize,
    hl: u64,
    ch: &Chal,
    kd0: u64,
    kd1: u64,
    flag_cut: usize,
) -> [(u64, u64, u64); 14] {
    let hp: Vec<u64> = (0..l).map(|e| F::pow(hl, e)).collect();
    let idx: Vec<u64> = (0..kb_dpf as u64).collect();
    let mut out = [(0u64, 0u64, 0u64); 14];
    for half in 0..3 {
        let comp = |m: usize| &full[(half * l + m) * kb_dpf..(half * l + m + 1) * kb_dpf];
        let mut y = 0u64;
        for m in 0..l {
            for j in m..l {
                let cf = F::mul(F::from_i128(binom_i(j, m)), hp[j - m]);
                let cf = if m % 2 == 1 { F::sub(0, cf) } else { cf };
                y = F::add(y, F::mul(cf, dot_rot::<F>(comp(m), &coef[j], top)));
            }
        }
        let mut x = 0u64;
        for m in 0..l {
            x = F::add(x, dot::<F>(comp(m), &ch.xp[m * kb_dpf..(m + 1) * kb_dpf]));
        }
        let u0 = comp(0);
        let sum = |v: &[u64]| v.iter().fold(0u64, |s, &e| F::add(s, e));
        let (mut al, mut cl) = (0u64, 0u64);
        let mut cm = [0u64; 3];
        for m in 1..l {
            cm[m] = sum(comp(m));
            al = F::add(al, F::mul(ch.lam[m], dot::<F>(comp(m), &ch.pw)));
            cl = F::add(cl, F::mul(ch.lam[m], cm[m]));
        }
        let u0_zero = u0[0];
        let wrap_end = kb_dpf - top;
        let g_wrap = if wrap_end > 1 { sum(&u0[1..wrap_end]) } else { 0 };
        let mut g_guard = u0[(kb_dpf - top) % kb_dpf];
        for bp in kb + 1..kb_dpf {
            g_guard = F::add(g_guard, u0[(bp + kb_dpf - top) % kb_dpf]);
        }
        let mut g_flag = 0u64;
        for bp in 1..=flag_cut {
            g_flag = F::add(g_flag, u0[(bp + kb_dpf - top) % kb_dpf]);
        }
        let vals = [y, x, dot::<F>(u0, &ch.pw), dot::<F>(u0, &ch.pw2), sum(u0), dot::<F>(u0, &idx), al, cl, cm[1], cm[2], u0_zero, g_wrap, g_guard, g_flag];
        for k in 0..14 {
            match half {
                0 => out[k].0 = vals[k],
                1 => out[k].1 = vals[k],
                _ => out[k].2 = vals[k],
            }
        }
    }
    for o in out.iter_mut() {
        o.1 = F::add(o.1, F::mul(kd0, o.0));
        o.2 = F::add(o.2, F::mul(kd1, o.0));
    }
    out
}

impl Party {
    /// Two-plane `Ext2(p61) x Ext2(m61)` spline (`>= 121.97`-bit active security).
    pub fn spline_v2_ext2(&mut self, spec: &SplineSpec, x: &Au2Ext) -> Au2Ext {
        self.spline_rns_with_flag_ext2(spec, x, PointCheck::Hint, 0).0
    }

    /// [`Party::spline_v2_ext2`] with optional low-bucket indicator `flag = [b_eff < flag_cut]`.
    pub fn spline_v2_with_flag_ext2(&mut self, spec: &SplineSpec, x: &Au2Ext, flag_cut: usize) -> (Au2Ext, Au2Ext) {
        self.spline_rns_with_flag_ext2(spec, x, PointCheck::Hint, flag_cut)
    }

    /// Two-plane `Ext2` spline followed by `trunc_rns_ext2` to `2^out_frac`.
    pub fn spline_to_v2_ext2(&mut self, spec: &SplineSpec, x: &Au2Ext, out_frac: u32, out_int_bits: u32) -> Au2Ext {
        let y = self.spline_v2_ext2(spec, x);
        let ob = spec.tables[0].out_bits;
        assert!(out_frac <= ob, "spline_to_v2_ext2: out_frac {out_frac} above the table's {ob}");
        if out_frac == ob {
            return y;
        }
        self.trunc_rns_ext2(&y, ob + out_int_bits, ob - out_frac, None)
    }

    /// Two-plane `Ext2` spline with chosen [`PointCheck`].
    pub fn spline_rns_ext2(&mut self, spec: &SplineSpec, x: &Au2Ext, pc: PointCheck) -> Au2Ext {
        self.spline_rns_with_flag_ext2(spec, x, pc, 0).0
    }

    /// Core `Ext2(p61) x Ext2(m61)` pair-seeded spline with guard buckets and optional low-bucket indicator.
    ///
    /// - When [`Party::fliop`] is active (`begin_fliop_batch()`), executes uncapped wide batches (1 batch
    ///   for `17,408`-wide Bonsai MLP layers, 1 online round) and defers all quadratic bit/one-hot/carry/
    ///   support/payload checks into the token/layer-end [`fliop::FlIopBatchAccumulator`].
    /// - When `x.len() > GATES_PER_BATCH` with `PointCheck::Hint` and `!self.dealer_free`, automatically
    ///   uses uncapped wide batching + one-shot [`fliop::FlIopBatchAccumulator`] instead of splitting
    ///   into `4,096`-gate sequential sub-batches with inline square openings.
    pub fn spline_rns_with_flag_ext2(&mut self, spec: &SplineSpec, x: &Au2Ext, pc: PointCheck, flag_cut: usize) -> (Au2Ext, Au2Ext) {
        if let Some(mut acc) = self.fliop.take() {
            let out = self.spline_rns_with_flag_ext2_fliop(spec, x, pc, flag_cut, &mut acc);
            self.fliop = Some(acc);
            return out;
        }
        if x.len() > GATES_PER_BATCH && pc == PointCheck::Hint && !self.dealer_free {
            let mut acc = super::fliop::FlIopBatchAccumulator::new();
            let out = self.spline_rns_with_flag_ext2_fliop(spec, x, pc, flag_cut, &mut acc);
            if let Err(err) = acc.verify(self) {
                panic!("{err}");
            }
            return out;
        }
        self.spline_rns_with_flag_ext2_inline(spec, x, pc, flag_cut)
    }

    /// Two-plane `Ext2` spline using uncapped wide batching (`17,408` gates in 1 round) and deferring
    /// all quadratic/linear/MAC-half checks into `fliop` (`< 2^-121` constant-round FLIOP at verify).
    pub fn spline_v2_ext2_fliop(
        &mut self,
        spec: &SplineSpec,
        x: &Au2Ext,
        fliop: &mut super::fliop::FlIopBatchAccumulator,
    ) -> Au2Ext {
        self.spline_rns_with_flag_ext2_fliop(spec, x, PointCheck::Hint, 0, fliop).0
    }

    /// Uncapped wide-batch `Ext2(p61) x Ext2(m61)` pair-seeded spline pushing all bit (`u_i * (1 - u_i) = 0`),
    /// carry, one-hot (`A_0^2 - B_0 = 0`), support (`C_lambda * A_0 - A_lambda = 0`), payload (`r_low^2 - C_2 = 0`),
    /// guard-range, and MAC-half checks into `fliop` (1 online round, 0 inline square openings).
    pub fn spline_rns_with_flag_ext2_fliop(
        &mut self,
        spec: &SplineSpec,
        x: &Au2Ext,
        pc: PointCheck,
        flag_cut: usize,
        fliop: &mut super::fliop::FlIopBatchAccumulator,
    ) -> (Au2Ext, Au2Ext) {
        assert_eq!(pc, PointCheck::Hint, "spline_rns_with_flag_ext2_fliop requires PointCheck::Hint");
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let s = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let vb = spec.val_bits;
        let (fb, kbits, kb) = (t0.frac_bits, t0.k_bits, t0.buckets());
        let max_t = (1i128 << (vb.saturating_sub(s))) + 4;
        let tr_min = -max_t - xmin_ticks as i128;
        let tr_max = max_t - xmin_ticks as i128;
        let h_ticks = 1i128 << fb;
        let g_lo_need = if tr_min < 0 {
            ((-tr_min + h_ticks - 1) / h_ticks) as usize + 2
        } else {
            2
        };
        let kb_span = (kb as i128) * h_ticks;
        let g_hi_need = if tr_max >= kb_span {
            (((tr_max - kb_span) / h_ticks) as usize) + 3
        } else {
            2
        };
        let half_guard = g_lo_need.max(g_hi_need).max(kb / 2);
        let max_kbits_allowed = ((MASK_BITS - s - 1) as usize).saturating_sub(fb).min(13).max(kbits + 1);
        let kbits_dpf = (kb + 2 * half_guard).next_power_of_two().trailing_zeros() as usize;
        let kbits_dpf = kbits_dpf.clamp(kbits + 1, max_kbits_allowed);
        let kb_dpf = 1usize << kbits_dpf;
        let rb_dpf = kbits_dpf + fb;
        let g_lo = (kb_dpf - kb) / 2;
        let l = payload_len(t0);
        assert!(fb == 0 || (2..=3).contains(&l), "spline_v2_ext2_fliop: degree 1 or 2 tables only");
        assert!(fb + 2 <= 58, "spline_v2_ext2_fliop: frac bits {fb}");
        assert!(vb <= 58 && (1u128 << vb) + 3 * (1u128 << MASK_BITS) <= MODULUS / 2, "spline_v2_ext2_fliop: value bits {vb}");
        assert!(MASK_BITS >= s + rb_dpf as u32 + 1, "spline_v2_ext2_fliop: shift {s} leaves fewer than R_dpf = {rb_dpf} mask bits");
        let lbits = spline_leaf_bits();
        let kb_cw = Vdpf2Key::key_bytes(kbits_dpf, lbits, 3 * l, 3 * l) - 16;
        let nbit = if fb == 0 { 0 } else { fb + 1 } + 1;
        let max_gates = max_gates_for_fliop_frame(kb_cw, nbit);
        if x.len() > max_gates {
            return spline_batches_sized(
                spec,
                x.len(),
                max_gates,
                |batch, range| self.spline_rns_with_flag_ext2_fliop(batch, &part2_ext(x, range), pc, flag_cut, fliop),
                cat2_ext,
            );
        }

        let prm = (s >= 1).then(|| RnsTruncParams::deployed(vb, s));
        let n = x.len();
        let tab = |i: usize| -> usize { spec.tab_of.map(|v| v[i] as usize).unwrap_or(0) };
        self.spline_gates += n as u64;
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let rmask = (1u64 << rb_dpf) - 1;

        let mut qv: [Vec<i128>; 3] = [vec![0; n], vec![0; n], vec![0; n]];
        let mut rsum = Au2Ext::zeros(n);
        for (pi, &(i, j)) in PAIRS.iter().enumerate() {
            if me == i || me == j {
                let peer = if me == i { j } else { i };
                let mut st = Stream::new(&self.pair[peer], "rns/mask", c);
                let mut rs = Vec::with_capacity(n);
                for k in 0..n {
                    let w = st.u128();
                    let (r, q) = match &prm {
                        Some(p) => {
                            let m = pair_mask(w, p);
                            (m.r, m.q)
                        }
                        None => {
                            let w = (w & ((1u128 << MASK_BITS) - 1)) as i128;
                            (w, w)
                        }
                    };
                    rs.push(r);
                    qv[pi][k] = q;
                }
                rsum = rsum.add(&self.pair_value_ext2(i, j, &rs));
            } else {
                rsum = rsum.add(&self.pair_value_ext2(i, j, &vec![0; n]));
            }
        }
        let xhat = x.add(&rsum);

        let mut av: Vec<u64> = qv[pidx(d, a)].iter().map(|&q| (q as u64) & rmask).collect();
        let bv: Vec<u64> = qv[pidx(d, b)].iter().map(|&q| (q as u64) & rmask).collect();
        if me == d && n > 0 && self.fire("rs_dealer_q") {
            av[0] = (av[0] + (1u64 << fb)) & rmask;
        }
        let ints = |v: &[u64], f: &dyn Fn(u64) -> u64| -> Vec<i128> { v.iter().map(|&w| f(w) as i128).collect() };
        let lowf = |w: u64| w & ((1u64 << fb) - 1);
        let topf = |w: u64| w >> fb;
        let pv_top = self.pair_value_ext2(d, a, &ints(&av, &topf)).add(&self.pair_value_ext2(d, b, &ints(&bv, &topf)));
        let pv_low = self.pair_value_ext2(d, a, &ints(&av, &lowf)).add(&self.pair_value_ext2(d, b, &ints(&bv, &lowf)));

        const CH: usize = 256;
        let chunks = n.div_ceil(CH);
        let pad_table = |t: &VecSplineTable, q: bool| -> Vec<Vec<u64>> {
            let conv = |v: u64| if q { m61_from_i128(fp_signed(v)) } else { v };
            let y_min = conv(t.eval_bucket_fp61(0, 0));
            let y_max = conv(t.eval_bucket_fp61(kb - 1, if fb == 0 { 0 } else { 1i64 << fb }));
            t.c.iter()
                .enumerate()
                .map(|(col_idx, col)| {
                    let mut v = vec![0u64; kb_dpf];
                    if col_idx == 0 {
                        v[..g_lo].fill(y_min);
                        v[g_lo + kb..].fill(y_max);
                    }
                    for (j, &cval) in col.iter().enumerate() {
                        v[g_lo + j] = conv(cval);
                    }
                    v
                })
                .collect()
        };
        let coef_p: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| pad_table(t, false)).collect();
        let coef_q: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| pad_table(t, true)).collect();
        // 2 independent MAC-half masks `rho0, rho1` per call (`<= p61^-2 < 2^-121.97` forgery prob).
        const MAC_HALF_MASKS: usize = 2;
        let nd = n * nbit + MAC_HALF_MASKS;

        if me == d {
            let mut el: Vec<DealtElem> = (0..n).map(|i| decompose(av[i], bv[i], fb, kb_dpf, true)).collect();
            self.dealer_deviations(&mut el, &av, &bv, fb, kb_dpf);
            let blend_as_two = lbits == 0 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            let live_two = (self.tamper.as_deref() == Some("rs_two_point") && !self.tamper_fired) || blend_as_two || self.tamper_onehot;
            if blend_as_two {
                self.fire("rs_blend");
            } else if live_two && !self.tamper_onehot {
                self.fire("rs_two_point");
            }
            self.tamper_onehot = false;
            let live_blend = lbits == 3 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            if live_blend {
                self.fire("rs_blend");
            }
            let live_blend_valid_mac = lbits == 3 && self.tamper.as_deref() == Some("fliop_onehot_valid_mac") && !self.tamper_fired;
            if live_blend_valid_mac {
                self.fire("fliop_onehot_valid_mac");
            }
            let live_mac = self.tamper.as_deref() == Some("rs_mac") && !self.tamper_fired;
            if live_mac {
                self.fire("rs_mac");
            }
            let (pa, pb) = (self.pair[a], self.pair[b]);
            let (kdp0, kdq0) = (FP::add(self.dk[a], self.dk[b]), FQ::add(self.dk_q[a], self.dk_q[b]));
            let (kdp1, kdq1) = (FP::add(self.dk1[a], self.dk1[b]), FQ::add(self.dk1_q[a], self.dk1_q[b]));
            let g = &self.ggm;
            let el_ref = &el;
            let per: Vec<Vec<u8>> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "rs2f/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "rs2f/b", (c << 20) | ch as u64);
                let mut cws = Vec::new();
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let e = &el_ref[i];
                    let pay = |rl: i128, kd0: u64, kd1: u64, q: bool| -> Vec<u64> {
                        let base: Vec<i128> = (0..l).map(|m| rl.pow(m as u32)).collect();
                        let mut v: Vec<u64> = base.iter().map(|&t| if q { FQ::from_i128(t) } else { FP::from_i128(t) }).collect();
                        let mac0: Vec<u64> = v.iter().map(|&t| if q { FQ::mul(kd0, t) } else { FP::mul(kd0, t) }).collect();
                        let mac1: Vec<u64> = v.iter().map(|&t| if q { FQ::mul(kd1, t) } else { FP::mul(kd1, t) }).collect();
                        v.extend(mac0);
                        v.extend(mac1);
                        v
                    };
                    let mut bp = pay(e.rlow_p, kdp0, kdp1, false);
                    let bq = pay(e.rlow_q, kdq0, kdq1, true);
                    if live_mac && i == 0 {
                        bp[l] = FP::add(bp[l], 1);
                    }
                    let (mut ka, _kb) = vdpf2_gen_split(g, kbits_dpf, lbits, e.alpha, e.alpha_q, &bp, &bq, seed_a, seed_b);
                    if live_two && i == 0 {
                        let lvl = kbits_dpf - lbits - 1;
                        let side = 1 - ((e.alpha >> lbits) & 1);
                        ka.t_cw_packed ^= 1u64 << (2 * lvl + side);
                    }
                    if live_blend && i == 0 {
                        let (j0, j1) = (e.alpha % 8, (e.alpha + 1) % 8);
                        ka.leaf_cw_p[j0 * 3 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l], 0x1234_5678);
                        ka.leaf_cw_p[j1 * 3 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l], 0x1234_5678);
                    }
                    if live_blend_valid_mac && i == 0 {
                        // Validly MAC'd 2-slot one-hot blend: `u0 = e_alpha + delta*(e_{j0} - e_{j1})` with
                        // matching `(kdp0, kdp1)` MAC halves so MAC-half & sum checks pass and ONLY the
                        // FLIOP quadratic one-hot check `A_0^2 - B_0 = 0` catches dealer `d` -> IdentifiableAbort!
                        let (j0, j1) = (e.alpha % 8, (e.alpha + 1) % 8);
                        let d_val = 0x1234_5678u64;
                        let d_m0 = FP::mul(kdp0, d_val);
                        let d_m1 = FP::mul(kdp1, d_val);
                        ka.leaf_cw_p[j0 * 3 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l], d_val);
                        ka.leaf_cw_p[j1 * 3 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l], d_val);
                        ka.leaf_cw_p[j0 * 3 * l + l] = FP::add(ka.leaf_cw_p[j0 * 3 * l + l], d_m0);
                        ka.leaf_cw_p[j1 * 3 * l + l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l + l], d_m0);
                        ka.leaf_cw_p[j0 * 3 * l + 2 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l + 2 * l], d_m1);
                        ka.leaf_cw_p[j1 * 3 * l + 2 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l + 2 * l], d_m1);
                    }
                    cws.extend_from_slice(&ka.cw_bytes());
                }
                cws
            });
            let cws: Vec<u8> = per.concat();
            let mut bits_clear_p = Vec::with_capacity(n * nbit);
            let mut bits_clear_q = Vec::with_capacity(n * nbit);
            let mut rlow_clear_p = Vec::with_capacity(n);
            let mut rlow_clear_q = Vec::with_capacity(n);
            let mut alpha_p = Vec::with_capacity(n);
            let mut alpha_q = Vec::with_capacity(n);
            for e in &el {
                bits_clear_p.extend(e.bits_p.iter().map(|&t| FP::from_i128(t)));
                bits_clear_q.extend(e.bits_q.iter().map(|&t| FQ::from_i128(t)));
                rlow_clear_p.push(FP::from_i128(e.rlow_p));
                rlow_clear_q.push(FQ::from_i128(e.rlow_q));
                alpha_p.push(e.alpha);
                alpha_q.push(e.alpha_q);
            }
            let mut off = Vec::with_capacity(6 * nd);
            for q in [false, true] {
                let mut own = self.os(if q { "rs2f/rho/q" } else { "rs2f/rho/p" }, c);
                let mut vals = if q { bits_clear_q.clone() } else { bits_clear_p.clone() };
                if q {
                    vals.extend(FQ::rands(&mut own, MAC_HALF_MASKS));
                    self.deal2_dealer_ext2::<FQ>(b, a, c, &vals, &mut off);
                } else {
                    vals.extend(FP::rands(&mut own, MAC_HALF_MASKS));
                    self.deal2_dealer_ext2::<FP>(b, a, c, &vals, &mut off);
                }
            }
            self.dealt_elements.fetch_add((2 * nd) as u64, std::sync::atomic::Ordering::Relaxed);
            let mut to_a = cws.clone();
            to_a.extend(enc_u64(&off));
            self.net.exchange(vec![(a, to_a), (b, cws)], &[], Traffic::Offline);
            self.open2_ext2(d, &xhat);

            // Register dealer-side constraints into FLIOP accumulator (0 inline rounds, 0 extra bytes!).
            let tested = self.checks.bind;
            let z_n = Au2Ext::zeros(n);
            let z_bits = Au2Ext::zeros(n * nbit);
            for _ in 0..MAC_HALF_MASKS {
                fliop.push_mac_half_open(d, Au2Ext::zeros(1), tested);
            }
            if self.checks.bits && nbit > 0 {
                fliop.push_bit_checks(d, me, &z_bits, Some(&bits_clear_p), Some(&bits_clear_q));
                self.bit_checked += n as u64;
            }
            if tested {
                fliop.push_spline_dealer_witness(
                    d,
                    super::fliop::SplineDealerWitness {
                        call: c,
                        kb_dpf,
                        l,
                        alpha_p,
                        alpha_q,
                        rlow_p: rlow_clear_p.clone(),
                        rlow_q: rlow_clear_q.clone(),
                    },
                );
                // Data-independent linear zero checks (`c0 - 1`, `ir + K*(u0_zero - 1)`, `c1 - rlow`, `sbits - pv_low`).
                // At dealer `d`, `c0, u0_zero, c1, sbits, c2bit` are 0; only `add_const2_ext2`
                // and `pv_top / pv_low` have nonzero shares at `d`!
                fliop.push_linear_zeros(d, &self.add_const2_ext2(&z_n, -1));
                fliop.push_linear_zeros(d, &self.add_const2_ext2(&pv_top, -(kb_dpf as i128)));
                if l > 1 {
                    fliop.push_linear_zeros(d, &z_n);
                    if l == 3 {
                        fliop.push_square_checks(d, me, &z_n, &z_n, 1, Some(&rlow_clear_p), Some(&rlow_clear_q));
                    }
                }
                if fb > 0 {
                    fliop.push_linear_zeros(d, &scale_int_ext(&pv_low, -1));
                }
            }
            self.spline_bound += n as u64;
            self.rns_stat_dist += n as f64 * 2f64.powi(vb as i32 + 1 - MASK_BITS as i32);
            return (Au2Ext::zeros(n), Au2Ext::zeros(n));
        }

        // Evaluator side (`me == a` or `me == b`):
        let lead = me == a;
        let other = if lead { b } else { a };
        let msg = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
        assert!(msg.len() >= n * kb_cw, "malformed ext2 fliop spline keys: {} bytes", msg.len());
        let (cws, rest) = msg.split_at(n * kb_cw);
        let words = if !lead {
            assert!(rest.is_empty(), "malformed ext2 fliop spline keys: {} bytes", msg.len());
            Vec::new()
        } else {
            let w = wire_value(dec_words(rest));
            check_layout(&w, &[(3 * nd, P61), (3 * nd, M61)], "ext2 fliop spline dealt values");
            w
        };
        let mut pos = 0;
        let (dp, dp_m1) = self.deal2_eval_ext2::<FP>(d, c, nd, &words, &mut pos);
        let (dq, dq_m1) = self.deal2_eval_ext2::<FQ>(d, c, nd, &words, &mut pos);
        assert_eq!(pos, words.len());
        let mut dealt = Au2Ext { p: dp, q: dq, p_m1: dp_m1, q_m1: dq_m1 };
        if lead && n * nbit > 0 && self.fire("fliop_eval_bit_share") {
            dealt.p.v[0] = FP::add(dealt.p.v[0], 1);
        }
        let (zp, mzp0, mzp1, zq, mzq0, mzq1) = self.open2_ext2(d, &xhat);
        self.record_p_ext2(d, &zp, &mzp0, &mzp1);
        self.record_q_ext2(d, &zq, &mzq0, &mzq1);
        let pinv = p61_inv_mod_m61();
        let qab = &qv[pidx(a, b)];
        let shift_guard = (g_lo as i128) << fb;
        let mod_dpf = 1i128 << rb_dpf;
        let mut hats = Vec::with_capacity(n);
        for i in 0..n {
            let xh = crt_centered(zp[i], zq[i], pinv);
            let cpub = if s >= 1 { output_public(xh, s) } else { xh };
            let z_prime = cpub - xmin_ticks as i128 + shift_guard - qab[i];
            hats.push(z_prime.rem_euclid(mod_dpf) as u64);
        }
        if lead && n > 0 && self.fire("rs_eval_q") {
            hats[0] = (hats[0] + rmask + 1 - (1u64 << fb)) & rmask;
        }
        if self.checks.mac {
            self.sig[other].extend_from_slice(&hats);
        }

        let ch_seed = Stream::new(&self.pair[other], "rs2f/chseed", c).seed16();
        let chp = super::fliop::ChalExt3::<super::fliop::Ext3P>::from_seed(&ch_seed, c, kb_dpf, l);
        let chq = super::fliop::ChalExt3::<super::fliop::Ext3Q>::from_seed(&ch_seed, c, kb_dpf, l);

        let party_bit = if lead { 0u8 } else { 1u8 };
        let roots: Vec<[u8; 16]> = {
            let pd = self.pair[d];
            let lbl = if lead { "rs2f/a" } else { "rs2f/b" };
            let per: Vec<Vec<[u8; 16]>> = par_map(chunks, |chn| {
                let mut st = Stream::new(&pd, lbl, (c << 20) | chn as u64);
                (chn * CH..((chn + 1) * CH).min(n)).map(|_| st.seed16()).collect()
            });
            per.concat()
        };
        let (kdp0, kdq0, kdp1, kdq1) = (self.dk[d], self.dk_q[d], self.dk1[d], self.dk1_q[d]);
        let g = &self.ggm;
        let eval_out: Vec<Vec<(super::fliop::KeyFormsExt3<super::fliop::Ext3P>, super::fliop::KeyFormsExt3<super::fliop::Ext3Q>)>> =
            par_map(chunks, |chn| {
                let mut scr = Vdpf2Scratch::new();
                let (mut fp_, mut fq_) = (vec![0u64; kb_dpf * 3 * l], vec![0u64; kb_dpf * 3 * l]);
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let ti = tab(i);
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = Vdpf2Key::from_cw_bytes(kbits_dpf, lbits, 3 * l, 3 * l, party_bit, root, &cws[i * kb_cw..(i + 1) * kb_cw]).expect("malformed ext2 fliop spline key");
                        vdpf2_eval_full_into(g, &key, &mut fp_, &mut fq_, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fb) as usize;
                        let hl = hat & ((1u64 << fb) - 1);
                        (
                            super::fliop::key_forms_ext3::<super::fliop::Ext3P>(&fp_, kb_dpf, kb, l, &coef_p[ti], top, hl, &chp, kdp0, kdp1, flag_cut),
                            super::fliop::key_forms_ext3::<super::fliop::Ext3Q>(&fq_, kb_dpf, kb, l, &coef_q[ti], top, hl, &chq, kdq0, kdq1, flag_cut),
                        )
                    })
                    .collect()
            });
        let eval_out: Vec<_> = eval_out.into_iter().flatten().collect();

        let extract_base = |k: usize| -> Au2Ext {
            Au2Ext {
                p: Au {
                    v: eval_out.iter().map(|r| r.0.base[k].0).collect(),
                    m: eval_out.iter().map(|r| r.0.base[k].1).collect(),
                },
                q: Au {
                    v: eval_out.iter().map(|r| r.1.base[k].0).collect(),
                    m: eval_out.iter().map(|r| r.1.base[k].1).collect(),
                },
                p_m1: eval_out.iter().map(|r| r.0.base[k].2).collect(),
                q_m1: eval_out.iter().map(|r| r.1.base[k].2).collect(),
            }
        };
        let y = extract_base(0);
        let x_mac0 = extract_base(1);
        let x_mac1 = extract_base(2);
        let c0 = extract_base(3);
        let ii = extract_base(4);
        let c1 = extract_base(5);
        let c2 = extract_base(6);
        let u0_zero = extract_base(7);
        let flag = extract_base(8);

        let bits = part2_ext(&dealt, 0..n * nbit);
        let tested = self.checks.bind;

        for (mi, xm) in [&x_mac0, &x_mac1].into_iter().enumerate() {
            let rho = part2_ext(&dealt, n * nbit + mi..n * nbit + mi + 1);
            let mut st = Stream::new(&self.pair[other], if mi == 0 { "rs2f/xcoin/0" } else { "rs2f/xcoin/1" }, c);
            let (gxp, gxq) = coins(&mut st, n);
            let opened = comb2_ext(xm, &gxp, &gxq).add(&rho);
            fliop.push_mac_half_open(d, opened, tested);
        }

        let (sbits, rlow, cbit) = if fb == 0 {
            (Au2Ext::zeros(n), Au2Ext::zeros(n), Au2Ext::zeros(n))
        } else {
            (bit_comb_ext(&bits, nbit, 0, fb + 1), bit_comb_ext(&bits, nbit, 0, fb), bit_comb_ext(&bits, nbit, fb, fb + 1))
        };
        let rprime = pv_top.add(&cbit);
        let c2bit = bit_comb_ext(&bits, nbit, nbit - 1, nbit);
        let ir = ii.add(&sub2_ext(&rprime, &scale_int_ext(&c2bit, kb_dpf as i128)));

        if self.checks.bits && nbit > 0 {
            fliop.push_bit_checks(d, me, &bits, None, None);
            self.bit_checked += n as u64;
        }
        if tested {
            let mut a0_p = Vec::with_capacity(n);
            let mut b0_p = Vec::with_capacity(n);
            let mut cl_p = Vec::with_capacity(n);
            let mut al_p = Vec::with_capacity(n);
            let mut a0_q = Vec::with_capacity(n);
            let mut b0_q = Vec::with_capacity(n);
            let mut cl_q = Vec::with_capacity(n);
            let mut al_q = Vec::with_capacity(n);
            for (fp, fq) in &eval_out {
                a0_p.push(fp.ext[0]);
                b0_p.push(fp.ext[1]);
                cl_p.push(fp.ext[2]);
                al_p.push(fp.ext[3]);
                a0_q.push(fq.ext[0]);
                b0_q.push(fq.ext[1]);
                cl_q.push(fq.ext[2]);
                al_q.push(fq.ext[3]);
            }
            if lead && !a0_p.is_empty() && self.fire("fliop_eval_onehot_share") {
                a0_p[0].v = super::fliop::Ext3P([FP::add(a0_p[0].v.0[0], 1), a0_p[0].v.0[1], a0_p[0].v.0[2]]);
            }
            fliop.push_spline_eval_forms(
                d,
                super::fliop::SplineEvalForms { ch_seed, l, a0_p, b0_p, cl_p, al_p, a0_q, b0_q, cl_q, al_q },
            );
            fliop.push_linear_zeros(d, &self.add_const2_ext2(&c0, -1));
            fliop.push_linear_zeros(d, &self.add_const2_ext2(&ir.add(&scale_int_ext(&u0_zero, kb_dpf as i128)), -(kb_dpf as i128)));
            if l > 1 {
                fliop.push_linear_zeros(d, &sub2_ext(&c1, &rlow));
                if l == 3 {
                    // r_low^2 - c2 = 0
                    fliop.push_square_checks(d, me, &rlow, &scale_int_ext(&c2, -1), 1, None, None);
                }
            }
            if fb > 0 {
                fliop.push_linear_zeros(d, &sub2_ext(&sbits, &pv_low));
            }
        }
        self.spline_bound += n as u64;
        self.rns_stat_dist += n as f64 * 2f64.powi(vb as i32 + 1 - MASK_BITS as i32);
        (y, flag)
    }

    /// Inline-checked small-batch `Ext2(p61) x Ext2(m61)` spline (kept for `n <= GATES_PER_BATCH` when
    /// deferred FLIOP is not active).
    pub(crate) fn spline_rns_with_flag_ext2_inline(&mut self, spec: &SplineSpec, x: &Au2Ext, pc: PointCheck, flag_cut: usize) -> (Au2Ext, Au2Ext) {
        if x.len() > GATES_PER_BATCH {
            return spline_batches(spec, x.len(), |batch, range| {
                self.spline_rns_with_flag_ext2_inline(batch, &part2_ext(x, range), pc, flag_cut)
            }, cat2_ext);
        }
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let s = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let vb = spec.val_bits;
        let (fb, kbits, kb, rb) = (t0.frac_bits, t0.k_bits, t0.buckets(), t0.ring_bits());
        let (kbits_dpf, kb_dpf, rb_dpf) = (kbits + 1, 2 * kb, rb + 1);
        let l = payload_len(t0);
        assert!(fb == 0 || (2..=3).contains(&l), "spline_v2_ext2: degree 1 or 2 tables only");
        assert!(fb + 2 <= 58, "spline_v2_ext2: frac bits {fb}");
        assert!(vb <= 58 && (1u128 << vb) + 3 * (1u128 << MASK_BITS) <= MODULUS / 2, "spline_v2_ext2: value bits {vb}");
        assert!(MASK_BITS >= s + rb_dpf as u32 + 1, "spline_v2_ext2: shift {s} leaves fewer than R_dpf = {rb_dpf} mask bits");
        let prm = (s >= 1).then(|| RnsTruncParams::deployed(vb, s));
        let hint = pc == PointCheck::Hint;
        let nbit = if fb == 0 { 0 } else { fb + 1 } + hint as usize;
        let n = x.len();
        let tab = |i: usize| -> usize { spec.tab_of.map(|v| v[i] as usize).unwrap_or(0) };
        self.spline_gates += n as u64;
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let rmask = (1u64 << rb_dpf) - 1;

        let mut qv: [Vec<i128>; 3] = [vec![0; n], vec![0; n], vec![0; n]];
        let mut rsum = Au2Ext::zeros(n);
        for (pi, &(i, j)) in PAIRS.iter().enumerate() {
            if me == i || me == j {
                let peer = if me == i { j } else { i };
                let mut st = Stream::new(&self.pair[peer], "rns/mask", c);
                let mut rs = Vec::with_capacity(n);
                for k in 0..n {
                    let w = st.u128();
                    let (r, q) = match &prm {
                        Some(p) => {
                            let m = pair_mask(w, p);
                            (m.r, m.q)
                        }
                        None => {
                            let w = (w & ((1u128 << MASK_BITS) - 1)) as i128;
                            (w, w)
                        }
                    };
                    rs.push(r);
                    qv[pi][k] = q;
                }
                rsum = rsum.add(&self.pair_value_ext2(i, j, &rs));
            } else {
                rsum = rsum.add(&self.pair_value_ext2(i, j, &vec![0; n]));
            }
        }
        let xhat = x.add(&rsum);

        let mut av: Vec<u64> = qv[pidx(d, a)].iter().map(|&q| (q as u64) & rmask).collect();
        let bv: Vec<u64> = qv[pidx(d, b)].iter().map(|&q| (q as u64) & rmask).collect();
        let qda_hi: Vec<i128> = qv[pidx(d, a)].iter().map(|&q| q >> rb_dpf).collect();
        let qdb_hi: Vec<i128> = qv[pidx(d, b)].iter().map(|&q| q >> rb_dpf).collect();
        if me == d && n > 0 && self.fire("rs_dealer_q") {
            av[0] = (av[0] + (1u64 << fb)) & rmask;
        }
        let ints = |v: &[u64], f: &dyn Fn(u64) -> u64| -> Vec<i128> { v.iter().map(|&w| f(w) as i128).collect() };
        let lowf = |w: u64| w & ((1u64 << fb) - 1);
        let topf = |w: u64| w >> fb;
        let pv_top = self.pair_value_ext2(d, a, &ints(&av, &topf)).add(&self.pair_value_ext2(d, b, &ints(&bv, &topf)));
        let pv_low = self.pair_value_ext2(d, a, &ints(&av, &lowf)).add(&self.pair_value_ext2(d, b, &ints(&bv, &lowf)));
        let pv_qhi = self.pair_value_ext2(d, a, &qda_hi).add(&self.pair_value_ext2(d, b, &qdb_hi));

        let lbits = spline_leaf_bits();
        let kb_cw = Vdpf2Key::key_bytes(kbits_dpf, lbits, 3 * l, 3 * l) - 16;
        const CH: usize = 256;
        let chunks = n.div_ceil(CH);
        let pad_col = |col: &[u64], q: bool| -> Vec<u64> {
            let mut v = vec![0u64; kb_dpf];
            for (j, &cval) in col.iter().enumerate() {
                v[j + 1] = if q { m61_from_i128(fp_signed(cval)) } else { cval };
            }
            v
        };
        let coef_p: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| t.c.iter().map(|col| pad_col(col, false)).collect()).collect();
        let coef_q: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| t.c.iter().map(|col| pad_col(col, true)).collect()).collect();
        const VIEWS: usize = 4;
        let nd = n * nbit + VIEWS;

        let zero_chal = || Chal { pw: vec![], pw2: vec![], xp: vec![], lam: [0; 3], g1: 0, s: 0 };
        let (dealt, views, zhi_wire) = if me == d {
            let mut el: Vec<DealtElem> = (0..n).map(|i| decompose(av[i], bv[i], fb, kb_dpf, hint)).collect();
            self.dealer_deviations(&mut el, &av, &bv, fb, kb_dpf);
            let blend_as_two = lbits == 0 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            let live_two = (self.tamper.as_deref() == Some("rs_two_point") && !self.tamper_fired) || blend_as_two || self.tamper_onehot;
            if blend_as_two {
                self.fire("rs_blend");
            } else if live_two && !self.tamper_onehot {
                self.fire("rs_two_point");
            }
            self.tamper_onehot = false;
            let live_blend = lbits == 3 && self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            if live_blend {
                self.fire("rs_blend");
            }
            let live_blend_valid_mac = lbits == 3 && self.tamper.as_deref() == Some("fliop_onehot_valid_mac") && !self.tamper_fired;
            if live_blend_valid_mac {
                self.fire("fliop_onehot_valid_mac");
            }
            let live_mac = self.tamper.as_deref() == Some("rs_mac") && !self.tamper_fired;
            if live_mac {
                self.fire("rs_mac");
            }
            let (pa, pb) = (self.pair[a], self.pair[b]);
            let (kdp0, kdq0) = (FP::add(self.dk[a], self.dk[b]), FQ::add(self.dk_q[a], self.dk_q[b]));
            let (kdp1, kdq1) = (FP::add(self.dk1[a], self.dk1[b]), FQ::add(self.dk1_q[a], self.dk1_q[b]));
            let g = &self.ggm;
            let el_ref = &el;
            let per: Vec<Vec<u8>> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "rs2e/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "rs2e/b", (c << 20) | ch as u64);
                let mut cws = Vec::new();
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let e = &el_ref[i];
                    let pay = |rl: i128, kd0: u64, kd1: u64, q: bool| -> Vec<u64> {
                        let base: Vec<i128> = (0..l).map(|m| rl.pow(m as u32)).collect();
                        let mut v: Vec<u64> = base.iter().map(|&t| if q { FQ::from_i128(t) } else { FP::from_i128(t) }).collect();
                        let mac0: Vec<u64> = v.iter().map(|&t| if q { FQ::mul(kd0, t) } else { FP::mul(kd0, t) }).collect();
                        let mac1: Vec<u64> = v.iter().map(|&t| if q { FQ::mul(kd1, t) } else { FP::mul(kd1, t) }).collect();
                        v.extend(mac0);
                        v.extend(mac1);
                        v
                    };
                    let mut bp = pay(e.rlow_p, kdp0, kdp1, false);
                    let bq = pay(e.rlow_q, kdq0, kdq1, true);
                    if live_mac && i == 0 {
                        bp[l] = FP::add(bp[l], 1);
                    }
                    let (mut ka, _kb) = vdpf2_gen_split(g, kbits_dpf, lbits, e.alpha, e.alpha_q, &bp, &bq, seed_a, seed_b);
                    if live_two && i == 0 {
                        let lvl = kbits_dpf - lbits - 1;
                        let side = 1 - ((e.alpha >> lbits) & 1);
                        ka.t_cw_packed ^= 1u64 << (2 * lvl + side);
                    }
                    if live_blend && i == 0 {
                        let (j0, j1) = (e.alpha % 8, (e.alpha + 1) % 8);
                        ka.leaf_cw_p[j0 * 3 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l], 0x1234_5678);
                        ka.leaf_cw_p[j1 * 3 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l], 0x1234_5678);
                    }
                    if live_blend_valid_mac && i == 0 {
                        // Validly MAC'd 2-slot one-hot blend: `u0 = e_alpha + delta*(e_{j0} - e_{j1})` with
                        // matching `(kdp0, kdp1)` MAC halves so MAC-half & sum checks pass and ONLY the
                        // FLIOP quadratic one-hot check `A_0^2 - B_0 = 0` catches dealer `d` -> IdentifiableAbort!
                        let (j0, j1) = (e.alpha % 8, (e.alpha + 1) % 8);
                        let d_val = 0x1234_5678u64;
                        let d_m0 = FP::mul(kdp0, d_val);
                        let d_m1 = FP::mul(kdp1, d_val);
                        ka.leaf_cw_p[j0 * 3 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l], d_val);
                        ka.leaf_cw_p[j1 * 3 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l], d_val);
                        ka.leaf_cw_p[j0 * 3 * l + l] = FP::add(ka.leaf_cw_p[j0 * 3 * l + l], d_m0);
                        ka.leaf_cw_p[j1 * 3 * l + l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l + l], d_m0);
                        ka.leaf_cw_p[j0 * 3 * l + 2 * l] = FP::add(ka.leaf_cw_p[j0 * 3 * l + 2 * l], d_m1);
                        ka.leaf_cw_p[j1 * 3 * l + 2 * l] = FP::sub(ka.leaf_cw_p[j1 * 3 * l + 2 * l], d_m1);
                    }
                    cws.extend_from_slice(&ka.cw_bytes());
                }
                cws
            });
            let cws: Vec<u8> = per.concat();
            let mut off = Vec::with_capacity(6 * nd);
            for q in [false, true] {
                let mut own = self.os(if q { "rs2e/rho/q" } else { "rs2e/rho/p" }, c);
                let mut vals: Vec<u64> = Vec::with_capacity(nd);
                for e in &el {
                    let bits = if q { &e.bits_q } else { &e.bits_p };
                    vals.extend(bits.iter().map(|&t| if q { FQ::from_i128(t) } else { FP::from_i128(t) }));
                }
                if q {
                    vals.extend(FQ::rands(&mut own, VIEWS));
                    self.deal2_dealer_ext2::<FQ>(b, a, c, &vals, &mut off);
                } else {
                    vals.extend(FP::rands(&mut own, VIEWS));
                    self.deal2_dealer_ext2::<FP>(b, a, c, &vals, &mut off);
                }
            }
            self.dealt_elements.fetch_add((2 * nd) as u64, std::sync::atomic::Ordering::Relaxed);
            let mut to_a = cws.clone();
            to_a.extend(enc_u64(&off));
            self.net.exchange(vec![(a, to_a), (b, cws)], &[], Traffic::Offline);
            self.open2_ext2(d, &xhat);
            let views = std::array::from_fn::<_, VIEWS, _>(|_| (vec![Au2Ext::zeros(n); 14], zero_chal(), zero_chal()));
            (Au2Ext::zeros(nd), views, Au2Ext::zeros(n))
        } else {
            let lead = me == a;
            let other = if lead { b } else { a };
            let msg = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert!(msg.len() >= n * kb_cw, "malformed ext2 spline keys: {} bytes", msg.len());
            let (cws, rest) = msg.split_at(n * kb_cw);
            let words = if !lead {
                assert!(rest.is_empty(), "malformed ext2 spline keys: {} bytes", msg.len());
                Vec::new()
            } else {
                let w = wire_value(dec_words(rest));
                check_layout(&w, &[(3 * nd, P61), (3 * nd, M61)], "ext2 spline dealt values");
                w
            };
            let mut pos = 0;
            let (dp, dp_m1) = self.deal2_eval_ext2::<FP>(d, c, nd, &words, &mut pos);
            let (dq, dq_m1) = self.deal2_eval_ext2::<FQ>(d, c, nd, &words, &mut pos);
            assert_eq!(pos, words.len());
            let dealt = Au2Ext { p: dp, q: dq, p_m1: dp_m1, q_m1: dq_m1 };
            let (zp, mzp0, mzp1, zq, mzq0, mzq1) = self.open2_ext2(d, &xhat);
            self.record_p_ext2(d, &zp, &mzp0, &mzp1);
            self.record_q_ext2(d, &zq, &mzq0, &mzq1);
            let pinv = p61_inv_mod_m61();
            let qab = &qv[pidx(a, b)];
            let shift_one_bucket = 1i128 << fb;
            let mod_dpf = 1i128 << rb_dpf;
            let mut hats = Vec::with_capacity(n);
            let mut zhis = Vec::with_capacity(n);
            for i in 0..n {
                let xh = crt_centered(zp[i], zq[i], pinv);
                let cpub = if s >= 1 { output_public(xh, s) } else { xh };
                let z_prime = cpub - xmin_ticks as i128 + shift_one_bucket - qab[i];
                zhis.push(z_prime.div_euclid(mod_dpf));
                hats.push(z_prime.rem_euclid(mod_dpf) as u64);
            }
            if lead && n > 0 && self.fire("rs_eval_q") {
                hats[0] = (hats[0] + rmask + 1 - (1u64 << fb)) & rmask;
            }
            let zhi_wire = self.add_pair_public_ext2(d, &Au2Ext::zeros(n), &zhis);
            let mut chs = Stream::new(&self.pair[other], "rs2e/chal", c);
            let (chp, chq) = (Chal::extension_views::<FP>(&mut chs, kb_dpf, l), Chal::extension_views::<FQ>(&mut chs, kb_dpf, l));
            let party_bit = if lead { 0u8 } else { 1u8 };
            let roots: Vec<[u8; 16]> = {
                let pd = self.pair[d];
                let lbl = if lead { "rs2e/a" } else { "rs2e/b" };
                let per: Vec<Vec<[u8; 16]>> = par_map(chunks, |chn| {
                    let mut st = Stream::new(&pd, lbl, (c << 20) | chn as u64);
                    (chn * CH..((chn + 1) * CH).min(n)).map(|_| st.seed16()).collect()
                });
                per.concat()
            };
            let (kdp0, kdq0, kdp1, kdq1) = (self.dk[d], self.dk_q[d], self.dk1[d], self.dk1_q[d]);
            let g = &self.ggm;
            let res: Vec<Vec<[[[(u64, u64, u64); 14]; 2]; VIEWS]>> = par_map(chunks, |chn| {
                let mut scr = Vdpf2Scratch::new();
                let (mut fp_, mut fq_) = (vec![0u64; kb_dpf * 3 * l], vec![0u64; kb_dpf * 3 * l]);
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let ti = tab(i);
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = Vdpf2Key::from_cw_bytes(kbits_dpf, lbits, 3 * l, 3 * l, party_bit, root, &cws[i * kb_cw..(i + 1) * kb_cw]).expect("malformed ext2 spline key");
                        vdpf2_eval_full_into(g, &key, &mut fp_, &mut fq_, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fb) as usize;
                        let hl = hat & ((1u64 << fb) - 1);
                        std::array::from_fn(|trial| [
                            key_forms_ext2::<FP>(&fp_, kb_dpf, kb, l, &coef_p[ti], top, hl, &chp[trial], kdp0, kdp1, flag_cut),
                            key_forms_ext2::<FQ>(&fq_, kb_dpf, kb, l, &coef_q[ti], top, hl, &chq[trial], kdq0, kdq1, flag_cut),
                        ])
                    })
                    .collect()
            });
            let res: Vec<_> = res.into_iter().flatten().collect();
            let mut challenges = chp.into_iter().zip(chq);
            let views = std::array::from_fn(|trial| {
                let forms = (0..14).map(|k| Au2Ext {
                    p: Au { v: res.iter().map(|r| r[trial][0][k].0).collect(), m: res.iter().map(|r| r[trial][0][k].1).collect() },
                    q: Au { v: res.iter().map(|r| r[trial][1][k].0).collect(), m: res.iter().map(|r| r[trial][1][k].1).collect() },
                    p_m1: res.iter().map(|r| r[trial][0][k].2).collect(),
                    q_m1: res.iter().map(|r| r[trial][1][k].2).collect(),
                }).collect();
                let (cp, cq) = challenges.next().unwrap();
                (forms, cp, cq)
            });
            (dealt, views, zhi_wire)
        };
        let y = views[0].0[0].clone();
        let flag = views[0].0[13].clone();
        let bits = part2_ext(&dealt, 0..n * nbit);

        let tested = self.checks.bind;
        // With the hint point check and dealt square tuples, the four trials' pair openings and batch-zero checks are
        // independent: they share three rounds ([`Party::spline_checks_ext2`]) instead of five per trial.
        let batched = hint && !self.dealer_free;
        let mut opens: Vec<(usize, Au2Ext, bool)> = Vec::new();
        let mut checks: Vec<(BatchExt, usize, Option<(Vec<u64>, Vec<u64>)>)> = Vec::new();

        for (trial, (forms, chp, chq)) in views.into_iter().enumerate() {
            let sc = &forms[1..13];
            let offset = n * nbit + trial;
            let rho = part2_ext(&dealt, offset..offset+1);
            let (gxp, gxq) = if me == d {
                (vec![0; n], vec![0; n])
            } else {
                let other = if me == a { b } else { a };
                let mut st = Stream::new(&self.pair[other], ["rs2e/xcoin/0", "rs2e/xcoin/1", "rs2e/xcoin/2", "rs2e/xcoin/3"][trial], c);
                coins(&mut st, n)
            };
            let opened = comb2_ext(&sc[0], &gxp, &gxq).add(&rho);
            if batched {
                opens.push((d, opened, tested));
            } else {
                self.spline_checks_ext2(&[(d, opened, tested)], (d + 2) % 3, &[]);
            }

            let (sbits, rlow, cbit) = if fb == 0 {
                (Au2Ext::zeros(n), Au2Ext::zeros(n), Au2Ext::zeros(n))
            } else {
                (bit_comb_ext(&bits, nbit, 0, fb + 1), bit_comb_ext(&bits, nbit, 0, fb), bit_comb_ext(&bits, nbit, fb, fb + 1))
            };
            let (a0, b0, c0, ii, al, cl, c1, c2) = (&sc[1], &sc[2], &sc[3], &sc[4], &sc[5], &sc[6], &sc[7], &sc[8]);
            let (u0_zero, g_wrap, g_guard) = (&sc[9], &sc[10], &sc[11]);
            let rprime = pv_top.add(&cbit);
            let c2bit = if hint { bit_comb_ext(&bits, nbit, nbit - 1, nbit) } else { Au2Ext::zeros(n) };
            let ir = if hint { ii.add(&sub2_ext(&rprime, &scale_int_ext(&c2bit, kb_dpf as i128))) } else { ii.add(&rprime) };

            if !hint {
                self.poly_check2_ext2(&ir, &[0, kb_dpf as i64, 2 * kb_dpf as i64], (d + 2) % 3, "rs_point_tuple", tested);
            }

            let mut bt = BatchExt::default();
            if self.checks.bits && nbit > 0 {
                let base = bt.term(&scale_int_ext(&bits, -1));
                bt.square(&bits, base, 1);
                self.bit_checked += n as u64;
            }
            if tested {
                let base = bt.term(&scale_int_ext(b0, -1));
                bt.square(a0, base, 1);
                if l > 1 {
                    let base = bt.term(&scale_int_ext(al, 4));
                    bt.square(&cl.add(a0), base, -1);
                    bt.square(&sub2_ext(cl, a0), base, 1);
                }
                bt.term(&self.add_const2_ext2(c0, -1));
                if hint {
                    bt.term(&self.add_const2_ext2(&ir.add(&scale_int_ext(u0_zero, kb_dpf as i128)), -(kb_dpf as i128)));
                }
                if l > 1 {
                    let mut t5 = scale2_ext(&sub2_ext(c1, &rlow), chp.g1, chq.g1);
                    if l == 3 {
                        let s2 = (FP::mul(chp.s, chp.s), FQ::mul(chq.s, chq.s));
                        t5 = t5.add(&scale2_ext(c2, s2.0, s2.1));
                    }
                    let base = bt.term(&t5);
                    if l == 3 {
                        bt.square(&scale2_ext(&rlow, chp.s, chq.s), base, -1);
                    }
                }
                if fb > 0 {
                    bt.term(&sub2_ext(&sbits, &pv_low));
                }
                if self.checks.range {
                    bt.term(g_guard);
                    if hint {
                        let w_wire = sub2_ext(&sub2_ext(&zhi_wire, &pv_qhi), &c2bit);
                        bt.term(&sub2_ext(&w_wire, g_wrap));
                    }
                }
            }
            if bt.lin.len() > 0 {
                let known = if self.checks.bits { n * nbit } else { 0 };
                let kv = (me == d && known > 0).then(|| (FP::rands(&mut self.ps(b, "rs2e/deal/p", c), known), FQ::rands(&mut self.ps(b, "rs2e/deal/q", c), known)));
                if me == d && known > 0 && self.tamper.as_deref() == Some("rs_batch_open") {
                    bt.open_tamper = (0..n).flat_map(|i| decompose(av[i], bv[i], fb, kb_dpf, hint).bits_p.into_iter().enumerate().map(move |(k, v)| (i * nbit + k, v))).find(|&(_, v)| v == 1).map(|(j, _)| j);
                }
                // A linear combination of base values by an extension vector has
                // two base coordinates. Check both with fresh square masks.
                if batched {
                    checks.push((bt, known, kv));
                } else {
                    self.batch_zero2_ext2(&bt, (d + 2) % 3, known, kv.clone());
                    self.batch_zero2_ext2(&bt, (d + 2) % 3, known, kv);
                }
            }
        }
        if batched {
            let bzs: Vec<(&BatchExt, usize, Option<(Vec<u64>, Vec<u64>)>)> =
                checks.iter().flat_map(|(bt, known, kv)| [(bt, *known, kv.clone()), (bt, *known, kv.clone())]).collect();
            self.spline_checks_ext2(&opens, (d + 2) % 3, &bzs);
        }
        self.spline_bound += n as u64;
        self.rns_stat_dist += n as f64 * 2f64.powi(vb as i32 + 1 - MASK_BITS as i32);
        (y, flag)
    }

    /// Exponent-seeded two-plane `rsqrt(w)` over `ZmExt2` (`Ext2(p61) x Ext2(m61)` MACs).
    #[allow(clippy::too_many_arguments)]
    pub fn rsqrt_exp_zm_ext2(
        &mut self,
        w: &ring::AwExt2,
        w_max_pow2: f64,
        w_min: f64,
        fw: u32,
        w_val_bits: u32,
        fy: u32,
        y_int_bits: u32,
        fwn: u32,
    ) -> ring::AwExt2 {
        use super::ring::{Arith, AuthRing, AwExt2, ZmExt2};
        let n = w.len();
        assert!(w_max_pow2 > 0.0 && w_min > 0.0 && w_min < w_max_pow2);
        let out_bits = 46u32.min(56u32.saturating_sub(y_int_bits));
        assert!(out_bits >= fy && out_bits >= 20, "rsqrt_exp_zm_ext2: out_bits={out_bits}, fy={fy}, y_int={y_int_bits}");

        let mut seed_acc = Au2Ext::zeros(n);
        let mut cur_w = w.clone();
        let mut cur_fw = fw;
        let mut cur_width = w_max_pow2;
        let mut cur_vb = w_val_bits;
        let mut is_first = true;
        const KBITS: usize = 12;
        const K: usize = 1 << KBITS;
        const B_CUT: usize = 7;

        loop {
            let h = cur_width / K as f64;
            let h_neg_log2 = (-h.log2()).round() as i32;
            if cur_fw as i32 - h_neg_log2 < 8 {
                let lift = (h_neg_log2 + 8 - cur_fw as i32) as u32;
                let sf = ZmExt2::from_i128(1i128 << lift);
                cur_w = cur_w.scale(sf);
                cur_fw += lift;
                cur_vb += lift;
            }
            let frac_bits = ((cur_fw as i32 - h_neg_log2).min(10).min((out_bits as usize / 2) as i32)) as usize;
            let is_last = if is_first { w_min >= 4.0 * h } else { w_min >= 2.01 * h };
            if is_last {
                let x_min = if is_first { -4.0 * h } else { -2.0 * h };
                let floor_mul = if is_first { 2.0 } else { 1.0 };
                let mut tab = VecSplineTable::from_fn(KBITS, frac_bits, 2, out_bits, x_min, cur_width, move |x| 1.0 / x.max(floor_mul * h).sqrt());
                if !is_first {
                    for j in 0..=2 {
                        for b in 0..=3 {
                            tab.c[j][b] = 0;
                        }
                    }
                }
                let tables = [tab];
                let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: cur_fw, val_bits: cur_vb.min(58) };
                let seed_k = self.spline_v2_ext2(&spec, &cur_w.to_au2_ext());
                seed_acc = seed_acc.add(&seed_k);
                break;
            } else {
                let x_min = -4.0 * h;
                let mut tab = VecSplineTable::from_fn(KBITS, frac_bits, 2, out_bits, x_min, cur_width, move |x| 1.0 / x.max(1.5 * h).sqrt());
                for j in 0..=2 {
                    for b in 0..B_CUT {
                        tab.c[j][b] = 0;
                    }
                }
                let tables = [tab];
                let spec = SplineSpec { tables: &tables, tab_of: None, in_frac: cur_fw, val_bits: cur_vb.min(58) };
                let (seed_k, is_lo) = self.spline_v2_with_flag_ext2(&spec, &cur_w.to_au2_ext(), B_CUT);
                seed_acc = seed_acc.add(&seed_k);
                let is_lo_w: AwExt2 = (&is_lo).into();
                cur_w = self.mul_a::<ZmExt2>(&is_lo_w, &cur_w);
                cur_width = 4.0 * h;
                cur_vb = ((cur_fw as i32) + (cur_width.log2().ceil() as i32) + 1).clamp(2, 58) as u32;
                is_first = false;
            }
        }

        let mut y: AwExt2 = if out_bits == fy {
            (&seed_acc).into()
        } else {
            (&self.trunc_rns_ext2(&seed_acc, out_bits + y_int_bits, out_bits - fy, None)).into()
        };

        let wn = if fw > fwn {
            ZmExt2::trunc_w(self, w, w_val_bits, fw - fwn, None)
        } else if fw < fwn {
            w.scale(ZmExt2::from_i128(1i128 << (fwn - fw)))
        } else {
            w.clone()
        };
        let fs = 56u32.saturating_sub(fwn).min(56u32.saturating_sub(fy + y_int_bits)).min(2 * fy);
        for _ in 0..2 {
            let sq = self.square_a::<ZmExt2>(&y);
            let sq = if 2 * fy > fs { ZmExt2::trunc_w(self, &sq, 2 * fy + 2 * y_int_bits + 1, 2 * fy - fs, None) } else { sq };
            let pr = self.mul_a::<ZmExt2>(&wn, &sq);
            let pr = ZmExt2::trunc_w(self, &pr, fwn + fs + 2, fwn, None);
            let t = self.add_const_a::<ZmExt2>(&pr.neg(), ZmExt2::from_i128(3i128 << fs));
            let yt = self.mul_a::<ZmExt2>(&y, &t);
            y = ZmExt2::trunc_w(self, &yt, fy + fs + y_int_bits + 2, fs + 1, None);
        }
        y
    }

    pub(super) fn deal2_dealer_ext2<F: Fld>(&self, a: usize, b: usize, c: u64, vals: &[u64], off: &mut Vec<u64>) {
        let nd = vals.len();
        let sa = F::rands(&mut self.ps(a, &format!("rs2e/deal/{}", F::TAG), c), nd);
        let mut mu = self.ps(a, &format!("rs2e/dmac/{}", F::TAG), c);
        let mu0 = F::rands(&mut mu, nd);
        let mu1 = F::rands(&mut mu, nd);
        let kd0 = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        let kd1 = F::add(self.dkf1::<F>(a), self.dkf1::<F>(b));
        off.extend(F::vsub(vals, &sa));
        off.extend(vals.iter().zip(&mu0).map(|(&v, &u)| F::sub(F::mul(kd0, v), u)));
        off.extend(vals.iter().zip(&mu1).map(|(&v, &u)| F::sub(F::mul(kd1, v), u)));
    }

    pub(super) fn deal2_eval_ext2<F: Fld>(&self, d: usize, c: u64, nd: usize, msg: &[u64], pos: &mut usize) -> (Au, Vec<u64>) {
        let seeded = self.id == (d + 2) % 3;
        let (sh, base0, base1) = if seeded {
            let sh = F::rands(&mut self.ps(d, &format!("rs2e/deal/{}", F::TAG), c), nd);
            let mut mu = self.ps(d, &format!("rs2e/dmac/{}", F::TAG), c);
            (sh, F::rands(&mut mu, nd), F::rands(&mut mu, nd))
        } else {
            let v = msg[*pos..*pos + nd].to_vec();
            let m0 = msg[*pos + nd..*pos + 2 * nd].to_vec();
            let m1 = msg[*pos + 2 * nd..*pos + 3 * nd].to_vec();
            *pos += 3 * nd;
            (v, m0, m1)
        };
        let (kd0, kd1) = (self.dkf::<F>(d), self.dkf1::<F>(d));
        let m0 = base0.iter().zip(&sh).map(|(&u, &v)| F::add(u, F::mul(kd0, v))).collect();
        let m1 = base1.iter().zip(&sh).map(|(&u, &v)| F::add(u, F::mul(kd1, v))).collect();
        (Au { v: sh, m: m0 }, m1)
    }

    /// The spline's independent check steps in three rounds instead of one per step: the pair openings `opens`
    /// (`(d, w, mac_checked)`: `w` opened between `d`'s evaluators, its MACs recorded for the next flush when
    /// `mac_checked`) and the dealt batch-zero checks `bzs` (`(batch, known, known shares at a')`, square tuples from
    /// `dealer`). Round 1 (offline): every check's square tuples. Round 2: every opening half, every batched square
    /// opening with its coin words, every dealer hand-over. Round 3: every zero test, which needs round 2's coins. Each
    /// value is opened, recorded and zero-tested exactly as in its own sequential run; the call and hand-over counters
    /// are drawn in the sequential order (call, batch-opening hand-over, zero-test call, its hand-over), so pads, coins
    /// and zero-test dealers are the sequential ones.
    fn spline_checks_ext2(&mut self, opens: &[(usize, Au2Ext, bool)], dealer: usize, bzs: &[(&BatchExt, usize, Option<(Vec<u64>, Vec<u64>)>)]) {
        assert!(bzs.is_empty() || !self.dealer_free, "spline_checks_ext2 batches dealt square tuples only");
        let me = self.id;
        struct Bz {
            c: u64,
            t: usize,
            a1: usize,
            b1: usize,
            hc_bo: u64,
            zd: usize,
            hc_zt: u64,
        }
        let runs: Vec<Bz> = bzs
            .iter()
            .map(|_| {
                let (c, t, a1, b1) = self.begin(Some(dealer));
                let hc_bo = self.next_hand();
                let (_, zd, _, _) = self.begin(None);
                let hc_zt = self.next_hand();
                Bz { c, t, a1, b1, hc_bo, zd, hc_zt }
            })
            .collect();

        // ---- round 1 (offline): the dealer's square tuples to b' ----
        let mut deal = RoundFrames::default();
        let mut dealt_at = Vec::with_capacity(bzs.len());
        let mut coins_t = Vec::with_capacity(bzs.len());
        for (r, &(bt, _, _)) in runs.iter().zip(bzs) {
            let (m, nw) = (bt.sq.len(), bt.lin.len());
            if me == r.t {
                let w = coin_words(&mut Stream::new(&self.pair[r.b1], "rs2e/bcoin", r.c));
                let (gp, gq) = batch_coins(&w, r.c, nw);
                let mut off = Vec::with_capacity(2 * (2 * m + 3));
                self.deal_batch_sq_ext2::<FP>(r.a1, r.b1, r.c, &batch_omega(bt, &gp, false), &mut off);
                self.deal_batch_sq_ext2::<FQ>(r.a1, r.b1, r.c, &batch_omega(bt, &gq, true), &mut off);
                self.dealt_elements.fetch_add((2 * (m + 1)) as u64, std::sync::atomic::Ordering::Relaxed);
                deal.send(r.b1, enc_u64(&off));
                coins_t.push(Some((gp, gq)));
                dealt_at.push(None);
            } else {
                coins_t.push(None);
                dealt_at.push((me == r.b1).then(|| deal.expect(r.t)));
            }
        }
        let mut dealt = self.net.exchange_frames(deal, Traffic::Offline);

        // ---- round 2: opening halves, batched square openings with their coin words, dealer hand-overs ----
        let mut on = RoundFrames::default();
        let mut open_at = Vec::with_capacity(opens.len());
        for (d, w, _) in opens {
            let (a, b) = ((d + 1) % 3, (d + 2) % 3);
            if me == *d {
                open_at.push(None);
                continue;
            }
            let other = if me == a { b } else { a };
            let mut mine = w.p.v.clone();
            mine.extend_from_slice(&w.q.v);
            on.send(other, enc_u64(&mine));
            open_at.push(Some(on.expect(other)));
        }
        type SqPlane = (Vec<u64>, Vec<u64>, Vec<u64>, u64, u64, u64);
        struct Eval {
            p: SqPlane,
            q: SqPlane,
            mine: [u64; 2],
            xma: Au2Ext,
            own: [Vec<u64>; 2],
            fd_at: (usize, usize),
            th_at: (usize, usize),
        }
        let mut evals: Vec<Option<Eval>> = Vec::with_capacity(bzs.len());
        for (k, (r, (bt, known, kv))) in runs.iter().zip(bzs).enumerate() {
            let m = bt.sq.len();
            if me == r.t {
                let (to_a, to_b) = self.batch_open_dealer_msgs_ext2(r.a1, r.b1, &bt.sq, *known, r.hc_bo);
                on.send(r.a1, to_a);
                on.send(r.b1, to_b);
                evals.push(None);
                continue;
            }
            let lead = me == r.a1;
            let msg = match dealt_at[k] {
                None => Vec::new(),
                Some(at) => {
                    let v = wire_value(dec_words(&dealt.take(at)));
                    check_layout(&v, &[(2 * m + 3, P61), (2 * m + 3, M61)], "ext2 batched square tuples");
                    v
                }
            };
            let mut pos = 0;
            let p = self.recv_batch_sq_ext2::<FP>(r.t, r.c, m, &msg, &mut pos);
            let q = self.recv_batch_sq_ext2::<FQ>(r.t, r.c, m, &msg, &mut pos);
            assert_eq!(pos, msg.len());
            let mine = if lead { [0, 0] } else { coin_words(&mut Stream::new(&self.pair[r.t], "rs2e/bcoin", r.c)) };
            let xma = Au2Ext {
                p: Au { v: FP::vsub(&bt.sq.p.v, &p.0), m: FP::vsub(&bt.sq.p.m, &p.1) },
                q: Au { v: FQ::vsub(&bt.sq.q.v, &q.0), m: FQ::vsub(&bt.sq.q.m, &q.1) },
                p_m1: FP::vsub(&bt.sq.p_m1, &p.2),
                q_m1: FQ::vsub(&bt.sq.q_m1, &q.2),
            };
            let (send, own) = self.batch_open_send_ext2(r.t, &xma, *known, kv.as_ref(), &mine, bt.open_tamper, r.hc_bo);
            let other = if lead { r.b1 } else { r.a1 };
            on.send(other, enc_u64(&send));
            let fd_at = on.expect(r.t);
            let th_at = on.expect(other);
            evals.push(Some(Eval { p, q, mine, xma, own, fd_at, th_at }));
        }
        let mut got = self.net.exchange_frames(on, Traffic::Online);

        for ((d, w, mac_checked), at) in opens.iter().zip(open_at) {
            let Some(at) = at else { continue };
            let n = w.len();
            let th = wire_value(dec_words(&got.take(at)));
            check_layout(&th, &[(n, P61), (n, M61)], "ext2 pair opening half");
            let op = FP::vadd(&w.p.v, &th[..n]);
            let oq = FQ::vadd(&w.q.v, &th[n..]);
            let bk = self.checks.mac;
            self.checks.mac = bk && *mac_checked;
            self.record_p_ext2(*d, &op, &w.p.m, &w.p_m1);
            self.record_q_ext2(*d, &oq, &w.q.m, &w.q_m1);
            self.checks.mac = bk;
        }
        let mut zs = Vec::with_capacity(bzs.len());
        for ((r, (bt, known, _)), (ev, g)) in runs.iter().zip(bzs).zip(evals.into_iter().zip(coins_t)) {
            let nw = bt.lin.len();
            let Some(ev) = ev else {
                let (gp, gq) = g.expect("the dealer's coins");
                zs.push(comb2_ext(&bt.lin, &gp, &gq));
                continue;
            };
            let lead = me == r.a1;
            let (fd, th) = (got.take(ev.fd_at), got.take(ev.th_at));
            let (ep, mep0, mep1, eq, meq0, meq1, ex) = self.batch_open_finish_ext2(r.t, &ev.xma, *known, r.hc_bo, ev.own, &fd, &th, ev.mine.len());
            self.record_p_ext2(r.t, &ep, &mep0, &mep1);
            self.record_q_ext2(r.t, &eq, &meq0, &meq1);
            let w = if lead { [ex[0], ex[1]] } else { ev.mine };
            let (gp, gq) = batch_coins(&w, r.c, nw);
            let mut z = comb2_ext(&bt.lin, &gp, &gq);
            let (op, oq) = (batch_omega(bt, &gp, false), batch_omega(bt, &gq, true));
            let (pa, pm0, pm1, ps, pms0, pms1) = ev.p;
            let (qa, qm0, qm1, qs, qms0, qms1) = ev.q;
            let (vp, mp0, mp1) = self.batch_sq_plane_ext2::<FP>(r.t, lead, &op, &ep, &pa, &pm0, &pm1, ps, pms0, pms1);
            let (vq, mq0, mq1) = self.batch_sq_plane_ext2::<FQ>(r.t, lead, &oq, &eq, &qa, &qm0, &qm1, qs, qms0, qms1);
            z.p.v[0] = FP::add(z.p.v[0], vp);
            z.p.m[0] = FP::add(z.p.m[0], mp0);
            z.p_m1[0] = FP::add(z.p_m1[0], mp1);
            z.q.v[0] = FQ::add(z.q.v[0], vq);
            z.q.m[0] = FQ::add(z.q.m[0], mq0);
            z.q_m1[0] = FQ::add(z.q_m1[0], mq1);
            zs.push(z);
        }

        // ---- round 3: the zero tests ----
        let mut zt = RoundFrames::default();
        let mut zt_at = Vec::with_capacity(zs.len());
        for (r, z) in runs.iter().zip(&zs) {
            let (za, zb) = ((r.zd + 1) % 3, (r.zd + 2) % 3);
            if me == r.zd {
                zt.send(za, enc_u64(&self.zero_test_msg_ext2(zb, r.hc_zt, z)));
                zt_at.push(None);
            } else {
                zt_at.push((me == za).then(|| zt.expect(r.zd)));
            }
        }
        let mut zgot = self.net.exchange_frames(zt, Traffic::Online);
        for ((r, z), at) in runs.iter().zip(&zs).zip(zt_at) {
            if me != r.zd {
                let md = at.map(|at| zgot.take(at));
                self.zero_test_record_ext2(r.zd, r.hc_zt, z, md.as_deref());
            }
        }
    }

    fn batch_zero2_ext2(&mut self, bt: &BatchExt, dealer: usize, known: usize, kv: Option<(Vec<u64>, Vec<u64>)>) {
        let nw = bt.lin.len();
        if self.dealer_free {
            let sq_aw: ring::AwExt2 = (&bt.sq).into();
            let sq2 = self.square_a::<ring::ZmExt2>(&sq_aw).to_au2_ext();
            let mut w = bt.lin.clone();
            for (j, (&k, &cf)) in bt.tgt.iter().zip(&bt.coef).enumerate() {
                let (cp, cq) = (FP::from_i128(cf as i128), FQ::from_i128(cf as i128));
                w.p.v[k] = FP::add(w.p.v[k], FP::mul(cp, sq2.p.v[j]));
                w.p.m[k] = FP::add(w.p.m[k], FP::mul(cp, sq2.p.m[j]));
                w.p_m1[k] = FP::add(w.p_m1[k], FP::mul(cp, sq2.p_m1[j]));
                w.q.v[k] = FQ::add(w.q.v[k], FQ::mul(cq, sq2.q.v[j]));
                w.q.m[k] = FQ::add(w.q.m[k], FQ::mul(cq, sq2.q.m[j]));
                w.q_m1[k] = FQ::add(w.q_m1[k], FQ::mul(cq, sq2.q_m1[j]));
            }
            let com = self.coin_commit("rs2e/df-batch");
            let cseed = self.coin_reveal(com, 2);
            let (gp, gq) = batch_coins(&cseed, self.call, nw);
            let z = comb2_ext(&w, &gp, &gq);
            self.zero_test2_ext2(&z);
            return;
        }
        self.spline_checks_ext2(&[], dealer, &[(bt, known, kv)]);
    }

    /// The dealer's hand-overs of a batched square opening: `(to a', to b')`.
    fn batch_open_dealer_msgs_ext2(&self, a1: usize, b1: usize, x: &Au2Ext, known: usize, hc: u64) -> (Vec<u8>, Vec<u8>) {
        let m = x.len();
        let mut to_a = Vec::with_capacity(2 * (3 * m - known));
        let mut to_b = Vec::with_capacity(2 * (m - known));
        for q in [false, true] {
            let tag = if q { "q" } else { "p" };
            let (xv, xm0, xm1) = if q { (&x.q.v, &x.q.m, &x.q_m1) } else { (&x.p.v, &x.p.m, &x.p_m1) };
            let pad = |j: usize, lbl: &str, len: usize| -> Vec<u64> {
                let mut st = Stream::new(&self.pair[j], &format!("rs2e/bo/{lbl}/{tag}"), hc);
                if q { FQ::rands(&mut st, len) } else { FP::rands(&mut st, len) }
            };
            let (ka, kb, kap0, kap1) = (pad(a1, "k", m - known), pad(b1, "k", m - known), pad(b1, "kap0", m), pad(b1, "kap1", m));
            let sub = |a: &[u64], b: &[u64]| if q { FQ::vsub(a, b) } else { FP::vsub(a, b) };
            to_a.extend(sub(&xv[known..], &kb));
            to_a.extend(sub(xm0, &kap0));
            to_a.extend(sub(xm1, &kap1));
            to_b.extend(sub(&xv[known..], &ka));
        }
        (enc_u64(&to_a), enc_u64(&to_b))
    }

    /// An evaluator's half of a batched square opening (padded past the first `known` entries), followed by `extra`;
    /// and its own unpadded shares per plane.
    #[allow(clippy::too_many_arguments)]
    fn batch_open_send_ext2(
        &mut self,
        t: usize,
        x: &Au2Ext,
        known: usize,
        kv: Option<&(Vec<u64>, Vec<u64>)>,
        extra: &[u64],
        open_tamper: Option<usize>,
        hc: u64,
    ) -> (Vec<u64>, [Vec<u64>; 2]) {
        let m = x.len();
        let lead = self.id == (t + 1) % 3;
        let mut send = Vec::with_capacity(2 * m + 2);
        let mut own = [Vec::new(), Vec::new()];
        for (pi, q) in [false, true].into_iter().enumerate() {
            let tag = if q { "q" } else { "p" };
            let xv = if q { &x.q.v } else { &x.p.v };
            let mut v = xv.clone();
            if lead && known > 0 {
                let kvv = kv.expect("the known shares at a'");
                let tv = if q { &kvv.1 } else { &kvv.0 };
                for j in 0..known {
                    v[j] = if q { FQ::add(v[j], tv[j]) } else { FP::add(v[j], tv[j]) };
                }
            }
            if let (true, false, Some(j)) = (lead, q, open_tamper) {
                if self.fire("rs_batch_open") {
                    v[j] = FP::sub(v[j], 2);
                }
            }
            let mut st = Stream::new(&self.pair[t], &format!("rs2e/bo/k/{tag}"), hc);
            let k = if q { FQ::rands(&mut st, m - known) } else { FP::rands(&mut st, m - known) };
            let mut sv = v[..known].to_vec();
            sv.extend((known..m).map(|j| if q { FQ::add(v[j], k[j - known]) } else { FP::add(v[j], k[j - known]) }));
            send.extend(sv);
            own[pi] = v;
        }
        send.extend_from_slice(extra);
        (send, own)
    }

    /// The opened values and MAC shares of a batched square opening from the dealer's hand-over `fd` and the other
    /// evaluator's half `th` (with its `extra_len` extra words, returned last).
    #[allow(clippy::type_complexity, clippy::too_many_arguments)]
    fn batch_open_finish_ext2(
        &self,
        t: usize,
        x: &Au2Ext,
        known: usize,
        hc: u64,
        own: [Vec<u64>; 2],
        fd: &[u8],
        th: &[u8],
        extra_len: usize,
    ) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let m = x.len();
        let lead = self.id == (t + 1) % 3;
        let (fd, th) = (wire_value(dec_words(fd)), wire_value(dec_words(th)));
        check_layout(&th, &[(m, P61), (m, M61), (extra_len, P61)], "ext2 batch opening half");
        let fdl = if lead { 3 * m - known } else { m - known };
        check_layout(&fd, &[(fdl, P61), (fdl, M61)], "ext2 batch opening hand-over");
        let mut out: Vec<Vec<u64>> = Vec::with_capacity(6);
        for (pi, q) in [false, true].into_iter().enumerate() {
            let tag = if q { "q" } else { "p" };
            let f = &fd[pi * fdl..(pi + 1) * fdl];
            let h = &th[pi * m..(pi + 1) * m];
            let add = |a: u64, b: u64| if q { FQ::add(a, b) } else { FP::add(a, b) };
            let e: Vec<u64> = (0..m).map(|j| { let s = add(own[pi][j], h[j]); if j < known { s } else { add(s, f[j - known]) } }).collect();
            let (xm0, xm1) = if q { (&x.q.m, &x.q_m1) } else { (&x.p.m, &x.p_m1) };
            let (me0, me1) = if lead {
                (
                    xm0.iter().zip(&f[m - known..2 * m - known]).map(|(&a, &b)| add(a, b)).collect::<Vec<u64>>(),
                    xm1.iter().zip(&f[2 * m - known..3 * m - known]).map(|(&a, &b)| add(a, b)).collect::<Vec<u64>>(),
                )
            } else {
                let mut st0 = Stream::new(&self.pair[t], &format!("rs2e/bo/kap0/{tag}"), hc);
                let mut st1 = Stream::new(&self.pair[t], &format!("rs2e/bo/kap1/{tag}"), hc);
                let kap0 = if q { FQ::rands(&mut st0, m) } else { FP::rands(&mut st0, m) };
                let kap1 = if q { FQ::rands(&mut st1, m) } else { FP::rands(&mut st1, m) };
                (
                    xm0.iter().zip(&kap0).map(|(&a, &b)| add(a, b)).collect(),
                    xm1.iter().zip(&kap1).map(|(&a, &b)| add(a, b)).collect(),
                )
            };
            out.push(e);
            out.push(me0);
            out.push(me1);
        }
        let ex = th[2 * m..].to_vec();
        (out[0].clone(), out[1].clone(), out[2].clone(), out[3].clone(), out[4].clone(), out[5].clone(), ex)
    }

    fn deal_batch_sq_ext2<F: Fld>(&mut self, a: usize, b: usize, c: u64, omega: &[u64], off: &mut Vec<u64>) -> u64 {
        let m = omega.len();
        let al_a = F::rands(&mut self.ps(a, &format!("rs2e/bsq/a/{}", F::TAG), c), m);
        let al_b = F::rands(&mut self.ps(b, &format!("rs2e/bsq/b/{}", F::TAG), c), m);
        let al = F::vadd(&al_a, &al_b);
        let mut s = omega.iter().zip(&al).fold(0u64, |acc, (&w, &x)| F::add(acc, F::mul(w, F::mul(x, x))));
        if F::TAG == "p" && self.fire("rs_sq_tuple") {
            s = F::add(s, TAMPER_DELTA);
        }
        let kd0 = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        let kd1 = F::add(self.dkf1::<F>(a), self.dkf1::<F>(b));
        let mut mu = self.ps(a, &format!("rs2e/bsq/mac/{}", F::TAG), c);
        let u0 = F::rands(&mut mu, m);
        let u1 = F::rands(&mut mu, m);
        off.extend(al.iter().zip(&u0).map(|(&x, &w)| F::sub(F::mul(kd0, x), w)));
        off.extend(al.iter().zip(&u1).map(|(&x, &w)| F::sub(F::mul(kd1, x), w)));
        let (s_a, mu_s0, mu_s1) = (F::rand(&mut mu), F::rand(&mut mu), F::rand(&mut mu));
        off.push(F::sub(s, s_a));
        off.push(F::sub(F::mul(kd0, s), mu_s0));
        off.push(F::sub(F::mul(kd1, s), mu_s1));
        s
    }

    #[allow(clippy::type_complexity)]
    fn recv_batch_sq_ext2<F: Fld>(&self, t: usize, c: u64, m: usize, msg: &[u64], pos: &mut usize) -> (Vec<u64>, Vec<u64>, Vec<u64>, u64, u64, u64) {
        let lead = self.id == (t + 1) % 3;
        let al = F::rands(&mut self.ps(t, &format!("rs2e/bsq/{}/{}", if lead { "a" } else { "b" }, F::TAG), c), m);
        let (kd0, kd1) = (self.dkf::<F>(t), self.dkf1::<F>(t));
        let (base0, base1, s, base_s0, base_s1) = if lead {
            let mut mu = self.ps(t, &format!("rs2e/bsq/mac/{}", F::TAG), c);
            let u0 = F::rands(&mut mu, m);
            let u1 = F::rands(&mut mu, m);
            let (s_a, mu_s0, mu_s1) = (F::rand(&mut mu), F::rand(&mut mu), F::rand(&mut mu));
            (u0, u1, s_a, mu_s0, mu_s1)
        } else {
            let v0 = msg[*pos..*pos + m].to_vec();
            let v1 = msg[*pos + m..*pos + 2 * m].to_vec();
            let (s_b, ms0, ms1) = (msg[*pos + 2 * m], msg[*pos + 2 * m + 1], msg[*pos + 2 * m + 2]);
            *pos += 2 * m + 3;
            (v0, v1, s_b, ms0, ms1)
        };
        let mal0 = base0.iter().zip(&al).map(|(&u, &x)| F::add(u, F::mul(kd0, x))).collect();
        let mal1 = base1.iter().zip(&al).map(|(&u, &x)| F::add(u, F::mul(kd1, x))).collect();
        (al, mal0, mal1, s, F::add(base_s0, F::mul(kd0, s)), F::add(base_s1, F::mul(kd1, s)))
    }

    #[allow(clippy::too_many_arguments)]
    fn batch_sq_plane_ext2<F: Fld>(
        &self,
        t: usize,
        lead: bool,
        omega: &[u64],
        e: &[u64],
        al: &[u64],
        mal0: &[u64],
        mal1: &[u64],
        s: u64,
        ms0: u64,
        ms1: u64,
    ) -> (u64, u64, u64) {
        let (k0, k1) = (self.kpf::<F>(t), self.kpf1::<F>(t));
        let (mut v, mut m0, mut m1) = (s, ms0, ms1);
        for j in 0..e.len() {
            let ee = F::mul(e[j], e[j]);
            let te = F::mul(omega[j], F::add(e[j], e[j]));
            if lead {
                v = F::add(v, F::mul(omega[j], ee));
            }
            v = F::add(v, F::mul(te, al[j]));
            m0 = F::add(m0, F::add(F::mul(F::mul(omega[j], k0), ee), F::mul(te, mal0[j])));
            m1 = F::add(m1, F::add(F::mul(F::mul(omega[j], k1), ee), F::mul(te, mal1[j])));
        }
        (v, m0, m1)
    }

    /// MAC-only zero test of an `Au2Ext` value under `Ext2(p61) x Ext2(m61)` MACs.
    pub(super) fn zero_test2_ext2(&mut self, w: &Au2Ext) {
        let (_c, d, a, b) = self.begin(None);
        let hc = self.next_hand();
        if self.id == d {
            let msg = self.zero_test_msg_ext2(b, hc, w);
            self.net.exchange(vec![(a, enc_u64(&msg))], &[], Traffic::Online);
            return;
        }
        let md = (self.id == a).then(|| self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
        self.zero_test_record_ext2(d, hc, w, md.as_deref());
    }

    /// The zero-test dealer's padded MAC shares of `w` for `a` (pads from the dealer's seed with `b`).
    fn zero_test_msg_ext2(&self, b: usize, hc: u64, w: &Au2Ext) -> Vec<u64> {
        let n = w.len();
        let mut s = Stream::new(&self.pair[b], "rs2e/zt", hc);
        let (kp0, kq0, kp1, kq1) = (FP::rands(&mut s, n), FQ::rands(&mut s, n), FP::rands(&mut s, n), FQ::rands(&mut s, n));
        let mut msg = FP::vsub(&w.p.m, &kp0);
        msg.extend(FQ::vsub(&w.q.m, &kq0));
        msg.extend(FP::vsub(&w.p_m1, &kp1));
        msg.extend(FQ::vsub(&w.q_m1, &kq1));
        msg
    }

    /// An evaluator of a zero test with dealer `d`: `a` adds the dealer's hand-over `md`, `b` (`md = None`) the pads,
    /// and both record the MAC sums for the next flush.
    fn zero_test_record_ext2(&mut self, d: usize, hc: u64, w: &Au2Ext, md: Option<&[u8]>) {
        let n = w.len();
        let (mp0, mq0, mp1, mq1) = if let Some(md) = md {
            let md = wire_value(dec_words(md));
            check_layout(&md, &[(n, P61), (n, M61), (n, P61), (n, M61)], "ext2 zero-test hand-over");
            (
                FP::vadd(&w.p.m, &md[..n]),
                FQ::vadd(&w.q.m, &md[n..2 * n]),
                FP::vadd(&w.p_m1, &md[2 * n..3 * n]),
                FQ::vadd(&w.q_m1, &md[3 * n..4 * n]),
            )
        } else {
            let mut s = Stream::new(&self.pair[d], "rs2e/zt", hc);
            let (kp0, kq0, kp1, kq1) = (FP::rands(&mut s, n), FQ::rands(&mut s, n), FP::rands(&mut s, n), FQ::rands(&mut s, n));
            (FP::vadd(&w.p.m, &kp0), FQ::vadd(&w.q.m, &kq0), FP::vadd(&w.p_m1, &kp1), FQ::vadd(&w.q_m1, &kq1))
        };
        self.record_test_f_ext2::<FP>(d, &mp0, &mp1);
        self.record_test_f_ext2::<FQ>(d, &mq0, &mq1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("rns-spline/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    #[derive(Clone, Copy, Default)]
    struct Cfg {
        /// (tamper class, custodian; `3`: every custodian carries it and the one in the role acts)
        tamper: Option<(&'static str, usize)>,
        weaken_bind: bool,
        weaken_mac: bool,
        weaken_bits: bool,
        weaken_range: bool,
        cubic: bool,
        /// Every batch coin `1`: the weakened checker for deviations aimed at the batching.
        fixed_coins: bool,
        /// Keys with eight slots per leaf (deviations that move a point inside a leaf).
        leaf8: bool,
    }

    /// An owned `SplineSpec`, with `spline_to_v2`'s `(out_frac, out_int_bits)` when the output is truncated.
    #[derive(Clone)]
    struct Spec {
        tables: Vec<VecSplineTable>,
        tab_of: Option<Vec<u16>>,
        in_frac: u32,
        val_bits: u32,
        to: Option<(u32, u32)>,
    }

    impl Spec {
        fn one(t: VecSplineTable, in_frac: u32, val_bits: u32) -> Self {
            Self { tables: vec![t], tab_of: None, in_frac, val_bits, to: None }
        }
        fn shift(&self) -> u32 {
            let tf = (-(self.tables[0].tick().log2())).round() as u32;
            self.in_frac - tf
        }
        fn xmin_ticks(&self) -> i128 {
            (self.tables[0].x_min / self.tables[0].tick()).round() as i128
        }
    }

    #[derive(Clone, Debug, PartialEq)]
    enum Outcome {
        Abort,
        /// Both openers opened these integers (CRT lift of the two planes); `mac_ok`: the output wire's MACs are
        /// consistent in both planes (`sum m = Delta sum v`, from all three custodians' shares); `call`: the spline's
        /// call index.
        Out { y: Vec<i128>, mac_ok: bool, call: u64 },
        Disagree,
    }

    impl Outcome {
        fn ys(&self) -> &[i128] {
            match self {
                Outcome::Out { y, .. } => y,
                o => panic!("expected an output, got {o:?}"),
            }
        }
    }

    type Shares = (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>);
    type Trial = Option<(u64, Option<(Vec<u64>, Vec<u64>)>, Shares)>;

    /// Per trial: one spline call on the trial's inputs (a pair value of custodians 1 and 2), then an opening of the
    /// output to custodians 0 and 1 (MAC-checked in both planes) and a flush.
    fn run(tag: &str, cfg: Cfg, spec: &Spec, trials: &[Vec<i128>]) -> Vec<Outcome> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("rns-spline-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let trials = trials.to_vec();
                let tag = tag.to_string();
                let spec = spec.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    p.checks.bind = !cfg.weaken_bind;
                    p.checks.mac = !cfg.weaken_mac;
                    p.checks.bits = !cfg.weaken_bits;
                    p.checks.range = !cfg.weaken_range;
                    FIXED_COINS.with(|f| f.set(cfg.fixed_coins));
                    LEAF8.with(|f| f.set(cfg.leaf8));
                    if let Some((class, who)) = cfg.tamper {
                        if who == id || who == 3 {
                            p.tamper = Some(class.into());
                        }
                    }
                    let sp = SplineSpec { tables: &spec.tables, tab_of: spec.tab_of.as_deref(), in_frac: spec.in_frac, val_bits: spec.val_bits };
                    let pc = if cfg.cubic { PointCheck::Cubic } else { PointCheck::Hint };
                    let out: Vec<Trial> = trials
                        .iter()
                        .map(|xs| {
                            p.tamper_fired = false;
                            let call = p.call;
                            catch_unwind(AssertUnwindSafe(|| {
                                let xa = p.pair_value(1, 2, xs);
                                let y = match spec.to {
                                    None => p.spline_rns(&sp, &xa, pc),
                                    Some((of, oi)) => {
                                        assert_eq!(pc, PointCheck::Hint);
                                        p.spline_to_v2(&sp, &xa, of, oi)
                                    }
                                };
                                let (zp, mzp, zq, mzq) = p.open2(2, &y);
                                if p.id != 2 {
                                    p.record(2, &zp, &mzp);
                                    p.record_q(2, &zq, &mzq);
                                }
                                p.flush();
                                (call, if p.id != 2 { Some((zp, zq)) } else { None }, (y.p.v, y.p.m, y.q.v, y.q.m))
                            }))
                            .ok()
                        })
                        .collect();
                    (out, p.dk, p.dk_q)
                })
            })
            .collect();
        let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        let pinv = p61_inv_mod_m61();
        // `Delta_i` from a custodian that holds it (`i + 1`), per plane.
        let dp = (0..3).fold(0u64, |acc, i| FP::add(acc, per[(i + 1) % 3].1[i]));
        let dq = (0..3).fold(0u64, |acc, i| FQ::add(acc, per[(i + 1) % 3].2[i]));
        (0..trials.len())
            .map(|k| match (&per[0].0[k], &per[1].0[k], &per[2].0[k]) {
                (Some(r0), Some(r1), Some(r2)) => {
                    let (o0, o1) = (r0.1.as_ref().unwrap(), r1.1.as_ref().unwrap());
                    if o0 != o1 {
                        return Outcome::Disagree;
                    }
                    let n = o0.0.len();
                    let sh = [&r0.2, &r1.2, &r2.2];
                    let mac_ok = (0..n).all(|i| {
                        let (vp, mp, vq, mq) = sh.iter().fold((0u64, 0u64, 0u64, 0u64), |acc, s| (FP::add(acc.0, s.0[i]), FP::add(acc.1, s.1[i]), FQ::add(acc.2, s.2[i]), FQ::add(acc.3, s.3[i])));
                        mp == FP::mul(dp, vp) && mq == FQ::mul(dq, vq)
                    });
                    Outcome::Out { y: (0..n).map(|i| crt_centered(o0.0[i], o0.1[i], pinv)).collect(), mac_ok, call: r0.0 }
                }
                _ => Outcome::Abort,
            })
            .collect()
    }

    /// The masks the pairs expand for call `c`, per pair in [`PAIRS`] order: `(r, q)` per element.
    fn masks(tag: &str, c: u64, n: usize, spec: &Spec) -> [Vec<(i128, i128)>; 3] {
        let s = spec.shift();
        PAIRS.map(|(i, j)| {
            let mut st = Stream::new(&seed(tag, i, j), "rns/mask", c);
            (0..n)
                .map(|_| {
                    let w = st.u128();
                    if s >= 1 {
                        let m = pair_mask(w, &RnsTruncParams::deployed(spec.val_bits, s));
                        (m.r, m.q)
                    } else {
                        let w = (w & ((1u128 << MASK_BITS) - 1)) as i128;
                        (w, w)
                    }
                })
                .collect()
        })
    }

    fn eval(t: &VecSplineTable, b: i128, dx: i128) -> i128 {
        fp_signed(t.eval_bucket_fp61(b.rem_euclid(t.buckets() as i128) as usize, dx as i64))
    }

    /// Per element of the spline call `c`: `tr` (the table input, modulo `2^R`), the pair-seeded `r_low`, the two
    /// candidates `[p_b(o), p_(b+1)(o - 2^F)]`, and the predicted output (`p_(b+1)` exactly when `o + r_low >= 2^F`).
    fn predict(tag: &str, c: u64, spec: &Spec, xs: &[i128]) -> Vec<(i128, i128, [i128; 2], i128)> {
        let n = xs.len();
        let ms = masks(tag, c, n, spec);
        let s = spec.shift();
        let d = (c % 3) as usize;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let t0 = &spec.tables[0];
        let (fb, rb) = (t0.frac_bits as u32, t0.ring_bits() as u32);
        let h = 1i128 << fb;
        (0..n)
            .map(|k| {
                let t = if s >= 1 {
                    let rho: i128 = ms.iter().map(|m| m[k].0 - (m[k].1 << s)).sum();
                    (xs[k] + rho + (1i128 << (s - 1))) >> s
                } else {
                    xs[k]
                };
                let tr = (t - spec.xmin_ticks()).rem_euclid(1i128 << rb);
                let rlow = (ms[pidx(d, a)][k].1 + ms[pidx(d, b)][k].1).rem_euclid(h);
                let tab = &spec.tables[spec.tab_of.as_ref().map(|v| v[k] as usize).unwrap_or(0)];
                let (bk, o) = (tr >> fb, tr & (h - 1));
                let cand = [eval(tab, bk, o), eval(tab, bk + 1, o - h)];
                (tr, rlow, cand, if o + rlow >= h { cand[1] } else { cand[0] })
            })
            .collect()
    }

    /// `f(x) = x^3` for `x > 0`, `0` below (vgates' spline test table): 64 buckets, 16 fraction bits, degree 2, `Q46`,
    /// on `[-4, 4)`, tick `2^-19`.
    fn steep_table() -> VecSplineTable {
        VecSplineTable::from_fn(6, 16, 2, 46, -4.0, 8.0, |x: f64| if x > 0.0 { x * x * x } else { 0.0 })
    }

    /// Flat (`f = 0`) and steep inputs in ticks of `2^-19`, and window points with a margin of four ticks.
    const X_FLAT: i128 = -(2i128 << 19) + 12_345;
    const X_STEEP: i128 = (2i128 << 19) + 12_345;
    const XS_TICKS: [i128; 8] = [X_FLAT, X_STEEP, 0, 1, (4i128 << 19) - 5 - (1 << 16), -(4i128 << 19) + 4, (1i128 << 19) + (1 << 16) - 1, (3i128 << 19) + 77];

    /// Honest runs, both point checks, shift `0` (input already in ticks) and shift `4`: every output is exactly the
    /// predicted table evaluation, the same integer in both planes (the CRT lift of the opened planes is that
    /// integer), with consistent MACs; and it is one of the two table evaluations `p_b(o)`, `p_(b+1)(o - 2^F)`.
    #[test]
    fn honest_outputs_are_the_predicted_table_value_in_both_planes() {
        for cubic in [false, true] {
            for (s, in_frac) in [(0u32, 19u32), (4, 23)] {
                let spec = Spec::one(steep_table(), in_frac, 21 + s);
                let trials: Vec<Vec<i128>> = (0..6).map(|r| XS_TICKS.iter().map(|&x| (x << s) + if s > 0 { (r * 5 - 7) as i128 } else { 0 }).collect()).collect();
                let tag = format!("honest-{cubic}-{s}");
                let out = run(&tag, Cfg { cubic, ..Default::default() }, &spec, &trials);
                let (mut hi, mut tot) = (0, 0);
                for (o, xs) in out.iter().zip(&trials) {
                    let Outcome::Out { y, mac_ok, call } = o else { panic!("honest run did not complete: {o:?}") };
                    assert!(mac_ok, "honest output MACs");
                    for (k, (&yk, pr)) in y.iter().zip(predict(&tag, *call, &spec, xs)).enumerate() {
                        assert!(pr.0 < (1i128 << 22) - (1 << 16), "input {k} outside the window");
                        assert_eq!(yk, pr.3, "cubic {cubic} shift {s} element {k}: output is not the predicted table value");
                        assert!(pr.2.contains(&yk));
                        hi += (yk == pr.2[1] && pr.2[0] != pr.2[1]) as usize;
                        tot += 1;
                    }
                }
                eprintln!("spline_v2 honest (cubic {cubic}, shift {s}): {tot} outputs exact, {hi} of them bucket b + 1");
            }
        }
    }

    /// A one-tick table (`F = 0`, as `sarvam_moe_3proc::gates::int_table`) is read at `tr` exactly: with shift `0` the
    /// output is `f(v)`, with shift `9` it is `f(t)` for the truncation `t` of the opening.
    #[test]
    fn one_tick_tables_are_read_exactly() {
        let (t, f) = one_tick_table();
        for s in [0u32, 9] {
            let spec = Spec::one(t.clone(), s, 12 + s);
            let xs: Vec<i128> = [-2040i128, -1, 0, 4, 5, 6, 2000, 2040].iter().map(|&y| (y << s) + if s > 0 { 300 } else { 0 }).collect();
            let tag = format!("onetick-{s}");
            let out = run(&tag, Cfg::default(), &spec, &[xs.clone(), xs.clone()]);
            for o in &out {
                let Outcome::Out { y, mac_ok, call } = o else { panic!("{o:?}") };
                assert!(mac_ok);
                for (k, (&yk, pr)) in y.iter().zip(predict(&tag, *call, &spec, &xs)).enumerate() {
                    let tr = pr.0;
                    assert_eq!(pr.1, 0, "F = 0 has no low part");
                    assert_eq!(yk, f(tr as i64 - 2048) as i128, "element {k}: not f(tr)");
                    if s == 0 {
                        assert_eq!(tr - 2048, xs[k], "shift 0 reads the input itself");
                    } else {
                        let e = ((tr - 2048) << s) - xs[k];
                        assert!(e > -(2i128 << s) && e < (2i128 << s), "element {k}: truncation error {e}");
                    }
                }
            }
        }
    }

    /// Every table, `tab_of` and input scale of the Bonsai block, as `layer.rs` builds them (`Plan::new`, the `sto` and
    /// `rsqrt_wide` call sites; restated here because this module is also compiled into binaries without `layer.rs`),
    /// with in-window test points (in input units).
    fn block_sites() -> Vec<(&'static str, Spec, Vec<f64>)> {
        // layer.rs: FN, FQ, FROT, FCW, FDW; model.rs: silu, sigmoid, softplus.
        const FN: u32 = 16;
        const LFQ: u32 = 16;
        const FROT: u32 = 5;
        const FCW: u32 = 12;
        const FDW: u32 = 16;
        let silu = |x: f64| x / (1.0 + (-x).exp());
        let sigmoid = |x: f64| 1.0 / (1.0 + (-x).exp());
        let softplus = |x: f64| if x > 20.0 { x } else { x.exp().ln_1p() };
        let gt = |al: f64, dt: f64| VecSplineTable::quad256(-32.0, 64.0, move |a| -al.exp() * softplus(a + dt));
        // `RsqrtSite::new(W, fw, w_val_bits, ..)`: the seed table `quad256(-W/64, W, 1 / sqrt(max(w, W/64)))`.
        let rsq = |w: f64, fw: u32, vb: u32| {
            let floor = w / 64.0;
            (VecSplineTable::quad256(-floor, w, move |v: f64| 1.0 / v.max(floor).sqrt()), fw, vb)
        };
        let rs = [rsq(4.0, 48, 51), rsq(4096.0, 32, 45), rsq(128.0, 44, 52), rsq(2048.0, 40, 52)];
        let cfrac = FN + FROT + LFQ + FCW;
        let mut sites: Vec<(&'static str, Spec, Vec<f64>)> = vec![
            ("silu64 conv", Spec::one(VecSplineTable::quad256(-64.0, 128.0, silu), cfrac, cfrac + 6), vec![-50.0, -3.3, 0.01, 7.5, 40.0]),
            ("silu64 z", Spec::one(VecSplineTable::quad256(-64.0, 128.0, silu), FN + FROT + LFQ, FN + FROT + LFQ + 6), vec![-20.0, 0.7, 13.0]),
            ("silu16", Spec::one(VecSplineTable::quad256(-16.0, 32.0, silu), FN + FROT + LFQ, FN + FROT + LFQ + 4), vec![-9.0, -0.2, 3.1, 14.0]),
            ("sigmoid", Spec::one(VecSplineTable::quad256(-32.0, 64.0, sigmoid), FN + FDW, FN + FDW + 5), vec![-17.0, 0.0, 2.5, 25.0]),
            ("gates", Spec { tables: vec![gt(0.3, -1.0), gt(-1.2, 0.5), gt(1.9, 2.0)], tab_of: Some(vec![0, 1, 2, 0, 1, 2]), in_frac: FN + FDW, val_bits: FN + FDW + 5, to: None }, vec![-5.0, -0.4, 1.2, 9.0, 20.0, -25.0]),
            ("exp", Spec::one(VecSplineTable::from_fn(12, 10, 2, 46, -1023.5, 1024.0, |x: f64| x.exp()), 23, 33), vec![-1000.0, -60.5, -3.25, -0.01, 0.2]),
        ];
        for (k, (t, fw, vb)) in rs.iter().enumerate() {
            let w = t.width;
            sites.push((["rsqrt in", "rsqrt qk", "rsqrt g", "rsqrt post"][k], Spec::one(t.clone(), *fw, *vb), vec![w / 200.0, w / 7.0, w / 2.0, w * 0.9]));
        }
        sites
    }

    /// `sarvam_moe_3proc::gates::int_table`'s layout: one tick per bucket (`F = 0`), degree 1, 4096 buckets on
    /// `[-2048, 2048)`, `f(y) = y^2 - 3 y + 1000 [y >= 5]`.
    fn one_tick_table() -> (VecSplineTable, fn(i64) -> i64) {
        fn f(y: i64) -> i64 {
            y * y - 3 * y + (y >= 5) as i64 * 1000
        }
        let k = 4096usize;
        let (mut c0, mut c1) = (vec![0u64; k], vec![0u64; k]);
        for bk in 0..k {
            let y = -2048 + bk as i64;
            let prev = if bk == 0 { f(-2048 + 4095) } else { f(y - 1) };
            c0[bk] = fp_from_i128(f(y) as i128);
            c1[bk] = fp_from_i128((f(y) - prev) as i128);
        }
        (VecSplineTable { k_bits: 12, frac_bits: 0, degree: 1, out_bits: 0, x_min: -2048.0, width: 4096.0, c: vec![c0, c1] }, f)
    }

    /// Every table, `tab_of` and input scale of the Bonsai block, as `layer.rs` builds them (`Plan::new`, the `sto` and
    /// `rsqrt_wide` call sites; restated here because this module is also compiled into binaries without `layer.rs`):
    /// silu64 (conv and `z` sites), silu16, sigmoid, three per-head gate tables with `tab_of`, exp, and the four
    /// `rsqrt_wide` seed tables, on in-window inputs. Each output is exactly the predicted table value; `spline_to_v2` at
    /// the conv site is within two output units of it.
    #[test]
    fn bonsai_block_tables_are_exact_in_window() {
        let mut sites = block_sites();
        let mut conv_to = sites[0].1.clone();
        conv_to.to = Some((16, 7));
        sites.push(("silu64 conv to 2^16", conv_to, vec![-50.0, -3.3, 0.01, 7.5, 40.0]));
        for (name, spec, pts) in &sites {
            let xs: Vec<i128> = pts.iter().map(|&v| (v * 2f64.powi(spec.in_frac as i32)).round() as i128 + 3).collect();
            assert!(xs.iter().all(|&x| x.abs() < 1i128 << spec.val_bits), "{name}: test input beyond val_bits");
            let tag = format!("bonsai-{}", name.replace(' ', "-").replace('^', ""));
            let out = run(&tag, Cfg::default(), spec, &[xs.clone()]);
            let Outcome::Out { y, mac_ok, call } = &out[0] else { panic!("{name}: {:?}", out[0]) };
            assert!(mac_ok, "{name}");
            let pr = predict(&tag, *call, spec, &xs);
            let t0 = &spec.tables[0];
            for (k, (&yk, p)) in y.iter().zip(&pr).enumerate() {
                assert!(p.0 < (1i128 << t0.ring_bits()) - (1i128 << t0.frac_bits), "{name}: input {k} outside the window");
                match spec.to {
                    None => assert_eq!(yk, p.3, "{name}: element {k}"),
                    Some((of, _)) => {
                        let sh = t0.out_bits - of;
                        assert!(((yk << sh) - p.3).abs() < 2i128 << sh, "{name}: element {k}: {yk} against {}", p.3);
                    }
                }
            }
            eprintln!("spline_v2 {name}: shift {}, {} outputs exact", spec.shift(), y.len());
        }
    }

    fn outside(o: &Outcome, pr: &[(i128, i128, [i128; 2], i128)]) -> bool {
        o.ys().iter().zip(pr).any(|(y, p)| !p.2.contains(y))
    }

    /// Each deviation, on trials whose elements are all steep and on trials whose elements are all flat (`f = 0`
    /// around them): the real checker aborts every one (so the abort does not depend on the input); the weakened checker
    /// accepts every one, and on the steep trials the output differs from the exact honest output (which the pair masks
    /// fix), or, for the MAC-half error, keeps the value and carries a wrong MAC. All but the wrong carry put every
    /// steep output outside the honest band `{p_b(o), p_(b+1)(o - 2^F)}`; the wrong carry lands in the band when its
    /// shift and the input's borrow cancel, and two buckets away (or a bucket polynomial extrapolated a whole bucket
    /// beyond its window) otherwise, which some of the trials show.
    #[test]
    fn rejects_deviations_that_the_weakened_checker_accepts() {
        let spec = Spec::one(steep_table(), 19, 21);
        // Every element of a trial is of one kind (a deviation that needs an eligible element may hit any of them).
        let trials = |first: i128| -> Vec<Vec<i128>> { (0..6).map(|r| vec![first + r * 7919, first + 100_003 + r, first + 300_007 - r * 13]).collect() };
        let bind = Cfg { weaken_bind: true, ..Default::default() };
        let bind_mac = Cfg { weaken_bind: true, weaken_mac: true, ..Default::default() };
        let bits = Cfg { weaken_bits: true, ..Default::default() };
        // (class, what the weakened checker turns off, the wrong output is a wrong MAC rather than a wrong value, every
        // steep output leaves the honest band)
        for (class, weak, mac_only, all_out) in [
            // The key point one bucket off (payload and MAC half honest): the point check.
            ("rs_point", bind, false, true),
            // The wrong carry with the key and payload that follow it: the bit check (the bits still sum to S).
            ("rs_carry", bits, false, false),
            // The payload (1, r_low + 1, (r_low + 1)^2), consistent MAC half: the payload check.
            ("rs_payload", bind, false, true),
            // The MAC half + 1 (plane p): the MAC-half check, and every MAC check of the key output's forms.
            ("rs_mac", bind_mac, true, false),
            // A blended key (plane p value half, two slots of alpha's leaf; eight-slot keys): the one-hot check, and the
            // MAC checks (the MAC half is unchanged).
            ("rs_blend", Cfg { leaf8: true, ..bind_mac }, false, true),
            // A key with support on two points (alpha's sibling leaf takes the leaf correction too): the one-hot check.
            ("rs_two_point", bind_mac, false, true),
            // The dealer keys and authenticates with q_da + 2^F: the pair-value MAC and the point check.
            ("rs_dealer_q", bind_mac, false, true),
            // An evaluator shifts by q_ab + 2^F: its key share is read one bucket off; caught by both the window guard
            // checks (whose `g_wrap`/`g_guard` linear forms depend on `hat_top`) and the output's MAC check.
            ("rs_eval_q", Cfg { weaken_mac: true, weaken_range: true, ..Default::default() }, false, true),
            // Plane-mixed carry: plane q deals the wrong carry (key, payload, bits of that plane follow it; the plane-q point
            // moves inside alpha's leaf, so eight-slot keys).
            ("rs_carry_q", Cfg { leaf8: true, ..bits }, false, true),
            // Plane-mixed payload: plane q reads r_low + 1.
            ("rs_payload_q", bind, false, true),
            // Aimed at the batch: two elements deal the bits (and payloads) of S + 1 and S - 1, errors that cancel in a
            // fixed combination of the carry checks; the weakened checker combines with coins all 1.
            ("rs_cancel", Cfg { fixed_coins: true, ..Default::default() }, false, false),
        ] {
            for (first, x0) in [("steep", X_STEEP), ("flat", X_FLAT)] {
                let tag = format!("dev-{class}-{first}");
                let mut ts = trials(x0);
                if class == "rs_carry" { for j in 1..5 { ts.extend(trials(x0 + 1009 * j)); } }
                let real = run(&tag, Cfg { tamper: Some((class, 3)), leaf8: weak.leaf8, ..Default::default() }, &spec, &ts);
                assert!(real.iter().all(|o| *o == Outcome::Abort), "{class} ({first} first): the real checker did not abort: {real:?}");
                let w = run(&tag, Cfg { tamper: Some((class, 3)), ..weak }, &spec, &ts);
                let mut out_of_band = 0;
                for (o, xs) in w.iter().zip(&ts) {
                    let Outcome::Out { y, mac_ok, call } = o else { panic!("{class} ({first} first): the weakened checker did not accept: {o:?}") };
                    if first != "steep" {
                        continue;
                    }
                    let pr = predict(&tag, *call, &spec, xs);
                    if mac_only {
                        assert!(!mac_ok && y.iter().zip(&pr).all(|(y, p)| *y == p.3), "{class}: the MAC-half error leaves the value and breaks the MAC");
                        continue;
                    }
                    assert!(y.iter().zip(&pr).any(|(y, p)| *y != p.3), "{class}: the weakened checker's output is the honest one: {o:?} {pr:?}");
                    out_of_band += outside(o, &pr) as usize;
                }
                if first == "steep" && !mac_only {
                    eprintln!("{class}: weakened checker, {out_of_band} of {} steep outputs outside the honest band", ts.len());
                    assert!(out_of_band > 0, "{class}: no steep output left the honest band");
                    assert!(!all_out || out_of_band == ts.len(), "{class}: a steep output stayed in the honest band");
                }
            }
        }
    }

    /// An error in one gate of a batch: the key point one bucket off on the middle element of 64-element calls. The real
    /// checker aborts every call; with the binding checks off the call completes with exactly that element wrong and
    /// every other element the exact honest output.
    #[test]
    fn rejects_an_error_in_one_gate_of_a_batch() {
        let spec = Spec::one(steep_table(), 19, 21);
        let ts: Vec<Vec<i128>> = (0..3).map(|r| (0..64).map(|i| X_STEEP + i * 4099 + r * 17).collect()).collect();
        let real = run("batch-mid", Cfg { tamper: Some(("rs_point_mid", 3)), ..Default::default() }, &spec, &ts);
        assert!(real.iter().all(|o| *o == Outcome::Abort), "{real:?}");
        let w = run("batch-mid", Cfg { tamper: Some(("rs_point_mid", 3)), weaken_bind: true, ..Default::default() }, &spec, &ts);
        for (o, xs) in w.iter().zip(&ts) {
            let Outcome::Out { y, call, .. } = o else { panic!("{o:?}") };
            let pr = predict("batch-mid", *call, &spec, xs);
            for (i, (y, p)) in y.iter().zip(&pr).enumerate() {
                if i == 32 {
                    assert!(!p.2.contains(y), "the shifted element is still in the honest band");
                } else {
                    assert_eq!(*y, p.3, "element {i} moved");
                }
            }
        }
    }

    /// The key dealer, as the batched opening's lead, moves its half of `e` by `-2` on a dealt bit equal to `1` (whose
    /// square-dealer share it computes itself), a shift that leaves `Z` unchanged: the per-element MAC check of `e`
    /// rejects it on flat and steep inputs alike; with the MAC checks off it is accepted (the opened `e` is wrong and
    /// nothing else notices).
    #[test]
    fn rejects_a_wrong_half_in_the_batched_opening() {
        let spec = Spec::one(steep_table(), 19, 21);
        for xs in [vec![X_STEEP, X_STEEP + 999], vec![X_FLAT, X_FLAT + 999]] {
            let real = run("batch-open", Cfg { tamper: Some(("rs_batch_open", 3)), ..Default::default() }, &spec, &[xs.clone(), xs.clone()]);
            assert!(real.iter().all(|o| *o == Outcome::Abort), "{real:?}");
            let w = run("batch-open", Cfg { tamper: Some(("rs_batch_open", 3)), weaken_mac: true, ..Default::default() }, &spec, &[xs.clone()]);
            assert!(matches!(w[0], Outcome::Out { .. }), "{w:?}");
        }
    }

    /// The degree-0 key of a one-tick table under the point deviation: rejected; weakened, the output is another
    /// bucket's value.
    #[test]
    fn rejects_a_shifted_point_on_a_one_tick_table() {
        let (t, f) = one_tick_table();
        let spec = Spec::one(t, 0, 12);
        let xs = vec![-2040i128, 7, 300, 2000];
        let real = run("onetick-point", Cfg { tamper: Some(("rs_point", 3)), ..Default::default() }, &spec, &[xs.clone()]);
        assert_eq!(real, vec![Outcome::Abort]);
        let w = run("onetick-point", Cfg { tamper: Some(("rs_point", 3)), weaken_bind: true, ..Default::default() }, &spec, &[xs.clone()]);
        let ys = w[0].ys();
        assert_ne!(ys[0], f(xs[0] as i64) as i128, "the shifted point read the honest bucket");
        assert_eq!(&ys[1..], &xs[1..].iter().map(|&x| f(x as i64) as i128).collect::<Vec<_>>()[..]);
    }

    /// The cubic point check (sacrificed degree-3 tuples) rejects the point one bucket off, and its own bad tuple; with
    /// the binding checks off the point deviation is accepted with a wrong output.
    #[test]
    fn cubic_point_check_rejects_the_shifted_point_and_a_bad_tuple() {
        let spec = Spec::one(steep_table(), 19, 21);
        let xs = vec![X_STEEP, X_FLAT];
        let cubic = Cfg { cubic: true, ..Default::default() };
        assert_eq!(run("cubic-point", Cfg { tamper: Some(("rs_point", 3)), ..cubic }, &spec, &[xs.clone()]), vec![Outcome::Abort]);
        let w = run("cubic-point", Cfg { tamper: Some(("rs_point", 3)), weaken_bind: true, ..cubic }, &spec, &[xs.clone()]);
        let Outcome::Out { call, .. } = &w[0] else { panic!("{w:?}") };
        assert!(outside(&w[0], &predict("cubic-point", *call, &spec, &xs)));
        // `poly_check2`'s tuple dealer deals `alpha^2 + delta` (consistent MAC): the sacrifice aborts.
        assert_eq!(run("cubic-tuple", Cfg { tamper: Some(("rs_point_tuple", 3)), ..cubic }, &spec, &[xs.clone()]), vec![Outcome::Abort]);
    }

    /// The square-tuple dealer (`d + 2`, not the key dealer) deals `alpha^2 + delta`: aborted on every input, flat or
    /// steep, since the residual moves by the constant `delta`. With the binding and bit checks off the run completes
    /// with the honest output (the tuple only feeds the checks).
    #[test]
    fn rejects_a_bad_square_tuple_on_every_input() {
        let spec = Spec::one(steep_table(), 19, 21);
        for xs in [vec![X_STEEP, X_FLAT], vec![X_FLAT, X_STEEP]] {
            let real = run("sq-tuple", Cfg { tamper: Some(("rs_sq_tuple", 3)), ..Default::default() }, &spec, &[xs.clone(), xs.clone()]);
            assert!(real.iter().all(|o| *o == Outcome::Abort), "{real:?}");
            let w = run("sq-tuple", Cfg { tamper: Some(("rs_sq_tuple", 3)), weaken_bind: true, weaken_bits: true, ..Default::default() }, &spec, &[xs.clone()]);
            let Outcome::Out { y, call, .. } = &w[0] else { panic!("{w:?}") };
            let pr = predict("sq-tuple", *call, &spec, &xs);
            assert_eq!(y, &pr.iter().map(|p| p.3).collect::<Vec<_>>());
        }
    }

    /// The zero test's hand-over is padded: no custodian reads its own missing key part `-Delta_r`. The tested value is
    /// `w = x - 1` for `x = 1` held by the two custodians other than the zero test's dealer, so the dealer's MAC share of
    /// `w` is the bare constant term `-Delta_(dealer+1)`; with the raw hand-over (`raw_handover`) custodian
    /// `dealer + 1` reads it. (Inside `spline_v2` the single tested value is a coin combination whose dealer share is
    /// also masked by its square-mask MAC shares; the padding does not rely on that.)
    #[test]
    fn zero_test2_hand_over_does_not_reveal_a_key_part() {
        for raw in [false, true] {
            let tag = format!("zt-{raw}");
            let dir = std::env::temp_dir().join(format!("rns-spline-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    let tag = tag.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                        p.raw_handover = raw;
                        // Calls rotate the zero test's dealer through every custodian.
                        for _ in 0..3 {
                            let dz = (p.call % 3) as usize;
                            let x = p.pair_value((dz + 1) % 3, (dz + 2) % 3, &[1]);
                            let w = p.add_const2(&x, -1);
                            p.zero_test2(&w);
                        }
                        p.flush();
                        (std::mem::take(&mut p.zero_test_seen), p.dk, p.dk_q)
                    })
                })
                .collect();
            let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            drop(client.join().unwrap());
            let _ = std::fs::remove_dir_all(&dir);
            let mut readers = Vec::new();
            for (r, (seen, _, _)) in per.iter().enumerate() {
                let (np, nq) = (FP::sub(0, per[(r + 1) % 3].1[r]), FQ::sub(0, per[(r + 1) % 3].2[r]));
                if seen.iter().any(|m| m.contains(&np) || m.contains(&nq)) {
                    readers.push(r);
                }
            }
            eprintln!("zero_test2 raw {raw}: custodians that read their missing key part: {readers:?}");
            assert_eq!(readers.is_empty(), !raw);
        }
    }

    /// Bytes and online rounds per spline element on 1000 elements, three custodians, vgates' test table (64 buckets,
    /// degree 2), against today's `spline_v` on the same custodians and inputs: shift 0 (input in ticks, as
    /// `spline_cost_per_element`) and shift 4 (where `spline_v` adds its `trunc_v`).
    #[test]
    fn spline_v2_cost_per_element() {
        let ne: usize = std::env::var("SPCOST_N").ok().map(|v| v.parse().unwrap()).unwrap_or(1000);
        let dir = std::env::temp_dir().join(format!("rns-spline-{}-cost", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        const WHAT: [&str; 6] = ["spline_v shift 0", "spline_v2 (hint) shift 0", "spline_rns (cubic) shift 0", "spline_v shift 4", "spline_v2 (hint) shift 4", "spline_rns (cubic) shift 4"];
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 1; 32]);
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 100; 32]);
                    let tabs = [steep_table()];
                    let mut out = Vec::new();
                    for k in 0..WHAT.len() {
                        let s = if k < 3 { 0 } else { 4 };
                        let xs: Vec<i128> = (0..ne).map(|i| (i as i128 * 3989 - 2_000_000) << s).collect();
                        let x1: Vec<u64> = xs.iter().map(|&v| if id == 0 { fp_from_i128(v) } else { 0 }).collect();
                        let xa = p.auth3(&x1);
                        let x2 = p.pair_value(1, 2, &xs);
                        let spec = SplineSpec { tables: &tabs, tab_of: None, in_frac: 19 + s, val_bits: 21 + s };
                        let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        match k % 3 {
                            0 => {
                                p.spline_v(&spec, &xa);
                            }
                            1 => {
                                p.spline_v2(&spec, &x2);
                            }
                            _ => {
                                p.spline_rns(&spec, &x2, PointCheck::Cubic);
                            }
                        }
                        p.flush();
                        let (b1, r1) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        out.push((b1 - b0, r1 - r0));
                    }
                    out
                })
            })
            .collect();
        let per: Vec<Vec<(u64, u64)>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let mut rows = Vec::new();
        for (k, what) in WHAT.iter().enumerate() {
            let bytes: u64 = per.iter().map(|v| v[k].0).sum();
            let rounds = per.iter().map(|v| v[k].1).max().unwrap();
            eprintln!("spline cost {what}: {:.1} bytes per element (three custodians, 64 buckets, degree 2), {rounds} online rounds (max custodian, incl. flush)", bytes as f64 / ne as f64);
            rows.push(bytes);
        }
        // At shift 4 today's spline adds a bit-dealt truncation and its range check; the two-plane spline's opening is
        // already the truncation.
        assert!(rows[4] < rows[3], "two-plane spline at shift 4 is not cheaper than spline_v: {rows:?}");
    }

    /// Bytes and online rounds per `spline_v2` gate on every table shape the block uses and on a one-tick table, 1000
    /// elements per call, three custodians; the exact itemization ([`gate_bytes`]) must add up to the measured bytes
    /// less the flush digests.
    #[test]
    fn spline_v2_cost_on_block_tables() {
        let ne: usize = std::env::var("SPCOST_N").ok().map(|v| v.parse().unwrap()).unwrap_or(1000);
        let mut sites: Vec<(&'static str, Spec, Vec<f64>)> = block_sites().into_iter().filter(|s| !s.0.starts_with("rsqrt") || s.0 == "rsqrt in").collect();
        let (ot, _) = one_tick_table();
        sites.push(("one-tick F = 0 (shift 9)", Spec::one(ot, 9, 21), vec![-2000.0, -5.0, 3.0, 1999.0]));
        for (name, spec, pts) in sites {
            let tag = format!("cost-{}", name.replace([' ', '(', ')', '='], ""));
            let dir = std::env::temp_dir().join(format!("rns-spline-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let xs: Vec<i128> = (0..ne).map(|i| (pts[i % pts.len()] * 2f64.powi(spec.in_frac as i32)).round() as i128 + i as i128).collect();
            let tab_of: Option<Vec<u16>> = spec.tab_of.as_ref().map(|v| (0..ne).map(|i| v[i % v.len()]).collect());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    let (spec, xs, tab_of, tag) = (spec.clone(), xs.clone(), tab_of.clone(), tag.clone());
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                        let sp = SplineSpec { tables: &spec.tables, tab_of: tab_of.as_deref(), in_frac: spec.in_frac, val_bits: spec.val_bits };
                        let x2 = p.pair_value(1, 2, &xs);
                        let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        p.spline_v2(&sp, &x2);
                        p.flush();
                        let (b1, r1) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        (b1 - b0, r1 - r0)
                    })
                })
                .collect();
            let per: Vec<(u64, u64)> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            drop(client.join().unwrap());
            let _ = std::fs::remove_dir_all(&dir);
            let bytes: u64 = per.iter().map(|v| v.0).sum();
            let rounds = per.iter().map(|v| v.1).max().unwrap();
            let items = gate_bytes(&spec.tables[0], ne);
            let model: u64 = items.iter().map(|i| i.1).sum();
            let line: Vec<String> = items.iter().map(|(k, v)| format!("{k} {:.1}", *v as f64 / ne as f64)).collect();
            eprintln!("spline_v2 cost {name}: {:.1} bytes per gate, {rounds} rounds; itemized: {}", bytes as f64 / ne as f64, line.join(", "));
            // Beyond the itemization: the flush digests and the message framing, a constant per call.
            assert!(bytes >= model && bytes - model <= 8192, "{name}: measured {bytes} against the itemization {model}");
        }
    }

    /// Out-of-window inputs abort instead of silently wrapping (`g_guard = 0` and `w - g_wrap = 0` in `batch_zero2`,
    /// 0 extra rounds): covers both regular tables (`F > 0`, bottom guard `-2^F`, top guard `K * 2^F`, ring wrap
    /// `valid + 2^(R+1)`, large positive/negative wrap) and one-tick tables (`F = 0`, `-1`, `K`, `2 K + 7`).
    /// With `--weaken range` (`weaken_range: true`), wrapped inputs silently return the wrapped table value (falsifier).
    #[test]
    fn spline_v2_rejects_out_of_window_inputs() {
        let tab = steep_table(); // [-4, 4), K = 64, F = 16, R = 22, R_dpf = 23, tick = 2^-19
        let spec = Spec::one(tab.clone(), 19, 32);
        let xmin = spec.xmin_ticks(); // -4 * 2^19
        let h = 1i128 << tab.frac_bits; // 1 bucket = 2^16 ticks
        let k = tab.buckets() as i128; // 64
        let wrap = 1i128 << (tab.ring_bits() + 1); // 2^23
        let out_of_window: Vec<Vec<i128>> = vec![
            vec![xmin - h],             // bottom guard bucket (b' = 0)
            vec![xmin + k * h],         // top guard bucket (b' = K + 1)
            vec![xmin + (k + 5) * h],   // upper guard region
            vec![X_STEEP + wrap],       // exact ring wrap (+2^R_dpf)
            vec![X_STEEP - wrap],       // negative ring wrap (-2^R_dpf)
            vec![X_STEEP + 100 * wrap], // large out-of-window wrap
            vec![X_STEEP, xmin + k * h], // one bad element in a batch
        ];
        let real = run("oow-real", Cfg::default(), &spec, &out_of_window);
        assert!(real.iter().all(|o| *o == Outcome::Abort), "real checker must abort every out-of-window input: {real:?}");
        // Falsifier: with `weaken_range = true`, the exact-wrap input `X_STEEP + 2^R_dpf` silently accepts and returns
        // the wrapped table value for `X_STEEP`!
        let weak_wrap = run("oow-weak-wrap", Cfg { weaken_range: true, ..Default::default() }, &spec, &[vec![X_STEEP + wrap]]);
        let Outcome::Out { y, mac_ok, .. } = &weak_wrap[0] else { panic!("weakened checker should accept wrapped input: {weak_wrap:?}") };
        assert!(*mac_ok && y[0] > 0, "weakened wrapped output should silently evaluate f(X_STEEP) > 0, got {y:?}");

        // One-tick table (`F = 0`, [-2048, 2048), K = 4096): exact `[0, K)` enforcement.
        let (ot, f) = one_tick_table();
        let ospec = Spec::one(ot, 0, 24);
        let o_oow = vec![vec![-2049i128], vec![2048], vec![7 + 8192], vec![-100_000]];
        let o_real = run("oow-ot-real", Cfg::default(), &ospec, &o_oow);
        assert!(o_real.iter().all(|o| *o == Outcome::Abort), "one-tick table must abort out-of-window inputs: {o_real:?}");
        let o_weak = run("oow-ot-weak", Cfg { weaken_range: true, ..Default::default() }, &ospec, &[vec![7 + 8192]]);
        assert_eq!(o_weak[0].ys(), &[f(7) as i128], "weakened one-tick wrap should return f(7)");
    }

    /// Two-stage exponent-seeded `rsqrt_exp_zm` + 2 Newton steps tracks `w^-1/2` across `[1/16384, 128)` (`2^21`
    /// dynamic range, `rs_g` shape) and `[1/256, 4096)` (`2^20`, `rs_qk` shape) in ~22 online rounds instead of 123+.
    #[test]
    fn rsqrt_exp_zm_tracks_wide_range_to_20_bits() {
        use super::ring::{Aw, Zm};
        let ws_g: Vec<f64> = vec![1.28e-4, 2.0e-4, 1.0e-3, 0.03, 0.06, 0.0625, 0.063, 0.1, 0.5, 4.0, 32.0, 120.0];
        let ints_g: Vec<i128> = ws_g.iter().map(|&x| (x * (1u64 << 44) as f64).round() as i128).collect();
        let (dir, client) = {
            let dir = std::env::temp_dir().join(format!("rs2-exp-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let l = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let c = std::thread::spawn(move || (0..3).map(|_| Link::new(l.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            (dir, c)
        };
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let ints = ints_g.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0; 32] } else { seed("rs-exp", id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed("rs-exp", id, id + 10));
                    let w: Aw<Zm> = (&p.pair_value(0, 1, &ints)).into();
                    let y = p.rsqrt_exp_zm(&w, 128.0, 1.28e-4, 44, 52, 20, 7, 36);
                    p.flush();
                    let rounds: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                    (y.v, rounds)
                })
            })
            .collect();
        let res: Vec<(Vec<(u64, u64)>, u64)> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let pinv = p61_inv_mod_m61();
        let max_rounds = res.iter().map(|r| r.1).max().unwrap();
        assert!(max_rounds <= 54, "four-view rsqrt_exp_zm took {max_rounds} rounds (expected <= 54)");
        for (i, &w) in ws_g.iter().enumerate() {
            let sp = FP::add(FP::add(res[0].0[i].0, res[1].0[i].0), res[2].0[i].0);
            let sq = FQ::add(FQ::add(res[0].0[i].1, res[1].0[i].1), res[2].0[i].1);
            let got = crt_centered(sp, sq, pinv) as f64 / (1u64 << 20) as f64;
            let want = 1.0 / w.sqrt();
            let rel = (got - want).abs() / want;
            assert!(rel < 5e-4, "w={w}: got={got}, want={want}, rel={rel:.3e}");
        }
    }

    /// The two-plane `Ext2` spline's four trials of checks share three online rounds ([`Party::spline_checks_ext2`]:
    /// the input opening, the pair openings with the batched square openings, the zero tests) at every custodian, and a
    /// bad square tuple or a wrong half in a batched square opening still aborts at the next flush.
    #[test]
    fn ext2_spline_checks_share_three_rounds_and_reject_deviations() {
        let xs = vec![X_STEEP, X_FLAT, X_STEEP + 999, X_FLAT + 999];
        for tamper in [None, Some("rs_sq_tuple"), Some("rs_batch_open")] {
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    let xs = xs.clone();
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed("ext2-checks", id, j) });
                        let mut p = Party::new(mesh, pair, seed("ext2-checks", id, id + 10));
                        p.tamper = tamper.map(Into::into);
                        catch_unwind(AssertUnwindSafe(|| {
                            let tables = [steep_table()];
                            let sp = SplineSpec { tables: &tables, tab_of: None, in_frac: 19, val_bits: 21 };
                            let xa = p.pair_value_ext2(1, 2, &xs);
                            p.net.set_stage("ext2-spline");
                            let y = p.spline_v2_ext2(&sp, &xa);
                            let rounds = p.net.stats["ext2-spline"].rounds;
                            p.flush();
                            (y.len(), rounds)
                        }))
                        .ok()
                    })
                })
                .collect();
            let res: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            match tamper {
                None => assert!(res.iter().all(|r| *r == Some((xs.len(), 3))), "honest: {res:?}"),
                Some(t) => assert!(res.iter().any(Option::is_none), "{t} accepted: {res:?}"),
            }
        }
    }

    /// Multi-call token pass across all 3 rotating dealers (`d = 0, 1, 2`) using deferred `FlIopBatchAccumulator`:
    /// every spline output matches the exact predicted table evaluation in both planes with valid `Ext2` MACs,
    /// and a single constant-round FLIOP verifies all 3 calls at once (`< 2^-121` soundness error).
    #[test]
    fn fliop_spline_ext2_honest_matches_predicted_across_rotating_dealers() {
        let tab = steep_table();
        let spec = Spec::one(tab, 19, 21);
        let calls: Vec<Vec<i128>> = (0..3)
            .map(|r| XS_TICKS.iter().map(|&x| x + (r as i128) * 13).collect())
            .collect();
        let (meshes, _clients) = Mesh::local_three().unwrap();
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let spec = spec.clone();
                let calls = calls.clone();
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed("fliop-honest", id, j) });
                    let mut p = Party::new(mesh, pair, seed("fliop-honest", id, id + 10));
                    p.begin_fliop_batch();
                    let sp = SplineSpec { tables: &spec.tables, tab_of: None, in_frac: spec.in_frac, val_bits: spec.val_bits };
                    let mut ys = Vec::new();
                    let mut call_ids = Vec::new();
                    for xs in &calls {
                        let xa = p.pair_value_ext2(1, 2, xs);
                        call_ids.push(p.call);
                        let y = p.spline_v2_ext2(&sp, &xa);
                        ys.push(y);
                    }
                    let stats = p.verify_fliop_batch().expect("honest FLIOP spline batch must verify");
                    let mut opened = Vec::new();
                    for y in &ys {
                        let (zp, mzp0, mzp1, zq, mzq0, mzq1) = p.open2_ext2(2, y);
                        if id != 2 {
                            p.record_p_ext2(2, &zp, &mzp0, &mzp1);
                            p.record_q_ext2(2, &zq, &mzq0, &mzq1);
                            opened.push((zp, zq));
                        }
                    }
                    p.try_flush().expect("output opening MACs must verify");
                    (call_ids, opened, stats)
                })
            })
            .collect();
        let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let pinv = p61_inv_mod_m61();
        for (idx, xs) in calls.iter().enumerate() {
            let call = per[0].0[idx];
            let (zp0, zq0) = &per[0].1[idx];
            let (zp1, zq1) = &per[1].1[idx];
            assert_eq!(zp0, zp1);
            assert_eq!(zq0, zq1);
            let pr = predict("fliop-honest", call, &spec, xs);
            for (k, p_item) in pr.iter().enumerate() {
                let got = crt_centered(zp0[k], zq0[k], pinv);
                assert_eq!(got, p_item.3, "call {idx} elem {k}: FLIOP output differs from predicted");
            }
        }
        assert!(per[0].2.soundness_error_log2 < -121.0);
        assert_eq!(per[0].2.spline_calls, 3);
    }

    /// Negative fault-injection suite for the FLIOP spline path:
    /// flipping 1 carry bit (`rs_carry`, `rs_carry_q`), 1 one-hot bit (`rs_two_point`, `rs_blend`),
    /// 1 point/payload (`rs_point`, `rs_payload`, `rs_payload_q`, `rs_dealer_q`), 1 FLIOP proof
    /// polynomial coefficient (`fliop_bad_poly`), 1 challenge equivocation (`fliop_equivocate_chal`),
    /// or 1 custodian share (`fliop_eval_bit_share`, `fliop_eval_onehot_share`, `rs_mac`, `rs_eval_q`)
    /// must ALWAYS abort/reject with [`MpcError::IdentifiableAbort`] or [`MpcError::MacCheckFailed`].
    #[test]
    fn fliop_spline_ext2_rejects_carry_onehot_payload_point_and_share_tamper() {
        let tab = steep_table();
        let spec = Spec::one(tab, 19, 21);
        let xs: Vec<i128> = (0..16).map(|i| X_STEEP + i * 7919).collect();

        // (fault class, leaf8, expects_identifiable_abort_on_dealer)
        let cases = [
            ("rs_carry", false, true),
            ("rs_carry_q", true, true),
            ("fliop_onehot_valid_mac", true, true), // validly MAC'd 2-slot one-hot tamper -> IdentifiableAbort(0)!
            ("rs_two_point", false, false), // flips DPF control bit -> caught immediately at Stage-1 MAC-half check
            ("rs_blend", true, false),      // MAC half unchanged -> caught immediately at Stage-1 MAC-half check
            ("rs_point", false, true),
            ("rs_payload", false, true),
            ("rs_payload_q", false, true),
            ("rs_mac", false, false),
            ("rs_dealer_q", false, false),
            ("rs_eval_q", false, false),
            ("fliop_bad_poly", false, true),
            ("fliop_equivocate_chal", false, true),
            ("fliop_eval_bit_share", false, false),
            ("fliop_eval_onehot_share", false, false),
        ];

        for (fault, leaf8, expect_identifiable) in cases {
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    let spec = spec.clone();
                    let xs = xs.clone();
                    std::thread::spawn(move || {
                        LEAF8.with(|f| f.set(leaf8));
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(fault, id, j) });
                        let mut p = Party::new(mesh, pair, seed(fault, id, id + 10));
                        p.tamper = Some(fault.into());
                        let sp = SplineSpec { tables: &spec.tables, tab_of: None, in_frac: spec.in_frac, val_bits: spec.val_bits };
                        let xa = p.pair_value_ext2(1, 2, &xs);
                        p.begin_fliop_batch();
                        let _y = p.spline_v2_ext2(&sp, &xa);
                        p.verify_fliop_batch()
                    })
                })
                .collect();
            let res: Vec<Result<super::fliop::FlIopVerifyStats, MpcError>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            assert!(
                res.iter().all(Result::is_err),
                "fault {fault} must reject on all custodians, got {res:?}"
            );
            if fault == "fliop_equivocate_chal" {
                assert!(
                    res.iter().all(|r| matches!(r, Err(MpcError::UnattributedAbort { .. }))),
                    "fault {fault} expected UnattributedAbort on all custodians, got {res:?}"
                );
            } else if expect_identifiable {
                assert!(
                    matches!(res[1], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                        && matches!(res[2], Err(MpcError::IdentifiableAbort { culprit: 0, .. }))
                        && res[0].is_err(),
                    "fault {fault} expected evaluators IdentifiableAbort(0) and dealer err, got {res:?}"
                );
            } else {
                assert!(
                    res.iter().all(|r| matches!(
                        r,
                        Err(MpcError::MacCheckFailed { .. }
                            | MpcError::IdentifiableAbort { .. }
                            | MpcError::UnattributedAbort { .. })
                    )),
                    "fault {fault} expected MacCheckFailed/IdentifiableAbort/UnattributedAbort, got {res:?}"
                );
            }
            eprintln!("fliop tamper {fault:<24} -> {:?}", res[1].as_ref().unwrap_err());
        }
    }

    /// Data-independent window clamping on `spline_rns_with_flag_ext2_fliop`:
    /// extreme low (`x < x_min`) and high (`x > x_max`) outlier activations alongside in-window
    /// activations must never frame an honest dealer (`verify_fliop_batch()` succeeds across all
    /// 3 rotating dealers), in-window values match `predict`, and out-of-window outliers saturate
    /// cleanly to `f(x_min)` and `f(x_max)`.
    #[test]
    fn fliop_spline_ext2_clamps_out_of_window_outliers_without_framing_dealer() {
        let odd_cubic = VecSplineTable::from_fn(6, 16, 2, 46, -4.0, 8.0, |x: f64| x * x * x);
        for (tag, tab) in [("fliop-clamp-steep", steep_table()), ("fliop-clamp-odd", odd_cubic)] {
            let spec = Spec::one(tab.clone(), 19, 24);
            let y_min = fp_signed(tab.eval_bucket_fp61(0, 0));
            let y_max = fp_signed(tab.eval_bucket_fp61(tab.buckets() - 1, 1i64 << tab.frac_bits));
            let low_outliers = [-(12i128 << 19), -((13i128) << 18)]; // -12.0, -6.5 (< -4.0)
            let high_outliers = [(13i128) << 18, 12i128 << 19]; // +6.5, +12.0 (> +4.0)
            let mut base_xs = Vec::new();
            base_xs.extend_from_slice(&low_outliers);
            base_xs.extend_from_slice(&XS_TICKS);
            base_xs.extend_from_slice(&high_outliers);
            let calls: Vec<Vec<i128>> = (0..3)
                .map(|r| {
                    base_xs
                        .iter()
                        .enumerate()
                        .map(|(i, &x)| {
                            if (2..2 + XS_TICKS.len()).contains(&i) {
                                x + (r as i128) * 13
                            } else {
                                x
                            }
                        })
                        .collect()
                })
                .collect();

            let (meshes, _clients) = Mesh::local_three().unwrap();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    let spec = spec.clone();
                    let calls = calls.clone();
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let pair: [[u8; 32]; 3] =
                            std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(tag, id, j) });
                        let mut p = Party::new(mesh, pair, seed(tag, id, id + 10));
                        p.begin_fliop_batch();
                        let sp = SplineSpec {
                            tables: &spec.tables,
                            tab_of: None,
                            in_frac: spec.in_frac,
                            val_bits: spec.val_bits,
                        };
                        let mut ys = Vec::new();
                        let mut call_ids = Vec::new();
                        for xs in &calls {
                            let xa = p.pair_value_ext2(1, 2, xs);
                            call_ids.push(p.call);
                            let y = p.spline_v2_ext2(&sp, &xa);
                            ys.push(y);
                        }
                        let stats = p
                            .verify_fliop_batch()
                            .expect("out-of-window outliers must clamp cleanly without framing honest dealer");
                        let mut opened = Vec::new();
                        for y in &ys {
                            let (zp, mzp0, mzp1, zq, mzq0, mzq1) = p.open2_ext2(2, y);
                            if id != 2 {
                                p.record_p_ext2(2, &zp, &mzp0, &mzp1);
                                p.record_q_ext2(2, &zq, &mzq0, &mzq1);
                                opened.push((zp, zq));
                            }
                        }
                        p.try_flush().expect("clamped output MACs must verify");
                        (call_ids, opened, stats)
                    })
                })
                .collect();
            let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            let pinv = p61_inv_mod_m61();
            for (call_idx, xs) in calls.iter().enumerate() {
                let call = per[0].0[call_idx];
                let (zp0, zq0) = &per[0].1[call_idx];
                let (zp1, zq1) = &per[1].1[call_idx];
                assert_eq!(zp0, zp1);
                assert_eq!(zq0, zq1);
                let pr = predict(tag, call, &spec, xs);
                for k in 0..2 {
                    let got = crt_centered(zp0[k], zq0[k], pinv);
                    assert_eq!(got, y_min, "{tag} call {call_idx} low outlier {k}: expected {y_min}, got {got}");
                }
                for j in 0..XS_TICKS.len() {
                    let got = crt_centered(zp0[2 + j], zq0[2 + j], pinv);
                    let want = pr[2 + j].3;
                    assert_eq!(got, want, "{tag} call {call_idx} in-window {j}: expected {want}, got {got}");
                }
                for k in 0..2 {
                    let idx = 2 + XS_TICKS.len() + k;
                    let got = crt_centered(zp0[idx], zq0[idx], pinv);
                    assert_eq!(got, y_max, "{tag} call {call_idx} high outlier {k}: expected {y_max}, got {got}");
                }
            }
            assert!(per[0].2.soundness_error_log2 < -121.0);
        }
    }

    /// Before-vs-after measurement on a real `17,408`-wide Bonsai-27B MLP `SiLU` layer
    /// (`VecSplineTable::quad256(-16.0, 32.0, silu)`):
    /// - BEFORE: `GATES_PER_BATCH = 4096` (5 sequential sub-batches) + inline `spline_checks_ext2`
    ///   square openings.
    /// - AFTER: 1 uncapped wide vectorized batch + batched constant-round `FlIopBatchAccumulator`
    ///   (`< 2^-121` soundness error).
    #[test]
    fn fliop_spline_ext2_17408_bonsai_mlp_before_after_bench() {
        let n = 17_408usize;
        let silu = |x: f64| x / (1.0 + (-x).exp());
        let tab = VecSplineTable::quad256(-16.0, 32.0, silu);
        let in_frac = 16 + 5 + 16; // FN + FROT + LFQ = 37
        let val_bits = in_frac + 4; // 41
        let xs: Vec<i128> = (0..n)
            .map(|i| {
                let v = -12.0 + 24.0 * ((i % 1024) as f64 / 1024.0);
                (v * 2f64.powi(in_frac as i32)).round() as i128
            })
            .collect();

        let measure = |use_fliop: bool| -> (u64, u64, u64, u64, f64, Option<super::fliop::FlIopVerifyStats>) {
            let (meshes, _clients) = Mesh::local_three().unwrap();
            let t0 = std::time::Instant::now();
            let hs: Vec<_> = meshes
                .into_iter()
                .map(|mesh| {
                    let tab = tab.clone();
                    let xs = xs.clone();
                    std::thread::spawn(move || {
                        let id = mesh.id;
                        let tag = if use_fliop { "bench-fliop" } else { "bench-legacy" };
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(tag, id, j) });
                        let mut p = Party::new(mesh, pair, seed(tag, id, id + 10));
                        let tabs = [tab];
                        let sp = SplineSpec { tables: &tabs, tab_of: None, in_frac, val_bits };
                        let xa = p.pair_value_ext2(1, 2, &xs);
                        p.net.set_stage("mlp_silu");
                        let (layer_rounds, stats) = if use_fliop {
                            p.begin_fliop_batch();
                            let _y = p.spline_v2_ext2(&sp, &xa);
                            let lr = p.net.stats["mlp_silu"].rounds;
                            let st = p.verify_fliop_batch().expect("17408-gate FLIOP must verify");
                            (lr, Some(st))
                        } else {
                            let _y = p.spline_rns_with_flag_ext2_inline(&sp, &xa, PointCheck::Hint, 0).0;
                            let lr = p.net.stats["mlp_silu"].rounds;
                            p.flush();
                            (lr, None)
                        };
                        let s = &p.net.stats["mlp_silu"];
                        (s.online_sent, s.offline_sent, layer_rounds, s.rounds, stats)
                    })
                })
                .collect();
            let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            let wall_ms = t0.elapsed().as_secs_f64() * 1e3;
            let online: u64 = per.iter().map(|x| x.0).sum();
            let offline: u64 = per.iter().map(|x| x.1).sum();
            let layer_rounds: u64 = per.iter().map(|x| x.2).max().unwrap();
            let total_rounds: u64 = per.iter().map(|x| x.3).max().unwrap();
            (online, offline, layer_rounds, total_rounds, wall_ms, per[0].4.clone())
        };

        let (b_on, b_off, b_lr, b_tr, b_ms, _) = measure(false);
        let (a_on, a_off, a_lr, a_tr, a_ms, a_stats) = measure(true);
        let st = a_stats.unwrap();

        let b_tot = b_on + b_off;
        let a_tot = a_on + a_off;
        eprintln!(
            "=== 17,408-gate Bonsai MLP SiLU (ZmExt2, quad256, 3 custodians) ===\n\
             BEFORE (4096-split + inline spline_checks_ext2):\n\
               online  = {:>11} B ({:>7.1} B/gate)\n\
               offline = {:>11} B ({:>7.1} B/gate)\n\
               total   = {:>11} B ({:>7.1} B/gate)\n\
               rounds  = {} layer / {} total (incl. flush), wall = {:.1} ms\n\
             AFTER  (1 wide batch + FlIopBatchAccumulator, soundness 2^{:.2}):\n\
               online  = {:>11} B ({:>7.1} B/gate)  [{:.1}x reduction]\n\
               offline = {:>11} B ({:>7.1} B/gate)  [{:.1}x reduction]\n\
               total   = {:>11} B ({:>7.1} B/gate)  [{:.1}x reduction]\n\
               rounds  = {} layer ({:.1}x fewer!) / {} total (incl. FLIOP verify), wall = {:.1} ms\n\
               FLIOP   = {} quads + {} lins, {} fold rounds, verify_online = {} B, verify_offline = {} B",
            b_on, b_on as f64 / n as f64,
            b_off, b_off as f64 / n as f64,
            b_tot, b_tot as f64 / n as f64,
            b_lr, b_tr, b_ms,
            st.soundness_error_log2,
            a_on, a_on as f64 / n as f64, b_on as f64 / a_on as f64,
            a_off, a_off as f64 / n as f64, b_off as f64 / a_off as f64,
            a_tot, a_tot as f64 / n as f64, b_tot as f64 / a_tot as f64,
            a_lr, b_lr as f64 / a_lr as f64, a_tr, a_ms,
            st.quadratic_checks, st.linear_checks, st.folding_rounds, st.verify_online_bytes, st.verify_offline_bytes,
        );

        assert_eq!(a_lr, 1, "17,408-gate MLP layer must execute in 1 single wide online round");
        assert!(b_lr >= 15, "legacy 4096-split took {b_lr} layer rounds");
        assert!(b_on / a_on >= 50, "expected >= 50x online byte reduction (got {} -> {})", b_on, a_on);
        assert!(b_tot / a_tot >= 10, "expected >= 10x total byte reduction (got {} -> {})", b_tot, a_tot);
        assert!(st.soundness_error_log2 < -121.0);
    }
}
