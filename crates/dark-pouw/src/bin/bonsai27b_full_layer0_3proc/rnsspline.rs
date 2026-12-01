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
//! evaluator pair's seed: the MAC-half opening of `X + rho` per plane, the one-hot sketch, the support and unit tests,
//! the point check above, the payload check `gamma_1 (C_1 - r_low) + s^2 (C_2 - r_low^2) = 0` with `r_low` from the bits,
//! and the two carry checks. The squares come from one power-tuple gate ([`Party::square2`]) dealt by `b = d + 2`, not
//! the key dealer, with no sacrifice (as `spline_x`): if `b` is corrupt the key is honest and a bad tuple only adds the
//! constant `delta_2` to a residual, an abort that depends on nothing. All zero tests go through one two-plane zero
//! test ([`Party::zero_test2`]) whose dealer hands its MAC shares over padded (the unpadded hand-over of
//! `Party::zero_test` gives an evaluator its missing key part, test `spline_zero_test_hands_evaluator_its_missing_mac_key_part`).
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

use super::rnsgates::{check_layout, Au2, Fld, FP, FQ};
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
    fn draw<F: Fld>(st: &mut Stream, kb: usize, l: usize) -> Self {
        let (chi, chi2, lam1, lam2, g1, s) = (F::rand(st), F::rand(st), F::rand(st), F::rand(st), F::rand(st), F::rand(st));
        let powers = |x: u64, len: usize| -> Vec<u64> {
            let mut v = Vec::with_capacity(len);
            let mut acc = 1u64;
            for _ in 0..len {
                v.push(acc);
                acc = F::mul(acc, x);
            }
            v
        };
        let pw = powers(chi, kb);
        let pw2 = pw.iter().map(|&x| F::mul(x, x)).collect();
        let xp = powers(chi2, l * kb).into_iter().map(|v| F::mul(v, chi2)).collect();
        Self { pw, pw2, xp, lam: [0, lam1, lam2], g1, s }
    }
}

/// One plane of an evaluator's key output for one element: `(value part, MAC share)` of the output `y` and of the check
/// forms `X`, `A_0`, `B_0`, `C_0`, `I`, `A_lambda`, `C_lambda`, `C_1`, `C_2` (as `spline_x`). `full` is the plane's
/// `EvalFull`, component-major over `2 l` components (value half, then MAC half); `coef[j]` the plane's table column `j`.
fn key_forms<F: Fld>(full: &[u64], kb: usize, l: usize, coef: &[Vec<u64>], top: usize, hl: u64, ch: &Chal, kd: u64) -> [(u64, u64); 10] {
    let hp: Vec<u64> = (0..l).map(|e| F::pow(hl, e)).collect();
    let idx: Vec<u64> = (0..kb as u64).collect();
    let mut out = [(0u64, 0u64); 10];
    for half in 0..2 {
        let comp = |m: usize| &full[(half * l + m) * kb..(half * l + m + 1) * kb];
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
            x = F::add(x, dot::<F>(comp(m), &ch.xp[m * kb..(m + 1) * kb]));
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
        let vals = [y, x, dot::<F>(u0, &ch.pw), dot::<F>(u0, &ch.pw2), sum(u0), dot::<F>(u0, &idx), al, cl, cm[1], cm[2]];
        for k in 0..10 {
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
/// Exact bytes (all custodians, flush digests excluded) of one [`Party::spline_v2`] call on `n` elements of table `t`,
/// itemized: the two evaluators' key correction words, the dealt bits and masks, the input opening, the MAC-half
/// opening, the square tuples, their openings, and the zero test's hand-over.
pub(super) fn gate_bytes(t: &VecSplineTable, n: usize) -> Vec<(&'static str, u64)> {
    let (l, fb) = (t.payload_len() as u64, t.frac_bits as u64);
    let n = n as u64;
    let nbit = fb + 2;
    let nsq = nbit + 4 + (l == 3) as u64;
    let nzt = nbit + 6;
    vec![
        ("keys", 2 * (Vdpf2Key::key_bytes(t.k_bits, 2 * l as usize, 2 * l as usize) as u64 - 16) * n),
        ("dealt", 8 * 4 * (nbit + 1) * n),
        ("opening", 80 * n),
        ("mac_half", 32 * n),
        ("sq_tuples", 8 * 6 * nsq * n),
        ("sq_openings", 8 * 10 * nsq * n),
        ("zero_test", 8 * 2 * nzt * n),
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
    let mut bits: Vec<i128> = (0..=fb).map(|i| ((s >> i) & 1) as i128).collect();
    if hint {
        bits.push(c2 as i128);
    }
    DealtElem { alpha, alpha_q: alpha, rlow_p: rlow as i128, rlow_q: rlow as i128, bits_p: bits.clone(), bits_q: bits }
}

impl Party {
    /// Two-plane counterpart of `spline_v`: same `SplineSpec` meaning (input `v / 2^in_frac`, `|v| < 2^val_bits`), same
    /// output scale (the table's `Q_out`), output in both planes, pair-held by the call dealer's evaluators.
    pub fn spline_v2(&mut self, spec: &SplineSpec, x: &Au2) -> Au2 {
        self.spline_rns(spec, x, PointCheck::Hint)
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
        let (fb, kbits, kb, rb, l) = (t0.frac_bits, t0.k_bits, t0.buckets(), t0.ring_bits(), t0.payload_len());
        assert!((2..=3).contains(&l), "spline_v2: degree 1 or 2 tables only (payload check by one square)");
        // The bit sum and `A_low + B_low` are below `2^(F + 1)`, so the carry zero test cannot wrap either plane.
        assert!(fb + 2 <= 58, "spline_v2: frac bits {fb}");
        assert!(vb <= 58 && (1u128 << vb) + 3 * (1u128 << MASK_BITS) <= MODULUS / 2, "spline_v2: value bits {vb}");
        // `q mod 2^R` is uniform only if `q` has at least `R` uniform bits.
        assert!(MASK_BITS >= s + rb as u32 + 1, "spline_v2: shift {s} leaves fewer than R = {rb} mask bits");
        let prm = (s >= 1).then(|| RnsTruncParams::deployed(vb, s));
        let hint = pc == PointCheck::Hint;
        let nbit = fb + 1 + hint as usize;
        let n = x.len();
        let tab = |i: usize| -> usize { spec.tab_of.map(|v| v[i] as usize).unwrap_or(0) };
        self.spline_gates += n as u64;
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let rmask = (1u64 << rb) - 1;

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

        // `A = q_da mod 2^R` (known to `d`, `a`), `B = q_db mod 2^R` (known to `d`, `b`); zeros elsewhere.
        let mut av: Vec<u64> = qv[pidx(d, a)].iter().map(|&q| (q as u64) & rmask).collect();
        let bv: Vec<u64> = qv[pidx(d, b)].iter().map(|&q| (q as u64) & rmask).collect();
        if me == d && n > 0 && self.fire("rs_dealer_q") {
            // The dealer uses `A + 2^F` (one bucket) for the pair `{d, a}`, in its key and in its pair-value shares.
            av[0] = (av[0] + (1u64 << fb)) & rmask;
        }
        let ints = |v: &[u64], f: &dyn Fn(u64) -> u64| -> Vec<i128> { v.iter().map(|&w| f(w) as i128).collect() };
        let lowf = |w: u64| w & ((1u64 << fb) - 1);
        let topf = |w: u64| w >> fb;
        let pv_top = self.pair_value(d, a, &ints(&av, &topf)).add(&self.pair_value(d, b, &ints(&bv, &topf)));
        let pv_low = self.pair_value(d, a, &ints(&av, &lowf)).add(&self.pair_value(d, b, &ints(&bv, &lowf)));

        let kb_cw = Vdpf2Key::key_bytes(kbits, 2 * l, 2 * l) - 16;
        const CH: usize = 256;
        let chunks = n.div_ceil(CH);
        // Plane-`q` table columns: the integer coefficients (centered lift of the `Fp61` ones) modulo `m61`.
        let coef_q: Vec<Vec<Vec<u64>>> = spec.tables.iter().map(|t| t.c.iter().map(|col| col.iter().map(|&v| m61_from_i128(fp_signed(v))).collect()).collect()).collect();
        let nd = n * nbit + n;

        let zero_chal = || Chal { pw: vec![], pw2: vec![], xp: vec![], lam: [0; 3], g1: 0, s: 0 };
        let (y, dealt, sc, chp, chq) = if me == d {
            let mut el: Vec<DealtElem> = (0..n).map(|i| decompose(av[i], bv[i], fb, kb, hint)).collect();
            self.dealer_deviations(&mut el, &av, &bv, fb, kb);
            let live_blend = self.tamper.as_deref() == Some("rs_blend") && !self.tamper_fired;
            if live_blend {
                self.fire("rs_blend");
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
                    let (mut ka, _kb) = vdpf2_gen_split(g, kbits, e.alpha, e.alpha_q, &bp, &bq, seed_a, seed_b);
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
                    vals.extend(FQ::rands(&mut own, n));
                    self.deal2_dealer::<FQ>(a, b, c, &vals, &mut off);
                } else {
                    vals.extend(FP::rands(&mut own, n));
                    self.deal2_dealer::<FP>(a, b, c, &vals, &mut off);
                }
            }
            self.dealt_elements.fetch_add((2 * nd) as u64, std::sync::atomic::Ordering::Relaxed);
            let mut to_b = cws.clone();
            to_b.extend(enc_u64(&off));
            self.net.exchange(vec![(a, cws), (b, to_b)], &[], Traffic::Offline);
            self.open2(d, &xhat);
            // The challenges are zero at `d`, whose shares of every challenged form are zero.
            (Au2::zeros(n), Au2::zeros(nd), vec![Au2::zeros(n); 9], zero_chal(), zero_chal())
        } else {
            let lead = me == a;
            let other = if lead { b } else { a };
            let msg = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert!(msg.len() >= n * kb_cw, "malformed spline keys: {} bytes", msg.len());
            let (cws, rest) = msg.split_at(n * kb_cw);
            let words = if lead {
                assert!(rest.is_empty(), "malformed spline keys: {} bytes", msg.len());
                Vec::new()
            } else {
                let w = dec_u64(rest);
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
            let mut hats: Vec<u64> = (0..n)
                .map(|i| {
                    let xh = crt_centered(zp[i], zq[i], pinv);
                    let cpub = if s >= 1 { output_public(xh, s) } else { xh };
                    (cpub - xmin_ticks as i128 - qab[i]).rem_euclid(1i128 << rb) as u64
                })
                .collect();
            if lead && n > 0 && self.fire("rs_eval_q") {
                // A pair member of `{a, b}` shifts by `q_ab + 2^F`: its own share is read one bucket off.
                hats[0] = (hats[0] + rmask + 1 - (1u64 << fb)) & rmask;
            }
            let mut chs = Stream::new(&self.pair[other], "rs2/chal", c);
            let (chp, chq) = (Chal::draw::<FP>(&mut chs, kb, l), Chal::draw::<FQ>(&mut chs, kb, l));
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
            let res: Vec<Vec<[[(u64, u64); 10]; 2]>> = par_map(chunks, |chn| {
                let mut scr = Vdpf2Scratch::new();
                let (mut fp_, mut fq_) = (vec![0u64; kb * 2 * l], vec![0u64; kb * 2 * l]);
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let ti = tab(i);
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = Vdpf2Key::from_cw_bytes(kbits, 2 * l, 2 * l, party_bit, root, &cws[i * kb_cw..(i + 1) * kb_cw]).expect("malformed spline key");
                        vdpf2_eval_full_into(g, &key, &mut fp_, &mut fq_, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fb) as usize;
                        let hl = hat & ((1u64 << fb) - 1);
                        [key_forms::<FP>(&fp_, kb, l, &spec.tables[ti].c, top, hl, &chp, kdp), key_forms::<FQ>(&fq_, kb, l, &coef_q[ti], top, hl, &chq, kdq)]
                    })
                    .collect()
            });
            let res: Vec<[[(u64, u64); 10]; 2]> = res.into_iter().flatten().collect();
            let col = |k: usize| Au2 {
                p: Au { v: res.iter().map(|r| r[0][k].0).collect(), m: res.iter().map(|r| r[0][k].1).collect() },
                q: Au { v: res.iter().map(|r| r[1][k].0).collect(), m: res.iter().map(|r| r[1][k].1).collect() },
            };
            (col(0), dealt, (1..10).map(col).collect(), chp, chq)
        };
        let bits = part2(&dealt, 0..n * nbit);
        let rho = part2(&dealt, n * nbit..nd);
        let tested = self.checks.bind;

        // 1. MAC half, per plane: open `X + rho` (MAC-checked).
        let bk = self.checks.mac;
        self.checks.mac = bk && tested;
        self.open_pair2(d, &sc[0].add(&rho));
        self.checks.mac = bk;

        // The bit combinations: `S = sum_(i <= F) 2^i b_i`, `r_low`, `c`, and the hint `c2`.
        let sbits = bit_comb(&bits, nbit, 0, fb + 1);
        let rlow = bit_comb(&bits, nbit, 0, fb);
        let cbit = bit_comb(&bits, nbit, fb, fb + 1);
        let (a0, b0, c0, ii, al, cl, c1, c2) = (&sc[1], &sc[2], &sc[3], &sc[4], &sc[5], &sc[6], &sc[7], &sc[8]);
        let rprime = pv_top.add(&cbit);
        let ir = if hint { ii.add(&sub2(&rprime, &scale_int(&bit_comb(&bits, nbit, fb + 1, fb + 2), kb as i128))) } else { ii.add(&rprime) };

        // 2. Squares from custodian `d + 2` (not the key dealer); every challenge is folded into the squared inputs.
        let srl = scale2(&rlow, chp.s, chq.s);
        let mut sq_parts: Vec<&Au2> = vec![&bits, a0];
        let (cpa, cma) = (cl.add(a0), sub2(cl, a0));
        sq_parts.push(&cpa);
        sq_parts.push(&cma);
        if hint {
            sq_parts.push(&ir);
        }
        if l == 3 {
            sq_parts.push(&srl);
        }
        let sq_in = cat2(&sq_parts);
        let sqs = self.square2(&sq_in, (d + 2) % 3);
        let mut at = 0;
        let mut take = |k: usize| {
            let r = part2(&sqs, at..at + k);
            at += k;
            r
        };
        let sq_bits = take(n * nbit);
        let (sq_a0, sq_cpa, sq_cma) = (take(n), take(n), take(n));
        let sq_ir = if hint { Some(take(n)) } else { None };
        let sq_srl = if l == 3 { Some(take(n)) } else { None };

        // 3. Cubic alternative: `(I + r')(I + r' - K)(I + r' - 2K) = 0` with sacrificed degree-3 tuples.
        if !hint {
            self.poly_check2(&ir, &[0, kb as i64, 2 * kb as i64], (d + 2) % 3, "rs_point_tuple", tested);
        }

        // 4. Zero tests: bits `b^2 - b`; one-hot `A_0^2 - B_0`; support `4 A_lambda - ((C_lambda + A_0)^2 - (C_lambda - A_0)^2)`;
        //    unit `C_0 - 1`; point `(I + r_top)^2 - K (I + r_top)`; payload `gamma_1 (C_1 - r_low) [+ s^2 C_2 - (s r_low)^2]`;
        //    carry `S - (A_low + B_low)`.
        let mut zt = Au2::default();
        if self.checks.bits {
            zt = cat2(&[&zt, &sub2(&sq_bits, &bits)]);
            self.bit_checked += n as u64;
        }
        if tested {
            let t1 = sub2(&sq_a0, b0);
            let t2 = sub2(&scale_int(al, 4), &sub2(&sq_cpa, &sq_cma));
            let t3 = self.add_const2(c0, -1);
            let mut t5 = scale2(&sub2(c1, &rlow), chp.g1, chq.g1);
            if let Some(sq) = &sq_srl {
                let s2 = (FP::mul(chp.s, chp.s), FQ::mul(chq.s, chq.s));
                t5 = t5.add(&sub2(&scale2(c2, s2.0, s2.1), sq));
            }
            let t6 = sub2(&sbits, &pv_low);
            zt = cat2(&[&zt, &t1, &t2, &t3, &t5, &t6]);
            if let Some(sq) = &sq_ir {
                zt = cat2(&[&zt, &sub2(sq, &scale_int(&ir, kb as i128))]);
            }
        }
        if zt.len() > 0 {
            self.zero_test2(&zt);
        }
        self.spline_bound += n as u64;
        // Union bound over this run's openings, as `trunc_rns` (`opening_stat_dist`).
        self.rns_stat_dist += n as f64 * 2f64.powi(vb as i32 + 1 - MASK_BITS as i32);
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
        for (cls, planes) in [("rs_carry", (true, true)), ("rs_carry_q", (false, true))] {
            if !live(self, cls) {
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
                planes.0 || alpha_w >> 3 == el[i].alpha >> 3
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

    /// Dealer side of a two-plane dealing to its evaluators (one plane): `a`'s value shares and MAC bases come from
    /// `seed(d, a)`, `b` receives the value and MAC corrections (appended to `off`).
    fn deal2_dealer<F: Fld>(&self, a: usize, b: usize, c: u64, vals: &[u64], off: &mut Vec<u64>) {
        let nd = vals.len();
        let sa = F::rands(&mut self.ps(a, &format!("rs2/deal/{}", F::TAG), c), nd);
        let mu = F::rands(&mut self.ps(a, &format!("rs2/dmac/{}", F::TAG), c), nd);
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        off.extend(F::vsub(vals, &sa));
        off.extend(vals.iter().zip(&mu).map(|(&v, &u)| F::sub(F::mul(kd, v), u)));
    }

    /// Evaluator side of [`Party::deal2_dealer`]: the authenticated dealt values (one plane), pair-held by `d`'s
    /// evaluators; `b` reads its part of `msg` at `pos`.
    fn deal2_eval<F: Fld>(&self, d: usize, c: u64, nd: usize, msg: &[u64], pos: &mut usize) -> Au {
        let lead = self.id == (d + 1) % 3;
        let (sh, base) = if lead {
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
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&mine))], &[other], Traffic::Online).pop().unwrap());
        check_layout(&th, &[(n, P61), (n, M61)], "pair opening half");
        let op = FP::vadd(&w.p.v, &th[..n]);
        let oq = FQ::vadd(&w.q.v, &th[n..]);
        self.record(d, &op, &w.p.m);
        self.record_q(d, &oq, &w.q.m);
    }

    /// Dealer side of one plane's square tuple `(alpha, alpha^2)` with dealt MACs: `a`'s shares and MAC bases from
    /// `seed(d, a)`, `b`'s `alpha` from `seed(d, b)` and the rest in the message. `bad`: `alpha^2 + TAMPER_DELTA` for
    /// element 0 (consistent MAC).
    fn deal_sq<F: Fld>(&self, a: usize, b: usize, c: u64, n: usize, bad: bool, off: &mut Vec<u64>) {
        let mut sa = self.ps(a, &format!("rs2/sq/a/{}", F::TAG), c);
        let al_b = F::rands(&mut self.ps(b, &format!("rs2/sq/b/{}", F::TAG), c), n);
        let al_a = F::rands(&mut sa, n);
        let al = F::vadd(&al_a, &al_b);
        let mut al2: Vec<u64> = al.iter().map(|&v| F::mul(v, v)).collect();
        if bad && n > 0 {
            al2[0] = F::add(al2[0], TAMPER_DELTA);
        }
        off.extend(F::vsub(&al2, &F::rands(&mut sa, n)));
        let mut mu = self.ps(a, &format!("rs2/sq/mac/{}", F::TAG), c);
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        for v in [&al, &al2] {
            let u = F::rands(&mut mu, n);
            off.extend(v.iter().zip(&u).map(|(&x, &w)| F::sub(F::mul(kd, x), w)));
        }
    }

    /// Evaluator side of [`Party::deal_sq`]: shares and MAC shares of `alpha`, `alpha^2`.
    #[allow(clippy::type_complexity)]
    fn recv_sq<F: Fld>(&self, d: usize, c: u64, n: usize, msg: &[u64], pos: &mut usize) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let lead = self.id == (d + 1) % 3;
        let take = |pos: &mut usize| {
            let v = msg[*pos..*pos + n].to_vec();
            *pos += n;
            v
        };
        let (al, al2, ua, ua2) = if lead {
            let mut s = self.ps(d, &format!("rs2/sq/a/{}", F::TAG), c);
            let (al, al2) = (F::rands(&mut s, n), F::rands(&mut s, n));
            let mut mu = self.ps(d, &format!("rs2/sq/mac/{}", F::TAG), c);
            (al, al2, F::rands(&mut mu, n), F::rands(&mut mu, n))
        } else {
            let al = F::rands(&mut self.ps(d, &format!("rs2/sq/b/{}", F::TAG), c), n);
            (al, take(pos), take(pos), take(pos))
        };
        let kd = self.dkf::<F>(d);
        let mac = |u: &[u64], v: &[u64]| -> Vec<u64> { u.iter().zip(v).map(|(&x, &y)| F::add(x, F::mul(kd, y))).collect() };
        let (mal, mal2) = (mac(&ua, &al), mac(&ua2, &al2));
        (al, al2, mal, mal2)
    }

    /// One plane of the evaluators' square from the opened `e = x - alpha`: `x^2 = e^2 + 2 e alpha + alpha^2`.
    fn sq_plane<F: Fld>(&self, d: usize, lead: bool, e: &[u64], al: &[u64], al2: &[u64], mal: &[u64], mal2: &[u64]) -> Au {
        let k = self.kpf::<F>(d);
        let n = e.len();
        let mut v = Vec::with_capacity(n);
        let mut m = Vec::with_capacity(n);
        for i in 0..n {
            let ee = F::mul(e[i], e[i]);
            let te = F::add(e[i], e[i]);
            let mut x = F::add(F::mul(te, al[i]), al2[i]);
            if lead {
                x = F::add(x, ee);
            }
            v.push(x);
            m.push(F::add(F::add(F::mul(k, ee), F::mul(te, mal[i])), mal2[i]));
        }
        Au { v, m }
    }

    /// Authenticated `x^2` in both planes for any sharing of `x`, from a square tuple per plane dealt by `dealer`
    /// (no sacrifice: the caller's checks must be such that a bad tuple only adds a constant to a residual, see the
    /// module doc). One offline message, one opening round; pair-held by `dealer`'s evaluators.
    pub(super) fn square2(&mut self, x: &Au2, dealer: usize) -> Au2 {
        let n = x.len();
        let (c, d, a, b) = self.begin(Some(dealer));
        let me = self.id;
        if me == d {
            let bad = self.fire("rs_sq_tuple");
            let mut off = Vec::with_capacity(6 * n);
            self.deal_sq::<FP>(a, b, c, n, bad, &mut off);
            self.deal_sq::<FQ>(a, b, c, n, false, &mut off);
            self.dealt_elements.fetch_add((4 * n) as u64, std::sync::atomic::Ordering::Relaxed);
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            self.open2(d, x);
            return Au2::zeros(n);
        }
        let lead = me == a;
        let msg = if lead {
            Vec::new()
        } else {
            let m = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            check_layout(&m, &[(3 * n, P61), (3 * n, M61)], "square tuples");
            m
        };
        let mut pos = 0;
        let (alp, al2p, malp, mal2p) = self.recv_sq::<FP>(d, c, n, &msg, &mut pos);
        let (alq, al2q, malq, mal2q) = self.recv_sq::<FQ>(d, c, n, &msg, &mut pos);
        assert_eq!(pos, msg.len());
        let xma = Au2 { p: Au { v: FP::vsub(&x.p.v, &alp), m: FP::vsub(&x.p.m, &malp) }, q: Au { v: FQ::vsub(&x.q.v, &alq), m: FQ::vsub(&x.q.m, &malq) } };
        let (ep, mep, eq, meq) = self.open2(d, &xma);
        self.record(d, &ep, &mep);
        self.record_q(d, &eq, &meq);
        Au2 { p: self.sq_plane::<FP>(d, lead, &ep, &alp, &al2p, &malp, &mal2p), q: self.sq_plane::<FQ>(d, lead, &eq, &alq, &al2q, &malq, &mal2q) }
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
            let md = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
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
        cubic: bool,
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
        let mac = Cfg { weaken_mac: true, ..Default::default() };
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
            // A blended key (plane p value half): the one-hot check, and the MAC checks (the MAC half is unchanged).
            ("rs_blend", bind_mac, false, true),
            // The dealer keys and authenticates with q_da + 2^F: the pair-value MAC and the point check.
            ("rs_dealer_q", bind_mac, false, true),
            // An evaluator shifts by q_ab + 2^F: its key share is read one bucket off; the output's MAC check.
            ("rs_eval_q", mac, false, true),
            // Plane-mixed carry: plane q deals the wrong carry (key, payload, bits of that plane follow it).
            ("rs_carry_q", bits, false, true),
            // Plane-mixed payload: plane q reads r_low + 1.
            ("rs_payload_q", bind, false, true),
        ] {
            for (first, x0) in [("steep", X_STEEP), ("flat", X_FLAT)] {
                let tag = format!("dev-{class}-{first}");
                let ts = trials(x0);
                let real = run(&tag, Cfg { tamper: Some((class, 3)), ..Default::default() }, &spec, &ts);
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

    /// The zero test's hand-over is padded: no custodian reads its own missing key part `-Delta_r`. Under
    /// [`PointCheck::Cubic`] the zero test's dealer is the key dealer `d`, whose MAC share of the unit test `C_0 - 1` is
    /// the bare constant term `-Delta_(d+1)`; with the raw hand-over (`raw_handover`) custodian `d + 1` reads it.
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
                        let tabs = [steep_table()];
                        let spec = SplineSpec { tables: &tabs, tab_of: None, in_frac: 19, val_bits: 21 };
                        // Calls rotate the zero test's dealer through every custodian.
                        for r in 0..3 {
                            let xa = p.pair_value(1, 2, &[X_STEEP + r, X_FLAT]);
                            // The cubic variant's extra gate makes the zero test's dealer the key dealer, whose share
                            // of `C_0 - 1` is the bare constant term `-Delta_(d+1)`.
                            let _ = p.spline_rns(&spec, &xa, PointCheck::Cubic);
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
            // The flush: one 32-byte digest each way per pair that recorded something.
            assert!(bytes >= model && bytes - model <= 6 * 32, "{name}: measured {bytes} against the itemization {model}");
        }
    }
}
