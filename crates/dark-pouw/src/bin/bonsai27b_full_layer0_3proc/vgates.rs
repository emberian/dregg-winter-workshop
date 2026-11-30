//! Verified nonlinear gates: every output is an authenticated linear function of MAC-checked openings and
//! dealt authenticated values, and every gate runs under two dealers whose outputs are compared.
//!
//! ## Field-linear truncation ([`Party::trunc_lin`])
//! For `|x| < 2^vb`, `V = x + 2^vb` lies in `[0, H)`, `H = (p - 1)/2`. The dealer samples `u` uniform in
//! `Fp61`; the evaluators open `z = x + u` (MAC-checked; the dealer's share goes to both, its MAC share to `a`).
//! With `z' = z + 2^vb`, `V = z' - U` over the integers for `U = u - p [u > H] [z' < H]`, so with the dealt
//! authenticated floors `F_lo = floor((u - p [u > H]) / 2^s)` and `F_hi = floor(u / 2^s)`,
//!
//! `y = floor((z' + half) / 2^s) - 2^(vb - s) - (z' < H ? F_lo : F_hi)`
//!
//! equals `floor((x + half) / 2^s) + c`, `c in {0, 1}` (`trunc_lin_exact` in `lean/Hfhss/VerifiedGates.lean`).
//! The output is a public constant minus a dealt authenticated value, so an evaluator can deviate only in the
//! opening of `z`, which the MAC check covers. A corrupt dealer can choose wrong floors; that is what the second
//! run is for.
//!
//! ## Dual dealers ([`Party::trunc_v`], [`Party::spline_v`])
//! Each gate runs twice, with dealers `d` and `d + 1`. A corrupt custodian deals at most one of the two runs and is
//! an evaluator in the other, where an honest dealer makes its output correct. Truncation outputs may differ by the
//! carry `c`, so `delta = y_1 - y_2` is checked to satisfy `delta^3 = delta` ([`Party::poly_check`]). Each spline run
//! evaluates bucket `b` or `b + 1` of the input (depending on its own mask), so `|y_1 - y_2|` is range-checked against
//! the table's adjacent-bucket discrepancy `dmax` ([`adjacent_discrepancy`]). A corrupt dealer therefore moves a
//! truncation by at most one unit beyond the honest carry and a spline output by about `3 dmax`; the truncation's
//! carry check also leaks, through whether it aborts, a predicate of the discarded low bits (selective failure, open).
//!
//! ## Polynomial checks ([`Party::poly_check`])
//! `P(x) = prod_r (x - r) = 0` for public roots: the dealer deals an authenticated power tuple
//! `(alpha, alpha^2, ..., alpha^K)`, the pair opens `e = x - alpha` (MAC-checked), and `P(x)` is a public linear
//! combination of the tuple (`x^j = sum_i binom(j, i) e^(j-i) alpha^i`). The tuple is sacrificed against a second
//! tuple: with `rho = t alpha - alpha'` opened, `t^j alpha^j - (rho + alpha')^j` must vanish for every `j`.
//! Every "must vanish" is a MAC-only zero test: each side appends its MAC share of the value, which passes the
//! stream comparison only if `Delta w = 0`, i.e. `w = 0` (no value traffic at all).
//!
//! ## Range checks ([`Party::range_check`])
//! `w + off in [0, 2^k)` is checked as `y = floor((w + off) / 2^(k - j))` (verified truncation, `vb = 58`) with
//! `y in {0, ..., 2^j}`. Accepting proves `w + off in [-2^(k - j + 1), (2^j + 2) 2^(k - j))`, also when
//! `w + off` lies outside the truncation's domain (`range_check_sound`).

use super::*;
use dark_nonlin::aes_ggm::{vdpf_gen, vdpf_eval_full_into, VdpfScratch};
use dark_nonlin::field61::fp61_dot_rot;

const HQ: u64 = (P61 - 1) / 2;

/// Upper bound on `|p_b(o) - p_(b+1)(o - 2^F)|` over `o in [0, 2^F]` and every in-window bucket pair, in `Q_out` units:
/// both runs of a verified spline evaluate one of these two polynomials at the same input.
pub(super) fn adjacent_discrepancy(t: &VecSplineTable) -> u64 {
    let h = (1u64 << t.frac_bits) as f64;
    let d = t.degree;
    let mut worst = 0f64;
    for b in 0..t.buckets() - 1 {
        // q(o) = sum_j c_j[b] o^j - sum_j c_j[b + 1] (o - h)^j, as coefficients in o.
        let mut q = vec![0f64; d + 1];
        for j in 0..=d {
            let c0 = fp_signed(t.c[j][b]) as f64;
            let c1 = fp_signed(t.c[j][b + 1]) as f64;
            q[j] += c0;
            for i in 0..=j {
                q[i] -= c1 * binom(j, i) as f64 * (-h).powi((j - i) as i32);
            }
        }
        let ev = |o: f64| q.iter().rev().fold(0f64, |acc, &c| acc * o + c);
        let mut pts = vec![0f64, h];
        // Critical points: roots of q'(o) (degree <= 2).
        let (a2, a1, a0) = (if d >= 3 { 3.0 * q[3] } else { 0.0 }, if d >= 2 { 2.0 * q[2] } else { 0.0 }, q[1]);
        if a2 != 0.0 {
            let disc = a1 * a1 - 4.0 * a2 * a0;
            if disc >= 0.0 {
                pts.push((-a1 + disc.sqrt()) / (2.0 * a2));
                pts.push((-a1 - disc.sqrt()) / (2.0 * a2));
            }
        } else if a1 != 0.0 {
            pts.push(-a0 / a1);
        }
        for o in pts {
            if (0.0..=h).contains(&o) {
                worst = worst.max(ev(o).abs());
            }
        }
    }
    // f64 evaluation of values below 2^62: absolute error far below 2^12.
    (worst * (1.0 + 1e-9)) as u64 + (1 << 12)
}

fn coin_hash(seed: &[u8; 32]) -> [u8; 32] {
    let mut h = [0u8; 32];
    turboshake128(&[b"bonsai3proc/coin-commit/v1".as_slice(), seed].concat(), 0x1F, &mut h);
    h
}

/// Coefficients over `Fp61` of the polynomial of degree `< points.len()` through `(x_i, y_i)` (distinct `x_i`).
pub(crate) fn interp_coeffs(points: &[(i64, i64)]) -> Vec<u64> {
    let n = points.len();
    let inv = |a: u64| -> u64 {
        let mut r = 1u64;
        let (mut b, mut e) = (a, P61 - 2);
        while e > 0 {
            if e & 1 == 1 {
                r = fp61_mul(r, b);
            }
            b = fp61_mul(b, b);
            e >>= 1;
        }
        r
    };
    let mut out = vec![0u64; n];
    for (i, &(xi, yi)) in points.iter().enumerate() {
        // basis_i(x) = prod_{j != i} (x - x_j) / (x_i - x_j)
        let mut basis: Vec<u64> = vec![1];
        let mut den = 1u64;
        for (j, &(xj, _)) in points.iter().enumerate() {
            if j == i {
                continue;
            }
            let mut nb = vec![0u64; basis.len() + 1];
            for (k, &v) in basis.iter().enumerate() {
                nb[k + 1] = fp61_add(nb[k + 1], v);
                nb[k] = fp61_sub(nb[k], fp61_mul(v, fp_from_i128(xj as i128)));
            }
            basis = nb;
            den = fp61_mul(den, fp_from_i128((xi - xj) as i128));
        }
        let sc = fp61_mul(fp_from_i128(yi as i128), inv(den));
        for (k, &v) in basis.iter().enumerate() {
            out[k] = fp61_add(out[k], fp61_mul(sc, v));
        }
    }
    out
}

fn binom(n: usize, k: usize) -> u64 {
    (0..k).fold(1u64, |acc, i| acc * (n - i) as u64 / (i as u64 + 1))
}

fn fpow(x: u64, e: usize) -> u64 {
    (0..e).fold(1u64, |acc, _| fp61_mul(acc, x))
}

/// Coefficients `c_0..c_K` of `prod_r (x - r)`.
fn root_poly(roots: &[i64]) -> Vec<u64> {
    let mut c: Vec<i128> = vec![1];
    for &r in roots {
        let mut n = vec![0i128; c.len() + 1];
        for (i, &v) in c.iter().enumerate() {
            n[i + 1] += v;
            n[i] -= v * r as i128;
        }
        c = n;
    }
    c.into_iter().map(fp_from_i128).collect()
}

impl Party {
    /// Dealer's share of `x` (value to both evaluators, MAC to `a`) and both evaluators' halves of an opening of
    /// `x + mask` in one round. Returns `(opened, MAC share of the opened value)` at `a`/`b`.
    fn open_masked(&mut self, d: usize, x: &Au, mask_v: &[u64], mask_m: &[u64], extra: &[u64], tclass: &str) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let lead = self.id == a;
        let other = if lead { b } else { a };
        let mut mine = vadd(&x.v, mask_v);
        mine.extend_from_slice(extra);
        if lead && self.fire(tclass) {
            mine[0] = fp61_add(mine[0], TAMPER_DELTA);
        }
        if lead && tclass == "pc_open" {
            if let Some(sh) = self.hide_shift.take() {
                mine[0] = fp61_add(mine[0], sh);
            }
        }
        let r = self.net.exchange(vec![(other, enc_u64(&mine))], &[d, other], Traffic::Online);
        let (fd, th) = (dec_u64(&r[0]), dec_u64(&r[1]));
        let ne = extra.len();
        let opened: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mine[i], th[i]), fd[i])).collect();
        let ex: Vec<u64> = (0..ne).map(|i| fp61_add(mine[n + i], th[n + i])).collect();
        let mut mz = vadd(&x.m, mask_m);
        if lead {
            mz = vadd(&mz, &fd[n..2 * n]);
        }
        (opened, mz, ex)
    }

    /// Dealer side of [`Party::open_masked`]: hand its share of `x` to both evaluators.
    fn open_masked_dealer(&mut self, d: usize, x: &Au) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let mut ma = enc_u64(&x.v);
        ma.extend(enc_u64(&x.m));
        self.net.exchange(vec![(a, ma), (b, enc_u64(&x.v))], &[], Traffic::Online);
    }

    /// Field-linear truncation with dealer `d`: pair-held authenticated `floor((x + half)/2^s) + c`, `c in {0,1}`,
    /// for `|x| < 2^vb`. One online round.
    /// `primary`: this run's output is the one the caller keeps (only it can carry the suite's `trunc_dealer` deviation,
    /// so a weakened run without the dual check shows a corrupted live value, not a corrupted discarded replica).
    pub(super) fn trunc_lin(&mut self, x: &Au, vb: u32, s: u32, half: bool, d: usize, primary: bool) -> Au {
        let n = x.len();
        assert!(vb <= 58 && (1..=vb).contains(&s), "trunc_lin: vb {vb}, s {s}");
        let (c, d, a, b) = self.begin(Some(d));
        let me = self.id;
        if me == d {
            let mut own = self.os("tl/u", c);
            let mut sa = self.ps(a, "tl/a", c);
            let (ua, fla, fha) = (sa.fps(n), sa.fps(n), sa.fps(n));
            let mut u = Vec::with_capacity(n);
            let mut fl = Vec::with_capacity(n);
            let mut fh = Vec::with_capacity(n);
            for _ in 0..n {
                let uu = own.fp();
                let lo = uu as i128 - if uu > HQ { P61 as i128 } else { 0 };
                u.push(uu);
                fl.push(fp_from_i128(lo >> s));
                fh.push(fp_from_i128((uu as i128) >> s));
            }
            if primary && self.fire("trunc_dealer") {
                // Wrong floors with consistent MACs: only the second dealer's run can see it.
                fl[0] = fp61_add(fl[0], TAMPER_DELTA);
                fh[0] = fp61_add(fh[0], TAMPER_DELTA);
            }
            if primary && self.fire("bias_and_hide") {
                // Floors + 2 (output - 2, carry difference in {-3, -2, -1}); this custodian is the lead evaluator of the
                // carry check that follows and will shift its share of e by + 2 so the cube residual vanishes. Only the
                // MAC check of the opening of e can catch it.
                fl[0] = fp61_add(fl[0], 2);
                fh[0] = fp61_add(fh[0], 2);
                self.hide_shift = Some(2);
            }
            let mut off = vsub(&u, &ua);
            off.extend(vsub(&fl, &fla));
            off.extend(vsub(&fh, &fha));
            let mut mu = self.ps(a, "tl/mac", c);
            for full in [&u, &fl, &fh] {
                let m = mu.fps(n);
                off.extend(self.mac_corr(a, b, full, &m));
            }
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            self.open_masked_dealer(d, x);
            return Au::zeros(n);
        }
        let lead = me == a;
        let (us, fls, fhs, bu, bl, bh) = if lead {
            let mut s = self.ps(d, "tl/a", c);
            let (u, l, h) = (s.fps(n), s.fps(n), s.fps(n));
            let mut mu = self.ps(d, "tl/mac", c);
            (u, l, h, mu.fps(n), mu.fps(n), mu.fps(n))
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), 6 * n);
            let g = |k: usize| v[k * n..(k + 1) * n].to_vec();
            (g(0), g(1), g(2), g(3), g(4), g(5))
        };
        let (mu_, ml, mh) = (self.mac_of(d, &bu, &us), self.mac_of(d, &bl, &fls), self.mac_of(d, &bh, &fhs));
        let (zraw, mz, _) = self.open_masked(d, x, &us, &mu_, &[], "trunc_open");
        self.record(d, &zraw, &mz);
        let k = self.kp(d);
        let off = 1u64 << vb;
        let hv: u128 = if half { 1u128 << (s - 1) } else { 0 };
        let base = 1i128 << (vb - s);
        let mut y = Au { v: Vec::with_capacity(n), m: Vec::with_capacity(n) };
        for i in 0..n {
            let z = fp61_add(zraw[i], off);
            let low = z < HQ;
            let cpub = fp_from_i128(((z as u128 + hv) >> s) as i128 - base);
            let (fv, fm) = if low { (fls[i], ml[i]) } else { (fhs[i], mh[i]) };
            y.v.push(if lead { fp61_sub(cpub, fv) } else { fp61_sub(0, fv) });
            y.m.push(fp61_sub(fp61_mul(k, cpub), fm));
        }
        y
    }

    /// Verified truncation: `trunc_lin` under dealers `d` and `d + 1`, `delta^3 = delta` on their difference.
    /// Pair-held by `d`'s evaluators. `dealer` fixes `d` (default: rotating).
    pub fn trunc_v(&mut self, x: &Au, vb: u32, s: u32, half: bool, dealer: Option<usize>) -> Au {
        let d1 = dealer.unwrap_or((self.call % 3) as usize);
        let y1 = self.trunc_lin(x, vb, s, half, d1, true);
        let y2 = self.trunc_lin(x, vb, s, half, (d1 + 1) % 3, false);
        if self.checks.dual {
            // Dealer `d + 2` is neither truncation dealer: if it is corrupt, both runs are honest and `delta` is in
            // `{-1, 0, 1}` whatever the data, so a bad tuple can only cause an abort; no sacrifice is needed.
            let delta = Au { v: vsub(&y1.v, &y2.v), m: vsub(&y1.m, &y2.m) };
            self.poly_check(&delta, &[-1, 0, 1], (d1 + 2) % 3, false, "cube_tuple");
        }
        if self.checks.range {
            // `round(x / 2^s) + c + 2^(vb - s)` lies in `[0, 2^(vb - s + 2))` for every in-range `x`.
            let k = vb - s + 2;
            let yo = self.add_const(&y1, 1u64 << (vb - s));
            self.range_check(&yo, k);
        }
        y1
    }

    /// `prod_r (x - r) = 0` for every entry of `x` (any sharing), as a MAC-only zero test of [`Party::poly_core`].
    pub(super) fn poly_check(&mut self, x: &Au, roots: &[i64], dealer: usize, sacrifice: bool, tclass: &str) {
        let y = self.poly_core(x, &root_poly(roots), dealer, sacrifice, tclass);
        if self.id != dealer {
            self.record_test(dealer, &y.m);
        }
    }

    /// Authenticated `P(x)` with a rotating dealer and no sacrifice: for values whose correctness a later check covers
    /// (the Mode B carry, checked end to end by the Freivalds test).
    pub fn poly_eval(&mut self, x: &Au, coef: &[u64], tclass: &str) -> Au {
        let d = (self.call % 3) as usize;
        self.poly_core(x, coef, d, false, tclass)
    }

    /// Authenticated `P(x) = sum_j coef_j x^j` (pair-held by `dealer`'s evaluators) from an authenticated power tuple
    /// of degree `K = coef.len() - 1`; with `sacrifice` the tuple is checked against a second one.
    pub(super) fn poly_core(&mut self, x: &Au, coef: &[u64], dealer: usize, sacrifice: bool, tclass: &str) -> Au {
        let n = x.len();
        let kk = coef.len() - 1;
        assert!(kk >= 2);
        let (c, d, a, b) = self.begin(Some(dealer));
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "pc/a", c);
            let mut sb = self.ps(b, "pc/b", c);
            // a: alpha, alpha'; then a's shares of alpha^2..K and alpha'^2..K.
            let (al_a, al2_a) = (sa.fps(n), sa.fps(n));
            let (al_b, al2_b) = (sb.fps(n), sb.fps(n));
            let al = vadd(&al_a, &al_b);
            let al2 = vadd(&al2_a, &al2_b);
            let mut off = Vec::with_capacity((4 * kk - 2) * n);
            let mut pw: Vec<Vec<u64>> = vec![al.clone()];
            let mut pw2: Vec<Vec<u64>> = vec![al2.clone()];
            for j in 2..=kk {
                pw.push((0..n).map(|i| fp61_mul(pw[j - 2][i], al[i])).collect());
                pw2.push((0..n).map(|i| fp61_mul(pw2[j - 2][i], al2[i])).collect());
            }
            let bad = self.fire(tclass);
            for j in 2..=kk {
                let sh_a = sa.fps(n);
                let mut cb = vsub(&pw[j - 1], &sh_a);
                if bad && j == 2 {
                    // alpha^2 + delta with a consistent MAC: only the sacrifice can see it.
                    cb[0] = fp61_add(cb[0], TAMPER_DELTA);
                    pw[1][0] = fp61_add(pw[1][0], TAMPER_DELTA);
                }
                off.extend(cb);
            }
            for j in 2..=kk {
                let sh_a = sa.fps(n);
                off.extend(vsub(&pw2[j - 1], &sh_a));
            }
            let mut mu = self.ps(a, "pc/mac", c);
            for j in 0..kk {
                let m = mu.fps(n);
                off.extend(self.mac_corr(a, b, &pw[j], &m));
            }
            for j in 0..kk {
                let m = mu.fps(n);
                off.extend(self.mac_corr(a, b, &pw2[j], &m));
            }
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            self.open_masked_dealer(d, x);
            return Au::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "pc/a" } else { "pc/b" }, c);
        let (al, al2) = (s.fps(n), s.fps(n));
        // pw[j - 1] = share of alpha^j
        let mut pw: Vec<Vec<u64>> = vec![al];
        let mut pw2: Vec<Vec<u64>> = vec![al2];
        let mut bases: Vec<Vec<u64>> = Vec::new();
        if lead {
            for _ in 2..=kk {
                pw.push(s.fps(n));
            }
            for _ in 2..=kk {
                pw2.push(s.fps(n));
            }
            let mut mu = self.ps(d, "pc/mac", c);
            for _ in 0..2 * kk {
                bases.push(mu.fps(n));
            }
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), (4 * kk - 2) * n);
            let g = |k: usize| v[k * n..(k + 1) * n].to_vec();
            for j in 0..kk - 1 {
                pw.push(g(j));
            }
            for j in 0..kk - 1 {
                pw2.push(g(kk - 1 + j));
            }
            for j in 0..2 * kk {
                bases.push(g(2 * kk - 2 + j));
            }
        }
        let mpw: Vec<Vec<u64>> = (0..kk).map(|j| self.mac_of(d, &bases[j], &pw[j])).collect();
        let mpw2: Vec<Vec<u64>> = (0..kk).map(|j| self.mac_of(d, &bases[kk + j], &pw2[j])).collect();
        let tch = Stream::new(&self.pair[other], "pc/coin", c).fp();
        let neg_al: Vec<u64> = pw[0].iter().map(|&v| fp61_sub(0, v)).collect();
        let neg_mal: Vec<u64> = mpw[0].iter().map(|&v| fp61_sub(0, v)).collect();
        let rho_me: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(tch, pw[0][i]), pw2[0][i])).collect();
        let (e, me_m, rho) = self.open_masked(d, x, &neg_al, &neg_mal, &rho_me, "pc_open");
        self.record(d, &e, &me_m);
        let k = self.kp(d);
        // Value and MAC shares of alpha^i for i = 0..K (alpha^0 = 1: public).
        let pm = |i: usize, idx: usize, mpw: &Vec<Vec<u64>>| -> u64 { if i == 0 { k } else { mpw[i - 1][idx] } };
        let pv = |i: usize, idx: usize| -> u64 { if i == 0 { if lead { 1 } else { 0 } } else { pw[i - 1][idx] } };
        let mut zv = Vec::with_capacity(n);
        let mut zm = Vec::with_capacity(n);
        let mut sac = Vec::with_capacity(n * (kk - 1));
        for idx in 0..n {
            let (mut acc, mut accv) = (0u64, 0u64);
            let ep: Vec<u64> = (0..=kk).map(|j| fpow(e[idx], j)).collect();
            for (j, &cj) in coef.iter().enumerate() {
                if cj == 0 {
                    continue;
                }
                for i in 0..=j {
                    let w = fp61_mul(cj, fp61_mul(binom(j, i), ep[j - i]));
                    acc = fp61_add(acc, fp61_mul(w, pm(i, idx, &mpw)));
                    accv = fp61_add(accv, fp61_mul(w, pv(i, idx)));
                }
            }
            zm.push(acc);
            zv.push(accv);
            if sacrifice && self.checks.sacrifice {
                let rp: Vec<u64> = (0..=kk).map(|j| fpow(rho[idx], j)).collect();
                for j in 2..=kk {
                    // t^j alpha^j - sum_i binom(j, i) rho^(j - i) alpha'^i
                    let mut m = fp61_mul(fpow(tch, j), mpw[j - 1][idx]);
                    for i in 0..=j {
                        m = fp61_sub(m, fp61_mul(fp61_mul(binom(j, i), rp[j - i]), pm(i, idx, &mpw2)));
                    }
                    sac.push(m);
                }
            }
        }
        if !sac.is_empty() {
            self.record_test(d, &sac);
            self.sacrificed += sac.len() as u64;
        }
        Au { v: zv, m: zm }
    }

    /// Zero test of an authenticated value under any sharing: the call's dealer hands its MAC share to `a`, and the
    /// pair appends its MAC shares to the stream as an opening of `0`. No value bytes.
    pub fn zero_test(&mut self, w: &Au) {
        let (_c, d, a, _b) = self.begin(None);
        let me = self.id;
        if me == d {
            self.net.exchange(vec![(a, enc_u64(&w.m))], &[], Traffic::Online);
            return;
        }
        let mut m = w.m.clone();
        if me == a {
            let md = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            m = vadd(&m, &md);
        }
        self.record_test(d, &m);
    }

    /// Commit to a fresh coin seed (`H(seed)` to both peers). Returns this custodian's seed and all commitments.
    pub fn coin_commit(&mut self, label: &str) -> ([u8; 32], [[u8; 32]; 3]) {
        let me = self.id;
        let mut st = self.os(label, self.call);
        self.call += 1;
        let mut seed = [0u8; 32];
        seed[..16].copy_from_slice(&st.block());
        seed[16..].copy_from_slice(&st.block());
        let h = coin_hash(&seed);
        let peers: Vec<usize> = (0..3).filter(|&j| j != me).collect();
        let r = self.net.exchange(peers.iter().map(|&j| (j, h.to_vec())).collect(), &peers, Traffic::Online);
        let mut com = [[0u8; 32]; 3];
        for (i, &j) in peers.iter().enumerate() {
            com[j].copy_from_slice(&r[i]);
        }
        com[me] = h;
        (seed, com)
    }

    /// Reveal the seeds, check them against the commitments, expand `n` public `Fp61` coins from all three.
    pub fn coin_reveal(&mut self, (seed, com): ([u8; 32], [[u8; 32]; 3]), n: usize) -> Vec<u64> {
        let me = self.id;
        let peers: Vec<usize> = (0..3).filter(|&j| j != me).collect();
        let r = self.net.exchange(peers.iter().map(|&j| (j, seed.to_vec())).collect(), &peers, Traffic::Online);
        let mut seeds = [[0u8; 32]; 3];
        seeds[me] = seed;
        for (i, &j) in peers.iter().enumerate() {
            seeds[j].copy_from_slice(&r[i]);
            assert_eq!(coin_hash(&seeds[j]), com[j], "custodian {me}: custodian {j} opened a coin seed that does not match its commitment");
        }
        let mut k = [0u8; 32];
        turboshake128(&seeds.concat(), 0x1F, &mut k);
        Stream::new(&k, "coin/expand", 0).fps(n)
    }

    /// `w in [0, 2^k)` with slack (module doc). Picks `j` so the proven interval stays inside the truncation
    /// domain `|.| < 2^58`.
    pub fn range_check(&mut self, w: &Au, k: u32) {
        // Proven interval `[-2^(k - j + 1), (2^j + 2) 2^(k - j))`; `j = 1` (roots `{0, 1, 2}`, a cube-sized tuple) unless
        // that interval would leave the `|.| < 2^58` truncation domain.
        let j: u32 = if k <= 56 { 1 } else { 2 };
        assert!(k > j && k <= 56, "range_check: k = {k}");
        let _ = j;
        let d1 = (self.call % 3) as usize;
        let y = self.trunc_v_inner(w, 58, k - j, d1);
        let roots: Vec<i64> = (0..=(1i64 << j)).collect();
        // Here an honest value may fail (out-of-range data), so a corrupt tuple dealer could hide that: sacrifice.
        self.poly_check(&y, &roots, (d1 + 2) % 3, true, "range_tuple");
        self.range_checked += w.len() as u64;
    }

    /// Verified truncation without the nested range check (used by [`Party::range_check`] itself).
    fn trunc_v_inner(&mut self, x: &Au, vb: u32, s: u32, d1: usize) -> Au {
        // Neither run is `primary`: the suite's value-truncation deviations never land inside a range check.
        let y1 = self.trunc_lin(x, vb, s, false, d1, false);
        let y2 = self.trunc_lin(x, vb, s, false, (d1 + 1) % 3, false);
        if self.checks.dual {
            // Dealer `d + 2` is neither truncation dealer: if it is corrupt, both runs are honest and `delta` is in
            // `{-1, 0, 1}` whatever the data, so a bad tuple can only cause an abort; no sacrifice is needed.
            let delta = Au { v: vsub(&y1.v, &y2.v), m: vsub(&y1.m, &y2.m) };
            self.poly_check(&delta, &[-1, 0, 1], (d1 + 2) % 3, false, "cube_tuple");
        }
        y1
    }

    /// Opening of `w` held 2-of-2 by `d`'s evaluators (`d` passes zeros), MAC-checked.
    pub fn open_pair(&mut self, d: usize, w: &Au, tclass: &str) -> Vec<u64> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            return Vec::new();
        }
        let other = if me == a { b } else { a };
        let mut mine = w.v.clone();
        if me == a && self.fire(tclass) {
            mine[0] = fp61_add(mine[0], TAMPER_DELTA);
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&mine))], &[other], Traffic::Online).pop().unwrap());
        let o = vadd(&mine, &th);
        self.record(d, &o, &w.m);
        o
    }

    // --------------------------------------------------------------------------------------------------
    // Verified spline
    // --------------------------------------------------------------------------------------------------

    /// Spline with a public evaluation point: input `tr` is the authenticated ring value (`|tr| < bnd`); the
    /// evaluators open `z = tr + u` (MAC-checked), evaluate the dealer's key for `r = u mod 2^R` at
    /// `hat = (z - bnd) mod 2^R` with `z` reduced to `[2 bnd, p)`, and read the MAC from the second half of the
    /// payload, `(Delta_a + Delta_b) (1, r_low, ...)`.
    ///
    /// With `pre` (`--dealer-free`), the keys, `u` and the MAC base of `u` come from the preprocessing phase
    /// ([`super::dealerfree`]); `d` only hands its share of `tr` to the evaluators.
    fn spline_lin(&mut self, spec: &SplineSpec, tr: &Au, bnd: u64, d: usize, pre: Option<super::dealerfree::PreSpline>) -> Au {
        let n = tr.len();
        let t0 = &spec.tables[0];
        let rmask = t0.ring_mask() as u64;
        let l = t0.payload_len();
        let kb = t0.buckets();
        let fbits = t0.frac_bits;
        let kb_cw = VdpfKey::key_bytes(t0.k_bits, 2 * l) - 16;
        let tab = |i: usize| -> &VecSplineTable { &spec.tables[spec.tab_of.map(|v| v[i] as usize).unwrap_or(0)] };
        const CH: usize = 512;
        let chunks = n.div_ceil(CH);
        let (c, d, a, b) = self.begin(Some(d));
        let me = self.id;
        if let Some(p) = &pre {
            assert_eq!(p.d, d);
        }
        if me == d && pre.is_some() {
            self.open_masked_dealer(d, tr);
            return Au::zeros(n);
        }
        if me == d {
            let (pa, pb, own) = (self.pair[a], self.pair[b], self.own);
            let kd = fp61_add(self.dk[a], self.dk[b]);
            let g = &self.ggm;
            let bad = self.tamper.as_deref() == Some("spline_dealer") && !self.tamper_fired;
            let blend = std::mem::replace(&mut self.tamper_onehot, false);
            let per: Vec<(Vec<u8>, Vec<u64>, Vec<u64>)> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "vs/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "vs/b", (c << 20) | ch as u64);
                let mut so = Stream::new(&own, "vs/own", (c << 20) | ch as u64);
                let (mut cws, mut ub, mut us) = (Vec::new(), Vec::new(), Vec::new());
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let u = so.fp();
                    let ua = sa.fp();
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let r = u & rmask;
                    let (r_top, r_low) = ((r >> fbits) as usize, r & ((1u64 << fbits) - 1));
                    let alpha = (kb - r_top) & (kb - 1);
                    let mut beta = vec![1u64; 2 * l];
                    for m in 1..l {
                        beta[m] = fp61_mul(beta[m - 1], r_low);
                    }
                    if bad && i == 0 {
                        // Wrong payload with a consistent MAC half: only the second dealer's run can see it.
                        beta[0] = fp61_add(beta[0], 1 << 20);
                    }
                    for m in 0..l {
                        beta[l + m] = fp61_mul(kd, beta[m]);
                    }
                    let (mut ka, _kb) = vdpf_gen(g, tab(i).k_bits, alpha, &beta, seed_a, seed_b);
                    if blend && i == 0 {
                        blend_adjacent_leaf_slots(&mut ka, alpha, 0x1234_5678);
                    }
                    cws.extend_from_slice(&ka.cw_bytes());
                    ub.push(fp61_sub(u, ua));
                    us.push(u);
                }
                (cws, ub, us)
            });
            if bad {
                self.fire("spline_dealer");
            }
            let mut cws = Vec::new();
            let (mut ub, mut us) = (Vec::new(), Vec::new());
            for (cw, b_, u_) in per {
                cws.extend_from_slice(&cw);
                ub.extend(b_);
                us.extend(u_);
            }
            let mu = self.ps(a, "vs/mac", c).fps(n);
            let mut to_b = cws.clone();
            to_b.extend(enc_u64(&ub));
            to_b.extend(enc_u64(&self.mac_corr(a, b, &us, &mu)));
            self.net.exchange(vec![(a, cws), (b, to_b)], &[], Traffic::Offline);
            self.open_masked_dealer(d, tr);
            return Au::zeros(n);
        }
        let lead = me == a;
        let (off, us, roots, base) = if let Some(p) = pre {
            let pd = p.data.expect("evaluator slot without correlations");
            assert_eq!(pd.cws.len(), n * kb_cw);
            (pd.cws, pd.u, pd.roots, pd.u_mac_base)
        } else {
            let off = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert_eq!(off.len(), n * kb_cw + if lead { 0 } else { 16 * n });
            let pd = self.pair[d];
            let lbl = if lead { "vs/a" } else { "vs/b" };
            let per: Vec<Vec<(u64, [u8; 16])>> = par_map(chunks, |ch| {
                let mut s = Stream::new(&pd, lbl, (c << 20) | ch as u64);
                (ch * CH..((ch + 1) * CH).min(n))
                    .map(|_| {
                        if lead {
                            let ua = s.fp();
                            (ua, s.seed16())
                        } else {
                            (0, s.seed16())
                        }
                    })
                    .collect()
            });
            let per: Vec<(u64, [u8; 16])> = per.into_iter().flatten().collect();
            let (us, roots): (Vec<u64>, Vec<[u8; 16]>) = if lead {
                per.into_iter().unzip()
            } else {
                let ub = dec_u64(&off[n * kb_cw..n * kb_cw + 8 * n]);
                (ub, per.into_iter().map(|p| p.1).collect())
            };
            let base = if lead { self.ps(d, "vs/mac", c).fps(n) } else { dec_u64(&off[n * kb_cw + 8 * n..]) };
            (off, us, roots, base)
        };
        let mu_ = self.mac_of(d, &base, &us);
        let (zraw, mz, _) = self.open_masked(d, tr, &us, &mu_, &[], "spline_open");
        self.record(d, &zraw, &mz);
        let hats: Vec<u32> = zraw
            .iter()
            .map(|&z| {
                let zt = fp61_add(z, bnd);
                assert!(zt >= 2 * bnd, "custodian {me}: ambiguous spline opening (honest abort, probability 2 bnd / p per gate)");
                ((zt - bnd) & rmask) as u32
            })
            .collect();
        let party_bit = if lead { 0u8 } else { 1u8 };
        let kdd = self.dk[d];
        let g = &self.ggm;
        let res: Vec<Vec<(u64, u64)>> = par_map(chunks, |ch| {
            let mut sc = VdpfScratch::new();
            let mut full = vec![0u64; kb * 2 * l];
            (ch * CH..((ch + 1) * CH).min(n))
                .map(|i| {
                    let t = tab(i);
                    let mut key = VdpfKey::from_cw_bytes(t.k_bits, 2 * l, party_bit, roots[i], &off[i * kb_cw..(i + 1) * kb_cw]).expect("cw");
                    key.root_seed[0] &= 0xfe;
                    vdpf_eval_full_into(g, &key, &mut full, &mut sc);
                    let hat = hats[i];
                    let top = (hat >> fbits) as usize;
                    let hl = (hat as u64) & ((1u64 << fbits) - 1);
                    let deg = t.degree;
                    let hp: Vec<u64> = (0..=deg).map(|e| fpow(hl, e)).collect();
                    let (mut y, mut ym) = (0u64, 0u64);
                    for m in 0..l {
                        let v = &full[m * kb..(m + 1) * kb];
                        let vm = &full[(l + m) * kb..(l + m + 1) * kb];
                        for j in m..l {
                            let cf = fp61_mul(binom(j, m), hp[j - m]);
                            let cf = if m % 2 == 1 { fp61_sub(0, cf) } else { cf };
                            y = fp61_add(y, fp61_mul(cf, fp61_dot_rot(v, &t.c[j], top)));
                            ym = fp61_add(ym, fp61_mul(cf, fp61_dot_rot(vm, &t.c[j], top)));
                        }
                    }
                    (y, fp61_add(ym, fp61_mul(kdd, y)))
                })
                .collect()
        });
        let (mut yv, ym): (Vec<u64>, Vec<u64>) = res.into_iter().flatten().unzip();
        if lead && self.fire("spline_eval") {
            yv[0] = fp61_add(yv[0], TAMPER_DELTA);
        }
        Au { v: yv, m: ym }
    }

    /// Verified spline: input truncated to ticks by [`Party::trunc_v`], evaluated under dealers `d` and `d + 1`, the
    /// outputs' difference range-checked against the adjacent-bucket discrepancy. Pair-held by `d`'s evaluators.
    pub fn spline_v(&mut self, spec: &SplineSpec, x: &Au) -> Au {
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let shift = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let val = spec.val_bits;
        self.spline_gates += x.len() as u64;
        let t = if shift > 0 { self.trunc_v(x, val, shift, true, None) } else { x.clone() };
        let tr = self.add_const(&t, fp_from_i128(-(xmin_ticks as i128)));
        // |tr| <= 2^(val - shift) + |x_min_ticks| + 2.
        let bound = (1u64 << (val - shift)) + xmin_ticks.unsigned_abs() + 2;
        let bnd = bound.next_power_of_two();
        let n = x.len();
        let (d1, p1, p2) = if self.dealer_free {
            let base = dark_nonlin::dpf_dkg3::Shape::of(t0);
            let p1 = self.next_preprocessed_spline(base, n);
            let p2 = self.next_preprocessed_spline(base, n);
            assert_eq!(p2.d, (p1.d + 1) % 3, "preprocessed helpers out of order");
            (p1.d, Some(p1), Some(p2))
        } else {
            ((self.call % 3) as usize, None, None)
        };
        let y1 = self.spline_lin(spec, &tr, bnd, d1, p1);
        let y2 = self.spline_lin(spec, &tr, bnd, (d1 + 1) % 3, p2);
        if self.checks.dual {
            // The two runs evaluate bucket `b` or `b + 1` (depending on each mask's low bits), so their outputs differ
            // by at most the adjacent-bucket discrepancy `dmax`; check `|y_1 - y_2| <= dmax`.
            let dmax = spec.tables.iter().map(adjacent_discrepancy).max().unwrap();
            let k = (64 - (2 * dmax + 1).leading_zeros()).max(4);
            let delta = Au { v: vsub(&y1.v, &y2.v), m: vsub(&y1.m, &y2.m) };
            let dd = self.add_const(&delta, dmax);
            self.range_check(&dd, k);
            self.one_hot_gates += x.len() as u64;
        }
        y1
    }

    /// Verified spline, then verified truncation of its `Q_out` output to `2^out_frac` (`|f| < 2^out_int_bits`).
    pub fn spline_to_v(&mut self, spec: &SplineSpec, x: &Au, out_frac: u32, out_int_bits: u32) -> Au {
        let y = self.spline_v(spec, x);
        let ob = spec.tables[0].out_bits;
        self.trunc_v(&y, ob + out_int_bits, ob - out_frac, true, None)
    }
}
