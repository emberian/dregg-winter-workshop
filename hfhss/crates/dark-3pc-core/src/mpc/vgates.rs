//! Verified nonlinear gates: every output is an authenticated linear function of MAC-checked openings and
//! dealt authenticated values whose dealer is checked.
//!
//! ## Bit-dealt truncation ([`Party::trunc_x`], the default)
//! For `|x| < 2^vb` (`vb <= 58`), `V = x + 2^vb` lies in `[0, 2^59)`. Dealer `d` samples `u` uniform in `[0, p)`
//! (`p = 2^61 - 2^54 + 1`) and deals its 61 bits `b_0..b_60` as authenticated values pair-held by its evaluators
//! (`a`'s shares and MAC bases from `seed(d, a)`, `b`'s value and MAC corrections from `d`). Everything else is linear
//! in the bits: `u = sum 2^i b_i`, `F_hi = sum_(i >= s) 2^(i - s) b_i`. The evaluators open `z = x + u` (MAC-checked)
//! and set `z' = z + 2^vb`. Since `V < 2^59`, the opening wrapped exactly when `b_60 = 1` and `z' < 2^60`, for every
//! 61-bit `u`, including the values `>= p` a corrupt dealer can deal (`bit_unwrap`). With `w = b_60 [z' < 2^60]` and
//! `Q = (p - 1) / 2^s` (an integer for `s <= 54`, as `p = 1 mod 2^s`), the output is
//!
//! `y = floor((z' + half) / 2^s) - 2^(vb - s) - (F_hi - Q w)`,
//!
//! a public constant minus an authenticated linear function of the bits. It equals `floor(A / 2^s) + e`,
//! `A = x + half`, with `e in {0, 1}`, or `e in {-1, 0}` when `2^s` divides `A` (the wrapped floor is one too high
//! when the low part of `u` is 0) (`bit_trunc_exact` in `lean/Hfhss/BitTruncation.lean`). Rounded, `y` is
//! `round(x / 2^s) + e`, `e in {-1, 0, 1}`.
//!
//! The bits are checked `b^2 = b` ([`Party::poly_check`], roots `{0, 1}`, a power tuple from custodian `d + 2`, no
//! sacrifice), batched over all bits of the call. This is the only check besides the MAC checks, and no abort depends
//! on `x`:
//! - the bits are the dealer's randomness, never a function of `x`. For any tuple `(alpha, alpha_2)` the residual is
//!   `(b^2 - b) + (alpha_2 - alpha^2)` (`bit_check_residual`): a wrong tuple aborts whatever `b` is, and a non-bit
//!   from a corrupt dealer (honest tuple dealer) aborts whatever `x` is;
//! - an evaluator's deviation in an opening (of `z` or of `e = b - alpha`) is caught by the MAC check whatever the
//!   values are.
//! Given bits that pass, every 61-bit `u` is a mask the formula is exact for, so a corrupt dealer's only freedom is
//! the choice of `u`. That moves `e` within the same range an honest mask produces; there is no floor it can bias
//! apart from the mask (both are the same bits). There is no second run and no comparison of carries.
//!
//! ## Dual dealers (old truncation, [`Party::trunc_dual`])
//! [`Party::trunc_lin`]: for `|x| < 2^vb` the evaluators open `z = x + u`, `u` uniform, and with dealt
//! authenticated floors `F_lo = floor((u - p [u > H]) / 2^s)`, `F_hi = floor(u / 2^s)` (`H = (p - 1)/2`),
//! `y = floor((z' + half) / 2^s) - 2^(vb - s) - (z' < H ? F_lo : F_hi)` equals `floor((x + half)/2^s) + c`,
//! `c in {0, 1}` (`trunc_lin_exact` in `lean/Hfhss/VerifiedGates.lean`). The floors are dealt separately from `u`, so
//! the old construction runs every truncation under dealers `d` and `d + 1` and checks `delta^3 = delta` on the
//! difference. That check has a selective failure: a corrupt first dealer adds 1 to both floors, and the check then
//! aborts exactly when `(c_1, c_2) = (0, 1)`, which depends on the discarded low bits of `x` (test
//! `falsifier_selective_failure`: abort rate about `1/4` for low part `2^(s-1)`, `0` for low part `0`). It is kept,
//! behind `--trunc-dual`, as the construction that falsifier compares against.
//!
//! ## Bit-dealt spline ([`Party::spline_x`], the default; not under `--dealer-free`)
//! One run, no comparison. The key dealer `d` deals the 61 bits of its mask `u` (as above, one dealing with the
//! MAC-half check's mask `rho`) and a vector-payload `DPF` key for the point `alpha = -r_top (mod K)` with payload
//! `beta = (1, r_low, r_low^2)` and MAC half `(Delta_a + Delta_b) beta`, where `r_top`, `r_low` are the high and low
//! parts of `r = u mod 2^R`. The evaluators open `z = tr + u` (MAC-checked) and set `hat = (z + bnd - bnd) mod 2^R`:
//! with `T = tr + bnd` and any 61-bit mask, `T + u` wraps `p` at most once and `p = 1 mod 2^R`, so `hat` is
//! `tr + r (mod 2^R)`, or one tick lower if the opening wrapped (an honest mask makes that a `2 bnd / p` event; a
//! corrupt dealer can force it for every input with a 61-bit mask `>= p`, or above a threshold it picks; `T + u < 2p`,
//! so never more than one tick, and never an abort). The old assertion `z + bnd >= 2 bnd` was such a dealer-steerable
//! abort and is gone.
//!
//! The checks, all on values the input never touches (the key's `EvalFull` output does not depend on `hat`):
//! 1. **MAC half.** Each evaluator's key output, value half `v` and MAC half `v'`, is an authenticated vector (MAC share
//!    `v' + Delta_d v`) only if `v' = (Delta_a + Delta_b) v`. The pair opens `X + rho`,
//!    `X = sum_(m, i) chi'^(m K + i + 1) v^(m)_i`, MAC-checked: its MAC residual is `sum_j chi'^(j + 1) eps_j + eps_rho`
//!    for the MAC-half errors `eps`, a polynomial in `chi'` (from the evaluator pair's seed) with no constant term but
//!    `eps_rho`, which the dealer cannot cancel without `chi'`.
//!    From here every linear form of the key output carries a valid MAC.
//! 2. **Bits:** `b^2 = b`, as for the truncation. `r_top = sum_t 2^t b_(F+t)` and `r_low = sum_(i < F) 2^i b_i` are
//!    linear in them, and with bits they are the ring parts of the opened mask.
//! 3. **One-hot and support** (the sketch of `dark_nonlin::vec_spline3pc`, `one_hot_sketch_soundness` and
//!    `vector_support_sound`), as separate zero tests: `A_0^2 - B_0`, `A_lambda - C_lambda A_0`, `C_0 - 1`, with
//!    `A_0 = sum chi^i u_i`, `B_0 = sum chi^(2i) u_i`, `C_0 = sum u_i` for `u = v^(0)`, and `A_lambda`, `C_lambda` the same
//!    over `sum_(m >= 1) lambda_m v^(m)`.
//! 4. **Point:** with `u = e_alpha'`, `I = sum_i i u_i = alpha'`, and `(I + r_top)(I + r_top - K) = 0` holds iff
//!    `alpha' = -r_top (mod K)` (`spline_point_check` in `lean/Hfhss/BitTruncation.lean`).
//! 5. **Payload:** with `v^(m) = beta_m e_alpha`, `C_m = sum_i v^(m)_i = beta_m`, and
//!    `gamma_1 (C_1 - r_low) + s^2 (C_2 - r_low^2) = 0` for evaluator-pair challenges `gamma_1`, `s`.
//! The squares (`A_0^2`, `(C_lambda +- A_0)^2`, `(I + r_top)^2`, `(s r_low)^2`) use one power-tuple call from custodian
//! `d + 2`, not the key dealer; every challenge is folded into the squared inputs, so `d`, which holds shares of the
//! squares, combines them with public constants only and never learns a challenge. The zero tests are MAC-only.
//!
//! Every abort is therefore data-independent: the bit check, the MAC-half opening, the sketch, point and payload tests
//! depend only on the dealer's key, bits and `rho`, the tuple dealer's tuples and the pair's challenges; an evaluator's
//! deviation in any opening is caught by its MAC check whatever the values are. A corrupt key dealer's remaining
//! freedom is its mask: the output is `p_b(o)` or `p_(b+1)(o - 2^F)` (the bucket of the input, or the next one
//! extrapolated, by the borrow of `hat`'s low part against `r_low`), within `dmax` of each other, plus the forced
//! one-tick wrap above. Honest outputs are exactly one of the two table evaluations (test `falsifier_spline_selective_failure`).
//! **Precondition: inputs in the table's validated window `[x_min, x_min + width - h)`** (the window `sup_error`
//! covers). An input in the top bucket can borrow into bucket `K`, which wraps to bucket 0, and a corrupt dealer can
//! force that borrow (`r_low = 2^F - 1`): there the output is not a table value, without an abort (the old tolerance
//! check aborted there, by the input). The layer's calibration keeps the `rsqrt` inputs below the table top with
//! margin and the activation tables far from their edges; nothing in the gate enforces the window.
//!
//! ## Preprocessed spline (`--dealer-free`, [`Party::spline_pre`])
//! Keys, masks and mask bits come from the distributed generation ([`dealerfree`]), in which the two evaluators of a
//! run are the parties that could cheat: each feeds its own mask and point bits and its own shares of the payload.
//! Every run is therefore bound by the bit-dealt spline's tests on the generation's authenticated bits (bit check,
//! MAC half, one-hot, support, unit, point, payload), under public coins tossed after the generation. Two runs under
//! helpers `d` and `d + 1` are still made and compared as below; with both bound, the comparison has no deviation
//! left to be selective about.
//!
//! ## Old dual spline (`--spline-dual`, and `--dealer-free`)
//! Every spline runs under two dealers. Each run evaluates bucket `b` or `b + 1` of the input (depending on its own
//! mask), so `|y_1 - y_2|` is range-checked against the table's adjacent-bucket discrepancy `dmax`
//! ([`adjacent_discrepancy`]). **This check has a selective failure**: a corrupt dealer whose key point is one bucket
//! off is accepted where the function is flat and rejected where it is steep (test `falsifier_spline_selective_failure`:
//! abort rate `0` against `1`). Alone it does not bind a mask to its key either: a custodian that evaluates both runs
//! and moves both masks by `K / 2` makes them agree on the bucket half the table away (test
//! `dealer_free_spline_rejects_a_mask_moved_off_its_key`).
//!
//! ## Polynomial checks ([`Party::poly_check`])
//! `P(x) = prod_r (x - r) = 0` for public roots: the dealer deals an authenticated power tuple
//! `(alpha, alpha^2, ..., alpha^K)`, the pair opens `e = x - alpha` (MAC-checked), and `P(x)` is a public linear
//! combination of the tuple (`x^j = sum_i binom(j, i) e^(j-i) alpha^i`). With a sacrifice, the tuple is checked
//! against a second tuple: with `rho = t alpha - alpha'` opened, `t^j alpha^j - (rho + alpha')^j` must vanish for every
//! `j`; without one, the second tuple is neither dealt nor opened.
//! Every "must vanish" is a MAC-only zero test: each side appends its MAC share of the value, which passes the
//! stream comparison only if `Delta w = 0`, i.e. `w = 0` (no value traffic at all).
//!
//! ## Range checks ([`Party::range_check`])
//! `w in [0, 2^k)` is checked as `y = floor((w + 1) / 2^(k - j)) + e` (bit-dealt truncation, `vb = 58`) with
//! `y in {0, ..., 2^j}`; honest values always pass, whatever the dealer's mask. Accepting proves
//! `w in [-2^(k - j) - 1, (2^j + 2) 2^(k - j) - 1)` for any field value `w` (`bit_range_sound`: the identity behind
//! `bit_trunc_exact` holds for the integer `z' - U` congruent to `w + 1 + 2^58`, in or out of the domain). The range
//! check's own aborts are therefore data-independent as well: on honest in-range values only a detected deviation
//! aborts. In the slack zone above the honest range (inside the proven interval) accepting depends on the value, and a
//! corrupt truncation dealer can move the threshold within it through its mask (`range_check(w, 4)`: `u = 7` accepts
//! `w = 15` and rejects `w = 16`, `u = 0` accepts both). Only data violating a calibrated precondition gets there. Under `--trunc-dual`: `floor(w / 2^(k - j))` by the old construction, proven interval
//! `[-2^(k - j + 1), (2^j + 2) 2^(k - j))` (`range_check_sound`).

use super::*;
use dark_nonlin::aes_ggm::{vdpf_gen, vdpf_eval_full_into, VdpfScratch};
use dark_nonlin::field61::{fp61_dot_lazy, fp61_dot_rot};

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
pub fn interp_coeffs(points: &[(i64, i64)]) -> Vec<u64> {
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
    /// An opening of `x + mask` between `d`'s evaluators, with `d`'s share of `x` folded in, in one round. Returns
    /// `(opened, MAC share of the opened value, opened extra)` at `a`/`b`.
    ///
    /// `d` never hands its raw share over: each evaluator `p` adds a pad `k_p` it shares with `d` to the half it sends
    /// the other evaluator, and `d` sends `x_d - k_b` to `a` and `x_d - k_a` to `b` (its MAC share as `m_d - kappa_b` to
    /// `a`, `b` adding `kappa_b`). An evaluator that holds the other share of a pair-held `x` (the output of the
    /// previous call's dealer is held by this call's `d` and `a`) would otherwise read `x` off `d`'s raw share.
    fn open_masked(&mut self, d: usize, x: &Au, mask_v: &[u64], mask_m: &[u64], extra: &[u64], tclass: &str) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let lead = self.id == a;
        let other = if lead { b } else { a };
        let hc = self.next_hand();
        let mut ks = Stream::new(&self.pair[d], "om/k", hc);
        #[allow(unused_mut)]
        let mut kme = ks.fps(n);
        #[cfg(test)]
        if self.raw_handover {
            kme = vec![0; n];
        }
        let mut mine = vadd(&x.v, mask_v);
        if lead && self.fire(tclass) {
            mine[0] = fp61_add(mine[0], TAMPER_DELTA);
        }
        if lead && tclass == "pc_open" {
            if let Some(sh) = self.hide_shift.take() {
                mine[0] = fp61_add(mine[0], sh);
            }
        }
        let mut send = vadd(&mine, &kme);
        send.extend_from_slice(extra);
        let r = self.net.exchange(vec![(other, enc_u64(&send))], &[d, other], Traffic::Online);
        let (fd, th) = (wire_value(dec_u64(&r[0])), wire_value(dec_u64(&r[1])));
        let ne = extra.len();
        let opened: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mine[i], th[i]), fd[i])).collect();
        let ex: Vec<u64> = (0..ne).map(|i| fp61_add(extra[i], th[n + i])).collect();
        #[cfg(test)]
        {
            // What this evaluator can add up: its share plus `d`'s message, with and without its own pad.
            let own = vadd(&x.v, &fd[..n]);
            self.views.push(own.clone());
            self.views.push(vadd(&own, &kme));
        }
        let mut mz = vadd(&x.m, mask_m);
        if lead {
            mz = vadd(&mz, &fd[n..2 * n]);
        } else {
            #[allow(unused_mut)]
            let mut kappa = Stream::new(&self.pair[d], "om/kappa", hc).fps(n);
            #[cfg(test)]
            if self.raw_handover {
                kappa = vec![0; n];
            }
            mz = vadd(&mz, &kappa);
        }
        (opened, mz, ex)
    }

    /// Dealer side of [`Party::open_masked`]: `x_d - k_b` and `m_d - kappa_b` to `a`, `x_d - k_a` to `b`.
    fn open_masked_dealer(&mut self, d: usize, x: &Au) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let hc = self.next_hand();
        #[allow(unused_mut)]
        let (mut ka, mut kb, mut kappa) = (Stream::new(&self.pair[a], "om/k", hc).fps(n), Stream::new(&self.pair[b], "om/k", hc).fps(n), Stream::new(&self.pair[b], "om/kappa", hc).fps(n));
        #[cfg(test)]
        if self.raw_handover {
            (ka, kb, kappa) = (vec![0; n], vec![0; n], vec![0; n]);
        }
        let (va, mut ma_, mut vb) = (vsub(&x.v, &kb), vsub(&x.m, &kappa), vsub(&x.v, &ka));
        if self.fire("om_equivocate") {
            // `b` opens `z + 1`, and `a`'s MAC share gains `Delta_a`, which `d` knows: the pair's MAC residuals still
            // cancel (`k_b = Delta_a`); only the opened values in the stream differ.
            vb[0] = fp61_add(vb[0], 1);
            ma_[0] = fp61_add(ma_[0], self.dk[a]);
        }
        let mut ma = enc_u64(&va);
        ma.extend(enc_u64(&ma_));
        self.net.exchange(vec![(a, ma), (b, enc_u64(&vb))], &[], Traffic::Online);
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
            if primary && self.fire("floor_bias") {
                // Both floors + 1 with consistent MACs: `delta = c_1 - c_2 - 1`, so the carry check aborts exactly when
                // `(c_1, c_2) = (0, 1)`, which depends on the discarded low bits of `x` (the selective failure that
                // `trunc_x` removes; test `falsifier_selective_failure`).
                fl[0] = fp61_add(fl[0], 1);
                fh[0] = fp61_add(fh[0], 1);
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
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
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

    /// Truncation on a bit-dealt mask with dealer `d`: pair-held authenticated `floor(A / 2^s) + e`, `A = x + half`,
    /// `e in {0, 1}`, or `e in {-1, 0}` when `2^s` divides `A`, for `|x| < 2^vb`, `s <= 54` (module doc,
    /// `bit_trunc_exact` in `lean/Hfhss/BitTruncation.lean`). One online
    /// round for the opening of `z`, one for the bit check. Its only checks are the MAC check of `z` and the bit check
    /// of the dealt bits, neither of which involves `x` beyond a MAC-checked opening, so no abort depends on the data.
    /// `primary`: as in [`Party::trunc_lin`] (only then can the suite's dealer deviations fire).
    pub(super) fn trunc_x(&mut self, x: &Au, vb: u32, s: u32, half: bool, d: usize, primary: bool) -> Au {
        const NB: usize = 61;
        let n = x.len();
        // `s <= 54`: `p = 1 mod 2^s`, so the wrapped floor is off by one only when `2^s` divides `A` (`e = -1`).
        assert!(vb <= 58 && (1..=vb.min(54)).contains(&s), "trunc_x: vb {vb}, s {s}");
        let nb = NB * n;
        // --dealer-free: the mask bits come from `dfgates::df_mask_bits` (no dealer, bits by construction, `u < p - 1`).
        let dfb = if self.dealer_free { Some(self.masks_for(d, n)) } else { None };
        let (c, d, a, b) = self.begin(Some(d));
        let me = self.id;
        // Element `e`'s bit `i` sits at `e * NB + i`.
        let (y, bits) = if me == d && dfb.is_some() {
            self.open_masked_dealer(d, x);
            (Au::zeros(n), Au::zeros(nb))
        } else if me == d {
            let mut own = self.os("tx/u", c);
            let mut bits = Vec::with_capacity(nb);
            for _ in 0..n {
                let u = own.fp();
                bits.extend((0..NB).map(|i| (u >> i) & 1));
            }
            if primary {
                // Dealer deviations, every one with consistent MACs. Only `bit_dealer` (a non-bit) is caught; the others
                // deal a valid 61-bit mask (a different `u`), which the construction is correct for.
                if self.fire("bit_dealer") {
                    // Non-bit `b_0 + 2^(s + 8)`: `u` grows by `2^(s + 8)` while the floor `sum_(i >= s) 2^(i - s) b_i` does
                    // not, so the output moves by `TAMPER_DELTA`. Caught by the bit check alone.
                    bits[0] = fp61_add(bits[0], fp_from_i128((TAMPER_DELTA as i128) << s));
                }
                if self.fire("bit_flip") {
                    bits[s as usize] ^= 1;
                }
                if self.fire("bit_shift") {
                    // `F_hi + 1` (the old floor bias) is `b_s + 1` here: a bit when `b_s = 0`, the non-bit `2` otherwise.
                    bits[s as usize] = fp61_add(bits[s as usize], 1);
                }
                if self.fire("bit_lowzero") {
                    // Valid mask `u = 2^61 - 2^s >= p`: every opening wraps and the low part is 0, so the wrapped
                    // branch's floor is one too high, the `e = -1` case of `bit_floor_error`, on every multiple of `2^s`.
                    bits[..s as usize].fill(0);
                    bits[s as usize..NB].fill(1);
                }
                if self.tamper.as_deref() == Some("om_equivocate") && !self.tamper_fired {
                    // With the equivocating opening below: a zero mask, so `z = x` and the two evaluators' floors differ
                    // exactly when `x mod 2^s = 2^s - 1`.
                    bits.fill(0);
                }
                if self.fire("bit_allones") {
                    // Valid mask `u = 2^61 - 1 >= p`, which no honest dealer samples.
                    bits[..NB].fill(1);
                }
            }
            self.deal_bits_dealer(a, b, c, &bits);
            self.open_masked_dealer(d, x);
            (Au::zeros(n), Au::zeros(nb))
        } else {
            let lead = me == a;
            let bits = match dfb {
                Some(bits) => bits,
                None => self.deal_bits_eval(d, c, nb),
            };
            // sum_(i >= lo) 2^(i - lo) w_(e NB + i) per element (field).
            let comb = |w: &[u64], lo: usize| -> Vec<u64> { w.chunks_exact(NB).map(|ch| ch[lo..].iter().enumerate().fold(0u64, |acc, (j, &v)| fp61_add(acc, fp61_mul(1u64 << j, v)))).collect() };
            let (uv, um) = (comb(&bits.v, 0), comb(&bits.m, 0));
            let (zraw, mz, _) = self.open_masked(d, x, &uv, &um, &[], "trunc_open");
            self.record(d, &zraw, &mz);
            let (fv, fm) = (comb(&bits.v, s as usize), comb(&bits.m, s as usize));
            let k = self.kp(d);
            let off = 1u64 << vb;
            let hv: u128 = if half { 1u128 << (s - 1) } else { 0 };
            let base_c = 1i128 << (vb - s);
            // `Q = (p - 1) / 2^s`: in the wrapped branch the floor of `u - p` is `F_hi - Q`, or one less when the low
            // part of `u` is 0 (`p = 1 mod 2^s`).
            let kw = P61 >> s;
            let mut y = Au { v: Vec::with_capacity(n), m: Vec::with_capacity(n) };
            for i in 0..n {
                let z = fp61_add(zraw[i], off);
                // `V = x + 2^vb < 2^59`: the opening wrapped iff `b_60 = 1` and `z' < 2^60`.
                let wrap_if_top = z < (1u64 << 60);
                let cpub = fp_from_i128(((z as u128 + hv) >> s) as i128 - base_c);
                let (mut f, mut g) = (fv[i], fm[i]);
                if wrap_if_top {
                    f = fp61_sub(f, fp61_mul(kw, bits.v[i * NB + 60]));
                    g = fp61_sub(g, fp61_mul(kw, bits.m[i * NB + 60]));
                }
                y.v.push(if lead { fp61_sub(cpub, f) } else { fp61_sub(0, f) });
                y.m.push(fp61_sub(fp61_mul(k, cpub), g));
            }
            (y, bits)
        };
        // `b^2 = b` for every dealt bit, with a power tuple from `d + 2` (not the bit dealer). The residual is
        // `(b^2 - b) + (alpha_2 - alpha^2)`: a wrong tuple aborts whatever `b` is, a non-bit from the dealer aborts
        // whatever the honest tuple is, and `b` never depends on `x` (`bit_check_residual`). The weakened checker
        // (`--weaken bits`) computes the residual but does not test it.
        if !self.dealer_free {
            self.poly_check_if(&bits, &[0, 1], (d + 2) % 3, false, "bit_tuple", self.checks.bits);
            if self.checks.bits {
                self.bit_checked += n as u64;
            }
        }
        y
    }

    /// Dealer side of a bit dealing for call `c`: `a`'s value shares and MAC bases come from `seed(d, a)`, `b` gets the
    /// value and MAC corrections (one offline message). The values need not be bits; the caller's bit check decides.
    fn deal_bits_dealer(&mut self, a: usize, b: usize, c: u64, bits: &[u64]) {
        let nb = bits.len();
        let sa = self.ps(a, "tx/a", c).fps(nb);
        let mu = self.ps(a, "tx/mac", c).fps(nb);
        let mut off = vsub(bits, &sa);
        off.extend(self.mac_corr(a, b, bits, &mu));
        self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
    }

    /// Evaluator side of [`Party::deal_bits_dealer`]: the authenticated dealt values, pair-held by `d`'s evaluators.
    fn deal_bits_eval(&mut self, d: usize, c: u64, nb: usize) -> Au {
        let (bs, base) = if self.id == (d + 1) % 3 {
            (self.ps(d, "tx/a", c).fps(nb), self.ps(d, "tx/mac", c).fps(nb))
        } else {
            let mut v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
            assert_eq!(v.len(), 2 * nb);
            let m = v.split_off(nb);
            (v, m)
        };
        let bm = self.mac_of(d, &base, &bs);
        Au { v: bs, m: bm }
    }

    /// Verified truncation `round(x / 2^s) + e` (or the floor, `half = false`), pair-held by the dealer's evaluators,
    /// followed by the range check of its output. By default one [`Party::trunc_x`] run (`e in {-1, 0, 1}`, `-1`
    /// only when `2^s` divides `x + half`); with
    /// [`Party::trunc_dual`] the old construction, `trunc_lin` under dealers `d` and `d + 1` with `delta^3 = delta` on
    /// their difference. `dealer` fixes `d` (default: rotating).
    pub fn trunc_v(&mut self, x: &Au, vb: u32, s: u32, half: bool, dealer: Option<usize>) -> Au {
        let d1 = dealer.unwrap_or((self.call % 3) as usize);
        assert!(!(self.dealer_free && self.trunc_dual), "trunc_v: --dealer-free with --trunc-dual would deal the truncation mask");
        let y1 = if self.trunc_dual {
            let y1 = self.trunc_lin(x, vb, s, half, d1, true);
            let y2 = self.trunc_lin(x, vb, s, half, (d1 + 1) % 3, false);
            // Dealer `d + 2` is neither truncation dealer: if it is corrupt, both runs are honest and `delta` is in
            // `{-1, 0, 1}` whatever the data, so a bad tuple can only cause an abort; no sacrifice is needed.
            // A corrupt truncation dealer, however, can make this abort depend on the data (`floor_bias`). The
            // weakened checker (`--weaken dual`) computes the residual but does not test it.
            let delta = Au { v: vsub(&y1.v, &y2.v), m: vsub(&y1.m, &y2.m) };
            self.poly_check_if(&delta, &[-1, 0, 1], (d1 + 2) % 3, false, "cube_tuple", self.checks.dual);
            y1
        } else {
            self.trunc_x(x, vb, s, half, d1, true)
        };
        if self.checks.range {
            // `round(x / 2^s) + e + 2^(vb - s)` lies in `[0, 2^(vb - s + 2))` for every in-range `x`: `e = 1` adds at most
            // one at the top, and `e = -1` needs `2^s | x + half`, so `round(x / 2^s) > -2^(vb - s)` there.
            let k = vb - s + 2;
            let yo = self.add_const(&y1, 1u64 << (vb - s));
            self.range_check(&yo, k);
        }
        y1
    }

    /// `prod_r (x - r) = 0` for every entry of `x` (any sharing), as a MAC-only zero test of [`Party::poly_core`].
    pub fn poly_check(&mut self, x: &Au, roots: &[i64], dealer: usize, sacrifice: bool, tclass: &str) {
        self.poly_check_if(x, roots, dealer, sacrifice, tclass, true);
    }

    /// [`Party::poly_check`] whose zero test is recorded only if `test` (the weakened checker runs the same protocol).
    fn poly_check_if(&mut self, x: &Au, roots: &[i64], dealer: usize, sacrifice: bool, tclass: &str, test: bool) {
        if self.dealer_free {
            // No power tuple: the product tree of verified PCG multiplications (`dfgates`), zero-tested on its pair.
            let (y, dd) = self.df_poly_roots(x, roots);
            if test && self.id != dd {
                self.record_test(dd, &y.m);
            }
            return;
        }
        let y = self.poly_core(x, &root_poly(roots), dealer, sacrifice, tclass);
        if test && self.id != dealer {
            self.record_test(dealer, &y.m);
        }
    }

    /// Authenticated `P(x)` with a rotating dealer and no sacrifice: for values whose correctness a later check covers
    /// (the Mode B carry, checked end to end by the Freivalds test).
    pub fn poly_eval(&mut self, x: &Au, coef: &[u64], tclass: &str) -> Au {
        if self.dealer_free {
            return self.df_poly_eval(x, coef);
        }
        let d = (self.call % 3) as usize;
        self.poly_core(x, coef, d, false, tclass)
    }

    /// Authenticated `P(x) = sum_j coef_j x^j` (pair-held by `dealer`'s evaluators) from an authenticated power tuple
    /// of degree `K = coef.len() - 1`; with `sacrifice` the tuple is checked against a second one.
    pub fn poly_core(&mut self, x: &Au, coef: &[u64], dealer: usize, sacrifice: bool, tclass: &str) -> Au {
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
            // Without a sacrifice the second tuple is drawn (to keep the streams aligned) but neither dealt nor opened.
            let mut off = Vec::with_capacity(if sacrifice { 4 * kk - 2 } else { 2 * kk - 1 } * n);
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
            let mut off2 = Vec::new();
            for j in 2..=kk {
                let sh_a = sa.fps(n);
                off2.extend(vsub(&pw2[j - 1], &sh_a));
            }
            let mut mu = self.ps(a, "pc/mac", c);
            let mut mac1 = Vec::new();
            for j in 0..kk {
                let m = mu.fps(n);
                mac1.extend(self.mac_corr(a, b, &pw[j], &m));
            }
            let mut mac2 = Vec::new();
            for j in 0..kk {
                let m = mu.fps(n);
                mac2.extend(self.mac_corr(a, b, &pw2[j], &m));
            }
            if sacrifice {
                off.extend(off2);
                off.extend(mac1);
                off.extend(mac2);
            } else {
                off.extend(mac1);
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
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
            assert_eq!(v.len(), if sacrifice { 4 * kk - 2 } else { 2 * kk - 1 } * n);
            let g = |k: usize| v[k * n..(k + 1) * n].to_vec();
            for j in 0..kk - 1 {
                pw.push(g(j));
            }
            if sacrifice {
                for j in 0..kk - 1 {
                    pw2.push(g(kk - 1 + j));
                }
                for j in 0..2 * kk {
                    bases.push(g(2 * kk - 2 + j));
                }
            } else {
                for j in 0..kk {
                    bases.push(g(kk - 1 + j));
                }
            }
        }
        let mpw: Vec<Vec<u64>> = (0..kk).map(|j| self.mac_of(d, &bases[j], &pw[j])).collect();
        let mpw2: Vec<Vec<u64>> = if sacrifice { (0..kk).map(|j| self.mac_of(d, &bases[kk + j], &pw2[j])).collect() } else { Vec::new() };
        let tch = Stream::new(&self.pair[other], "pc/coin", c).fp();
        let neg_al: Vec<u64> = pw[0].iter().map(|&v| fp61_sub(0, v)).collect();
        let neg_mal: Vec<u64> = mpw[0].iter().map(|&v| fp61_sub(0, v)).collect();
        let rho_me: Vec<u64> = if sacrifice { (0..n).map(|i| fp61_sub(fp61_mul(tch, pw[0][i]), pw2[0][i])).collect() } else { Vec::new() };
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

    /// Open a zero MAC residual with a fresh dealer/helper pad hidden from evaluator a.
    pub fn zero_test(&mut self, w: &Au) {
        let (call, d, a, b) = self.begin(None);
        if self.id == d {
            let pad = self.ps(b, "zero/base-mac", call).fps(w.m.len());
            self.net.exchange(vec![(a, enc_u64(&vadd(&w.m, &pad)))], &[], Traffic::Online);
            return;
        }
        let mut m = w.m.clone();
        if self.id == a {
            let md = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            if md.len() != m.len() { wire_value(Err::<(), _>(WireError::InvalidLength)); }
            #[cfg(test)]
            self.zero_test_seen.push(md.clone());
            m = vadd(&m, &md);
        } else {
            m = vsub(&m, &self.ps(d, "zero/base-mac", call).fps(m.len()));
        }
        self.record_test(d, &m);
    }

    /// Commit to a fresh coin seed (`H(seed)` to both peers). Returns this custodian's seed and all commitments.
    pub fn coin_commit(&mut self, label: &str) -> ([u8; 32], [[u8; 32]; 3]) {
        let me = self.id;
        let call = self.next_call();
        let mut st = self.os(label, call);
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
        // Proven interval `[-2^(k - j) - 1, (2^j + 2) 2^(k - j) - 1)` (old construction: `[-2^(k - j + 1),
        // (2^j + 2) 2^(k - j))`); `j = 1` (roots `{0, 1, 2}`, a cube-sized tuple) unless the bit-dealt truncation's
        // `s = k - j <= 54` needs `j = 2` (at `k = 56`, interval within `|.| < 2^57`).
        let j: u32 = if k <= 56 && (self.trunc_dual || k <= 55) { 1 } else { 2 };
        assert!(!(self.dealer_free && self.trunc_dual), "range_check: --dealer-free with --trunc-dual would deal the truncation mask");
        assert!(k > j && k <= 56, "range_check: k = {k}");
        let d1 = (self.call % 3) as usize;
        let y = if self.trunc_dual {
            self.trunc_v_inner(w, 58, k - j, d1)
        } else {
            // `floor((w + 1) / 2^(k - j)) + e`: for `w in [0, 2^k)` the floor is in `[0, 2^j]`, and `e = -1` only when
            // `2^(k - j)` divides `w + 1 >= 1`, where the floor is at least 1; so honest values land in `{0, ..., 2^j}`.
            let w1 = self.add_const(w, 1);
            self.trunc_x(&w1, 58, k - j, false, d1, false)
        };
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
        // As in [`Party::trunc_v`]'s old construction.
        let delta = Au { v: vsub(&y1.v, &y2.v), m: vsub(&y1.m, &y2.m) };
        self.poly_check_if(&delta, &[-1, 0, 1], (d1 + 2) % 3, false, "cube_tuple", self.checks.dual);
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
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&mine))], &[other], Traffic::Online).pop().unwrap()));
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
    fn spline_lin(&mut self, spec: &SplineSpec, tr: &Au, bnd: u64, d: usize) -> Au {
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
        if me == d {
            let (pa, pb, own) = (self.pair[a], self.pair[b], self.own);
            let kd = fp61_add(self.dk[a], self.dk[b]);
            let g = &self.ggm;
            let bad = self.tamper.as_deref() == Some("spline_dealer") && !self.tamper_fired;
            let point = self.tamper.as_deref() == Some("spline_point") && !self.tamper_fired;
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
                    let mut alpha = (kb - r_top) & (kb - 1);
                    if point && i == 0 {
                        // The point one bucket off (selective-failure falsifier of the old dual check).
                        alpha = (alpha + 1) & (kb - 1);
                    }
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
            if point {
                self.fire("spline_point");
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
        let (off, us, roots, base) = {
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
                let ub = wire_value(dec_u64(&off[n * kb_cw..n * kb_cw + 8 * n]));
                (ub, per.into_iter().map(|p| p.1).collect())
            };
            let base = if lead { self.ps(d, "vs/mac", c).fps(n) } else { wire_value(dec_u64(&off[n * kb_cw + 8 * n..])) };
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
                    // the evaluator's root has its control bit cleared; `from_cw_bytes` refuses a root with it set (41f1117)
                    let mut root = roots[i];
                    root[0] &= 0xfe;
                    let key = VdpfKey::from_cw_bytes(t.k_bits, 2 * l, party_bit, root, &off[i * kb_cw..(i + 1) * kb_cw]).expect("cw");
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

    /// Preprocessed spline run (`--dealer-free`): keys, mask `u`, its bits and the MAC-half mask `rho` come from the
    /// distributed generation ([`super::dealerfree`]), in which each evaluator of the run chose its own inputs. An
    /// evaluator can feed point bits other than its tree's, or shift its share of `u`, of the payload or of the leaf
    /// one-hot vector, each with a consistent MAC (the MACs are built on the same inputs). So the run is bound here,
    /// by the tests of the bit-dealt spline ([`Party::spline_x`], module doc) on the generation's authenticated bits:
    /// 1. **MAC half:** `X + rho` opened, MAC-checked.
    /// 2. **Bits:** every mask bit satisfies `b^2 = b`. `u` is a fixed linear form of them, so the opened mask is the
    ///    one they spell: `r_low = sum_(i < F) 2^i b_i`, `alpha = sum_t 2^t b_(F + t)`.
    /// 3. **One-hot, support, unit:** `A_0^2 - B_0`, `A_lambda - C_lambda A_0`, `C_0 - 1`.
    /// 4. **Point:** `I - alpha = 0` for `I = sum_i i u_i`: the key's point is the one the mask was built on.
    /// 5. **Payload:** `C_m - r_low^m = 0` for every `m >= 1`.
    /// Here the adversary is an evaluator, which holds every pair seed of the run, so the challenges `coin`
    /// (`chi`, `chi'`, `lambda_1..`) are public coins tossed after the generation ([`Party::coin_commit`]); the
    /// products are verified PCG products. All of it is on preprocessed material: no abort depends on `tr`.
    fn spline_pre(&mut self, spec: &SplineSpec, tr: &Au, bnd: u64, d: usize, pre: super::dealerfree::PreSpline, coin: &[u64]) -> Au {
        assert!(self.dealer_free, "spline_pre: preprocessed runs exist only under --dealer-free");
        let n = tr.len();
        let t0 = &spec.tables[0];
        let rmask = t0.ring_mask() as u64;
        let l = t0.payload_len();
        let kb = t0.buckets();
        let (fbits, kbits) = (t0.frac_bits, t0.k_bits);
        let kb_cw = VdpfKey::key_bytes(kbits, 2 * l) - 16 + 4;
        let tab = |i: usize| -> &VecSplineTable { &spec.tables[spec.tab_of.map(|v| v[i] as usize).unwrap_or(0)] };
        const CH: usize = 512;
        let chunks = n.div_ceil(CH);
        let (_, d, a, _) = self.begin(Some(d));
        let me = self.id;
        assert_eq!(pre.d, d);
        let tb = pre.shape.total_bits();
        assert_eq!(coin.len(), l + 1);
        let (chi, chi2, lam) = (coin[0], coin[1], &coin[2..]);
        // Check scalars per element: `X`, `A_0`, `B_0`, `C_0`, `I`, `A_lambda`, `C_lambda`, then `C_1..C_(l-1)`.
        let nf = 7 + (l - 1);
        let (y, bits, rho, sc) = if me == d {
            self.open_masked_dealer(d, tr);
            (Au::zeros(n), Au::zeros(n * tb), Au::zeros(n), vec![Au::zeros(n); nf])
        } else {
            let lead = me == a;
            let pd = pre.data.expect("evaluator slot without correlations");
            assert_eq!(pd.cws.len(), n * kb_cw);
            assert_eq!((pd.bits.len(), pd.bit_mac_base.len(), pd.rho.len()), (n * tb, n * tb, n));
            let bits = Au { m: self.mac_of(d, &pd.bit_mac_base, &pd.bits), v: pd.bits };
            let rho = Au { m: self.mac_of(d, &pd.rho_mac_base, &pd.rho), v: pd.rho };
            let mu_ = self.mac_of(d, &pd.u_mac_base, &pd.u);
            let (zraw, mz, _) = self.open_masked(d, tr, &pd.u, &mu_, &[], "spline_open");
            self.record(d, &zraw, &mz);
            let hats: Vec<u32> = zraw
                .iter()
                .map(|&z| {
                    let zt = fp61_add(z, bnd);
                    assert!(zt >= 2 * bnd, "custodian {me}: ambiguous spline opening (honest abort, probability 2 bnd / p per gate)");
                    ((zt - bnd) & rmask) as u32
                })
                .collect();
            let powers = |x: u64, len: usize| -> Vec<u64> {
                let mut v = Vec::with_capacity(len);
                let mut acc = 1u64;
                for _ in 0..len {
                    v.push(acc);
                    acc = fp61_mul(acc, x);
                }
                v
            };
            let pw = powers(chi, kb);
            let pw2: Vec<u64> = pw.iter().map(|&x| fp61_mul(x, x)).collect();
            // `chi'^(j + 1)`: no coefficient is a constant, so an error in `rho`'s MAC cannot cancel one on an entry.
            let xp: Vec<u64> = powers(chi2, l * kb).into_iter().map(|v| fp61_mul(v, chi2)).collect();
            let idx: Vec<u64> = (0..kb as u64).collect();
            let party_bit = if lead { 0u8 } else { 1u8 };
            let kdd = self.dk[d];
            let g = &self.ggm;
            let (cws, roots) = (&pd.cws, &pd.roots);
            // Per element: `y`, then the `nf` check scalars, each as (value part, MAC part).
            let res: Vec<Vec<Vec<(u64, u64)>>> = par_map(chunks, |chn| {
                let mut scr = VdpfScratch::new();
                let mut full = vec![0u64; kb * 2 * l];
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let t = tab(i);
                        // the evaluator's root has its control bit cleared; `from_cw_bytes` refuses a root with it set (41f1117)
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = VdpfKey::from_cw_bytes(t.k_bits, 2 * l, party_bit, root, &cws[i * kb_cw..(i + 1) * kb_cw]).expect("cw");
                        vdpf_eval_full_into(g, &key, &mut full, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fbits) as usize;
                        let hl = (hat as u64) & ((1u64 << fbits) - 1);
                        let hp: Vec<u64> = (0..=t.degree).map(|e| fpow(hl, e)).collect();
                        let mut out = vec![(0u64, 0u64); 1 + nf];
                        for half in 0..2 {
                            let comp = |m: usize| &full[(half * l + m) * kb..(half * l + m + 1) * kb];
                            let sum = |v: &[u64]| v.iter().fold(0u64, |s, &e| fp61_add(s, e));
                            let mut vals = vec![0u64; 1 + nf];
                            for m in 0..l {
                                for j in m..l {
                                    let cf = fp61_mul(binom(j, m), hp[j - m]);
                                    let cf = if m % 2 == 1 { fp61_sub(0, cf) } else { cf };
                                    vals[0] = fp61_add(vals[0], fp61_mul(cf, fp61_dot_rot(comp(m), &t.c[j], top)));
                                }
                                vals[1] = fp61_add(vals[1], fp61_dot_lazy(comp(m), &xp[m * kb..(m + 1) * kb]));
                            }
                            let u0 = comp(0);
                            vals[2] = fp61_dot_lazy(u0, &pw);
                            vals[3] = fp61_dot_lazy(u0, &pw2);
                            vals[4] = sum(u0);
                            vals[5] = fp61_dot_lazy(u0, &idx);
                            for m in 1..l {
                                let cm = sum(comp(m));
                                vals[6] = fp61_add(vals[6], fp61_mul(lam[m - 1], fp61_dot_lazy(comp(m), &pw)));
                                vals[7] = fp61_add(vals[7], fp61_mul(lam[m - 1], cm));
                                vals[7 + m] = cm;
                            }
                            for (o, &v) in out.iter_mut().zip(&vals) {
                                if half == 0 {
                                    o.0 = v;
                                } else {
                                    o.1 = v;
                                }
                            }
                        }
                        // MAC share of each linear form: its MAC-half part plus `Delta_d` times its value part.
                        for o in out.iter_mut() {
                            o.1 = fp61_add(o.1, fp61_mul(kdd, o.0));
                        }
                        out
                    })
                    .collect()
            });
            let res: Vec<Vec<(u64, u64)>> = res.into_iter().flatten().collect();
            let col = |k: usize| Au { v: res.iter().map(|r| r[k].0).collect(), m: res.iter().map(|r| r[k].1).collect() };
            let mut y = col(0);
            if lead && self.fire("spline_eval") {
                y.v[0] = fp61_add(y.v[0], TAMPER_DELTA);
            }
            (y, bits, rho, (1..=nf).map(col).collect())
        };
        let tested = self.checks.bind;
        // 1. MAC half.
        let bk = self.checks.mac;
        self.checks.mac = bk && tested;
        let _ = self.open_pair(d, &sc[0].add(&rho), "spline_xopen");
        self.checks.mac = bk;
        // 2. Bits.
        self.poly_check_if(&bits, &[0, 1], d, false, "bit_tuple", self.checks.bits);
        if self.checks.bits {
            self.bit_checked += n as u64;
        }
        let bitsum = |lo: usize, hi: usize| -> Au {
            let f = |w: &[u64]| -> Vec<u64> { w.chunks_exact(tb).map(|ch| ch[lo..hi].iter().enumerate().fold(0u64, |acc, (j, &v)| fp61_add(acc, fp61_mul(1u64 << j, v)))).collect() };
            Au { v: f(&bits.v), m: f(&bits.m) }
        };
        let r_low = bitsum(0, fbits);
        let alpha = bitsum(fbits, fbits + kbits);
        let (a0, b0, c0, ii, al, cl) = (&sc[1], &sc[2], &sc[3], &sc[4], &sc[5], &sc[6]);
        let sub = |x: &Au, y: &Au| Au { v: vsub(&x.v, &y.v), m: vsub(&x.m, &y.m) };
        // 3. Products `A_0^2`, `C_lambda A_0` and the powers `r_low^2..r_low^(l-1)`.
        let (mut px, mut py) = (a0.clone(), a0.clone());
        px.extend(cl);
        py.extend(a0);
        if l >= 3 {
            px.extend(&r_low);
            py.extend(&r_low);
        }
        let ident: Vec<u32> = (0..px.len() as u32).collect();
        let prod = self.mul_map_at(&px, &py, &ident, None);
        let mut rpow = vec![r_low.clone()];
        if l >= 3 {
            rpow.push(prod.range(2 * n..3 * n));
        }
        let ident: Vec<u32> = (0..n as u32).collect();
        for m in 3..l {
            let next = self.mul_map_at(&rpow[m - 2], &r_low, &ident, None);
            rpow.push(next);
        }
        // 4. Zero tests.
        let mut zt = sub(&prod.range(0..n), b0);
        zt.extend(&sub(al, &prod.range(n..2 * n)));
        zt.extend(&self.add_const(c0, fp61_sub(0, 1)));
        zt.extend(&sub(ii, &alpha));
        for m in 1..l {
            zt.extend(&sub(&sc[6 + m], &rpow[m - 1]));
        }
        if tested {
            self.zero_test(&zt);
        }
        self.spline_bound += n as u64;
        y
    }

    /// Bit-dealt spline (the default): one run whose dealt material is checked independently of the data (module
    /// doc, "Bit-dealt spline"). `tr` is the authenticated ring value (`|tr| < bnd`); the output is pair-held by `d`'s
    /// evaluators.
    fn spline_x(&mut self, spec: &SplineSpec, tr: &Au, bnd: u64, d: usize) -> Au {
        const NB: usize = 61;
        let n = tr.len();
        let t0 = &spec.tables[0];
        let rmask = t0.ring_mask() as u64;
        let l = t0.payload_len();
        assert!((2..=3).contains(&l), "spline_x: degree 1 or 2 tables only (payload check by one square)");
        let kb = t0.buckets();
        let (fbits, kbits) = (t0.frac_bits, t0.k_bits);
        let kb_cw = VdpfKey::key_bytes(kbits, 2 * l) - 16;
        let tab = |i: usize| -> &VecSplineTable { &spec.tables[spec.tab_of.map(|v| v[i] as usize).unwrap_or(0)] };
        const CH: usize = 512;
        let chunks = n.div_ceil(CH);
        let (c, d, a, b) = self.begin(Some(d));
        let me = self.id;
        let nb = NB * n;
        let dz = || Au::zeros(n);
        // Per element, pair-held by `d`'s evaluators (zeros at `d`): the output and the check scalars
        // `X` (MAC-half check), `A_0`, `B_0`, `C_0`, `I = sum_i i u_i`, `A_lambda`, `C_lambda`, `C_1`, `C_2`.
        let (y, bits, rho, sc) = if me == d {
            let mut own = self.os("sx/u", c);
            let mut bits = Vec::with_capacity(nb);
            for _ in 0..n {
                let u = own.fp();
                bits.extend((0..NB).map(|i| (u >> i) & 1));
            }
            // The mask the keys are generated for: `r = u mod 2^R` of the dealt bits (before any deviation below).
            let rs: Vec<u64> = (0..n).map(|e| (0..t0.ring_bits()).fold(0u64, |acc, i| acc | (bits[e * NB + i] << i))).collect();
            let live = |p: &Party, cls: &str| p.tamper.as_deref() == Some(cls) && !p.tamper_fired;
            let (t_point, t_payload, t_mac, t_blend) = (live(self, "spline_point"), live(self, "spline_payload"), live(self, "spline_mac"), live(self, "spline_blend") || self.tamper_onehot);
            for cls in ["spline_point", "spline_payload", "spline_mac", "spline_blend"] {
                if live(self, cls) {
                    self.fire(cls);
                }
            }
            self.tamper_onehot = false;
            // The key's point and payload base, `(r_top, r_low)` of the dealt bits.
            let mut key_r: Vec<(usize, u64)> = rs.iter().map(|&r| ((r >> fbits) as usize, r & ((1u64 << fbits) - 1))).collect();
            if self.fire("spline_nonbit") {
                // Non-bits `b_F - 2`, `b_0 + 2^(F + 1)` (consistent MACs): `u` is unchanged, the linear `r_top` drops by 2
                // and `r_low` grows by `2^(F + 1)`, and the key follows them, so the point and payload checks pass and the
                // output is bucket `b + 2` extrapolated two buckets back. Only the bit check sees it.
                bits[fbits] = fp61_sub(bits[fbits], 2);
                bits[0] = fp61_add(bits[0], 1u64 << (fbits + 1));
                key_r[0] = ((key_r[0].0 + kb - 2) % kb, key_r[0].1 + (1u64 << (fbits + 1)));
            }
            let (pa, pb) = (self.pair[a], self.pair[b]);
            let kd = fp61_add(self.dk[a], self.dk[b]);
            let g = &self.ggm;
            let per: Vec<Vec<u8>> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "sx/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "sx/b", (c << 20) | ch as u64);
                let mut cws = Vec::new();
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let (r_top, r_low) = key_r[i];
                    let mut alpha = (kb - r_top) & (kb - 1);
                    if t_point && i == 0 {
                        // The point one bucket off, payload and MAC half consistent with it.
                        alpha = (alpha + 1) & (kb - 1);
                    }
                    let mut beta = vec![1u64; 2 * l];
                    for m in 1..l {
                        beta[m] = fp61_mul(beta[m - 1], r_low);
                    }
                    if t_payload && i == 0 {
                        // `beta_1 = r_low + 1` with a consistent MAC half: a small payload error.
                        beta[1] = fp61_add(beta[1], 1);
                    }
                    for m in 0..l {
                        beta[l + m] = fp61_mul(kd, beta[m]);
                    }
                    if t_mac && i == 0 {
                        // The MAC half only: the value half is honest.
                        beta[l] = fp61_add(beta[l], 1);
                    }
                    let (mut ka, _kb) = vdpf_gen(g, tab(i).k_bits, alpha, &beta, seed_a, seed_b);
                    if t_blend && i == 0 {
                        blend_adjacent_leaf_slots(&mut ka, alpha, 0x1234_5678);
                    }
                    cws.extend_from_slice(&ka.cw_bytes());
                }
                cws
            });
            let cws: Vec<u8> = per.concat();
            self.net.exchange(vec![(a, cws.clone()), (b, cws)], &[], Traffic::Offline);
            // Bits and the MAC-half check's mask `rho` in one dealing. `rho` hides `X` (which depends on the key's point
            // and payload) from the evaluators; a corrupt dealer's bad `rho` reveals only its own key to them.
            let mut own_rho = self.os("sx/rho", c);
            let mut dealt = bits;
            dealt.extend((0..n).map(|_| own_rho.fp()));
            self.deal_bits_dealer(a, b, c, &dealt);
            self.open_masked_dealer(d, tr);
            (dz(), Au::zeros(nb), dz(), vec![dz(); 9])
        } else {
            let lead = me == a;
            let other = if lead { b } else { a };
            let off = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            assert_eq!(off.len(), n * kb_cw);
            let mut dealt = self.deal_bits_eval(d, c, nb + n);
            let rho = dealt.range(nb..nb + n);
            dealt.v.truncate(nb);
            dealt.m.truncate(nb);
            let bits = dealt;
            let comb = |w: &[u64], lo: usize, hi: usize| -> Vec<u64> { w.chunks_exact(NB).map(|ch| ch[lo..hi].iter().enumerate().fold(0u64, |acc, (j, &v)| fp61_add(acc, fp61_mul(1u64 << j, v)))).collect() };
            let (uv, um) = (comb(&bits.v, 0, NB), comb(&bits.m, 0, NB));
            let (zraw, mz, _) = self.open_masked(d, tr, &uv, &um, &[], "spline_open");
            self.record(d, &zraw, &mz);
            // `hat = (z + bnd - bnd) mod 2^R`. With `T = tr + bnd < 2^59` and any 61-bit mask, `T + u = z' + w p`,
            // `w in {0, 1}`, and `p = 1 mod 2^R`, so `hat = tr + r - w (mod 2^R)`: exact unless the opening wrapped
            // (probability `< 2 bnd / p` for an honest mask), one tick low if it did. No abort either way.
            let hats: Vec<u32> = zraw.iter().map(|&z| (fp61_add(z, bnd).wrapping_sub(bnd) & rmask) as u32).collect();
            // Challenges from the evaluator pair's seed, which the dealer never sees.
            let mut ch = Stream::new(&self.pair[other], "sx/chal", c);
            let (chi, chi2, lam1, lam2) = (ch.fp(), ch.fp(), ch.fp(), ch.fp());
            let powers = |x: u64, len: usize| -> Vec<u64> {
                let mut v = Vec::with_capacity(len);
                let mut acc = 1u64;
                for _ in 0..len {
                    v.push(acc);
                    acc = fp61_mul(acc, x);
                }
                v
            };
            let pw = powers(chi, kb);
            let pw2: Vec<u64> = pw.iter().map(|&x| fp61_mul(x, x)).collect();
            // `chi'^(j + 1)`: no coefficient is a constant, so the dealer's `rho` cannot cancel a MAC error on one entry.
            let xp: Vec<u64> = powers(chi2, l * kb).into_iter().map(|v| fp61_mul(v, chi2)).collect();
            let idx: Vec<u64> = (0..kb as u64).collect();
            let lam = [0, lam1, lam2];
            let party_bit = if lead { 0u8 } else { 1u8 };
            let roots: Vec<[u8; 16]> = {
                let pd = self.pair[d];
                let lbl = if lead { "sx/a" } else { "sx/b" };
                let per: Vec<Vec<[u8; 16]>> = par_map(chunks, |chn| {
                    let mut s = Stream::new(&pd, lbl, (c << 20) | chn as u64);
                    (chn * CH..((chn + 1) * CH).min(n)).map(|_| s.seed16()).collect()
                });
                per.concat()
            };
            let kdd = self.dk[d];
            let g = &self.ggm;
            // Per element: (y, X, A_0, B_0, C_0, I, A_lambda, C_lambda, C_1, C_2), each as (value part, MAC part).
            let res: Vec<Vec<[(u64, u64); 10]>> = par_map(chunks, |chn| {
                let mut scr = VdpfScratch::new();
                let mut full = vec![0u64; kb * 2 * l];
                (chn * CH..((chn + 1) * CH).min(n))
                    .map(|i| {
                        let t = tab(i);
                        // the evaluator's root has its control bit cleared; `from_cw_bytes` refuses a root with it set (41f1117)
                        let mut root = roots[i];
                        root[0] &= 0xfe;
                        let key = VdpfKey::from_cw_bytes(t.k_bits, 2 * l, party_bit, root, &off[i * kb_cw..(i + 1) * kb_cw]).expect("cw");
                        vdpf_eval_full_into(g, &key, &mut full, &mut scr);
                        let hat = hats[i];
                        let top = (hat >> fbits) as usize;
                        let hl = (hat as u64) & ((1u64 << fbits) - 1);
                        let hp: Vec<u64> = (0..=t.degree).map(|e| fpow(hl, e)).collect();
                        let mut out = [(0u64, 0u64); 10];
                        for half in 0..2 {
                            let comp = |m: usize| &full[(half * l + m) * kb..(half * l + m + 1) * kb];
                            let mut y = 0u64;
                            for m in 0..l {
                                for j in m..l {
                                    let cf = fp61_mul(binom(j, m), hp[j - m]);
                                    let cf = if m % 2 == 1 { fp61_sub(0, cf) } else { cf };
                                    y = fp61_add(y, fp61_mul(cf, fp61_dot_rot(comp(m), &t.c[j], top)));
                                }
                            }
                            let mut x = 0u64;
                            for m in 0..l {
                                x = fp61_add(x, fp61_dot_lazy(comp(m), &xp[m * kb..(m + 1) * kb]));
                            }
                            let u0 = comp(0);
                            let sum = |v: &[u64]| v.iter().fold(0u64, |s, &e| fp61_add(s, e));
                            let (mut al, mut cl) = (0u64, 0u64);
                            let mut cm = [0u64; 3];
                            for m in 1..l {
                                cm[m] = sum(comp(m));
                                al = fp61_add(al, fp61_mul(lam[m], fp61_dot_lazy(comp(m), &pw)));
                                cl = fp61_add(cl, fp61_mul(lam[m], cm[m]));
                            }
                            let vals = [y, x, fp61_dot_lazy(u0, &pw), fp61_dot_lazy(u0, &pw2), sum(u0), fp61_dot_lazy(u0, &idx), al, cl, cm[1], cm[2]];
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
                            o.1 = fp61_add(o.1, fp61_mul(kdd, o.0));
                        }
                        out
                    })
                    .collect()
            });
            let res: Vec<[(u64, u64); 10]> = res.into_iter().flatten().collect();
            let col = |k: usize| Au { v: res.iter().map(|r| r[k].0).collect(), m: res.iter().map(|r| r[k].1).collect() };
            let mut y = col(0);
            if lead && self.fire("spline_eval") {
                y.v[0] = fp61_add(y.v[0], TAMPER_DELTA);
            }
            (y, bits, rho, (1..10).map(col).collect())
        };
        let tested = self.checks.bind;
        // 1. MAC half: open `X + rho` (MAC-checked). Its MAC residual is `sum_j chi'^(j + 1) eps_j + eps_rho`, `eps` the MAC-half
        //    errors, which the dealer cannot cancel without `chi'`.
        let (bk, ck) = (self.checks.mac, tested);
        self.checks.mac = bk && ck;
        let _ = self.open_pair(d, &sc[0].add(&rho), "spline_xopen");
        self.checks.mac = bk;
        // 2. Bits.
        self.poly_check_if(&bits, &[0, 1], (d + 2) % 3, false, "bit_tuple", self.checks.bits);
        if self.checks.bits {
            self.bit_checked += n as u64;
        }
        // 3. Squares from custodian `d + 2` (not the key dealer); every challenge is already folded into the inputs.
        let lin = |c: u64, x: &Au| x.lin(|v| v.iter().map(|&t| fp61_mul(c, t)).collect());
        let (a0, b0, c0, ii, al, cl, c1, c2) = (&sc[1], &sc[2], &sc[3], &sc[4], &sc[5], &sc[6], &sc[7], &sc[8]);
        let bitsum = |lo: usize, hi: usize| -> Au {
            let f = |w: &[u64]| -> Vec<u64> { if w.is_empty() { vec![0; n] } else { w.chunks_exact(NB).map(|ch| ch[lo..hi].iter().enumerate().fold(0u64, |acc, (j, &v)| fp61_add(acc, fp61_mul(1u64 << j, v)))).collect() } };
            Au { v: f(&bits.v), m: f(&bits.m) }
        };
        let r_low = bitsum(0, fbits);
        let r_top = bitsum(fbits, fbits + kbits);
        // Payload challenges `gamma_1`, `s` (`gamma_2 = s^2`), known to the evaluators only; `d`'s shares here are zero.
        let (g1, sq) = if me == d { (0, 0) } else { let o = if me == a { b } else { a }; let mut st = Stream::new(&self.pair[o], "sx/pay", c); (st.fp(), st.fp()) };
        let ir = ii.add(&r_top);
        let mut sq_in = a0.clone();
        sq_in.extend(&cl.add(a0));
        sq_in.extend(&Au { v: vsub(&cl.v, &a0.v), m: vsub(&cl.m, &a0.m) });
        sq_in.extend(&ir);
        sq_in.extend(&lin(sq, &r_low));
        let sqs = self.poly_core(&sq_in, &[0, 0, 1], (d + 2) % 3, false, "sketch_tuple");
        let part = |k: usize| sqs.range(k * n..(k + 1) * n);
        let sub = |x: &Au, y: &Au| Au { v: vsub(&x.v, &y.v), m: vsub(&x.m, &y.m) };
        // 4. Zero tests: one-hot `A_0^2 - B_0`, support `4 (A_lambda - C_lambda A_0)`, unit `C_0 - 1`, point
        //    `(I + r_top)(I + r_top - K)`, payload `gamma_1 (C_1 - r_low) + s^2 C_2 - (s r_low)^2`.
        let t1 = sub(&part(0), b0);
        let t2 = sub(&lin(4, al), &sub(&part(1), &part(2)));
        let t3 = self.add_const(c0, fp61_sub(0, 1));
        let t4 = sub(&part(3), &lin(kb as u64, &ir));
        let mut t5 = lin(g1, &sub(c1, &r_low));
        if l == 3 {
            t5 = t5.add(&sub(&lin(fp61_mul(sq, sq), c2), &part(4)));
        }
        let mut zt = t1;
        for t in [t2, t3, t4, t5] {
            zt.extend(&t);
        }
        if tested {
            self.zero_test(&zt);
        }
        self.spline_bound += n as u64;
        y
    }

    /// Verified spline: input truncated to ticks by [`Party::trunc_v`], then one bit-dealt run ([`Party::spline_x`]); under
    /// `--spline-dual` or `--dealer-free`, two runs under dealers `d` and `d + 1` with their difference range-checked
    /// against the adjacent-bucket discrepancy. Pair-held by the (first) dealer's evaluators.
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
        if !self.spline_dual && !self.dealer_free {
            let d1 = (self.call % 3) as usize;
            return self.spline_x(spec, &tr, bnd, d1);
        }
        let (y1, y2) = if self.dealer_free {
            let base = dark_nonlin::dpf_dkg3::Shape::of(t0);
            let p1 = self.next_preprocessed_spline(base, n);
            let p2 = self.next_preprocessed_spline(base, n);
            assert_eq!(p2.d, (p1.d + 1) % 3, "preprocessed helpers out of order");
            // Challenges of the binding tests of both runs: public coins, committed and opened now, after every key
            // and mask bit of the two slots is fixed.
            let commit = self.coin_commit("spline-pre/chal");
            let coin = self.coin_reveal(commit, t0.payload_len() + 1);
            let d1 = p1.d;
            (self.spline_pre(spec, &tr, bnd, d1, p1, &coin), self.spline_pre(spec, &tr, bnd, (d1 + 1) % 3, p2, &coin))
        } else {
            let d1 = (self.call % 3) as usize;
            (self.spline_lin(spec, &tr, bnd, d1), self.spline_lin(spec, &tr, bnd, (d1 + 1) % 3))
        };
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

/// Statistical falsifier for the selective failure: three custodians in threads over a temp-dir mesh run hundreds of
/// single-element truncations under a dealer deviation and record, per input, how often the run aborts.
#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{catch_unwind, AssertUnwindSafe};

    const S: u32 = 8;
    const VB: u32 = 20;
    /// Inputs with low part `L = x mod 2^S` of `2^(S - 1)` and `0`.
    const X_HALF: i64 = 1000 * (1 << S) + (1 << (S - 1));
    const X_ZERO: i64 = 1000 * (1 << S);

    #[derive(Clone, Copy)]
    struct Cfg {
        dual: bool,
        range: bool,
        bits: bool,
        /// (tamper class, deviating custodian)
        tamper: Option<(&'static str, usize)>,
        vb: u32,
        s: u32,
        half: bool,
        /// Run [`Party::spline_v`] on [`spline_table`] instead of a truncation (`vb`, `s`, `half` unused).
        spline: bool,
        spline_dual: bool,
        /// `--weaken bind`.
        weaken_bind: bool,
        /// `--weaken mac`.
        weaken_mac: bool,
        /// The old opening check, without the opened values in the MAC stream.
        no_echo: bool,
    }


    /// `f(x) = x^3` for `x > 0`, `0` below: exactly flat on the negative half, steep on the positive one. 64 buckets,
    /// 16 fraction bits (22-bit ring), degree 2, `Q46`, on `[-4, 4)`; tick `2^-19`.
    fn spline_table() -> &'static VecSplineTable {
        static T: std::sync::OnceLock<VecSplineTable> = std::sync::OnceLock::new();
        T.get_or_init(|| VecSplineTable::from_fn(6, 16, 2, 46, -4.0, 8.0, |x: f64| if x > 0.0 { x * x * x } else { 0.0 }))
    }

    /// The two values an honest spline run may output for input `x` (ticks): bucket `b` at the offset, or bucket `b + 1`
    /// extrapolated (`hat`'s low part below the mask's).
    fn spline_candidates(x: i64) -> [u64; 2] {
        let t = spline_table();
        let i = x + (4 << 19);
        let (b, low) = ((i >> t.frac_bits) as usize, i & ((1 << t.frac_bits) - 1));
        [t.eval_bucket_fp61(b, low), t.eval_bucket_fp61(b + 1, low - (1 << t.frac_bits))]
    }

    /// Per trial: did any custodian abort, and the opened output (`None` when aborted).
    fn run_trials(tag: &str, cfg: Cfg, xs: &[i64], trials: usize) -> Vec<Vec<Option<i64>>> {
        // Quiet the expected MAC-check panics; anything else still reports.
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("vg-stat-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let seed = |i: usize, j: usize| -> [u8; 32] {
            let mut h = [0u8; 32];
            turboshake128(format!("vg-stat/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
            h
        };
        let parties: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(id, j) });
                let own = seed(id, id + 10);
                let xs = xs.to_vec();
                std::thread::spawn(move || {
                    let net = Mesh::start(id, &dir, false).unwrap();
                    let mut p = Party::new(net, pair, own);
                    p.trunc_dual = cfg.dual;
                    p.spline_dual = cfg.spline_dual;
                    p.checks.bind = !cfg.weaken_bind;
                    p.checks.mac = !cfg.weaken_mac;
                    p.no_open_echo = cfg.no_echo;
                    p.checks.range = cfg.range;
                    p.checks.bits = cfg.bits;
                    if let Some((class, who)) = cfg.tamper {
                        // `who == 3`: every custodian carries the class (for a one-dealer step only its dealer acts).
                        if who == id || who == 3 {
                            p.tamper = Some(class.into());
                        }
                    }
                    let mut out = Vec::new();
                    for &x in &xs {
                        let mut row = Vec::new();
                        for _ in 0..trials {
                            p.tamper_fired = false;
                            let share = if id == 0 { fp_from_i128(x as i128) } else { 0 };
                            let r = catch_unwind(AssertUnwindSafe(|| {
                                let xa = p.auth3(&[share]);
                                let y = if cfg.spline {
                                    let tabs = std::slice::from_ref(spline_table());
                                    let spec = SplineSpec { tables: tabs, tab_of: None, in_frac: 19, val_bits: 21 };
                                    p.spline_v(&spec, &xa)
                                } else {
                                    p.trunc_v(&xa, cfg.vb, cfg.s, cfg.half, Some(0))
                                };
                                p.flush();
                                y.v[0]
                            }));
                            row.push(r.ok());
                        }
                        out.push(row);
                    }
                    out
                })
            })
            .collect();
        let per: Vec<Vec<Vec<Option<u64>>>> = parties.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        (0..xs.len())
            .map(|k| {
                (0..trials)
                    .map(|t| match (per[0][k][t], per[1][k][t], per[2][k][t]) {
                        (Some(a), Some(b), Some(c)) => Some(fp_signed(fp61_add(fp61_add(a, b), c)) as i64),
                        _ => None,
                    })
                    .collect()
            })
            .collect()
    }

    fn rate(row: &[Option<i64>]) -> f64 {
        row.iter().filter(|r| r.is_none()).count() as f64 / row.len() as f64
    }

    /// Errors `y - floor(x / 2^S)` of the runs that completed.
    fn errs(row: &[Option<i64>], x: i64) -> Vec<i64> {
        row.iter().flatten().map(|&y| y - x.div_euclid(1 << S)).collect()
    }

    /// The error range of `trunc_x` (`bit_trunc_exact`): `{0, 1}` when `2^S` does not divide `x`, `{-1, 0}` when it does.
    fn in_range(e: i64, x: i64) -> bool {
        if x.rem_euclid(1 << S) == 0 { e == 0 || e == -1 } else { e == 0 || e == 1 }
    }

    const N: usize = 300;

    /// Bytes and online rounds per truncated element, summed over the three custodians, for one call on 1000
    /// elements (`trunc_v` with its range check, and `range_check` alone), both constructions.
    #[test]
    fn trunc_cost_per_element() {
        const NE: usize = 1000;
        let mut rows = Vec::new();
        for dual in [false, true] {
            let tag = if dual { "cost-dual" } else { "cost-bits" };
            let dir = std::env::temp_dir().join(format!("vg-stat-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 1; 32]);
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 100; 32]);
                        p.trunc_dual = dual;
                        let xs: Vec<u64> = (0..NE).map(|i| if id == 0 { fp_from_i128(i as i128 * 977 - 400_000) } else { 0 }).collect();
                        let xa = p.auth3(&xs);
                        let mut out = Vec::new();
                        for what in ["trunc_v", "range_check"] {
                            let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                            if what == "trunc_v" {
                                p.trunc_v(&xa, 24, 10, true, Some(0));
                            } else {
                                let w = p.add_const(&xa, 1 << 20);
                                p.range_check(&w, 22);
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
            for (k, what) in ["trunc_v", "range_check"].iter().enumerate() {
                let bytes: u64 = per.iter().map(|v| v[k].0).sum();
                let rounds = per.iter().map(|v| v[k].1).max().unwrap();
                rows.push((dual, *what, bytes as f64 / NE as f64, rounds));
            }
        }
        for (dual, what, b, r) in &rows {
            eprintln!("cost {}: {what}: {b:.0} bytes per element (three custodians), {r} online rounds (max custodian, incl. flush)", if *dual { "dual" } else { "bits" });
        }
        // Regression bounds around the measured 9976 / 5056 (bits) and 649 / 392 (dual) bytes, 6 / 4 and 8 / 5 rounds.
        let bound = [(false, "trunc_v", 10_500.0, 6), (false, "range_check", 5_400.0, 4), (true, "trunc_v", 700.0, 8), (true, "range_check", 420.0, 5)];
        for ((dual, what, b, r), (bd, bw, bb, br)) in rows.iter().zip(bound) {
            assert_eq!((*dual, *what), (bd, bw));
            assert!(*b <= bb && *r <= br, "cost regression: {what} ({}) {b:.0} bytes, {r} rounds", if *dual { "dual" } else { "bits" });
        }
    }

    /// Privacy falsifier for the dealer's share hand-over in `open_masked`: for an input pair-held by the dealer and `a` (the
    /// previous call's output), the old raw hand-over lets `a` read the input off its own share plus the dealer's
    /// message; the padded one does not. The run is a bit-dealt truncation with dealer 0, so `a = 1`.
    #[test]
    fn falsifier_raw_handover_privacy() {
        const X: i64 = 123_456_789;
        let mut seen = Vec::new();
        for raw in [true, false] {
            let tag = if raw { "hand-raw" } else { "hand-pad" };
            let dir = std::env::temp_dir().join(format!("vg-stat-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 7; 32]);
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 50; 32]);
                        p.raw_handover = raw;
                        p.checks.range = false;
                        // `x` pair-held by custodians 0 (the dealer) and 1 (`a`): 0 holds `x - r`, 1 holds `r`.
                        let r = 987_654_321u64;
                        let share = match id { 0 => fp61_sub(fp_from_i128(X as i128), r), 1 => r, _ => 0 };
                        let xa = p.auth3(&[share]);
                        p.trunc_v(&xa, 40, 8, false, Some(0));
                        p.flush();
                        std::mem::take(&mut p.views)
                    })
                })
                .collect();
            let per: Vec<Vec<Vec<u64>>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
            drop(client.join().unwrap());
            let _ = std::fs::remove_dir_all(&dir);
            // Custodian 1's views: the opening of `z = x + u` (as `a`), then the bit check (as an evaluator of the tuple
            // dealer 2, which holds the other share of the bits).
            seen.push(per[1].clone());
        }
        let x = fp_from_i128(X as i128);
        let bitlike = |v: &[u64]| v.len() == 61 && v.iter().all(|&b| b <= 1);
        for (raw, v) in [(true, &seen[0]), (false, &seen[1])] {
            // Per opening: own share + message, then the same plus the evaluator's own pad.
            assert_eq!(v.len(), 4, "two openings evaluated by custodian 1");
            let reads_x = v[0][0] == x || v[1][0] == x;
            let reads_bits = bitlike(&v[2]) || bitlike(&v[3]);
            eprintln!("handover falsifier ({}): custodian 1 reads x: {reads_x}, reads the 61 mask bits: {reads_bits}", if raw { "raw" } else { "padded" });
            assert_eq!(reads_x, raw, "the input read off the dealer's share");
            assert_eq!(reads_bits, raw, "the mask bits read off the tuple dealer's share");
        }
    }

    #[test]
    fn spline_zero_test_hides_the_missing_mac_key_part() {
        let tag = "zt-key";
        let dir = std::env::temp_dir().join(format!("vg-zt-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 11; 32]);
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 60; 32]);
                    let xs: Vec<u64> = [-3i64 << 19, 1 << 18, 5 << 17].iter().map(|&x| if id == 0 { fp_from_i128(x as i128) } else { 0 }).collect();
                    let xa = p.auth3(&xs);
                    let tabs = std::slice::from_ref(spline_table());
                    let spec = SplineSpec { tables: tabs, tab_of: None, in_frac: 19, val_bits: 21 };
                    let _ = p.spline_v(&spec, &xa);
                    p.flush();
                    (std::mem::take(&mut p.zero_test_seen), p.dk)
                })
            })
            .collect();
        let per: Vec<(Vec<Vec<u64>>, [u64; 3])> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        // `Delta_i` from a custodian that holds it (`i + 1`).
        let delta_part = |i: usize| per[(i + 1) % 3].1[i];
        let delta = fp61_add(fp61_add(delta_part(0), delta_part(1)), delta_part(2));
        let mut readers = Vec::new();
        for (r, (seen, dk)) in per.iter().enumerate() {
            assert_eq!(dk[r], 0, "custodian {r} holds no Delta_{r}");
            let neg = fp61_sub(0, delta_part(r));
            if seen.iter().flatten().any(|&m| m == neg) {
                // Its own two parts plus the one read off the message: the whole key.
                let mine = fp61_add(dk[(r + 1) % 3], dk[(r + 2) % 3]);
                assert_eq!(fp61_add(mine, delta_part(r)), delta);
                readers.push(r);
            }
        }
        assert!(readers.is_empty(), "exposed MAC key parts for {readers:?}");
    }

    /// Opening equivocation: a dealer that sends `b` an opening one off and pays for it in `a`'s MAC share passes the
    /// old opening check, and with a zero mask the two evaluators' floors then differ exactly when `x mod 2^8 = 255`,
    /// which the output's range check turns into an abort that depends on `x`. With the opened values in the stream the
    /// equivocation aborts for every input.
    #[test]
    fn falsifier_opening_equivocation() {
        let xs = [255i64 + 1000 * 256, 254 + 1000 * 256];
        let cfg = |no_echo: bool| Cfg { dual: false, range: true, bits: true, tamper: Some(("om_equivocate", 0)), vb: VB, s: S, half: false, spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo };
        let old = run_trials("equiv-old", cfg(true), &xs, N / 6);
        let new = run_trials("equiv-new", cfg(false), &xs, N / 6);
        eprintln!("equivocation falsifier: old check abort rate low byte 255 {:.3}, 254 {:.3}; new {:.3}, {:.3}", rate(&old[0]), rate(&old[1]), rate(&new[0]), rate(&new[1]));
        assert_eq!((rate(&old[0]), rate(&old[1])), (1.0, 0.0), "old opening check: the abort depends on x");
        assert_eq!((rate(&new[0]), rate(&new[1])), (1.0, 1.0), "opened values in the stream: the equivocation always aborts");
    }

    /// The spline dual check's selective failure and its absence in the bit-dealt spline.
    #[test]
    fn falsifier_spline_selective_failure() {
        // Flat (`f = 0` around it) and steep inputs, in ticks of 2^-19, with arbitrary low bits.
        let (x_flat, x_steep) = (-(2i64 << 19) + 12_345, (2i64 << 19) + 12_345);
        let xs = [x_flat, x_steep];
        let sp = |dual: bool, tamper: Option<(&'static str, usize)>, bits: bool| Cfg { dual: false, range: true, bits, tamper, vb: 0, s: 0, half: false, spline: true, spline_dual: dual, weaken_bind: false, weaken_mac: false, no_echo: false };
        let report = |name: &str, r: &[Vec<Option<i64>>]| {
            eprintln!("spline falsifier {name}: abort rate flat {:.3}, steep {:.3} ({} trials each)", rate(&r[0]), rate(&r[1]), r[0].len());
        };
        // Old dual construction, point one bucket off: inside the tolerance where f is flat, outside where it is steep.
        let old = run_trials("sp-old-point", sp(true, Some(("spline_point", 1)), true), &xs, N / 3);
        report("old spline_point", &old);
        assert_eq!(rate(&old[0]), 0.0, "old construction, flat input: the shifted point is inside the tolerance");
        assert_eq!(rate(&old[1]), 1.0, "old construction, steep input: the shifted point is outside it");
        // New construction, honest: never aborts, and every output is one of the two exact table evaluations.
        let xs_h = [x_flat, x_steep, 0, 1, (4i64 << 19) - 1 - (1 << 16), -(4i64 << 19) + 3, (1i64 << 19) + (1 << 16) - 1];
        let hon = run_trials("sp-new-honest", sp(false, None, true), &xs_h, N / 3);
        for (k, &x) in xs_h.iter().enumerate() {
            assert_eq!(rate(&hon[k]), 0.0, "honest spline run aborted (x = {x})");
            let cand = spline_candidates(x);
            let hits = hon[k].iter().flatten().filter(|&&y| fp_from_i128(y as i128) == cand[0]).count();
            assert!(hon[k].iter().flatten().all(|&y| cand.contains(&fp_from_i128(y as i128))), "spline output not a table value (x = {x})");
            eprintln!("spline falsifier new honest x = {x}: 0 aborts, bucket b {hits}/{}, bucket b + 1 the rest", hon[k].len());
        }
        // New construction under the analogous dealer deviations: the same abort rate for both inputs.
        for class in ["spline_point", "spline_payload", "spline_mac", "spline_blend", "spline_nonbit"] {
            let r = run_trials(&format!("sp-new-{class}"), sp(false, Some((class, 3)), true), &xs, N / 6);
            report(&format!("new {class}"), &r);
            assert_eq!((rate(&r[0]), rate(&r[1])), (1.0, 1.0), "{class}");
        }
        // The checks are load-bearing: weakened, the binding deviations are accepted and the point shift shows up as a
        // wrong output on the steep input.
        let mut wk = sp(false, Some(("spline_point", 3)), true);
        wk.weaken_bind = true;
        let r = run_trials("sp-new-point-weak", wk, &xs, N / 6);
        report("new spline_point, binding checks off", &r);
        assert_eq!((rate(&r[0]), rate(&r[1])), (0.0, 0.0));
        let wrong = r[1].iter().flatten().filter(|&&y| !spline_candidates(x_steep).contains(&fp_from_i128(y as i128))).count();
        assert_eq!(wrong, r[1].len(), "the shifted point gives a wrong steep output when unchecked");
        for class in ["spline_payload", "spline_mac", "spline_blend"] {
            let mut wk = sp(false, Some((class, 3)), true);
            wk.weaken_bind = true;
            // A MAC-half error, and the blend (which edits the value half only, leaving the MAC half inconsistent), also
            // break the MACs of the key output's linear forms, so the MAC checks of the square openings catch them too
            // (equally data-independent): their controls disable both.
            wk.weaken_mac = class != "spline_payload";
            let r = run_trials(&format!("sp-new-{class}-weak"), wk, &xs, N / 6);
            report(&format!("new {class}, binding checks off{}", if wk.weaken_mac { " and MAC checks off" } else { "" }), &r);
            assert_eq!((rate(&r[0]), rate(&r[1])), (0.0, 0.0), "{class}: only the binding checks catch it");
            if class != "spline_mac" {
                // The payload error and the blend change the value on the steep input (the MAC-half error does not).
                let wrong = r[1].iter().flatten().filter(|&&y| !spline_candidates(x_steep).contains(&fp_from_i128(y as i128))).count();
                assert_eq!(wrong, r[1].len(), "{class}: unchecked, the steep output is not a table value");
            }
        }
        let r = run_trials("sp-new-nonbit-weak", sp(false, Some(("spline_nonbit", 3)), false), &xs, N / 6);
        report("new spline_nonbit, bit check off", &r);
        assert_eq!((rate(&r[0]), rate(&r[1])), (0.0, 0.0));
        let wrong = r[1].iter().flatten().filter(|&&y| !spline_candidates(x_steep).contains(&fp_from_i128(y as i128))).count();
        assert_eq!(wrong, r[1].len(), "the non-bits give a wrong steep output when unchecked");
    }

    /// Three dealer-free custodians on threads over a temp-dir mesh; `f` runs on each.
    fn run3_dealer_free<R: Send + 'static>(tag: &str, f: impl Fn(&mut Party) -> R + Send + Sync + Copy + 'static) -> Vec<R> {
        let dir = std::env::temp_dir().join(format!("vg-df-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let (dir, tag) = (dir.clone(), tag.to_string());
                std::thread::spawn(move || {
                    let seed = |i: usize, j: usize| -> [u8; 32] {
                        let mut h = [0u8; 32];
                        turboshake128(format!("vg-df/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
                        h
                    };
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(id, id + 10));
                    p.dealer_free = true;
                    f(&mut p)
                })
            })
            .collect();
        let out = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    /// Three one-element dealer-free spline calls on `x` after one preprocessing of all three. Per call: the opened
    /// output, or `None` if a custodian aborted in it. A tampering custodian `c` deviates in the generation of the one
    /// call it evaluates twice, call `c + 1 mod 3`.
    fn dealer_free_splines(tag: &str, tamper: Option<(&'static str, usize)>, bind: bool, x: i64) -> Vec<Option<i64>> {
        let per = run3_dealer_free(tag, move |p| {
            p.checks.bind = bind;
            if let Some((class, who)) = tamper {
                if who == p.id {
                    p.tamper = Some(class.into());
                }
            }
            p.preprocess_splines(&[(dark_nonlin::dpf_dkg3::Shape::of(spline_table()), 1); 3]);
            let share = if p.id == 0 { fp_from_i128(x as i128) } else { 0 };
            (0..3)
                .map(|_| {
                    catch_unwind(AssertUnwindSafe(|| {
                        let xa = p.auth3(&[share]);
                        let tabs = std::slice::from_ref(spline_table());
                        let spec = SplineSpec { tables: tabs, tab_of: None, in_frac: 19, val_bits: 21 };
                        let y = p.spline_v(&spec, &xa);
                        p.flush();
                        y.v[0]
                    }))
                    .ok()
                })
                .collect::<Vec<Option<u64>>>()
        });
        (0..3)
            .map(|k| match (per[0][k], per[1][k], per[2][k]) {
                (Some(a), Some(b), Some(c)) => Some(fp_signed(fp61_add(fp61_add(a, b), c)) as i64),
                _ => None,
            })
            .collect()
    }

    /// M1-B. Custodian 1 evaluates both runs of call 2 (helpers 2 and 0). In both generations it feeds the top point
    /// bit of the gate flipped (`actual ^ (1 << (depth - 1))`): both masks move by `K / 2`, neither key does, so both
    /// runs read the bucket half the table away and agree exactly. The dual check alone accepts that for every input
    /// (control: binding tests off, the call completes with a value that is not a table value of `x`). With the
    /// generation's bits authenticated and the point test on them, the call aborts; so does the same shift made on
    /// the custodian's share of the bit with a consistent MAC. The two calls it evaluates once are untouched.
    #[test]
    fn dealer_free_spline_rejects_a_mask_moved_off_its_key() {
        let x = (2i64 << 19) + 12_345;
        let cand = spline_candidates(x);
        let table_value = |y: Option<i64>| y.is_some_and(|y| cand.contains(&fp_from_i128(y as i128)));
        let hon = dealer_free_splines("honest", None, true, x);
        assert!(hon.iter().all(|&y| table_value(y)), "honest dealer-free splines: {hon:?}");
        for class in ["dkg_point", "dkg_bit_share"] {
            let r = dealer_free_splines(class, Some((class, 1)), true, x);
            assert!(table_value(r[0]) && table_value(r[1]), "{class}: {r:?}");
            assert_eq!(r[2], None, "{class}: the call whose masks left their keys must abort");
        }
        let weak = dealer_free_splines("dkg_point-unbound", Some(("dkg_point", 1)), false, x);
        assert!(table_value(weak[0]) && table_value(weak[1]), "{weak:?}");
        assert!(weak[2].is_some() && !table_value(weak[2]), "without the binding tests the shifted call is accepted with a wrong value: {weak:?}");
    }

    /// M1-C. A second `preprocess_splines` call (the next block) continues the session's slot counter: the same
    /// schedule index gets other masks and other keys. Restarting at slot 0 reproduced both, so the two blocks' opened
    /// `hat` values differed by exactly the difference of their inputs.
    #[test]
    fn second_preprocessing_call_draws_fresh_masks_and_keys() {
        let per = run3_dealer_free("slots", |p| {
            let sched = [(dark_nonlin::dpf_dkg3::Shape::of(spline_table()), 2)];
            p.preprocess_splines(&sched);
            p.preprocess_splines(&sched);
            assert_eq!((p.dkg_slots, p.pre_spline.len()), (4, 4));
            let take = |s: &super::dealerfree::PreSpline| s.data.as_ref().map(|d| (d.u.clone(), d.cws.clone(), d.roots.clone()));
            (0..4).map(|k| take(&p.pre_spline[k])).collect::<Vec<_>>()
        });
        let mut compared = 0;
        for slots in &per {
            for k in 0..2 {
                if let (Some(first), Some(second)) = (&slots[k], &slots[k + 2]) {
                    assert!(first.0 != second.0 && first.1 != second.1 && first.2 != second.2, "slot {k} repeats in the second call");
                    compared += 1;
                }
            }
        }
        assert_eq!(compared, 4, "each of the two schedule slots has two evaluators");
    }

    /// Bytes and online rounds per spline element (one 1000-element `spline_v`, inputs in ticks inside the table's valid
    /// window `[x_min, x_min + width - h)`), bit-dealt
    /// against the old two-dealer construction, summed over the three custodians.
    #[test]
    fn spline_cost_per_element() {
        let ne: usize = std::env::var("SPCOST_N").ok().map(|v| v.parse().unwrap()).unwrap_or(1000);
        let only: Option<bool> = std::env::var("SPCOST_DUAL").ok().map(|v| v == "1");
        let mut rows = Vec::new();
        for dual in [false, true] {
            if only.is_some_and(|o| o != dual) {
                continue;
            }
            let tag = if dual { "spcost-dual" } else { "spcost-bits" };
            let dir = std::env::temp_dir().join(format!("vg-stat-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 1; 32]);
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 100; 32]);
                        p.spline_dual = dual;
                        let xs: Vec<u64> = (0..ne).map(|i| if id == 0 { fp_from_i128(i as i128 * 3989 - 2_000_000) } else { 0 }).collect();
                        let xa = p.auth3(&xs);
                        let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        let tabs = std::slice::from_ref(spline_table());
                        let spec = SplineSpec { tables: tabs, tab_of: None, in_frac: 19, val_bits: 21 };
                        p.spline_v(&spec, &xa);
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
            rows.push((dual, bytes as f64 / ne as f64, per.iter().map(|v| v.1).max().unwrap()));
        }
        for (dual, b, r) in &rows {
            eprintln!("spline cost {}: {b:.0} bytes per element (three custodians, 64 buckets, degree 2), {r} online rounds (incl. flush)", if *dual { "dual" } else { "bits" });
            // Regression bounds around the measured 6184 (bits) and 6912 (dual) bytes, 6 rounds each.
            let (bb, br) = if *dual { (7_300.0, 6) } else { (6_500.0, 6) };
            assert!(*b <= bb && *r <= br, "spline cost regression ({}): {b:.0} bytes, {r} rounds", if *dual { "dual" } else { "bits" });
        }
    }

    #[test]
    fn falsifier_selective_failure() {
        let xs = [X_HALF, X_ZERO];
        let report = |name: &str, r: &[Vec<Option<i64>>]| {
            eprintln!("falsifier {name}: abort rate L=2^(s-1) {:.3}, L=0 {:.3} ({} trials each)", rate(&r[0]), rate(&r[1]), r[0].len());
        };
        // Old construction, first dealer adds 1 to both floors: the abort depends on the secret's low bits.
        let old = run_trials("old-floor-bias", Cfg { dual: true, range: false, bits: true, tamper: Some(("floor_bias", 0)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, 4 * N);
        report("old floor_bias", &old);
        assert!((0.15..0.35).contains(&rate(&old[0])), "old construction, L = 2^(s-1): expected about 1/4");
        assert_eq!(rate(&old[1]), 0.0, "old construction, L = 0: expected no abort");

        // New construction, honest (with the output range check): never aborts, error in {0, 1}, both errors occur.
        let xs_h = [X_HALF, X_ZERO, -X_HALF, -X_ZERO, (1 << VB) - 1, -(1 << VB) + 1];
        let hon = run_trials("new-honest", Cfg { dual: false, range: true, bits: true, tamper: None, vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs_h, N);
        for (k, &x) in xs_h.iter().enumerate() {
            assert_eq!(rate(&hon[k]), 0.0, "honest run aborted (x = {x})");
            let e = errs(&hon[k], x);
            assert!(e.iter().all(|&e| in_range(e, x)), "honest error out of range (x = {x}): {:?}", e.iter().filter(|&&e| !in_range(e, x)).collect::<Vec<_>>());
        }
        let e_half = errs(&hon[0], X_HALF);
        let ones = e_half.iter().filter(|&&e| e == 1).count() as f64 / N as f64;
        eprintln!("falsifier new honest: 0 aborts over {} runs; P[e = 1] at L=2^(s-1) {ones:.3}, at L=0 {:.3}", xs_h.len() * N, errs(&hon[1], X_ZERO).iter().filter(|&&e| e == 1).count() as f64 / N as f64);
        assert!((0.35..0.65).contains(&ones), "carry not randomised by the mask");
        // Rounding (`half`): the error is relative to `floor((x + 2^(S-1)) / 2^S)`.
        let honr = run_trials("new-honest-half", Cfg { dual: false, range: true, bits: true, tamper: None, vb: VB, s: S, half: true , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs_h, N);
        for (k, &x) in xs_h.iter().enumerate() {
            let xh = x + (1 << (S - 1));
            assert_eq!(rate(&honr[k]), 0.0, "honest rounding run aborted (x = {x})");
            assert!(errs(&honr[k], xh).iter().all(|&e| in_range(e, xh)), "honest rounding error out of range (x = {x})");
        }

        // New construction under dealer deviations: the abort rate does not depend on the input.
        let nb = run_trials("new-nonbit", Cfg { dual: false, range: false, bits: true, tamper: Some(("bit_dealer", 0)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N);
        report("new bit_dealer (non-bit)", &nb);
        assert_eq!((rate(&nb[0]), rate(&nb[1])), (1.0, 1.0));
        let tu = run_trials("new-tuple", Cfg { dual: false, range: false, bits: true, tamper: Some(("bit_tuple", 2)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N);
        report("new bit_tuple (bad alpha^2 from the check dealer)", &tu);
        assert_eq!((rate(&tu[0]), rate(&tu[1])), (1.0, 1.0));
        let tuw = run_trials("new-tuple-weak", Cfg { dual: false, range: false, bits: false, tamper: Some(("bit_tuple", 2)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N / 3);
        report("new bit_tuple, bit check off", &tuw);
        assert_eq!((rate(&tuw[0]), rate(&tuw[1])), (0.0, 0.0), "the bit_tuple abort comes from the bit check");
        let fl = run_trials("new-flip", Cfg { dual: false, range: false, bits: true, tamper: Some(("bit_flip", 0)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N);
        report("new bit_flip (a valid other mask)", &fl);
        assert_eq!((rate(&fl[0]), rate(&fl[1])), (0.0, 0.0));
        for (k, &x) in xs.iter().enumerate() {
            assert!(errs(&fl[k], x).iter().all(|&e| in_range(e, x)));
        }
        let sh = run_trials("new-shift", Cfg { dual: false, range: false, bits: true, tamper: Some(("bit_shift", 0)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N);
        report("new bit_shift (F_hi + 1 as b_s + 1)", &sh);
        // Aborts exactly when the dealer's own b_s was 1: about 1/2 for both inputs.
        assert!((0.35..0.65).contains(&rate(&sh[0])) && (0.35..0.65).contains(&rate(&sh[1])));
        assert!((rate(&sh[0]) - rate(&sh[1])).abs() < 0.15);
        for (k, &x) in xs.iter().enumerate() {
            assert!(errs(&sh[k], x).iter().all(|&e| in_range(e, x)));
        }
        // Valid masks a corrupt dealer may pick that an honest one (almost) never does: no abort, and the output stays in
        // the stated range. Low part 0 with top bit 1 drives the wrapped branch's `e = -1` case on multiples of 2^S
        // (`bit_floor_error`, `bit_floor_error_tight`); all ones is `u = 2^61 - 1 >= p`.
        // Both masks always wrap, so the error is a fixed function of `r = (x + half) mod 2^S` (`bit_floor_error` with
        // `U = u - p`): `2^61 - 2^S` has low part 0 and `U mod 2^S = 2^S - 1`, so `e = -[r = 0]`; `2^61 - 1` has low part
        // `2^S - 1 >= 1` and `U mod 2^S = 2^S - 2`, so `e = [r >= 2]`. A uniform mask gives either pattern on a run only for a few
        // specific values of `u` (such as `p - 1`), so hundreds of runs matching it show the injection fired.
        let xs_e = [X_HALF, X_ZERO, -X_ZERO, (1 << VB) - 1, -(1 << VB) + 1, -(1 << VB) + (1 << S), X_ZERO + 1];
        for half in [false, true] {
            for (class, tag) in [("bit_lowzero", "new-lowzero"), ("bit_allones", "new-allones")] {
                let tag = format!("{tag}-{half}");
                let r = run_trials(&tag, Cfg { dual: false, range: true, bits: true, tamper: Some((class, 0)), vb: VB, s: S, half , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs_e, N / 3);
                for (k, &x) in xs_e.iter().enumerate() {
                    let a = x + if half { 1 << (S - 1) } else { 0 };
                    let rr = a.rem_euclid(1 << S);
                    let want = if class == "bit_lowzero" { -((rr == 0) as i64) } else { (rr >= 2) as i64 };
                    assert_eq!(rate(&r[k]), 0.0, "{class}: a valid mask aborted (x = {x}, half {half})");
                    let e = errs(&r[k], a);
                    eprintln!("falsifier new {class}, half {half}, x = {x}: 0 aborts, every error {want}: {}", e.iter().all(|&v| v == want));
                    assert!(e.iter().all(|&v| v == want), "{class}: expected error {want} on every run (x = {x}, half {half}): {e:?}");
                    assert!(in_range(want, a));
                }
            }
        }
        // The bit check is load-bearing: without it the non-bit moves the output by TAMPER_DELTA and nothing aborts.
        let weak = run_trials("new-nonbit-weak", Cfg { dual: false, range: false, bits: false, tamper: Some(("bit_dealer", 0)), vb: VB, s: S, half: false , spline: false, spline_dual: false, weaken_bind: false, weaken_mac: false, no_echo: false }, &xs, N);
        report("new bit_dealer, bit check off", &weak);
        for (k, &x) in xs.iter().enumerate() {
            assert_eq!(rate(&weak[k]), 0.0);
            let e = errs(&weak[k], x);
            let shifted = e.iter().filter(|&&e| e == TAMPER_DELTA as i64 || e == TAMPER_DELTA as i64 + 1).count();
            eprintln!("falsifier new bit_dealer, bit check off, x = {x}: {shifted}/{N} outputs off by TAMPER_DELTA (+carry)");
            assert!(shifted > N * 9 / 10);
        }
    }
}
