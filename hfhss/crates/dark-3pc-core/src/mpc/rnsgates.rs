//! Wrap-free truncation over the two-plane modulus `M = p61 * m61` with pair-seeded masks ([`Party::trunc_rns`];
//! arithmetic in `dark_nonlin::rns_trunc`, proofs in `lean/Hfhss/RnsTruncation.lean`).
//!
//! ## Two-plane wires
//! An [`Au2`] holds a value in both planes: plane `p` modulo `p61` (an ordinary [`Au`]) and plane `q` modulo
//! `m61 = 2^61 - 1`, each with its own MAC under its own replicated key. Plane `q`'s key parts `Delta'_i` come from the
//! pair seed of `i + 1` and `i + 2` under a separate label, so custodian `p` again knows every part but `Delta'_p`.
//!
//! ## Pair-known values are authenticated for free
//! A value `s` both custodians `i < j` of a pair compute from their seed is shared with no message: `i` holds the
//! value `s`, `j` and the third custodian `k` hold `0`; the MAC shares are `(Delta_j + Delta_k) s` at `i`, `Delta_i s`
//! at `j` and `0` at `k`, which sum to `Delta s` ([`Party::pair_value`]). A member of the pair that uses another `s'`
//! (in its value share or in its MAC term) leaves a MAC error that is a nonzero multiple of its own missing key part
//! (`Delta_i (s' - s)` either way), so the next MAC-checked opening that uses the value aborts except with
//! probability `1/p` per plane. The third custodian holds zeros; changing them is an ordinary share error.
//!
//! ## The gate
//! Each pair `{a, b}` expands, per element, a mask `r_ab` uniform on `[-2^(s-1), 2^K - 2^(s-1))` and its quotient
//! `q_ab` from `seed(a, b)` (`dark_nonlin::rns_trunc::pair_mask`, `K = 119`). The custodians form
//! `[xhat] = [x] + [r_01] + [r_12] + [r_20]` locally and the dealer `d`'s two evaluators open it in both planes in one
//! round ([`Party::open2`], `d`'s shares handed over padded as in `open_masked`), MAC-checked in both planes, with the
//! opened values themselves in the pair's stream so a lying or equivocating sender is caught by the stage digest.
//! They lift `xhat` by CRT (wrap-free: `xhat_wrap_free`, `opening_determines`) and output
//! `[y] = floor((xhat + 2^(s-1)) / 2^s) - [q_01] - [q_12] - [q_20]` in both planes: within two units of `x / 2^s`
//! (`trunc_error_bound`).
//!
//! What changes against the bit-dealt `trunc_x`:
//! - no dealer and nothing dealt, so no bit check and no offline bytes; online, one opening per plane;
//! - no custodian influences the output: every mask comes from a pair with an honest member, so there is no mask
//!   choice through which a corrupt dealer picks the error (`trunc_x`'s bounded adversarial slack is gone);
//! - the error is in `(-2, 2)` units (`trunc_x`: `{-1, 0, 1}`), mean `-2^-s` units;
//! - privacy is statistical, `< 2^(vb + 1 - K)` per opening (`opening_stat_dist`): `2^-70` at `vb = 48`, `2^-60` at
//!   `vb = 58`. Over a run the bound adds up; [`Party::rns_stat_dist`] accumulates it (about `8.5 M` openings in a
//!   48-token Bonsai block, so `2^-47` if every one had `vb = 48`);
//! - correctness does not depend on the input bound: any authenticated input with `|x| < M/2 - 3 * 2^K` is
//!   truncated within two units, so no range check is needed to keep the gate in its exact domain. An input beyond
//!   `vb` costs privacy (the bound above with its actual size), never correctness.
//!
//! Every other primitive of this module is single-plane (`Fp61`); a pipeline that feeds `trunc_rns` must carry its
//! values in both planes. See `notes/rns-truncation.md`.

use super::*;
use dark_nonlin::rns_trunc::{crt_centered, m61_add, m61_from_i128, m61_mul, m61_reduce128, m61_sub, output_public, p61_inv_mod_m61, pair_mask, RnsTruncParams};
use dark_nonlin::field61::fp61_sub;
use dark_nonlin::rns_trunc::M61;

/// A value in both planes: `p` modulo `p61`, `q` modulo `m61`, each with its MAC shares.
#[derive(Clone, Debug, Default)]
pub struct Au2 {
    pub p: Au,
    pub q: Au,
}

impl Au2 {
    pub fn zeros(n: usize) -> Self {
        Self { p: Au::zeros(n), q: Au::zeros(n) }
    }
    pub fn len(&self) -> usize {
        self.p.len()
    }
    pub fn add(&self, o: &Au2) -> Self {
        Self { p: self.p.add(&o.p), q: Au { v: qadd(&self.q.v, &o.q.v), m: qadd(&self.q.m, &o.q.m) } }
    }
}

/// Two-plane authenticated wire with `Ext2(p61) x Ext2(m61)` MACs (`>= 121.97`-bit active security against
/// single-plane zero-divisor deviations `(0, delta_m)` and `(delta_p, 0)`):
/// - `p.v`, `q.v` are base-ring shares in `F_p61 x F_m61` (`16 B/elem` on the wire),
/// - `(p.m, p_m1)` is the `Ext2(p61) = F_p61[u]/(u^2 - 3)` MAC share `Delta_p * v_p`,
/// - `(q.m, q_m1)` is the `Ext2(m61) = F_m61[i]/(i^2 + 1)` MAC share `Delta_q * v_q`.
#[derive(Clone, Debug, Default)]
pub struct Au2Ext {
    pub p: Au,
    pub q: Au,
    pub p_m1: Vec<u64>,
    pub q_m1: Vec<u64>,
}

impl Au2Ext {
    pub fn zeros(n: usize) -> Self {
        Self { p: Au::zeros(n), q: Au::zeros(n), p_m1: vec![0; n], q_m1: vec![0; n] }
    }
    pub fn len(&self) -> usize {
        debug_assert_eq!(self.p.len(), self.q.len());
        debug_assert_eq!(self.p.len(), self.p_m1.len());
        debug_assert_eq!(self.p.len(), self.q_m1.len());
        self.p.len()
    }
    pub fn add(&self, o: &Au2Ext) -> Self {
        Self {
            p: self.p.add(&o.p),
            q: Au { v: qadd(&self.q.v, &o.q.v), m: qadd(&self.q.m, &o.q.m) },
            p_m1: vadd(&self.p_m1, &o.p_m1),
            q_m1: qadd(&self.q_m1, &o.q_m1),
        }
    }
}

/// Abort on a received word that is not a reduced element of its plane: an honest sender only sends reduced words,
/// and an unreduced one would take the receiver's field arithmetic outside its exact domain.
fn check_words(v: &[u64], bound: u64, _what: &str) {
    if v.iter().any(|&w| w >= bound) {
        wire_value::<()>(Err(WireError::UnreducedElement));
    }
}

/// [`check_words`] for a message laid out as consecutive runs of `(length, plane bound)`.
pub(super) fn check_layout(v: &[u64], runs: &[(usize, u64)], what: &str) {
    if runs.iter().try_fold(0usize, |sum, r| sum.checked_add(r.0)) != Some(v.len()) {
        wire_value::<()>(Err(WireError::InvalidLength));
    }
    let mut at = 0;
    for &(k, b) in runs {
        check_words(&v[at..at + k], b, what);
        at += k;
    }
}

pub(super) fn qadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_add(x, y)).collect()
}

pub(super) fn qsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_sub(x, y)).collect()
}

/// Uniform `m61` elements from a stream (bias `< 2^-67`).
pub(super) fn qrand(s: &mut Stream, n: usize) -> Vec<u64> {
    (0..n).map(|_| m61_reduce128(s.u128())).collect()
}

/// Plane-`q` real key part `Delta_{i,q,0}`, drawn from the pair seed of the two custodians other than `i`.
pub(super) fn plane_q_key_part(pair: &[[u8; 32]; 3], id: usize, i: usize) -> u64 {
    m61_reduce128(Stream::new(&pair[3 - i - id], "mac/delta/m61", i as u64).u128())
}

/// Plane-`p` imaginary `Ext2(p61)` `u`-limb key part `Delta_{i,p,1}`, drawn from the pair seed of the two custodians other than `i`.
pub(super) fn plane_p_key1_part(pair: &[[u8; 32]; 3], id: usize, i: usize) -> u64 {
    Stream::new(&pair[3 - i - id], "mac/delta1/p61", i as u64).fp()
}

/// Plane-`q` imaginary `Ext2(m61)` `i`-limb key part `Delta_{i,q,1}`, drawn from the pair seed of the two custodians other than `i`.
pub(super) fn plane_q_key1_part(pair: &[[u8; 32]; 3], id: usize, i: usize) -> u64 {
    m61_reduce128(Stream::new(&pair[3 - i - id], "mac/delta1/m61", i as u64).u128())
}

/// One segment of a segmented truncation ([`Party::trunc_rns_segs`]): the next `len` elements, `|x| < 2^vb`, shifted
/// right by `s`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TruncSeg {
    pub len: usize,
    pub vb: u32,
    pub s: u32,
}

impl TruncSeg {
    /// The deployed parameters of each of the `n` elements, validated per segment (`vb <= 58`, wrap-free).
    fn params(segs: &[TruncSeg], n: usize, gate: &str) -> Vec<RnsTruncParams> {
        assert_eq!(segs.iter().map(|g| g.len).sum::<usize>(), n, "{gate}: segments do not cover the {n} inputs");
        let mut out = Vec::with_capacity(n);
        for g in segs {
            let prm = RnsTruncParams::deployed(g.vb, g.s);
            prm.validate().unwrap_or_else(|e| panic!("{e}"));
            assert!(g.vb <= 58, "{gate}: vb {}", g.vb);
            out.resize(out.len() + g.len, prm);
        }
        out
    }

    /// Union-bound statistical distance of opening every segment (`2^(vb + 1 - K)` per element).
    fn stat_dist(segs: &[TruncSeg]) -> f64 {
        segs.iter().map(|g| g.len as f64 * 2f64.powi(RnsTruncParams::deployed(g.vb, g.s).privacy_log2())).sum()
    }
}

impl Party {
    /// This custodian's half of plane `p`'s imaginary `Ext2(p61)` pair key for dealer `d`.
    pub(super) fn kp1(&self, d: usize) -> u64 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            fp61_add(self.dk1[d], self.dk1[b])
        } else {
            assert_eq!(self.id, b);
            self.dk1[a]
        }
    }

    /// This custodian's half of plane `q`'s imaginary `Ext2(m61)` pair key for dealer `d`.
    pub(super) fn kp1_q(&self, d: usize) -> u64 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            m61_add(self.dk1_q[d], self.dk1_q[b])
        } else {
            assert_eq!(self.id, b);
            self.dk1_q[a]
        }
    }

    /// Record an `Ext2(p61)` opening `w` with both real (`m0`) and imaginary (`m1`) MAC shares (`Pr[forge] <= p61^-2 < 2^-121.97`).
    pub(super) fn record_p_ext2(&mut self, d: usize, w: &[u64], m0: &[u64], m1: &[u64]) {
        assert_eq!(w.len(), m0.len());
        assert_eq!(w.len(), m1.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let (k0, k1) = (self.kp(d), self.kp1(d));
        let neg = self.id == b;
        let s = &mut self.sig[other];
        s.reserve(3 * w.len());
        for ((&x, &r0), &r1) in w.iter().zip(m0).zip(m1) {
            let v0 = fp61_sub(r0, fp61_mul(k0, x));
            let v1 = fp61_sub(r1, fp61_mul(k1, x));
            s.push(if neg { fp61_sub(0, v0) } else { v0 });
            s.push(if neg { fp61_sub(0, v1) } else { v1 });
        }
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        if echo {
            s.extend_from_slice(w);
        }
    }

    /// Record an `Ext2(m61)` opening `w` with both real (`m0`) and imaginary (`m1`) MAC shares (`Pr[forge] <= m61^-2 < 2^-122`).
    pub(super) fn record_q_ext2(&mut self, d: usize, w: &[u64], m0: &[u64], m1: &[u64]) {
        assert_eq!(w.len(), m0.len());
        assert_eq!(w.len(), m1.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let (k0, k1) = (self.kp_q(d), self.kp1_q(d));
        let neg = self.id == b;
        let s = &mut self.sig[other];
        s.reserve(3 * w.len());
        for ((&x, &r0), &r1) in w.iter().zip(m0).zip(m1) {
            let v0 = m61_sub(r0, m61_mul(k0, x));
            let v1 = m61_sub(r1, m61_mul(k1, x));
            s.push(if neg { m61_sub(0, v0) } else { v0 });
            s.push(if neg { m61_sub(0, v1) } else { v1 });
        }
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        if echo {
            s.extend_from_slice(w);
        }
    }

    /// This custodian's half of plane `q`'s pair key for dealer `d` (as [`Party::kp`]).
    pub(super) fn kp_q(&self, d: usize) -> u64 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            m61_add(self.dk_q[d], self.dk_q[b])
        } else {
            assert_eq!(self.id, b);
            self.dk_q[a]
        }
    }

    /// [`Party::record`] for plane `q`: the MAC residual `m - k w` modulo `m61`, then the opened values.
    pub(super) fn record_q(&mut self, d: usize, w: &[u64], mw: &[u64]) {
        assert_eq!(w.len(), mw.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let k = self.kp_q(d);
        let neg = self.id == b;
        let s = &mut self.sig[other];
        s.reserve(2 * w.len());
        for (&x, &m) in w.iter().zip(mw) {
            let v = m61_sub(m, m61_mul(k, x));
            s.push(if neg { m61_sub(0, v) } else { v });
        }
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        if echo {
            s.extend_from_slice(w);
        }
    }

    /// Authenticated shares, in both planes, of integers `vals` that custodians `i` and `j` both computed (module doc).
    /// Every custodian calls it; only `i` and `j` read `vals` (the third passes anything of the right length).
    pub(super) fn pair_value(&self, i: usize, j: usize, vals: &[i128]) -> Au2 {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let n = vals.len();
        let me = self.id;
        if me == k {
            return Au2::zeros(n);
        }
        let (vp, vq): (Vec<u64>, Vec<u64>) = vals.iter().map(|&v| (fp_from_i128(v), m61_from_i128(v))).unzip();
        let (cp, cq) = if me == i { (fp61_add(self.dk[j], self.dk[k]), m61_add(self.dk_q[j], self.dk_q[k])) } else { (self.dk[i], self.dk_q[i]) };
        let p = Au { m: vp.iter().map(|&v| fp61_mul(cp, v)).collect(), v: if me == i { vp } else { vec![0; n] } };
        let q = Au { m: vq.iter().map(|&v| m61_mul(cq, v)).collect(), v: if me == i { vq } else { vec![0; n] } };
        Au2 { p, q }
    }

    /// `x + c` for a public integer vector `c` known to `d`'s evaluators only: `a` adds it to its value share, and the
    /// pair splits the MAC term by the pair key (`k_a + k_b = Delta`). `d` returns `x` unchanged.
    pub(super) fn add_pair_public(&self, d: usize, x: &Au2, c: &[i128]) -> Au2 {
        let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == d {
            return x.clone();
        }
        let lead = self.id == a;
        let (kp, kq) = (self.kp(d), self.kp_q(d));
        let mut y = x.clone();
        for (i, &ci) in c.iter().enumerate() {
            let (cp, cq) = (fp_from_i128(ci), m61_from_i128(ci));
            if lead {
                y.p.v[i] = fp61_add(y.p.v[i], cp);
                y.q.v[i] = m61_add(y.q.v[i], cq);
            }
            y.p.m[i] = fp61_add(y.p.m[i], fp61_mul(kp, cp));
            y.q.m[i] = m61_add(y.q.m[i], m61_mul(kq, cq));
        }
        y
    }

    /// Opening of `x` in both planes between `d`'s evaluators in one round, `d`'s shares folded in through padded
    /// hand-overs (as `open_masked`). Returns the opened values and this side's MAC shares of them, per plane, at
    /// `a`/`b`; `d` gets empty vectors. The caller records both planes.
    pub(super) fn open2(&mut self, d: usize, x: &Au2) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let (zp, mzp, zq, mzq, _) = self.open2_ex(d, x, &[], &[]);
        (zp, mzp, zq, mzq)
    }

    /// [`Party::open2`] that also sends `extra` words to the other evaluator in the same round and returns the other
    /// evaluator's extra words as received (the caller adds its own and binds the sum by a later relation, as
    /// `open_masked`'s extra; they are not MAC-checked). `extra_planes` gives the plane of each run of extra words, so
    /// received words are checked to be reduced.
    pub(super) fn open2_ex(&mut self, d: usize, x: &Au2, extra: &[u64], extra_planes: &[(usize, u64)]) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let hc = self.next_hand();
        if me == d {
            let pad = |j: usize| {
                let mut s = Stream::new(&self.pair[j], "om2/k", hc);
                let kp = s.fps(n);
                (kp, qrand(&mut s, n))
            };
            let ((kap, kaq), (kbp, kbq)) = (pad(a), pad(b));
            let mut kap_s = Stream::new(&self.pair[b], "om2/kappa", hc);
            let (kpm, kqm) = (kap_s.fps(n), qrand(&mut kap_s, n));
            let mut to_a = vsub(&x.p.v, &kbp);
            to_a.extend(qsub(&x.q.v, &kbq));
            to_a.extend(vsub(&x.p.m, &kpm));
            to_a.extend(qsub(&x.q.m, &kqm));
            let mut to_b = vsub(&x.p.v, &kap);
            to_b.extend(qsub(&x.q.v, &kaq));
            if self.fire("rns_equivocate") {
                // `b` opens `xhat + 1` in plane `p` and `a`'s MAC share gains `Delta_a`, which `d` knows: the pair's MAC
                // residuals still cancel (`k_b = Delta_a`); only the opened values in the stream differ.
                to_b[0] = fp61_add(to_b[0], 1);
                to_a[2 * n] = fp61_add(to_a[2 * n], self.dk[a]);
            }
            self.net.exchange(vec![(a, enc_u64(&to_a)), (b, enc_u64(&to_b))], &[], Traffic::Online);
            return (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut ks = Stream::new(&self.pair[d], "om2/k", hc);
        let (kp, kq) = (ks.fps(n), qrand(&mut ks, n));
        let mut mp = x.p.v.clone();
        let mut mq = x.q.v.clone();
        if lead && self.fire("rns_open") {
            mp[0] = fp61_add(mp[0], TAMPER_DELTA);
        }
        if lead && self.fire("rns_open_q") {
            mq[0] = m61_add(mq[0], TAMPER_DELTA);
        }
        let mut send = vadd(&mp, &kp);
        send.extend(qadd(&mq, &kq));
        send.extend_from_slice(extra);
        let r = self.net.exchange(vec![(other, enc_u64(&send))], &[d, other], Traffic::Online);
        let (fd, th) = (wire_value(dec_words(&r[0])), wire_value(dec_words(&r[1])));
        if lead {
            check_layout(&fd, &[(n, P61), (n, M61), (n, P61), (n, M61)], "open2 hand-over");
        } else {
            check_layout(&fd, &[(n, P61), (n, M61)], "open2 hand-over");
        }
        assert_eq!(th.len(), 2 * n + extra.len(), "malformed open2 opening half: length {}", th.len());
        check_layout(&th[..2 * n], &[(n, P61), (n, M61)], "open2 opening half");
        let ex = th[2 * n..].to_vec();
        check_layout(&ex, extra_planes, "open2 extra");
        let zp: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mp[i], th[i]), fd[i])).collect();
        let zq: Vec<u64> = (0..n).map(|i| m61_add(m61_add(mq[i], th[n + i]), fd[n + i])).collect();
        let (mzp, mzq) = if lead {
            (vadd(&x.p.m, &fd[2 * n..3 * n]), qadd(&x.q.m, &fd[3 * n..4 * n]))
        } else {
            let mut s = Stream::new(&self.pair[d], "om2/kappa", hc);
            let (kpm, kqm) = (s.fps(n), qrand(&mut s, n));
            (vadd(&x.p.m, &kpm), qadd(&x.q.m, &kqm))
        };
        (zp, mzp, zq, mzq, ex)
    }

    /// Wrap-free truncation `floor((x + R + 2^(s-1)) / 2^s)` of a two-plane value, `R` the sum of the three pairs'
    /// remainders (module doc): within two units of `x / 2^s` for every `|x| < 2^vb`, `vb <= 58`. `dealer` fixes which
    /// custodian does not see the opening (default: rotating). The output is held by all three custodians.
    pub fn trunc_rns(&mut self, x: &Au2, vb: u32, s: u32, dealer: Option<usize>) -> Au2 {
        self.trunc_rns_segs(x, &[TruncSeg { len: x.len(), vb, s }], dealer)
    }

    /// [`Party::trunc_rns`] of consecutive segments, each with its own `(vb, s)`, in ONE opening round: every element
    /// is masked and opened exactly as a one-segment call with its segment's parameters would (the per-element mask
    /// stream is shared, so one segment reproduces [`Party::trunc_rns`] bit for bit), and each segment adds its own
    /// `2^(vb + 1 - K)` per element to [`Party::rns_stat_dist`].
    pub fn trunc_rns_segs(&mut self, x: &Au2, segs: &[TruncSeg], dealer: Option<usize>) -> Au2 {
        let n = x.len();
        let prms = TruncSeg::params(segs, n, "trunc_rns");
        let (c, d, a, _b) = self.begin(dealer);
        let me = self.id;
        // Fuse both active pairs' mask expansion, x + R, and -Q directly in-place (skipping the non-member pair).
        let mut xhat = x.clone();
        let mut out = Au2::zeros(n);
        for (i, j) in [(0usize, 1usize), (1, 2), (0, 2)] {
            if me != i && me != j {
                continue;
            }
            let k = 3 - i - j;
            let peer = if me == i { j } else { i };
            let (cp, cq) = if me == i {
                (fp61_add(self.dk[j], self.dk[k]), m61_add(self.dk_q[j], self.dk_q[k]))
            } else {
                (self.dk[i], self.dk_q[i])
            };
            let is_val_holder = me == i;
            let tamper_r = n > 0 && ((me == i && self.fire("rns_pair_mask")) || (me == j && self.fire("rns_pair_mac")));
            let mut st = Stream::new(&self.pair[peer], "rns/mask", c);
            for (idx, prm) in prms.iter().enumerate() {
                let mut m = pair_mask(st.u128(), prm);
                if idx == 0 && tamper_r {
                    m.r += (TAMPER_DELTA as i128) << prm.shift;
                }
                let (rp, rq) = (fp_from_i128(m.r), m61_from_i128(m.r));
                let (qp, qq) = (fp_from_i128(m.q), m61_from_i128(m.q));
                if is_val_holder {
                    xhat.p.v[idx] = fp61_add(xhat.p.v[idx], rp);
                    xhat.q.v[idx] = m61_add(xhat.q.v[idx], rq);
                    out.p.v[idx] = fp61_sub(out.p.v[idx], qp);
                    out.q.v[idx] = m61_sub(out.q.v[idx], qq);
                }
                xhat.p.m[idx] = fp61_add(xhat.p.m[idx], fp61_mul(cp, rp));
                xhat.q.m[idx] = m61_add(xhat.q.m[idx], m61_mul(cq, rq));
                out.p.m[idx] = fp61_sub(out.p.m[idx], fp61_mul(cp, qp));
                out.q.m[idx] = m61_sub(out.q.m[idx], m61_mul(cq, qq));
            }
        }
        let (zp, mzp, zq, mzq) = self.open2(d, &xhat);
        self.rns_truncated += n as u64;
        // Union bound over this run's openings: each adds `2^(vb + 1 - K)` for its declared `vb` (`opening_stat_dist`).
        self.rns_stat_dist += TruncSeg::stat_dist(segs);
        if me == d {
            return out;
        }
        self.record(d, &zp, &mzp);
        self.record_q(d, &zq, &mzq);
        let pinv = p61_inv_mod_m61();
        let lead = me == a;
        let (kp, kq) = (self.kp(d), self.kp_q(d));
        for idx in 0..n {
            let ci = output_public(crt_centered(zp[idx], zq[idx], pinv), prms[idx].shift);
            let (cp, cq) = (fp_from_i128(ci), m61_from_i128(ci));
            if lead {
                out.p.v[idx] = fp61_add(out.p.v[idx], cp);
                out.q.v[idx] = m61_add(out.q.v[idx], cq);
            }
            out.p.m[idx] = fp61_add(out.p.m[idx], fp61_mul(kp, cp));
            out.q.m[idx] = m61_add(out.q.m[idx], m61_mul(kq, cq));
        }
        out
    }
}

/// One plane's field: `p61` ([`FP`]) or `m61` ([`FQ`]).
pub(super) trait Fld {
    const TAG: &'static str;
    fn add(a: u64, b: u64) -> u64;
    fn sub(a: u64, b: u64) -> u64;
    fn mul(a: u64, b: u64) -> u64;
    fn from_i128(v: i128) -> u64;
    fn rand(s: &mut Stream) -> u64;
    fn rands(s: &mut Stream, n: usize) -> Vec<u64> {
        (0..n).map(|_| Self::rand(s)).collect()
    }
    fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
        a.iter().zip(b).map(|(&x, &y)| Self::add(x, y)).collect()
    }
    fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
        a.iter().zip(b).map(|(&x, &y)| Self::sub(x, y)).collect()
    }
    fn pow(x: u64, e: usize) -> u64 {
        (0..e).fold(1, |acc, _| Self::mul(acc, x))
    }
}

pub(super) struct FP;
pub(super) struct FQ;

impl Fld for FP {
    const TAG: &'static str = "p";
    fn add(a: u64, b: u64) -> u64 {
        fp61_add(a, b)
    }
    fn sub(a: u64, b: u64) -> u64 {
        fp61_sub(a, b)
    }
    fn mul(a: u64, b: u64) -> u64 {
        fp61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        fp_from_i128(v)
    }
    fn rand(s: &mut Stream) -> u64 {
        s.fp()
    }
}

impl Fld for FQ {
    const TAG: &'static str = "q";
    fn add(a: u64, b: u64) -> u64 {
        m61_add(a, b)
    }
    fn sub(a: u64, b: u64) -> u64 {
        m61_sub(a, b)
    }
    fn mul(a: u64, b: u64) -> u64 {
        m61_mul(a, b)
    }
    fn from_i128(v: i128) -> u64 {
        m61_from_i128(v)
    }
    fn rand(s: &mut Stream) -> u64 {
        m61_reduce128(s.u128())
    }
}

/// Field coefficients `c_0..c_K` of `prod_r (x - r)` directly in `F` (avoids `i128` overflow for large roots).
fn root_poly_fld<F: Fld>(roots: &[i64]) -> Vec<u64> {
    let mut c: Vec<u64> = vec![1];
    for &r in roots {
        let rf = F::from_i128(r as i128);
        let mut n = vec![0u64; c.len() + 1];
        for (i, &v) in c.iter().enumerate() {
            n[i + 1] = F::add(n[i + 1], v);
            n[i] = F::sub(n[i], F::mul(v, rf));
        }
        c = n;
    }
    c
}

fn binom(n: usize, k: usize) -> u64 {
    (0..k).fold(1u64, |acc, i| acc * (n - i) as u64 / (i as u64 + 1))
}

/// One plane's power tuples as an evaluator holds them: shares of `alpha^j` and `alpha'^j` (`j = 1..K`) and their MACs.
struct Powers {
    pw: Vec<Vec<u64>>,
    pw2: Vec<Vec<u64>>,
    mpw: Vec<Vec<u64>>,
    mpw2: Vec<Vec<u64>>,
}

impl Party {
    pub(super) fn dkf<F: Fld>(&self, i: usize) -> u64 {
        if F::TAG == "p" { self.dk[i] } else { self.dk_q[i] }
    }

    pub(super) fn kpf<F: Fld>(&self, d: usize) -> u64 {
        if F::TAG == "p" { self.kp(d) } else { self.kp_q(d) }
    }

    pub(super) fn record_test_f<F: Fld>(&mut self, d: usize, mw: &[u64]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let neg = self.id == b;
        self.sig[other].extend(mw.iter().map(|&m| if neg { F::sub(0, m) } else { m }));
    }

    /// Dealer side of one plane's power tuples `(alpha, ..., alpha^K)` and `(alpha', ..., alpha'^K)` for call `c`
    /// (`a`'s shares and MAC bases from `seed(d, a)`, `b`'s shares from `seed(d, b)` and the message). `bad`: deal
    /// `alpha^2 + TAMPER_DELTA` for element 0, with a consistent MAC.
    fn deal_powers<F: Fld>(&self, a: usize, b: usize, c: u64, n: usize, kk: usize, bad: bool, off: &mut Vec<u64>) {
        let mut sa = self.ps(a, &format!("pc2/a/{}", F::TAG), c);
        let mut sb = self.ps(b, &format!("pc2/b/{}", F::TAG), c);
        let (al_a, al2_a) = (F::rands(&mut sa, n), F::rands(&mut sa, n));
        let (al_b, al2_b) = (F::rands(&mut sb, n), F::rands(&mut sb, n));
        let (al, al2) = (F::vadd(&al_a, &al_b), F::vadd(&al2_a, &al2_b));
        let mut pw = vec![al.clone()];
        let mut pw2 = vec![al2.clone()];
        for j in 1..kk {
            pw.push((0..n).map(|i| F::mul(pw[j - 1][i], al[i])).collect());
            pw2.push((0..n).map(|i| F::mul(pw2[j - 1][i], al2[i])).collect());
        }
        if bad {
            pw[1][0] = F::add(pw[1][0], TAMPER_DELTA);
        }
        for j in 1..kk {
            off.extend(F::vsub(&pw[j], &F::rands(&mut sa, n)));
        }
        for j in 1..kk {
            off.extend(F::vsub(&pw2[j], &F::rands(&mut sa, n)));
        }
        let mut mu = self.ps(a, &format!("pc2/mac/{}", F::TAG), c);
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        for v in pw.iter().chain(pw2.iter()) {
            let m = F::rands(&mut mu, n);
            off.extend(v.iter().zip(&m).map(|(&x, &u)| F::sub(F::mul(kd, x), u)));
        }
    }

    /// Evaluator side of [`Party::deal_powers`]; `b` reads its part of the dealer's message from `msg` at `pos`.
    fn recv_powers<F: Fld>(&self, d: usize, c: u64, n: usize, kk: usize, msg: &[u64], pos: &mut usize) -> Powers {
        let lead = self.id == (d + 1) % 3;
        let mut s = self.ps(d, &format!("pc2/{}/{}", if lead { "a" } else { "b" }, F::TAG), c);
        let (al, al2) = (F::rands(&mut s, n), F::rands(&mut s, n));
        let (mut pw, mut pw2) = (vec![al], vec![al2]);
        let take = |pos: &mut usize| {
            let v = msg[*pos..*pos + n].to_vec();
            *pos += n;
            v
        };
        let bases: Vec<Vec<u64>> = if lead {
            for _ in 1..kk {
                pw.push(F::rands(&mut s, n));
            }
            for _ in 1..kk {
                pw2.push(F::rands(&mut s, n));
            }
            let mut mu = self.ps(d, &format!("pc2/mac/{}", F::TAG), c);
            (0..2 * kk).map(|_| F::rands(&mut mu, n)).collect()
        } else {
            for _ in 1..kk {
                pw.push(take(pos));
            }
            for _ in 1..kk {
                pw2.push(take(pos));
            }
            (0..2 * kk).map(|_| take(pos)).collect()
        };
        let kd = self.dkf::<F>(d);
        let mac = |base: &[u64], sh: &[u64]| -> Vec<u64> { base.iter().zip(sh).map(|(&u, &v)| F::add(u, F::mul(kd, v))).collect() };
        let mpw = (0..kk).map(|j| mac(&bases[j], &pw[j])).collect();
        let mpw2 = (0..kk).map(|j| mac(&bases[kk + j], &pw2[j])).collect();
        Powers { pw, pw2, mpw, mpw2 }
    }

    /// One plane of the evaluators' side: MAC shares of `P(x) = sum_j coef_j x^j` from the opened `e = x - alpha`
    /// (`x^j = sum_i binom(j, i) e^(j - i) alpha^i`), and the sacrifice residuals
    /// `t^j alpha^j - sum_i binom(j, i) rho^(j - i) alpha'^i` (`j = 2..K`) from the opened `rho = t alpha - alpha'`.
    fn poly_plane<F: Fld>(&self, d: usize, coef: &[u64], e: &[u64], rho: &[u64], t: u64, pw: &Powers) -> (Vec<u64>, Vec<u64>) {
        let n = e.len();
        let kk = coef.len() - 1;
        let stride = kk + 1;
        let k = self.kpf::<F>(d);
        let pm = |i: usize, idx: usize, m: &[Vec<u64>]| -> u64 { if i == 0 { k } else { m[i - 1][idx] } };
        // Hoist binomial coefficients, weighted polynomial coefficients, and powers of `t` outside the element loop.
        let mut bin_f = vec![0u64; stride * stride];
        let mut c_bin = vec![0u64; stride * stride];
        for (j, &cj) in coef.iter().enumerate() {
            for i in 0..=j {
                let bf = F::from_i128(binom(j, i) as i128);
                bin_f[j * stride + i] = bf;
                c_bin[j * stride + i] = F::mul(cj, bf);
            }
        }
        let mut t_pows = vec![1u64; stride];
        for j in 1..=kk {
            t_pows[j] = F::mul(t_pows[j - 1], t);
        }
        let mut ep = vec![1u64; stride];
        let mut rp = vec![1u64; stride];
        let mut zm = Vec::with_capacity(n);
        let mut sac = Vec::with_capacity(n * (kk - 1));
        for idx in 0..n {
            let ei = e[idx];
            let ri = rho[idx];
            for j in 1..=kk {
                ep[j] = F::mul(ep[j - 1], ei);
                rp[j] = F::mul(rp[j - 1], ri);
            }
            let mut acc = 0u64;
            for i in 0..=kk {
                let mut wi = 0u64;
                for j in i..=kk {
                    wi = F::add(wi, F::mul(c_bin[j * stride + i], ep[j - i]));
                }
                acc = F::add(acc, F::mul(wi, pm(i, idx, &pw.mpw)));
            }
            zm.push(acc);
            for j in 2..=kk {
                let mut m = F::mul(t_pows[j], pw.mpw[j - 1][idx]);
                let row = &bin_f[j * stride..j * stride + j + 1];
                for i in 0..=j {
                    m = F::sub(m, F::mul(F::mul(row[i], rp[j - i]), pm(i, idx, &pw.mpw2)));
                }
                sac.push(m);
            }
        }
        (zm, sac)
    }

    /// `prod_r (x - r) = 0` in both planes for every entry of a two-plane `x` (any sharing), with power tuples from
    /// `dealer` sacrificed against a second tuple (coins from the evaluator pair's seed): the `poly_check` of
    /// `vgates` run once over both planes, one opening round for `e = x - alpha` and `rho = t alpha - alpha'` in both.
    /// The zero test of `P(x)` is recorded only if `test`.
    pub(super) fn poly_check2(&mut self, x: &Au2, roots: &[i64], dealer: usize, tclass: &str, test: bool) {
        let n = x.len();
        if self.dealer_free {
            // Dealer-free polynomial root check over `Zm`: balanced product tree of verified PCG products (`0 dealt`),
            // then MAC-only padded `zero_test2` (no power tuples dealt).
            assert!(roots.len() >= 2, "poly_check2: degree {}", roots.len());
            let mut fs: Vec<ring::Aw<ring::Zm>> = roots
                .iter()
                .map(|&r| (&self.add_const2(x, -(r as i128))).into())
                .collect();
            while fs.len() > 1 {
                let pairs = fs.len() / 2;
                let (mut l, mut r) = (ring::Aw::<ring::Zm>::default(), ring::Aw::<ring::Zm>::default());
                for k in 0..pairs {
                    l.extend(&fs[2 * k]);
                    r.extend(&fs[2 * k + 1]);
                }
                let ident: Vec<u32> = (0..(pairs * n) as u32).collect();
                let prod = self.mul_map_r(&l, &r, &ident);
                let rest = if fs.len() % 2 == 1 { fs.pop() } else { None };
                fs = (0..pairs).map(|k| prod.range(k * n..(k + 1) * n)).collect();
                if let Some(f) = rest {
                    fs.push(f);
                }
            }
            if test {
                self.zero_test2(&fs[0].to_au2());
            }
            return;
        }
        let cp = root_poly_fld::<FP>(roots);
        let cq = root_poly_fld::<FQ>(roots);
        let kk = roots.len();
        assert!(kk >= 2);
        let (c, d, a, b) = self.begin(Some(dealer));
        let me = self.id;
        if me == d {
            let bad = self.fire(tclass);
            let mut off = Vec::with_capacity(2 * (4 * kk - 2) * n);
            self.deal_powers::<FP>(a, b, c, n, kk, bad, &mut off);
            self.deal_powers::<FQ>(a, b, c, n, kk, false, &mut off);
            self.dealt_elements.fetch_add((4 * kk * n) as u64, std::sync::atomic::Ordering::Relaxed);
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            self.open2_ex(d, x, &[], &[]);
            return;
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let msg = if lead { Vec::new() } else { wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap())) };
        if !lead {
            let per = (4 * kk - 2) * n;
            check_layout(&msg, &[(per, P61), (per, M61)], "power tuples");
        }
        let mut pos = 0;
        let pp = self.recv_powers::<FP>(d, c, n, kk, &msg, &mut pos);
        let pq = self.recv_powers::<FQ>(d, c, n, kk, &msg, &mut pos);
        assert_eq!(pos, msg.len());
        let mut coin = Stream::new(&self.pair[other], "pc2/coin", c);
        let (tp, tq) = (FP::rand(&mut coin), FQ::rand(&mut coin));
        let xma = Au2 {
            p: Au { v: FP::vsub(&x.p.v, &pp.pw[0]), m: FP::vsub(&x.p.m, &pp.mpw[0]) },
            q: Au { v: FQ::vsub(&x.q.v, &pq.pw[0]), m: FQ::vsub(&x.q.m, &pq.mpw[0]) },
        };
        let rho_p: Vec<u64> = (0..n).map(|i| FP::sub(FP::mul(tp, pp.pw[0][i]), pp.pw2[0][i])).collect();
        let rho_q: Vec<u64> = (0..n).map(|i| FQ::sub(FQ::mul(tq, pq.pw[0][i]), pq.pw2[0][i])).collect();
        let mut extra = rho_p.clone();
        extra.extend_from_slice(&rho_q);
        let (ep, mep, eq, meq, ex) = self.open2_ex(d, &xma, &extra, &[(n, P61), (n, M61)]);
        self.record(d, &ep, &mep);
        self.record_q(d, &eq, &meq);
        let rho_p = FP::vadd(&rho_p, &ex[..n]);
        let rho_q = FQ::vadd(&rho_q, &ex[n..]);
        let (zp, sp) = self.poly_plane::<FP>(d, &cp, &ep, &rho_p, tp, &pp);
        let (zq, sq) = self.poly_plane::<FQ>(d, &cq, &eq, &rho_q, tq, &pq);
        if self.checks.sacrifice {
            self.record_test_f::<FP>(d, &sp);
            self.record_test_f::<FQ>(d, &sq);
            self.sacrificed += (sp.len() + sq.len()) as u64;
        }
        if test {
            self.record_test_f::<FP>(d, &zp);
            self.record_test_f::<FQ>(d, &zq);
        }
    }

    /// `x + c` for a public integer `c` known to every custodian (both planes).
    pub fn add_const2(&self, x: &Au2, c: i128) -> Au2 {
        let (cp, cq) = (fp_from_i128(c), m61_from_i128(c));
        let p = self.add_const(&x.p, cp);
        let kq = m61_mul(self.dk_q[(self.id + 1) % 3], cq);
        let q = Au { v: x.q.v.iter().map(|&v| if self.id == 0 { m61_add(v, cq) } else { v }).collect(), m: x.q.m.iter().map(|&m| m61_add(m, kq)).collect() };
        Au2 { p, q }
    }

    /// `w in [0, 2^k)` with slack, for any two-plane `w` (`3 <= k <= 56`): `y = trunc_rns(w + 2^k, s = k)` and
    /// `y in {0, 1, 2, 3}` in both planes ([`Party::poly_check2`], tuples from the third custodian, sacrificed).
    ///
    /// Completeness: for `w in [0, 2^k)`, `y = floor((w + 2^k + R + 2^(k-1)) / 2^k)` with `R in [-3 2^(k-1), 3 2^(k-1))`
    /// lies in `{0, ..., 3}` whatever the masks. Soundness: `y` is one integer in both planes (`trunc_rns` builds it
    /// from public and pair-known integers) of size below `M / 2^(k+1) + 2^(121-k)`, and a value that is `i` modulo
    /// `p61` and `i' != i` modulo `m61`, `i, i' in {0..3}`, has centered size at least `2^119.2`
    /// (`range_crt_gap`), so passing both planes forces `y in {0..3}` as an integer; then the centered lift of `w` lies
    /// in `[-3 2^k + 3, 4 2^k)` (`range_rns_sound`). This holds for any `w`, including one whose planes disagree (a
    /// CRT mix of two small values is at least `2^68`), so the check also binds a dealt value's planes together.
    pub fn range_check_rns(&mut self, w: &Au2, k: u32) {
        assert!((3..=56).contains(&k), "range_check_rns: k = {k}");
        let d1 = (self.call % 3) as usize;
        let w1 = self.add_const2(w, 1i128 << k);
        let y = self.trunc_rns(&w1, (k + 2).min(58), k, Some(d1));
        self.poly_check2(&y, &[0, 1, 2, 3], (d1 + 2) % 3, "range_tuple2", true);
        self.range_checked += w.len() as u64;
    }
}

/// One plane's Beaver tuple as an evaluator holds it.
struct Triple {
    al: Vec<u64>,
    be: Vec<u64>,
    ga: Vec<u64>,
    a2: Vec<u64>,
    g2: Vec<u64>,
    mal: Vec<u64>,
    mbe: Vec<u64>,
    mga: Vec<u64>,
}

impl Party {
    /// Dealer side of one plane's product tuple `(alpha, beta, gamma = alpha beta_map)` with its sacrifice tuple
    /// `(alpha_2, gamma_2 = alpha_2 beta_map)` (as `mul_map_at`). `bad`: `gamma + TAMPER_DELTA` for element 0 with a
    /// consistent MAC.
    fn deal_triple<F: Fld>(&self, a: usize, b: usize, c: u64, map: &[u32], m: usize, bad: bool, off: &mut Vec<u64>) {
        let n = map.len();
        let mut sa = self.ps(a, &format!("mul2/a/{}", F::TAG), c);
        let mut sb = self.ps(b, &format!("mul2/b/{}", F::TAG), c);
        let (aa, ba, ga) = (F::rands(&mut sa, n), F::rands(&mut sa, m), F::rands(&mut sa, n));
        let (ab, bb) = (F::rands(&mut sb, n), F::rands(&mut sb, m));
        let (al, be) = (F::vadd(&aa, &ab), F::vadd(&ba, &bb));
        let mut gam: Vec<u64> = (0..n).map(|i| F::mul(al[i], be[map[i] as usize])).collect();
        if bad {
            gam[0] = F::add(gam[0], TAMPER_DELTA);
        }
        let mut s2a = self.ps(a, &format!("mul2/s/{}", F::TAG), c);
        let (a2a, g2a) = (F::rands(&mut s2a, n), F::rands(&mut s2a, n));
        let a2b = F::rands(&mut self.ps(b, &format!("mul2/s/{}", F::TAG), c), n);
        off.extend(F::vsub(&gam, &ga));
        let kd = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        let mut mu = self.ps(a, &format!("mul2/mac/{}", F::TAG), c);
        for v in [&al, &be, &gam] {
            let u = F::rands(&mut mu, v.len());
            off.extend(v.iter().zip(&u).map(|(&x, &w)| F::sub(F::mul(kd, x), w)));
        }
        off.extend((0..n).map(|i| F::sub(F::mul(F::add(a2a[i], a2b[i]), be[map[i] as usize]), g2a[i])));
    }

    /// Evaluator side of [`Party::deal_triple`]; `b` reads its part of the dealer's message at `pos`.
    fn recv_triple<F: Fld>(&self, d: usize, c: u64, n: usize, m: usize, msg: &[u64], pos: &mut usize) -> Triple {
        let lead = self.id == (d + 1) % 3;
        let mut s = self.ps(d, &format!("mul2/{}/{}", if lead { "a" } else { "b" }, F::TAG), c);
        let (al, be) = (F::rands(&mut s, n), F::rands(&mut s, m));
        let mut s2 = self.ps(d, &format!("mul2/s/{}", F::TAG), c);
        let a2 = F::rands(&mut s2, n);
        let take = |pos: &mut usize, k: usize| {
            let v = msg[*pos..*pos + k].to_vec();
            *pos += k;
            v
        };
        let (ga, ua, ub, ug, g2) = if lead {
            let ga = F::rands(&mut s, n);
            let g2 = F::rands(&mut s2, n);
            let mut mu = self.ps(d, &format!("mul2/mac/{}", F::TAG), c);
            (ga, F::rands(&mut mu, n), F::rands(&mut mu, m), F::rands(&mut mu, n), g2)
        } else {
            (take(pos, n), take(pos, n), take(pos, m), take(pos, n), take(pos, n))
        };
        let kd = self.dkf::<F>(d);
        let mac = |base: &[u64], sh: &[u64]| -> Vec<u64> { base.iter().zip(sh).map(|(&u, &v)| F::add(u, F::mul(kd, v))).collect() };
        let (mal, mbe, mga) = (mac(&ua, &al), mac(&ub, &be), mac(&ug, &ga));
        Triple { al, be, ga, a2, g2, mal, mbe, mga }
    }

    /// Padded hand-over of the dealer's shares to `a` for both planes (as `hand_msg`, per-plane pads from `seed(d, b)`).
    fn hand2_msg(&self, b: usize, hc: u64, x: &Au2, y: &Au2) -> Vec<u8> {
        let mut msg = Vec::new();
        let mut sp = Stream::new(&self.pair[b], "hand2/p", hc);
        for v in [&x.p.v, &x.p.m, &y.p.v, &y.p.m] {
            msg.extend(FP::vsub(v, &FP::rands(&mut sp, v.len())));
        }
        let mut sq = Stream::new(&self.pair[b], "hand2/q", hc);
        for v in [&x.q.v, &x.q.m, &y.q.v, &y.q.m] {
            msg.extend(FQ::vsub(v, &FQ::rands(&mut sq, v.len())));
        }
        enc_u64(&msg)
    }

    /// One plane of the evaluators' Beaver product after the opening: the output shares and the sacrifice residual.
    #[allow(clippy::too_many_arguments)]
    fn mul_plane<F: Fld>(&self, d: usize, lead: bool, map: &[u32], e: &[u64], f: &[u64], rho: &[u64], tch: u64, tau: &[u64], tr: &Triple) -> (Au, u64) {
        let n = map.len();
        let k = self.kpf::<F>(d);
        let mut sres = 0u64;
        for i in 0..n {
            let r = F::sub(F::sub(F::mul(tch, tr.ga[i]), tr.g2[i]), F::mul(rho[i], tr.be[map[i] as usize]));
            sres = F::add(sres, F::mul(tau[i], r));
        }
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let j = map[i] as usize;
            let ee = F::mul(e[i], f[j]);
            let mut zv = F::add(tr.ga[i], F::add(F::mul(e[i], tr.be[j]), F::mul(f[j], tr.al[i])));
            if lead {
                zv = F::add(zv, ee);
            }
            z.push(zv);
            mz.push(F::add(F::add(tr.mga[i], F::mul(k, ee)), F::add(F::mul(e[i], tr.mbe[j]), F::mul(f[j], tr.mal[i]))));
        }
        (Au { v: z, m: mz }, sres)
    }

    /// Two-plane `z_i = x_i y_map(i)`: `mul_map` with a dealer tuple per plane, sacrificed per plane under the evaluator
    /// pair's coins, one offline message and one online round for both planes. The product is pair-held by the
    /// evaluators.
    pub fn mul_map2(&mut self, x: &Au2, y: &Au2, map: &[u32]) -> Au2 {
        let (n, m) = (x.len(), y.len());
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let hc = self.next_hand();
        if me == d {
            let bad = self.fire("mul2_triple");
            let mut off = Vec::with_capacity(2 * (5 * n + 2 * m));
            self.deal_triple::<FP>(a, b, c, map, m, bad, &mut off);
            self.deal_triple::<FQ>(a, b, c, map, m, false, &mut off);
            self.dealt_elements.fetch_add((2 * (3 * n + m)) as u64, std::sync::atomic::Ordering::Relaxed);
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            let msg = self.hand2_msg(b, hc, x, y);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au2::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let off = if lead { Vec::new() } else { wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap())) };
        if !lead {
            check_layout(&off, &[(4 * n + m, P61), (4 * n + m, M61)], "product tuples");
        }
        let mut pos = 0;
        let tp = self.recv_triple::<FP>(d, c, n, m, &off, &mut pos);
        let tq = self.recv_triple::<FQ>(d, c, n, m, &off, &mut pos);
        assert_eq!(pos, off.len());
        // Inputs with the dealer's shares folded in.
        let mut xs = x.clone();
        let mut ys = y.clone();
        if lead {
            let v = wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            check_layout(&v, &[(2 * n + 2 * m, P61), (2 * n + 2 * m, M61)], "product hand-over");
            let mut at = 0;
            let mut fold = |dst: &mut Vec<u64>, q: bool| {
                let k = dst.len();
                *dst = if q { FQ::vadd(dst, &v[at..at + k]) } else { FP::vadd(dst, &v[at..at + k]) };
                at += k;
            };
            fold(&mut xs.p.v, false);
            fold(&mut xs.p.m, false);
            fold(&mut ys.p.v, false);
            fold(&mut ys.p.m, false);
            fold(&mut xs.q.v, true);
            fold(&mut xs.q.m, true);
            fold(&mut ys.q.v, true);
            fold(&mut ys.q.m, true);
        } else {
            let mut sp = Stream::new(&self.pair[d], "hand2/p", hc);
            for v in [&mut xs.p.v, &mut xs.p.m, &mut ys.p.v, &mut ys.p.m] {
                *v = FP::vadd(v, &FP::rands(&mut sp, v.len()));
            }
            let mut sq = Stream::new(&self.pair[d], "hand2/q", hc);
            for v in [&mut xs.q.v, &mut xs.q.m, &mut ys.q.v, &mut ys.q.m] {
                *v = FQ::vadd(v, &FQ::rands(&mut sq, v.len()));
            }
        }
        let mut coin = Stream::new(&self.pair[other], "mul2/coin", c);
        let (tchp, tchq) = (FP::rand(&mut coin), FQ::rand(&mut coin));
        let (taup, tauq) = (FP::rands(&mut coin, n), FQ::rands(&mut coin, n));
        // e, f, rho per plane, one message.
        let mut ef = FP::vsub(&xs.p.v, &tp.al);
        ef.extend(FP::vsub(&ys.p.v, &tp.be));
        ef.extend((0..n).map(|i| FP::sub(FP::mul(tchp, tp.al[i]), tp.a2[i])));
        ef.extend(FQ::vsub(&xs.q.v, &tq.al));
        ef.extend(FQ::vsub(&ys.q.v, &tq.be));
        ef.extend((0..n).map(|i| FQ::sub(FQ::mul(tchq, tq.al[i]), tq.a2[i])));
        if lead && self.fire("mul2_open") {
            ef[0] = FP::add(ef[0], TAMPER_DELTA);
        }
        let th = wire_value(dec_words(&self.net.exchange(vec![(other, enc_u64(&ef))], &[other], Traffic::Online).pop().unwrap()));
        let w = 2 * n + m;
        check_layout(&th, &[(w, P61), (w, M61)], "product opening half");
        let sum = |o: usize, k: usize, q: bool| -> Vec<u64> { (o..o + k).map(|i| if q { FQ::add(ef[i], th[i]) } else { FP::add(ef[i], th[i]) }).collect() };
        let (ep, fpv, rp) = (sum(0, n, false), sum(n, m, false), sum(n + m, n, false));
        let (eq, fq, rq) = (sum(w, n, true), sum(w + n, m, true), sum(w + n + m, n, true));
        self.record(d, &ep, &FP::vsub(&xs.p.m, &tp.mal));
        self.record(d, &fpv, &FP::vsub(&ys.p.m, &tp.mbe));
        self.record_q(d, &eq, &FQ::vsub(&xs.q.m, &tq.mal));
        self.record_q(d, &fq, &FQ::vsub(&ys.q.m, &tq.mbe));
        let (zp, sp) = self.mul_plane::<FP>(d, lead, map, &ep, &fpv, &rp, tchp, &taup, &tp);
        let (zq, sq) = self.mul_plane::<FQ>(d, lead, map, &eq, &fq, &rq, tchq, &tauq, &tq);
        self.sacrificed += 2;
        if self.checks.sacrifice {
            self.record_test_f::<FP>(d, &[sp]);
            self.record_test_f::<FQ>(d, &[sq]);
        }
        Au2 { p: zp, q: zq }
    }
}

/// One plane's `Ext2` power tuples: shares of `alpha^j`, `alpha'^j` (`j = 1..K`) and both MAC limbs `(m0, m1)`.
struct PowersExt2 {
    pw: Vec<Vec<u64>>,
    pw2: Vec<Vec<u64>>,
    mpw0: Vec<Vec<u64>>,
    mpw1: Vec<Vec<u64>>,
    mpw2_0: Vec<Vec<u64>>,
    mpw2_1: Vec<Vec<u64>>,
}

impl Party {
    pub(super) fn dkf1<F: Fld>(&self, i: usize) -> u64 {
        if F::TAG == "p" { self.dk1[i] } else { self.dk1_q[i] }
    }

    pub(super) fn kpf1<F: Fld>(&self, d: usize) -> u64 {
        if F::TAG == "p" { self.kp1(d) } else { self.kp1_q(d) }
    }

    pub(super) fn record_test_f_ext2<F: Fld>(&mut self, d: usize, m0: &[u64], m1: &[u64]) {
        assert_eq!(m0.len(), m1.len());
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let neg = self.id == b;
        let s = &mut self.sig[other];
        s.reserve(2 * m0.len());
        for (&r0, &r1) in m0.iter().zip(m1) {
            s.push(if neg { F::sub(0, r0) } else { r0 });
            s.push(if neg { F::sub(0, r1) } else { r1 });
        }
    }

    /// `Ext2(p61) x Ext2(m61)` authenticated shares of integers `vals` known to pair `{i, j}` (0 rounds, 0 bytes).
    pub fn pair_value_ext2(&self, i: usize, j: usize, vals: &[i128]) -> Au2Ext {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let n = vals.len();
        let me = self.id;
        if me == k {
            return Au2Ext::zeros(n);
        }
        let (vp, vq): (Vec<u64>, Vec<u64>) = vals.iter().map(|&v| (fp_from_i128(v), m61_from_i128(v))).unzip();
        let (cp0, cq0, cp1, cq1) = if me == i {
            (
                fp61_add(self.dk[j], self.dk[k]),
                m61_add(self.dk_q[j], self.dk_q[k]),
                fp61_add(self.dk1[j], self.dk1[k]),
                m61_add(self.dk1_q[j], self.dk1_q[k]),
            )
        } else {
            (self.dk[i], self.dk_q[i], self.dk1[i], self.dk1_q[i])
        };
        let p_m0 = vp.iter().map(|&v| fp61_mul(cp0, v)).collect();
        let p_m1 = vp.iter().map(|&v| fp61_mul(cp1, v)).collect();
        let q_m0 = vq.iter().map(|&v| m61_mul(cq0, v)).collect();
        let q_m1 = vq.iter().map(|&v| m61_mul(cq1, v)).collect();
        let p = Au { m: p_m0, v: if me == i { vp } else { vec![0; n] } };
        let q = Au { m: q_m0, v: if me == i { vq } else { vec![0; n] } };
        Au2Ext { p, q, p_m1, q_m1 }
    }

    /// `x + c` for a public integer vector `c` known to `d`'s evaluators only, under `Ext2(p61) x Ext2(m61)` MACs.
    pub(super) fn add_pair_public_ext2(&self, d: usize, x: &Au2Ext, c: &[i128]) -> Au2Ext {
        let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == d {
            return x.clone();
        }
        let lead = self.id == a;
        let (kp0, kq0, kp1, kq1) = (self.kp(d), self.kp_q(d), self.kp1(d), self.kp1_q(d));
        let mut y = x.clone();
        for (i, &ci) in c.iter().enumerate() {
            let (cp, cq) = (fp_from_i128(ci), m61_from_i128(ci));
            if lead {
                y.p.v[i] = fp61_add(y.p.v[i], cp);
                y.q.v[i] = m61_add(y.q.v[i], cq);
            }
            y.p.m[i] = fp61_add(y.p.m[i], fp61_mul(kp0, cp));
            y.q.m[i] = m61_add(y.q.m[i], m61_mul(kq0, cq));
            y.p_m1[i] = fp61_add(y.p_m1[i], fp61_mul(kp1, cp));
            y.q_m1[i] = m61_add(y.q_m1[i], m61_mul(kq1, cq));
        }
        y
    }

    /// `x + c` for a public integer `c` known to every custodian, under `Ext2(p61) x Ext2(m61)` MACs.
    pub fn add_const2_ext2(&self, x: &Au2Ext, c: i128) -> Au2Ext {
        let (cp, cq) = (fp_from_i128(c), m61_from_i128(c));
        let p = self.add_const(&x.p, cp);
        let nx = (self.id + 1) % 3;
        let kq0 = m61_mul(self.dk_q[nx], cq);
        let kp1 = fp61_mul(self.dk1[nx], cp);
        let kq1 = m61_mul(self.dk1_q[nx], cq);
        let q = Au {
            v: x.q.v.iter().map(|&v| if self.id == 0 { m61_add(v, cq) } else { v }).collect(),
            m: x.q.m.iter().map(|&m| m61_add(m, kq0)).collect(),
        };
        let p_m1 = x.p_m1.iter().map(|&m| fp61_add(m, kp1)).collect();
        let q_m1 = x.q_m1.iter().map(|&m| m61_add(m, kq1)).collect();
        Au2Ext { p, q, p_m1, q_m1 }
    }

    /// Opening of `x` (`Au2Ext`) in both planes between `d`'s evaluators in one round (`a <-> b` halves remain
    /// `16 B/elem` base-ring values; `d -> a` folds padded `Ext2` MAC shares).
    #[allow(clippy::type_complexity)]
    pub(super) fn open2_ext2(&mut self, d: usize, x: &Au2Ext) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let (zp, mzp0, mzp1, zq, mzq0, mzq1, _) = self.open2_ex_ext2(d, x, &[], &[]);
        (zp, mzp0, mzp1, zq, mzq0, mzq1)
    }

    /// [`Party::open2_ext2`] with extra words riding in the same round.
    #[allow(clippy::type_complexity)]
    pub(super) fn open2_ex_ext2(
        &mut self,
        d: usize,
        x: &Au2Ext,
        extra: &[u64],
        extra_planes: &[(usize, u64)],
    ) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let hc = self.next_hand();
        if me == d {
            let pad = |j: usize| {
                let mut s = Stream::new(&self.pair[j], "om2e/k", hc);
                let kp = s.fps(n);
                (kp, qrand(&mut s, n))
            };
            let ((kap, kaq), (kbp, kbq)) = (pad(a), pad(b));
            let mut kap_s = Stream::new(&self.pair[b], "om2e/kappa", hc);
            let (kpm0, kqm0, kpm1, kqm1) = (kap_s.fps(n), qrand(&mut kap_s, n), kap_s.fps(n), qrand(&mut kap_s, n));
            let mut to_a = vsub(&x.p.v, &kbp);
            to_a.extend(qsub(&x.q.v, &kbq));
            to_a.extend(vsub(&x.p.m, &kpm0));
            to_a.extend(qsub(&x.q.m, &kqm0));
            to_a.extend(vsub(&x.p_m1, &kpm1));
            to_a.extend(qsub(&x.q_m1, &kqm1));
            let mut to_b = vsub(&x.p.v, &kap);
            to_b.extend(qsub(&x.q.v, &kaq));
            if self.fire("rns_equivocate") {
                to_b[0] = fp61_add(to_b[0], 1);
                to_a[2 * n] = fp61_add(to_a[2 * n], self.dk[a]);
                to_a[4 * n] = fp61_add(to_a[4 * n], self.dk1[a]);
            }
            self.net.exchange(vec![(a, enc_u64(&to_a)), (b, enc_u64(&to_b))], &[], Traffic::Online);
            return (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut ks = Stream::new(&self.pair[d], "om2e/k", hc);
        let (kp, kq) = (ks.fps(n), qrand(&mut ks, n));
        let mut mp = x.p.v.clone();
        let mut mq = x.q.v.clone();
        if lead && self.fire("rns_open") {
            mp[0] = fp61_add(mp[0], TAMPER_DELTA);
        }
        if lead && self.fire("rns_open_q") {
            mq[0] = m61_add(mq[0], TAMPER_DELTA);
        }
        let mut send = vadd(&mp, &kp);
        send.extend(qadd(&mq, &kq));
        send.extend_from_slice(extra);
        let r = self.net.exchange(vec![(other, enc_u64(&send))], &[d, other], Traffic::Online);
        let (fd, th) = (wire_value(dec_words(&r[0])), wire_value(dec_words(&r[1])));
        if lead {
            check_layout(&fd, &[(n, P61), (n, M61), (n, P61), (n, M61), (n, P61), (n, M61)], "open2_ext2 hand-over");
        } else {
            check_layout(&fd, &[(n, P61), (n, M61)], "open2_ext2 hand-over");
        }
        assert_eq!(th.len(), 2 * n + extra.len(), "malformed open2_ext2 opening half: length {}", th.len());
        check_layout(&th[..2 * n], &[(n, P61), (n, M61)], "open2_ext2 opening half");
        let ex = th[2 * n..].to_vec();
        check_layout(&ex, extra_planes, "open2_ext2 extra");
        let zp: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mp[i], th[i]), fd[i])).collect();
        let zq: Vec<u64> = (0..n).map(|i| m61_add(m61_add(mq[i], th[n + i]), fd[n + i])).collect();
        let (mzp0, mzq0, mzp1, mzq1) = if lead {
            (
                vadd(&x.p.m, &fd[2 * n..3 * n]),
                qadd(&x.q.m, &fd[3 * n..4 * n]),
                vadd(&x.p_m1, &fd[4 * n..5 * n]),
                qadd(&x.q_m1, &fd[5 * n..6 * n]),
            )
        } else {
            let mut s = Stream::new(&self.pair[d], "om2e/kappa", hc);
            let (kpm0, kqm0, kpm1, kqm1) = (s.fps(n), qrand(&mut s, n), s.fps(n), qrand(&mut s, n));
            (vadd(&x.p.m, &kpm0), qadd(&x.q.m, &kqm0), vadd(&x.p_m1, &kpm1), qadd(&x.q_m1, &kqm1))
        };
        (zp, mzp0, mzp1, zq, mzq0, mzq1, ex)
    }

    /// Wrap-free truncation over `Zm` with `Ext2(p61) x Ext2(m61)` MAC authentication (`>= 121.97`-bit active security).
    pub fn trunc_rns_ext2(&mut self, x: &Au2Ext, vb: u32, s: u32, dealer: Option<usize>) -> Au2Ext {
        self.trunc_rns_ext2_segs(x, &[TruncSeg { len: x.len(), vb, s }], dealer)
    }

    /// [`Party::trunc_rns_segs`] over `ZmExt2`: consecutive segments with their own `(vb, s)` in ONE opening round.
    pub fn trunc_rns_ext2_segs(&mut self, x: &Au2Ext, segs: &[TruncSeg], dealer: Option<usize>) -> Au2Ext {
        let n = x.len();
        let prms = TruncSeg::params(segs, n, "trunc_rns_ext2");
        let (c, d, a, _b) = self.begin(dealer);
        let me = self.id;
        // Fuse both active pairs' mask expansion, x + R, and -Q directly in-place (skipping the non-member pair).
        let mut xhat = x.clone();
        let mut out = Au2Ext::zeros(n);
        for (i, j) in [(0usize, 1usize), (1, 2), (0, 2)] {
            if me != i && me != j {
                continue;
            }
            let k = 3 - i - j;
            let peer = if me == i { j } else { i };
            let (cp0, cq0, cp1, cq1) = if me == i {
                (
                    fp61_add(self.dk[j], self.dk[k]),
                    m61_add(self.dk_q[j], self.dk_q[k]),
                    fp61_add(self.dk1[j], self.dk1[k]),
                    m61_add(self.dk1_q[j], self.dk1_q[k]),
                )
            } else {
                (self.dk[i], self.dk_q[i], self.dk1[i], self.dk1_q[i])
            };
            let is_val_holder = me == i;
            let tamper_r = n > 0 && ((me == i && self.fire("rns_pair_mask")) || (me == j && self.fire("rns_pair_mac")));
            let mut st = Stream::new(&self.pair[peer], "rns/mask", c);
            for (idx, prm) in prms.iter().enumerate() {
                let mut m = pair_mask(st.u128(), prm);
                if idx == 0 && tamper_r {
                    m.r += (TAMPER_DELTA as i128) << prm.shift;
                }
                let (rp, rq) = (fp_from_i128(m.r), m61_from_i128(m.r));
                let (qp, qq) = (fp_from_i128(m.q), m61_from_i128(m.q));
                if is_val_holder {
                    xhat.p.v[idx] = fp61_add(xhat.p.v[idx], rp);
                    xhat.q.v[idx] = m61_add(xhat.q.v[idx], rq);
                    out.p.v[idx] = fp61_sub(out.p.v[idx], qp);
                    out.q.v[idx] = m61_sub(out.q.v[idx], qq);
                }
                xhat.p.m[idx] = fp61_add(xhat.p.m[idx], fp61_mul(cp0, rp));
                xhat.q.m[idx] = m61_add(xhat.q.m[idx], m61_mul(cq0, rq));
                xhat.p_m1[idx] = fp61_add(xhat.p_m1[idx], fp61_mul(cp1, rp));
                xhat.q_m1[idx] = m61_add(xhat.q_m1[idx], m61_mul(cq1, rq));
                out.p.m[idx] = fp61_sub(out.p.m[idx], fp61_mul(cp0, qp));
                out.q.m[idx] = m61_sub(out.q.m[idx], m61_mul(cq0, qq));
                out.p_m1[idx] = fp61_sub(out.p_m1[idx], fp61_mul(cp1, qp));
                out.q_m1[idx] = m61_sub(out.q_m1[idx], m61_mul(cq1, qq));
            }
        }
        let (zp, mzp0, mzp1, zq, mzq0, mzq1) = self.open2_ext2(d, &xhat);
        self.rns_truncated += n as u64;
        self.rns_stat_dist += TruncSeg::stat_dist(segs);
        if me == d {
            return out;
        }
        self.record_p_ext2(d, &zp, &mzp0, &mzp1);
        self.record_q_ext2(d, &zq, &mzq0, &mzq1);
        let pinv = p61_inv_mod_m61();
        let lead = me == a;
        let (kp0, kq0, kp1, kq1) = (self.kp(d), self.kp_q(d), self.kp1(d), self.kp1_q(d));
        for idx in 0..n {
            let ci = output_public(crt_centered(zp[idx], zq[idx], pinv), prms[idx].shift);
            let (cp, cq) = (fp_from_i128(ci), m61_from_i128(ci));
            if lead {
                out.p.v[idx] = fp61_add(out.p.v[idx], cp);
                out.q.v[idx] = m61_add(out.q.v[idx], cq);
            }
            out.p.m[idx] = fp61_add(out.p.m[idx], fp61_mul(kp0, cp));
            out.q.m[idx] = m61_add(out.q.m[idx], m61_mul(kq0, cq));
            out.p_m1[idx] = fp61_add(out.p_m1[idx], fp61_mul(kp1, cp));
            out.q_m1[idx] = m61_add(out.q_m1[idx], m61_mul(kq1, cq));
        }
        out
    }

    fn deal_powers_ext2<F: Fld>(&self, a: usize, b: usize, c: u64, n: usize, kk: usize, bad: bool, off: &mut Vec<u64>) {
        let mut sa = self.ps(a, &format!("pc2e/a/{}", F::TAG), c);
        let mut sb = self.ps(b, &format!("pc2e/b/{}", F::TAG), c);
        let (al_a, al2_a) = (F::rands(&mut sa, n), F::rands(&mut sa, n));
        let (al_b, al2_b) = (F::rands(&mut sb, n), F::rands(&mut sb, n));
        let (al, al2) = (F::vadd(&al_a, &al_b), F::vadd(&al2_a, &al2_b));
        let mut pw = vec![al.clone()];
        let mut pw2 = vec![al2.clone()];
        for j in 1..kk {
            pw.push((0..n).map(|i| F::mul(pw[j - 1][i], al[i])).collect());
            pw2.push((0..n).map(|i| F::mul(pw2[j - 1][i], al2[i])).collect());
        }
        if bad {
            pw[1][0] = F::add(pw[1][0], TAMPER_DELTA);
        }
        for j in 1..kk {
            off.extend(F::vsub(&pw[j], &F::rands(&mut sa, n)));
        }
        for j in 1..kk {
            off.extend(F::vsub(&pw2[j], &F::rands(&mut sa, n)));
        }
        let mut mu = self.ps(a, &format!("pc2e/mac/{}", F::TAG), c);
        let kd0 = F::add(self.dkf::<F>(a), self.dkf::<F>(b));
        let kd1 = F::add(self.dkf1::<F>(a), self.dkf1::<F>(b));
        for v in pw.iter().chain(pw2.iter()) {
            let u0 = F::rands(&mut mu, n);
            off.extend(v.iter().zip(&u0).map(|(&x, &u)| F::sub(F::mul(kd0, x), u)));
            let u1 = F::rands(&mut mu, n);
            off.extend(v.iter().zip(&u1).map(|(&x, &u)| F::sub(F::mul(kd1, x), u)));
        }
    }

    fn recv_powers_ext2<F: Fld>(&self, d: usize, c: u64, n: usize, kk: usize, msg: &[u64], pos: &mut usize) -> PowersExt2 {
        let lead = self.id == (d + 1) % 3;
        let mut s = self.ps(d, &format!("pc2e/{}/{}", if lead { "a" } else { "b" }, F::TAG), c);
        let (al, al2) = (F::rands(&mut s, n), F::rands(&mut s, n));
        let (mut pw, mut pw2) = (vec![al], vec![al2]);
        let take = |pos: &mut usize| {
            let v = msg[*pos..*pos + n].to_vec();
            *pos += n;
            v
        };
        let (bases0, bases1): (Vec<Vec<u64>>, Vec<Vec<u64>>) = if lead {
            for _ in 1..kk {
                pw.push(F::rands(&mut s, n));
            }
            for _ in 1..kk {
                pw2.push(F::rands(&mut s, n));
            }
            let mut mu = self.ps(d, &format!("pc2e/mac/{}", F::TAG), c);
            let mut b0 = Vec::with_capacity(2 * kk);
            let mut b1 = Vec::with_capacity(2 * kk);
            for _ in 0..2 * kk {
                b0.push(F::rands(&mut mu, n));
                b1.push(F::rands(&mut mu, n));
            }
            (b0, b1)
        } else {
            for _ in 1..kk {
                pw.push(take(pos));
            }
            for _ in 1..kk {
                pw2.push(take(pos));
            }
            let mut b0 = Vec::with_capacity(2 * kk);
            let mut b1 = Vec::with_capacity(2 * kk);
            for _ in 0..2 * kk {
                b0.push(take(pos));
                b1.push(take(pos));
            }
            (b0, b1)
        };
        let (kd0, kd1) = (self.dkf::<F>(d), self.dkf1::<F>(d));
        let mac = |base: &[u64], sh: &[u64], kd: u64| -> Vec<u64> { base.iter().zip(sh).map(|(&u, &v)| F::add(u, F::mul(kd, v))).collect() };
        let mpw0 = (0..kk).map(|j| mac(&bases0[j], &pw[j], kd0)).collect();
        let mpw1 = (0..kk).map(|j| mac(&bases1[j], &pw[j], kd1)).collect();
        let mpw2_0 = (0..kk).map(|j| mac(&bases0[kk + j], &pw2[j], kd0)).collect();
        let mpw2_1 = (0..kk).map(|j| mac(&bases1[kk + j], &pw2[j], kd1)).collect();
        PowersExt2 { pw, pw2, mpw0, mpw1, mpw2_0, mpw2_1 }
    }

    #[allow(clippy::type_complexity)]
    fn poly_plane_ext2<F: Fld>(
        &self,
        d: usize,
        coef: &[u64],
        e: &[u64],
        rho: &[u64],
        t: u64,
        pw: &PowersExt2,
    ) -> (Vec<u64>, Vec<u64>, Vec<u64>, Vec<u64>) {
        let n = e.len();
        let kk = coef.len() - 1;
        let stride = kk + 1;
        let (k0, k1) = (self.kpf::<F>(d), self.kpf1::<F>(d));
        let pm = |i: usize, idx: usize, k: u64, m: &[Vec<u64>]| -> u64 { if i == 0 { k } else { m[i - 1][idx] } };
        let mut bin_f = vec![0u64; stride * stride];
        let mut c_bin = vec![0u64; stride * stride];
        for (j, &cj) in coef.iter().enumerate() {
            for i in 0..=j {
                let bf = F::from_i128(binom(j, i) as i128);
                bin_f[j * stride + i] = bf;
                c_bin[j * stride + i] = F::mul(cj, bf);
            }
        }
        let mut t_pows = vec![1u64; stride];
        for j in 1..=kk {
            t_pows[j] = F::mul(t_pows[j - 1], t);
        }
        let mut ep = vec![1u64; stride];
        let mut rp = vec![1u64; stride];
        let (mut zm0, mut zm1) = (Vec::with_capacity(n), Vec::with_capacity(n));
        let (mut sac0, mut sac1) = (Vec::with_capacity(n * (kk - 1)), Vec::with_capacity(n * (kk - 1)));
        for idx in 0..n {
            let ei = e[idx];
            let ri = rho[idx];
            for j in 1..=kk {
                ep[j] = F::mul(ep[j - 1], ei);
                rp[j] = F::mul(rp[j - 1], ri);
            }
            let (mut a0, mut a1) = (0u64, 0u64);
            for i in 0..=kk {
                let mut wi = 0u64;
                for j in i..=kk {
                    wi = F::add(wi, F::mul(c_bin[j * stride + i], ep[j - i]));
                }
                a0 = F::add(a0, F::mul(wi, pm(i, idx, k0, &pw.mpw0)));
                a1 = F::add(a1, F::mul(wi, pm(i, idx, k1, &pw.mpw1)));
            }
            zm0.push(a0);
            zm1.push(a1);
            for j in 2..=kk {
                let tj = t_pows[j];
                let mut m0 = F::mul(tj, pw.mpw0[j - 1][idx]);
                let mut m1 = F::mul(tj, pw.mpw1[j - 1][idx]);
                let row = &bin_f[j * stride..j * stride + j + 1];
                for i in 0..=j {
                    let w = F::mul(row[i], rp[j - i]);
                    m0 = F::sub(m0, F::mul(w, pm(i, idx, k0, &pw.mpw2_0)));
                    m1 = F::sub(m1, F::mul(w, pm(i, idx, k1, &pw.mpw2_1)));
                }
                sac0.push(m0);
                sac1.push(m1);
            }
        }
        (zm0, zm1, sac0, sac1)
    }

    /// `prod_r (x - r) = 0` in both planes over `Au2Ext` (`Ext2(p61) x Ext2(m61)` MACs).
    pub fn poly_check2_ext2(&mut self, x: &Au2Ext, roots: &[i64], dealer: usize, tclass: &str, test: bool) {
        let n = x.len();
        if self.dealer_free {
            assert!(roots.len() >= 2, "poly_check2_ext2: degree {}", roots.len());
            let mut fs: Vec<ring::AwExt2> = roots
                .iter()
                .map(|&r| (&self.add_const2_ext2(x, -(r as i128))).into())
                .collect();
            while fs.len() > 1 {
                let pairs = fs.len() / 2;
                let (mut l, mut r) = (ring::AwExt2::default(), ring::AwExt2::default());
                for k in 0..pairs {
                    l.extend(&fs[2 * k]);
                    r.extend(&fs[2 * k + 1]);
                }
                let ident: Vec<u32> = (0..(pairs * n) as u32).collect();
                let prod = self.mul_map_a::<ring::ZmExt2>(&l, &r, &ident);
                let rest = if fs.len() % 2 == 1 { fs.pop() } else { None };
                fs = (0..pairs).map(|k| prod.range(k * n..(k + 1) * n)).collect();
                if let Some(f) = rest {
                    fs.push(f);
                }
            }
            if test {
                self.zero_test2_ext2(&fs[0].to_au2_ext());
            }
            return;
        }
        let cp = root_poly_fld::<FP>(roots);
        let cq = root_poly_fld::<FQ>(roots);
        let kk = roots.len();
        assert!(kk >= 2);
        let (c, d, a, b) = self.begin(Some(dealer));
        let me = self.id;
        if me == d {
            let bad = self.fire(tclass);
            let mut off = Vec::with_capacity(2 * (6 * kk - 2) * n);
            self.deal_powers_ext2::<FP>(a, b, c, n, kk, bad, &mut off);
            self.deal_powers_ext2::<FQ>(a, b, c, n, kk, false, &mut off);
            self.dealt_elements.fetch_add((4 * kk * n) as u64, std::sync::atomic::Ordering::Relaxed);
            self.net.exchange(vec![(b, enc_u64(&off))], &[], Traffic::Offline);
            self.open2_ex_ext2(d, x, &[], &[]);
            return;
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let msg = if lead { Vec::new() } else { wire_value(dec_words(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap())) };
        if !lead {
            let per = (6 * kk - 2) * n;
            check_layout(&msg, &[(per, P61), (per, M61)], "power tuples ext2");
        }
        let mut pos = 0;
        let pp = self.recv_powers_ext2::<FP>(d, c, n, kk, &msg, &mut pos);
        let pq = self.recv_powers_ext2::<FQ>(d, c, n, kk, &msg, &mut pos);
        assert_eq!(pos, msg.len());
        let mut coin = Stream::new(&self.pair[other], "pc2e/coin", c);
        let (tp, tq) = (FP::rand(&mut coin), FQ::rand(&mut coin));
        let xma = Au2Ext {
            p: Au { v: FP::vsub(&x.p.v, &pp.pw[0]), m: FP::vsub(&x.p.m, &pp.mpw0[0]) },
            q: Au { v: FQ::vsub(&x.q.v, &pq.pw[0]), m: FQ::vsub(&x.q.m, &pq.mpw0[0]) },
            p_m1: FP::vsub(&x.p_m1, &pp.mpw1[0]),
            q_m1: FQ::vsub(&x.q_m1, &pq.mpw1[0]),
        };
        let rho_p: Vec<u64> = (0..n).map(|i| FP::sub(FP::mul(tp, pp.pw[0][i]), pp.pw2[0][i])).collect();
        let rho_q: Vec<u64> = (0..n).map(|i| FQ::sub(FQ::mul(tq, pq.pw[0][i]), pq.pw2[0][i])).collect();
        let mut extra = rho_p.clone();
        extra.extend_from_slice(&rho_q);
        let (ep, mep0, mep1, eq, meq0, meq1, ex) = self.open2_ex_ext2(d, &xma, &extra, &[(n, P61), (n, M61)]);
        self.record_p_ext2(d, &ep, &mep0, &mep1);
        self.record_q_ext2(d, &eq, &meq0, &meq1);
        let rho_p = FP::vadd(&rho_p, &ex[..n]);
        let rho_q = FQ::vadd(&rho_q, &ex[n..]);
        let (zp0, zp1, sp0, sp1) = self.poly_plane_ext2::<FP>(d, &cp, &ep, &rho_p, tp, &pp);
        let (zq0, zq1, sq0, sq1) = self.poly_plane_ext2::<FQ>(d, &cq, &eq, &rho_q, tq, &pq);
        if self.checks.sacrifice {
            self.record_test_f_ext2::<FP>(d, &sp0, &sp1);
            self.record_test_f_ext2::<FQ>(d, &sq0, &sq1);
            self.sacrificed += (sp0.len() + sq0.len()) as u64;
        }
        if test {
            self.record_test_f_ext2::<FP>(d, &zp0, &zp1);
            self.record_test_f_ext2::<FQ>(d, &zq0, &zq1);
        }
    }

    /// `w in [0, 2^k)` with slack over `Au2Ext` (`Ext2(p61) x Ext2(m61)` MACs).
    pub fn range_check_rns_ext2(&mut self, w: &Au2Ext, k: u32) {
        assert!((3..=56).contains(&k), "range_check_rns_ext2: k = {k}");
        let d1 = (self.call % 3) as usize;
        let w1 = self.add_const2_ext2(w, 1i128 << k);
        let y = self.trunc_rns_ext2(&w1, (k + 2).min(58), k, Some(d1));
        self.poly_check2_ext2(&y, &[0, 1, 2, 3], (d1 + 2) % 3, "range_tuple2", true);
        self.range_checked += w.len() as u64;
    }
}

#[cfg(test)]
mod tests {
    use dark_nonlin::rns_trunc::PairMask;
    use super::*;
    use dark_nonlin::rns_trunc::{m61_add, M61};
    use std::panic::{catch_unwind, AssertUnwindSafe};

    #[derive(Clone, Copy, Default)]
    struct Cfg {
        tamper: Option<(&'static str, usize)>,
        weaken_mac: bool,
        no_echo: bool,
    }

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("rns-gate/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Outcome {
        Abort,
        /// Both evaluators opened this output integer.
        Out(i128),
        /// No abort, but the evaluators opened different outputs.
        Disagree,
    }

    impl Outcome {
        fn out(self) -> i128 {
            match self {
                Outcome::Out(y) => y,
                o => panic!("expected an output, got {o:?}"),
            }
        }
    }

    /// One trunc_rns call per input under dealer 0 (input held as a pair value of custodians 1 and 2), then an opening
    /// of the output to custodians 0 and 1 (MAC-checked in both planes, so a wrong output MAC aborts too) and a flush.
    fn run(tag: &str, cfg: Cfg, xs: &[i128], vb: u32, s: u32) -> Vec<Outcome> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("rns-gate-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let xs = xs.to_vec();
                let tag = tag.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    p.checks.mac = !cfg.weaken_mac;
                    p.no_open_echo = cfg.no_echo;
                    if let Some((class, who)) = cfg.tamper {
                        if who == id {
                            p.tamper = Some(class.into());
                        }
                    }
                    xs.iter()
                        .map(|&x| {
                            p.tamper_fired = false;
                            catch_unwind(AssertUnwindSafe(|| {
                                let xa = p.pair_value(1, 2, &[x]);
                                let y = p.trunc_rns(&xa, vb, s, Some(0));
                                // Open `y` to custodians 0 and 1 (dealer 2), MAC-checked in both planes.
                                let (zp, mzp, zq, mzq) = p.open2(2, &y);
                                if p.id != 2 {
                                    p.record(2, &zp, &mzp);
                                    p.record_q(2, &zq, &mzq);
                                }
                                p.flush();
                                if p.id != 2 { Some((zp[0], zq[0])) } else { None }
                            }))
                            .ok()
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let per: Vec<Vec<Option<Option<(u64, u64)>>>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        let pinv = p61_inv_mod_m61();
        (0..xs.len())
            .map(|k| match (per[0][k], per[1][k], per[2][k]) {
                (Some(Some(o0)), Some(Some(o1)), Some(None)) if o0 == o1 => Outcome::Out(crt_centered(o0.0, o0.1, pinv)),
                (Some(Some(_)), Some(Some(_)), Some(None)) => Outcome::Disagree,
                _ => Outcome::Abort,
            })
            .collect()
    }

    /// The masks the three pairs expand for call `c` (each custodian's first call is `trunc_rns`, then `open2` takes
    /// no call index, so input `k` runs at call `k`).
    fn masks(tag: &str, c: u64, vb: u32, s: u32) -> [PairMask; 3] {
        let prm = RnsTruncParams::deployed(vb, s);
        [(0, 1), (1, 2), (0, 2)].map(|(i, j)| pair_mask(Stream::new(&seed(tag, i, j), "rns/mask", c).u128(), &prm))
    }

    /// A segmented truncation over `ZmExt2` with three different `(vb, s)` segments takes ONE online round, and every
    /// output is exactly `floor((x + R + 2^(s-1)) / 2^s) - sum q` for its own segment's parameters and the masks the
    /// pairs expand element by element from the shared call stream.
    #[test]
    fn segmented_trunc_ext2_is_one_round_and_exact_per_segment() {
        let segs = [TruncSeg { len: 5, vb: 42, s: 20 }, TruncSeg { len: 3, vb: 47, s: 18 }, TruncSeg { len: 4, vb: 34, s: 12 }];
        let mut xs = Vec::new();
        let mut st = Stream::new(&[5u8; 32], "rns/segs-test", 0);
        for g in &segs {
            for _ in 0..g.len {
                xs.push((st.u128() % (1u128 << g.vb)) as i128 - (1i128 << (g.vb - 1)));
            }
        }
        let (meshes, _clients) = Mesh::local_three().unwrap();
        let hs: Vec<_> = meshes
            .into_iter()
            .map(|mesh| {
                let xs = xs.clone();
                std::thread::spawn(move || {
                    let id = mesh.id;
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed("segs", id, j) });
                    let mut p = Party::new(mesh, pair, seed("segs", id, id + 10));
                    let xa = p.pair_value_ext2(1, 2, &xs);
                    let r0: u64 = p.net.stats.values().map(|s| s.rounds).sum();
                    let y = p.trunc_rns_ext2_segs(&xa, &segs, Some(0));
                    let rounds = p.net.stats.values().map(|s| s.rounds).sum::<u64>() - r0;
                    let (zp, mzp0, mzp1, zq, mzq0, mzq1) = p.open2_ext2(2, &y);
                    if p.id != 2 {
                        p.record_p_ext2(2, &zp, &mzp0, &mzp1);
                        p.record_q_ext2(2, &zq, &mzq0, &mzq1);
                    }
                    p.flush();
                    (rounds, zp, zq)
                })
            })
            .collect();
        let per: Vec<(u64, Vec<u64>, Vec<u64>)> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        assert!(per.iter().all(|r| r.0 <= 1), "segmented trunc took {:?} rounds", per.iter().map(|r| r.0).collect::<Vec<_>>());
        let pinv = p61_inv_mod_m61();
        let mut streams = [(0usize, 1usize), (1, 2), (0, 2)].map(|(i, j)| Stream::new(&seed("segs", i, j), "rns/mask", 0));
        let mut k = 0;
        for g in &segs {
            let prm = RnsTruncParams::deployed(g.vb, g.s);
            for _ in 0..g.len {
                let ms = [0, 1, 2].map(|t| pair_mask(streams[t].u128(), &prm));
                let y = crt_centered(per[0].1[k], per[0].2[k], pinv);
                assert_eq!(y, crt_centered(per[1].1[k], per[1].2[k], pinv));
                assert_eq!(y, dark_nonlin::rns_trunc::trunc_reference(xs[k], &ms, &prm), "segment {g:?}, element {k}");
                assert!(((y << g.s) - xs[k]).abs() < 1 << (g.s + 1));
                k += 1;
            }
        }
    }

    const XS: [i128; 8] = [0, 1, -1, 1_234_567, -7_654_321, (1 << 40) - 1, -(1 << 40) + 1, 1 << 7];

    /// Honest runs: the output is exactly `floor((x + R + 2^(s-1)) / 2^s)` for the masks the pairs expanded, the same
    /// integer in both planes (the CRT lift of the opened output is that integer), and within two units of `x / 2^s`.
    #[test]
    fn honest_output_is_exact_in_both_planes() {
        let (vb, s) = (40, 8);
        let ys = run("honest", Cfg::default(), &XS, vb, s);
        for (k, (&x, y)) in XS.iter().zip(&ys).enumerate() {
            let y = y.out();
            let ms = masks("honest", k as u64, vb, s);
            let r: i128 = ms.iter().map(|m| m.r - (m.q << s)).sum();
            assert_eq!(y, (x + r + (1 << (s - 1))) >> s, "x = {x}");
            assert!(((y << s) - x).abs() < 1 << (s + 1));
            assert_eq!(y, dark_nonlin::rns_trunc::trunc_reference(x, &ms, &RnsTruncParams::deployed(vb, s)));
        }
    }

    /// Each deviation: the real checker aborts; the weakened checker (`--weaken mac`) accepts it, and the output
    /// moves out of the honest two-unit band where the deviation changes a value.
    #[test]
    fn rejects_deviations_that_the_weakened_checker_accepts() {
        let (vb, s) = (40, 8);
        let xs = [1_234_567i128, -7_654_321];
        let weak = Cfg { weaken_mac: true, ..Default::default() };
        // (class, deviating custodian, does the deviation change a value)
        for (class, who, moves) in [
            // A pair member uses a different mask as the pair's value holder: pair {0, 1} by 0, pair {1, 2} by 1.
            ("rns_pair_mask", 0usize, true),
            ("rns_pair_mask", 1, true),
            // ... or as its MAC-term holder (pair {0, 1} by 1, pair {1, 2} by 2): MAC only.
            ("rns_pair_mac", 1, false),
            ("rns_pair_mac", 2, false),
            // A lying sender in either plane.
            ("rns_open", 1, true),
            ("rns_open_q", 1, true),
        ] {
            let tag = format!("dev-{class}-{who}");
            let real = run(&tag, Cfg { tamper: Some((class, who)), ..Default::default() }, &xs, vb, s);
            assert!(real.iter().all(|&o| o == Outcome::Abort), "{class} by {who}: the real checker did not abort: {real:?}");
            let w = run(&tag, Cfg { tamper: Some((class, who)), ..weak }, &xs, vb, s);
            let outside = |o: &Outcome, x: i128| ((o.out() << s) - x).abs() >= 1 << (s + 1);
            assert!(w.iter().all(|o| matches!(o, Outcome::Out(_))), "{class} by {who}: the weakened checker did not accept: {w:?}");
            // The harness re-arms the deviation for every input, so it fires on each.
            for (o, &x) in w.iter().zip(&xs) {
                assert_eq!(outside(o, x), moves, "{class} by {who}: {w:?}");
            }
        }
    }

    /// The dealer sends `b` a share one higher in plane `p` and cancels the MAC residuals with `Delta_a`, which it
    /// knows. Real checker: the opened values in the stream differ, abort. Without them in the stream
    /// (`no_open_echo`) the opening's own check passes and the evaluators lift different integers; the output's next
    /// MAC-checked opening still aborts, because their public parts differ. With the MAC check off: accepted (only
    /// the lead evaluator's public part enters the value, so the opened output looks honest).
    #[test]
    fn rejects_dealer_equivocation_on_the_opened_values() {
        let (vb, s) = (40, 8);
        let xs = [1_234_567i128];
        let t = Some(("rns_equivocate", 0usize));
        assert_eq!(run("eq-real", Cfg { tamper: t, ..Default::default() }, &xs, vb, s), vec![Outcome::Abort]);
        assert_eq!(run("eq-noecho", Cfg { tamper: t, no_echo: true, ..Default::default() }, &xs, vb, s), vec![Outcome::Abort]);
        assert!(matches!(run("eq-weak", Cfg { tamper: t, weaken_mac: true, ..Default::default() }, &xs, vb, s)[..], [Outcome::Out(_)]));
    }

    /// One `range_check_rns(w, k)` per input, `w` held as a pair value of custodians 1 and 2 with plane `p` from the
    /// first integer and plane `q` from the second (equal for a consistent value), then a flush. Per input: accepted?
    fn run_range(tag: &str, cfg: Cfg, ws: &[(i128, i128)], k: u32) -> Vec<bool> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("rns-gate-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let ws = ws.to_vec();
                let tag = tag.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    p.checks.sacrifice = !cfg.weaken_mac;
                    if let Some((class, who)) = cfg.tamper {
                        if who == id {
                            p.tamper = Some(class.into());
                        }
                    }
                    ws.iter()
                        .map(|&(wp, wq)| {
                            p.tamper_fired = false;
                            catch_unwind(AssertUnwindSafe(|| {
                                let w = Au2 { p: p.pair_value(1, 2, &[wp]).p, q: p.pair_value(1, 2, &[wq]).q };
                                p.range_check_rns(&w, k);
                                p.flush();
                            }))
                            .is_ok()
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let per: Vec<Vec<bool>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        (0..ws.len()).map(|i| per.iter().all(|v| v[i])).collect()
    }

    /// Honest values in `[0, 2^k)` pass for every mask; values outside the proven interval `[-3 2^k + 3, 4 2^k)`, a
    /// huge value, and values whose two planes disagree (a CRT mix of two small integers) are rejected every time.
    #[test]
    fn range_check_rns_accepts_range_and_rejects_outside_and_mixed_planes() {
        let k = 20u32;
        let kk = 1i128 << k;
        let honest: Vec<(i128, i128)> = [0, 1, kk / 2, kk - 1, 777_777].iter().map(|&w| (w, w)).collect();
        let acc = run_range("range-honest", Cfg::default(), &[honest.clone(), honest.clone(), honest].concat(), k);
        assert!(acc.iter().all(|&a| a), "an honest in-range value was rejected: {acc:?}");
        let bad = [
            (4 * kk, 4 * kk),
            (4 * kk + 12_345, 4 * kk + 12_345),
            (-3 * kk, -3 * kk),
            (-3 * kk - 999, -3 * kk - 999),
            (1i128 << 100, 1i128 << 100),
            (-(1i128 << 90), -(1i128 << 90)),
            // Planes disagree by 255 (the CRT mix is 128 p61 + 5 ~ 2^68) and by 1.
            (5, 5 + 255),
            (0, 1),
            (kk - 1, kk),
        ];
        for rep in 0..3 {
            let acc = run_range(&format!("range-bad-{rep}"), Cfg::default(), &bad, k);
            assert!(acc.iter().all(|&a| !a), "an out-of-interval or mixed value was accepted: {acc:?}");
        }
    }

    /// The tuple dealer deals `alpha^2 + delta` (consistent MAC): rejected on an in-range value.
    #[test]
    fn range_check_rns_rejects_a_bad_power_tuple() {
        let k = 20u32;
        // `range_check_rns` with `d1 = call mod 3 = 0` (the first call), tuple dealer `d1 + 2 = 2`.
        let acc = run_range("range-tuple", Cfg { tamper: Some(("range_tuple2", 2)), ..Default::default() }, &[(1234, 1234)], k);
        assert_eq!(acc, vec![false]);
    }

    /// `mul_map2` then `trunc_rns`, one element pair per input, inputs as pair values of custodians 1 and 2; the output
    /// opened (MAC-checked in both planes). Per input: the opened integer or an abort.
    fn run_mul(tag: &str, cfg: Cfg, xy: &[(i128, i128)], s: u32) -> Vec<Outcome> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("rns-gate-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let xy = xy.to_vec();
                let tag = tag.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    p.checks.sacrifice = !cfg.weaken_mac;
                    if let Some((class, who)) = cfg.tamper {
                        if who == id {
                            p.tamper = Some(class.into());
                        }
                    }
                    xy.iter()
                        .map(|&(x, y)| {
                            p.tamper_fired = false;
                            catch_unwind(AssertUnwindSafe(|| {
                                let xa = p.pair_value(1, 2, &[x]);
                                let ya = p.pair_value(1, 2, &[y]);
                                let z = p.mul_map2(&xa, &ya, &[0]);
                                let t = if s > 0 { p.trunc_rns(&z, 58, s, None) } else { z };
                                let (zp, mzp, zq, mzq) = p.open2(2, &t);
                                if p.id != 2 {
                                    p.record(2, &zp, &mzp);
                                    p.record_q(2, &zq, &mzq);
                                }
                                p.flush();
                                if p.id != 2 { Some((zp[0], zq[0])) } else { None }
                            }))
                            .ok()
                        })
                        .collect::<Vec<_>>()
                })
            })
            .collect();
        let per: Vec<Vec<Option<Option<(u64, u64)>>>> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        drop(client.join().unwrap());
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        let pinv = p61_inv_mod_m61();
        (0..xy.len())
            .map(|k| match (per[0][k], per[1][k], per[2][k]) {
                (Some(Some(o0)), Some(Some(o1)), Some(None)) if o0 == o1 => Outcome::Out(crt_centered(o0.0, o0.1, pinv)),
                (Some(Some(_)), Some(Some(_)), Some(None)) => Outcome::Disagree,
                _ => Outcome::Abort,
            })
            .collect()
    }

    /// The two-plane product is the integer product in both planes (beyond `p61`, so a single plane could not hold
    /// it), and a product then a truncation is within two units of `x y / 2^s`.
    #[test]
    fn mul_map2_is_the_integer_product_in_both_planes() {
        let xy = [(3i128, 5i128), (-7, 11), (1 << 40, (1 << 40) + 3), (-(1 << 45) + 1, (1 << 44) - 5), (0, 123)];
        let out = run_mul("mul-exact", Cfg::default(), &xy, 0);
        for (&(x, y), o) in xy.iter().zip(&out) {
            assert_eq!(o.out(), x * y, "x {x} y {y}");
        }
        let out = run_mul("mul-trunc", Cfg::default(), &xy, 30);
        for (&(x, y), o) in xy.iter().zip(&out) {
            assert!(((o.out() << 30) - x * y).abs() < 1 << 31, "x {x} y {y}: {o:?}");
        }
    }

    /// The dealer's `gamma + delta` (consistent MAC) is rejected by the sacrifice; with the sacrifice off it is accepted
    /// and the product is off by `delta`. A wrong share of `e` is rejected by the MAC check.
    #[test]
    fn mul_map2_rejects_a_bad_triple_and_a_wrong_opening_share() {
        let xy = [(1_000_003i128, 999_983i128)];
        // The product is the first call, dealer `0`.
        let real = run_mul("mul-tri", Cfg { tamper: Some(("mul2_triple", 0)), ..Default::default() }, &xy, 0);
        assert_eq!(real, vec![Outcome::Abort]);
        let weak = run_mul("mul-tri", Cfg { tamper: Some(("mul2_triple", 0)), weaken_mac: true, ..Default::default() }, &xy, 0);
        // gamma moved in plane p only: the two planes no longer name x y.
        assert!(matches!(weak[0], Outcome::Out(z) if z != xy[0].0 * xy[0].1), "{weak:?}");
        let open = run_mul("mul-open", Cfg { tamper: Some(("mul2_open", 1)), ..Default::default() }, &xy, 0);
        assert_eq!(open, vec![Outcome::Abort]);
    }

    /// Bytes per element of a product followed by a truncation, the unit most of the block is made of: `mul` + `trunc_v`
    /// (today) against `mul_map2` + `trunc_rns`, same custodians, 1000 elements.
    #[test]
    fn product_then_truncation_cost_per_element() {
        const NE: usize = 1000;
        let dir = std::env::temp_dir().join(format!("rns-gate-{}-cost-mul", std::process::id()));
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
                    let xs: Vec<i128> = (0..NE).map(|i| i as i128 * 977 - 400_000).collect();
                    let x1: Vec<u64> = xs.iter().map(|&v| if id == 0 { fp_from_i128(v) } else { 0 }).collect();
                    let xa = p.auth3(&x1);
                    let x2 = p.pair_value(1, 2, &xs);
                    let mut out = Vec::new();
                    for new in [false, true] {
                        let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        if new {
                            let z = p.mul_map2(&x2, &x2, &(0..NE as u32).collect::<Vec<_>>());
                            p.trunc_rns(&z, 40, 10, None);
                        } else {
                            let z = p.mul(&xa, &xa);
                            p.trunc_v(&z, 40, 10, true, None);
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
        for (k, what) in ["mul + trunc_v (Fp61, bit-dealt)", "mul_map2 + trunc_rns (two planes)"].iter().enumerate() {
            let bytes: u64 = per.iter().map(|v| v[k].0).sum();
            let rounds = per.iter().map(|v| v[k].1).max().unwrap();
            eprintln!("cost {what}: {:.1} bytes per element (three custodians), {rounds} online rounds (max custodian, incl. flush)", bytes as f64 / NE as f64);
        }
        let b: Vec<u64> = (0..2).map(|k| per.iter().map(|v| v[k].0).sum()).collect();
        assert!(b[1] * 10 < b[0], "two-plane product + truncation is not 10x cheaper: {b:?}");
    }

    /// Bytes and rounds per element for 1000 elements: trunc_rns against trunc_v (bit-dealt, with and without its
    /// range check), the same three custodians and inputs. Prints the numbers; asserts the opening's exact count.
    #[test]
    fn rns_cost_per_element() {
        const NE: usize = 1000;
        let dir = std::env::temp_dir().join(format!("rns-gate-{}-cost", std::process::id()));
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
                    let xs: Vec<i128> = (0..NE).map(|i| i as i128 * 977 - 400_000).collect();
                    let x1: Vec<u64> = xs.iter().map(|&v| if id == 0 { fp_from_i128(v) } else { 0 }).collect();
                    let xa = p.auth3(&x1);
                    let x2 = p.pair_value(1, 2, &xs);
                    let mut out = Vec::new();
                    for what in ["trunc_rns", "trunc_v", "trunc_v_no_range"] {
                        let (b0, r0) = (p.net.peer_bytes().iter().map(|x| x.0).sum::<u64>(), p.net.stats.values().map(|s| s.rounds).sum::<u64>());
                        match what {
                            "trunc_rns" => {
                                p.trunc_rns(&x2, 24, 10, Some(0));
                            }
                            "trunc_v" => {
                                p.trunc_v(&xa, 24, 10, true, Some(0));
                            }
                            _ => {
                                p.checks.range = false;
                                p.trunc_v(&xa, 24, 10, true, Some(0));
                                p.checks.range = true;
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
        for (k, what) in ["trunc_rns", "trunc_v", "trunc_v_no_range"].iter().enumerate() {
            let bytes: u64 = per.iter().map(|v| v[k].0).sum();
            let rounds = per.iter().map(|v| v[k].1).max().unwrap();
            eprintln!("cost {what}: {:.1} bytes per element (three custodians), {rounds} online rounds (max custodian, incl. flush)", bytes as f64 / NE as f64);
            rows.push((bytes, rounds));
        }
        // The opening: d sends 4 words to a (value and MAC share, both planes) and 2 to b, a and b 2 each to the
        // other: 10 words = 80 bytes per element, plus the flush digests (two 32-byte digests per pair per flush).
        let flush = rows[0].0 - 80 * NE as u64;
        assert!(flush <= 6 * 32 * 2, "trunc_rns bytes beyond the opening: {flush}");
        assert!(rows[0].1 <= 2, "trunc_rns rounds: {}", rows[0].1);
    }

    #[test]
    fn plane_q_key_parts_are_shared_by_exactly_the_two_holders() {
        let pair_of = |id: usize| -> [[u8; 32]; 3] { std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed("keys", id, j) }) };
        for i in 0..3 {
            let holders: Vec<u64> = (0..3).filter(|&id| id != i).map(|id| plane_q_key_part(&pair_of(id), id, i)).collect();
            assert_eq!(holders[0], holders[1]);
            assert!(holders[0] < M61 && holders[0] != 0);
        }
        let _ = m61_add(0, 0);
    }
}
