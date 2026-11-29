//! Three-custodian primitives over authenticated additive `Fp61` shares, run SPMD by each custodian process.
//!
//! Threat model: at most one corrupt custodian, actively malicious, security with abort. One custodian per call
//! acts as dealer `d` for the other two (`a = d + 1`, `b = d + 2`). Correlations come from pairwise seeds
//! (`d`-`a`, `d`-`b`) and the dealer's private seed; the dealer sends only the corrections the receivers cannot
//! expand themselves (offline traffic). Openings happen between `a` and `b` only, never towards `d`. Outputs of
//! every two-party primitive are shares held by `a` and `b` (`d` holds `0`, value and MAC).
//!
//! ## Authentication
//! A wire carries value shares `v_p` and MAC shares `m_p` with `sum_p m_p = Delta sum_p v_p`. The key
//! `Delta = Delta_0 + Delta_1 + Delta_2` is replicated: `Delta_i` is drawn from the pair seed of `i + 1` and
//! `i + 2`, so custodian `p` knows every `Delta_i` except `Delta_p`, and no custodian knows `Delta`.
//! - Linear maps act on `v` and `m` alike; a public constant `c` is added by custodian `0` to `v` and by every
//!   custodian `p` as `c Delta_{p+1}` to `m` ([`Party::add_const`]).
//! - Dealt correlations `alpha` get MACs without the dealer knowing `Delta`: the dealer, who knows `alpha`,
//!   `Delta_a` and `Delta_b`, shares `(Delta_a + Delta_b) alpha`; `a` and `b`, who know `Delta_d`, add
//!   `Delta_d alpha_a`, `Delta_d alpha_b`.
//! - An opening of `w` between `a` and `b` is checked with the pair key split `k_a = Delta_d + Delta_b`,
//!   `k_b = Delta_a`: each side appends `m_w - k w` (`a`) or its negation (`b`) to a per-pair stream. At every
//!   stage boundary ([`Party::stage`]) each pair exchanges `TurboSHAKE128` digests of its streams and aborts on
//!   mismatch (one round per stage). Passing requires the corrupt side to supply `E = eps' - Delta eps` for its
//!   value error `eps != 0`, i.e. to guess `Delta_p`, which it does not know: probability `<= 1 / p61` per
//!   corrupted element (`mac_forgery_le_inv_card` in `lean/Hfhss/AuthenticatedShares.lean`).
//! - Beaver correlations from a corrupt dealer are additionally sacrificed: each product tuple `(alpha, beta,
//!   gamma)` comes with `(alpha', gamma' = alpha' beta)`, the pair opens `rho = t alpha - alpha'` with `t` and the
//!   weights `tau` from the `a`-`b` seed the dealer never sees, and `sum tau (t gamma - gamma' - rho beta)` joins
//!   the digest stream; a bad `gamma` survives with probability `<= 2 / p61`.
//! - Outputs of the nonlinear gates (truncation, spline) are re-authenticated as 2-of-2 shares
//!   ([`Party::auth_open_pair`]); their input opening `z = x + u` is MAC-checked, their ring-side internals are
//!   not (see "Open issues" in `notes/dark-pouw-real-qwen35-e2e.md`).
//!
//! ## Primitives
//! - [`Party::trunc_mod_core`]: shares mod `q` of `V in [0, (q-1)/2)` -> exact integer shares of
//!   `floor((V + half) / 2^s)` up to `-c, c in {0, 1}`, via the dealer pad `u = r_lo + bit (H + 1)` that makes
//!   the opening `z = V + u` uniform and the wrap `z >= H` a public bit (see `dark_nonlin::convert`), then a
//!   statistically masked (`2^-40`) re-share from `Z_{2^m}` to `Fp61`.
//! - [`Party::spline`]: the same conversion straight into the ring `Z_{2^R}` of a vector-payload `DPF` spline
//!   ([`dark_nonlin::vec_spline3pc`]), the masked opening of `hat`, local evaluation, and the one-hot check.
//! - [`Party::mul_map`] / [`Party::square`] / [`Party::matmul_pair`] / [`Party::gdn_forward_sub`]: dealer-triple
//!   Beaver products with dealt MACs and sacrifice.

use super::net::*;
use dark_nonlin::aes_ggm::{AesGgm, VdpfKey};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use dark_nonlin::turboshake::turboshake128;
use dark_nonlin::vec_spline3pc::{
    blend_adjacent_leaf_slots, check_open_share, check_tuple_shares, check_z_share, cw_digest, vspline_deal, vspline_eval_share, CheckTupleShare, OneHotBatch,
    SketchShare, VecSplineScratch, VecSplineTable,
};
use dark_pouw::par::par_map;

#[path = "dealerfree.rs"]
mod dealerfree;
#[path = "vgates.rs"]
mod vgates;
#[path = "rerand.rs"]
mod rerand;

pub const STAT_BITS: u32 = 40;

/// Additive error a deviating custodian injects in the malicious-custodian suite.
pub const TAMPER_DELTA: u64 = 1 << 48;

#[inline]
pub fn fp_from_i128(v: i128) -> u64 {
    let r = fp61_reduce128(v.unsigned_abs());
    if v < 0 { fp61_sub(0, r) } else { r }
}

#[inline]
pub fn fp_signed(v: u64) -> i128 {
    if v > P61 / 2 { v as i128 - P61 as i128 } else { v as i128 }
}

#[inline]
fn madd(a: u64, b: u64) -> u64 {
    fp61_add(a, b)
}

fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_add(x, y)).collect()
}

fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| fp61_sub(x, y)).collect()
}

fn is_zero(v: &[u64]) -> bool {
    v.iter().all(|&x| x == 0)
}

/// Authenticated additive share: value share `v` and MAC share `m`, `sum_p m_p = Delta sum_p v_p`.
#[derive(Clone, Debug, Default)]
pub struct Au {
    pub v: Vec<u64>,
    pub m: Vec<u64>,
}

impl Au {
    pub fn zeros(n: usize) -> Self {
        Self { v: vec![0; n], m: vec![0; n] }
    }
    pub fn len(&self) -> usize {
        self.v.len()
    }
    /// The same linear map on value and MAC shares.
    pub fn lin(&self, f: impl Fn(&[u64]) -> Vec<u64>) -> Self {
        Self { v: f(&self.v), m: f(&self.m) }
    }
    pub fn range(&self, r: std::ops::Range<usize>) -> Self {
        Self { v: self.v[r.clone()].to_vec(), m: self.m[r].to_vec() }
    }
    pub fn gather(&self, idx: &[usize]) -> Self {
        Self { v: idx.iter().map(|&i| self.v[i]).collect(), m: idx.iter().map(|&i| self.m[i]).collect() }
    }
    pub fn add(&self, o: &Au) -> Self {
        Self { v: vadd(&self.v, &o.v), m: vadd(&self.m, &o.m) }
    }
    pub fn extend(&mut self, o: &Au) {
        self.v.extend_from_slice(&o.v);
        self.m.extend_from_slice(&o.m);
    }
    pub fn is_zero(&self) -> bool {
        is_zero(&self.v) && is_zero(&self.m)
    }
}

/// Spline call description: tables sharing one ring layout, input scale and per-element table index.
pub struct SplineSpec<'a> {
    pub tables: &'a [VecSplineTable],
    pub tab_of: Option<&'a [u16]>,
    /// The input is `v / 2^in_frac`; the table tick must be `2^-tick_frac` with `tick_frac <= in_frac`.
    pub in_frac: u32,
    /// `|v| < 2^val_bits`.
    pub val_bits: u32,
}

/// Which checks run. Clearing a flag gives the weakened checker the malicious-custodian suite compares against.
#[derive(Clone, Copy, Debug)]
pub struct Checks {
    pub mac: bool,
    pub sacrifice: bool,
    /// Second-dealer comparison of every verified gate ([`vgates`]).
    pub dual: bool,
    /// Range check of every verified truncation's output (and hence its input precondition).
    pub range: bool,
}

pub struct Party {
    pub id: usize,
    pub net: Mesh,
    pair: [[u8; 32]; 3],
    own: [u8; 32],
    call: u64,
    /// `Delta_i` for `i != id` (entry `id` is unused and zero).
    dk: [u64; 3],
    /// Per-peer MAC-check stream for the pair `{id, j}`.
    sig: [Vec<u64>; 3],
    flushes: u64,
    pub checks: Checks,
    pub ggm: AesGgm,
    pub one_hot_gates: u64,
    pub spline_gates: u64,
    pub mac_checked: u64,
    pub sacrificed: u64,
    pub reauthed: u64,
    pub range_checked: u64,
    /// Malicious-dealer test: blend the first key of this custodian's first dealt spline call.
    pub tamper_onehot: bool,
    /// Spline masks and `DPF` keys come from the preprocessing phase ([`dealerfree`]) instead of the dealer.
    pub dealer_free: bool,
    /// Preprocessed spline calls, consumed in schedule order.
    pre_spline: std::collections::VecDeque<dealerfree::PreSpline>,
    /// Wall-clock spent in dealer-free correlation generation (ms).
    pub dkg_ms: f64,
    /// Malicious-custodian test: deviate once at the first opportunity of this step class.
    pub tamper: Option<String>,
    tamper_fired: bool,
}

impl Party {
    pub fn new(net: Mesh, pair: [[u8; 32]; 3], own: [u8; 32]) -> Self {
        let id = net.id;
        let mut dk = [0u64; 3];
        for (i, k) in dk.iter_mut().enumerate() {
            if i != id {
                *k = Stream::new(&pair[3 - i - id], "mac/delta", i as u64).fp();
            }
        }
        Self {
            id,
            net,
            pair,
            own,
            call: 0,
            dk,
            sig: [Vec::new(), Vec::new(), Vec::new()],
            flushes: 0,
            checks: Checks { mac: true, sacrifice: true, dual: true, range: true },
            ggm: AesGgm::new(),
            one_hot_gates: 0,
            spline_gates: 0,
            mac_checked: 0,
            sacrificed: 0,
            reauthed: 0,
            range_checked: 0,
            tamper_onehot: false,
            dealer_free: false,
            pre_spline: std::collections::VecDeque::new(),
            dkg_ms: 0.0,
            tamper: None,
            tamper_fired: false,
        }
    }

    pub fn fire(&mut self, class: &str) -> bool {
        if !self.tamper_fired && self.tamper.as_deref() == Some(class) {
            self.tamper_fired = true;
            eprintln!("custodian {}: TAMPER {class} (call {})", self.id, self.call);
            true
        } else {
            false
        }
    }

    pub fn tamper_fired(&self) -> bool {
        self.tamper_fired
    }

    /// Next call index and its dealer (rotating unless forced).
    fn begin(&mut self, dealer: Option<usize>) -> (u64, usize, usize, usize) {
        let c = self.call;
        self.call += 1;
        let d = dealer.unwrap_or((c % 3) as usize);
        (c, d, (d + 1) % 3, (d + 2) % 3)
    }

    fn ps(&self, j: usize, label: &str, call: u64) -> Stream {
        assert_ne!(j, self.id);
        Stream::new(&self.pair[j], label, call)
    }

    /// A stream from this custodian's private seed (keys, noise seeds) outside the call sequence.
    pub fn own_stream(&self, label: &str) -> Stream {
        Stream::new(&self.own, label, u64::MAX)
    }

    fn os(&self, label: &str, call: u64) -> Stream {
        Stream::new(&self.own, label, call)
    }

    // --------------------------------------------------------------------------------------------------
    // MAC bookkeeping
    // --------------------------------------------------------------------------------------------------

    /// This custodian's half of the pair key for dealer `d`: `Delta_d + Delta_b` at `a`, `Delta_a` at `b`.
    fn kp(&self, d: usize) -> u64 {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            fp61_add(self.dk[d], self.dk[b])
        } else {
            assert_eq!(self.id, b);
            self.dk[a]
        }
    }

    /// This custodian's term of the global additive key split `Delta = sum_p Delta_{p+1}`.
    pub fn kappa(&self) -> u64 {
        self.dk[(self.id + 1) % 3]
    }

    /// `x + c` for a public `c`.
    pub fn add_const(&self, x: &Au, c: u64) -> Au {
        let kc = fp61_mul(self.kappa(), c);
        Au { v: x.v.iter().map(|&v| if self.id == 0 { fp61_add(v, c) } else { v }).collect(), m: x.m.iter().map(|&m| fp61_add(m, kc)).collect() }
    }

    /// Record an opening `w` (public to `a`, `b` of dealer `d`) with this side's MAC shares `mw`.
    fn record(&mut self, d: usize, w: &[u64], mw: &[u64]) {
        assert_eq!(w.len(), mw.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let k = self.kp(d);
        let neg = self.id == b;
        let s = &mut self.sig[other];
        s.reserve(w.len());
        for (&x, &m) in w.iter().zip(mw) {
            let v = fp61_sub(m, fp61_mul(k, x));
            s.push(if neg { fp61_sub(0, v) } else { v });
        }
    }

    /// Record this side's share of a sacrifice residual that must sum to zero over `a`, `b`.
    fn record_zero(&mut self, d: usize, z: u64) {
        self.sacrificed += 1;
        if !self.checks.sacrifice {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        self.sig[other].push(if self.id == b { fp61_sub(0, z) } else { z });
    }

    /// Batched check of every opening and sacrifice since the last flush: each pair compares stream digests.
    pub fn flush(&mut self) {
        let me = self.id;
        let f = self.flushes;
        self.flushes += 1;
        let mut sends = Vec::new();
        let mut from = Vec::new();
        let mut mine = Vec::new();
        for j in 0..3 {
            if j == me || self.sig[j].is_empty() {
                continue;
            }
            let mut inp = Vec::with_capacity(48 + 8 * self.sig[j].len());
            inp.extend_from_slice(b"bonsai3proc/mac-check/v1");
            inp.extend_from_slice(&[me.min(j) as u8, me.max(j) as u8]);
            inp.extend_from_slice(&f.to_le_bytes());
            inp.extend_from_slice(&(self.sig[j].len() as u64).to_le_bytes());
            inp.extend_from_slice(&enc_u64(&self.sig[j]));
            let mut h = [0u8; 32];
            turboshake128(&inp, 0x1F, &mut h);
            sends.push((j, h.to_vec()));
            from.push(j);
            mine.push(h);
            self.sig[j].clear();
        }
        if sends.is_empty() {
            return;
        }
        let theirs = self.net.exchange(sends, &from, Traffic::Online);
        for ((j, h), t) in from.iter().zip(&mine).zip(&theirs) {
            assert_eq!(&h[..], &t[..], "custodian {me}: MAC check with custodian {j} failed (stage {}, flush {f})", self.net.stage);
        }
    }

    /// Flush the MAC checks of the finished stage, then start stage `s`.
    pub fn stage(&mut self, s: &str) {
        self.flush();
        self.net.set_stage(s);
    }

    /// Dealer side: shares of `(Delta_a + Delta_b) full` for `b`, given `a`'s mask `mu`.
    fn mac_corr(&self, a: usize, b: usize, full: &[u64], mu: &[u64]) -> Vec<u64> {
        let kd = fp61_add(self.dk[a], self.dk[b]);
        full.iter().zip(mu).map(|(&x, &u)| fp61_sub(fp61_mul(kd, x), u)).collect()
    }

    /// Evaluator side: MAC share of a dealt correlation from its dealt base (`mu` at `a`, correction at `b`).
    fn mac_of(&self, d: usize, base: &[u64], share: &[u64]) -> Vec<u64> {
        let k = self.dk[d];
        base.iter().zip(share).map(|(&u, &s)| fp61_add(u, fp61_mul(k, s))).collect()
    }

    // --------------------------------------------------------------------------------------------------
    // Authentication of fresh shares
    // --------------------------------------------------------------------------------------------------

    /// Authenticate arbitrary 3-way additive shares (client input, Mode B output). One round, each custodian
    /// sends `n` masked elements to its successor: `p` sends `x_p - rho_p` (`rho_p` from the `p`-`(p+2)` seed) to
    /// `p + 1`, who knows `Delta_p`; `p + 2` adds `Delta_p rho_p`.
    pub fn auth3(&mut self, x: &[u64]) -> Au {
        let n = x.len();
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let rho_me = Stream::new(&self.pair[pv], "auth3/rho", c).fps(n);
        let rho_nx = Stream::new(&self.pair[nx], "auth3/rho", c).fps(n);
        let mut send = vsub(x, &rho_me);
        if self.fire("input_auth") {
            send[0] = fp61_add(send[0], TAMPER_DELTA);
        }
        let u = dec_u64(&self.net.exchange(vec![(nx, enc_u64(&send))], &[pv], Traffic::Online).pop().unwrap());
        let (kn, kp) = (self.dk[nx], self.dk[pv]);
        let kx = fp61_add(kn, kp);
        let m = (0..n).map(|i| fp61_add(fp61_add(fp61_mul(kx, x[i]), fp61_mul(kp, u[i])), fp61_mul(kn, rho_nx[i]))).collect();
        self.reauthed += n as u64;
        Au { v: x.to_vec(), m }
    }

    /// Authenticate `y` held 2-of-2 by `a`, `b` of dealer `d` (`d` passes zeros), optionally opening `y - mask`
    /// in the same round. `a` sends `y_a - rho_a` (`rho_a` from the `d`-`a` seed) to `b`, `b` sends `y_b - rho_b` to
    /// `a`; the dealer reshares `Delta_a rho_a`, `Delta_b rho_b` offline, masked by the opposite seed, so the result
    /// is pair-held again (`d`: value and MAC `0`).
    pub fn auth_open_pair(&mut self, y: &[u64], d: usize, open: Option<&Au>, tclass: &str) -> (Au, Vec<u64>) {
        let n = y.len();
        let c = self.call;
        self.call += 1;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "auth2/x", c);
            let mut sb = self.ps(b, "auth2/x", c);
            let (rho_a, nu_a) = (sa.fps(n), sa.fps(n));
            let (rho_b, nu_b) = (sb.fps(n), sb.fps(n));
            let to_a: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(self.dk[a], rho_a[i]), nu_b[i])).collect();
            let to_b: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(self.dk[b], rho_b[i]), nu_a[i])).collect();
            self.net.exchange(vec![(a, enc_u64(&to_a)), (b, enc_u64(&to_b))], &[], Traffic::Offline);
            return (Au::zeros(n), Vec::new());
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, "auth2/x", c);
        let (rho, nu) = (s.fps(n), s.fps(n));
        let corr = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
        let mut msg = vsub(y, &rho);
        if let Some(mk) = open {
            msg.extend(vsub(y, &mk.v));
        }
        if lead && self.fire(tclass) {
            let i = if open.is_some() { n } else { 0 };
            msg[i] = fp61_add(msg[i], TAMPER_DELTA);
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap());
        let (kself, kcross) = if lead { (fp61_add(self.dk[b], self.dk[d]), self.dk[b]) } else { (fp61_add(self.dk[d], self.dk[a]), self.dk[a]) };
        let m: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(fp61_mul(kself, y[i]), fp61_mul(kcross, th[i])), fp61_add(corr[i], nu[i]))).collect();
        self.reauthed += n as u64;
        let out = Au { v: y.to_vec(), m };
        let opened = if let Some(mk) = open {
            let w: Vec<u64> = (0..n).map(|i| fp61_add(msg[n + i], th[n + i])).collect();
            let mw = vsub(&out.m, &mk.m);
            self.record(d, &w, &mw);
            w
        } else {
            Vec::new()
        };
        (out, opened)
    }

    pub fn auth_pair(&mut self, y: &[u64], d: usize) -> Au {
        self.auth_open_pair(y, d, None, "reauth").0
    }

    // --------------------------------------------------------------------------------------------------
    // Conversion core: shares mod q of V in [0, H_q) -> 2-of-2 shares mod 2^128 of V (held by a, b)
    // --------------------------------------------------------------------------------------------------

    /// Returns `(call, d, a, b, Some(shares mod 2^128 of V))` for `a`/`b`, `None` for `d`. `offset` is added by
    /// `a` to the reconstructed value before unwrapping. With MAC shares `mx` (`q = p61`), the dealer hands its
    /// share to `a`, `a` forwards its share of `z` to `b`, and the opening `z = x + u` is MAC-checked against the
    /// dealt MAC of `u`.
    fn unwrap_core(&mut self, x: &[u64], mx: Option<&[u64]>, q: u64, offset: u64, dealer: Option<usize>) -> (u64, usize, usize, usize, Option<Vec<u128>>) {
        let n = x.len();
        let mac = mx.is_some();
        assert!(!mac || q == P61);
        let (c, d, a, b) = self.begin(dealer);
        let hq = (q - 1) / 2;
        let me = self.id;
        if me == d {
            let mut own = self.os("unwrap/u", c);
            let mut sa = self.ps(a, "unwrap/a", c);
            let mut corr = Vec::with_capacity(48 * n);
            let mut zd = Vec::with_capacity(n);
            let mut us = Vec::with_capacity(if mac { n } else { 0 });
            for i in 0..n {
                let u = own.below(q);
                let pad_d = if mac { 0 } else { own.below(q) };
                let pad_a = sa.below(q);
                let (ra, ba) = (sa.u128(), sa.u128());
                let pad_b = ((u as u128 + 2 * q as u128 - pad_d as u128 - pad_a as u128) % q as u128) as u64;
                let bit = (u > hq) as u128;
                let r_lo = if u > hq { u - (hq + 1) } else { u } as u128;
                let rb = r_lo.wrapping_sub(ra);
                let bb = bit.wrapping_sub(ba);
                corr.extend_from_slice(&pad_b.to_le_bytes());
                corr.extend_from_slice(&rb.to_le_bytes());
                corr.extend_from_slice(&bb.to_le_bytes());
                zd.push(((x[i] as u128 + pad_d as u128) % q as u128) as u64);
                if mac {
                    us.push(u);
                }
            }
            if mac {
                let mu = self.ps(a, "unwrap/mac", c).fps(n);
                corr.extend(enc_u64(&self.mac_corr(a, b, &us, &mu)));
                self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
                let mut xd = x.to_vec();
                if self.fire("unwrap_open") {
                    xd[0] = fp61_add(xd[0], TAMPER_DELTA);
                }
                let mut msg = enc_u64(&xd);
                msg.extend(enc_u64(mx.unwrap()));
                self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            } else {
                self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
                self.net.exchange(vec![(a, enc_u64(&zd))], &[], Traffic::Online);
            }
            (c, d, a, b, None)
        } else if me == a {
            let mut sd = self.ps(d, "unwrap/a", c);
            let r = self.net.exchange(Vec::new(), &[d, b], Traffic::Online);
            let (rd, zb) = (dec_u64(&r[0]), dec_u64(&r[1]));
            let mut kz = Vec::with_capacity(n);
            let mut out = Vec::with_capacity(n);
            let mut za = Vec::with_capacity(if mac { n } else { 0 });
            let mut zraw = Vec::with_capacity(if mac { n } else { 0 });
            let mut pads = Vec::with_capacity(if mac { n } else { 0 });
            for i in 0..n {
                let pad_a = sd.below(q);
                let (ra, ba) = (sd.u128(), sd.u128());
                let mine = if mac { (x[i] as u128 + rd[i] as u128 + pad_a as u128) % q as u128 } else { (x[i] as u128 + pad_a as u128 + rd[i] as u128) % q as u128 };
                let zr = ((mine + zb[i] as u128) % q as u128) as u64;
                if mac {
                    za.push(mine as u64);
                    zraw.push(zr);
                    pads.push(pad_a);
                }
                let z = ((zr as u128 + offset as u128) % q as u128) as u64;
                let wrap = z >= hq;
                let k: u128 = if wrap { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                kz.push(wrap);
                out.push((z as u128).wrapping_sub(ra).wrapping_add(ba.wrapping_mul(k)));
            }
            let mut msg = enc_bits(&kz);
            if mac {
                msg.extend(enc_u64(&za));
            }
            self.net.exchange(vec![(b, msg)], &[], Traffic::Online);
            if mac {
                let mu = self.ps(d, "unwrap/mac", c).fps(n);
                let mux = self.mac_of(d, &mu, &pads);
                let mxv = mx.unwrap();
                let mz: Vec<u64> = (0..n).map(|i| fp61_add(fp61_add(mxv[i], rd[n + i]), mux[i])).collect();
                self.record(d, &zraw, &mz);
            }
            (c, d, a, b, Some(out))
        } else {
            let corr = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            let mut zb = Vec::with_capacity(n);
            let mut rb = Vec::with_capacity(n);
            let mut bb = Vec::with_capacity(n);
            let mut pads = Vec::with_capacity(n);
            for i in 0..n {
                let o = 40 * i;
                let pad_b = u64::from_le_bytes(corr[o..o + 8].try_into().unwrap());
                rb.push(u128::from_le_bytes(corr[o + 8..o + 24].try_into().unwrap()));
                bb.push(u128::from_le_bytes(corr[o + 24..o + 40].try_into().unwrap()));
                zb.push(((x[i] as u128 + pad_b as u128) % q as u128) as u64);
                pads.push(pad_b);
            }
            self.net.exchange(vec![(a, enc_u64(&zb))], &[], Traffic::Online);
            let msg = self.net.exchange(Vec::new(), &[a], Traffic::Online).pop().unwrap();
            let nb = n.div_ceil(8);
            let kz = dec_bits(&msg[..nb], n);
            if mac {
                let za = dec_u64(&msg[nb..]);
                let cmu = dec_u64(&corr[40 * n..]);
                let mux = self.mac_of(d, &cmu, &pads);
                let mxv = mx.unwrap();
                let zraw: Vec<u64> = (0..n).map(|i| fp61_add(za[i], zb[i])).collect();
                let mz: Vec<u64> = (0..n).map(|i| fp61_add(mxv[i], mux[i])).collect();
                self.record(d, &zraw, &mz);
            }
            let out = (0..n)
                .map(|i| {
                    let k: u128 = if kz[i] { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                    rb[i].wrapping_neg().wrapping_add(bb[i].wrapping_mul(k))
                })
                .collect();
            (c, d, a, b, Some(out))
        }
    }

    /// Shares mod `q` of `V = x + offset in [0, (q-1)/2)` -> 2-of-2 shares (and the call's dealer) of
    /// `floor((V + half)/2^shift) - sub_after` (error `-1` with small probability per entry), `V >> shift < 2^out_bits`.
    #[allow(clippy::too_many_arguments)]
    pub fn trunc_mod_core(&mut self, x: &[u64], mx: Option<&[u64]>, q: u64, offset: u64, shift: u32, round_half: bool, out_bits: u32, sub_after: u64, dealer: Option<usize>, out_mod: u64) -> (Vec<u64>, usize) {
        let n = x.len();
        let (c, d, a, b, sh) = self.unwrap_core(x, mx, q, offset, dealer);
        let Some(sh) = sh else {
            return (vec![0u64; n], d);
        };
        let half: u128 = if round_half && shift > 0 { 1u128 << (shift - 1) } else { 0 };
        let m = 128 - shift;
        let mmask: u128 = if m >= 128 { u128::MAX } else { (1u128 << m) - 1 };
        let mask_bits = out_bits + 1 + STAT_BITS;
        assert!(mask_bits + 2 <= m, "trunc ring too small");
        let me = self.id;
        if me == a {
            let tr: Vec<u128> = sh.iter().map(|&s| (s.wrapping_add(half) >> shift) & mmask).collect();
            let w = dec_u128(&self.net.exchange(Vec::new(), &[b], Traffic::Online).pop().unwrap());
            let out = (0..n)
                .map(|i| {
                    let wv = tr[i].wrapping_add(w[i]) & mmask;
                    if out_mod == P61 {
                        fp61_sub(fp61_reduce128(wv), fp61_reduce128(sub_after as u128))
                    } else {
                        ((wv % out_mod as u128 + out_mod as u128 - (sub_after as u128 % out_mod as u128)) % out_mod as u128) as u64
                    }
                })
                .collect();
            (out, d)
        } else {
            let mut own = self.os("trunc/R", c);
            let rmask = (1u128 << mask_bits) - 1;
            let mut wv = Vec::with_capacity(n);
            let mut out = Vec::with_capacity(n);
            for &s in &sh {
                let r = own.u128() & rmask;
                wv.push(((s >> shift).wrapping_add(r)) & mmask);
                out.push(if out_mod == P61 { fp61_sub(0, fp61_reduce128(r)) } else { ((out_mod as u128 - r % out_mod as u128) % out_mod as u128) as u64 });
            }
            if self.fire("trunc_w") {
                wv[0] = wv[0].wrapping_add(TAMPER_DELTA as u128) & mmask;
            }
            self.net.exchange(vec![(a, enc_u128(&wv))], &[], Traffic::Online);
            (out, d)
        }
    }

    /// Unauthenticated truncation mod `q` (Mode B encryption/decryption path).
    #[allow(clippy::too_many_arguments)]
    pub fn trunc_mod(&mut self, x: &[u64], q: u64, offset: u64, shift: u32, round_half: bool, out_bits: u32, sub_after: u64, dealer: Option<usize>, out_mod: u64) -> Vec<u64> {
        self.trunc_mod_core(x, None, q, offset, shift, round_half, out_bits, sub_after, dealer, out_mod).0
    }

    /// Signed `|v| < 2^val_bits` (`Fp61`) -> `round(v / 2^shift)`, unauthenticated (Mode B).
    pub fn trunc_plain(&mut self, x: &[u64], val_bits: u32, shift: u32) -> Vec<u64> {
        if shift == 0 {
            return x.to_vec();
        }
        assert!(val_bits <= 58 && shift <= val_bits);
        self.trunc_mod(x, P61, 1u64 << val_bits, shift, true, val_bits - shift + 1, 1u64 << (val_bits - shift), None, P61)
    }

    /// Signed `|v| < 2^val_bits` -> `round(v / 2^shift)`: MAC-checked input opening, re-authenticated output.
    pub fn trunc(&mut self, x: &Au, val_bits: u32, shift: u32) -> Au {
        self.trunc_d(x, val_bits, shift, None)
    }

    pub fn trunc_d(&mut self, x: &Au, val_bits: u32, shift: u32, dealer: Option<usize>) -> Au {
        if shift == 0 {
            return x.clone();
        }
        let (y, d) = self.trunc_core(&x.v, &x.m, val_bits, shift, dealer);
        self.auth_pair(&y, d)
    }

    fn trunc_core(&mut self, x: &[u64], mx: &[u64], val_bits: u32, shift: u32, dealer: Option<usize>) -> (Vec<u64>, usize) {
        assert!(val_bits <= 58 && shift <= val_bits && shift > 0);
        self.trunc_mod_core(x, Some(mx), P61, 1u64 << val_bits, shift, true, val_bits - shift + 1, 1u64 << (val_bits - shift), dealer, P61)
    }

    // --------------------------------------------------------------------------------------------------
    // Vector-payload DPF spline
    // --------------------------------------------------------------------------------------------------

    /// Shares of `x = v / 2^in_frac` -> authenticated shares of `table(x)` at `2^table.out_bits`.
    pub fn spline(&mut self, spec: &SplineSpec, xa: &Au) -> Au {
        let (y, d) = self.spline_core(spec, xa);
        let mut y = y;
        if self.id == (d + 1) % 3 && self.fire("spline_eval") {
            y[0] = fp61_add(y[0], TAMPER_DELTA);
        }
        self.auth_pair(&y, d)
    }

    fn spline_core(&mut self, spec: &SplineSpec, xa: &Au) -> (Vec<u64>, usize) {
        let x = &xa.v[..];
        let n = x.len();
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let rbits = t0.ring_bits() as u32;
        let rmask = t0.ring_mask() as u128;
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let shift = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let val = spec.val_bits;
        assert!(val <= 58 && shift <= val);
        // Ring value = round(v / 2^shift) - x_min_ticks; the unwrap adds 2^val first.
        let ring_off = (((-(1i128 << (val - shift)) - xmin_ticks as i128) % (1i128 << rbits)) + (1i128 << rbits)) as u128 & rmask;
        let half: u128 = if shift > 0 { 1u128 << (shift - 1) } else { 0 };
        let l = t0.payload_len();
        let rb = (rbits as usize).div_ceil(8);
        let kb_cw = VdpfKey::key_bytes(t0.k_bits, l) - 16;
        let tab = |i: usize| -> &VecSplineTable { &spec.tables[spec.tab_of.map(|v| v[i] as usize).unwrap_or(0)] };
        const CH: usize = 512;
        let chunks = n.div_ceil(CH);
        self.spline_gates += n as u64;

        let pre = if self.dealer_free { Some(self.next_preprocessed_spline(dark_nonlin::dpf_dkg3::Shape::of(t0), n)) } else { None };
        let (c, d, a, b, sh) = self.unwrap_core(x, Some(&xa.m), P61, 1u64 << val, pre.as_ref().map(|p| p.d));
        let me = self.id;
        let stride_b = kb_cw + 32;
        let my_stride = if me == a { kb_cw } else { stride_b };
        let (cws, corr) = if let Some(pre) = pre {
            match pre.data {
                None => return (vec![0u64; n], d),
                Some(x) => x,
            }
        } else {
            if me == d {
                // Keys, masks and check tuples, chunk-parallel from per-chunk streams.
                let pa = self.pair[a];
                let pb = self.pair[b];
                let own = self.own;
                let g = &self.ggm;
                let tamper = std::mem::replace(&mut self.tamper_onehot, false);
                let per: Vec<(Vec<u8>, Vec<u8>)> = par_map(chunks, |ch| {
                    let mut sa = Stream::new(&pa, "spline/a", (c << 20) | ch as u64);
                    let mut sb = Stream::new(&pb, "spline/b", (c << 20) | ch as u64);
                    let mut so = Stream::new(&own, "spline/own", (c << 20) | ch as u64);
                    let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
                    for i in ch * CH..((ch + 1) * CH).min(n) {
                        let (r_a, r_b) = (sa.u128() & rmask, sb.u128() & rmask);
                        let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                        let r_full = ((r_a + r_b) & rmask) as u32;
                        let (mut ka, _kb) = vspline_deal(g, tab(i), r_full, seed_a, seed_b);
                        if tamper && i == 0 {
                            // (1 - delta) e_alpha + delta e_{alpha+1}: unit sum unchanged.
                            let kk = tab(i).buckets();
                            let alpha = (kk - (r_full >> tab(i).frac_bits) as usize) & (kk - 1);
                            blend_adjacent_leaf_slots(&mut ka, alpha, 0x1234_5678);
                        }
                        let cw = ka.cw_bytes();
                        to_a.extend_from_slice(&cw);
                        to_b.extend_from_slice(&cw);
                        let (xx, yy) = (so.fp(), so.fp());
                        let ta = CheckTupleShare { x: sa.fp(), xx: sa.fp(), y: sa.fp(), xy: sa.fp() };
                        let full = check_tuple_shares(xx, yy, [ta.x, ta.xx, ta.y, ta.xy]);
                        for v in [full[1].x, full[1].xx, full[1].y, full[1].xy] {
                            to_b.extend_from_slice(&v.to_le_bytes());
                        }
                    }
                    (to_a, to_b)
                });
                let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
                for (x_a, x_b) in per {
                    to_a.extend_from_slice(&x_a);
                    to_b.extend_from_slice(&x_b);
                }
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Offline);
                return (vec![0u64; n], d);
            }
            let cws = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();

            // Masks and roots from the pair stream with the dealer (same order as the dealer).
            let pd = self.pair[d];
            let lbl = if me == a { "spline/a" } else { "spline/b" };
            let per: Vec<Vec<(u128, [u8; 16], CheckTupleShare)>> = par_map(chunks, |ch| {
                let mut s = Stream::new(&pd, lbl, (c << 20) | ch as u64);
                (ch * CH..((ch + 1) * CH).min(n))
                    .map(|i| {
                        let r = s.u128() & rmask;
                        let seed = s.seed16();
                        let t = if me == a {
                            CheckTupleShare { x: s.fp(), xx: s.fp(), y: s.fp(), xy: s.fp() }
                        } else {
                            let o = i * my_stride + kb_cw;
                            let v: Vec<u64> = (0..4).map(|k| u64::from_le_bytes(cws[o + 8 * k..o + 8 * k + 8].try_into().unwrap())).collect();
                            CheckTupleShare { x: v[0], xx: v[1], y: v[2], xy: v[3] }
                        };
                        (r, seed, t)
                    })
                    .collect()
            });
            let corr: Vec<(u128, [u8; 16], CheckTupleShare)> = per.into_iter().flatten().collect();
            (cws, corr)
        };
        assert_eq!((cws.len(), corr.len()), (n * my_stride, n));
        let sh = sh.unwrap();
        let other = if me == a { b } else { a };
        // Masked ring opening.
        let my_ring: Vec<u64> = (0..n)
            .map(|i| {
                let base = if me == a { sh[i].wrapping_add(half) >> shift } else { sh[i] >> shift };
                let base = if me == a { base.wrapping_add(ring_off) } else { base };
                ((base.wrapping_add(corr[i].0)) & rmask) as u64
            })
            .collect();
        let other_ring = dec_w(&self.net.exchange(vec![(other, enc_w(&my_ring, rb))], &[other], Traffic::Online).pop().unwrap(), rb);
        let hats: Vec<u32> = (0..n).map(|i| ((my_ring[i] as u128 + other_ring[i] as u128) & rmask) as u32).collect();
        // One-hot batch challenge from the pair seed and every correction word of this call.
        let digest = cw_digest((0..n).map(|i| &cws[i * my_stride..i * my_stride + kb_cw]));
        let batch = OneHotBatch::derive(&self.pair[other][..16].try_into().unwrap(), c, &digest, t0.buckets());
        let party_bit = if me == a { 0u8 } else { 1u8 };
        let g = &self.ggm;
        let res: Vec<Vec<(u64, u64, u64, SketchShare)>> = par_map(chunks, |ch| {
            let mut sc = VecSplineScratch::new();
            (ch * CH..((ch + 1) * CH).min(n))
                .map(|i| {
                    let key = VdpfKey::from_cw_bytes(t0.k_bits, l, party_bit, corr[i].1, &cws[i * my_stride..i * my_stride + kb_cw]).expect("cw");
                    let mut key = key;
                    key.root_seed[0] &= 0xfe;
                    let gc = batch.gate(i as u64, l);
                    let (y, sk) = vspline_eval_share(g, tab(i), &key, hats[i], Some((&batch, &gc)), &mut sc);
                    let (e, dd) = check_open_share(&sk, &corr[i].2);
                    (y, e, dd, sk)
                })
                .collect()
        });
        let res: Vec<(u64, u64, u64, SketchShare)> = res.into_iter().flatten().collect();
        // Check round 1: open e, d; round 2: the batched residual.
        let mut ed = Vec::with_capacity(2 * n);
        for r in &res {
            ed.push(r.1);
            ed.push(r.2);
        }
        let their = dec_u64(&self.net.exchange(vec![(other, enc_u64(&ed))], &[other], Traffic::Online).pop().unwrap());
        let zs: Vec<u64> = par_map(chunks, |ch| {
            let mut acc = 0u64;
            for i in ch * CH..((ch + 1) * CH).min(n) {
                let sk = &res[i].3;
                let gc = batch.gate(i as u64, l);
                let e = fp61_add(ed[2 * i], their[2 * i]);
                let dd = fp61_add(ed[2 * i + 1], their[2 * i + 1]);
                acc = fp61_add(acc, check_z_share(me == a, sk, &corr[i].2, e, dd, &gc));
            }
            acc
        });
        let z_me = zs.into_iter().fold(0, fp61_add);
        let z_other = dec_u64(&self.net.exchange(vec![(other, enc_u64(&[z_me]))], &[other], Traffic::Online).pop().unwrap())[0];
        assert_eq!(fp61_add(z_me, z_other), 0, "custodian {me}: one-hot check rejected the dealer's keys (call {c})");
        self.one_hot_gates += n as u64;
        (res.into_iter().map(|r| r.0).collect(), d)
    }

    /// Spline, then truncate its `Q_out` output to `2^out_frac` (`|f| < 2^out_int_bits`).
    pub fn spline_to(&mut self, spec: &SplineSpec, x: &Au, out_frac: u32, out_int_bits: u32) -> Au {
        let y = self.spline(spec, x);
        let ob = spec.tables[0].out_bits;
        self.trunc(&y, ob + out_int_bits, ob - out_frac)
    }

    // --------------------------------------------------------------------------------------------------
    // Beaver products (dealt MACs + sacrifice)
    // --------------------------------------------------------------------------------------------------

    /// `z_i = x_i * y_{map(i)}` (no truncation; output scale is the sum of the input scales).
    pub fn mul_map(&mut self, x: &Au, y: &Au, map: &[u32]) -> Au {
        let (n, m) = (x.len(), y.len());
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "mul/a", c);
            let mut sb = self.ps(b, "mul/b", c);
            let (aa, ba, ga) = (sa.fps(n), sa.fps(m), sa.fps(n));
            let (ab, bbv) = (sb.fps(n), sb.fps(m));
            let al = vadd(&aa, &ab);
            let be = vadd(&ba, &bbv);
            let gam: Vec<u64> = (0..n).map(|i| fp61_mul(al[i], be[map[i] as usize])).collect();
            let mut gb = vsub(&gam, &ga);
            let mut s2a = self.ps(a, "mul/s", c);
            let (a2a, g2a) = (s2a.fps(n), s2a.fps(n));
            let a2b = self.ps(b, "mul/s", c).fps(n);
            let g2b: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(fp61_add(a2a[i], a2b[i]), be[map[i] as usize]), g2a[i])).collect();
            let mut mu = self.ps(a, "mul/mac", c);
            let mut cm = self.mac_corr(a, b, &al, &mu.fps(n));
            cm.extend(self.mac_corr(a, b, &be, &mu.fps(m)));
            cm.extend(self.mac_corr(a, b, &gam, &mu.fps(n)));
            if self.fire("mul_triple") {
                // gamma + delta with a consistent MAC: only the sacrifice can see it.
                gb[0] = fp61_add(gb[0], TAMPER_DELTA);
                cm[n + m] = fp61_add(cm[n + m], fp61_mul(fp61_add(self.dk[a], self.dk[b]), TAMPER_DELTA));
            }
            if self.fire("mac_corr") {
                cm[0] = fp61_add(cm[0], 1);
            }
            let mut off = enc_u64(&gb);
            off.extend(enc_u64(&cm));
            off.extend(enc_u64(&g2b));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let mut msg = enc_u64(&x.v);
            msg.extend(enc_u64(&x.m));
            msg.extend(enc_u64(&y.v));
            msg.extend(enc_u64(&y.m));
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "mul/a" } else { "mul/b" }, c);
        let (al, be) = (s.fps(n), s.fps(m));
        let mut s2 = self.ps(d, "mul/s", c);
        let a2 = s2.fps(n);
        let (ga, ua, ub, ug, g2) = if lead {
            let ga = s.fps(n);
            let g2 = s2.fps(n);
            let mut mu = self.ps(d, "mul/mac", c);
            (ga, mu.fps(n), mu.fps(m), mu.fps(n), g2)
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), 4 * n + m);
            (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..2 * n + m].to_vec(), v[2 * n + m..3 * n + m].to_vec(), v[3 * n + m..].to_vec())
        };
        let (mal, mbe, mga) = (self.mac_of(d, &ua, &al), self.mac_of(d, &ub, &be), self.mac_of(d, &ug, &ga));
        let (mut al, mut be, mut ga, mut a2, mut g2, mut mal, mut mbe, mut mga) = (al, be, ga, a2, g2, mal, mbe, mga);
        if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> { (0..x.len()).map(|i| fp61_mul(x[i], y[map[i] as usize])).collect() };
            let (sx, ty, sx2) = (self.pair_offsets(c, other, "mul/x", n), self.pair_offsets(c, other, "mul/y", m), self.pair_offsets(c, other, "mul/x2", n));
            let (al0, be0, mal0, mbe0) = (al.clone(), be.clone(), mal.clone(), mbe.clone());
            self.shift_product(d, &f, &al0, &mal0, &be0, &mbe0, &sx, &ty, &mut ga, &mut mga);
            self.shift_sacrifice(d, &f, &mut a2, &be0, &sx2, &ty, &mut g2);
            self.shift_value(d, &mut al, &mut mal, &sx);
            self.shift_value(d, &mut be, &mut mbe, &ty);
        }
        let (mut xv, mut xm, mut yv, mut ym) = (x.v.clone(), x.m.clone(), y.v.clone(), y.m.clone());
        if lead {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            for i in 0..n {
                xv[i] = madd(xv[i], v[i]);
                xm[i] = madd(xm[i], v[n + i]);
            }
            for j in 0..m {
                yv[j] = madd(yv[j], v[2 * n + j]);
                ym[j] = madd(ym[j], v[2 * n + m + j]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "mul/coin", c);
        let tch = coin.fp();
        let tau = coin.fps(n);
        let mut ef: Vec<u64> = vsub(&xv, &al);
        ef.extend(vsub(&yv, &be));
        ef.extend((0..n).map(|i| fp61_sub(fp61_mul(tch, al[i]), a2[i])));
        if lead && self.fire("mul_open") {
            ef[0] = fp61_add(ef[0], TAMPER_DELTA);
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&ef))], &[other], Traffic::Online).pop().unwrap());
        let e: Vec<u64> = (0..n).map(|i| fp61_add(ef[i], th[i])).collect();
        let f: Vec<u64> = (0..m).map(|j| fp61_add(ef[n + j], th[n + j])).collect();
        let rho: Vec<u64> = (0..n).map(|i| fp61_add(ef[n + m + i], th[n + m + i])).collect();
        self.record(d, &e, &vsub(&xm, &mal));
        self.record(d, &f, &vsub(&ym, &mbe));
        let mut sres = 0u64;
        for i in 0..n {
            let r = fp61_sub(fp61_sub(fp61_mul(tch, ga[i]), g2[i]), fp61_mul(rho[i], be[map[i] as usize]));
            sres = fp61_add(sres, fp61_mul(tau[i], r));
        }
        self.record_zero(d, sres);
        let k = self.kp(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let j = map[i] as usize;
            let ee = fp61_mul(e[i], f[j]);
            let mut zv = fp61_add(ga[i], fp61_add(fp61_mul(e[i], be[j]), fp61_mul(f[j], al[i])));
            if lead {
                zv = fp61_add(zv, ee);
            }
            z.push(zv);
            mz.push(fp61_add(fp61_add(mga[i], fp61_mul(k, ee)), fp61_add(fp61_mul(e[i], mbe[j]), fp61_mul(f[j], mal[i]))));
        }
        if lead && self.fire("mul_out") {
            z[0] = fp61_add(z[0], TAMPER_DELTA);
        }
        Au { v: z, m: mz }
    }

    pub fn mul(&mut self, x: &Au, y: &Au) -> Au {
        let map: Vec<u32> = (0..x.len() as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i * y_{i / group}` (row broadcast).
    pub fn mul_rows(&mut self, x: &Au, y: &Au, group: usize) -> Au {
        let map: Vec<u32> = (0..x.len()).map(|i| (i / group) as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i^2` from a dealer square tuple `(alpha, alpha^2)`, sacrificed against `(alpha', alpha alpha')`.
    pub fn square(&mut self, x: &Au) -> Au {
        let n = x.len();
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "sq/a", c);
            let mut sb = self.ps(b, "sq/b", c);
            let aa = sa.fps(n);
            let qa = sa.fps(n);
            let ab = sb.fps(n);
            let al = vadd(&aa, &ab);
            let q: Vec<u64> = al.iter().map(|&v| fp61_mul(v, v)).collect();
            let qb = vsub(&q, &qa);
            let mut s2a = self.ps(a, "sq/s", c);
            let (a2a, wa) = (s2a.fps(n), s2a.fps(n));
            let a2b = self.ps(b, "sq/s", c).fps(n);
            let wb: Vec<u64> = (0..n).map(|i| fp61_sub(fp61_mul(al[i], fp61_add(a2a[i], a2b[i])), wa[i])).collect();
            let mut mu = self.ps(a, "sq/mac", c);
            let mut cm = self.mac_corr(a, b, &al, &mu.fps(n));
            cm.extend(self.mac_corr(a, b, &q, &mu.fps(n)));
            let mut off = enc_u64(&qb);
            off.extend(enc_u64(&cm));
            off.extend(enc_u64(&wb));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let mut msg = enc_u64(&x.v);
            msg.extend(enc_u64(&x.m));
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Au::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "sq/a" } else { "sq/b" }, c);
        let al = s.fps(n);
        let mut s2 = self.ps(d, "sq/s", c);
        let a2 = s2.fps(n);
        let (qs, ua, uq, w) = if lead {
            let q = s.fps(n);
            let w = s2.fps(n);
            let mut mu = self.ps(d, "sq/mac", c);
            (q, mu.fps(n), mu.fps(n), w)
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), 4 * n);
            (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..3 * n].to_vec(), v[3 * n..].to_vec())
        };
        let (mal, mq) = (self.mac_of(d, &ua, &al), self.mac_of(d, &uq, &qs));
        let (mut al, mut a2, mut qs, mut w, mut mal, mut mq) = (al, a2, qs, w, mal, mq);
        if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> { x.iter().zip(y).map(|(&u, &v)| fp61_mul(u, v)).collect() };
            let (sx, sx2) = (self.pair_offsets(c, other, "sq/x", n), self.pair_offsets(c, other, "sq/x2", n));
            let (al0, mal0) = (al.clone(), mal.clone());
            self.shift_product(d, &f, &al0, &mal0, &al0, &mal0, &sx, &sx, &mut qs, &mut mq);
            self.shift_sacrifice(d, &f, &mut a2, &al0, &sx2, &sx, &mut w);
            self.shift_value(d, &mut al, &mut mal, &sx);
        }
        let (mut xs, mut xm) = (x.v.clone(), x.m.clone());
        if lead {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            for i in 0..n {
                xs[i] = madd(xs[i], v[i]);
                xm[i] = madd(xm[i], v[n + i]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "sq/coin", c);
        let tch = coin.fp();
        let tau = coin.fps(n);
        let mut em: Vec<u64> = vsub(&xs, &al);
        em.extend((0..n).map(|i| fp61_sub(fp61_mul(tch, al[i]), a2[i])));
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&em))], &[other], Traffic::Online).pop().unwrap());
        let e: Vec<u64> = (0..n).map(|i| fp61_add(em[i], th[i])).collect();
        let rho: Vec<u64> = (0..n).map(|i| fp61_add(em[n + i], th[n + i])).collect();
        self.record(d, &e, &vsub(&xm, &mal));
        let mut sres = 0u64;
        for i in 0..n {
            let r = fp61_sub(fp61_sub(fp61_mul(tch, qs[i]), w[i]), fp61_mul(rho[i], al[i]));
            sres = fp61_add(sres, fp61_mul(tau[i], r));
        }
        self.record_zero(d, sres);
        let k = self.kp(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let e2 = fp61_mul(e[i], e[i]);
            let mut zv = fp61_add(qs[i], fp61_mul(fp61_add(e[i], e[i]), al[i]));
            if lead {
                zv = fp61_add(zv, e2);
            }
            z.push(zv);
            mz.push(fp61_add(fp61_add(mq[i], fp61_mul(fp61_add(e[i], e[i]), mal[i])), fp61_mul(k, e2)));
        }
        if lead && self.fire("square_out") {
            z[0] = fp61_add(z[0], TAMPER_DELTA);
        }
        Au { v: z, m: mz }
    }

    /// Hand `d`'s value and MAC shares to `a` so the pair holds 2-of-2 shares (one online message `d -> a`).
    pub fn to_pair(&mut self, x: &Au, d: usize) -> Au {
        let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let n = x.len();
        if me == d {
            let mut v = x.v.clone();
            if self.fire("to_pair") {
                v[0] = fp61_add(v[0], TAMPER_DELTA);
            }
            let mut msg = enc_u64(&v);
            msg.extend(enc_u64(&x.m));
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            Au::zeros(n)
        } else if me == a {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            Au { v: vadd(&x.v, &v[..n]), m: vadd(&x.m, &v[n..]) }
        } else {
            x.clone()
        }
    }

    /// Batched matrix Beaver products `X_h (m x k) * Y_h (k x n)` with a fixed dealer `d`; inputs must already
    /// be 2-of-2 between `a = d+1`, `b = d+2` (`d` passes zeros). `gram` reuses `X`'s mask for `Y = X^T`
    /// (`Y` ignored). Each `(A, B, C)` is sacrificed against `(A', B, A' B)`.
    pub fn matmul_pair(&mut self, d: usize, xs: &[Au], ys: &[Au], m: usize, k: usize, n: usize, gram: bool) -> Vec<Au> {
        let h = xs.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am: Vec<Vec<u64>> = (0..h).map(|_| s.fps(m * k)).collect();
            let bm: Vec<Vec<u64>> = if gram { Vec::new() } else { (0..h).map(|_| s.fps(k * n)).collect() };
            (am, bm)
        };
        let matmul = |x: &[u64], y: &[u64], ytrans: bool| -> Vec<u64> {
            let mut out = vec![0u64; m * n];
            for i in 0..m {
                for j in 0..n {
                    let mut acc = 0u128;
                    let mut res = 0u64;
                    for t in 0..k {
                        let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                        acc += x[i * k + t] as u128 * yv as u128;
                        if t % 32 == 31 {
                            res = fp61_add(res, fp61_reduce128(acc));
                            acc = 0;
                        }
                    }
                    out[i * n + j] = fp61_add(res, fp61_reduce128(acc));
                }
            }
            out
        };
        if me == d {
            assert!(xs.iter().chain(ys.iter()).all(Au::is_zero), "matmul_pair: inputs not pair-held");
            let mut sa = self.ps(a, "mm/a", c);
            let mut sb = self.ps(b, "mm/b", c);
            let (aa, ba) = gen(&mut sa);
            let ca: Vec<Vec<u64>> = (0..h).map(|_| sa.fps(m * n)).collect();
            let (ab, bb) = gen(&mut sb);
            let mut s2a = self.ps(a, "mm/s", c);
            let a2a: Vec<Vec<u64>> = (0..h).map(|_| s2a.fps(m * k)).collect();
            let c2a: Vec<Vec<u64>> = (0..h).map(|_| s2a.fps(m * n)).collect();
            let mut s2b = self.ps(b, "mm/s", c);
            let a2b: Vec<Vec<u64>> = (0..h).map(|_| s2b.fps(m * k)).collect();
            let mut mu = self.ps(a, "mm/mac", c);
            let mut corr = Vec::new();
            let mut macs = Vec::new();
            let mut sac = Vec::new();
            for hh in 0..h {
                let am = vadd(&aa[hh], &ab[hh]);
                let bm: Vec<u64> = if gram { Vec::new() } else { vadd(&ba[hh], &bb[hh]) };
                let cfull = if gram { matmul(&am, &am, true) } else { matmul(&am, &bm, false) };
                corr.extend_from_slice(&enc_u64(&vsub(&cfull, &ca[hh])));
                macs.extend(self.mac_corr(a, b, &am, &mu.fps(m * k)));
                if !gram {
                    macs.extend(self.mac_corr(a, b, &bm, &mu.fps(k * n)));
                }
                macs.extend(self.mac_corr(a, b, &cfull, &mu.fps(m * n)));
                let a2 = vadd(&a2a[hh], &a2b[hh]);
                let c2 = if gram { matmul(&a2, &am, true) } else { matmul(&a2, &bm, false) };
                sac.extend(vsub(&c2, &c2a[hh]));
            }
            corr.extend(enc_u64(&macs));
            corr.extend(enc_u64(&sac));
            self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
            return (0..h).map(|_| Au::zeros(m * n)).collect();
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "mm/a" } else { "mm/b" }, c);
        let (am, bm) = gen(&mut s);
        let mut s2 = self.ps(d, "mm/s", c);
        let a2: Vec<Vec<u64>> = (0..h).map(|_| s2.fps(m * k)).collect();
        let per_mac = m * k + if gram { 0 } else { k * n } + m * n;
        let (cm, macb, c2) = if lead {
            let cm: Vec<Vec<u64>> = (0..h).map(|_| s.fps(m * n)).collect();
            let c2: Vec<Vec<u64>> = (0..h).map(|_| s2.fps(m * n)).collect();
            let mut mu = self.ps(d, "mm/mac", c);
            let macb: Vec<u64> = mu.fps(h * per_mac);
            (cm, macb, c2)
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), h * (2 * m * n + per_mac));
            let cm = (0..h).map(|hh| v[hh * m * n..(hh + 1) * m * n].to_vec()).collect();
            let o = h * m * n;
            let macb = v[o..o + h * per_mac].to_vec();
            let o2 = o + h * per_mac;
            let c2 = (0..h).map(|hh| v[o2 + hh * m * n..o2 + (hh + 1) * m * n].to_vec()).collect();
            (cm, macb, c2)
        };
        // MAC shares per head: A, B (unless gram), C.
        let mut mam = Vec::with_capacity(h);
        let mut mbm = Vec::with_capacity(h);
        let mut mcm = Vec::with_capacity(h);
        for hh in 0..h {
            let o = hh * per_mac;
            mam.push(self.mac_of(d, &macb[o..o + m * k], &am[hh]));
            let o = o + m * k;
            let o = if gram {
                mbm.push(Vec::new());
                o
            } else {
                mbm.push(self.mac_of(d, &macb[o..o + k * n], &bm[hh]));
                o + k * n
            };
            mcm.push(self.mac_of(d, &macb[o..o + m * n], &cm[hh]));
        }
        let (mut am, mut bm, mut a2, mut cm, mut c2) = (am, bm, a2, cm, c2);
        if self.dealer_free {
            let f = |x: &[u64], y: &[u64]| -> Vec<u64> { matmul(x, y, gram) };
            for hh in 0..h {
                let sx = self.pair_offsets(c, other, &format!("mm/x/{hh}"), m * k);
                let ty = if gram { sx.clone() } else { self.pair_offsets(c, other, &format!("mm/y/{hh}"), k * n) };
                let sx2 = self.pair_offsets(c, other, &format!("mm/x2/{hh}"), m * k);
                let (x0, mx0) = (am[hh].clone(), mam[hh].clone());
                let (y0, my0) = if gram { (x0.clone(), mx0.clone()) } else { (bm[hh].clone(), mbm[hh].clone()) };
                self.shift_product(d, &f, &x0, &mx0, &y0, &my0, &sx, &ty, &mut cm[hh], &mut mcm[hh]);
                self.shift_sacrifice(d, &f, &mut a2[hh], &y0, &sx2, &ty, &mut c2[hh]);
                self.shift_value(d, &mut am[hh], &mut mam[hh], &sx);
                if !gram {
                    self.shift_value(d, &mut bm[hh], &mut mbm[hh], &ty);
                }
            }
        }
        let mut coin = Stream::new(&self.pair[other], "mm/coin", c);
        let tch = coin.fp();
        let tau: Vec<Vec<u64>> = (0..h).map(|_| coin.fps(m * n)).collect();
        let mut msg = Vec::new();
        for hh in 0..h {
            msg.extend((0..m * k).map(|i| fp61_sub(xs[hh].v[i], am[hh][i])));
            if !gram {
                msg.extend((0..k * n).map(|i| fp61_sub(ys[hh].v[i], bm[hh][i])));
            }
            msg.extend((0..m * k).map(|i| fp61_sub(fp61_mul(tch, am[hh][i]), a2[hh][i])));
        }
        if lead && self.fire("matmul_open") {
            msg[0] = fp61_add(msg[0], TAMPER_DELTA);
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap());
        let per = if gram { 2 * m * k } else { 2 * m * k + k * n };
        let kk = self.kp(d);
        let mut opened_e = Vec::with_capacity(h);
        let mut opened_f = Vec::with_capacity(h);
        let mut sres = 0u64;
        for hh in 0..h {
            let o = hh * per;
            let e: Vec<u64> = (0..m * k).map(|i| fp61_add(msg[o + i], th[o + i])).collect();
            let (f, ro) = if gram { (e.clone(), o + m * k) } else { ((0..k * n).map(|i| fp61_add(msg[o + m * k + i], th[o + m * k + i])).collect::<Vec<u64>>(), o + m * k + k * n) };
            let rho: Vec<u64> = (0..m * k).map(|i| fp61_add(msg[ro + i], th[ro + i])).collect();
            self.record(d, &e, &vsub(&xs[hh].m, &mam[hh]));
            if !gram {
                self.record(d, &f, &vsub(&ys[hh].m, &mbm[hh]));
            }
            let rb = if gram { matmul(&rho, &am[hh], true) } else { matmul(&rho, &bm[hh], false) };
            for i in 0..m * n {
                let r = fp61_sub(fp61_sub(fp61_mul(tch, cm[hh][i]), c2[hh][i]), rb[i]);
                sres = fp61_add(sres, fp61_mul(tau[hh][i], r));
            }
            opened_e.push(e);
            opened_f.push(f);
        }
        self.record_zero(d, sres);
        let outs: Vec<Au> = par_map(h, |hh| {
            let (e, f) = (&opened_e[hh], &opened_f[hh]);
            let (ytrans, bmat, mbmat) = if gram { (true, &am[hh], &mam[hh]) } else { (false, &bm[hh], &mbm[hh]) };
            // z = [a] E F + E B_p + A_p F + C_p ; MAC: k E F + E mB + mA F + mC
            let eb = matmul(e, bmat, ytrans);
            let af = matmul(&am[hh], f, ytrans);
            let ef = matmul(e, f, ytrans);
            let meb = matmul(e, mbmat, ytrans);
            let maf = matmul(&mam[hh], f, ytrans);
            let mut z: Vec<u64> = (0..m * n).map(|i| fp61_add(fp61_add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..m * n {
                    z[i] = fp61_add(z[i], ef[i]);
                }
            }
            let mz: Vec<u64> = (0..m * n).map(|i| fp61_add(fp61_add(fp61_add(meb[i], maf[i]), mcm[hh][i]), fp61_mul(kk, ef[i]))).collect();
            Au { v: z, m: mz }
        });
        outs
    }

    /// Gated-delta-rule core in chunked form with dealer `d` fixed (inputs 2-of-2 between `a`, `b`):
    /// `delta_t = bv_t - sum_{s<t} L_ts delta_s` (forward substitution), then `core_t = sum_{s<=t} P_ts delta_s`.
    /// `l`/`p` are per-head `t x t` matrices (row-major, `L` strictly lower at `2^fl`, `P` lower at `2^fp`), `bv` per-head
    /// `t x hd` at `2^fd`. One matrix-Beaver mask `B` on `Delta` serves both products: `F_s = delta_s - B_s` is opened
    /// once, right after `delta_s` exists (in the same round as its re-authentication), and `E = L - A`, `E' = P - A'`
    /// once at the start. Both triangular products are sacrificed.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub(&mut self, d: usize, l: &[Au], p: &[Au], bv: &[Au], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<Au> {
        let h = l.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let tt = t * t;
        let thd = t * hd;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am = (0..h).map(|_| s.fps(tt)).collect();
            let ap = (0..h).map(|_| s.fps(tt)).collect();
            let bm = (0..h).map(|_| s.fps(thd)).collect();
            (am, ap, bm)
        };
        // C_t = sum_{s<t} A_ts B_s ; C'_t = sum_{s<=t} A'_ts B_s
        let cprod = |am: &[u64], bm: &[u64], incl: bool| -> Vec<u64> {
            let mut out = vec![0u64; thd];
            for ti in 0..t {
                let lim = if incl { ti + 1 } else { ti };
                for si in 0..lim {
                    let av = am[ti * t + si];
                    for j in 0..hd {
                        out[ti * hd + j] = fp61_add(out[ti * hd + j], fp61_mul(av, bm[si * hd + j]));
                    }
                }
            }
            out
        };
        let vb_delta = fl + fd + delta_int_bits;
        let vb_core = fp + fd + core_int_bits;
        let sh_core = fp + fd - core_frac;
        if me == d {
            assert!(l.iter().chain(p).chain(bv).all(Au::is_zero), "gdn_forward_sub: inputs not pair-held");
            let mut sa = self.ps(a, "fs/a", c);
            let mut sb = self.ps(b, "fs/b", c);
            let (aa, apa, ba) = gen(&mut sa);
            let (ca, cpa): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| sa.fps(thd)).collect(), (0..h).map(|_| sa.fps(thd)).collect());
            let (ab, apb, bb) = gen(&mut sb);
            let mut s2a = self.ps(a, "fs/s", c);
            let (a2a, a3a): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2a.fps(tt)).collect(), (0..h).map(|_| s2a.fps(tt)).collect());
            let (c2a, c3a): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2a.fps(thd)).collect(), (0..h).map(|_| s2a.fps(thd)).collect());
            let mut s2b = self.ps(b, "fs/s", c);
            let (a2b, a3b): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2b.fps(tt)).collect(), (0..h).map(|_| s2b.fps(tt)).collect());
            let mut mu = self.ps(a, "fs/mac", c);
            let mut corr = Vec::new();
            let mut macs = Vec::new();
            let mut sac = Vec::new();
            for hh in 0..h {
                let am = vadd(&aa[hh], &ab[hh]);
                let ap = vadd(&apa[hh], &apb[hh]);
                let bm = vadd(&ba[hh], &bb[hh]);
                let cf = cprod(&am, &bm, false);
                let cpf = cprod(&ap, &bm, true);
                corr.extend(vsub(&cf, &ca[hh]));
                corr.extend(vsub(&cpf, &cpa[hh]));
                for (full, len) in [(&am, tt), (&ap, tt), (&bm, thd), (&cf, thd), (&cpf, thd)] {
                    macs.extend(self.mac_corr(a, b, full, &mu.fps(len)));
                }
                let c2 = cprod(&vadd(&a2a[hh], &a2b[hh]), &bm, false);
                let c3 = cprod(&vadd(&a3a[hh], &a3b[hh]), &bm, true);
                sac.extend(vsub(&c2, &c2a[hh]));
                sac.extend(vsub(&c3, &c3a[hh]));
            }
            let mut off = enc_u64(&corr);
            off.extend(enc_u64(&macs));
            off.extend(enc_u64(&sac));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let z = vec![0u64; h * hd];
            let zm = Au::zeros(h * hd);
            let _ = &z;
            for _ in 0..t {
                let y = self.trunc_v(&zm, vb_delta, fl, true, Some(d));
                self.open_pair(d, &y, "gdn_open");
            }
            self.trunc_v(&Au::zeros(h * thd), vb_core, sh_core, true, Some(d));
            return (0..h).map(|_| Au::zeros(thd)).collect();
        }
        let other = if me == a { b } else { a };
        let lead = me == a;
        let mut s = self.ps(d, if lead { "fs/a" } else { "fs/b" }, c);
        let (am, ap, bm) = gen(&mut s);
        let mut s2 = self.ps(d, "fs/s", c);
        let (a2, a3): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| s2.fps(tt)).collect(), (0..h).map(|_| s2.fps(tt)).collect());
        let per_mac = 2 * tt + 3 * thd;
        let (cm, cpm, macb, c2, c3): (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<u64>, Vec<Vec<u64>>, Vec<Vec<u64>>) = if lead {
            let cm = (0..h).map(|_| s.fps(thd)).collect();
            let cpm = (0..h).map(|_| s.fps(thd)).collect();
            let c2 = (0..h).map(|_| s2.fps(thd)).collect();
            let c3 = (0..h).map(|_| s2.fps(thd)).collect();
            let macb = self.ps(d, "fs/mac", c).fps(h * per_mac);
            (cm, cpm, macb, c2, c3)
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), h * (4 * thd + per_mac));
            let cm = (0..h).map(|hh| v[2 * hh * thd..(2 * hh + 1) * thd].to_vec()).collect();
            let cpm = (0..h).map(|hh| v[(2 * hh + 1) * thd..(2 * hh + 2) * thd].to_vec()).collect();
            let o = 2 * h * thd;
            let macb = v[o..o + h * per_mac].to_vec();
            let o2 = o + h * per_mac;
            let c2 = (0..h).map(|hh| v[o2 + 2 * hh * thd..o2 + (2 * hh + 1) * thd].to_vec()).collect();
            let c3 = (0..h).map(|hh| v[o2 + (2 * hh + 1) * thd..o2 + (2 * hh + 2) * thd].to_vec()).collect();
            (cm, cpm, macb, c2, c3)
        };
        let (mut mam, mut map_, mut mbm, mut mcm, mut mcp) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
        for hh in 0..h {
            let o = hh * per_mac;
            mam.push(self.mac_of(d, &macb[o..o + tt], &am[hh]));
            map_.push(self.mac_of(d, &macb[o + tt..o + 2 * tt], &ap[hh]));
            mbm.push(self.mac_of(d, &macb[o + 2 * tt..o + 2 * tt + thd], &bm[hh]));
            mcm.push(self.mac_of(d, &macb[o + 2 * tt + thd..o + 2 * tt + 2 * thd], &cm[hh]));
            mcp.push(self.mac_of(d, &macb[o + 2 * tt + 2 * thd..o + per_mac], &cpm[hh]));
        }
        let (mut am, mut ap, mut bm, mut a2, mut a3, mut cm, mut cpm, mut c2, mut c3) = (am, ap, bm, a2, a3, cm, cpm, c2, c3);
        if self.dealer_free {
            let f1 = |x: &[u64], y: &[u64]| -> Vec<u64> { cprod(x, y, false) };
            let f2 = |x: &[u64], y: &[u64]| -> Vec<u64> { cprod(x, y, true) };
            for hh in 0..h {
                let off = |w: &str, len: usize| self.pair_offsets(c, other, &format!("fs/{w}/{hh}"), len);
                let (sa, sp, tb, s2, s3) = (off("a", tt), off("p", tt), off("b", thd), off("a2", tt), off("a3", tt));
                let (a0, ma0, p0, mp0, b0, mb0) = (am[hh].clone(), mam[hh].clone(), ap[hh].clone(), map_[hh].clone(), bm[hh].clone(), mbm[hh].clone());
                self.shift_product(d, &f1, &a0, &ma0, &b0, &mb0, &sa, &tb, &mut cm[hh], &mut mcm[hh]);
                self.shift_product(d, &f2, &p0, &mp0, &b0, &mb0, &sp, &tb, &mut cpm[hh], &mut mcp[hh]);
                self.shift_sacrifice(d, &f1, &mut a2[hh], &b0, &s2, &tb, &mut c2[hh]);
                self.shift_sacrifice(d, &f2, &mut a3[hh], &b0, &s3, &tb, &mut c3[hh]);
                self.shift_value(d, &mut am[hh], &mut mam[hh], &sa);
                self.shift_value(d, &mut ap[hh], &mut map_[hh], &sp);
                self.shift_value(d, &mut bm[hh], &mut mbm[hh], &tb);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "fs/coin", c);
        let tch = coin.fp();
        let (tau2, tau3): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| coin.fps(thd)).collect(), (0..h).map(|_| coin.fps(thd)).collect());
        // Open E = L - A (s < t), E' = P - A' (s <= t), and the sacrifice masks t A - A2, t A' - A3.
        let mut msg = Vec::with_capacity(4 * h * tt);
        for hh in 0..h {
            msg.extend((0..tt).map(|i| fp61_sub(l[hh].v[i], am[hh][i])));
            msg.extend((0..tt).map(|i| fp61_sub(p[hh].v[i], ap[hh][i])));
            msg.extend((0..tt).map(|i| fp61_sub(fp61_mul(tch, am[hh][i]), a2[hh][i])));
            msg.extend((0..tt).map(|i| fp61_sub(fp61_mul(tch, ap[hh][i]), a3[hh][i])));
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap());
        let opened = |blk: usize, hh: usize| -> Vec<u64> { (0..tt).map(|i| fp61_add(msg[(4 * hh + blk) * tt + i], th[(4 * hh + blk) * tt + i])).collect() };
        let e: Vec<Vec<u64>> = (0..h).map(|hh| opened(0, hh)).collect();
        let ep: Vec<Vec<u64>> = (0..h).map(|hh| opened(1, hh)).collect();
        let mut sres = 0u64;
        for hh in 0..h {
            self.record(d, &e[hh], &vsub(&l[hh].m, &mam[hh]));
            self.record(d, &ep[hh], &vsub(&p[hh].m, &map_[hh]));
            let (r2, r3) = (opened(2, hh), opened(3, hh));
            let rb2 = cprod(&r2, &bm[hh], false);
            let rb3 = cprod(&r3, &bm[hh], true);
            for i in 0..thd {
                let z2 = fp61_sub(fp61_sub(fp61_mul(tch, cm[hh][i]), c2[hh][i]), rb2[i]);
                let z3 = fp61_sub(fp61_sub(fp61_mul(tch, cpm[hh][i]), c3[hh][i]), rb3[i]);
                sres = fp61_add(sres, fp61_add(fp61_mul(tau2[hh][i], z2), fp61_mul(tau3[hh][i], z3)));
            }
        }
        self.record_zero(d, sres);
        let kk = self.kp(d);
        let mut f: Vec<Vec<u64>> = (0..h).map(|_| vec![0u64; thd]).collect();
        let up = 1u64 << fl;
        for ti in 0..t {
            let pre: Vec<(u64, u64)> = (0..h * hd)
                .map(|ij| {
                    let (hh, j) = (ij / hd, ij % hd);
                    let mut acc = cm[hh][ti * hd + j];
                    let mut macc = mcm[hh][ti * hd + j];
                    for si in 0..ti {
                        let (ev, av, fv, bv_) = (e[hh][ti * t + si], am[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                        let (mav, mbv) = (mam[hh][ti * t + si], mbm[hh][si * hd + j]);
                        let efv = fp61_mul(ev, fv);
                        acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                        macc = fp61_add(macc, fp61_add(fp61_add(fp61_mul(ev, mbv), fp61_mul(mav, fv)), fp61_mul(kk, efv)));
                        if lead {
                            acc = fp61_add(acc, efv);
                        }
                    }
                    (fp61_sub(fp61_mul(bv[hh].v[ti * hd + j], up), acc), fp61_sub(fp61_mul(bv[hh].m[ti * hd + j], up), macc))
                })
                .collect();
            let (pv, pm): (Vec<u64>, Vec<u64>) = pre.into_iter().unzip();
            let dt = self.trunc_v(&Au { v: pv, m: pm }, vb_delta, fl, true, Some(d));
            let mask = Au { v: (0..h * hd).map(|ij| bm[ij / hd][ti * hd + ij % hd]).collect(), m: (0..h * hd).map(|ij| mbm[ij / hd][ti * hd + ij % hd]).collect() };
            let fo = self.open_pair(d, &Au { v: vsub(&dt.v, &mask.v), m: vsub(&dt.m, &mask.m) }, "gdn_open");
            for ij in 0..h * hd {
                f[ij / hd][ti * hd + ij % hd] = fo[ij];
            }
        }
        let pre: Vec<(u64, u64)> = (0..h * thd)
            .map(|idx| {
                let (hh, r) = (idx / thd, idx % thd);
                let (ti, j) = (r / hd, r % hd);
                let mut acc = cpm[hh][r];
                let mut macc = mcp[hh][r];
                for si in 0..=ti {
                    let (ev, av, fv, bv_) = (ep[hh][ti * t + si], ap[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                    let (mav, mbv) = (map_[hh][ti * t + si], mbm[hh][si * hd + j]);
                    let efv = fp61_mul(ev, fv);
                    acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                    macc = fp61_add(macc, fp61_add(fp61_add(fp61_mul(ev, mbv), fp61_mul(mav, fv)), fp61_mul(kk, efv)));
                    if lead {
                        acc = fp61_add(acc, efv);
                    }
                }
                (acc, macc)
            })
            .collect();
        let (pv, pm): (Vec<u64>, Vec<u64>) = pre.into_iter().unzip();
        let out = self.trunc_v(&Au { v: pv, m: pm }, vb_core, sh_core, true, Some(d));
        (0..h).map(|hh| out.range(hh * thd..(hh + 1) * thd)).collect()
    }

    /// Send my share to the client.
    pub fn open_to_client(&mut self, tag: &str, frac: u32, x: &[u64]) {
        let mut msg = Vec::with_capacity(16 + tag.len() + 8 * x.len());
        msg.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        msg.extend_from_slice(tag.as_bytes());
        msg.extend_from_slice(&frac.to_le_bytes());
        msg.extend_from_slice(&enc_u64(x));
        self.net.client.send(&msg).expect("client send");
    }

    /// After the last flush: send the output's MAC shares and this custodian's two key parts
    /// `(Delta_{id+1}, Delta_{id+2})` to the client, which checks `sum m = Delta sum y`. Each `Delta_i` reaches the
    /// client from both of its holders.
    pub fn send_output_macs(&mut self, y: &Au) {
        let me = self.id;
        let m = &y.m;
        let mut msg = b"MACS".to_vec();
        msg.extend_from_slice(&self.dk[(me + 1) % 3].to_le_bytes());
        msg.extend_from_slice(&self.dk[(me + 2) % 3].to_le_bytes());
        msg.extend(enc_u64(m));
        self.net.client.send(&msg).expect("client send");
    }
}
