//! The Mode A primitives generic over the wire ring ([`super::ring`]): Beaver products with sacrifice, the hand-over
//! to a pair, matrix products, the gated-delta forward substitution, re-authentication of fresh shares, the client
//! input mask and output MACs, openings and zero tests. Only the default dealt path: the dealer-free (PCG) branches of
//! `mpc.rs` stay where they are, and every function here refuses `dealer_free`.
//!
//! At `R = Fp61` every function is today's `mpc.rs` primitive (same stream labels, draw order, message layout and
//! MAC-check stream), which the test `generic_primitives_at_fp61_are_byte_identical` checks value share by value
//! share, MAC share by MAC share, byte by byte and round by round. At `R = Zm` the two planes of every element travel in
//! the same message, so each primitive takes the rounds of its one-plane original, and every product tuple, sacrifice
//! and MAC check is one per plane under that plane's key.

use super::ring::{Arith, Aw, Ring, Zm};
use super::*;

/// `Delta` terms below are elements of the wire ring `R`; `E<R>` is its element type.
type E<R> = <R as Arith>::E;

/// Derive a fresh per-opening / per-input 32-byte seed from a custodian pair seed (one-way PRF; never reveals the pair seed or `Delta`).
pub(super) fn derive_pair_seed(pair_seed: &[u8; 32], domain: &[u8], ctr: u64) -> [u8; 32] {
    let mut inp = Vec::with_capacity(domain.len() + 40);
    inp.extend_from_slice(domain);
    inp.extend_from_slice(pair_seed);
    inp.extend_from_slice(&ctr.to_le_bytes());
    let mut out = [0u8; 32];
    dark_nonlin::turboshake::turboshake256(&inp, 0x1F, &mut out);
    out
}

/// Client side of pair-seeded masked input (`RHOS`) over ring `R`: receives each custodian's two per-input pair
/// seeds, verifies every pair seed agrees between its two holders and that no custodian injected an offset, and
/// broadcasts `x - rho` to all three custodians. Returns `Ok(rho_ok)` (`false` if a custodian lied in `RHOS`).
pub fn client_masked_input_r<R: Ring>(links: &mut [Link], x: &[E<R>]) -> Result<bool, String> {
    let n = x.len();
    let expect_len = 76 + R::BYTES;
    let mut msgs = Vec::with_capacity(3);
    for l in links.iter_mut() {
        let m = l.recv().map_err(|e| format!("CUSTODIAN_ABORT before the input mask: {e}"))?;
        if !m.starts_with(b"RHOS") || m.len() != expect_len {
            return Err(format!("CUSTODIAN_ABORT: malformed RHOS message ({} bytes, expected {expect_len})", m.len()));
        }
        msgs.push(m);
    }
    let ic = u64::from_le_bytes(msgs[0][4..12].try_into().unwrap());
    let ic_ok = msgs.iter().all(|m| u64::from_le_bytes(m[4..12].try_into().unwrap()) == ic);
    let s01_0 = &msgs[0][12..44];
    let s01_1 = &msgs[1][44..76];
    let s12_1 = &msgs[1][12..44];
    let s12_2 = &msgs[2][44..76];
    let s02_2 = &msgs[2][12..44];
    let s02_0 = &msgs[0][44..76];
    let seeds_ok = s01_0 == s01_1 && s12_1 == s12_2 && s02_2 == s02_0;
    let offs: Vec<E<R>> = msgs.iter().map(|m| R::dec(&m[76..])[0]).collect();
    let offs_zero = offs.iter().all(|&o| o == R::zero());
    let rho_ok = ic_ok && seeds_ok && offs_zero;
    let to32 = |s: &[u8]| -> [u8; 32] { s.try_into().unwrap() };
    let r01 = R::rands(&mut Stream::new(&to32(s01_0), "in/rho", ic), n);
    let r12 = R::rands(&mut Stream::new(&to32(s12_1), "in/rho", ic), n);
    let r02 = R::rands(&mut Stream::new(&to32(s02_2), "in/rho", ic), n);
    let mut pub_in: Vec<E<R>> = (0..n)
        .map(|i| {
            let rho = R::add(R::add(r01[i], r12[i]), r02[i]);
            R::sub(x[i], rho)
        })
        .collect();
    if n > 0 && !offs_zero {
        let shift = R::add(R::add(offs[0], offs[1]), offs[2]);
        pub_in[0] = R::sub(pub_in[0], shift);
    }
    let payload = R::enc(&pub_in);
    for l in links.iter_mut() {
        l.send(&payload).map_err(|e| e.to_string())?;
    }
    Ok(rho_ok)
}

/// Client side of zero-`Delta`-leak output authentication (`MAC2`) over ring `R`: verifies that every per-opening
/// pair mask seed agrees between its two holders, that both evaluators (`1` and `2`) opened the identical MAC-checked
/// masked output `u = y + r_01 + r_12 + r_02`, and that `u - r_01 - r_12 - r_02 == y_obs`. Global `Delta` is NEVER
/// sent to the client.
pub fn client_verify_output_macs_r<R: Ring>(y_obs: &[E<R>], macs: &[Vec<u8>]) -> bool {
    if macs.len() != 3 || y_obs.is_empty() {
        return false;
    }
    let u_bytes = y_obs.len() * R::BYTES;
    if macs[0].len() != 76 || macs[1].len() != 76 + u_bytes || macs[2].len() != 76 + u_bytes {
        return false;
    }
    if !macs.iter().all(|m| m.starts_with(b"MAC2")) {
        return false;
    }
    let oc = u64::from_le_bytes(macs[0][4..12].try_into().unwrap());
    if macs.iter().any(|m| u64::from_le_bytes(m[4..12].try_into().unwrap()) != oc) {
        return false;
    }
    let s01 = &macs[0][12..44];
    let s12 = &macs[1][12..44];
    let s02 = &macs[2][12..44];
    if s01 != &macs[1][44..76] || s12 != &macs[2][44..76] || s02 != &macs[0][44..76] {
        return false;
    }
    if &macs[1][76..] != &macs[2][76..] {
        return false;
    }
    let u = match std::panic::catch_unwind(|| R::dec(&macs[1][76..])) {
        Ok(v) if v.len() == y_obs.len() => v,
        _ => return false,
    };
    let to32 = |s: &[u8]| -> [u8; 32] { s.try_into().unwrap() };
    let r01 = R::rands(&mut Stream::new(&to32(s01), "out/r", oc), y_obs.len());
    let r12 = R::rands(&mut Stream::new(&to32(s12), "out/r", oc), y_obs.len());
    let r02 = R::rands(&mut Stream::new(&to32(s02), "out/r", oc), y_obs.len());
    (0..y_obs.len()).all(|i| {
        let r = R::add(R::add(r01[i], r12[i]), r02[i]);
        R::sub(u[i], r) == y_obs[i]
    })
}

impl Party {
    /// `Delta_i` in ring `R` (`i != id`).
    pub fn key_r<R: Ring>(&self, i: usize) -> E<R> {
        R::key_part(self, i)
    }

    /// This custodian's term of the additive key split `Delta = sum_p Delta_{p+1}` ([`Party::kappa`]).
    fn kappa_r<R: Ring>(&self) -> E<R> {
        R::key_part(self, (self.id + 1) % 3)
    }

    /// [`Party::kp`] in ring `R`.
    fn kp_r<R: Ring>(&self, d: usize) -> E<R> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            R::add(R::key_part(self, d), R::key_part(self, b))
        } else {
            assert_eq!(self.id, b);
            R::key_part(self, a)
        }
    }

    /// [`Party::record`] in ring `R`: the MAC residuals `m - k w` of an opening, then the opened values.
    pub fn record_r<R: Ring>(&mut self, d: usize, w: &[E<R>], mw: &[E<R>]) {
        assert_eq!(w.len(), mw.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let k = self.kp_r::<R>(d);
        let neg = self.id == b;
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        let res: Vec<E<R>> = w
            .iter()
            .zip(mw)
            .map(|(&x, &m)| {
                let v = R::sub(m, R::mul(k, x));
                if neg { R::neg(v) } else { v }
            })
            .collect();
        let s = &mut self.sig[other];
        R::words(&res, s);
        if echo {
            R::words(w, s);
        }
    }

    /// [`Party::record_test`] in ring `R`: a value that must be zero, by its MAC shares.
    fn record_test_r<R: Ring>(&mut self, d: usize, mw: &[E<R>]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let neg = self.id == b;
        let v: Vec<E<R>> = mw.iter().map(|&m| if neg { R::neg(m) } else { m }).collect();
        R::words(&v, &mut self.sig[other]);
    }

    /// [`Party::record_zero`] in ring `R`: this side's share of a sacrifice residual.
    fn record_zero_r<R: Ring>(&mut self, d: usize, z: E<R>) {
        self.sacrificed += 1;
        if !self.checks.sacrifice {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        R::words(&[if self.id == b { R::neg(z) } else { z }], &mut self.sig[other]);
    }

    /// [`Party::mac_corr`] in ring `R`: dealer-side shares of `(Delta_a + Delta_b) full` for `b`, given `a`'s mask `mu`.
    fn mac_corr_r<R: Ring>(&self, a: usize, b: usize, full: &[E<R>], mu: &[E<R>]) -> Vec<E<R>> {
        self.dealt_elements.fetch_add(full.len() as u64, std::sync::atomic::Ordering::Relaxed);
        let kd = R::add(R::key_part(self, a), R::key_part(self, b));
        full.iter().zip(mu).map(|(&x, &u)| R::sub(R::mul(kd, x), u)).collect()
    }

    /// [`Party::mac_of`] in ring `R`.
    fn mac_of_r<R: Ring>(&self, d: usize, base: &[E<R>], share: &[E<R>]) -> Vec<E<R>> {
        let k = R::key_part(self, d);
        base.iter().zip(share).map(|(&u, &s)| R::add(u, R::mul(k, s))).collect()
    }

    /// [`Party::hand_msg`] in ring `R`.
    fn hand_msg_r<R: Ring>(&self, b: usize, hc: u64, parts: &[&[E<R>]]) -> Vec<u8> {
        let mut s = Stream::new(&self.pair[b], "hand/pad", hc);
        let mut msg = Vec::new();
        for p in parts {
            msg.extend(R::enc(&R::vsub(p, &R::rands(&mut s, p.len()))));
        }
        msg
    }

    /// [`Party::hand_recv_b`] in ring `R`.
    fn hand_recv_b_r<R: Ring>(&self, d: usize, hc: u64, parts: &mut [&mut Vec<E<R>>]) {
        let mut s = Stream::new(&self.pair[d], "hand/pad", hc);
        for p in parts.iter_mut() {
            let k = R::rands(&mut s, p.len());
            **p = R::vadd(p, &k);
        }
    }

    fn assert_dealt(&self, what: &str) {
        assert!(!self.dealer_free, "{what}: the ring-generic primitives implement the dealt path only (--dealer-free stays on the Fp61 code)");
    }

    // --------------------------------------------------------------------------------------------------
    // Fresh shares, client input and output
    // --------------------------------------------------------------------------------------------------

    /// [`Party::input_mask_share`] in ring `R`.
    pub fn input_mask_share_r<R: Ring>(&self, n: usize) -> Vec<E<R>> {
        self.input_mask_share_at_r::<R>(n, 0)
    }

    /// The input-mask contribution of generation step `step` (a fresh `rho` per step; step 0 is
    /// [`Party::input_mask_share_r`]'s).
    pub fn input_mask_share_at_r<R: Ring>(&self, n: usize, step: u64) -> Vec<E<R>> {
        R::rands(&mut Stream::new(&self.own, "client-input/rho", u64::MAX - step), n)
    }

    /// [`Party::add_public_vec`] in ring `R`.
    pub fn add_public_vec_r<R: Ring>(&self, x: &Aw<R>, c: &[E<R>]) -> Aw<R> {
        let k = self.kappa_r::<R>();
        Aw { v: x.v.iter().zip(c).map(|(&v, &ci)| if self.id == 0 { R::add(v, ci) } else { v }).collect(), m: x.m.iter().zip(c).map(|(&m, &ci)| R::add(m, R::mul(k, ci))).collect() }
    }

    /// [`Party::add_const`] in ring `R`.
    pub fn add_const_r<R: Ring>(&self, x: &Aw<R>, c: E<R>) -> Aw<R> {
        let kc = R::mul(self.kappa_r::<R>(), c);
        Aw { v: x.v.iter().map(|&v| if self.id == 0 { R::add(v, c) } else { v }).collect(), m: x.m.iter().map(|&m| R::add(m, kc)).collect() }
    }

    /// [`Party::auth3`] in ring `R`: authenticate arbitrary 3-way additive shares in one round.
    pub fn auth3_r<R: Ring>(&mut self, x: &[E<R>]) -> Aw<R> {
        let n = x.len();
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let rho_me = R::rands(&mut Stream::new(&self.pair[pv], "auth3/rho", c), n);
        let rho_nx = R::rands(&mut Stream::new(&self.pair[nx], "auth3/rho", c), n);
        let mut send = R::vsub(x, &rho_me);
        if self.fire("input_auth") {
            send[0] = R::add(send[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let u = R::dec(&self.net.exchange(vec![(nx, R::enc(&send))], &[pv], Traffic::Online).pop().unwrap());
        assert_eq!(u.len(), n, "auth3: malformed share message");
        let (kn, kp) = (R::key_part(self, nx), R::key_part(self, pv));
        let kx = R::add(kn, kp);
        let m = (0..n).map(|i| R::add(R::add(R::mul(kx, x[i]), R::mul(kp, u[i])), R::mul(kn, rho_nx[i]))).collect();
        self.reauthed += n as u64;
        Aw { v: x.to_vec(), m }
    }

    /// [`Party::open_to_client`] in ring `R`: tag, scale, then this custodian's value shares ([`Ring::enc`]).
    pub fn open_to_client_r<R: Ring>(&mut self, tag: &str, frac: u32, x: &[E<R>]) {
        let mut msg = Vec::with_capacity(16 + tag.len() + R::BYTES * x.len());
        msg.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        msg.extend_from_slice(tag.as_bytes());
        msg.extend_from_slice(&frac.to_le_bytes());
        msg.extend_from_slice(&R::enc(x));
        self.net.client.send(&msg).expect("client send");
    }

    /// Locally authenticate a vector `vals` known to pair `{i, j}` in ring `R` (0 rounds, 0 bytes).
    pub fn pair_value_r<R: Ring>(&self, i: usize, j: usize, vals: &[E<R>]) -> Aw<R> {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let n = vals.len();
        let me = self.id;
        if me == k {
            return Aw::zeros(n);
        }
        let c = if me == i { R::add(R::key_part(self, j), R::key_part(self, k)) } else { R::key_part(self, i) };
        let v = if me == i { vals.to_vec() } else { vec![R::zero(); n] };
        let m = vals.iter().map(|&x| R::mul(c, x)).collect();
        Aw { v, m }
    }

    /// Custodian side of pair-seeded masked client input (`RHOS`) over ring `R`: derives fresh per-input pair mask
    /// seeds, locally authenticates `[rho] = [r_01] + [r_12] + [r_02]` (0 custodian rounds), sends each custodian's
    /// two pair seeds to the client (`RHOS`), receives `pub_in = x - rho`, and returns `[x] = [rho] + pub_in`.
    /// No custodian holds an unauthenticated share of `x`, and `Delta` is never exposed.
    pub fn recv_masked_input_r<R: Ring>(&mut self, n: usize, tag: &str) -> Result<Aw<R>, String> {
        let ic = self.call;
        self.call += 1;
        let me = self.id;
        let dom = format!("bonsai3proc/in-mask-seed/v1/{tag}");
        let tamper_auth = self.fire("input_auth");
        let mut rsum = Aw::<R>::zeros(n);
        let mut s_next = [0u8; 32];
        let mut s_prev = [0u8; 32];
        for (i, j) in [(0usize, 1usize), (1, 2), (0, 2)] {
            if me == i || me == j {
                let peer = if me == i { j } else { i };
                let s = derive_pair_seed(&self.pair[peer], dom.as_bytes(), ic);
                if peer == (me + 1) % 3 {
                    s_next = s;
                } else {
                    s_prev = s;
                }
                let mut r = R::rands(&mut Stream::new(&s, "in/rho", ic), n);
                if tamper_auth && peer == (me + 1) % 3 && n > 0 {
                    r[0] = R::add(r[0], R::from_i128(TAMPER_DELTA as i128));
                }
                rsum = rsum.add(&self.pair_value_r::<R>(i, j, &r));
            }
        }
        let off0 = if n > 0 && self.fire("input_rho") { R::from_i128(TAMPER_DELTA as i128) } else { R::zero() };
        let mut rmsg = b"RHOS".to_vec();
        rmsg.extend_from_slice(&ic.to_le_bytes());
        rmsg.extend_from_slice(&s_next);
        rmsg.extend_from_slice(&s_prev);
        rmsg.extend(R::enc(&[off0]));
        self.net.client.send(&rmsg).map_err(|e| e.to_string())?;
        let pub_in = R::dec(&self.net.client.recv().map_err(|e| e.to_string())?);
        if pub_in.len() != n {
            return Err(format!("client sent masked input of {} elements, expected {n}", pub_in.len()));
        }
        self.reauthed += n as u64;
        Ok(self.add_public_vec_r::<R>(&rsum, &pub_in))
    }

    /// Zero-`Delta`-leak output authentication in ring `R` (`MAC2`): masks `[y]` with fresh per-opening pair-seeded
    /// pads `[r] = [r_01] + [r_12] + [r_02]`, opens `u = y + r` to evaluators `{1, 2}` (uniformly hiding `y` from
    /// every custodian), checks `u`'s MAC between `{1, 2}` under the secret global `Delta` (in an isolated digest
    /// exchange so `Delta` stays 100% secret forever across all steps `0..N`), and sends `(oc, s_next, s_prev, u)`
    /// to the client.
    pub fn send_output_macs_r<R: Ring>(&mut self, y: &Aw<R>) {
        let n = y.len();
        let oc = self.call;
        self.call += 1;
        let me = self.id;
        let mut rsum = Aw::<R>::zeros(n);
        let mut s_next = [0u8; 32];
        let mut s_prev = [0u8; 32];
        for (i, j) in [(0usize, 1usize), (1, 2), (0, 2)] {
            if me == i || me == j {
                let peer = if me == i { j } else { i };
                let s = derive_pair_seed(&self.pair[peer], b"bonsai3proc/out-mask-seed/v1", oc);
                if peer == (me + 1) % 3 {
                    s_next = s;
                } else {
                    s_prev = s;
                }
                let r = R::rands(&mut Stream::new(&s, "out/r", oc), n);
                rsum = rsum.add(&self.pair_value_r::<R>(i, j, &r));
            }
        }
        let masked = y.add(&rsum);
        let (u, mu) = self.open_any_r::<R>(0, &masked, "output_open");
        if me != 0 {
            self.mac_checked += n as u64;
            if self.checks.mac {
                let other = if me == 1 { 2 } else { 1 };
                let k = self.kp_r::<R>(0);
                let neg = me == 2;
                let res: Vec<E<R>> = u
                    .iter()
                    .zip(&mu)
                    .map(|(&x, &m)| {
                        let v = R::sub(m, R::mul(k, x));
                        if neg { R::neg(v) } else { v }
                    })
                    .collect();
                let mut words = Vec::with_capacity(2 * n * (R::BYTES / 8));
                R::words(&res, &mut words);
                R::words(&u, &mut words);
                let labelled = self.checks.digest_labels;
                let digest = |from_id: usize, to_id: usize| -> [u8; 32] {
                    let mut inp = Vec::with_capacity(48 + 8 * words.len());
                    if labelled {
                        inp.extend_from_slice(b"bonsai3proc/out-mac/v2");
                        inp.extend_from_slice(&[from_id as u8, to_id as u8]);
                    } else {
                        inp.extend_from_slice(b"bonsai3proc/out-mac/v1");
                        inp.extend_from_slice(&[from_id.min(to_id) as u8, from_id.max(to_id) as u8]);
                    }
                    inp.extend_from_slice(&oc.to_le_bytes());
                    inp.extend_from_slice(&(words.len() as u64).to_le_bytes());
                    inp.extend_from_slice(&enc_u64(&words));
                    let mut h = [0u8; 32];
                    turboshake128(&inp, 0x1F, &mut h);
                    h
                };
                let mine = digest(me, other).to_vec();
                let expect = digest(other, me);
                let got = if self.echo_digests {
                    let g = self.net.exchange(Vec::new(), &[other], Traffic::Online).pop().unwrap();
                    self.net.exchange(vec![(other, g.clone())], &[], Traffic::Online);
                    g
                } else {
                    self.net.exchange(vec![(other, mine)], &[other], Traffic::Online).pop().unwrap()
                };
                if !self.echo_digests {
                    assert_eq!(&expect[..], &got[..], "custodian {me}: MAC check with custodian {other} failed (stage {}, output_mac {oc})", self.net.stage);
                }
            }
        }
        let mut msg = b"MAC2".to_vec();
        msg.extend_from_slice(&oc.to_le_bytes());
        msg.extend_from_slice(&s_next);
        msg.extend_from_slice(&s_prev);
        if me != 0 {
            msg.extend(R::enc(&u));
        }
        self.net.client.send(&msg).expect("client send");
    }

    // --------------------------------------------------------------------------------------------------
    // Openings and zero tests
    // --------------------------------------------------------------------------------------------------

    /// [`Party::open_pair`] in ring `R`: opening of `w` held 2-of-2 by `d`'s evaluators (`d` passes zeros), MAC-checked.
    pub fn open_pair_r<R: Ring>(&mut self, d: usize, w: &Aw<R>, tclass: &str) -> Vec<E<R>> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            return Vec::new();
        }
        let other = if me == a { b } else { a };
        let mut mine = w.v.clone();
        if me == a && self.fire(tclass) {
            mine[0] = R::add(mine[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let th = R::dec(&self.net.exchange(vec![(other, R::enc(&mine))], &[other], Traffic::Online).pop().unwrap());
        assert_eq!(th.len(), mine.len(), "open_pair: malformed half");
        let o = R::vadd(&mine, &th);
        self.record_r::<R>(d, &o, &w.m);
        o
    }

    /// Opening of `x` under any sharing between `d`'s evaluators in one round, `d`'s shares folded in through padded
    /// hand-overs (`open_masked`, `open2`): `d` sends `x_d - k_b` and `m_d - kappa` to `a`, `x_d - k_a` to `b`; each
    /// evaluator adds its pad `k` (shared with `d`) to the half it sends the other, and `b` adds `kappa`. Neither
    /// evaluator sees `d`'s raw share. Returns the opened values and this side's MAC shares of them at `a`/`b` (the
    /// caller records them), empty vectors at `d`.
    pub fn open_any_r<R: Ring>(&mut self, d: usize, x: &Aw<R>, tclass: &str) -> (Vec<E<R>>, Vec<E<R>>) {
        let n = x.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let hc = self.next_hand();
        if me == d {
            let ka = R::rands(&mut Stream::new(&self.pair[a], "omr/k", hc), n);
            let kb = R::rands(&mut Stream::new(&self.pair[b], "omr/k", hc), n);
            let kappa = R::rands(&mut Stream::new(&self.pair[b], "omr/kappa", hc), n);
            let mut to_a = R::enc(&R::vsub(&x.v, &kb));
            to_a.extend(R::enc(&R::vsub(&x.m, &kappa)));
            let to_b = R::enc(&R::vsub(&x.v, &ka));
            self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            return (Vec::new(), Vec::new());
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let kme = R::rands(&mut Stream::new(&self.pair[d], "omr/k", hc), n);
        let mut mine = x.v.clone();
        if lead && self.fire(tclass) {
            mine[0] = R::add(mine[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let r = self.net.exchange(vec![(other, R::enc(&R::vadd(&mine, &kme)))], &[d, other], Traffic::Online);
        let (fd, th) = (R::dec(&r[0]), R::dec(&r[1]));
        assert_eq!(th.len(), n, "open_any: malformed half");
        assert_eq!(fd.len(), if lead { 2 * n } else { n }, "open_any: malformed hand-over");
        let opened: Vec<E<R>> = (0..n).map(|i| R::add(R::add(mine[i], th[i]), fd[i])).collect();
        let mz = if lead { R::vadd(&x.m, &fd[n..]) } else { R::vadd(&x.m, &R::rands(&mut Stream::new(&self.pair[d], "omr/kappa", hc), n)) };
        (opened, mz)
    }

    /// [`Party::zero_test`] in ring `R`: the call's dealer hands its MAC share to `a`, and the pair appends its MAC
    /// shares to the stream as an opening of `0`.
    pub fn zero_test_r<R: Ring>(&mut self, w: &Aw<R>) {
        let (_c, d, a, _b) = self.begin(None);
        let me = self.id;
        if me == d {
            self.net.exchange(vec![(a, R::enc(&w.m))], &[], Traffic::Online);
            return;
        }
        let mut m = w.m.clone();
        if me == a {
            let md = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            assert_eq!(md.len(), m.len(), "zero_test: malformed MAC share");
            m = R::vadd(&m, &md);
        }
        self.record_test_r::<R>(d, &m);
    }

    // --------------------------------------------------------------------------------------------------
    // Beaver products (dealt MACs + sacrifice)
    // --------------------------------------------------------------------------------------------------

    /// [`Party::mul_map`] in ring `R`.
    pub fn mul_map_r<R: Ring>(&mut self, x: &Aw<R>, y: &Aw<R>, map: &[u32]) -> Aw<R> {
        self.mul_map_at_r(x, y, map, None)
    }

    /// [`Party::mul_map_at`] in ring `R`, dealt path: `z_i = x_i y_map(i)` from a dealer triple with dealt MACs,
    /// sacrificed against `(alpha_2, alpha_2 beta)` under the evaluator pair's coin. Pair-held output.
    pub fn mul_map_at_r<R: Ring>(&mut self, x: &Aw<R>, y: &Aw<R>, map: &[u32], dealer: Option<usize>) -> Aw<R> {
        self.assert_dealt("mul_map_at_r");
        let (n, m) = (x.len(), y.len());
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(dealer);
        let me = self.id;
        let hc = self.next_hand();
        let delta = R::from_i128(TAMPER_DELTA as i128);
        if me == d {
            let mut sa = self.ps(a, "mul/a", c);
            let mut sb = self.ps(b, "mul/b", c);
            let (aa, ba, ga) = (R::rands(&mut sa, n), R::rands(&mut sa, m), R::rands(&mut sa, n));
            let (ab, bbv) = (R::rands(&mut sb, n), R::rands(&mut sb, m));
            let al = R::vadd(&aa, &ab);
            let be = R::vadd(&ba, &bbv);
            let gam: Vec<E<R>> = (0..n).map(|i| R::mul(al[i], be[map[i] as usize])).collect();
            let mut gb = R::vsub(&gam, &ga);
            let mut s2a = self.ps(a, "mul/s", c);
            let (a2a, g2a) = (R::rands(&mut s2a, n), R::rands(&mut s2a, n));
            let a2b = R::rands(&mut self.ps(b, "mul/s", c), n);
            let g2b: Vec<E<R>> = (0..n).map(|i| R::sub(R::mul(R::add(a2a[i], a2b[i]), be[map[i] as usize]), g2a[i])).collect();
            let mut mu = self.ps(a, "mul/mac", c);
            let mut cm = self.mac_corr_r::<R>(a, b, &al, &R::rands(&mut mu, n));
            cm.extend(self.mac_corr_r::<R>(a, b, &be, &R::rands(&mut mu, m)));
            cm.extend(self.mac_corr_r::<R>(a, b, &gam, &R::rands(&mut mu, n)));
            if self.fire("mul_triple") {
                // gamma + delta with a consistent MAC: only the sacrifice can see it.
                gb[0] = R::add(gb[0], delta);
                cm[n + m] = R::add(cm[n + m], R::mul(R::add(R::key_part(self, a), R::key_part(self, b)), delta));
            }
            if self.fire("mac_corr") {
                cm[0] = R::add(cm[0], R::from_i128(1));
            }
            let mut off = R::enc(&gb);
            off.extend(R::enc(&cm));
            off.extend(R::enc(&g2b));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let msg = self.hand_msg_r::<R>(b, hc, &[&x.v, &x.m, &y.v, &y.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Aw::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "mul/a" } else { "mul/b" }, c);
        let (al, be) = (R::rands(&mut s, n), R::rands(&mut s, m));
        let mut s2 = self.ps(d, "mul/s", c);
        let a2 = R::rands(&mut s2, n);
        let (ga, ua, ub, ug, g2) = if lead {
            let ga = R::rands(&mut s, n);
            let g2 = R::rands(&mut s2, n);
            let mut mu = self.ps(d, "mul/mac", c);
            (ga, R::rands(&mut mu, n), R::rands(&mut mu, m), R::rands(&mut mu, n), g2)
        } else {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), 4 * n + m);
            (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..2 * n + m].to_vec(), v[2 * n + m..3 * n + m].to_vec(), v[3 * n + m..].to_vec())
        };
        let (mal, mbe, mga) = (self.mac_of_r::<R>(d, &ua, &al), self.mac_of_r::<R>(d, &ub, &be), self.mac_of_r::<R>(d, &ug, &ga));
        let (mut xv, mut xm, mut yv, mut ym) = (x.v.clone(), x.m.clone(), y.v.clone(), y.m.clone());
        if !lead {
            self.hand_recv_b_r::<R>(d, hc, &mut [&mut xv, &mut xm, &mut yv, &mut ym]);
        }
        if lead {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            assert_eq!(v.len(), 2 * n + 2 * m, "mul_map: malformed hand-over");
            for i in 0..n {
                xv[i] = R::add(xv[i], v[i]);
                xm[i] = R::add(xm[i], v[n + i]);
            }
            for j in 0..m {
                yv[j] = R::add(yv[j], v[2 * n + j]);
                ym[j] = R::add(ym[j], v[2 * n + m + j]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "mul/coin", c);
        let tch = R::rand(&mut coin);
        let tau = R::rands(&mut coin, n);
        let mut ef = R::vsub(&xv, &al);
        ef.extend(R::vsub(&yv, &be));
        ef.extend((0..n).map(|i| R::sub(R::mul(tch, al[i]), a2[i])));
        if lead && self.fire("mul_open") {
            ef[0] = R::add(ef[0], delta);
        }
        let th = R::dec(&self.net.exchange(vec![(other, R::enc(&ef))], &[other], Traffic::Online).pop().unwrap());
        assert_eq!(th.len(), ef.len(), "mul_map: malformed opening half");
        let e: Vec<E<R>> = (0..n).map(|i| R::add(ef[i], th[i])).collect();
        let f: Vec<E<R>> = (0..m).map(|j| R::add(ef[n + j], th[n + j])).collect();
        self.record_r::<R>(d, &e, &R::vsub(&xm, &mal));
        self.record_r::<R>(d, &f, &R::vsub(&ym, &mbe));
        let rho: Vec<E<R>> = (0..n).map(|i| R::add(ef[n + m + i], th[n + m + i])).collect();
        let mut sres = R::zero();
        for i in 0..n {
            let r = R::sub(R::sub(R::mul(tch, ga[i]), g2[i]), R::mul(rho[i], be[map[i] as usize]));
            sres = R::add(sres, R::mul(tau[i], r));
        }
        self.record_zero_r::<R>(d, sres);
        let k = self.kp_r::<R>(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let j = map[i] as usize;
            let ee = R::mul(e[i], f[j]);
            let mut zv = R::add(ga[i], R::add(R::mul(e[i], be[j]), R::mul(f[j], al[i])));
            if lead {
                zv = R::add(zv, ee);
            }
            z.push(zv);
            mz.push(R::add(R::add(mga[i], R::mul(k, ee)), R::add(R::mul(e[i], mbe[j]), R::mul(f[j], mal[i]))));
        }
        if lead && self.fire("mul_out") {
            z[0] = R::add(z[0], delta);
        }
        Aw { v: z, m: mz }
    }

    /// [`Party::mul`] in ring `R`.
    pub fn mul_r<R: Ring>(&mut self, x: &Aw<R>, y: &Aw<R>) -> Aw<R> {
        let map: Vec<u32> = (0..x.len() as u32).collect();
        self.mul_map_r(x, y, &map)
    }

    /// [`Party::mul_rows`] in ring `R`: `x_i y_(i / group)`.
    pub fn mul_rows_r<R: Ring>(&mut self, x: &Aw<R>, y: &Aw<R>, group: usize) -> Aw<R> {
        let map: Vec<u32> = (0..x.len()).map(|i| (i / group) as u32).collect();
        self.mul_map_r(x, y, &map)
    }

    /// [`Party::square`] in ring `R`, dealt path: `x_i^2` from `(alpha, alpha^2)`, sacrificed against
    /// `(alpha', alpha alpha')`. Deviations: `sq_triple` (`alpha^2 + delta`, consistent MAC), `sq_open` (a wrong share
    /// of `e`), `sq_mac_corr` (a wrong MAC correction), `square_out`.
    pub fn square_r<R: Ring>(&mut self, x: &Aw<R>) -> Aw<R> {
        self.assert_dealt("square_r");
        let n = x.len();
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let hc = self.next_hand();
        let delta = R::from_i128(TAMPER_DELTA as i128);
        if me == d {
            let mut sa = self.ps(a, "sq/a", c);
            let mut sb = self.ps(b, "sq/b", c);
            let aa = R::rands(&mut sa, n);
            let qa = R::rands(&mut sa, n);
            let ab = R::rands(&mut sb, n);
            let al = R::vadd(&aa, &ab);
            let q: Vec<E<R>> = al.iter().map(|&v| R::mul(v, v)).collect();
            let mut qb = R::vsub(&q, &qa);
            let mut s2a = self.ps(a, "sq/s", c);
            let (a2a, wa) = (R::rands(&mut s2a, n), R::rands(&mut s2a, n));
            let a2b = R::rands(&mut self.ps(b, "sq/s", c), n);
            let wb: Vec<E<R>> = (0..n).map(|i| R::sub(R::mul(al[i], R::add(a2a[i], a2b[i])), wa[i])).collect();
            let mut mu = self.ps(a, "sq/mac", c);
            let mut cm = self.mac_corr_r::<R>(a, b, &al, &R::rands(&mut mu, n));
            cm.extend(self.mac_corr_r::<R>(a, b, &q, &R::rands(&mut mu, n)));
            if self.fire("sq_triple") {
                qb[0] = R::add(qb[0], delta);
                cm[n] = R::add(cm[n], R::mul(R::add(R::key_part(self, a), R::key_part(self, b)), delta));
            }
            if self.fire("sq_mac_corr") {
                cm[0] = R::add(cm[0], R::from_i128(1));
            }
            let mut off = R::enc(&qb);
            off.extend(R::enc(&cm));
            off.extend(R::enc(&wb));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            let msg = self.hand_msg_r::<R>(b, hc, &[&x.v, &x.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return Aw::zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "sq/a" } else { "sq/b" }, c);
        let al = R::rands(&mut s, n);
        let mut s2 = self.ps(d, "sq/s", c);
        let a2 = R::rands(&mut s2, n);
        let (qs, ua, uq, w) = if lead {
            let q = R::rands(&mut s, n);
            let w = R::rands(&mut s2, n);
            let mut mu = self.ps(d, "sq/mac", c);
            (q, R::rands(&mut mu, n), R::rands(&mut mu, n), w)
        } else {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), 4 * n);
            (v[..n].to_vec(), v[n..2 * n].to_vec(), v[2 * n..3 * n].to_vec(), v[3 * n..].to_vec())
        };
        let (mal, mq) = (self.mac_of_r::<R>(d, &ua, &al), self.mac_of_r::<R>(d, &uq, &qs));
        let (mut xs, mut xm) = (x.v.clone(), x.m.clone());
        if !lead {
            self.hand_recv_b_r::<R>(d, hc, &mut [&mut xs, &mut xm]);
        }
        if lead {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            assert_eq!(v.len(), 2 * n, "square: malformed hand-over");
            for i in 0..n {
                xs[i] = R::add(xs[i], v[i]);
                xm[i] = R::add(xm[i], v[n + i]);
            }
        }
        let mut coin = Stream::new(&self.pair[other], "sq/coin", c);
        let tch = R::rand(&mut coin);
        let tau = R::rands(&mut coin, n);
        let mut em = R::vsub(&xs, &al);
        em.extend((0..n).map(|i| R::sub(R::mul(tch, al[i]), a2[i])));
        if lead && self.fire("sq_open") {
            em[0] = R::add(em[0], delta);
        }
        let th = R::dec(&self.net.exchange(vec![(other, R::enc(&em))], &[other], Traffic::Online).pop().unwrap());
        assert_eq!(th.len(), em.len(), "square: malformed opening half");
        let e: Vec<E<R>> = (0..n).map(|i| R::add(em[i], th[i])).collect();
        self.record_r::<R>(d, &e, &R::vsub(&xm, &mal));
        let rho: Vec<E<R>> = (0..n).map(|i| R::add(em[n + i], th[n + i])).collect();
        let mut sres = R::zero();
        for i in 0..n {
            let r = R::sub(R::sub(R::mul(tch, qs[i]), w[i]), R::mul(rho[i], al[i]));
            sres = R::add(sres, R::mul(tau[i], r));
        }
        self.record_zero_r::<R>(d, sres);
        let k = self.kp_r::<R>(d);
        let mut z = Vec::with_capacity(n);
        let mut mz = Vec::with_capacity(n);
        for i in 0..n {
            let e2 = R::mul(e[i], e[i]);
            let ee = R::add(e[i], e[i]);
            let mut zv = R::add(qs[i], R::mul(ee, al[i]));
            if lead {
                zv = R::add(zv, e2);
            }
            z.push(zv);
            mz.push(R::add(R::add(mq[i], R::mul(ee, mal[i])), R::mul(k, e2)));
        }
        if lead && self.fire("square_out") {
            z[0] = R::add(z[0], delta);
        }
        Aw { v: z, m: mz }
    }

    /// [`Party::to_pair`] in ring `R`: `d` hands its value and MAC shares to `a`, padded (one online message).
    pub fn to_pair_r<R: Ring>(&mut self, x: &Aw<R>, d: usize) -> Aw<R> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let n = x.len();
        let hc = self.next_hand();
        if me == d {
            let mut v = x.v.clone();
            if self.fire("to_pair") {
                v[0] = R::add(v[0], R::from_i128(TAMPER_DELTA as i128));
            }
            let msg = self.hand_msg_r::<R>(b, hc, &[&v, &x.m]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            Aw::zeros(n)
        } else if me == a {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            assert_eq!(v.len(), 2 * n, "to_pair: malformed hand-over");
            Aw { v: R::vadd(&x.v, &v[..n]), m: R::vadd(&x.m, &v[n..]) }
        } else {
            let (mut v, mut m) = (x.v.clone(), x.m.clone());
            self.hand_recv_b_r::<R>(d, hc, &mut [&mut v, &mut m]);
            Aw { v, m }
        }
    }

    /// [`Party::matmul_pair`] in ring `R`, dealt path: batched `X_h (m x k) Y_h (k x n)` with dealer `d`, inputs pair-held
    /// by `a`, `b`; `gram` reuses `X`'s mask for `Y = X^T`. Each `(A, B, C)` sacrificed against `(A', B, A' B)`.
    /// Deviations: `mm_triple` (`C + delta`, consistent MAC), `matmul_open`, `mm_mac_corr`.
    #[allow(clippy::too_many_arguments)]
    pub fn matmul_pair_r<R: Ring>(&mut self, d: usize, xs: &[Aw<R>], ys: &[Aw<R>], m: usize, k: usize, n: usize, gram: bool) -> Vec<Aw<R>> {
        self.assert_dealt("matmul_pair_r");
        let h = xs.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let gen = |s: &mut Stream| -> (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) {
            let am: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(s, m * k)).collect();
            let bm: Vec<Vec<E<R>>> = if gram { Vec::new() } else { (0..h).map(|_| R::rands(s, k * n)).collect() };
            (am, bm)
        };
        let matmul = |x: &[E<R>], y: &[E<R>], ytrans: bool| -> Vec<E<R>> { matmul_r::<R>(x, y, m, k, n, ytrans) };
        if me == d {
            assert!(xs.iter().chain(ys.iter()).all(Aw::is_zero), "matmul_pair: inputs not pair-held");
            let mut sa = self.ps(a, "mm/a", c);
            let mut sb = self.ps(b, "mm/b", c);
            let (aa, ba) = gen(&mut sa);
            let ca: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sa, m * n)).collect();
            let (ab, bb) = gen(&mut sb);
            let mut s2a = self.ps(a, "mm/s", c);
            let a2a: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2a, m * k)).collect();
            let c2a: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2a, m * n)).collect();
            let mut s2b = self.ps(b, "mm/s", c);
            let a2b: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2b, m * k)).collect();
            let mut mu = self.ps(a, "mm/mac", c);
            let mut corr = Vec::new();
            let mut macs = Vec::new();
            let mut sac = Vec::new();
            for hh in 0..h {
                let am = R::vadd(&aa[hh], &ab[hh]);
                let bm: Vec<E<R>> = if gram { Vec::new() } else { R::vadd(&ba[hh], &bb[hh]) };
                let cfull = if gram { matmul(&am, &am, true) } else { matmul(&am, &bm, false) };
                corr.extend(R::vsub(&cfull, &ca[hh]));
                macs.extend(self.mac_corr_r::<R>(a, b, &am, &R::rands(&mut mu, m * k)));
                if !gram {
                    macs.extend(self.mac_corr_r::<R>(a, b, &bm, &R::rands(&mut mu, k * n)));
                }
                macs.extend(self.mac_corr_r::<R>(a, b, &cfull, &R::rands(&mut mu, m * n)));
                let a2 = R::vadd(&a2a[hh], &a2b[hh]);
                let c2 = if gram { matmul(&a2, &am, true) } else { matmul(&a2, &bm, false) };
                sac.extend(R::vsub(&c2, &c2a[hh]));
            }
            if self.fire("mm_triple") {
                // C + delta for head 0, entry 0, with a consistent MAC: only the sacrifice can see it.
                corr[0] = R::add(corr[0], delta);
                let o = m * k + if gram { 0 } else { k * n };
                macs[o] = R::add(macs[o], R::mul(R::add(R::key_part(self, a), R::key_part(self, b)), delta));
            }
            if self.fire("mm_mac_corr") {
                macs[0] = R::add(macs[0], R::from_i128(1));
            }
            let mut off = R::enc(&corr);
            off.extend(R::enc(&macs));
            off.extend(R::enc(&sac));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            return (0..h).map(|_| Aw::zeros(m * n)).collect();
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "mm/a" } else { "mm/b" }, c);
        let (am, bm) = gen(&mut s);
        let mut s2 = self.ps(d, "mm/s", c);
        let a2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, m * k)).collect();
        let per_mac = m * k + if gram { 0 } else { k * n } + m * n;
        let (cm, macb, c2) = if lead {
            let cm: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s, m * n)).collect();
            let c2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, m * n)).collect();
            let macb = R::rands(&mut self.ps(d, "mm/mac", c), h * per_mac);
            (cm, macb, c2)
        } else {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            assert_eq!(v.len(), h * (2 * m * n + per_mac));
            let cm = (0..h).map(|hh| v[hh * m * n..(hh + 1) * m * n].to_vec()).collect();
            let o = h * m * n;
            let macb = v[o..o + h * per_mac].to_vec();
            let o2 = o + h * per_mac;
            let c2 = (0..h).map(|hh| v[o2 + hh * m * n..o2 + (hh + 1) * m * n].to_vec()).collect();
            (cm, macb, c2)
        };
        let mut mam = Vec::with_capacity(h);
        let mut mbm = Vec::with_capacity(h);
        let mut mcm = Vec::with_capacity(h);
        for hh in 0..h {
            let o = hh * per_mac;
            mam.push(self.mac_of_r::<R>(d, &macb[o..o + m * k], &am[hh]));
            let o = o + m * k;
            let o = if gram {
                mbm.push(Vec::new());
                o
            } else {
                mbm.push(self.mac_of_r::<R>(d, &macb[o..o + k * n], &bm[hh]));
                o + k * n
            };
            mcm.push(self.mac_of_r::<R>(d, &macb[o..o + m * n], &cm[hh]));
        }
        let mut coin = Stream::new(&self.pair[other], "mm/coin", c);
        let tch = R::rand(&mut coin);
        let tau: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut coin, m * n)).collect();
        let mut msg = Vec::new();
        for hh in 0..h {
            msg.extend((0..m * k).map(|i| R::sub(xs[hh].v[i], am[hh][i])));
            if !gram {
                msg.extend((0..k * n).map(|i| R::sub(ys[hh].v[i], bm[hh][i])));
            }
            msg.extend((0..m * k).map(|i| R::sub(R::mul(tch, am[hh][i]), a2[hh][i])));
        }
        if lead && self.fire("matmul_open") {
            msg[0] = R::add(msg[0], delta);
        }
        let th = R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap());
        assert_eq!(th.len(), msg.len(), "matmul_pair: malformed opening half");
        let per = if gram { m * k } else { m * k + k * n } + m * k;
        let kk = self.kp_r::<R>(d);
        let mut opened_e = Vec::with_capacity(h);
        let mut opened_f = Vec::with_capacity(h);
        let mut sres = R::zero();
        for hh in 0..h {
            let o = hh * per;
            let e: Vec<E<R>> = (0..m * k).map(|i| R::add(msg[o + i], th[o + i])).collect();
            let (f, ro) = if gram { (e.clone(), o + m * k) } else { ((0..k * n).map(|i| R::add(msg[o + m * k + i], th[o + m * k + i])).collect::<Vec<_>>(), o + m * k + k * n) };
            self.record_r::<R>(d, &e, &R::vsub(&xs[hh].m, &mam[hh]));
            if !gram {
                self.record_r::<R>(d, &f, &R::vsub(&ys[hh].m, &mbm[hh]));
            }
            let rho: Vec<E<R>> = (0..m * k).map(|i| R::add(msg[ro + i], th[ro + i])).collect();
            let rb = if gram { matmul(&rho, &am[hh], true) } else { matmul(&rho, &bm[hh], false) };
            for i in 0..m * n {
                let r = R::sub(R::sub(R::mul(tch, cm[hh][i]), c2[hh][i]), rb[i]);
                sres = R::add(sres, R::mul(tau[hh][i], r));
            }
            opened_e.push(e);
            opened_f.push(f);
        }
        self.record_zero_r::<R>(d, sres);
        par_map(h, |hh| {
            let (e, f) = (&opened_e[hh], &opened_f[hh]);
            let (ytrans, bmat, mbmat) = if gram { (true, &am[hh], &mam[hh]) } else { (false, &bm[hh], &mbm[hh]) };
            // z = [a] E F + E B_p + A_p F + C_p ; MAC: k E F + E mB + mA F + mC
            let eb = matmul(e, bmat, ytrans);
            let af = matmul(&am[hh], f, ytrans);
            let ef = matmul(e, f, ytrans);
            let meb = matmul(e, mbmat, ytrans);
            let maf = matmul(&mam[hh], f, ytrans);
            let mut z: Vec<E<R>> = (0..m * n).map(|i| R::add(R::add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..m * n {
                    z[i] = R::add(z[i], ef[i]);
                }
            }
            let mz: Vec<E<R>> = (0..m * n).map(|i| R::add(R::add(R::add(meb[i], maf[i]), mcm[hh][i]), R::mul(kk, ef[i]))).collect();
            Aw { v: z, m: mz }
        })
    }

    /// [`Party::gdn_forward_sub`] in ring `R`, dealt path: forward substitution `delta_t = bv_t - sum_{s<t} L_ts delta_s`
    /// then `core_t = sum_{s<=t} P_ts delta_s`, inputs pair-held by `d`'s evaluators. Each `delta_t` is truncated by
    /// [`Ring::trunc`] and `F_t = delta_t - B_t` opened by [`Ring::open_trunc`]; the core by [`Ring::trunc`]. At `Fp61`
    /// the outputs are pair-held as today; at `Zm` they are three-way (`trunc_rns`), `d` returning its shares.
    /// Deviations: `fs_triple` (`C + delta`, consistent MAC), `fs_open`, `fs_mac_corr`.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_r<R: Ring>(&mut self, d: usize, l: &[Aw<R>], p: &[Aw<R>], bv: &[Aw<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<Aw<R>> {
        self.gdn_forward_sub_deltas_r(d, l, p, bv, t, hd, fl, fp, fd, core_frac, delta_int_bits, core_int_bits).0
    }

    /// [`Party::gdn_forward_sub_r`] that also returns each step's truncated `delta_t` (`h hd` elements, head-major, at `2^fd`):
    /// the carried state of a decode step. The same calls and messages.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_deltas_r<R: Ring>(&mut self, d: usize, l: &[Aw<R>], p: &[Aw<R>], bv: &[Aw<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> (Vec<Aw<R>>, Vec<Aw<R>>) {
        self.assert_dealt("gdn_forward_sub_r");
        let h = l.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let tt = t * t;
        let thd = t * hd;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let gen = |s: &mut Stream| -> (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) {
            let am = (0..h).map(|_| R::rands(s, tt)).collect();
            let ap = (0..h).map(|_| R::rands(s, tt)).collect();
            let bm = (0..h).map(|_| R::rands(s, thd)).collect();
            (am, ap, bm)
        };
        // C_t = sum_{s<t} A_ts B_s ; C'_t = sum_{s<=t} A'_ts B_s
        let cprod = |am: &[E<R>], bm: &[E<R>], incl: bool| -> Vec<E<R>> {
            let mut out = vec![R::zero(); thd];
            for ti in 0..t {
                let lim = if incl { ti + 1 } else { ti };
                for si in 0..lim {
                    let av = am[ti * t + si];
                    for j in 0..hd {
                        out[ti * hd + j] = R::add(out[ti * hd + j], R::mul(av, bm[si * hd + j]));
                    }
                }
            }
            out
        };
        let vb_delta = fl + fd + delta_int_bits;
        let vb_core = fp + fd + core_int_bits;
        let sh_core = fp + fd - core_frac;
        let split_out = |o: &Aw<R>| -> Vec<Aw<R>> { (0..h).map(|hh| o.range(hh * thd..(hh + 1) * thd)).collect() };
        if me == d {
            assert!(l.iter().chain(p).chain(bv).all(Aw::is_zero), "gdn_forward_sub: inputs not pair-held");
            let mut sa = self.ps(a, "fs/a", c);
            let mut sb = self.ps(b, "fs/b", c);
            let (aa, apa, ba) = gen(&mut sa);
            let (ca, cpa): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut sa, thd)).collect(), (0..h).map(|_| R::rands(&mut sa, thd)).collect());
            let (ab, apb, bb) = gen(&mut sb);
            let mut s2a = self.ps(a, "fs/s", c);
            let (a2a, a3a): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut s2a, tt)).collect(), (0..h).map(|_| R::rands(&mut s2a, tt)).collect());
            let (c2a, c3a): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut s2a, thd)).collect(), (0..h).map(|_| R::rands(&mut s2a, thd)).collect());
            let mut s2b = self.ps(b, "fs/s", c);
            let (a2b, a3b): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut s2b, tt)).collect(), (0..h).map(|_| R::rands(&mut s2b, tt)).collect());
            let mut mu = self.ps(a, "fs/mac", c);
            let mut corr = Vec::new();
            let mut macs = Vec::new();
            let mut sac = Vec::new();
            for hh in 0..h {
                let am = R::vadd(&aa[hh], &ab[hh]);
                let ap = R::vadd(&apa[hh], &apb[hh]);
                let bm = R::vadd(&ba[hh], &bb[hh]);
                let cf = cprod(&am, &bm, false);
                let cpf = cprod(&ap, &bm, true);
                corr.extend(R::vsub(&cf, &ca[hh]));
                corr.extend(R::vsub(&cpf, &cpa[hh]));
                for (full, len) in [(&am, tt), (&ap, tt), (&bm, thd), (&cf, thd), (&cpf, thd)] {
                    macs.extend(self.mac_corr_r::<R>(a, b, full, &R::rands(&mut mu, len)));
                }
                let c2 = cprod(&R::vadd(&a2a[hh], &a2b[hh]), &bm, false);
                let c3 = cprod(&R::vadd(&a3a[hh], &a3b[hh]), &bm, true);
                sac.extend(R::vsub(&c2, &c2a[hh]));
                sac.extend(R::vsub(&c3, &c3a[hh]));
            }
            if self.fire("fs_triple") {
                // C' + delta 2^sh_core (head 0, entry 0: the core moves by delta units) with a consistent MAC: only the
                // sacrifice can see it.
                let dv = R::mul(delta, R::from_i128(1i128 << sh_core));
                corr[thd] = R::add(corr[thd], dv);
                let o = 2 * tt + 2 * thd;
                macs[o] = R::add(macs[o], R::mul(R::add(R::key_part(self, a), R::key_part(self, b)), dv));
            }
            if self.fire("fs_mac_corr") {
                macs[0] = R::add(macs[0], R::from_i128(1));
            }
            let mut off = R::enc(&corr);
            off.extend(R::enc(&macs));
            off.extend(R::enc(&sac));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            // The dealer's input to every truncation is zero (pair-held inputs); at Zm its truncation output shares are
            // the pair-known quotients it holds, handed over by the openings and returned with the core.
            let mut deltas = Vec::with_capacity(t);
            for _ in 0..t {
                let y = R::trunc(self, &Aw::zeros(h * hd), vb_delta, fl, Some(d));
                R::open_trunc(self, d, &y, "gdn_open");
                deltas.push(y);
            }
            let out = R::trunc(self, &Aw::zeros(h * thd), vb_core, sh_core, Some(d));
            return (split_out(&out), deltas);
        }
        let other = if me == a { b } else { a };
        let lead = me == a;
        let mut s = self.ps(d, if lead { "fs/a" } else { "fs/b" }, c);
        let (am, ap, bm) = gen(&mut s);
        let mut s2 = self.ps(d, "fs/s", c);
        let (a2, a3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut s2, tt)).collect(), (0..h).map(|_| R::rands(&mut s2, tt)).collect());
        let per_mac = 2 * tt + 3 * thd;
        #[allow(clippy::type_complexity)]
        let (cm, cpm, macb, c2, c3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<E<R>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = if lead {
            let cm = (0..h).map(|_| R::rands(&mut s, thd)).collect();
            let cpm = (0..h).map(|_| R::rands(&mut s, thd)).collect();
            let c2 = (0..h).map(|_| R::rands(&mut s2, thd)).collect();
            let c3 = (0..h).map(|_| R::rands(&mut s2, thd)).collect();
            let macb = R::rands(&mut self.ps(d, "fs/mac", c), h * per_mac);
            (cm, cpm, macb, c2, c3)
        } else {
            let v = R::dec(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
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
            mam.push(self.mac_of_r::<R>(d, &macb[o..o + tt], &am[hh]));
            map_.push(self.mac_of_r::<R>(d, &macb[o + tt..o + 2 * tt], &ap[hh]));
            mbm.push(self.mac_of_r::<R>(d, &macb[o + 2 * tt..o + 2 * tt + thd], &bm[hh]));
            mcm.push(self.mac_of_r::<R>(d, &macb[o + 2 * tt + thd..o + 2 * tt + 2 * thd], &cm[hh]));
            mcp.push(self.mac_of_r::<R>(d, &macb[o + 2 * tt + 2 * thd..o + per_mac], &cpm[hh]));
        }
        let mut coin = Stream::new(&self.pair[other], "fs/coin", c);
        let tch = R::rand(&mut coin);
        let (tau2, tau3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut coin, thd)).collect(), (0..h).map(|_| R::rands(&mut coin, thd)).collect());
        // Open E = L - A (s < t), E' = P - A' (s <= t), and the sacrifice masks t A - A2, t A' - A3.
        let mut msg = Vec::with_capacity(4 * h * tt);
        for hh in 0..h {
            msg.extend((0..tt).map(|i| R::sub(l[hh].v[i], am[hh][i])));
            msg.extend((0..tt).map(|i| R::sub(p[hh].v[i], ap[hh][i])));
            msg.extend((0..tt).map(|i| R::sub(R::mul(tch, am[hh][i]), a2[hh][i])));
            msg.extend((0..tt).map(|i| R::sub(R::mul(tch, ap[hh][i]), a3[hh][i])));
        }
        if lead && self.fire("fs_open") {
            // A wrong share of E'_00 = P_00 - A'_00 (head 0), which the core of token 0 reads.
            msg[tt] = R::add(msg[tt], delta);
        }
        let th = R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap());
        assert_eq!(th.len(), msg.len(), "gdn_forward_sub: malformed opening half");
        let opened = |blk: usize, hh: usize| -> Vec<E<R>> { (0..tt).map(|i| R::add(msg[(4 * hh + blk) * tt + i], th[(4 * hh + blk) * tt + i])).collect() };
        let e: Vec<Vec<E<R>>> = (0..h).map(|hh| opened(0, hh)).collect();
        let ep: Vec<Vec<E<R>>> = (0..h).map(|hh| opened(1, hh)).collect();
        let mut sres = R::zero();
        for hh in 0..h {
            self.record_r::<R>(d, &e[hh], &R::vsub(&l[hh].m, &mam[hh]));
            self.record_r::<R>(d, &ep[hh], &R::vsub(&p[hh].m, &map_[hh]));
            let (r2, r3) = (opened(2, hh), opened(3, hh));
            let rb2 = cprod(&r2, &bm[hh], false);
            let rb3 = cprod(&r3, &bm[hh], true);
            for i in 0..thd {
                let z2 = R::sub(R::sub(R::mul(tch, cm[hh][i]), c2[hh][i]), rb2[i]);
                let z3 = R::sub(R::sub(R::mul(tch, cpm[hh][i]), c3[hh][i]), rb3[i]);
                sres = R::add(sres, R::add(R::mul(tau2[hh][i], z2), R::mul(tau3[hh][i], z3)));
            }
        }
        self.record_zero_r::<R>(d, sres);
        let kk = self.kp_r::<R>(d);
        let mut f: Vec<Vec<E<R>>> = (0..h).map(|_| vec![R::zero(); thd]).collect();
        let mut deltas = Vec::with_capacity(t);
        let up = R::from_i128(1i128 << fl);
        for ti in 0..t {
            let pre: Vec<(E<R>, E<R>)> = (0..h * hd)
                .map(|ij| {
                    let (hh, j) = (ij / hd, ij % hd);
                    let mut acc = cm[hh][ti * hd + j];
                    let mut macc = mcm[hh][ti * hd + j];
                    for si in 0..ti {
                        let (ev, av, fv, bv_) = (e[hh][ti * t + si], am[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                        let (mav, mbv) = (mam[hh][ti * t + si], mbm[hh][si * hd + j]);
                        let efv = R::mul(ev, fv);
                        acc = R::add(acc, R::add(R::mul(ev, bv_), R::mul(av, fv)));
                        macc = R::add(macc, R::add(R::add(R::mul(ev, mbv), R::mul(mav, fv)), R::mul(kk, efv)));
                        if lead {
                            acc = R::add(acc, efv);
                        }
                    }
                    (R::sub(R::mul(bv[hh].v[ti * hd + j], up), acc), R::sub(R::mul(bv[hh].m[ti * hd + j], up), macc))
                })
                .collect();
            let (pv, pm): (Vec<E<R>>, Vec<E<R>>) = pre.into_iter().unzip();
            let dt = R::trunc(self, &Aw { v: pv, m: pm }, vb_delta, fl, Some(d));
            let mask = Aw::<R> { v: (0..h * hd).map(|ij| bm[ij / hd][ti * hd + ij % hd]).collect(), m: (0..h * hd).map(|ij| mbm[ij / hd][ti * hd + ij % hd]).collect() };
            let fo = R::open_trunc(self, d, &dt.sub(&mask), "gdn_open");
            deltas.push(dt);
            for ij in 0..h * hd {
                f[ij / hd][ti * hd + ij % hd] = fo[ij];
            }
        }
        let pre: Vec<(E<R>, E<R>)> = (0..h * thd)
            .map(|idx| {
                let (hh, r) = (idx / thd, idx % thd);
                let (ti, j) = (r / hd, r % hd);
                let mut acc = cpm[hh][r];
                let mut macc = mcp[hh][r];
                for si in 0..=ti {
                    let (ev, av, fv, bv_) = (ep[hh][ti * t + si], ap[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                    let (mav, mbv) = (map_[hh][ti * t + si], mbm[hh][si * hd + j]);
                    let efv = R::mul(ev, fv);
                    acc = R::add(acc, R::add(R::mul(ev, bv_), R::mul(av, fv)));
                    macc = R::add(macc, R::add(R::add(R::mul(ev, mbv), R::mul(mav, fv)), R::mul(kk, efv)));
                    if lead {
                        acc = R::add(acc, efv);
                    }
                }
                (acc, macc)
            })
            .collect();
        let (pv, pm): (Vec<E<R>>, Vec<E<R>>) = pre.into_iter().unzip();
        let out = R::trunc(self, &Aw { v: pv, m: pm }, vb_core, sh_core, Some(d));
        (split_out(&out), deltas)
    }
}

/// `X (m x k) Y (k x n)` (or `X Y^T` with `Y` stored `n x k`) over ring `R`, reducing every 32 products (`Fp61`: the
/// arithmetic of `matmul_pair`'s inner product, the same field values).
pub fn matmul_r<R: Arith>(x: &[R::E], y: &[R::E], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<R::E> {
    let mut out = vec![R::zero(); m * n];
    for i in 0..m {
        for j in 0..n {
            let mut acc = R::Acc::default();
            let mut res = R::zero();
            for t in 0..k {
                let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                acc = R::acc(acc, x[i * k + t], yv);
                if t % 32 == 31 {
                    res = R::add(res, R::fold(acc));
                    acc = R::Acc::default();
                }
            }
            out[i * n + j] = R::add(res, R::fold(acc));
        }
    }
    out
}

impl Party {
    /// Two-plane window check for a later gate's input: `w in [0, 2^k)` is accepted for every mask, and anything
    /// accepted has a centered lift in `(-3 2^(k - j), 2^k + 3 2^(k - j))` (one integer in both planes). It is
    /// [`Party::range_check_rns`] with the truncation by `2^(k - j)` instead of `2^k`, so the slack below `0` is
    /// `3 2^(k - j)` instead of `3 2^k`, at the cost of a polynomial check with `2^j + 3` roots.
    ///
    /// Completeness: `y = trunc_rns(w + 2^(k - j), s = k - j) = floor((w + D + R + D / 2) / D)` with `D = 2^(k - j)` and
    /// the remainder sum `R in [-3 D / 2, 3 D / 2)` (three pairs, `rnsgates`), so `w in [0, 2^k)` gives
    /// `w + D + R + D / 2 in [0, 2^k + 3 D)` and `y in {0, ..., 2^j + 2}`. Soundness: `y` is one integer in both planes
    /// (built from public and pair-known integers) of size below `2^93` (`s >= 28`), and an integer that is `i` mod `p61`
    /// and `i' != i` mod `m61`, `i, i' <= 2^j + 2`, has size above `2^115` (test
    /// `split_range_check_crt_gap_covers_its_roots`), so passing both planes forces `y in {0, ..., 2^j + 2}`, i.e.
    /// `0 <= w + D + R + D / 2 < (2^j + 3) D`, so `w > -3 D` and `w < 2^k + 3 D`.
    pub fn range_check_rns_split(&mut self, w: &Aw<Zm>, k: u32, j: u32) {
        assert!((1..=3).contains(&j) && k >= j + 28 && k <= 56, "range_check_rns_split: k = {k}, j = {j}");
        let s = k - j;
        let d1 = (self.call % 3) as usize;
        let w1 = self.add_const_r::<Zm>(w, Zm::from_i128(1i128 << s));
        let y = self.trunc_rns(&w1.to_au2(), (k + 1).min(58), s, Some(d1));
        let roots: Vec<i64> = (0..=(1i64 << j) + 2).collect();
        self.poly_check2(&y, &roots, (d1 + 2) % 3, "range_tuple2", true);
        self.range_checked += w.len() as u64;
    }
}

#[cfg(test)]
mod tests {
    use super::super::ring::{linear, Fm61, Fp61};
    use super::*;
    use dark_nonlin::rns_trunc::{crt_centered, p61_inv_mod_m61, M61};
    use std::panic::{catch_unwind, AssertUnwindSafe};

    fn seed(tag: &str, i: usize, j: usize) -> [u8; 32] {
        let mut h = [0u8; 32];
        turboshake128(format!("ring-mpc/{tag}/{}/{}", i.min(j), i.max(j)).as_bytes(), 0x1F, &mut h);
        h
    }

    /// Three custodians in threads over a temp-dir mesh, each running `body`; the client end collects every message
    /// each custodian sends it. Per custodian: `body`'s result (or `None` on a panic), and the client messages.
    fn three<T: Send + 'static>(tag: &str, cfg: impl Fn(&mut Party) + Send + Sync + Clone + 'static, body: impl Fn(&mut Party) -> T + Send + Sync + Clone + 'static) -> Vec<(Option<T>, Vec<Vec<u8>>, [(u64, u64); 3], u64)> {
        let prev = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
            if !msg.contains("MAC check with custodian") {
                prev(info);
            }
        }));
        let dir = std::env::temp_dir().join(format!("ring-mpc-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || {
            let mut links: Vec<Link> = (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect();
            // Each link first carries the custodian id, then whatever the body sends; read until each closes.
            let mut out: Vec<(usize, Vec<Vec<u8>>)> = Vec::new();
            for l in links.iter_mut() {
                let id = l.recv().unwrap()[0] as usize;
                let mut msgs = Vec::new();
                while let Ok(m) = l.recv() {
                    msgs.push(m);
                }
                out.push((id, msgs));
            }
            out.sort_by_key(|x| x.0);
            out.into_iter().map(|x| x.1).collect::<Vec<_>>()
        });
        let tag = tag.to_string();
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                let tag = tag.clone();
                let body = body.clone();
                let cfg = cfg.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag, id, j) });
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag, id, id + 10));
                    cfg(&mut p);
                    let r = catch_unwind(AssertUnwindSafe(|| {
                        let r = body(&mut p);
                        p.flush();
                        r
                    }))
                    .ok();
                    let rounds = p.net.stats.values().map(|s| s.rounds).sum::<u64>();
                    (r, p.net.peer_bytes(), rounds)
                })
            })
            .collect();
        let per: Vec<_> = hs.into_iter().map(|h| h.join().unwrap()).collect();
        let msgs = client.join().unwrap();
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::panic::take_hook();
        per.into_iter().zip(msgs).map(|((r, b, rd), m)| (r, m, b, rd)).collect()
    }

    /// Everything a primitive leaves at one custodian, for the byte-identity comparison.
    #[derive(Debug, PartialEq, Clone)]
    struct Trace {
        /// Value and MAC shares of each primitive's output, in call order.
        outs: Vec<(Vec<u64>, Vec<u64>)>,
        /// The MAC-check stream of each pair, captured before the final flush.
        sig: [Vec<u64>; 3],
        mac_checked: u64,
        sacrificed: u64,
        dealt: u64,
    }

    /// Inputs of the identity scenario: custodian 0 holds the integers, the others hold 0 (then `auth3`).
    fn ints(n: usize, salt: i128) -> Vec<i128> {
        (0..n as i128).map(|i| (i * 7919 + salt) % 100_003 - 50_000).collect()
    }

    /// The scenario of every generic primitive, today's version (`generic = false`) or the generic one at `Fp61`.
    fn scenario(p: &mut Party, generic: bool) -> Trace {
        let mut outs: Vec<(Vec<u64>, Vec<u64>)> = Vec::new();
        let mine = |p: &Party, v: &[i128]| -> Vec<u64> { v.iter().map(|&x| if p.id == 0 { fp_from_i128(x) } else { 0 }).collect() };
        let (t, hd, h) = (3usize, 2usize, 2usize);
        let xs = mine(p, &ints(12, 3));
        let ys = mine(p, &ints(4, 11));
        let map: Vec<u32> = (0..12).map(|i| (i % 4) as u32).collect();
        let pubv: Vec<u64> = ints(12, 5).iter().map(|&v| fp_from_i128(v)).collect();
        let mut push = |a: &Au| outs.push((a.v.clone(), a.m.clone()));
        if !generic {
            let x = p.auth3(&xs);
            let y = p.auth3(&ys);
            push(&x);
            push(&y);
            push(&p.mul_map(&x, &y, &map));
            push(&p.mul(&x, &x));
            push(&p.mul_rows(&x, &y, 3));
            push(&p.square(&x));
            let xp = p.to_pair(&x, 0);
            push(&xp);
            let yp = p.to_pair(&x.range(0..8), 0);
            let mm = p.matmul_pair(0, &[xp.range(0..6), xp.range(6..12)], &[yp.range(0..4), yp.range(4..8)], 3, 2, 2, false);
            mm.iter().for_each(&mut push);
            let gm = p.matmul_pair(0, &[xp.range(0..6), xp.range(6..12)], &[], 3, 2, 3, true);
            gm.iter().for_each(&mut push);
            // Forward substitution on small pair-held integers: L strictly lower, P lower, bv.
            let lp = p.to_pair(&x.range(0..9).lin(|v| v.iter().enumerate().map(|(i, &e)| if (i / 3) > (i % 3) { e } else { 0 }).collect()), 0);
            let pp = p.to_pair(&x.range(3..12).lin(|v| v.iter().enumerate().map(|(i, &e)| if (i / 3) >= (i % 3) { e } else { 0 }).collect()), 0);
            let bvp = p.to_pair(&x.range(0..6), 0);
            let core = p.gdn_forward_sub(0, &[lp.clone(), lp], &[pp.clone(), pp], &[bvp.clone(), bvp], t, hd, 24, 28, 22, 22, 6, 3);
            core.iter().for_each(&mut push);
            let _ = h;
            push(&p.add_const(&x, fp_from_i128(-77)));
            push(&p.add_public_vec(&x, &pubv));
            let z = Au { v: vsub(&x.v, &x.v), m: vsub(&x.m, &x.m) };
            p.zero_test(&z);
            push(&Au { v: p.input_mask_share(5), m: vec![0; 5] });
            push(&Au { v: p.open_pair(0, &xp, "open_pair"), m: Vec::new() });
            p.open_to_client("x", 24, &x.v);
            p.send_output_macs(&x);
        } else {
            let x = p.auth3_r::<Fp61>(&xs);
            let y = p.auth3_r::<Fp61>(&ys);
            let mut pushw = |a: &Aw<Fp61>| push(&a.to_au());
            pushw(&x);
            pushw(&y);
            pushw(&p.mul_map_r(&x, &y, &map));
            pushw(&p.mul_r(&x, &x));
            pushw(&p.mul_rows_r(&x, &y, 3));
            pushw(&p.square_r(&x));
            let xp = p.to_pair_r(&x, 0);
            pushw(&xp);
            let yp = p.to_pair_r(&x.range(0..8), 0);
            let mm = p.matmul_pair_r(0, &[xp.range(0..6), xp.range(6..12)], &[yp.range(0..4), yp.range(4..8)], 3, 2, 2, false);
            mm.iter().for_each(&mut pushw);
            let gm = p.matmul_pair_r::<Fp61>(0, &[xp.range(0..6), xp.range(6..12)], &[], 3, 2, 3, true);
            gm.iter().for_each(&mut pushw);
            let tri = |v: &[u64], strict: bool| -> Vec<u64> { v.iter().enumerate().map(|(i, &e)| if (i / 3) > (i % 3) || (!strict && i / 3 == i % 3) { e } else { 0 }).collect() };
            let lp = p.to_pair_r(&x.range(0..9).lin(|v| tri(v, true), |v| tri(v, true)), 0);
            let pp = p.to_pair_r(&x.range(3..12).lin(|v| tri(v, false), |v| tri(v, false)), 0);
            let bvp = p.to_pair_r(&x.range(0..6), 0);
            let core = p.gdn_forward_sub_r(0, &[lp.clone(), lp], &[pp.clone(), pp], &[bvp.clone(), bvp], t, hd, 24, 28, 22, 22, 6, 3);
            core.iter().for_each(&mut pushw);
            pushw(&p.add_const_r(&x, Fp61::from_i128(-77)));
            pushw(&p.add_public_vec_r(&x, &pubv));
            p.zero_test_r(&x.sub(&x));
            push(&Au { v: p.input_mask_share_r::<Fp61>(5), m: vec![0; 5] });
            push(&Au { v: p.open_pair_r(0, &xp, "open_pair"), m: Vec::new() });
            p.open_to_client_r::<Fp61>("x", 24, &x.v);
            p.send_output_macs_r(&x);
        }
        Trace { outs, sig: p.sig.clone(), mac_checked: p.mac_checked, sacrificed: p.sacrificed, dealt: p.dealt_elements.load(std::sync::atomic::Ordering::Relaxed) }
    }

    /// Every generic primitive at `R = Fp61` against today's primitive on the same seeds and inputs: identical value
    /// shares, MAC shares, MAC-check streams, counters, client messages, per-peer byte counts and round counts.
    #[test]
    fn generic_primitives_at_fp61_are_byte_identical() {
        let old = three("ident", |_| {}, |p| scenario(p, false));
        let new = three("ident", |_| {}, |p| scenario(p, true));
        for id in 0..3 {
            let (o, n) = (&old[id], &new[id]);
            let (ot, nt) = (o.0.as_ref().expect("today's scenario aborted"), n.0.as_ref().expect("generic scenario aborted"));
            assert_eq!(ot.outs.len(), nt.outs.len());
            for (k, (a, b)) in ot.outs.iter().zip(&nt.outs).enumerate() {
                assert_eq!(a, b, "custodian {id}: output {k} differs");
            }
            assert_eq!(ot, nt, "custodian {id}: MAC-check streams or counters differ");
            assert_eq!(o.1, n.1, "custodian {id}: client messages differ");
            assert_eq!(o.2, n.2, "custodian {id}: per-peer bytes differ");
            assert_eq!(o.3, n.3, "custodian {id}: rounds differ");
            assert!(o.3 > 10 && o.2.iter().map(|x| x.0).sum::<u64>() > 1000, "the scenario exchanged too little to compare");
        }
    }

    /// The plane-generic linear helpers at `Fp61` are today's `layer.rs` arithmetic: the FWHT against
    /// `signed_fwht_fp61` on random field vectors.
    #[test]
    fn plane_fwht_at_fp61_is_signed_fwht_fp61() {
        use dark_pouw::bonsai_ternary_pouw::signed_fwht_fp61;
        let mut s = Stream::new(&[9u8; 32], "test/fwht", 0);
        let k = 256;
        let signs: Vec<i8> = (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect();
        let mut x = s.fps(k);
        x[3] = 0;
        let mut y = x.clone();
        signed_fwht_fp61(&mut x, &signs, 128);
        linear::signed_fwht::<Fp61>(&mut y, &signs, 128);
        assert_eq!(x, y);
        // In m61 the same integer vector maps to the same integer result (small inputs, no reduction).
        let xi: Vec<i128> = (0..k as i128).map(|i| i * 3 - 200).collect();
        let mut a: Vec<u64> = xi.iter().map(|&v| fp_from_i128(v)).collect();
        let mut b: Vec<u64> = xi.iter().map(|&v| dark_nonlin::rns_trunc::m61_from_i128(v)).collect();
        linear::signed_fwht::<Fp61>(&mut a, &signs, 128);
        linear::signed_fwht::<Fm61>(&mut b, &signs, 128);
        let pinv = p61_inv_mod_m61();
        for (&u, &v) in a.iter().zip(&b) {
            assert!(crt_centered(u, v, pinv).abs() < 1 << 30);
        }
    }

    // ---------------------------------------------------------------------------------------------------------------
    // Zm: exact integers in both planes, and the deviations
    // ---------------------------------------------------------------------------------------------------------------

    /// Two-plane input held as a pair value of custodians 1 and 2.
    fn zin(p: &Party, v: &[i128]) -> Aw<Zm> {
        (&p.pair_value(1, 2, v)).into()
    }

    /// Open `x` to custodians 0 and 1 (dealer 2), MAC-checked in both planes; `Some(integers)` at 0 and 1.
    fn zopen(p: &mut Party, x: &Aw<Zm>) -> Option<Vec<i128>> {
        let (z, mz) = p.open_any_r::<Zm>(2, x, "zopen");
        if p.id == 2 {
            return None;
        }
        p.record_r::<Zm>(2, &z, &mz);
        let pinv = p61_inv_mod_m61();
        Some(z.iter().map(|&(a, b)| crt_centered(a, b, pinv)).collect())
    }

    #[derive(Debug, PartialEq)]
    enum Out {
        Abort,
        Ints(Vec<i128>),
        Disagree,
    }

    fn outcome(r: &[(Option<Option<Vec<i128>>>, Vec<Vec<u8>>, [(u64, u64); 3], u64)]) -> Out {
        match (&r[0].0, &r[1].0, &r[2].0) {
            (Some(Some(a)), Some(Some(b)), Some(None)) if a == b => Out::Ints(a.clone()),
            (Some(Some(_)), Some(Some(_)), Some(None)) => Out::Disagree,
            _ => Out::Abort,
        }
    }

    fn ints_of(o: Out) -> Vec<i128> {
        match o {
            Out::Ints(v) => v,
            o => panic!("expected an output, got {o:?}"),
        }
    }

    const BIG: [i128; 4] = [(1 << 45) + 12_345, -(1 << 44) - 7, (1 << 40) + 3, -999_999_937];

    /// Products, squares, row products, Gram and plain matrix products, the hand-over and re-authentication at `Zm`: the
    /// exact integer results in both planes, beyond `p61` (a single plane could not hold them).
    #[test]
    fn zm_products_are_exact_integers_beyond_p61() {
        let x: Vec<i128> = BIG.to_vec();
        let y: Vec<i128> = vec![(1 << 41) - 1, 3, -(1 << 43) + 5, 1 << 42];
        let (xc, yc) = (x.clone(), y.clone());
        let r = three("zm-exact", |_| {}, move |p| {
            let xa = zin(p, &xc);
            let ya = zin(p, &yc);
            // Every custodian runs every opening; only 0 and 1 learn the values.
            let mut out = Some(Vec::new());
            let mut keep = |p: &mut Party, v: &Aw<Zm>| match (zopen(p, v), out.as_mut()) {
                (Some(r), Some(o)) => o.extend(r),
                _ => out = None,
            };
            for v in [p.mul_r(&xa, &ya), p.square_r(&xa), p.mul_rows_r(&xa, &ya.range(0..2), 2), p.to_pair_r(&xa, 1)] {
                keep(p, &v);
            }
            // auth3 of custodian 0's integers.
            let mine: Vec<(u64, u64)> = xc.iter().map(|&v| if p.id == 0 { Zm::from_i128(v) } else { Zm::zero() }).collect();
            let au = p.auth3_r::<Zm>(&mine);
            keep(p, &au);
            // 2x2 by 2x2, and its Gram, on the pair-held x (dealer 0).
            let xp = p.to_pair_r(&xa, 0);
            let yp = p.to_pair_r(&ya, 0);
            let mm = p.matmul_pair_r(0, &[xp.clone()], &[yp], 2, 2, 2, false);
            keep(p, &mm[0]);
            let gm = p.matmul_pair_r::<Zm>(0, &[xp], &[], 2, 2, 2, true);
            keep(p, &gm[0]);
            out
        });
        let got = ints_of(outcome(&r));
        let mut want: Vec<i128> = (0..4).map(|i| x[i] * y[i]).collect();
        want.extend((0..4).map(|i| x[i] * x[i]));
        want.extend((0..4).map(|i| x[i] * y[i / 2]));
        want.extend(x.iter().copied());
        want.extend(x.iter().copied());
        let mm = |a: &[i128], b: &[i128], bt: bool| -> Vec<i128> { (0..4).map(|ij| (0..2).map(|t| a[(ij / 2) * 2 + t] * if bt { b[(ij % 2) * 2 + t] } else { b[t * 2 + ij % 2] }).sum()).collect() };
        want.extend(mm(&x, &y, false));
        want.extend(mm(&x, &x, true));
        assert_eq!(got, want);
        assert!(want.iter().any(|v| v.unsigned_abs() > (1u128 << 61)), "no result beyond p61");
    }

    /// The forward substitution at `Zm` on integers: `delta_t = round(bv_t 2^fl - sum L delta) / 2^fl` and the core
    /// within the truncations' two-unit error bands of the exact recurrence.
    #[test]
    fn zm_forward_substitution_tracks_the_integer_recurrence() {
        let (t, hd) = (3usize, 2usize);
        let (fl, fp, fd, cf) = (24u32, 28u32, 22u32, 22u32);
        // L at 2^24 (strictly lower), P at 2^28 (lower), bv at 2^22.
        let l: Vec<i128> = vec![0, 0, 0, 5 << 22, 0, 0, -(3 << 22), 7 << 21, 0];
        let pm: Vec<i128> = vec![1 << 28, 0, 0, 3 << 26, 1 << 27, 0, -(1 << 26), 5 << 25, 3 << 27];
        let bv: Vec<i128> = vec![3 << 22, -(5 << 21), 7 << 20, 1 << 22, -(1 << 21), 9 << 20];
        let (lc, pc, bc) = (l.clone(), pm.clone(), bv.clone());
        let r = three("zm-fs", |_| {}, move |p| {
            let lp = p.to_pair_r(&zin(p, &lc), 0);
            let pp = p.to_pair_r(&zin(p, &pc), 0);
            let bp = p.to_pair_r(&zin(p, &bc), 0);
            let core = p.gdn_forward_sub_r::<Zm>(0, &[lp], &[pp], &[bp], t, hd, fl, fp, fd, cf, 6, 3);
            zopen(p, &core[0])
        });
        let got = ints_of(outcome(&r));
        // Real-valued recurrence at the scales: delta at 2^fd, core at 2^cf.
        let lf = |i: usize| l[i] as f64 / (1u64 << fl) as f64;
        let pf = |i: usize| pm[i] as f64 / (1u64 << fp) as f64;
        let mut dl = vec![0f64; t * hd];
        for ti in 0..t {
            for j in 0..hd {
                dl[ti * hd + j] = bv[ti * hd + j] as f64 - (0..ti).map(|si| lf(ti * t + si) * dl[si * hd + j]).sum::<f64>();
            }
        }
        for ti in 0..t {
            for j in 0..hd {
                let c = (0..=ti).map(|si| pf(ti * t + si) * dl[si * hd + j]).sum::<f64>() * (1u64 << cf) as f64 / (1u64 << fd) as f64;
                assert!((got[ti * hd + j] as f64 - c).abs() < 40.0, "core[{ti},{j}] = {} against {c}", got[ti * hd + j]);
            }
        }
    }

    /// One primitive under one deviation at `Zm`, with the checks `weaken` names switched off.
    fn deviate(tag: &str, class: &'static str, who: usize, weaken: &'static str, prim: &'static str) -> Out {
        let x: Vec<i128> = vec![1_000_003, -999_983, (1 << 40) + 1, 77];
        let y: Vec<i128> = vec![-3, 1 << 20, 5, (1 << 30) + 9];
        let r = three(
            tag,
            move |p: &mut Party| {
                if p.id == who {
                    p.tamper = Some(class.into());
                }
                match weaken {
                    "mac" => p.checks.mac = false,
                    "sacrifice" => p.checks.sacrifice = false,
                    _ => {}
                }
            },
            move |p| {
                let xa = zin(p, &x);
                let ya = zin(p, &y);
                let z = match prim {
                    "mul" => p.mul_r(&xa, &ya),
                    "square" => p.square_r(&xa),
                    "to_pair" => p.to_pair_r(&xa, 0),
                    "auth3" => {
                        let mine: Vec<(u64, u64)> = x.iter().map(|&v| if p.id == 0 { Zm::from_i128(v) } else { Zm::zero() }).collect();
                        p.auth3_r::<Zm>(&mine)
                    }
                    "matmul" => {
                        let xp = p.to_pair_r(&xa, 0);
                        let yp = p.to_pair_r(&ya, 0);
                        p.matmul_pair_r(0, &[xp], &[yp], 2, 2, 2, false).remove(0)
                    }
                    "fs" => {
                        let lp = p.to_pair_r(&zin(p, &[0, 0, 3 << 22, 0]), 0);
                        let pp = p.to_pair_r(&zin(p, &[1 << 28, 0, 1 << 27, 1 << 28]), 0);
                        let bp = p.to_pair_r(&zin(p, &[15 << 22, -(3 << 22)]), 0);
                        p.gdn_forward_sub_r::<Zm>(0, &[lp], &[pp], &[bp], 2, 1, 24, 28, 22, 22, 6, 3).remove(0)
                    }
                    _ => unreachable!(),
                };
                zopen(p, &z)
            },
        );
        outcome(&r)
    }

    /// Each primitive's deviation classes at `Zm` (bad triple, wrong opening share, wrong MAC correction, wrong hand-over
    /// or re-authentication message): the real checker aborts; the checker with the targeted check off accepts, and the
    /// value-changing deviations move the output away from the honest result.
    #[test]
    fn zm_rejects_deviations_that_the_weakened_checker_accepts() {
        let honest: Vec<(&str, Vec<i128>)> = ["mul", "square", "to_pair", "auth3", "matmul", "fs"].iter().map(|&pr| (pr, ints_of(deviate(&format!("h-{pr}"), "none", 9, "", pr)))).collect();
        let honest_of = |pr: &str| honest.iter().find(|h| h.0 == pr).unwrap().1.clone();
        // (primitive, class, deviating custodian, weakened check, does the deviation change a value)
        // The first call of each scenario that a class targets has dealer 0 (call 0) unless noted.
        for (prim, class, who, weaken, moves) in [
            ("mul", "mul_triple", 0usize, "sacrifice", true),
            ("mul", "mul_open", 1, "mac", true),
            ("mul", "mac_corr", 0, "mac", false),
            ("mul", "mul_out", 1, "mac", true),
            ("square", "sq_triple", 0, "sacrifice", true),
            ("square", "sq_open", 1, "mac", true),
            ("square", "sq_mac_corr", 0, "mac", false),
            ("to_pair", "to_pair", 0, "mac", true),
            // A wrong re-authentication message moves only the receiver's MAC share (by `Delta_0 delta`).
            ("auth3", "input_auth", 0, "mac", false),
            ("matmul", "mm_triple", 0, "sacrifice", true),
            ("matmul", "matmul_open", 1, "mac", true),
            ("matmul", "mm_mac_corr", 0, "mac", false),
            ("fs", "fs_triple", 0, "sacrifice", true),
            ("fs", "fs_open", 1, "mac", true),
            ("fs", "fs_mac_corr", 0, "mac", false),
        ] {
            let real = deviate(&format!("r-{class}"), class, who, "", prim);
            assert_eq!(real, Out::Abort, "{prim}/{class} by {who}: the real checker did not abort");
            let weak = deviate(&format!("w-{class}"), class, who, weaken, prim);
            let got = ints_of(weak);
            let h = honest_of(prim);
            if prim == "fs" {
                // The forward substitution's output carries the truncations' random errors: compare against the band.
                let off = got.iter().zip(&h).map(|(a, b)| (a - b).abs()).max().unwrap();
                // Honest runs differ by at most 13 units (the truncations' two-unit errors through L and P).
                assert_eq!(off > 16, moves, "{prim}/{class}: weakened output off by {off}");
            } else {
                assert_eq!(got != h, moves, "{prim}/{class}: weakened output {got:?} honest {h:?}");
            }
        }
    }

    /// An integer that is `i` mod `p61` and `i' != i` mod `m61`, `i, i' in {0, ..., 10}` (the roots of
    /// `range_check_rns_split` for every `j <= 3`), has centered size above `2^115` (the smallest gap is at
    /// `i' - i = +-7`, `2^115.99`): far above the `2^93` bound on the truncation output, so passing both planes' root
    /// checks forces one integer root.
    #[test]
    fn split_range_check_crt_gap_covers_its_roots() {
        let pinv = p61_inv_mod_m61();
        let mut min = u128::MAX;
        for i in 0..=10i128 {
            for i2 in 0..=10i128 {
                if i == i2 {
                    continue;
                }
                let v = crt_centered(fp_from_i128(i), dark_nonlin::rns_trunc::m61_from_i128(i2), pinv);
                min = min.min(v.unsigned_abs());
            }
        }
        assert!(min > 1u128 << 115, "smallest CRT gap 2^{:.2}", (min as f64).log2());
        assert!(min < 1u128 << 116, "the gap at +-7 moved: 2^{:.2}", (min as f64).log2());
        let _ = M61;
    }

    /// `range_check_rns_split(w, 32, 2)` (the decay window's check): honest values in `[0, 2^32)` pass for every mask;
    /// values at or below `-3 2^30`, at or above `2^32 + 3 2^30`, huge values and plane-mixed values are rejected.
    #[test]
    fn split_range_check_accepts_range_and_rejects_outside_and_mixed_planes() {
        let (k, j) = (32u32, 2u32);
        let kk = 1i128 << k;
        let dd = 1i128 << (k - j);
        let run = |tag: &str, ws: Vec<(i128, i128)>| -> Vec<bool> {
            ws.iter()
                .enumerate()
                .map(|(i, &(wp, wq))| {
                    let r = three(&format!("{tag}-{i}"), |_| {}, move |p| {
                        let w = Aw::<Zm> { v: p.pair_value(1, 2, &[wp]).p.v.iter().zip(&p.pair_value(1, 2, &[wq]).q.v).map(|(&a, &b)| (a, b)).collect(), m: p.pair_value(1, 2, &[wp]).p.m.iter().zip(&p.pair_value(1, 2, &[wq]).q.m).map(|(&a, &b)| (a, b)).collect() };
                        p.range_check_rns_split(&w, k, j);
                    });
                    r.iter().all(|x| x.0.is_some())
                })
                .collect()
        };
        let honest: Vec<(i128, i128)> = [0, 1, kk / 2, kk - 1, 123_456_789].iter().map(|&w| (w, w)).collect();
        assert!(run("split-honest", [honest.clone(), honest].concat()).iter().all(|&a| a), "an honest in-range value was rejected");
        let bad = vec![(-3 * dd, -3 * dd), (-3 * dd - 77, -3 * dd - 77), (kk + 3 * dd, kk + 3 * dd), (1i128 << 80, 1i128 << 80), (5, 6), (kk - 1, kk)];
        for rep in 0..2 {
            assert!(run(&format!("split-bad-{rep}"), bad.clone()).iter().all(|&a| !a), "an out-of-interval or mixed value was accepted");
        }
    }

    /// #tooth (zero global Delta leak): over 3 sequential steps reusing the same global MAC key `Delta` in both
    /// `Fp61` and `Zm`, `send_output_macs_r` NEVER transmits any `Delta_i`, `Delta`, or raw MAC share to the client,
    /// authenticates honest outputs on every step, and rejects forged output shares, forged `MAC2` seeds/openings,
    /// and internal MAC corruptions.
    #[test]
    fn multi_step_output_macs_never_leak_delta_tooth() {
        let out = three("no-delta-leak", |_| {}, |p| {
            let dk_p = p.dk;
            let dk_q = p.dk_q;
            let mut my_macs = Vec::new();
            for step in 0..3i128 {
                let vals = [100 + step * 7, -55 + step * 13, 4242 + step];
                let z = zin(p, &vals);
                my_macs.push(z.m.clone());
                p.open_to_client_r::<Zm>("y", 0, &z.v);
                p.send_output_macs_r::<Zm>(&z);
                let fp_v: Vec<u64> = vals.iter().map(|&v| if p.id == 0 { fp_from_i128(v) } else { 0 }).collect();
                let x = p.auth3(&fp_v);
                p.open_to_client("y_fp", 0, &x.v);
                p.send_output_macs(&x);
            }
            (dk_p, dk_q, my_macs)
        });
        assert!(out.iter().all(|x| x.0.is_some()), "honest 3-step run must succeed");
        // Collect all global MAC key parts across custodians (each part != 0).
        let d0 = out[1].0.as_ref().unwrap().0[0];
        let d1 = out[2].0.as_ref().unwrap().0[1];
        let d2 = out[0].0.as_ref().unwrap().0[2];
        let delta_p = fp61_add(fp61_add(d0, d1), d2);
        let q0 = out[1].0.as_ref().unwrap().1[0];
        let q1 = out[2].0.as_ref().unwrap().1[1];
        let q2 = out[0].0.as_ref().unwrap().1[2];
        let delta_q = dark_nonlin::rns_trunc::m61_add(dark_nonlin::rns_trunc::m61_add(q0, q1), q2);
        let forbidden: Vec<[u8; 8]> = [d0, d1, d2, delta_p, q0, q1, q2, delta_q].iter().map(|v| v.to_le_bytes()).collect();
        // Verify ZERO forbidden key words ever appear in ANY message to the client across all 3 steps!
        for c in 0..3 {
            assert_eq!(out[c].1.len(), 12, "3 steps x (Zm open + Zm MAC2 + Fp open + Fp MAC2)");
            for msg in &out[c].1 {
                assert!(!msg.starts_with(b"MACS"), "legacy Delta-leaking MACS frame must not be sent");
                for key_bytes in &forbidden {
                    assert!(!msg.windows(8).any(|w| w == key_bytes), "global MAC key leaked in client frame!");
                }
            }
        }
        // Verify client MAC verification passes on all 3 steps for Zm and Fp61, and rejects any tampering!
        for step in 0..3usize {
            let base = 4 * step;
            let zm_open: Vec<Vec<(u64, u64)>> = (0..3).map(|c| {
                let m = &out[c].1[base];
                let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
                Zm::dec(&m[8 + tl..])
            }).collect();
            let y_zm: Vec<(u64, u64)> = (0..3).map(|i| Zm::add(Zm::add(zm_open[0][i], zm_open[1][i]), zm_open[2][i])).collect();
            let macs_zm: Vec<Vec<u8>> = (0..3).map(|c| out[c].1[base + 1].clone()).collect();
            assert!(client_verify_output_macs_r::<Zm>(&y_zm, &macs_zm), "honest Zm step {step} rejected");
            // Tamper observed output: rejected!
            let mut y_bad = y_zm.clone();
            y_bad[0] = Zm::add(y_bad[0], Zm::from_i128(1));
            assert!(!client_verify_output_macs_r::<Zm>(&y_bad, &macs_zm), "forged Zm output accepted on step {step}");
            // Tamper evaluator u in MAC2: rejected!
            let mut macs_bad_u = macs_zm.clone();
            macs_bad_u[1][76] ^= 1;
            assert!(!client_verify_output_macs_r::<Zm>(&y_zm, &macs_bad_u), "forged u accepted on step {step}");
            // Tamper pair seed in MAC2: rejected!
            let mut macs_bad_s = macs_zm.clone();
            macs_bad_s[0][12] ^= 1;
            assert!(!client_verify_output_macs_r::<Zm>(&y_zm, &macs_bad_s), "forged seed accepted on step {step}");

            let fp_open: Vec<Vec<u64>> = (0..3).map(|c| {
                let m = &out[c].1[base + 2];
                let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
                Fp61::dec(&m[8 + tl..])
            }).collect();
            let y_fp: Vec<u64> = (0..3).map(|i| Fp61::add(Fp61::add(fp_open[0][i], fp_open[1][i]), fp_open[2][i])).collect();
            let macs_fp: Vec<Vec<u8>> = (0..3).map(|c| out[c].1[base + 3].clone()).collect();
            assert!(client_verify_output_macs_r::<Fp61>(&y_fp, &macs_fp), "honest Fp61 step {step} rejected");
            let mut y_fp_bad = y_fp.clone();
            y_fp_bad[0] = Fp61::add(y_fp_bad[0], 1);
            assert!(!client_verify_output_macs_r::<Fp61>(&y_fp_bad, &macs_fp), "forged Fp61 output accepted on step {step}");
        }
        // Internal MAC corruption before `send_output_macs_r` MUST abort at the custodians!
        let bad_mac = three("bad-out-mac", |_| {}, |p| {
            let mut z = zin(p, &[7, 11]);
            if p.id == 1 {
                z.m[0] = Zm::add(z.m[0], Zm::from_i128(1));
            }
            p.send_output_macs_r::<Zm>(&z);
        });
        assert!(bad_mac.iter().any(|x| x.0.is_none()), "corrupted internal MAC must abort in send_output_macs_r");
    }

    /// #tooth (RHOS client input masking): honest `recv_masked_input_r` authenticates client input with zero
    /// unauthenticated shares held by any custodian; `input_auth` aborts custodian MAC check; `input_rho` is caught
    /// by `client_masked_input_r` returning `Ok(false)`.
    #[test]
    fn rhos_masked_input_rejects_mauling_tooth() {
        let run_case = |tag: &str, tamper: Option<(&'static str, usize)>| -> (bool, bool, Vec<i128>) {
            let prev = std::panic::take_hook();
            std::panic::set_hook(Box::new(move |info| {
                let msg = info.payload().downcast_ref::<String>().cloned().unwrap_or_default();
                if !msg.contains("MAC check with custodian") {
                    prev(info);
                }
            }));
            let dir = std::env::temp_dir().join(format!("ring-rhos-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
            let x_vals: Vec<i128> = vec![123, -456, 7890, 0];
            let x_zm: Vec<(u64, u64)> = x_vals.iter().map(|&v| Zm::from_i128(v)).collect();
            let client = std::thread::spawn(move || {
                let mut links: Vec<Option<Link>> = vec![None, None, None];
                for _ in 0..3 {
                    let mut l = Link::new(listener.accept().unwrap().0).unwrap();
                    let id = l.recv().unwrap()[0] as usize;
                    links[id] = Some(l);
                }
                let mut links: Vec<Link> = links.into_iter().map(Option::unwrap).collect();
                let rho_ok = client_masked_input_r::<Zm>(&mut links, &x_zm).unwrap();
                let outs: Result<Vec<Vec<u8>>, _> = links.iter_mut().map(|l| l.recv()).collect();
                let macs: Result<Vec<Vec<u8>>, _> = links.iter_mut().map(|l| l.recv()).collect();
                (rho_ok, outs.ok(), macs.ok())
            });
            let tag_s = tag.to_string();
            let hs: Vec<_> = (0..3)
                .map(|id| {
                    let dir = dir.clone();
                    let tag_s = tag_s.clone();
                    std::thread::spawn(move || {
                        let pair: [[u8; 32]; 3] = std::array::from_fn(|j| if j == id { [0u8; 32] } else { seed(&tag_s, id, j) });
                        let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, seed(&tag_s, id, id + 10));
                        if let Some((cls, who)) = tamper {
                            if who == id {
                                p.tamper = Some(cls.into());
                            }
                        }
                        catch_unwind(AssertUnwindSafe(|| {
                            let x = p.recv_masked_input_r::<Zm>(4, "tooth").unwrap();
                            p.open_to_client_r::<Zm>("y", 0, &x.v);
                            p.send_output_macs_r::<Zm>(&x);
                            p.flush();
                        }))
                        .is_ok()
                    })
                })
                .collect();
            let all_cust_ok = hs.into_iter().all(|h| h.join().unwrap());
            let (rho_ok, outs, macs) = client.join().unwrap();
            let _ = std::fs::remove_dir_all(&dir);
            let _ = std::panic::take_hook();
            let mut got = Vec::new();
            let mut mac_ok = false;
            if let (Some(os), Some(ms)) = (outs, macs) {
                let decs: Vec<Vec<(u64, u64)>> = os.iter().map(|m| {
                    let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
                    Zm::dec(&m[8 + tl..])
                }).collect();
                let sum: Vec<(u64, u64)> = (0..4).map(|i| Zm::add(Zm::add(decs[0][i], decs[1][i]), decs[2][i])).collect();
                mac_ok = client_verify_output_macs_r::<Zm>(&sum, &ms);
                let pinv = p61_inv_mod_m61();
                got = sum.iter().map(|&(a, b)| crt_centered(a, b, pinv)).collect();
            }
            (all_cust_ok, rho_ok && mac_ok, got)
        };
        let (ok, chk, got) = run_case("honest", None);
        assert!(ok && chk && got == vec![123, -456, 7890, 0], "honest RHOS failed: ok={ok} chk={chk} got={got:?}");
        let (ok_auth, _, _) = run_case("input-auth", Some(("input_auth", 1)));
        assert!(!ok_auth, "input_auth mauling must abort at custodian MAC check");
        let (ok_rho, chk_rho, _) = run_case("input-rho", Some(("input_rho", 1)));
        assert!(ok_rho && !chk_rho, "input_rho tampering must be caught by client RHOS check");
    }
}
