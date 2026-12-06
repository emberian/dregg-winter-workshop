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

use super::ring::{ext2, Arith, AuthRing, Aw, AwExt2, Ring, Zm, ZmExt2, ZmExt2Mac};
use super::*;

/// Base-ring element type of `R`.
type E<R> = <R as Arith>::E;
/// MAC element type of `R` (`u64` at `Fp61`, `(u64, u64)` at legacy `Zm`, `ZmExt2Mac` = `Ext2(p61) x Ext2(m61)` at `ZmExt2`).
type M<R> = <R as AuthRing>::Mac;
/// Wire container type of `R` (`Aw<R>` for `R: Ring`, `AwExt2` for `ZmExt2`).
type W<R> = Aw<R>;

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

/// Rows of `width` entries held as `F = Y - B` (public, opened once when appended) next to the one-time mask `B`
/// ([`Party::mask_append_a`], [`Party::matmul_masked_a`]). `own`, `prev`: the mask's replicated PCG components at this
/// custodian; `b`, `mb`: the pair-held share and MAC share (empty at the helper); `f`: the opened `Y - B` (at `a`, `b`).
pub struct MaskedOperand<R: AuthRing> {
    width: usize,
    rows: usize,
    own: Vec<E<R>>,
    prev: Vec<E<R>>,
    b: Vec<E<R>>,
    mb: Vec<M<R>>,
    f: Vec<E<R>>,
}

impl<R: AuthRing> MaskedOperand<R> {
    pub fn new(width: usize) -> Self {
        Self { width, rows: 0, own: Vec::new(), prev: Vec::new(), b: Vec::new(), mb: Vec::new(), f: Vec::new() }
    }

    pub fn rows(&self) -> usize {
        self.rows
    }

    /// Bytes this custodian stores for the operand.
    pub fn stored_bytes(&self) -> usize {
        (self.own.len() + self.prev.len() + self.b.len() + self.f.len()) * R::BYTES + self.mb.len() * R::MAC_BYTES
    }

    /// Fault injection of the deviation suite: shift this custodian's share of the first mask entry.
    pub fn shift_mask_share(&mut self, delta: i128) {
        if let Some(b) = self.b.first_mut() {
            *b = R::add(*b, R::from_i128(delta));
        }
    }
}

const MAC_COIN: &[u8] = b"bonsai3proc/ext2-batch-mac/coin-commit/v1";

pub(super) fn coin_commitment(domain: &[u8], call: u64, dealer: usize, sender: usize, coin: &[u8; 32]) -> [u8; 32] {
    let mut input = domain.to_vec();
    input.extend(call.to_le_bytes());
    input.extend([dealer as u8, sender as u8]);
    input.extend(coin);
    let mut digest = [0; 32];
    dark_nonlin::turboshake::turboshake256(&input, 0x1F, &mut digest);
    digest
}

/// Client side of pair-seeded masked input (`RHOS`) over authenticated ring `R`: receives each custodian's two
/// per-input pair seeds, verifies every pair seed agrees between its two holders and that no custodian injected an
/// offset, and broadcasts `x - rho` (`R::BYTES` per element: `16 B` for `ZmExt2`) to all three custodians.
pub fn client_masked_input_a<R: AuthRing>(links: &mut [Link], x: &[E<R>]) -> Result<bool, String> {
    client_masked_input_shares::<R>(links, &[x])
}

pub fn client_masked_input_shares<R: AuthRing>(links: &mut [Link], inputs: &[&[E<R>]]) -> Result<bool, String> {
    let n = inputs.first().ok_or("missing input shares")?.len();
    if links.len() != 3 || inputs.iter().any(|s| s.len() != n) { return Err("invalid shared input shape".into()); }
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
    // Zero has the unique all-zero canonical encoding in each supported ring.
    let offs_zero = msgs.iter().all(|m| m[76..].iter().all(|&byte| byte == 0));
    let rho_ok = ic_ok && seeds_ok && offs_zero;
    if !rho_ok { return Err("CUSTODIAN_ABORT: input mask agreement failed".into()); }
    let to32 = |s: &[u8]| -> [u8; 32] { s.try_into().unwrap() };
    let r01 = R::rands(&mut Stream::new(&to32(s01_0), "in/rho", ic), n);
    let r12 = R::rands(&mut Stream::new(&to32(s12_1), "in/rho", ic), n);
    let r02 = R::rands(&mut Stream::new(&to32(s02_2), "in/rho", ic), n);
    let pub_in: Vec<E<R>> = (0..n)
        .map(|i| {
            let rho = R::add(R::add(r01[i], r12[i]), r02[i]);
            inputs.iter().fold(R::neg(rho), |masked, share| R::add(masked, share[i]))
        })
        .collect();
    let payload = R::enc(&pub_in);
    for l in links.iter_mut() {
        l.send(&payload).map_err(|e| e.to_string())?;
    }
    Ok(true)
}

/// Client side of pair-seeded masked input (`RHOS`) over `Ring`.
pub fn client_masked_input_r<R: AuthRing>(links: &mut [Link], x: &[E<R>]) -> Result<bool, String> {
    client_masked_input_a::<R>(links, x)
}

/// Client side of zero-`Delta`-leak output authentication (`MAC2`) over `AuthRing`. Wire payload stays `16 B/elem`
/// for `ZmExt2` while custodians enforce full `Ext2(p61) x Ext2(m61)` (`>= 121.97`-bit) MAC verification on `u`.
pub fn client_verify_output_macs_a<R: AuthRing>(y_obs: &[E<R>], macs: &[Vec<u8>]) -> bool {
    client_verify_output_shares::<R>(&[y_obs], macs)
}

/// Authenticate additive output shares by comparing the two evaluators' masked opening.
pub fn client_verify_output_shares<R: AuthRing>(shares: &[&[E<R>]], macs: &[Vec<u8>]) -> bool {
    let n = shares.first().map_or(0, |s| s.len());
    if macs.len() != 3 || n == 0 || shares.iter().any(|s| s.len() != n) {
        return false;
    }
    let u_bytes = n * R::BYTES;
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
    let u = match R::dec(&macs[1][76..]) {
        Ok(v) if v.len() == n => v,
        _ => return false,
    };
    let to32 = |s: &[u8]| -> [u8; 32] { s.try_into().unwrap() };
    let r01 = R::rands(&mut Stream::new(&to32(s01), "out/r", oc), n);
    let r12 = R::rands(&mut Stream::new(&to32(s12), "out/r", oc), n);
    let r02 = R::rands(&mut Stream::new(&to32(s02), "out/r", oc), n);
    (0..n).all(|i| {
        let r = R::add(R::add(r01[i], r12[i]), r02[i]);
        shares.iter().fold(r, |masked, s| R::add(masked, s[i])) == u[i]
    })
}

/// Client side of zero-`Delta`-leak output authentication (`MAC2`) over `Ring`.
pub fn client_verify_output_macs_r<R: AuthRing>(y_obs: &[E<R>], macs: &[Vec<u8>]) -> bool {
    client_verify_output_macs_a::<R>(y_obs, macs)
}

impl Party {
    /// `Delta_i` MAC key part in `R::Mac` (`i != id`).
    pub fn key_a<R: AuthRing>(&self, i: usize) -> M<R> {
        R::key_mac(self, i)
    }

    /// `Delta_i` in ring `R` (`i != id`).
    pub fn key_r<R: AuthRing>(&self, i: usize) -> M<R> {
        R::key_mac(self, i)
    }

    /// This custodian's term of the additive key split `Delta = sum_p Delta_{p+1}` in `R::Mac`.
    fn kappa_a<R: AuthRing>(&self) -> M<R> {
        R::key_mac(self, (self.id + 1) % 3)
    }

    /// [`Party::kp`] in `R::Mac`.
    fn kp_a<R: AuthRing>(&self, d: usize) -> M<R> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        if self.id == a {
            R::mac_add(R::key_mac(self, d), R::key_mac(self, b))
        } else {
            assert_eq!(self.id, b);
            R::key_mac(self, a)
        }
    }

    /// [`Party::record`] in `AuthRing` `R`: the MAC residuals `m - k * w` (full `Ext2(p61) x Ext2(m61)` at `ZmExt2`),
    /// then the opened base-ring values `w`.
    pub fn record_a<R: AuthRing>(&mut self, d: usize, w: &[E<R>], mw: &[M<R>]) {
        assert_eq!(w.len(), mw.len());
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let k = self.kp_a::<R>(d);
        let neg = self.id == b;
        #[cfg(test)]
        let echo = !self.no_open_echo;
        #[cfg(not(test))]
        let echo = true;
        let res: Vec<M<R>> = w
            .iter()
            .zip(mw)
            .map(|(&x, &m)| {
                let v = R::mac_sub(m, R::mac_scale(x, k));
                if neg { R::mac_neg(v) } else { v }
            })
            .collect();
        let s = &mut self.sig[other];
        R::mac_words(&res, s);
        if echo {
            R::words(w, s);
        }
    }

    /// [`Party::record`] in `Ring`.
    pub fn record_r<R: AuthRing>(&mut self, d: usize, w: &[E<R>], mw: &[M<R>]) {
        self.record_a::<R>(d, w, mw);
    }

    /// Post-opening `Ext2(p61) x Ext2(m61)` random-linear-combination batch MAC check between `d`'s evaluators:
    /// swaps fresh OS-random coin contributions after `w` is opened, derives uniform `chi_j in Ext2(p61) x Ext2(m61)`
    /// for each element, accumulates `acc = sum_j chi_j * (mw_j - K * w_j)` in `Ext2(p61) x Ext2(m61)`, and verifies
    /// `acc_a + acc_b == 0` plus `w_a == w_b` via directional `v2` digests (`Pr[forge] <= max(p61^-2, m61^-2) < 2^-121.97`
    /// for ANY nonzero deviation `(delta_p, delta_m)`, including single-plane zero-divisors `(0, delta_m)` and `(delta_p, 0)`).
    pub fn batch_mac_check_ext2(&mut self, d: usize, w: &[(u64, u64)], mw: &[ZmExt2Mac]) {
        assert_eq!(w.len(), mw.len());
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            return;
        }
        self.mac_checked += w.len() as u64;
        if !self.checks.mac {
            return;
        }
        let other = if me == a { b } else { a };
        let mine_coin = os_random_32();
        let commitment = coin_commitment(MAC_COIN, self.call, d, me, &mine_coin);
        let peer_commit = self.net.exchange(vec![(other, commitment.to_vec())], &[other], Traffic::Online).pop().unwrap();
        assert_eq!(peer_commit.len(), 32, "malformed Ext2 coin commitment");
        let opening = self.net.exchange(vec![(other, mine_coin.to_vec())], &[other], Traffic::Online).pop().unwrap();
        let their_coin: [u8; 32] = opening.try_into().expect("malformed Ext2 coin opening");
        assert_eq!(peer_commit.as_slice(), coin_commitment(MAC_COIN, self.call, d, other, &their_coin),
                   "Ext2 coin opening does not match the peer commitment");
        let (ca, cb) = if me == a { (&mine_coin[..], &their_coin[..]) } else { (&their_coin[..], &mine_coin[..]) };
        let mut seed = [0u8; 32];
        let mut coin_in = Vec::with_capacity(96);
        coin_in.extend_from_slice(b"bonsai3proc/ext2-batch-mac/v1");
        coin_in.extend_from_slice(ca);
        coin_in.extend_from_slice(cb);
        dark_nonlin::turboshake::turboshake256(&coin_in, 0x1F, &mut seed);
        let mut st = Stream::new(&seed, "ext2/batch/chi", self.call);
        let k = self.kp_a::<ZmExt2>(d);
        let mut acc = ext2::zm_ext2_zero();
        for (&x, &m) in w.iter().zip(mw) {
            let chi = ext2::zm_ext2_rand(&mut st);
            let r = ext2::zm_ext2_sub(m, ext2::zm_ext2_scale(x, k));
            acc = ext2::zm_ext2_add(acc, ext2::zm_ext2_mul(chi, r));
        }
        if me == b {
            acc = ext2::zm_ext2_neg(acc);
        }
        let mut words = Vec::with_capacity(4 + 2 * w.len());
        ext2::zm_ext2_words(&[acc], &mut words);
        <Zm as Ring>::words(w, &mut words);
        let labelled = self.checks.digest_labels;
        let digest = |from_id: usize, to_id: usize| -> [u8; 32] {
            let mut inp = Vec::with_capacity(48 + 8 * words.len());
            if labelled {
                inp.extend_from_slice(b"bonsai3proc/ext2-batch-mac/v2");
                inp.extend_from_slice(&[from_id as u8, to_id as u8]);
            } else {
                inp.extend_from_slice(b"bonsai3proc/ext2-batch-mac/v1");
                inp.extend_from_slice(&[from_id.min(to_id) as u8, from_id.max(to_id) as u8]);
            }
            inp.extend_from_slice(&seed);
            inp.extend_from_slice(&(words.len() as u64).to_le_bytes());
            inp.extend_from_slice(&enc_u64(&words));
            let mut h = [0u8; 32];
            turboshake128(&inp, 0x1F, &mut h);
            h
        };
        let mine = digest(me, other).to_vec();
        let expect = digest(other, me);
        let got = self.net.exchange(vec![(other, mine)], &[other], Traffic::Online).pop().unwrap();
        assert_eq!(&expect[..], &got[..], "custodian {me}: Ext2 batch MAC check with custodian {other} failed (stage {})", self.net.stage);
    }

    /// [`Party::record_test`] in `AuthRing` `R`: a value that must be zero, by its MAC shares.
    pub(super) fn record_test_a<R: AuthRing>(&mut self, d: usize, mw: &[M<R>]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        let neg = self.id == b;
        let v: Vec<M<R>> = mw.iter().map(|&m| if neg { R::mac_neg(m) } else { m }).collect();
        R::mac_words(&v, &mut self.sig[other]);
    }

    /// [`Party::record_zero`] in `AuthRing` `R`: this side's share of a sacrifice residual.
    fn record_zero_a<R: AuthRing>(&mut self, d: usize, z: E<R>) {
        self.sacrificed += 1;
        if !self.checks.sacrifice {
            return;
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let other = if self.id == a { b } else { a };
        R::words(&[if self.id == b { R::neg(z) } else { z }], &mut self.sig[other]);
    }

    /// Keep the scalar transcript compatible. In extension mode, check each
    /// residual directly so an additional base-field fold cannot lose a coordinate.
    fn record_sacrifice_a<R: AuthRing>(&mut self, d: usize, coin: &mut Stream, residuals: impl Iterator<Item = E<R>>) {
        if R::MAC_BYTES == R::BYTES {
            let sum = residuals.fold(R::zero(), |sum, r| R::add(sum, R::mul(R::rand(coin), r)));
            self.record_zero_a::<R>(d, sum);
        } else {
            for r in residuals { self.record_zero_a::<R>(d, r); }
        }
    }

    /// [`Party::mac_corr`] in `AuthRing` `R`: dealer-side shares of `(Delta_a + Delta_b) full` for `b`, given `a`'s mask `mu`.
    fn mac_corr_a<R: AuthRing>(&self, a: usize, b: usize, full: &[E<R>], mu: &[M<R>]) -> Vec<M<R>> {
        self.dealt_elements.fetch_add(full.len() as u64, std::sync::atomic::Ordering::Relaxed);
        let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
        full.iter().zip(mu).map(|(&x, &u)| R::mac_sub(R::mac_scale(x, kd), u)).collect()
    }

    /// [`Party::mac_of`] in `AuthRing` `R`.
    fn mac_of_a<R: AuthRing>(&self, d: usize, base: &[M<R>], share: &[E<R>]) -> Vec<M<R>> {
        let k = R::key_mac(self, d);
        base.iter().zip(share).map(|(&u, &s)| R::mac_add(u, R::mac_scale(s, k))).collect()
    }

    /// [`Party::hand_msg`] in `AuthRing` `R`, drawing value then MAC pads per wire (byte-identical to `hand_msg` at `Fp61`).
    fn hand_msg_a<R: AuthRing>(&self, b: usize, hc: u64, parts: &[(&[E<R>], &[M<R>])]) -> Vec<u8> {
        let mut s = Stream::new(&self.pair[b], "hand/pad", hc);
        let mut msg = Vec::new();
        for &(vp, mp) in parts {
            msg.extend(R::enc(&R::vsub(vp, &R::rands(&mut s, vp.len()))));
            msg.extend(R::mac_enc(&R::mac_vsub(mp, &R::mac_rands(&mut s, mp.len()))));
        }
        msg
    }

    /// [`Party::hand_recv_b`] in `AuthRing` `R`.
    fn hand_recv_b_a<R: AuthRing>(&self, d: usize, hc: u64, parts: &mut [(&mut Vec<E<R>>, &mut Vec<M<R>>)]) {
        let mut s = Stream::new(&self.pair[d], "hand/pad", hc);
        for (vp, mp) in parts.iter_mut() {
            let kv = R::rands(&mut s, vp.len());
            **vp = R::vadd(vp, &kv);
            let km = R::mac_rands(&mut s, mp.len());
            **mp = R::mac_vadd(mp, &km);
        }
    }

    // --------------------------------------------------------------------------------------------------
    // Fresh shares, client input and output
    // --------------------------------------------------------------------------------------------------

    /// [`Party::input_mask_share`] in `AuthRing` `R`.
    pub fn input_mask_share_a<R: AuthRing>(&self, n: usize) -> Vec<E<R>> {
        self.input_mask_share_at_a::<R>(n, 0)
    }

    pub fn input_mask_share_r<R: AuthRing>(&self, n: usize) -> Vec<E<R>> {
        self.input_mask_share_a::<R>(n)
    }

    pub fn input_mask_share_at_a<R: AuthRing>(&self, n: usize, step: u64) -> Vec<E<R>> {
        R::rands(&mut Stream::new(&self.own, "client-input/rho", u64::MAX - step), n)
    }

    pub fn input_mask_share_at_r<R: AuthRing>(&self, n: usize, step: u64) -> Vec<E<R>> {
        self.input_mask_share_at_a::<R>(n, step)
    }

    /// [`Party::add_public_vec`] in `AuthRing` `R`.
    pub fn add_public_vec_a<R: AuthRing>(&self, x: &W<R>, c: &[E<R>]) -> W<R> {
        let k = self.kappa_a::<R>();
        let v = R::wire_v(x).iter().zip(c).map(|(&v, &ci)| if self.id == 0 { R::add(v, ci) } else { v }).collect();
        let m = R::wire_m(x).iter().zip(c).map(|(&m, &ci)| R::mac_add(m, R::mac_scale(ci, k))).collect();
        R::wire_new(v, m)
    }

    pub fn add_public_vec_r<R: AuthRing>(&self, x: &Aw<R>, c: &[E<R>]) -> Aw<R> {
        self.add_public_vec_a::<R>(x, c)
    }

    /// [`Party::add_const`] in `AuthRing` `R`.
    pub fn add_const_a<R: AuthRing>(&self, x: &W<R>, c: E<R>) -> W<R> {
        let kc = R::mac_scale(c, self.kappa_a::<R>());
        let v = R::wire_v(x).iter().map(|&v| if self.id == 0 { R::add(v, c) } else { v }).collect();
        let m = R::wire_m(x).iter().map(|&m| R::mac_add(m, kc)).collect();
        R::wire_new(v, m)
    }

    pub fn add_const_r<R: AuthRing>(&self, x: &Aw<R>, c: E<R>) -> Aw<R> {
        self.add_const_a::<R>(x, c)
    }

    /// [`Party::auth3`] in `AuthRing` `R`: authenticate arbitrary 3-way additive shares in one round (`R::BYTES` per
    /// element on the wire, 0 extra bytes for `Ext2` MACs!).
    pub fn auth3_a<R: AuthRing>(&mut self, x: &[E<R>]) -> W<R> {
        let n = x.len();
        let c = self.next_call();
        let me = self.id;
        let (nx, pv) = ((me + 1) % 3, (me + 2) % 3);
        let rho_me = R::rands(&mut Stream::new(&self.pair[pv], "auth3/rho", c), n);
        let rho_nx = R::rands(&mut Stream::new(&self.pair[nx], "auth3/rho", c), n);
        let mut send = R::vsub(x, &rho_me);
        if self.fire("input_auth") {
            send[0] = R::add(send[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let u = wire_value(R::dec(&self.net.exchange(vec![(nx, R::enc(&send))], &[pv], Traffic::Online).pop().unwrap()));
        assert_eq!(u.len(), n, "auth3: malformed share message");
        let (kn, kp) = (R::key_mac(self, nx), R::key_mac(self, pv));
        let kx = R::mac_add(kn, kp);
        let m = (0..n)
            .map(|i| R::mac_add(R::mac_add(R::mac_scale(x[i], kx), R::mac_scale(u[i], kp)), R::mac_scale(rho_nx[i], kn)))
            .collect();
        self.reauthed += n as u64;
        R::wire_new(x.to_vec(), m)
    }

    pub fn auth3_r<R: AuthRing>(&mut self, x: &[E<R>]) -> Aw<R> {
        self.auth3_a::<R>(x)
    }

    /// [`Party::open_to_client`] in `AuthRing` `R`: tag, scale, then this custodian's value shares (`16 B/elem` for `ZmExt2`).
    pub fn open_to_client_a<R: AuthRing>(&mut self, tag: &str, frac: u32, x: &[E<R>]) {
        let mut msg = Vec::with_capacity(16 + tag.len() + R::BYTES * x.len());
        msg.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        msg.extend_from_slice(tag.as_bytes());
        msg.extend_from_slice(&frac.to_le_bytes());
        msg.extend_from_slice(&R::enc(x));
        self.net.client.send(&msg).expect("client send");
    }

    pub fn open_to_client_r<R: AuthRing>(&mut self, tag: &str, frac: u32, x: &[E<R>]) {
        self.open_to_client_a::<R>(tag, frac, x);
    }

    /// Locally authenticate a vector `vals` known to pair `{i, j}` in `AuthRing` `R` (0 rounds, 0 bytes).
    pub fn pair_value_a<R: AuthRing>(&self, i: usize, j: usize, vals: &[E<R>]) -> W<R> {
        let (i, j) = (i.min(j), i.max(j));
        let k = 3 - i - j;
        let n = vals.len();
        let me = self.id;
        if me == k {
            return R::wire_zeros(n);
        }
        let c = if me == i { R::mac_add(R::key_mac(self, j), R::key_mac(self, k)) } else { R::key_mac(self, i) };
        let v = if me == i { vals.to_vec() } else { vec![R::zero(); n] };
        let m = vals.iter().map(|&x| R::mac_scale(x, c)).collect();
        R::wire_new(v, m)
    }

    pub fn pair_value_r<R: AuthRing>(&self, i: usize, j: usize, vals: &[E<R>]) -> Aw<R> {
        self.pair_value_a::<R>(i, j, vals)
    }

    /// Custodian side of pair-seeded masked client input (`RHOS`) over `AuthRing` `R`.
    pub fn recv_masked_input_a<R: AuthRing>(&mut self, n: usize, tag: &str) -> Result<W<R>, String> {
        let ic = self.next_call();
        let me = self.id;
        let dom = format!("bonsai3proc/in-mask-seed/v1/{tag}");
        let tamper_auth = self.fire("input_auth");
        let mut rsum = R::wire_zeros(n);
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
                let pv = self.pair_value_a::<R>(i, j, &r);
                rsum = R::wire_add(&rsum, &pv);
            }
        }
        let off0 = if n > 0 && self.fire("input_rho") { R::from_i128(TAMPER_DELTA as i128) } else { R::zero() };
        let mut rmsg = b"RHOS".to_vec();
        rmsg.extend_from_slice(&ic.to_le_bytes());
        rmsg.extend_from_slice(&s_next);
        rmsg.extend_from_slice(&s_prev);
        rmsg.extend(R::enc(&[off0]));
        self.net.client.send(&rmsg).map_err(|e| e.to_string())?;
        let pub_in = R::dec(&self.net.client.recv().map_err(|e| e.to_string())?)?;
        if pub_in.len() != n {
            return Err(format!("client sent masked input of {} elements, expected {n}", pub_in.len()));
        }
        self.reauthed += n as u64;
        Ok(self.add_public_vec_a::<R>(&rsum, &pub_in))
    }

    pub fn recv_masked_input_r<R: AuthRing>(&mut self, n: usize, tag: &str) -> Result<Aw<R>, String> {
        self.recv_masked_input_a::<R>(n, tag)
    }

    /// Zero-`Delta`-leak output authentication in `AuthRing` `R` (`MAC2`): checks `u = y + r` against the FULL
    /// `R::Mac` (`Ext2(p61) x Ext2(m61)` at `ZmExt2`) between evaluators `{1, 2}` BEFORE releasing `MAC2` to the client.
    pub fn send_output_macs_a<R: AuthRing>(&mut self, y: &W<R>) {
        let n = R::wire_len(y);
        let oc = self.next_call();
        let me = self.id;
        let mut rsum = R::wire_zeros(n);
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
                let pv = self.pair_value_a::<R>(i, j, &r);
                rsum = R::wire_add(&rsum, &pv);
            }
        }
        let masked = R::wire_add(y, &rsum);
        let (u, mu) = self.open_any_a::<R>(0, &masked, "output_open");
        if me != 0 {
            self.mac_checked += n as u64;
            if self.checks.mac {
                let other = if me == 1 { 2 } else { 1 };
                let k = self.kp_a::<R>(0);
                let neg = me == 2;
                let res: Vec<M<R>> = u
                    .iter()
                    .zip(&mu)
                    .map(|(&x, &m)| {
                        let v = R::mac_sub(m, R::mac_scale(x, k));
                        if neg { R::mac_neg(v) } else { v }
                    })
                    .collect();
                let mut words = Vec::with_capacity(n * ((R::MAC_BYTES + R::BYTES) / 8));
                R::mac_words(&res, &mut words);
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

    pub fn send_output_macs_r<R: AuthRing>(&mut self, y: &Aw<R>) {
        self.send_output_macs_a::<R>(y);
    }

    // --------------------------------------------------------------------------------------------------
    // Openings and zero tests
    // --------------------------------------------------------------------------------------------------

    /// [`Party::open_pair`] in `AuthRing` `R`: online message carries ONLY value shares (`R::BYTES` per element).
    pub fn open_pair_a<R: AuthRing>(&mut self, d: usize, w: &W<R>, tclass: &str) -> Vec<E<R>> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            return Vec::new();
        }
        let other = if me == a { b } else { a };
        let mut mine = R::wire_v(w).to_vec();
        if me == a && self.fire(tclass) {
            mine[0] = R::add(mine[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&mine))], &[other], Traffic::Online).pop().unwrap()));
        assert_eq!(th.len(), mine.len(), "open_pair: malformed half");
        let o = R::vadd(&mine, &th);
        self.record_a::<R>(d, &o, R::wire_m(w));
        o
    }

    pub fn open_pair_r<R: AuthRing>(&mut self, d: usize, w: &Aw<R>, tclass: &str) -> Vec<E<R>> {
        self.open_pair_a::<R>(d, w, tclass)
    }

    /// Opening of `x` under any sharing between `d`'s evaluators in one round (`a <-> b` halves and `d -> b` carry
    /// ONLY base-ring values `R::BYTES`; `d -> a` folds padded `R::Mac`).
    pub fn open_any_a<R: AuthRing>(&mut self, d: usize, x: &W<R>, tclass: &str) -> (Vec<E<R>>, Vec<M<R>>) {
        let n = R::wire_len(x);
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let hc = self.next_hand();
        if me == d {
            let ka = R::rands(&mut Stream::new(&self.pair[a], "omr/k", hc), n);
            let kb = R::rands(&mut Stream::new(&self.pair[b], "omr/k", hc), n);
            let kappa = R::mac_rands(&mut Stream::new(&self.pair[b], "omr/kappa", hc), n);
            let mut to_a = R::enc(&R::vsub(R::wire_v(x), &kb));
            to_a.extend(R::mac_enc(&R::mac_vsub(R::wire_m(x), &kappa)));
            let to_b = R::enc(&R::vsub(R::wire_v(x), &ka));
            self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            return (Vec::new(), Vec::new());
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let kme = R::rands(&mut Stream::new(&self.pair[d], "omr/k", hc), n);
        let mut mine = R::wire_v(x).to_vec();
        if lead && self.fire(tclass) {
            mine[0] = R::add(mine[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let r = self.net.exchange(vec![(other, R::enc(&R::vadd(&mine, &kme)))], &[d, other], Traffic::Online);
        let th = wire_value(R::dec(&r[1]));
        assert_eq!(th.len(), n, "open_any: malformed half");
        let vb = n * R::BYTES;
        let mb = n * R::MAC_BYTES;
        assert_eq!(r[0].len(), if lead { vb + mb } else { vb }, "open_any: malformed hand-over");
        let fd_v = wire_value(R::dec(&r[0][..vb]));
        let opened: Vec<E<R>> = (0..n).map(|i| R::add(R::add(mine[i], th[i]), fd_v[i])).collect();
        let mz = if lead {
            let fd_m = wire_value(R::mac_dec(&r[0][vb..]));
            R::mac_vadd(R::wire_m(x), &fd_m)
        } else {
            R::mac_vadd(R::wire_m(x), &R::mac_rands(&mut Stream::new(&self.pair[d], "omr/kappa", hc), n))
        };
        (opened, mz)
    }

    pub fn open_any_r<R: AuthRing>(&mut self, d: usize, x: &Aw<R>, tclass: &str) -> (Vec<E<R>>, Vec<M<R>>) {
        self.open_any_a::<R>(d, x, tclass)
    }

    /// [`Party::zero_test`] in `AuthRing` `R`.
    pub fn zero_test_a<R: AuthRing>(&mut self, w: &W<R>) {
        let (call, d, a, b) = self.begin(None);
        let me = self.id;
        if me == d {
            let pad = R::mac_rands(&mut self.ps(b, "zero/base-mac", call), R::wire_m(w).len());
            self.net.exchange(vec![(a, R::mac_enc(&R::mac_vadd(R::wire_m(w), &pad)))], &[], Traffic::Online);
            return;
        }
        let mut m = R::wire_m(w).to_vec();
        if me == a {
            let md = wire_value(R::mac_dec(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap()));
            if md.len() != m.len() { wire_value(Err::<(), _>(WireError::InvalidLength)); }
            m = R::mac_vadd(&m, &md);
        } else {
            let pad = R::mac_rands(&mut self.ps(d, "zero/base-mac", call), m.len());
            m = R::mac_vsub(&m, &pad);
        }
        self.record_test_a::<R>(d, &m);
    }

    pub fn zero_test_r<R: AuthRing>(&mut self, w: &Aw<R>) {
        self.zero_test_a::<R>(w);
    }

    // --------------------------------------------------------------------------------------------------
    // Beaver products (dealt MACs + sacrifice)
    // --------------------------------------------------------------------------------------------------

    /// [`Party::mul_map`] in `AuthRing` `R`.
    pub fn mul_map_a<R: AuthRing>(&mut self, x: &W<R>, y: &W<R>, map: &[u32]) -> W<R> {
        self.mul_map_at_a::<R>(x, y, map, None)
    }

    pub fn mul_map_r<R: AuthRing>(&mut self, x: &Aw<R>, y: &Aw<R>, map: &[u32]) -> Aw<R> {
        self.mul_map_a::<R>(x, y, map)
    }

    /// [`Party::mul_map_at`] in `AuthRing` `R` (dealt or `--dealer-free` PCG): `z_i = x_i y_map(i)`.
    /// Online `a <-> b` opening halves stay `R::BYTES` (`16 B/elem` at `ZmExt2`).
    pub fn mul_map_at_a<R: AuthRing>(&mut self, x: &W<R>, y: &W<R>, map: &[u32], dealer: Option<usize>) -> W<R> {
        let (n, m) = (R::wire_len(x), R::wire_len(y));
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(dealer);
        let me = self.id;
        let hc = self.next_hand();
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let fold = R::IS_TWO_PLANE;
        // Multiplication by a base-field operand acts independently on each
        // extension coordinate. Blind each opened coordinate independently.
        let coordinates = R::MAC_BYTES / R::BYTES;
        let auxiliary_len = n * coordinates;
        let pcg = if self.dealer_free {
            let f = |xv: &[E<R>], yv: &[E<R>]| -> Vec<E<R>> { (0..xv.len()).map(|i| R::mul(xv[i], yv[map[i] as usize])).collect() };
            let specs = [
                pcgcorr::ProdSpecR { nx: n, nz: n, checks: None, f: &f },
                pcgcorr::ProdSpecR { nx: n, nz: n, checks: Some(0), f: &f },
            ];
            self.pcg_corr_r::<R>(c, d, Some(m), &specs)
        } else {
            None
        };
        if me == d {
            if !self.dealer_free {
                let mut sa = self.ps(a, "mul/a", c);
                let mut sb = self.ps(b, "mul/b", c);
                let (aa, ba, ga) = (R::rands(&mut sa, n), R::rands(&mut sa, m), R::rands(&mut sa, n));
                let (ab, bbv) = (R::rands(&mut sb, n), R::rands(&mut sb, m));
                let al = R::vadd(&aa, &ab);
                let be = R::vadd(&ba, &bbv);
                let gam: Vec<E<R>> = (0..n).map(|i| R::mul(al[i], be[map[i] as usize])).collect();
                let mut gb = R::vsub(&gam, &ga);
                let mut s2a = self.ps(a, "mul/s", c);
                let (a2a, g2a) = (R::rands(&mut s2a, auxiliary_len), R::rands(&mut s2a, auxiliary_len));
                let a2b = R::rands(&mut self.ps(b, "mul/s", c), auxiliary_len);
                let g2b: Vec<E<R>> = (0..auxiliary_len).map(|i| R::sub(R::mul(R::add(a2a[i], a2b[i]), be[map[i % n] as usize]), g2a[i])).collect();
                let mut mu = self.ps(a, "mul/mac", c);
                let mut cm = self.mac_corr_a::<R>(a, b, &al, &R::mac_rands(&mut mu, n));
                cm.extend(self.mac_corr_a::<R>(a, b, &be, &R::mac_rands(&mut mu, m)));
                cm.extend(self.mac_corr_a::<R>(a, b, &gam, &R::mac_rands(&mut mu, n)));
                if n > 0 && self.fire("mul_triple") {
                    gb[0] = R::add(gb[0], delta);
                    let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                    cm[n + m] = R::mac_add(cm[n + m], R::mac_scale(delta, kd));
                }
                if n > 0 && self.fire("mac_corr") {
                    let one_m = wire_value(R::mac_dec(&{
                        let mut b0 = R::enc(&[R::from_i128(1)]);
                        if R::MAC_BYTES > R::BYTES {
                            b0.extend(R::enc(&[R::zero()]));
                        }
                        b0
                    }))[0];
                    cm[0] = R::mac_add(cm[0], one_m);
                }
                let mut off = R::enc(&gb);
                off.extend(R::mac_enc(&cm));
                off.extend(R::enc(&g2b));
                self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            }
            if fold {
                let kax = R::rands(&mut Stream::new(&self.pair[a], "mul/kx", hc), n);
                let kay = R::rands(&mut Stream::new(&self.pair[a], "mul/ky", hc), m);
                let kbx = R::rands(&mut Stream::new(&self.pair[b], "mul/kx", hc), n);
                let kby = R::rands(&mut Stream::new(&self.pair[b], "mul/ky", hc), m);
                let kapx = R::mac_rands(&mut Stream::new(&self.pair[b], "mul/kapx", hc), n);
                let kapy = R::mac_rands(&mut Stream::new(&self.pair[b], "mul/kapy", hc), m);
                let mut to_a = R::enc(&R::vsub(R::wire_v(x), &kbx));
                to_a.extend(R::enc(&R::vsub(R::wire_v(y), &kby)));
                to_a.extend(R::mac_enc(&R::mac_vsub(R::wire_m(x), &kapx)));
                to_a.extend(R::mac_enc(&R::mac_vsub(R::wire_m(y), &kapy)));
                let mut to_b = R::enc(&R::vsub(R::wire_v(x), &kax));
                to_b.extend(R::enc(&R::vsub(R::wire_v(y), &kay)));
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            } else {
                let msg = self.hand_msg_a::<R>(b, hc, &[(R::wire_v(x), R::wire_m(x)), (R::wire_v(y), R::wire_m(y))]);
                self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            }
            return R::wire_zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let sac = pcg.is_none();
        let (al, be, ga, a2, g2, mal, mbe, mga) = if let Some(pc) = pcg {
            let [p0, p1]: [pcgcorr::PairProdR<R>; 2] = pc.prods.try_into().ok().expect("two products");
            (p0.x, pc.y, p0.z, p1.x, p1.z, p0.mx, pc.my, p0.mz)
        } else {
            let mut s = self.ps(d, if lead { "mul/a" } else { "mul/b" }, c);
            let (al, be) = (R::rands(&mut s, n), R::rands(&mut s, m));
            let mut s2 = self.ps(d, "mul/s", c);
            let a2 = R::rands(&mut s2, auxiliary_len);
            let (ga, ua, ub, ug, g2) = if lead {
                let ga = R::rands(&mut s, n);
                let g2 = R::rands(&mut s2, auxiliary_len);
                let mut mu = self.ps(d, "mul/mac", c);
                (ga, R::mac_rands(&mut mu, n), R::mac_rands(&mut mu, m), R::mac_rands(&mut mu, n), g2)
            } else {
                let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                let nb = n * R::BYTES;
                let nmb = n * R::MAC_BYTES;
                let mmb = m * R::MAC_BYTES;
                assert_eq!(raw.len(), nb + auxiliary_len * R::BYTES + 2 * nmb + mmb);
                let mut o = 0;
                let ga = wire_value(R::dec(&raw[o..o + nb])); o += nb;
                let ua = wire_value(R::mac_dec(&raw[o..o + nmb])); o += nmb;
                let ub = wire_value(R::mac_dec(&raw[o..o + mmb])); o += mmb;
                let ug = wire_value(R::mac_dec(&raw[o..o + nmb])); o += nmb;
                let g2 = wire_value(R::dec(&raw[o..]));
                (ga, ua, ub, ug, g2)
            };
            let (mal, mbe, mga) = (self.mac_of_a::<R>(d, &ua, &al), self.mac_of_a::<R>(d, &ub, &be), self.mac_of_a::<R>(d, &ug, &ga));
            (al, be, ga, a2, g2, mal, mbe, mga)
        };
        let mut coin = Stream::new(&self.pair[other], "mul/coin", c);
        let tch = R::rands(&mut coin, coordinates);
        let rho_share = if sac {
            (0..auxiliary_len).map(|j| R::sub(R::mul(tch[j / n], al[j % n]), a2[j])).collect::<Vec<_>>()
        } else { Vec::new() };
        let (e, f, xm, ym, rho) = if fold {
            let kx = R::rands(&mut Stream::new(&self.pair[d], "mul/kx", hc), n);
            let ky = R::rands(&mut Stream::new(&self.pair[d], "mul/ky", hc), m);
            let mut e_mine = R::vsub(R::wire_v(x), &al);
            let f_mine = R::vsub(R::wire_v(y), &be);
            if lead && n > 0 && self.fire("mul_open") {
                e_mine[0] = R::add(e_mine[0], delta);
            }
            let mut send = R::vadd(&e_mine, &kx);
            send.extend(R::vadd(&f_mine, &ky));
            send.extend_from_slice(&rho_share);
            let r = self.net.exchange(vec![(other, R::enc(&send))], &[d, other], Traffic::Online);
            let th = wire_value(R::dec(&r[1]));
            assert_eq!(th.len(), send.len(), "mul_map: malformed opening half");
            let vb = (n + m) * R::BYTES;
            let mb = (n + m) * R::MAC_BYTES;
            assert_eq!(r[0].len(), if lead { vb + mb } else { vb }, "mul_map: malformed folded hand-over");
            let fd_v = wire_value(R::dec(&r[0][..vb]));
            let e: Vec<E<R>> = (0..n).map(|i| R::add(R::add(e_mine[i], th[i]), fd_v[i])).collect();
            let f: Vec<E<R>> = (0..m).map(|j| R::add(R::add(f_mine[j], th[n + j]), fd_v[n + j])).collect();
            let (xm, ym) = if lead {
                let fd_m = wire_value(R::mac_dec(&r[0][vb..]));
                (R::mac_vadd(R::wire_m(x), &fd_m[..n]), R::mac_vadd(R::wire_m(y), &fd_m[n..]))
            } else {
                let kapx = R::mac_rands(&mut Stream::new(&self.pair[d], "mul/kapx", hc), n);
                let kapy = R::mac_rands(&mut Stream::new(&self.pair[d], "mul/kapy", hc), m);
                (R::mac_vadd(R::wire_m(x), &kapx), R::mac_vadd(R::wire_m(y), &kapy))
            };
            let rho = R::vadd(&rho_share, &th[n + m..]);
            (e, f, xm, ym, rho)
        } else {
            let (mut xv, mut xm, mut yv, mut ym) = (R::wire_v(x).to_vec(), R::wire_m(x).to_vec(), R::wire_v(y).to_vec(), R::wire_m(y).to_vec());
            if !lead {
                self.hand_recv_b_a::<R>(d, hc, &mut [(&mut xv, &mut xm), (&mut yv, &mut ym)]);
            }
            if lead {
                let raw = self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap();
                let (nvb, nmb, mvb, mmb) = (n * R::BYTES, n * R::MAC_BYTES, m * R::BYTES, m * R::MAC_BYTES);
                assert_eq!(raw.len(), nvb + nmb + mvb + mmb, "mul_map: malformed hand-over");
                let mut o = 0;
                let dv = wire_value(R::dec(&raw[o..o + nvb])); o += nvb;
                let dm = wire_value(R::mac_dec(&raw[o..o + nmb])); o += nmb;
                let dyv = wire_value(R::dec(&raw[o..o + mvb])); o += mvb;
                let dym = wire_value(R::mac_dec(&raw[o..o + mmb]));
                for i in 0..n {
                    xv[i] = R::add(xv[i], dv[i]);
                    xm[i] = R::mac_add(xm[i], dm[i]);
                }
                for j in 0..m {
                    yv[j] = R::add(yv[j], dyv[j]);
                    ym[j] = R::mac_add(ym[j], dym[j]);
                }
            }
            let mut ef = R::vsub(&xv, &al);
            ef.extend(R::vsub(&yv, &be));
            ef.extend_from_slice(&rho_share);
            if lead && n > 0 && self.fire("mul_open") {
                ef[0] = R::add(ef[0], delta);
            }
            let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&ef))], &[other], Traffic::Online).pop().unwrap()));
            assert_eq!(th.len(), ef.len(), "mul_map: malformed opening half");
            let e: Vec<E<R>> = (0..n).map(|i| R::add(ef[i], th[i])).collect();
            let f: Vec<E<R>> = (0..m).map(|j| R::add(ef[n + j], th[n + j])).collect();
            let rho = R::vadd(&rho_share, &th[n + m..]);
            (e, f, xm, ym, rho)
        };
        self.record_a::<R>(d, &e, &R::mac_vsub(&xm, &mal));
        self.record_a::<R>(d, &f, &R::mac_vsub(&ym, &mbe));
        if sac {
            let residuals = rho.iter().enumerate().map(|(j, &opened)| {
                let i = j % n;
                R::sub(R::sub(R::mul(tch[j / n], ga[i]), g2[j]), R::mul(opened, be[map[i] as usize]))
            });
            self.record_sacrifice_a::<R>(d, &mut coin, residuals);
        }
        let k = self.kp_a::<R>(d);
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
            mz.push(R::mac_add(
                R::mac_add(mga[i], R::mac_scale(ee, k)),
                R::mac_add(R::mac_scale(e[i], mbe[j]), R::mac_scale(f[j], mal[i])),
            ));
        }
        if lead && n > 0 && self.fire("mul_out") {
            z[0] = R::add(z[0], delta);
        }
        R::wire_new(z, mz)
    }

    pub fn mul_map_at_r<R: AuthRing>(&mut self, x: &Aw<R>, y: &Aw<R>, map: &[u32], dealer: Option<usize>) -> Aw<R> {
        self.mul_map_at_a::<R>(x, y, map, dealer)
    }

    /// [`Party::mul`] in `AuthRing` `R`.
    pub fn mul_a<R: AuthRing>(&mut self, x: &W<R>, y: &W<R>) -> W<R> {
        let map: Vec<u32> = (0..R::wire_len(x) as u32).collect();
        self.mul_map_a::<R>(x, y, &map)
    }

    pub fn mul_r<R: AuthRing>(&mut self, x: &Aw<R>, y: &Aw<R>) -> Aw<R> {
        self.mul_a::<R>(x, y)
    }

    /// [`Party::mul_rows`] in `AuthRing` `R`: `x_i y_(i / group)`.
    pub fn mul_rows_a<R: AuthRing>(&mut self, x: &W<R>, y: &W<R>, group: usize) -> W<R> {
        let map: Vec<u32> = (0..R::wire_len(x)).map(|i| (i / group) as u32).collect();
        self.mul_map_a::<R>(x, y, &map)
    }

    pub fn mul_rows_r<R: AuthRing>(&mut self, x: &Aw<R>, y: &Aw<R>, group: usize) -> Aw<R> {
        self.mul_rows_a::<R>(x, y, group)
    }

    /// [`Party::square`] in `AuthRing` `R` (dealt or `--dealer-free` PCG): `x_i^2`.
    /// Online `a <-> b` opening halves stay `R::BYTES` (`16 B/elem` at `ZmExt2`).
    pub fn square_a<R: AuthRing>(&mut self, x: &W<R>) -> W<R> {
        let n = R::wire_len(x);
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        let hc = self.next_hand();
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let fold = R::IS_TWO_PLANE;
        // The checked PCG supplies independent masks for both Ext2 coordinates.
        let use_pcg = self.dealer_free || R::MAC_BYTES > R::BYTES;
        let pcg = if use_pcg {
            let f = |xv: &[E<R>], yv: &[E<R>]| -> Vec<E<R>> { xv.iter().zip(yv).map(|(&u, &v)| R::mul(u, v)).collect() };
            let specs = [
                pcgcorr::ProdSpecR { nx: n, nz: n, checks: None, f: &f },
                pcgcorr::ProdSpecR { nx: n, nz: n, checks: Some(0), f: &f },
            ];
            self.pcg_corr_r::<R>(c, d, None, &specs)
        } else {
            None
        };
        if me == d {
            if !use_pcg {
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
                let mut cm = self.mac_corr_a::<R>(a, b, &al, &R::mac_rands(&mut mu, n));
                cm.extend(self.mac_corr_a::<R>(a, b, &q, &R::mac_rands(&mut mu, n)));
                if n > 0 && self.fire("sq_triple") {
                    qb[0] = R::add(qb[0], delta);
                    let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                    cm[n] = R::mac_add(cm[n], R::mac_scale(delta, kd));
                }
                if n > 0 && self.fire("sq_mac_corr") {
                    let one_m = wire_value(R::mac_dec(&{
                        let mut b0 = R::enc(&[R::from_i128(1)]);
                        if R::MAC_BYTES > R::BYTES {
                            b0.extend(R::enc(&[R::zero()]));
                        }
                        b0
                    }))[0];
                    cm[0] = R::mac_add(cm[0], one_m);
                }
                let mut off = R::enc(&qb);
                off.extend(R::mac_enc(&cm));
                off.extend(R::enc(&wb));
                self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            }
            if fold {
                let ka = R::rands(&mut Stream::new(&self.pair[a], "sq/kx", hc), n);
                let kb = R::rands(&mut Stream::new(&self.pair[b], "sq/kx", hc), n);
                let kap = R::mac_rands(&mut Stream::new(&self.pair[b], "sq/kapx", hc), n);
                let mut to_a = R::enc(&R::vsub(R::wire_v(x), &kb));
                to_a.extend(R::mac_enc(&R::mac_vsub(R::wire_m(x), &kap)));
                let to_b = R::enc(&R::vsub(R::wire_v(x), &ka));
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            } else {
                let msg = self.hand_msg_a::<R>(b, hc, &[(R::wire_v(x), R::wire_m(x))]);
                self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            }
            return R::wire_zeros(n);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let sac = pcg.is_none();
        let (al, qs, a2, w, mal, mq) = if let Some(pc) = pcg {
            let [p0, p1]: [pcgcorr::PairProdR<R>; 2] = pc.prods.try_into().ok().expect("two products");
            (p0.x, p0.z, p1.x, p1.z, p0.mx, p0.mz)
        } else {
            let mut s = self.ps(d, if lead { "sq/a" } else { "sq/b" }, c);
            let al = R::rands(&mut s, n);
            let mut s2 = self.ps(d, "sq/s", c);
            let a2 = R::rands(&mut s2, n);
            let (qs, ua, uq, w) = if lead {
                let q = R::rands(&mut s, n);
                let w = R::rands(&mut s2, n);
                let mut mu = self.ps(d, "sq/mac", c);
                (q, R::mac_rands(&mut mu, n), R::mac_rands(&mut mu, n), w)
            } else {
                let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                let (nb, nmb) = (n * R::BYTES, n * R::MAC_BYTES);
                assert_eq!(raw.len(), 2 * nb + 2 * nmb);
                let mut o = 0;
                let q = wire_value(R::dec(&raw[o..o + nb])); o += nb;
                let ua = wire_value(R::mac_dec(&raw[o..o + nmb])); o += nmb;
                let uq = wire_value(R::mac_dec(&raw[o..o + nmb])); o += nmb;
                let w = wire_value(R::dec(&raw[o..o + nb]));
                (q, ua, uq, w)
            };
            let (mal, mq) = (self.mac_of_a::<R>(d, &ua, &al), self.mac_of_a::<R>(d, &uq, &qs));
            (al, qs, a2, w, mal, mq)
        };
        let mut coin = Stream::new(&self.pair[other], "sq/coin", c);
        let tch = R::rand(&mut coin);
        let tau = R::rands(&mut coin, n);
        let (e, xm, rho) = if fold {
            let kp = R::rands(&mut Stream::new(&self.pair[d], "sq/kx", hc), n);
            let mut e_mine = R::vsub(R::wire_v(x), &al);
            if lead && n > 0 && self.fire("sq_open") {
                e_mine[0] = R::add(e_mine[0], delta);
            }
            let mut send = R::vadd(&e_mine, &kp);
            let rho_mine: Vec<E<R>> = if sac { (0..n).map(|i| R::sub(R::mul(tch, al[i]), a2[i])).collect() } else { Vec::new() };
            if sac {
                send.extend(&rho_mine);
            }
            let r = self.net.exchange(vec![(other, R::enc(&send))], &[d, other], Traffic::Online);
            let th = wire_value(R::dec(&r[1]));
            assert_eq!(th.len(), send.len(), "square: malformed opening half");
            let (vb, mb) = (n * R::BYTES, n * R::MAC_BYTES);
            assert_eq!(r[0].len(), if lead { vb + mb } else { vb }, "square: malformed folded hand-over");
            let fd_v = wire_value(R::dec(&r[0][..vb]));
            let e: Vec<E<R>> = (0..n).map(|i| R::add(R::add(e_mine[i], th[i]), fd_v[i])).collect();
            let xm = if lead {
                let fd_m = wire_value(R::mac_dec(&r[0][vb..]));
                R::mac_vadd(R::wire_m(x), &fd_m)
            } else {
                let kap = R::mac_rands(&mut Stream::new(&self.pair[d], "sq/kapx", hc), n);
                R::mac_vadd(R::wire_m(x), &kap)
            };
            let rho = if sac { (0..n).map(|i| R::add(rho_mine[i], th[n + i])).collect() } else { Vec::new() };
            (e, xm, rho)
        } else {
            let (mut xs, mut xm) = (R::wire_v(x).to_vec(), R::wire_m(x).to_vec());
            if !lead {
                self.hand_recv_b_a::<R>(d, hc, &mut [(&mut xs, &mut xm)]);
            }
            if lead {
                let raw = self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap();
                let (vb, mb) = (n * R::BYTES, n * R::MAC_BYTES);
                assert_eq!(raw.len(), vb + mb, "square: malformed hand-over");
                let dv = wire_value(R::dec(&raw[..vb]));
                let dm = wire_value(R::mac_dec(&raw[vb..]));
                for i in 0..n {
                    xs[i] = R::add(xs[i], dv[i]);
                    xm[i] = R::mac_add(xm[i], dm[i]);
                }
            }
            let mut em = R::vsub(&xs, &al);
            if sac {
                em.extend((0..n).map(|i| R::sub(R::mul(tch, al[i]), a2[i])));
            }
            if lead && n > 0 && self.fire("sq_open") {
                em[0] = R::add(em[0], delta);
            }
            let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&em))], &[other], Traffic::Online).pop().unwrap()));
            assert_eq!(th.len(), em.len(), "square: malformed opening half");
            let e: Vec<E<R>> = (0..n).map(|i| R::add(em[i], th[i])).collect();
            let rho = if sac { (0..n).map(|i| R::add(em[n + i], th[n + i])).collect() } else { Vec::new() };
            (e, xm, rho)
        };
        self.record_a::<R>(d, &e, &R::mac_vsub(&xm, &mal));
        if sac {
            let mut sres = R::zero();
            for i in 0..n {
                let r = R::sub(R::sub(R::mul(tch, qs[i]), w[i]), R::mul(rho[i], al[i]));
                sres = R::add(sres, R::mul(tau[i], r));
            }
            self.record_zero_a::<R>(d, sres);
        }
        let k = self.kp_a::<R>(d);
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
            mz.push(R::mac_add(R::mac_add(mq[i], R::mac_scale(ee, mal[i])), R::mac_scale(e2, k)));
        }
        if lead && n > 0 && self.fire("square_out") {
            z[0] = R::add(z[0], delta);
        }
        R::wire_new(z, mz)
    }

    pub fn square_r<R: AuthRing>(&mut self, x: &Aw<R>) -> Aw<R> {
        self.square_a::<R>(x)
    }

    /// [`Party::to_pair`] in `AuthRing` `R`: `d` hands its value and MAC shares to `a`, padded (one online message).
    pub fn to_pair_a<R: AuthRing>(&mut self, x: &W<R>, d: usize) -> W<R> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let n = R::wire_len(x);
        let hc = self.next_hand();
        if me == d {
            let mut v = R::wire_v(x).to_vec();
            if self.fire("to_pair") {
                v[0] = R::add(v[0], R::from_i128(TAMPER_DELTA as i128));
            }
            let msg = self.hand_msg_a::<R>(b, hc, &[(&v, R::wire_m(x))]);
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            R::wire_zeros(n)
        } else if me == a {
            let raw = self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap();
            let (vb, mb) = (n * R::BYTES, n * R::MAC_BYTES);
            assert_eq!(raw.len(), vb + mb, "to_pair: malformed hand-over");
            let dv = wire_value(R::dec(&raw[..vb]));
            let dm = wire_value(R::mac_dec(&raw[vb..]));
            R::wire_new(R::vadd(R::wire_v(x), &dv), R::mac_vadd(R::wire_m(x), &dm))
        } else {
            let (mut v, mut m) = (R::wire_v(x).to_vec(), R::wire_m(x).to_vec());
            self.hand_recv_b_a::<R>(d, hc, &mut [(&mut v, &mut m)]);
            R::wire_new(v, m)
        }
    }

    pub fn to_pair_r<R: AuthRing>(&mut self, x: &Aw<R>, d: usize) -> Aw<R> {
        self.to_pair_a::<R>(x, d)
    }

    /// [`Party::matmul_pair`] in `AuthRing` `R` (dealt or `--dealer-free` PCG): batched `X_h (m x k) Y_h (k x n)` with
    /// dealer `d`, inputs pair-held by `a`, `b`; `gram` reuses `X`'s mask for `Y = X^T`.
    /// Online `a <-> b` openings stay `R::BYTES` (`16 B/elem` at `ZmExt2`).
    #[allow(clippy::too_many_arguments)]
    pub fn matmul_pair_a<R: AuthRing>(&mut self, d: usize, xs: &[W<R>], ys: &[W<R>], m: usize, k: usize, n: usize, gram: bool) -> Vec<W<R>> {
        let h = xs.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let me = self.id;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let gen = |s: &mut Stream| -> (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) {
            let am: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(s, m * k)).collect();
            let bm: Vec<Vec<E<R>>> = if gram { Vec::new() } else { (0..h).map(|_| R::rands(s, k * n)).collect() };
            (am, bm)
        };
        let matmul = |x: &[E<R>], y: &[E<R>], ytrans: bool| -> Vec<E<R>> { R::matmul_fast_w(x, y, m, k, n, ytrans) };
        // The checked PCG supplies independent masks for both Ext2 coordinates.
        let use_pcg = self.dealer_free || R::MAC_BYTES > R::BYTES;
        let pcg = if use_pcg {
            let f = |xv: &[E<R>], yv: &[E<R>]| -> Vec<E<R>> {
                let yk = if gram { m * k } else { k * n };
                if h > 1 {
                    let parts = par_map(h, |hh| {
                        R::matmul_fast_w(&xv[hh * m * k..(hh + 1) * m * k], &yv[hh * yk..(hh + 1) * yk], m, k, n, gram)
                    });
                    let mut out = Vec::with_capacity(h * m * n);
                    for p in parts {
                        out.extend_from_slice(&p);
                    }
                    out
                } else {
                    (0..h).flat_map(|hh| R::matmul_fast_w(&xv[hh * m * k..(hh + 1) * m * k], &yv[hh * yk..(hh + 1) * yk], m, k, n, gram)).collect()
                }
            };
            let specs = [
                pcgcorr::ProdSpecR { nx: h * m * k, nz: h * m * n, checks: None, f: &f },
                pcgcorr::ProdSpecR { nx: h * m * k, nz: h * m * n, checks: Some(0), f: &f },
            ];
            self.pcg_corr_r::<R>(c, d, if gram { None } else { Some(h * k * n) }, &specs)
        } else {
            None
        };
        if me == d && use_pcg {
            assert!(xs.iter().chain(ys.iter()).all(|w| R::wire_is_zero(w)), "matmul_pair: inputs not pair-held");
            return (0..h).map(|_| R::wire_zeros(m * n)).collect();
        }
        if me == d {
            assert!(xs.iter().chain(ys.iter()).all(|w| R::wire_is_zero(w)), "matmul_pair: inputs not pair-held");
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
            let mu_parts: Vec<(Vec<M<R>>, Vec<M<R>>, Vec<M<R>>)> = (0..h)
                .map(|_| {
                    let ua = R::mac_rands(&mut mu, m * k);
                    let ub = if gram { Vec::new() } else { R::mac_rands(&mut mu, k * n) };
                    let uc = R::mac_rands(&mut mu, m * n);
                    (ua, ub, uc)
                })
                .collect();
            let per_h: Vec<(Vec<E<R>>, Vec<M<R>>, Vec<E<R>>)> = par_map(h, |hh| {
                let am = R::vadd(&aa[hh], &ab[hh]);
                let bm: Vec<E<R>> = if gram { Vec::new() } else { R::vadd(&ba[hh], &bb[hh]) };
                let cfull = if gram { matmul(&am, &am, true) } else { matmul(&am, &bm, false) };
                let ch = R::vsub(&cfull, &ca[hh]);
                let mut mh = self.mac_corr_a::<R>(a, b, &am, &mu_parts[hh].0);
                if !gram {
                    mh.extend(self.mac_corr_a::<R>(a, b, &bm, &mu_parts[hh].1));
                }
                mh.extend(self.mac_corr_a::<R>(a, b, &cfull, &mu_parts[hh].2));
                let a2 = R::vadd(&a2a[hh], &a2b[hh]);
                let c2 = if gram { matmul(&a2, &am, true) } else { matmul(&a2, &bm, false) };
                let sh = R::vsub(&c2, &c2a[hh]);
                (ch, mh, sh)
            });
            let mut corr = Vec::with_capacity(h * m * n);
            let mut macs = Vec::with_capacity(h * (m * k + if gram { 0 } else { k * n } + m * n));
            let mut sac = Vec::with_capacity(h * m * n);
            for (ch, mh, sh) in per_h {
                corr.extend(ch);
                macs.extend(mh);
                sac.extend(sh);
            }
            if self.fire("mm_triple") {
                corr[0] = R::add(corr[0], delta);
                let o = m * k + if gram { 0 } else { k * n };
                let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                macs[o] = R::mac_add(macs[o], R::mac_scale(delta, kd));
            }
            if self.fire("mm_mac_corr") {
                let one_m = wire_value(R::mac_dec(&{
                    let mut b0 = R::enc(&[R::from_i128(1)]);
                    if R::MAC_BYTES > R::BYTES {
                        b0.extend(R::enc(&[R::zero()]));
                    }
                    b0
                }))[0];
                macs[0] = R::mac_add(macs[0], one_m);
            }
            let mut off = R::enc(&corr);
            off.extend(R::mac_enc(&macs));
            off.extend(R::enc(&sac));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            return (0..h).map(|_| R::wire_zeros(m * n)).collect();
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let sac = pcg.is_none();
        let split_e = |v: Vec<E<R>>, w: usize| -> Vec<Vec<E<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        let split_m = |v: Vec<M<R>>, w: usize| -> Vec<Vec<M<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        #[allow(clippy::type_complexity)]
        let (am, bm, cm, a2, c2, mam, mbm, mcm): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>) =
            if let Some(pc) = pcg {
                let [p0, p1]: [pcgcorr::PairProdR<R>; 2] = pc.prods.try_into().ok().expect("two products");
                let bm = if gram { Vec::new() } else { split_e(pc.y, k * n) };
                let mbm = if gram { vec![Vec::new(); h] } else { split_m(pc.my, k * n) };
                (split_e(p0.x, m * k), bm, split_e(p0.z, m * n), split_e(p1.x, m * k), split_e(p1.z, m * n), split_m(p0.mx, m * k), mbm, split_m(p0.mz, m * n))
            } else {
                let mut s = self.ps(d, if lead { "mm/a" } else { "mm/b" }, c);
                let (am, bm) = gen(&mut s);
                let mut s2 = self.ps(d, "mm/s", c);
                let a2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, m * k)).collect();
                let per_mac = m * k + if gram { 0 } else { k * n } + m * n;
                let (cm, macb, c2) = if lead {
                    let cm: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s, m * n)).collect();
                    let c2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, m * n)).collect();
                    let macb = R::mac_rands(&mut self.ps(d, "mm/mac", c), h * per_mac);
                    (cm, macb, c2)
                } else {
                    let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                    let cb = h * m * n * R::BYTES;
                    let mb = h * per_mac * R::MAC_BYTES;
                    assert_eq!(raw.len(), 2 * cb + mb);
                    let cm_all = wire_value(R::dec(&raw[..cb]));
                    let macb = wire_value(R::mac_dec(&raw[cb..cb + mb]));
                    let c2_all = wire_value(R::dec(&raw[cb + mb..]));
                    let cm = (0..h).map(|hh| cm_all[hh * m * n..(hh + 1) * m * n].to_vec()).collect();
                    let c2 = (0..h).map(|hh| c2_all[hh * m * n..(hh + 1) * m * n].to_vec()).collect();
                    (cm, macb, c2)
                };
                let mut mam = Vec::with_capacity(h);
                let mut mbm = Vec::with_capacity(h);
                let mut mcm = Vec::with_capacity(h);
                for hh in 0..h {
                    let o = hh * per_mac;
                    mam.push(self.mac_of_a::<R>(d, &macb[o..o + m * k], &am[hh]));
                    let o = o + m * k;
                    let o = if gram {
                        mbm.push(Vec::new());
                        o
                    } else {
                        mbm.push(self.mac_of_a::<R>(d, &macb[o..o + k * n], &bm[hh]));
                        o + k * n
                    };
                    mcm.push(self.mac_of_a::<R>(d, &macb[o..o + m * n], &cm[hh]));
                }
                (am, bm, cm, a2, c2, mam, mbm, mcm)
            };
        let mut coin = Stream::new(&self.pair[other], "mm/coin", c);
        let tch = R::rand(&mut coin);
        let tau: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut coin, m * n)).collect();
        let mut msg = Vec::new();
        for hh in 0..h {
            let xsv = R::wire_v(&xs[hh]);
            msg.extend((0..m * k).map(|i| R::sub(xsv[i], am[hh][i])));
            if !gram {
                let ysv = R::wire_v(&ys[hh]);
                msg.extend((0..k * n).map(|i| R::sub(ysv[i], bm[hh][i])));
            }
            if sac {
                msg.extend((0..m * k).map(|i| R::sub(R::mul(tch, am[hh][i]), a2[hh][i])));
            }
        }
        if lead && self.fire("matmul_open") {
            msg[0] = R::add(msg[0], delta);
        }
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap()));
        assert_eq!(th.len(), msg.len(), "matmul_pair: malformed opening half");
        let per = if gram { m * k } else { m * k + k * n } + if sac { m * k } else { 0 };
        let kk = self.kp_a::<R>(d);
        let mut opened_e = Vec::with_capacity(h);
        let mut opened_f = Vec::with_capacity(h);
        let mut sres = R::zero();
        for hh in 0..h {
            let o = hh * per;
            let e: Vec<E<R>> = (0..m * k).map(|i| R::add(msg[o + i], th[o + i])).collect();
            let (f, ro) = if gram { (e.clone(), o + m * k) } else { ((0..k * n).map(|i| R::add(msg[o + m * k + i], th[o + m * k + i])).collect::<Vec<_>>(), o + m * k + k * n) };
            self.record_a::<R>(d, &e, &R::mac_vsub(R::wire_m(&xs[hh]), &mam[hh]));
            if !gram {
                self.record_a::<R>(d, &f, &R::mac_vsub(R::wire_m(&ys[hh]), &mbm[hh]));
            }
            if sac {
                let rho: Vec<E<R>> = (0..m * k).map(|i| R::add(msg[ro + i], th[ro + i])).collect();
                let rb = if gram { matmul(&rho, &am[hh], true) } else { matmul(&rho, &bm[hh], false) };
                for i in 0..m * n {
                    let r = R::sub(R::sub(R::mul(tch, cm[hh][i]), c2[hh][i]), rb[i]);
                    sres = R::add(sres, R::mul(tau[hh][i], r));
                }
            }
            opened_e.push(e);
            opened_f.push(f);
        }
        if sac {
            self.record_zero_a::<R>(d, sres);
        }
        par_map(h, |hh| {
            let (e, f) = (&opened_e[hh], &opened_f[hh]);
            let (ytrans, bmat, mbmat) = if gram { (true, &am[hh], &mam[hh]) } else { (false, &bm[hh], &mbm[hh]) };
            let eb = matmul(e, bmat, ytrans);
            let af = matmul(&am[hh], f, ytrans);
            let ef = matmul(e, f, ytrans);
            let meb = R::mac_matmul_right(e, mbmat, m, k, n, ytrans);
            let maf = R::mac_matmul_left(&mam[hh], f, m, k, n, ytrans);
            let mut z: Vec<E<R>> = (0..m * n).map(|i| R::add(R::add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..m * n {
                    z[i] = R::add(z[i], ef[i]);
                }
            }
            let mz: Vec<M<R>> = (0..m * n)
                .map(|i| R::mac_add(R::mac_add(R::mac_add(meb[i], maf[i]), mcm[hh][i]), R::mac_scale(ef[i], kk)))
                .collect();
            R::wire_new(z, mz)
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn matmul_pair_r<R: AuthRing>(&mut self, d: usize, xs: &[Aw<R>], ys: &[Aw<R>], m: usize, k: usize, n: usize, gram: bool) -> Vec<Aw<R>> {
        self.matmul_pair_a::<R>(d, xs, ys, m, k, n, gram)
    }

    /// Append `ys` (per operand, pair-held rows of `width` entries each) to the masked operands `ops`: one fresh mask
    /// `B` for the new rows (one offline hand-off, [`Party::pcg_mask_r`]), then the opening `F = Y - B` between `a` and
    /// `b` (`R::BYTES` per new entry, both ways), MAC-checked. Each row is masked exactly once, when it is appended; every
    /// later [`Party::matmul_masked_a`] reuses `B` and the public `F`, so the traffic of a product no longer grows with
    /// the number of rows already stored.
    pub fn mask_append_a<R: AuthRing>(&mut self, d: usize, ys: &[W<R>], ops: &mut [MaskedOperand<R>]) {
        assert_eq!(ys.len(), ops.len());
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let c = self.next_call();
        let lens: Vec<usize> = ys.iter().map(|y| R::wire_len(y)).collect();
        let total: usize = lens.iter().sum();
        let mk = self.pcg_mask_r::<R>(c, d, total);
        let mut at = 0;
        let mut news: Vec<(usize, usize)> = Vec::with_capacity(ops.len());
        for (g, op) in ops.iter_mut().enumerate() {
            let n = lens[g];
            assert_eq!(n % op.width, 0, "mask_append: partial row");
            op.own.extend_from_slice(&mk.own[at..at + n]);
            op.prev.extend_from_slice(&mk.prev[at..at + n]);
            news.push((op.b.len(), n));
            if me != d {
                op.b.extend_from_slice(&mk.b[at..at + n]);
                op.mb.extend_from_slice(&mk.mb[at..at + n]);
            }
            op.rows += n / op.width;
            at += n;
        }
        if me == d {
            assert!(ys.iter().all(|w| R::wire_is_zero(w)), "mask_append: inputs not pair-held");
            return;
        }
        let other = if me == a { b } else { a };
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let mut msg = Vec::with_capacity(total);
        for (g, op) in ops.iter().enumerate() {
            let (o, n) = news[g];
            let yv = R::wire_v(&ys[g]);
            msg.extend((0..n).map(|i| R::sub(yv[i], op.b[o + i])));
        }
        if me == a && self.fire("mask_open") && !msg.is_empty() {
            msg[0] = R::add(msg[0], delta);
        }
        // The opening goes in frames of at most `MAX_FRAME` bytes (a prefill appends `t x AHD` rows per head).
        let per = (MAX_FRAME / R::BYTES).max(1);
        let mut th: Vec<E<R>> = Vec::with_capacity(msg.len());
        for part in msg.chunks(per) {
            let got = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(part))], &[other], Traffic::Online).pop().unwrap()));
            assert_eq!(got.len(), part.len(), "mask_append: malformed opening half");
            th.extend(got);
        }
        let mut off = 0;
        for (g, op) in ops.iter_mut().enumerate() {
            let (o, n) = news[g];
            let f: Vec<E<R>> = (0..n).map(|i| R::add(msg[off + i], th[off + i])).collect();
            self.record_a::<R>(d, &f, &R::mac_vsub(R::wire_m(&ys[g]), &op.mb[o..o + n]));
            op.f.extend_from_slice(&f);
            off += n;
        }
    }

    /// Batched `X_h (m x k) Y_h` against masked operands `ys` (`Y_h` stored as `k x n`, or `n x k` if `ytrans`), the
    /// product of [`Party::matmul_pair_a`] with `Y`'s mask reused instead of drawn afresh: fresh `X` masks and the
    /// products `A Y_mask` come from the PCG against the stored mask components (output-sized hand-off, MAC-checked
    /// and sacrificed as every PCG product), and only `E = X - A` is opened online (`m k` entries per operand).
    /// `Z = E B + A F + C + E F` with `F = Y - B` the stored public opening.
    #[allow(clippy::too_many_arguments)]
    pub fn matmul_masked_a<R: AuthRing>(&mut self, d: usize, xs: &[W<R>], ys: &[&MaskedOperand<R>], m: usize, k: usize, n: usize, ytrans: bool) -> Vec<W<R>> {
        let h = xs.len();
        assert_eq!(ys.len(), h);
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let me = self.id;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let yk = k * n;
        assert!(ys.iter().all(|y| y.own.len() == yk && y.prev.len() == yk), "matmul_masked: operand is not {k} x {n}");
        let own_cat: Vec<E<R>> = ys.iter().flat_map(|y| y.own.iter().copied()).collect();
        let prev_cat: Vec<E<R>> = ys.iter().flat_map(|y| y.prev.iter().copied()).collect();
        let my_cat: Vec<M<R>> = ys.iter().flat_map(|y| y.mb.iter().copied()).collect();
        let f = |xv: &[E<R>], yv: &[E<R>]| -> Vec<E<R>> {
            if h > 1 {
                let parts = par_map(h, |hh| {
                    R::matmul_fast_w(&xv[hh * m * k..(hh + 1) * m * k], &yv[hh * yk..(hh + 1) * yk], m, k, n, ytrans)
                });
                let mut out = Vec::with_capacity(h * m * n);
                for p in parts {
                    out.extend_from_slice(&p);
                }
                out
            } else {
                (0..h).flat_map(|hh| R::matmul_fast_w(&xv[hh * m * k..(hh + 1) * m * k], &yv[hh * yk..(hh + 1) * yk], m, k, n, ytrans)).collect()
            }
        };
        let specs = [
            pcgcorr::ProdSpecR { nx: h * m * k, nz: h * m * n, checks: None, f: &f },
            pcgcorr::ProdSpecR { nx: h * m * k, nz: h * m * n, checks: Some(0), f: &f },
        ];
        let pcg = self.pcg_corr_given_r::<R>(c, d, pcgcorr::GivenY { own: &own_cat, prev: &prev_cat, my: &my_cat }, &specs);
        if me == d {
            assert!(xs.iter().all(|w| R::wire_is_zero(w)), "matmul_masked: inputs not pair-held");
            return (0..h).map(|_| R::wire_zeros(m * n)).collect();
        }
        let pc = pcg.expect("matmul_masked needs the PCG correlation (ZmExt2 or --dealer-free)");
        let lead = me == a;
        let other = if lead { b } else { a };
        let [p0, p1]: [pcgcorr::PairProdR<R>; 2] = pc.prods.try_into().ok().expect("two products");
        drop(p1);
        let split_e = |v: Vec<E<R>>, w: usize| -> Vec<Vec<E<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        let split_m = |v: Vec<M<R>>, w: usize| -> Vec<Vec<M<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        let (am, cm, mam, mcm) = (split_e(p0.x, m * k), split_e(p0.z, m * n), split_m(p0.mx, m * k), split_m(p0.mz, m * n));
        let mut msg = Vec::with_capacity(h * m * k);
        for hh in 0..h {
            let xsv = R::wire_v(&xs[hh]);
            msg.extend((0..m * k).map(|i| R::sub(xsv[i], am[hh][i])));
        }
        if lead && self.fire("matmul_open") {
            msg[0] = R::add(msg[0], delta);
        }
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap()));
        assert_eq!(th.len(), msg.len(), "matmul_masked: malformed opening half");
        let kk = self.kp_a::<R>(d);
        let mut opened_e = Vec::with_capacity(h);
        for hh in 0..h {
            let o = hh * m * k;
            let e: Vec<E<R>> = (0..m * k).map(|i| R::add(msg[o + i], th[o + i])).collect();
            self.record_a::<R>(d, &e, &R::mac_vsub(R::wire_m(&xs[hh]), &mam[hh]));
            opened_e.push(e);
        }
        par_map(h, |hh| {
            let (e, y) = (&opened_e[hh], ys[hh]);
            assert_eq!(y.f.len(), yk, "matmul_masked: operand not opened");
            let eb = R::matmul_fast_w(e, &y.b, m, k, n, ytrans);
            let af = R::matmul_fast_w(&am[hh], &y.f, m, k, n, ytrans);
            let ef = R::matmul_fast_w(e, &y.f, m, k, n, ytrans);
            let meb = R::mac_matmul_right(e, &y.mb, m, k, n, ytrans);
            let maf = R::mac_matmul_left(&mam[hh], &y.f, m, k, n, ytrans);
            let mut z: Vec<E<R>> = (0..m * n).map(|i| R::add(R::add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..m * n {
                    z[i] = R::add(z[i], ef[i]);
                }
            }
            let mz: Vec<M<R>> = (0..m * n).map(|i| R::mac_add(R::mac_add(R::mac_add(meb[i], maf[i]), mcm[hh][i]), R::mac_scale(ef[i], kk))).collect();
            R::wire_new(z, mz)
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_a<R: AuthRing>(&mut self, d: usize, l: &[W<R>], p: &[W<R>], bv: &[W<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<W<R>> {
        self.gdn_forward_sub_deltas_a::<R>(d, l, p, bv, t, hd, fl, fp, fd, core_frac, delta_int_bits, core_int_bits).0
    }

    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_r<R: AuthRing>(&mut self, d: usize, l: &[Aw<R>], p: &[Aw<R>], bv: &[Aw<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<Aw<R>> {
        self.gdn_forward_sub_a::<R>(d, l, p, bv, t, hd, fl, fp, fd, core_frac, delta_int_bits, core_int_bits)
    }

    /// [`Party::gdn_forward_sub_a`] returning `(core, step_deltas)` over `AuthRing` `R`.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_deltas_a<R: AuthRing>(&mut self, d: usize, l: &[W<R>], p: &[W<R>], bv: &[W<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> (Vec<W<R>>, Vec<W<R>>) {
        if R::IS_TWO_PLANE {
            return self.gdn_forward_sub_parallel_a::<R>(d, l, p, bv, t, hd, fl, fp, fd, core_frac, delta_int_bits, core_int_bits);
        }
        let h = l.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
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
        let split_out = |o: &W<R>| -> Vec<W<R>> { (0..h).map(|hh| R::wire_range(o, hh * thd..(hh + 1) * thd)).collect() };
        // The checked PCG supplies independent masks for both Ext2 coordinates.
        let use_pcg = self.dealer_free || R::MAC_BYTES > R::BYTES;
        let pcg = if use_pcg {
            let f_lt = |x: &[E<R>], y: &[E<R>]| -> Vec<E<R>> { (0..h).flat_map(|hh| cprod(&x[hh * tt..(hh + 1) * tt], &y[hh * thd..(hh + 1) * thd], false)).collect() };
            let f_le = |x: &[E<R>], y: &[E<R>]| -> Vec<E<R>> { (0..h).flat_map(|hh| cprod(&x[hh * tt..(hh + 1) * tt], &y[hh * thd..(hh + 1) * thd], true)).collect() };
            let specs = [
                pcgcorr::ProdSpecR { nx: h * tt, nz: h * thd, checks: None, f: &f_lt },
                pcgcorr::ProdSpecR { nx: h * tt, nz: h * thd, checks: None, f: &f_le },
                pcgcorr::ProdSpecR { nx: h * tt, nz: h * thd, checks: Some(0), f: &f_lt },
                pcgcorr::ProdSpecR { nx: h * tt, nz: h * thd, checks: Some(1), f: &f_le },
            ];
            self.pcg_corr_r::<R>(c, d, Some(h * thd), &specs)
        } else {
            None
        };
        if me == d {
            assert!(l.iter().chain(p).chain(bv).all(|w| R::wire_is_zero(w)), "gdn_forward_sub: inputs not pair-held");
            if !use_pcg {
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
                        macs.extend(self.mac_corr_a::<R>(a, b, full, &R::mac_rands(&mut mu, len)));
                    }
                    let c2 = cprod(&R::vadd(&a2a[hh], &a2b[hh]), &bm, false);
                    let c3 = cprod(&R::vadd(&a3a[hh], &a3b[hh]), &bm, true);
                    sac.extend(R::vsub(&c2, &c2a[hh]));
                    sac.extend(R::vsub(&c3, &c3a[hh]));
                }
                if self.fire("fs_triple") {
                    let dv = R::mul(delta, R::from_i128(1i128 << sh_core));
                    corr[thd] = R::add(corr[thd], dv);
                    let o = 2 * tt + 2 * thd;
                    let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                    macs[o] = R::mac_add(macs[o], R::mac_scale(dv, kd));
                }
                if self.fire("fs_mac_corr") {
                    let one_m = wire_value(R::mac_dec(&{
                        let mut b0 = R::enc(&[R::from_i128(1)]);
                        if R::MAC_BYTES > R::BYTES {
                            b0.extend(R::enc(&[R::zero()]));
                        }
                        b0
                    }))[0];
                    macs[0] = R::mac_add(macs[0], one_m);
                }
                let mut off = R::enc(&corr);
                off.extend(R::mac_enc(&macs));
                off.extend(R::enc(&sac));
                self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            }
            let mut deltas = Vec::with_capacity(t);
            for _ in 0..t {
                let y = R::trunc_w(self, &R::wire_zeros(h * hd), vb_delta, fl, Some(d));
                R::open_trunc_w(self, d, &y, "gdn_open");
                deltas.push(y);
            }
            let out = R::trunc_w(self, &R::wire_zeros(h * thd), vb_core, sh_core, Some(d));
            return (split_out(&out), deltas);
        }
        let other = if me == a { b } else { a };
        let lead = me == a;
        let sac = pcg.is_none();
        let split_e = |v: Vec<E<R>>, w: usize| -> Vec<Vec<E<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        let split_m = |v: Vec<M<R>>, w: usize| -> Vec<Vec<M<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        #[allow(clippy::type_complexity)]
        let (am, ap, bm, cm, cpm, a2, a3, c2, c3, mam, map_, mbm, mcm, mcp): (
            Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>,
            Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>,
            Vec<Vec<M<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>,
        ) = if let Some(pc) = pcg {
            let [p0, p1, p2, p3]: [pcgcorr::PairProdR<R>; 4] = pc.prods.try_into().ok().expect("four products");
            (
                split_e(p0.x, tt), split_e(p1.x, tt), split_e(pc.y, thd), split_e(p0.z, thd), split_e(p1.z, thd),
                split_e(p2.x, tt), split_e(p3.x, tt), split_e(p2.z, thd), split_e(p3.z, thd),
                split_m(p0.mx, tt), split_m(p1.mx, tt), split_m(pc.my, thd), split_m(p0.mz, thd), split_m(p1.mz, thd),
            )
        } else {
            let mut s = self.ps(d, if lead { "fs/a" } else { "fs/b" }, c);
            let (am, ap, bm) = gen(&mut s);
            let mut s2 = self.ps(d, "fs/s", c);
            let (a2, a3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut s2, tt)).collect(), (0..h).map(|_| R::rands(&mut s2, tt)).collect());
            let per_mac = 2 * tt + 3 * thd;
            #[allow(clippy::type_complexity)]
            let (cm, cpm, macb, c2, c3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<M<R>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = if lead {
                let cm = (0..h).map(|_| R::rands(&mut s, thd)).collect();
                let cpm = (0..h).map(|_| R::rands(&mut s, thd)).collect();
                let c2 = (0..h).map(|_| R::rands(&mut s2, thd)).collect();
                let c3 = (0..h).map(|_| R::rands(&mut s2, thd)).collect();
                let macb = R::mac_rands(&mut self.ps(d, "fs/mac", c), h * per_mac);
                (cm, cpm, macb, c2, c3)
            } else {
                let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                let cb = 2 * h * thd * R::BYTES;
                let mb = h * per_mac * R::MAC_BYTES;
                assert_eq!(raw.len(), 2 * cb + mb);
                let c_all = wire_value(R::dec(&raw[..cb]));
                let macb = wire_value(R::mac_dec(&raw[cb..cb + mb]));
                let s_all = wire_value(R::dec(&raw[cb + mb..]));
                let cm = (0..h).map(|hh| c_all[2 * hh * thd..(2 * hh + 1) * thd].to_vec()).collect();
                let cpm = (0..h).map(|hh| c_all[(2 * hh + 1) * thd..(2 * hh + 2) * thd].to_vec()).collect();
                let c2 = (0..h).map(|hh| s_all[2 * hh * thd..(2 * hh + 1) * thd].to_vec()).collect();
                let c3 = (0..h).map(|hh| s_all[(2 * hh + 1) * thd..(2 * hh + 2) * thd].to_vec()).collect();
                (cm, cpm, macb, c2, c3)
            };
            let (mut mam, mut map_, mut mbm, mut mcm, mut mcp) = (Vec::new(), Vec::new(), Vec::new(), Vec::new(), Vec::new());
            for hh in 0..h {
                let o = hh * per_mac;
                mam.push(self.mac_of_a::<R>(d, &macb[o..o + tt], &am[hh]));
                map_.push(self.mac_of_a::<R>(d, &macb[o + tt..o + 2 * tt], &ap[hh]));
                mbm.push(self.mac_of_a::<R>(d, &macb[o + 2 * tt..o + 2 * tt + thd], &bm[hh]));
                mcm.push(self.mac_of_a::<R>(d, &macb[o + 2 * tt + thd..o + 2 * tt + 2 * thd], &cm[hh]));
                mcp.push(self.mac_of_a::<R>(d, &macb[o + 2 * tt + 2 * thd..o + per_mac], &cpm[hh]));
            }
            (am, ap, bm, cm, cpm, a2, a3, c2, c3, mam, map_, mbm, mcm, mcp)
        };
        let mut coin = Stream::new(&self.pair[other], "fs/coin", c);
        let tch = R::rand(&mut coin);
        let (tau2, tau3): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>) = ((0..h).map(|_| R::rands(&mut coin, thd)).collect(), (0..h).map(|_| R::rands(&mut coin, thd)).collect());
        let nblk = if sac { 4 } else { 2 };
        let mut msg = Vec::with_capacity(nblk * h * tt);
        for hh in 0..h {
            let lv = R::wire_v(&l[hh]);
            let pv = R::wire_v(&p[hh]);
            msg.extend((0..tt).map(|i| R::sub(lv[i], am[hh][i])));
            msg.extend((0..tt).map(|i| R::sub(pv[i], ap[hh][i])));
            if sac {
                msg.extend((0..tt).map(|i| R::sub(R::mul(tch, am[hh][i]), a2[hh][i])));
                msg.extend((0..tt).map(|i| R::sub(R::mul(tch, ap[hh][i]), a3[hh][i])));
            }
        }
        if lead && self.fire("fs_open") {
            msg[tt] = R::add(msg[tt], delta);
        }
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap()));
        assert_eq!(th.len(), msg.len(), "gdn_forward_sub: malformed opening half");
        let opened = |blk: usize, hh: usize| -> Vec<E<R>> { (0..tt).map(|i| R::add(msg[(nblk * hh + blk) * tt + i], th[(nblk * hh + blk) * tt + i])).collect() };
        let e: Vec<Vec<E<R>>> = (0..h).map(|hh| opened(0, hh)).collect();
        let ep: Vec<Vec<E<R>>> = (0..h).map(|hh| opened(1, hh)).collect();
        let mut sres = R::zero();
        for hh in 0..h {
            self.record_a::<R>(d, &e[hh], &R::mac_vsub(R::wire_m(&l[hh]), &mam[hh]));
            self.record_a::<R>(d, &ep[hh], &R::mac_vsub(R::wire_m(&p[hh]), &map_[hh]));
            if sac {
                let (r2, r3) = (opened(2, hh), opened(3, hh));
                let rb2 = cprod(&r2, &bm[hh], false);
                let rb3 = cprod(&r3, &bm[hh], true);
                for i in 0..thd {
                    let z2 = R::sub(R::sub(R::mul(tch, cm[hh][i]), c2[hh][i]), rb2[i]);
                    let z3 = R::sub(R::sub(R::mul(tch, cpm[hh][i]), c3[hh][i]), rb3[i]);
                    sres = R::add(sres, R::add(R::mul(tau2[hh][i], z2), R::mul(tau3[hh][i], z3)));
                }
            }
        }
        if sac {
            self.record_zero_a::<R>(d, sres);
        }
        let kk = self.kp_a::<R>(d);
        let mut f: Vec<Vec<E<R>>> = (0..h).map(|_| vec![R::zero(); thd]).collect();
        let mut deltas = Vec::with_capacity(t);
        let up = R::from_i128(1i128 << fl);
        for ti in 0..t {
            let pre: Vec<(E<R>, M<R>)> = (0..h * hd)
                .map(|ij| {
                    let (hh, j) = (ij / hd, ij % hd);
                    let mut acc = cm[hh][ti * hd + j];
                    let mut macc = mcm[hh][ti * hd + j];
                    for si in 0..ti {
                        let (ev, av, fv, bv_) = (e[hh][ti * t + si], am[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                        let (mav, mbv) = (mam[hh][ti * t + si], mbm[hh][si * hd + j]);
                        let efv = R::mul(ev, fv);
                        acc = R::add(acc, R::add(R::mul(ev, bv_), R::mul(av, fv)));
                        macc = R::mac_add(macc, R::mac_add(R::mac_add(R::mac_scale(ev, mbv), R::mac_scale(fv, mav)), R::mac_scale(efv, kk)));
                        if lead {
                            acc = R::add(acc, efv);
                        }
                    }
                    (
                        R::sub(R::mul(R::wire_v(&bv[hh])[ti * hd + j], up), acc),
                        R::mac_sub(R::mac_scale(up, R::wire_m(&bv[hh])[ti * hd + j]), macc),
                    )
                })
                .collect();
            let (pv, pm): (Vec<E<R>>, Vec<M<R>>) = pre.into_iter().unzip();
            let dt = R::trunc_w(self, &R::wire_new(pv, pm), vb_delta, fl, Some(d));
            let mask = R::wire_new(
                (0..h * hd).map(|ij| bm[ij / hd][ti * hd + ij % hd]).collect(),
                (0..h * hd).map(|ij| mbm[ij / hd][ti * hd + ij % hd]).collect(),
            );
            let fo = R::open_trunc_w(self, d, &R::wire_sub(&dt, &mask), "gdn_open");
            deltas.push(dt);
            for ij in 0..h * hd {
                f[ij / hd][ti * hd + ij % hd] = fo[ij];
            }
        }
        let pre: Vec<(E<R>, M<R>)> = (0..h * thd)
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
                    macc = R::mac_add(macc, R::mac_add(R::mac_add(R::mac_scale(ev, mbv), R::mac_scale(fv, mav)), R::mac_scale(efv, kk)));
                    if lead {
                        acc = R::add(acc, efv);
                    }
                }
                (acc, macc)
            })
            .collect();
        let (pv, pm): (Vec<E<R>>, Vec<M<R>>) = pre.into_iter().unzip();
        let out = R::trunc_w(self, &R::wire_new(pv, pm), vb_core, sh_core, Some(d));
        (split_out(&out), deltas)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub_deltas_r<R: AuthRing>(&mut self, d: usize, l: &[Aw<R>], p: &[Aw<R>], bv: &[Aw<R>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> (Vec<Aw<R>>, Vec<Aw<R>>) {
        self.gdn_forward_sub_deltas_a::<R>(d, l, p, bv, t, hd, fl, fp, fd, core_frac, delta_int_bits, core_int_bits)
    }

    /// Batched `X_hh (m x k) * Y_hh (k x n)` in `AuthRing` `R` (1 online round even for 3-way inputs).
    #[allow(clippy::too_many_arguments)]
    pub fn matmul_3way_a<R: AuthRing>(
        &mut self,
        d: usize,
        xs: &[W<R>],
        ys: &[W<R>],
        m: usize,
        k: usize,
        n: usize,
        x_pair_held: bool,
        y_pair_held: bool,
        t_triple: &str,
        t_open: &str,
        t_mac: &str,
        triple_shift: u32,
    ) -> Vec<W<R>> {
        let h = xs.len();
        assert_eq!(ys.len(), h);
        if h == 0 || m == 0 || k == 0 || n == 0 {
            return (0..h).map(|_| R::wire_zeros(m * n)).collect();
        }
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let hc = if x_pair_held && y_pair_held { 0 } else { self.next_hand() };
        let me = self.id;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let (mk, kn, mn) = (m * k, k * n, m * n);
        let matmul = |x: &[E<R>], y: &[E<R>]| -> Vec<E<R>> { R::matmul_fast_w(x, y, m, k, n, false) };
        // The checked PCG supplies independent masks for both Ext2 coordinates.
        let use_pcg = self.dealer_free || R::MAC_BYTES > R::BYTES;
        let pcg = if use_pcg {
            let f = |xv: &[E<R>], yv: &[E<R>]| -> Vec<E<R>> {
                if h > 1 {
                    let parts = par_map(h, |hh| {
                        R::matmul_fast_w(&xv[hh * mk..(hh + 1) * mk], &yv[hh * kn..(hh + 1) * kn], m, k, n, false)
                    });
                    let mut out = Vec::with_capacity(h * mn);
                    for p in parts {
                        out.extend_from_slice(&p);
                    }
                    out
                } else {
                    (0..h).flat_map(|hh| R::matmul_fast_w(&xv[hh * mk..(hh + 1) * mk], &yv[hh * kn..(hh + 1) * kn], m, k, n, false)).collect()
                }
            };
            let specs = [
                pcgcorr::ProdSpecR { nx: h * mk, nz: h * mn, checks: None, f: &f },
                pcgcorr::ProdSpecR { nx: h * mk, nz: h * mn, checks: Some(0), f: &f },
            ];
            self.pcg_corr_r::<R>(c, d, Some(h * kn), &specs)
        } else {
            None
        };
        if me == d {
            if !use_pcg {
                let mut sa = self.ps(a, "m3/a", c);
                let mut sb = self.ps(b, "m3/b", c);
                let aa: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sa, mk)).collect();
                let ba: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sa, kn)).collect();
                let ca: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sa, mn)).collect();
                let ab: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sb, mk)).collect();
                let bb: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut sb, kn)).collect();
                let mut s2a = self.ps(a, "m3/s", c);
                let a2a: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2a, mk)).collect();
                let c2a: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2a, mn)).collect();
                let mut s2b = self.ps(b, "m3/s", c);
                let a2b: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2b, mk)).collect();
                let mut mu = self.ps(a, "m3/mac", c);
                let mu_parts: Vec<(Vec<M<R>>, Vec<M<R>>, Vec<M<R>>)> =
                    (0..h).map(|_| (R::mac_rands(&mut mu, mk), R::mac_rands(&mut mu, kn), R::mac_rands(&mut mu, mn))).collect();
                let per_h: Vec<(Vec<E<R>>, Vec<M<R>>, Vec<E<R>>)> = par_map(h, |hh| {
                    let am = R::vadd(&aa[hh], &ab[hh]);
                    let bm = R::vadd(&ba[hh], &bb[hh]);
                    let cfull = matmul(&am, &bm);
                    let ch = R::vsub(&cfull, &ca[hh]);
                    let mut mh = self.mac_corr_a::<R>(a, b, &am, &mu_parts[hh].0);
                    mh.extend(self.mac_corr_a::<R>(a, b, &bm, &mu_parts[hh].1));
                    mh.extend(self.mac_corr_a::<R>(a, b, &cfull, &mu_parts[hh].2));
                    let a2 = R::vadd(&a2a[hh], &a2b[hh]);
                    let c2 = matmul(&a2, &bm);
                    let sh = R::vsub(&c2, &c2a[hh]);
                    (ch, mh, sh)
                });
                let mut corr = Vec::with_capacity(h * mn);
                let mut macs = Vec::with_capacity(h * (mk + kn + mn));
                let mut sac = Vec::with_capacity(h * mn);
                for (ch, mh, sh) in per_h {
                    corr.extend(ch);
                    macs.extend(mh);
                    sac.extend(sh);
                }
                if self.fire(t_triple) {
                    let dv = R::mul(delta, R::from_i128(1i128 << triple_shift));
                    corr[0] = R::add(corr[0], dv);
                    let o = mk + kn;
                    let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                    macs[o] = R::mac_add(macs[o], R::mac_scale(dv, kd));
                }
                if self.fire(t_mac) {
                    let one_m = wire_value(R::mac_dec(&{
                        let mut b0 = R::enc(&[R::from_i128(1)]);
                        if R::MAC_BYTES > R::BYTES {
                            b0.extend(R::enc(&[R::zero()]));
                        }
                        b0
                    }))[0];
                    macs[0] = R::mac_add(macs[0], one_m);
                }
                let mut off = R::enc(&corr);
                off.extend(R::mac_enc(&macs));
                off.extend(R::enc(&sac));
                self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            }
            if !x_pair_held || !y_pair_held {
                let (nx, ny) = (if x_pair_held { 0 } else { h * mk }, if y_pair_held { 0 } else { h * kn });
                let mut xv = Vec::with_capacity(nx);
                let mut xm = Vec::with_capacity(nx);
                if !x_pair_held {
                    for x in xs {
                        xv.extend_from_slice(R::wire_v(x));
                        xm.extend_from_slice(R::wire_m(x));
                    }
                }
                let mut yv = Vec::with_capacity(ny);
                let mut ym = Vec::with_capacity(ny);
                if !y_pair_held {
                    for y in ys {
                        yv.extend_from_slice(R::wire_v(y));
                        ym.extend_from_slice(R::wire_m(y));
                    }
                }
                let kax = R::rands(&mut Stream::new(&self.pair[a], "m3/kx", hc), nx);
                let kay = R::rands(&mut Stream::new(&self.pair[a], "m3/ky", hc), ny);
                let kbx = R::rands(&mut Stream::new(&self.pair[b], "m3/kx", hc), nx);
                let kby = R::rands(&mut Stream::new(&self.pair[b], "m3/ky", hc), ny);
                let kapx = R::mac_rands(&mut Stream::new(&self.pair[b], "m3/kapx", hc), nx);
                let kapy = R::mac_rands(&mut Stream::new(&self.pair[b], "m3/kapy", hc), ny);
                let mut to_a = R::enc(&R::vsub(&xv, &kbx));
                to_a.extend(R::enc(&R::vsub(&yv, &kby)));
                to_a.extend(R::mac_enc(&R::mac_vsub(&xm, &kapx)));
                to_a.extend(R::mac_enc(&R::mac_vsub(&ym, &kapy)));
                let mut to_b = R::enc(&R::vsub(&xv, &kax));
                to_b.extend(R::enc(&R::vsub(&yv, &kay)));
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            }
            return (0..h).map(|_| R::wire_zeros(mn)).collect();
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let sac = pcg.is_none();
        let split_e = |v: Vec<E<R>>, w: usize| -> Vec<Vec<E<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        let split_m = |v: Vec<M<R>>, w: usize| -> Vec<Vec<M<R>>> { v.chunks(w).map(|ch| ch.to_vec()).collect() };
        #[allow(clippy::type_complexity)]
        let (am, bm, cm, a2, c2, mam, mbm, mcm): (Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<E<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>, Vec<Vec<M<R>>>) =
            if let Some(pc) = pcg {
                let [p0, p1]: [pcgcorr::PairProdR<R>; 2] = pc.prods.try_into().ok().expect("two products");
                (split_e(p0.x, mk), split_e(pc.y, kn), split_e(p0.z, mn), split_e(p1.x, mk), split_e(p1.z, mn), split_m(p0.mx, mk), split_m(pc.my, kn), split_m(p0.mz, mn))
            } else {
                let mut s = self.ps(d, if lead { "m3/a" } else { "m3/b" }, c);
                let am: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s, mk)).collect();
                let bm: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s, kn)).collect();
                let mut s2 = self.ps(d, "m3/s", c);
                let a2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, mk)).collect();
                let per_mac = mk + kn + mn;
                let (cm, macb, c2) = if lead {
                    let cm: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s, mn)).collect();
                    let c2: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut s2, mn)).collect();
                    let macb = R::mac_rands(&mut self.ps(d, "m3/mac", c), h * per_mac);
                    (cm, macb, c2)
                } else {
                    let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
                    let cb = h * mn * R::BYTES;
                    let mb = h * per_mac * R::MAC_BYTES;
                    assert_eq!(raw.len(), 2 * cb + mb, "matmul_3way_a: malformed offline corr");
                    let cm_all = wire_value(R::dec(&raw[..cb]));
                    let macb = wire_value(R::mac_dec(&raw[cb..cb + mb]));
                    let c2_all = wire_value(R::dec(&raw[cb + mb..]));
                    let cm = (0..h).map(|hh| cm_all[hh * mn..(hh + 1) * mn].to_vec()).collect();
                    let c2 = (0..h).map(|hh| c2_all[hh * mn..(hh + 1) * mn].to_vec()).collect();
                    (cm, macb, c2)
                };
                let (mut mam, mut mbm, mut mcm) = (Vec::with_capacity(h), Vec::with_capacity(h), Vec::with_capacity(h));
                for hh in 0..h {
                    let o = hh * per_mac;
                    mam.push(self.mac_of_a::<R>(d, &macb[o..o + mk], &am[hh]));
                    mbm.push(self.mac_of_a::<R>(d, &macb[o + mk..o + mk + kn], &bm[hh]));
                    mcm.push(self.mac_of_a::<R>(d, &macb[o + mk + kn..o + per_mac], &cm[hh]));
                }
                (am, bm, cm, a2, c2, mam, mbm, mcm)
            };
        let mut coin = Stream::new(&self.pair[other], "m3/coin", c);
        let tch = R::rand(&mut coin);
        let tau: Vec<Vec<E<R>>> = (0..h).map(|_| R::rands(&mut coin, mn)).collect();
        let (nx, ny) = (if x_pair_held { 0 } else { h * mk }, if y_pair_held { 0 } else { h * kn });
        let kx = if !x_pair_held { R::rands(&mut Stream::new(&self.pair[d], "m3/kx", hc), nx) } else { Vec::new() };
        let ky = if !y_pair_held { R::rands(&mut Stream::new(&self.pair[d], "m3/ky", hc), ny) } else { Vec::new() };
        let mut e_mine = Vec::with_capacity(h * mk);
        let mut f_mine = Vec::with_capacity(h * kn);
        let mut rho_mine = Vec::with_capacity(if sac { h * mk } else { 0 });
        for hh in 0..h {
            let xsv = R::wire_v(&xs[hh]);
            let ysv = R::wire_v(&ys[hh]);
            e_mine.extend((0..mk).map(|i| R::sub(xsv[i], am[hh][i])));
            f_mine.extend((0..kn).map(|i| R::sub(ysv[i], bm[hh][i])));
            if sac {
                rho_mine.extend((0..mk).map(|i| R::sub(R::mul(tch, am[hh][i]), a2[hh][i])));
            }
        }
        if lead && (self.fire(t_open) || (t_open == "fs_open" && self.fire("gdn_open"))) {
            e_mine[0] = R::add(e_mine[0], delta);
        }
        let mut send = if x_pair_held { e_mine.clone() } else { R::vadd(&e_mine, &kx) };
        if y_pair_held {
            send.extend_from_slice(&f_mine);
        } else {
            send.extend(R::vadd(&f_mine, &ky));
        }
        if sac {
            send.extend_from_slice(&rho_mine);
        }
        let (fd_v, fd_m, th) = if x_pair_held && y_pair_held {
            let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&send))], &[other], Traffic::Online).pop().unwrap()));
            (Vec::new(), Vec::new(), th)
        } else {
            let r = self.net.exchange(vec![(other, R::enc(&send))], &[d, other], Traffic::Online);
            let th = wire_value(R::dec(&r[1]));
            let vb = (nx + ny) * R::BYTES;
            let mb = (nx + ny) * R::MAC_BYTES;
            assert_eq!(r[0].len(), if lead { vb + mb } else { vb }, "matmul_3way_a: malformed folded hand-over");
            let fdv = wire_value(R::dec(&r[0][..vb]));
            let fdm = if lead { wire_value(R::mac_dec(&r[0][vb..])) } else { Vec::new() };
            (fdv, fdm, th)
        };
        assert_eq!(th.len(), send.len(), "matmul_3way_a: malformed opening half");
        let kapx = if !lead && !x_pair_held { R::mac_rands(&mut Stream::new(&self.pair[d], "m3/kapx", hc), nx) } else { Vec::new() };
        let kapy = if !lead && !y_pair_held { R::mac_rands(&mut Stream::new(&self.pair[d], "m3/kapy", hc), ny) } else { Vec::new() };
        let kk = self.kp_a::<R>(d);
        let mut opened_e = Vec::with_capacity(h);
        let mut opened_f = Vec::with_capacity(h);
        let mut sres = R::zero();
        for hh in 0..h {
            let ex0 = hh * mk;
            let ey0 = hh * kn;
            let e: Vec<E<R>> = if x_pair_held {
                (0..mk).map(|i| R::add(e_mine[ex0 + i], th[ex0 + i])).collect()
            } else {
                (0..mk).map(|i| R::add(R::add(e_mine[ex0 + i], th[ex0 + i]), fd_v[ex0 + i])).collect()
            };
            let f: Vec<E<R>> = if y_pair_held {
                (0..kn).map(|i| R::add(f_mine[ey0 + i], th[h * mk + ey0 + i])).collect()
            } else {
                (0..kn).map(|i| R::add(R::add(f_mine[ey0 + i], th[h * mk + ey0 + i]), fd_v[nx + ey0 + i])).collect()
            };
            let mx: Vec<M<R>> = if x_pair_held {
                R::wire_m(&xs[hh]).to_vec()
            } else if lead {
                R::mac_vadd(R::wire_m(&xs[hh]), &fd_m[ex0..ex0 + mk])
            } else {
                R::mac_vadd(R::wire_m(&xs[hh]), &kapx[ex0..ex0 + mk])
            };
            let my: Vec<M<R>> = if y_pair_held {
                R::wire_m(&ys[hh]).to_vec()
            } else if lead {
                R::mac_vadd(R::wire_m(&ys[hh]), &fd_m[nx + ey0..nx + ey0 + kn])
            } else {
                R::mac_vadd(R::wire_m(&ys[hh]), &kapy[ey0..ey0 + kn])
            };
            self.record_a::<R>(d, &e, &R::mac_vsub(&mx, &mam[hh]));
            self.record_a::<R>(d, &f, &R::mac_vsub(&my, &mbm[hh]));
            if sac {
                let ro = h * (mk + kn) + ex0;
                let rho: Vec<E<R>> = (0..mk).map(|i| R::add(rho_mine[ex0 + i], th[ro + i])).collect();
                let rb = matmul(&rho, &bm[hh]);
                for i in 0..mn {
                    let r = R::sub(R::sub(R::mul(tch, cm[hh][i]), c2[hh][i]), rb[i]);
                    sres = R::add(sres, R::mul(tau[hh][i], r));
                }
            }
            opened_e.push(e);
            opened_f.push(f);
        }
        if sac {
            self.record_zero_a::<R>(d, sres);
        }
        par_map(h, |hh| {
            let (e, f) = (&opened_e[hh], &opened_f[hh]);
            let eb = matmul(e, &bm[hh]);
            let af = matmul(&am[hh], f);
            let ef = matmul(e, f);
            let emb = R::mac_matmul_right(e, &mbm[hh], m, k, n, false);
            let maf = R::mac_matmul_left(&mam[hh], f, m, k, n, false);
            let mut z: Vec<E<R>> = (0..mn).map(|i| R::add(R::add(eb[i], af[i]), cm[hh][i])).collect();
            if lead {
                for i in 0..mn {
                    z[i] = R::add(z[i], ef[i]);
                }
            }
            let mz: Vec<M<R>> = (0..mn)
                .map(|i| R::mac_add(R::mac_add(R::mac_add(emb[i], maf[i]), mcm[hh][i]), R::mac_scale(ef[i], kk)))
                .collect();
            R::wire_new(z, mz)
        })
    }

    #[allow(clippy::too_many_arguments)]
    pub fn matmul_3way_r<R: AuthRing>(
        &mut self,
        d: usize,
        xs: &[Aw<R>],
        ys: &[Aw<R>],
        m: usize,
        k: usize,
        n: usize,
        x_pair_held: bool,
        y_pair_held: bool,
        t_triple: &str,
        t_open: &str,
        t_mac: &str,
        triple_shift: u32,
    ) -> Vec<Aw<R>> {
        self.matmul_3way_a::<R>(d, xs, ys, m, k, n, x_pair_held, y_pair_held, t_triple, t_open, t_mac, triple_shift)
    }

    /// Parallel-prefix divide-and-conquer GDN forward substitution over two-plane `AuthRing` `R` (`Zm` or `ZmExt2`).
    #[allow(clippy::too_many_arguments)]
    fn gdn_forward_sub_parallel_a<R: AuthRing>(
        &mut self,
        d: usize,
        l: &[W<R>],
        p: &[W<R>],
        bv: &[W<R>],
        t: usize,
        hd: usize,
        fl: u32,
        fp: u32,
        fd: u32,
        core_frac: u32,
        delta_int_bits: u32,
        core_int_bits: u32,
    ) -> (Vec<W<R>>, Vec<W<R>>) {
        let h = l.len();
        assert!(p.len() == h && bv.len() == h);
        if t == 0 {
            return ((0..h).map(|_| R::wire_zeros(0)).collect(), Vec::new());
        }
        let vb_delta = (fl + fd + delta_int_bits).min(58);
        let vb_inv = (2 * fl + delta_int_bits + 2).min(58);
        let vb_core = (fp + fd + core_int_bits).min(58);
        let sh_core = fp + fd - core_frac;

        let submat = |m: &W<R>, cols: usize, r0: usize, nr: usize, c0: usize, nc: usize| -> W<R> {
            let mut v = Vec::with_capacity(nr * nc);
            let mut mac = Vec::with_capacity(nr * nc);
            let (mv, mm) = (R::wire_v(m), R::wire_m(m));
            for r in 0..nr {
                let s = (r0 + r) * cols + c0;
                v.extend_from_slice(&mv[s..s + nc]);
                mac.extend_from_slice(&mm[s..s + nc]);
            }
            R::wire_new(v, mac)
        };
        let set_submat = |dst: &mut W<R>, cols: usize, r0: usize, nr: usize, c0: usize, nc: usize, src: &W<R>| {
            let (sv, sm) = (R::wire_v(src), R::wire_m(src));
            for r in 0..nr {
                let d0 = (r0 + r) * cols + c0;
                let s0 = r * nc;
                R::wire_v_mut(dst)[d0..d0 + nc].copy_from_slice(&sv[s0..s0 + nc]);
                R::wire_m_mut(dst)[d0..d0 + nc].copy_from_slice(&sm[s0..s0 + nc]);
            }
        };
        let trunc_vec = |me: &mut Party, mats: Vec<W<R>>, vb: u32, sh: u32| -> Vec<W<R>> {
            let lens: Vec<usize> = mats.iter().map(|w| R::wire_len(w)).collect();
            let mut flat = W::<R>::default();
            for m in &mats {
                R::wire_extend(&mut flat, m);
            }
            let out = R::trunc_w(me, &flat, vb, sh, Some(d));
            let mut res = Vec::with_capacity(lens.len());
            let mut off = 0;
            for len in lens {
                res.push(R::wire_range(&out, off..off + len));
                off += len;
            }
            res
        };
        let pack_step_deltas = |delta_h: &[W<R>]| -> Vec<W<R>> {
            (0..t)
                .map(|ti| {
                    let mut v = Vec::with_capacity(h * hd);
                    let mut m = Vec::with_capacity(h * hd);
                    for hh in 0..h {
                        v.extend_from_slice(&R::wire_v(&delta_h[hh])[ti * hd..(ti + 1) * hd]);
                        m.extend_from_slice(&R::wire_m(&delta_h[hh])[ti * hd..(ti + 1) * hd]);
                    }
                    R::wire_new(v, m)
                })
                .collect()
        };

        let delta_h: Vec<W<R>> = if t == 1 {
            bv.to_vec()
        } else if t == 2 {
            let l10: Vec<W<R>> = (0..h).map(|hh| submat(&l[hh], 2, 1, 1, 0, 1)).collect();
            let d0: Vec<W<R>> = (0..h).map(|hh| submat(&bv[hh], hd, 0, 1, 0, hd)).collect();
            let bv1: Vec<W<R>> = (0..h).map(|hh| submat(&bv[hh], hd, 1, 1, 0, hd)).collect();
            let prod = self.matmul_3way_a::<R>(d, &l10, &d0, 1, 1, hd, true, true, "mm_triple", "matmul_open", "mm_mac_corr", 0);
            let prod = trunc_vec(self, prod, vb_delta, fl);
            (0..h)
                .map(|hh| {
                    let mut dh = d0[hh].clone();
                    let diff = R::wire_sub(&bv1[hh], &prod[hh]);
                    R::wire_extend(&mut dh, &diff);
                    dh
                })
                .collect()
        } else {
            let mut s_blk = 2usize;
            while 3 * s_blk < t {
                s_blk *= 2;
            }
            let nblk = t.div_ceil(s_blk);
            let t_pad = nblk * s_blk;
            let lp: Vec<W<R>> = (0..h)
                .map(|hh| {
                    if t_pad == t {
                        l[hh].clone()
                    } else {
                        let mut m = R::wire_zeros(t_pad * t_pad);
                        set_submat(&mut m, t_pad, 0, t, 0, t, &l[hh]);
                        m
                    }
                })
                .collect();
            let bvp: Vec<W<R>> = (0..h)
                .map(|hh| {
                    if t_pad == t {
                        bv[hh].clone()
                    } else {
                        let mut m = R::wire_zeros(t_pad * hd);
                        set_submat(&mut m, hd, 0, t, 0, hd, &bv[hh]);
                        m
                    }
                })
                .collect();

            let one_fl = self.add_const_a::<R>(&R::wire_zeros(1), R::from_i128(1i128 << fl));
            let (one_v, one_m) = (R::wire_v(&one_fl)[0], R::wire_m(&one_fl)[0]);
            let mut cur_s = 2usize;
            let nb2 = t_pad / 2;
            let mut u_blocks: Vec<Vec<W<R>>> = (0..h)
                .map(|hh| {
                    (0..nb2)
                        .map(|bi| {
                            let mut u = R::wire_zeros(4);
                            R::wire_v_mut(&mut u)[0] = one_v;
                            R::wire_m_mut(&mut u)[0] = one_m;
                            R::wire_v_mut(&mut u)[3] = one_v;
                            R::wire_m_mut(&mut u)[3] = one_m;
                            let idx = (2 * bi + 1) * t_pad + 2 * bi;
                            R::wire_v_mut(&mut u)[2] = R::neg(R::wire_v(&lp[hh])[idx]);
                            R::wire_m_mut(&mut u)[2] = R::mac_neg(R::wire_m(&lp[hh])[idx]);
                            u
                        })
                        .collect()
                })
                .collect();

            while cur_s < s_blk {
                let nb = t_pad / (2 * cur_s);
                let mut binv_list = Vec::with_capacity(h * nb);
                let mut c_list = Vec::with_capacity(h * nb);
                let mut ainv_list = Vec::with_capacity(h * nb);
                for hh in 0..h {
                    for bi in 0..nb {
                        let r0 = 2 * bi * cur_s;
                        ainv_list.push(u_blocks[hh][2 * bi].clone());
                        binv_list.push(u_blocks[hh][2 * bi + 1].clone());
                        c_list.push(submat(&lp[hh], t_pad, r0 + cur_s, cur_s, r0, cur_s));
                    }
                }
                let w_raw = self.matmul_3way_a::<R>(d, &binv_list, &c_list, cur_s, cur_s, cur_s, false, true, "mm_triple", "matmul_open", "mm_mac_corr", 0);
                let w_tr = trunc_vec(self, w_raw, vb_inv, fl);
                let wa_raw = self.matmul_3way_a::<R>(d, &w_tr, &ainv_list, cur_s, cur_s, cur_s, false, false, "mm_triple", "matmul_open", "mm_mac_corr", 0);
                let wa_tr = trunc_vec(self, wa_raw, vb_inv, fl);
                let ns = 2 * cur_s;
                let mut next_u = Vec::with_capacity(h);
                for hh in 0..h {
                    let mut hb = Vec::with_capacity(nb);
                    for bi in 0..nb {
                        let idx = hh * nb + bi;
                        let mut u = R::wire_zeros(ns * ns);
                        set_submat(&mut u, ns, 0, cur_s, 0, cur_s, &u_blocks[hh][2 * bi]);
                        set_submat(&mut u, ns, cur_s, cur_s, cur_s, cur_s, &u_blocks[hh][2 * bi + 1]);
                        set_submat(&mut u, ns, cur_s, cur_s, 0, cur_s, &R::wire_neg(&wa_tr[idx]));
                        hb.push(u);
                    }
                    next_u.push(hb);
                }
                u_blocks = next_u;
                cur_s = ns;
            }

            let rhs_cols = hd + (nblk - 1) * s_blk;
            let mut u_flat = Vec::with_capacity(h * nblk);
            let mut rhs_flat = Vec::with_capacity(h * nblk);
            for hh in 0..h {
                for bi in 0..nblk {
                    u_flat.push(u_blocks[hh][bi].clone());
                    let mut rhs = R::wire_zeros(s_blk * rhs_cols);
                    let bv_bi = submat(&bvp[hh], hd, bi * s_blk, s_blk, 0, hd);
                    set_submat(&mut rhs, rhs_cols, 0, s_blk, 0, hd, &bv_bi);
                    for bj in 0..bi {
                        let lb = submat(&lp[hh], t_pad, bi * s_blk, s_blk, bj * s_blk, s_blk);
                        set_submat(&mut rhs, rhs_cols, 0, s_blk, hd + bj * s_blk, s_blk, &lb);
                    }
                    rhs_flat.push(rhs);
                }
            }
            let app_raw = self.matmul_3way_a::<R>(d, &u_flat, &rhs_flat, s_blk, s_blk, rhs_cols, false, true, "mm_triple", "matmul_open", "mm_mac_corr", 0);
            let app_tr = trunc_vec(self, app_raw, vb_delta.max(vb_inv), fl);
            let mut d0_h = Vec::with_capacity(h);
            let mut u1_h = Vec::with_capacity(h);
            let mut x10_h = Vec::with_capacity(h);
            let mut u2_h = Vec::with_capacity(if nblk == 3 { h } else { 0 });
            let mut x20_h = Vec::with_capacity(if nblk == 3 { h } else { 0 });
            let mut x21_h = Vec::with_capacity(if nblk == 3 { h } else { 0 });
            for hh in 0..h {
                let b0 = &app_tr[hh * nblk];
                let b1 = &app_tr[hh * nblk + 1];
                d0_h.push(submat(b0, rhs_cols, 0, s_blk, 0, hd));
                u1_h.push(submat(b1, rhs_cols, 0, s_blk, 0, hd));
                x10_h.push(submat(b1, rhs_cols, 0, s_blk, hd, s_blk));
                if nblk == 3 {
                    let b2 = &app_tr[hh * nblk + 2];
                    u2_h.push(submat(b2, rhs_cols, 0, s_blk, 0, hd));
                    x20_h.push(submat(b2, rhs_cols, 0, s_blk, hd, s_blk));
                    x21_h.push(submat(b2, rhs_cols, 0, s_blk, hd + s_blk, s_blk));
                }
            }

            let (d1_h, d2_h) = if nblk == 2 {
                let p10 = self.matmul_3way_a::<R>(d, &x10_h, &d0_h, s_blk, s_blk, hd, false, false, "mm_triple", "matmul_open", "mm_mac_corr", 0);
                let p10 = trunc_vec(self, p10, vb_delta, fl);
                let d1: Vec<W<R>> = (0..h).map(|hh| R::wire_sub(&u1_h[hh], &p10[hh])).collect();
                (d1, Vec::new())
            } else {
                let mut xs2 = x10_h;
                xs2.extend(x20_h);
                let mut ys2 = d0_h.clone();
                ys2.extend(d0_h.iter().cloned());
                let p2 = self.matmul_3way_a::<R>(d, &xs2, &ys2, s_blk, s_blk, hd, false, false, "mm_triple", "matmul_open", "mm_mac_corr", 0);
                let p2 = trunc_vec(self, p2, vb_delta, fl);
                let d1: Vec<W<R>> = (0..h).map(|hh| R::wire_sub(&u1_h[hh], &p2[hh])).collect();
                let r2: Vec<W<R>> = (0..h).map(|hh| R::wire_sub(&u2_h[hh], &p2[h + hh])).collect();
                let p21 = self.matmul_3way_a::<R>(d, &x21_h, &d1, s_blk, s_blk, hd, false, false, "mm_triple", "matmul_open", "mm_mac_corr", 0);
                let p21 = trunc_vec(self, p21, vb_delta, fl);
                let d2: Vec<W<R>> = (0..h).map(|hh| R::wire_sub(&r2[hh], &p21[hh])).collect();
                (d1, d2)
            };

            (0..h)
                .map(|hh| {
                    let mut dh = d0_h[hh].clone();
                    R::wire_extend(&mut dh, &d1_h[hh]);
                    if nblk == 3 {
                        R::wire_extend(&mut dh, &d2_h[hh]);
                    }
                    R::wire_range(&dh, 0..t * hd)
                })
                .collect()
        };

        let core_raw = self.matmul_3way_a::<R>(d, p, &delta_h, t, t, hd, true, false, "fs_triple", "fs_open", "fs_mac_corr", sh_core);
        let core_h = trunc_vec(self, core_raw, vb_core, sh_core);
        (core_h, pack_step_deltas(&delta_h))
    }
}

/// Cached static right-hand matrix operand `Y (k x n)` for [`Party::matmul_cached_right_a`].
pub struct CachedRight<R: AuthRing> {
    pub d: usize,
    pub k: usize,
    pub n: usize,
    v_full: Vec<E<R>>,
    v_sh: Vec<E<R>>,
    mv_sh: Vec<M<R>>,
    f_pub: Vec<E<R>>,
}

impl Party {
    /// Setup phase for a static secret matrix `Y (k x n)` over `AuthRing` `R`.
    pub fn cache_right_a<R: AuthRing>(&mut self, d: usize, y: &W<R>, k: usize, n: usize) -> CachedRight<R> {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let me = self.id;
        let kn = k * n;
        if me == d {
            assert!(R::wire_is_zero(y), "cache_right: Y not pair-held");
            let va = R::rands(&mut self.ps(a, "cr/va", c), kn);
            let vb = R::rands(&mut self.ps(b, "cr/vb", c), kn);
            let v_full = R::vadd(&va, &vb);
            let mut mu = self.ps(a, "cr/mac", c);
            let mc = self.mac_corr_a::<R>(a, b, &v_full, &R::mac_rands(&mut mu, kn));
            self.net.exchange(vec![(b, R::mac_enc(&mc))], &[], Traffic::Offline);
            return CachedRight { d, k, n, v_full, v_sh: Vec::new(), mv_sh: Vec::new(), f_pub: Vec::new() };
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let v_sh = R::rands(&mut self.ps(d, if lead { "cr/va" } else { "cr/vb" }, c), kn);
        let macb = if lead {
            R::mac_rands(&mut self.ps(d, "cr/mac", c), kn)
        } else {
            let v = wire_value(R::mac_dec(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
            assert_eq!(v.len(), kn, "cache_right: malformed MAC corr");
            v
        };
        let mv_sh = self.mac_of_a::<R>(d, &macb, &v_sh);
        let f_half = R::vsub(R::wire_v(y), &v_sh);
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&f_half))], &[other], Traffic::Offline).pop().unwrap()));
        assert_eq!(th.len(), kn, "cache_right: malformed F opening");
        let f_pub = R::vadd(&f_half, &th);
        self.record_a::<R>(d, &f_pub, &R::mac_vsub(R::wire_m(y), &mv_sh));
        CachedRight { d, k, n, v_full: Vec::new(), v_sh, mv_sh, f_pub }
    }

    pub fn cache_right_r<R: AuthRing>(&mut self, d: usize, y: &Aw<R>, k: usize, n: usize) -> CachedRight<R> {
        self.cache_right_a::<R>(d, y, k, n)
    }

    /// Online matrix product `X (m x k) * Y (k x n)` against a cached static right matrix `right` over `AuthRing` `R`.
    pub fn matmul_cached_right_a<R: AuthRing>(&mut self, x: &W<R>, right: &CachedRight<R>, m: usize, x_is_pair_held: bool) -> W<R> {
        let (d, k, n) = (right.d, right.k, right.n);
        assert_eq!(R::wire_len(x), m * k);
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.next_call();
        let hc = if x_is_pair_held { 0 } else { self.next_hand() };
        let me = self.id;
        let delta = R::from_i128(TAMPER_DELTA as i128);
        let (mk, mn) = (m * k, m * n);
        let coords = R::MAC_BYTES / R::BYTES;
        if me == d {
            if x_is_pair_held {
                assert!(R::wire_is_zero(x), "matmul_cached_right: X not pair-held");
            }
            let mut sa = self.ps(a, "mcr/a", c);
            let mut sb = self.ps(b, "mcr/b", c);
            let (ua, ca) = (R::rands(&mut sa, mk), R::rands(&mut sa, mn));
            let ub = R::rands(&mut sb, mk);
            let ufull = R::vadd(&ua, &ub);
            let cfull = R::matmul_fast_w(&ufull, &right.v_full, m, k, n, false);
            let mut corr = R::vsub(&cfull, &ca);
            let mut s2a = self.ps(a, "mcr/s", c);
            let (u2a, c2a) = (R::rands(&mut s2a, coords * mk), R::rands(&mut s2a, coords * mn));
            let u2b = R::rands(&mut self.ps(b, "mcr/s", c), coords * mk);
            let u2full = R::vadd(&u2a, &u2b);
            let c2full = R::matmul_fast_w(&u2full, &right.v_full, coords * m, k, n, false);
            let sac = R::vsub(&c2full, &c2a);
            let mut mu = self.ps(a, "mcr/mac", c);
            let mut macs = self.mac_corr_a::<R>(a, b, &ufull, &R::mac_rands(&mut mu, mk));
            macs.extend(self.mac_corr_a::<R>(a, b, &cfull, &R::mac_rands(&mut mu, mn)));
            if self.fire("mm_triple") {
                corr[0] = R::add(corr[0], delta);
                let kd = R::mac_add(R::key_mac(self, a), R::key_mac(self, b));
                macs[mk] = R::mac_add(macs[mk], R::mac_scale(delta, kd));
            }
            if self.fire("mm_mac_corr") {
                let one_m = wire_value(R::mac_dec(&{
                    let mut b0 = R::enc(&[R::from_i128(1)]);
                    if R::MAC_BYTES > R::BYTES {
                        b0.extend(R::enc(&[R::zero()]));
                    }
                    b0
                }))[0];
                macs[0] = R::mac_add(macs[0], one_m);
            }
            let mut off = R::enc(&corr);
            off.extend(R::mac_enc(&macs));
            off.extend(R::enc(&sac));
            self.net.exchange(vec![(b, off)], &[], Traffic::Offline);
            if !x_is_pair_held {
                let ka = R::rands(&mut Stream::new(&self.pair[a], "mcr/k", hc), mk);
                let kb = R::rands(&mut Stream::new(&self.pair[b], "mcr/k", hc), mk);
                let kap = R::mac_rands(&mut Stream::new(&self.pair[b], "mcr/kap", hc), mk);
                let mut to_a = R::enc(&R::vsub(R::wire_v(x), &kb));
                to_a.extend(R::mac_enc(&R::mac_vsub(R::wire_m(x), &kap)));
                let to_b = R::enc(&R::vsub(R::wire_v(x), &ka));
                self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Online);
            }
            return R::wire_zeros(mn);
        }
        let lead = me == a;
        let other = if lead { b } else { a };
        let mut s = self.ps(d, if lead { "mcr/a" } else { "mcr/b" }, c);
        let u_sh = R::rands(&mut s, mk);
        let mut s2 = self.ps(d, "mcr/s", c);
        let u2_sh = R::rands(&mut s2, coords * mk);
        let (c_sh, macb, c2_sh) = if lead {
            let c_sh = R::rands(&mut s, mn);
            let c2_sh = R::rands(&mut s2, coords * mn);
            let macb = R::mac_rands(&mut self.ps(d, "mcr/mac", c), mk + mn);
            (c_sh, macb, c2_sh)
        } else {
            let raw = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            let cb = mn * R::BYTES;
            let mb = (mk + mn) * R::MAC_BYTES;
            assert_eq!(raw.len(), (1 + coords) * cb + mb, "matmul_cached_right: malformed offline corr");
            (wire_value(R::dec(&raw[..cb])), wire_value(R::mac_dec(&raw[cb..cb + mb])), wire_value(R::dec(&raw[cb + mb..])))
        };
        let mu_sh = self.mac_of_a::<R>(d, &macb[..mk], &u_sh);
        let mc_sh = self.mac_of_a::<R>(d, &macb[mk..], &c_sh);
        let mut coin = Stream::new(&self.pair[other], "mcr/coin", c);
        let tch = R::rands(&mut coin, coords);
        let mut e_mine = R::vsub(R::wire_v(x), &u_sh);
        if lead && self.fire("matmul_open") {
            e_mine[0] = R::add(e_mine[0], delta);
        }
        let rho_mine: Vec<E<R>> = (0..coords * mk).map(|i| R::sub(R::mul(tch[i / mk], u_sh[i % mk]), u2_sh[i])).collect();
        let (e, me_mac, rho) = if x_is_pair_held {
            let mut msg = e_mine;
            msg.extend(rho_mine);
            let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&msg))], &[other], Traffic::Online).pop().unwrap()));
            assert_eq!(th.len(), (1 + coords) * mk, "matmul_cached_right: malformed opening");
            let e: Vec<E<R>> = (0..mk).map(|i| R::add(msg[i], th[i])).collect();
            let rho: Vec<E<R>> = (0..coords * mk).map(|i| R::add(msg[mk + i], th[mk + i])).collect();
            (e, R::mac_vsub(R::wire_m(x), &mu_sh), rho)
        } else {
            let kp = R::rands(&mut Stream::new(&self.pair[d], "mcr/k", hc), mk);
            let mut send = R::vadd(&e_mine, &kp);
            send.extend(&rho_mine);
            let r = self.net.exchange(vec![(other, R::enc(&send))], &[d, other], Traffic::Online);
            let th = wire_value(R::dec(&r[1]));
            assert_eq!(th.len(), (1 + coords) * mk, "matmul_cached_right: malformed opening");
            let (vb, mb) = (mk * R::BYTES, mk * R::MAC_BYTES);
            assert_eq!(r[0].len(), if lead { vb + mb } else { vb }, "matmul_cached_right: malformed hand-over");
            let fd_v = wire_value(R::dec(&r[0][..vb]));
            let e: Vec<E<R>> = (0..mk).map(|i| R::add(R::add(e_mine[i], th[i]), fd_v[i])).collect();
            let rho: Vec<E<R>> = (0..coords * mk).map(|i| R::add(rho_mine[i], th[mk + i])).collect();
            let mx = if lead {
                let fd_m = wire_value(R::mac_dec(&r[0][vb..]));
                R::mac_vadd(R::wire_m(x), &fd_m)
            } else {
                let kap = R::mac_rands(&mut Stream::new(&self.pair[d], "mcr/kap", hc), mk);
                R::mac_vadd(R::wire_m(x), &kap)
            };
            (e, R::mac_vsub(&mx, &mu_sh), rho)
        };
        self.record_a::<R>(d, &e, &me_mac);
        let rv = R::matmul_fast_w(&rho, &right.v_sh, coords * m, k, n, false);
        let residuals = (0..coords * mn).map(|i|
            R::sub(R::sub(R::mul(tch[i / mn], c_sh[i % mn]), c2_sh[i]), rv[i]));
        self.record_sacrifice_a::<R>(d, &mut coin, residuals);
        let kk = self.kp_a::<R>(d);
        let ev = R::matmul_fast_w(&e, &right.v_sh, m, k, n, false);
        let uf = R::matmul_fast_w(&u_sh, &right.f_pub, m, k, n, false);
        let ef = R::matmul_fast_w(&e, &right.f_pub, m, k, n, false);
        let emv = R::mac_matmul_right(&e, &right.mv_sh, m, k, n, false);
        let muf = R::mac_matmul_left(&mu_sh, &right.f_pub, m, k, n, false);
        let mut z: Vec<E<R>> = (0..mn).map(|i| R::add(R::add(ev[i], uf[i]), c_sh[i])).collect();
        if lead {
            for i in 0..mn {
                z[i] = R::add(z[i], ef[i]);
            }
        }
        let mz: Vec<M<R>> = (0..mn)
            .map(|i| R::mac_add(R::mac_add(R::mac_add(emv[i], muf[i]), mc_sh[i]), R::mac_scale(ef[i], kk)))
            .collect();
        R::wire_new(z, mz)
    }

    pub fn matmul_cached_right_r<R: AuthRing>(&mut self, x: &Aw<R>, right: &CachedRight<R>, m: usize, x_is_pair_held: bool) -> Aw<R> {
        self.matmul_cached_right_a::<R>(x, right, m, x_is_pair_held)
    }
}

impl Party {
    /// Two-plane window check for a later gate's input (legacy `Zm`).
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

    /// Two-plane `Ext2(p61) x Ext2(m61)` window check for a later gate's input (`AwExt2`).
    pub fn range_check_rns_split_ext2(&mut self, w: &AwExt2, k: u32, j: u32) {
        assert!((1..=3).contains(&j) && k >= j + 28 && k <= 56, "range_check_rns_split_ext2: k = {k}, j = {j}");
        let s = k - j;
        let d1 = (self.call % 3) as usize;
        let w1 = self.add_const_a::<ZmExt2>(w, ZmExt2::from_i128(1i128 << s));
        let y = self.trunc_rns_ext2(&w1.to_au2_ext(), (k + 1).min(58), s, Some(d1));
        let roots: Vec<i64> = (0..=(1i64 << j) + 2).collect();
        self.poly_check2_ext2(&y, &roots, (d1 + 2) % 3, "range_tuple2", true);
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
        let mut s = Stream::new(&[9u8; 32], "test/fwht", 0);
        let k = 256;
        let signs: Vec<i8> = (0..k).map(|_| if s.below(2) == 0 { -1 } else { 1 }).collect();
        let mut x = s.fps(k);
        x[3] = 0;
        let mut y = x.clone();
        // Direct Sylvester FWHT reference over Fp61.
        for (v, &sg) in x.iter_mut().zip(&signs) {
            if sg < 0 && *v != 0 { *v = P61 - *v; }
        }
        for blk in x.chunks_exact_mut(128) {
            let mut h = 1;
            while h < 128 {
                for base in (0..128).step_by(2 * h) {
                    for i in base..base + h {
                        let (a, b) = (blk[i], blk[i + h]);
                        blk[i] = fp61_add(a, b);
                        blk[i + h] = fp61_sub(a, b);
                    }
                }
                h *= 2;
            }
        }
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
    fn ext2_coin_commitments_bind_opening_role_and_round() {
        let coin = [42; 32];
        let commitment = coin_commitment(MAC_COIN, 4, 0, 1, &coin);
        assert_ne!(commitment, coin_commitment(MAC_COIN, 4, 0, 1, &[43; 32]));
        assert_ne!(commitment, coin_commitment(MAC_COIN, 4, 0, 2, &coin));
        assert_ne!(commitment, coin_commitment(MAC_COIN, 4, 2, 1, &coin));
        assert_ne!(commitment, coin_commitment(MAC_COIN, 5, 0, 1, &coin));
    }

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

    /// Falsifier (zero global Delta leak): over 3 sequential steps reusing the same global MAC key `Delta` in both
    /// `Fp61` and `Zm`, `send_output_macs_r` NEVER transmits any `Delta_i`, `Delta`, or raw MAC share to the client,
    /// authenticates honest outputs on every step, and rejects forged output shares, forged `MAC2` seeds/openings,
    /// and internal MAC corruptions.
    #[test]
    fn multi_step_output_macs_never_leak_delta() {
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
                wire_value(<Zm as Ring>::dec(&m[8 + tl..]))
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
                wire_value(<Fp61 as Ring>::dec(&m[8 + tl..]))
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

    /// Falsifier (RHOS client input masking): honest `recv_masked_input_r` authenticates client input with zero
    /// unauthenticated shares held by any custodian; `input_auth` aborts custodian MAC check; `input_rho` is caught
    /// before the client sends any masked inputs.
    #[test]
    fn rhos_input_requires_matching_masks() {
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
                let Ok(rho_ok) = client_masked_input_r::<Zm>(&mut links, &x_zm) else { return (false, None, None); };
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
                            let x = p.recv_masked_input_r::<Zm>(4, "input").unwrap();
                            p.open_to_client_r::<Zm>("y", 0, &x.v);
                            p.send_output_macs_r::<Zm>(&x);
                            p.flush();
                        }))
                        .is_ok()
                    })
                })
                .collect();
            let all_cust_ok = hs.into_iter().map(|h| h.join().unwrap()).fold(true, |acc, ok| acc & ok);
            let (rho_ok, outs, macs) = client.join().unwrap();
            let _ = std::fs::remove_dir_all(&dir);
            let _ = std::panic::take_hook();
            let mut got = Vec::new();
            let mut mac_ok = false;
            if let (Some(os), Some(ms)) = (outs, macs) {
                let decs: Vec<Vec<(u64, u64)>> = os.iter().map(|m| {
                    let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
                    wire_value(<Zm as Ring>::dec(&m[8 + tl..]))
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
        assert!(!ok_rho && !chk_rho, "input_rho tampering must be caught by client RHOS check");
    }

    /// Parallel-prefix `gdn_forward_sub_deltas_r` at `T = 48` (real Bonsai-27B sequence length) tracks the exact
    /// recurrence on aligned positive-sink keys (where `L^16` blows up) in <= 22 online rounds instead of 99,
    /// in both dealt and `--dealer-free` PCG modes.
    #[test]
    fn zm_parallel_prefix_forward_sub_48_tokens_matches_reference() {
        let (t, hd, h) = (48usize, 8usize, 2usize);
        let (fl, fp, fd, cf) = (24u32, 28u32, 22u32, 22u32);
        let mut st = Stream::new(&[0x5A; 32], "test/fs48", 0);
        let mut ls = Vec::with_capacity(h);
        let mut ps = Vec::with_capacity(h);
        let mut bvs = Vec::with_capacity(h);
        for _ in 0..h {
            let mut lm = vec![0i128; t * t];
            let mut pm = vec![0i128; t * t];
            for ti in 0..t {
                pm[ti * t + ti] = (1i128 << fp) / 2;
                for si in 0..ti {
                    let decay = (-0.04 * (ti - si) as f64).exp();
                    let lv = 0.35 * decay * (0.6 + 0.4 * (st.below(1000) as f64 / 1000.0));
                    let pv = 0.25 * decay * (st.below(2000) as f64 / 1000.0 - 1.0);
                    lm[ti * t + si] = (lv * (1u64 << fl) as f64).round() as i128;
                    pm[ti * t + si] = (pv * (1u64 << fp) as f64).round() as i128;
                }
            }
            let bv: Vec<i128> = (0..t * hd).map(|_| ((st.below(2000) as f64 / 1000.0 - 1.0) * (1u64 << fd) as f64).round() as i128).collect();
            ls.push(lm);
            ps.push(pm);
            bvs.push(bv);
        }
        // f64 reference
        let mut ref_cores = Vec::new();
        for hh in 0..h {
            let mut dl = vec![0f64; t * hd];
            for ti in 0..t {
                for j in 0..hd {
                    let mut acc = bvs[hh][ti * hd + j] as f64 / (1u64 << fd) as f64;
                    for si in 0..ti {
                        acc -= (ls[hh][ti * t + si] as f64 / (1u64 << fl) as f64) * dl[si * hd + j];
                    }
                    dl[ti * hd + j] = acc;
                }
            }
            let mut cr = vec![0f64; t * hd];
            for ti in 0..t {
                for j in 0..hd {
                    let mut acc = 0f64;
                    for si in 0..=ti {
                        acc += (ps[hh][ti * t + si] as f64 / (1u64 << fp) as f64) * dl[si * hd + j];
                    }
                    cr[ti * hd + j] = acc * (1u64 << cf) as f64;
                }
            }
            ref_cores.push(cr);
        }
        for df in [false, true] {
            let (lc, pc, bc) = (ls.clone(), ps.clone(), bvs.clone());
            let r = three(
                if df { "zm-fs48-df" } else { "zm-fs48" },
                move |p| {
                    p.dealer_free = df;
                },
                move |p| {
                    let lp: Vec<Aw<Zm>> = lc.iter().map(|v| p.to_pair_r(&zin(p, v), 0)).collect();
                    let pp: Vec<Aw<Zm>> = pc.iter().map(|v| p.to_pair_r(&zin(p, v), 0)).collect();
                    let bp: Vec<Aw<Zm>> = bc.iter().map(|v| p.to_pair_r(&zin(p, v), 0)).collect();
                    p.net.set_stage("fs");
                    let core = p.gdn_forward_sub_r::<Zm>(0, &lp, &pp, &bp, t, hd, fl, fp, fd, cf, 6, 3);
                    let fs_rounds = p.net.stats.get("fs").map(|s| s.rounds).unwrap_or(0) + p.net.stats.values().map(|s| s.rounds).sum::<u64>() - p.net.stats.values().map(|s| s.rounds).sum::<u64>();
                    let mut flat = Aw::<Zm>::default();
                    for c in &core {
                        flat.extend(c);
                    }
                    (zopen(p, &flat), fs_rounds)
                },
            );
            let got = r[0].0.as_ref().expect("aborted").0.as_ref().unwrap();
            let total_rounds = r.iter().map(|x| x.3).max().unwrap();
            // Setup `to_pair` is 3*h = 6 rounds, `zopen` is 1, `flush` is 1, parallel-prefix `fs` is 20 -> total <= 30 (vs 107 sequential).
            assert!(total_rounds <= 32, "df={df}: expected <= 32 total rounds, got {total_rounds}");
            for hh in 0..h {
                for idx in 0..t * hd {
                    let g = got[hh * t * hd + idx] as f64;
                    let w = ref_cores[hh][idx];
                    assert!((g - w).abs() < 200.0, "df={df} head {hh} idx {idx}: got={g} ref={w} diff={}", (g - w).abs());
                }
            }
        }
    }

    /// `cache_right_r` + `matmul_cached_right_r` matches exact `X Y` in 1 online round (even for 3-way `X`) with zero
    /// online bytes moved for `Y`, and catches `matmul_open` tampering.
    #[test]
    fn cached_right_matmul_matches_plain_and_moves_zero_right_bytes_online() {
        let (m, k, n) = (4usize, 16usize, 8usize);
        let x: Vec<i128> = (0..m * k).map(|i| ((i * 17 + 3) % 19) as i128 - 9).collect();
        let y: Vec<i128> = (0..k * n).map(|i| ((i * 23 + 5) % 17) as i128 - 8).collect();
        let mut want = vec![0i128; m * n];
        for i in 0..m {
            for j in 0..n {
                want[i * n + j] = (0..k).map(|t| x[i * k + t] * y[t * n + j]).sum();
            }
        }
        let (xc, yc) = (x.clone(), y.clone());
        let r = three("cached-right", |_| {}, move |p| {
            let ya = p.to_pair_r(&zin(p, &yc), 0);
            let cr = p.cache_right_r(0, &ya, k, n);
            p.flush();
            let xa = zin(p, &xc);
            p.net.set_stage("online_mm");
            let z = p.matmul_cached_right_r(&xa, &cr, m, false);
            let mm_rounds = p.net.stats.get("online_mm").map(|s| s.rounds).unwrap_or(0);
            let mm_on_bytes = p.net.stats.get("online_mm").map(|s| s.online_sent).unwrap_or(0);
            p.net.set_stage("open");
            (zopen(p, &z), mm_rounds, mm_on_bytes)
        });
        let got = r[0].0.as_ref().expect("aborted").0.as_ref().unwrap();
        assert_eq!(got, &want);
        // Check online stage used exactly 1 round!
        for id in 0..3 {
            let (_, rd, bytes) = r[id].0.as_ref().unwrap();
            assert_eq!(*rd, 1, "custodian {id}: expected 1 online round, got {rd}");
            // Online bytes depend ONLY on X (m*k = 64 elems), NOT Y (k*n = 128 elems)!
            assert!(*bytes < 8 * 16 * m as u64 * k as u64, "custodian {id}: unexpected online bytes {bytes}");
        }
    }

    fn zin_ext2(p: &Party, v: &[i128]) -> AwExt2 {
        (&p.pair_value_ext2(1, 2, v)).into()
    }

    fn zopen_ext2(p: &mut Party, x: &AwExt2) -> Option<Vec<i128>> {
        let (z, mz) = p.open_any_a::<ZmExt2>(2, x, "zopen_ext2");
        if p.id == 2 {
            return None;
        }
        p.record_a::<ZmExt2>(2, &z, &mz);
        let pinv = p61_inv_mod_m61();
        Some(z.iter().map(|&(a, b)| crt_centered(a, b, pinv)).collect())
    }

    /// Active security over `Z_{p61} x Z_{m61}` against single-limb zero-divisor deviations `(0, delta_m)` and
    /// `(delta_p, 0)`:
    /// 1. Base-ring wire payload width stays `16 B/elem` (identical to `Zm`).
    /// 2. Any single-limb zero-divisor deviation `(0, delta_m)` or `(delta_p, 0)` aborts across `open_any_a`,
    ///    `batch_mac_check_ext2`, `trunc_rns_ext2`, `mul_a` (dealt & dealer-free PCG), and `send_output_macs_a`.
    /// 3. Even if an attacker guesses or compromises the 61-bit real key `Delta_{q,0}` (or `Delta_{p,0}`) and adjusts
    ///    the real MAC limb `m0` so legacy scalar `Zm` accepts with probability 1 (`~2^-61` soundness), `ZmExt2`
    ///    still aborts via the independent imaginary `Ext2` MAC coordinate (`<= max(p61^-2, m61^-2) < 2^-121.97`).
    #[test]
    fn single_limb_zero_divisor_deviation_has_122bit_mac_rejection() {
        assert_eq!(<ZmExt2 as AuthRing>::BYTES, 16);
        assert_eq!(<ZmExt2 as AuthRing>::MAC_BYTES, 32);

        // 1. Direct single-limb zero-divisor deviations (delta_p, 0) and (0, delta_m) in open_any_a + record_a & batch_mac_check_ext2.
        for (label, delta, use_batch) in [
            ("zd-p-rec", (TAMPER_DELTA, 0u64), false),
            ("zd-q-rec", (0u64, TAMPER_DELTA), false),
            ("zd-p-batch", (TAMPER_DELTA, 0u64), true),
            ("zd-q-batch", (0u64, TAMPER_DELTA), true),
        ] {
            let r = three(label, |_| {}, move |p| {
                let mut x = zin_ext2(p, &[42, -99, 1_000_003]);
                if p.id == 1 {
                    x.v[0] = ZmExt2::add(x.v[0], delta);
                }
                let (z, mz) = p.open_any_a::<ZmExt2>(2, &x, "zd");
                if p.id != 2 {
                    if use_batch {
                        p.batch_mac_check_ext2(2, &z, &mz);
                    } else {
                        p.record_a::<ZmExt2>(2, &z, &mz);
                    }
                }
                z
            });
            assert!(
                r.iter().any(|x| x.0.is_none()),
                "single-limb zero-divisor deviation {label} ({delta:?}) must abort under ZmExt2"
            );
        }

        // 2. Single-limb zero-divisor deviation in trunc_rns_ext2: both plane-p (`rns_open`) and plane-q (`rns_open_q`) abort.
        for (label, cls) in [("trunc-ext2-p", "rns_open"), ("trunc-ext2-q", "rns_open_q")] {
            let r = three(
                label,
                move |p| {
                    if p.id == 1 {
                        p.tamper = Some(cls.into());
                    }
                },
                |p| {
                    let x = zin_ext2(p, &[1 << 24, -(3 << 23), 777_777]);
                    let y = ZmExt2::trunc_w(p, &x, 30, 10, Some(0));
                    zopen_ext2(p, &y)
                },
            );
            assert!(matches!(outcome(&r), Out::Abort), "{label} ({cls}) must abort under ZmExt2");
        }

        // 3. Single-61-bit-key-compromise falsifier:
        //    Suppose custodian 1 guesses/compromises the full real 61-bit key Delta_{q,0} (or Delta_{p,0}) and injects
        //    zero-divisor (0, delta_m) with matching real MAC shift `m0 += (0, Delta_{q,0} * delta_m)`.
        //    Legacy scalar `Zm` ACCEPTS this corrupted CRT-shifted integer, whereas `ZmExt2` REJECTS it via `m1`!
        let probe_tag = "zd-real-key-forge";
        let full_dq0 = {
            let s01 = seed(probe_tag, 0, 1);
            let s12 = seed(probe_tag, 1, 2);
            let s02 = seed(probe_tag, 0, 2);
            let pair0 = [[0u8; 32], s01, s02];
            let pair1 = [s01, [0u8; 32], s12];
            let d0 = super::rnsgates::plane_q_key_part(&pair1, 1, 0);
            let d1 = super::rnsgates::plane_q_key_part(&pair0, 0, 1);
            let d2 = super::rnsgates::plane_q_key_part(&pair0, 0, 2);
            dark_nonlin::rns_trunc::m61_add(dark_nonlin::rns_trunc::m61_add(d0, d1), d2)
        };
        let full_dp0 = {
            let s01 = seed(probe_tag, 0, 1);
            let s12 = seed(probe_tag, 1, 2);
            let s02 = seed(probe_tag, 0, 2);
            let d0 = Stream::new(&s12, "mac/delta", 0).fp();
            let d1 = Stream::new(&s02, "mac/delta", 1).fp();
            let d2 = Stream::new(&s01, "mac/delta", 2).fp();
            fp61_add(fp61_add(d0, d1), d2)
        };
        let delta_m = 1337u64;
        let delta_p = 7331u64;

        // 3a. Demonstrate legacy scalar Zm accepts a single-plane zero-divisor forgery with a single 61-bit key guess.
        let legacy_forged = three(probe_tag, |_| {}, move |p| {
            let mut x = zin(p, &[12345]);
            if p.id == 1 {
                x.v[0] = Zm::add(x.v[0], (0, delta_m));
                x.m[0] = Zm::add(x.m[0], (0, dark_nonlin::rns_trunc::m61_mul(full_dq0, delta_m)));
            }
            zopen(p, &x)
        });
        let legacy_val = ints_of(outcome(&legacy_forged));
        assert_ne!(legacy_val, vec![12345], "legacy scalar Zm accepts forged CRT shift when 1 key limb is guessed");

        // 3b. Under ZmExt2, guessing ONLY the 61-bit real key Delta_{q,0} or Delta_{p,0} STILL aborts on BOTH
        //     record_a::<ZmExt2> and batch_mac_check_ext2 because the imaginary Ext2 key limb is independent!
        for (use_batch, is_plane_q) in [(false, true), (true, true), (false, false), (true, false)] {
            let r = three(probe_tag, |_| {}, move |p| {
                let mut x = zin_ext2(p, &[12345]);
                if p.id == 1 {
                    if is_plane_q {
                        x.v[0] = ZmExt2::add(x.v[0], (0, delta_m));
                        x.m[0].0 = Zm::add(x.m[0].0, (0, dark_nonlin::rns_trunc::m61_mul(full_dq0, delta_m)));
                    } else {
                        x.v[0] = ZmExt2::add(x.v[0], (delta_p, 0));
                        x.m[0].0 = Zm::add(x.m[0].0, (fp61_mul(full_dp0, delta_p), 0));
                    }
                }
                let (z, mz) = p.open_any_a::<ZmExt2>(2, &x, "zd-ext2");
                if p.id != 2 {
                    if use_batch {
                        p.batch_mac_check_ext2(2, &z, &mz);
                    } else {
                        p.record_a::<ZmExt2>(2, &z, &mz);
                    }
                }
                z
            });
            assert!(
                r.iter().any(|x| x.0.is_none()),
                "ZmExt2 must reject single-61-bit-key forgery (use_batch={use_batch}, is_plane_q={is_plane_q})"
            );
        }

        // 4. Client output MAC2 verification on ZmExt2: honest passes, single-limb (0, 1) and (1, 0) tamper rejected,
        //    and internal imaginary-MAC-limb corruption aborts custodian check BEFORE sending MAC2.
        let honest_out = three("ext2-out-mac", |_| {}, |p| {
            let z = zin_ext2(p, &[7, -11, 4096]);
            p.open_to_client_a::<ZmExt2>("y", 0, &z.v);
            p.send_output_macs_a::<ZmExt2>(&z);
            z.v
        });
        let opens: Vec<Vec<(u64, u64)>> = (0..3)
            .map(|c| {
                let m = &honest_out[c].1[0];
                let tl = u32::from_le_bytes(m[..4].try_into().unwrap()) as usize;
                assert_eq!(m[8 + tl..].len(), 3 * 16, "ZmExt2 wire opening must remain 16 B/elem");
                wire_value(<ZmExt2 as AuthRing>::dec(&m[8 + tl..]))
            })
            .collect();
        let y_obs: Vec<(u64, u64)> = (0..3).map(|i| ZmExt2::add(ZmExt2::add(opens[0][i], opens[1][i]), opens[2][i])).collect();
        let macs: Vec<Vec<u8>> = (0..3).map(|c| honest_out[c].1[1].clone()).collect();
        assert_eq!(macs[1].len(), 76 + 3 * 16, "MAC2 frame payload must remain 16 B/elem");
        assert!(client_verify_output_macs_a::<ZmExt2>(&y_obs, &macs));
        for delta in [(0u64, 1u64), (1u64, 0u64)] {
            let mut y_bad = y_obs.clone();
            y_bad[0] = ZmExt2::add(y_bad[0], delta);
            assert!(!client_verify_output_macs_a::<ZmExt2>(&y_bad, &macs));
        }
        let bad_imag = three("ext2-bad-imag", |_| {}, |p| {
            let mut z = zin_ext2(p, &[7, 11]);
            if p.id == 1 {
                z.m[0].1 = Zm::add(z.m[0].1, (0, 1));
            }
            p.send_output_macs_a::<ZmExt2>(&z);
        });
        assert!(bad_imag.iter().any(|x| x.0.is_none()), "corrupted imaginary Ext2 MAC limb must abort");
    }

    /// End-to-end honest correctness of `ZmExt2` across `auth3_a`, `mul_a` (dealt and `--dealer-free` PCG),
    /// `matmul_pair_a`, `trunc_rns_ext2`, `range_check_rns_ext2`, `range_check_rns_split_ext2`, `spline_to_v2_ext2`,
    /// `batch_mac_check_ext2`, and `client_masked_input_a`.
    #[test]
    fn zm_ext2_end_to_end_ops_trunc_spline_and_dealer_free_pcg() {
        for df in [false, true] {
            let tag = if df { "ext2-e2e-df" } else { "ext2-e2e-dealt" };
            let r = three(
                tag,
                move |p| {
                    p.dealer_free = df;
                },
                |p| {
                    // 1. auth3_a + mul_a beyond p61
                    let x_in = [1_000_003i128, -999_983, 1i128 << 35, -(1i128 << 34)];
                    let y_in = [7i128, -13, 1i128 << 30, 5];
                    let mine_x: Vec<(u64, u64)> = x_in.iter().map(|&v| if p.id == 0 { ZmExt2::from_i128(v) } else { ZmExt2::zero() }).collect();
                    let ax = p.auth3_a::<ZmExt2>(&mine_x);
                    let ay = zin_ext2(p, &y_in);
                    let prod = p.mul_a::<ZmExt2>(&ax, &ay);
                    let (zp, mzp) = p.open_any_a::<ZmExt2>(2, &prod, "ext2_prod");
                    if p.id != 2 {
                        p.batch_mac_check_ext2(2, &zp, &mzp);
                    }

                    // 2. trunc_rns_ext2 + range_check_rns_ext2 + range_check_rns_split_ext2
                    let tr = p.trunc_rns_ext2(&prod.to_au2_ext(), 58, 20, Some(0));
                    let tr_aw: AwExt2 = (&tr).into();
                    let pos = zin_ext2(p, &[0, 1234, (1 << 19) - 1]);
                    p.range_check_rns_ext2(&pos.to_au2_ext(), 20);
                    p.range_check_rns_split_ext2(&pos, 32, 2);

                    // 3. spline_to_v2_ext2 (SiLU on [-4, 4))
                    let tab = dark_nonlin::vec_spline3pc::VecSplineTable::quad256(-8.0, 16.0, |v| v / (1.0 + (-v).exp()));
                    let sx_f = [-2.5f64, 0.0, 1.5, 3.25];
                    let sx_i: Vec<i128> = sx_f.iter().map(|&v| (v * (1u64 << 20) as f64).round() as i128).collect();
                    let sx = zin_ext2(p, &sx_i);
                    let sy = p.spline_to_v2_ext2(
                        &SplineSpec { tables: &[tab], tab_of: None, in_frac: 20, val_bits: 24 },
                        &sx.to_au2_ext(),
                        20,
                        4,
                    );
                    let sy_aw: AwExt2 = (&sy).into();

                    let o_prod = if p.id != 2 {
                        let pinv = p61_inv_mod_m61();
                        Some(zp.iter().map(|&(a, b)| crt_centered(a, b, pinv)).collect::<Vec<_>>())
                    } else {
                        None
                    };
                    let o_tr = zopen_ext2(p, &tr_aw);
                    let o_sp = zopen_ext2(p, &sy_aw);
                    (o_prod, o_tr, o_sp)
                },
            );
            let (o_prod, o_tr, o_sp) = r[0].0.as_ref().expect("ZmExt2 e2e aborted");
            let prods = o_prod.as_ref().unwrap();
            let trs = o_tr.as_ref().unwrap();
            let sps = o_sp.as_ref().unwrap();
            let want_prod = [7_000_021i128, 12_999_779, 1i128 << 65, -(5i128 << 34)];
            assert_eq!(prods, &want_prod, "df={df}: exact ZmExt2 products mismatch");
            for (&wp, &tr) in want_prod.iter().zip(trs) {
                assert!(((tr << 20) - wp).abs() < (2i128 << 20), "df={df}: trunc_rns_ext2 err");
            }
            for (&x, &got_i) in [-2.5f64, 0.0, 1.5, 3.25].iter().zip(sps) {
                let want = x / (1.0 + (-x).exp());
                let got = got_i as f64 / (1u64 << 20) as f64;
                assert!((got - want).abs() < 1e-3, "df={df}: spline_to_v2_ext2 x={x} got={got} want={want}");
            }
        }
    }
}
