//! Product correlations from replicated (CNF) symmetric AES-128-CTR pair-seeded PRG streams
//! (`--dealer-free`), replacing the call dealer's correction words uniformly across both `p61` and `m61`.
//!
//! Pair `S_j = {j, j+1}` holds a pair seed; custodian `i` holds `S_i` and `S_{i-1}`. For every vector the PCG
//! expands, each pair's seed gives one pseudorandom component `x_{S_j}` via the same domain-separated AES-128-CTR
//! block stream on both residue planes (`p61` and `m61`), and `x = sum_j x_{S_j}` is unknown to every single
//! custodian. The MAC key is replicated the same way: `Delta_i` comes from the seed of the pair that does not contain
//! `i`, so `delta_{S_j} = Delta_{j+2}`. For a bilinear `F` (elementwise, matrix, triangular), custodian `i` computes,
//! from components it holds,
//!
//! - additive share `x_i = x_{S_i}` of every masked vector,
//! - `z_i = F(x_{S_i}, y_{S_i}) + F(x_{S_{i-1}}, y_{S_i}) + F(x_{S_i}, y_{S_{i-1}})` + zero share, which covers each of
//!   the nine component products exactly once across the three custodians,
//! - MAC shares of `x`, `y` the same way with `delta` in place of `y` (degree two, local),
//! - the MAC share of `z`: the terms `Delta_k z_i` with `k != i` are local; for `Delta_i z_i` custodian `i` splits
//!   `z_i = rho + (z_i - rho)` with `rho` from the seed of `S_i` (known to `i + 1`) and sends `z_i - rho` to `i + 2`;
//!   both know `Delta_i`. One message per custodian, no dealer.
//!
//! The 3-process primitives keep their pair-held form: the call's `d` hands its shares (each masked by a zero share
//! from the seed of `S_{d-1} = {b, d}`, which `a` does not hold) to `a`. No custodian ever knows `x`, `y` or `z`.
//! A malicious custodian can only shift its own shares or messages; the resulting product error is caught by the
//! sacrifice and a MAC error by the MAC checks, exactly as for dealt correlations.

use super::ring::{Arith, AuthRing, Fm61, Fp61, Plane};
use super::*;
use crate::par::par_map;

/// Ring-generic bilinear product specification for [`Party::pcg_corr_r`].
pub(super) struct ProdSpecR<'a, R: Arith> {
    pub nx: usize,
    pub nz: usize,
    pub checks: Option<usize>,
    pub f: &'a (dyn Fn(&[R::E], &[R::E]) -> Vec<R::E> + Sync),
}

/// Pair-held ring-generic product shares `(x, mx, z, mz)` with MAC shares in `R::Mac`.
pub(super) struct PairProdR<R: AuthRing> {
    pub x: Vec<R::E>,
    pub mx: Vec<R::Mac>,
    pub z: Vec<R::E>,
    pub mz: Vec<R::Mac>,
}

/// Pair-held ring-generic correlation `(y, my, prods)` with MAC shares in `R::Mac`.
pub(super) struct PairCorrR<R: AuthRing> {
    pub y: Vec<R::E>,
    pub my: Vec<R::Mac>,
    pub prods: Vec<PairProdR<R>>,
}

/// A persistent mask `Y`'s replicated components `(own, prev)` at this custodian and the pair-held MAC share `my` of
/// its sum (empty at the helper `d`), borrowed from a [`RepMaskR`].
pub(super) struct GivenY<'a, R: AuthRing> {
    pub own: &'a [R::E],
    pub prev: &'a [R::E],
    pub my: &'a [R::Mac],
}

/// A one-time random mask `B` (a sum of three pair-seeded components, unknown to any single custodian) with this
/// custodian's replicated components `own`, `prev` (all three custodians), its pair-held additive share `b` and MAC share
/// `mb` (at `a`, `b` of the call's helper `d`; empty at `d`). Created once by [`Party::pcg_mask_r`] and reused by every
/// product against it.
pub struct RepMaskR<R: AuthRing> {
    pub own: Vec<R::E>,
    pub prev: Vec<R::E>,
    pub b: Vec<R::E>,
    pub mb: Vec<R::Mac>,
}

/// One product of a correlation: masked input `X` (`nx` entries), output `Z = F(X, Y)` (`nz` entries), both MAC'd.
/// A sacrifice product names the main product it checks (`checks: Some(k)`; same `F`, same sizes).
pub(super) struct ProdSpec<'a> {
    pub nx: usize,
    pub nz: usize,
    pub checks: Option<usize>,
    pub f: &'a (dyn Fn(&[u64], &[u64]) -> Vec<u64> + Sync),
}

/// A pair-held product: shares of `X`, its MAC, `Z`, its MAC.
pub(super) struct PairProd {
    pub x: Vec<u64>,
    pub mx: Vec<u64>,
    pub z: Vec<u64>,
    pub mz: Vec<u64>,
}

/// Pair-held correlation: shares of `Y` and its MAC, and one [`PairProd`] per requested product.
pub(super) struct PairCorr {
    pub y: Vec<u64>,
    pub my: Vec<u64>,
    pub prods: Vec<PairProd>,
}

/// Replicated view of one expanded vector: this custodian's two components.
struct Rep {
    own: Vec<u64>,
    prev: Vec<u64>,
}

/// Elements per parallel PRG expansion block in [`Pcg`].
pub(super) const PCG_BLOCK: usize = 4096;

/// One prime-plane symmetric AES-128-CTR replicated stream keyed from a custodian's two pair seeds
/// (`S_id = {id, id+1}` and `S_{id-1} = {id-1, id}`). Identical construction on both `p61` and `m61`.
struct PlaneStream {
    own_seed: [u8; 32],
    prev_seed: [u8; 32],
    label: &'static str,
    cursor: u64,
    block: Option<(u64, Vec<u64>, Vec<u64>)>,
}

impl PlaneStream {
    fn new(own_seed: [u8; 32], prev_seed: [u8; 32], label: &'static str) -> Self {
        Self { own_seed, prev_seed, label, cursor: 0, block: None }
    }

    #[cfg(test)]
    fn expand_block<F: Plane>(&self, blk: u64) -> (Vec<u64>, Vec<u64>) {
        let o = F::rands(&mut Stream::new(&self.own_seed, self.label, blk), PCG_BLOCK);
        let p = F::rands(&mut Stream::new(&self.prev_seed, self.label, blk), PCG_BLOCK);
        (o, p)
    }

    fn take<F: Plane>(&mut self, len: usize) -> (Vec<u64>, Vec<u64>) {
        let mut own = Vec::with_capacity(len);
        let mut prev = Vec::with_capacity(len);
        if len == 0 {
            return (own, prev);
        }
        let n = PCG_BLOCK as u64;
        let (first, last) = (self.cursor / n, (self.cursor + len as u64 - 1) / n);
        let cached = self.block.take();
        let need: Vec<u64> = (first..=last).filter(|&b| cached.as_ref().map(|c| c.0) != Some(b)).collect();
        let label = self.label;
        let (own_seed, prev_seed) = (self.own_seed, self.prev_seed);
        let parts = par_map(2 * need.len(), |i| {
            let blk = need[i / 2];
            let seed = if i % 2 == 0 { &own_seed } else { &prev_seed };
            F::rands(&mut Stream::new(seed, label, blk), PCG_BLOCK)
        });
        let mut blocks: std::collections::BTreeMap<u64, (Vec<u64>, Vec<u64>)> = std::collections::BTreeMap::new();
        if let Some((b, o, p)) = cached {
            blocks.insert(b, (o, p));
        }
        let mut parts = parts.into_iter();
        for &b in &need {
            let (o, p) = (parts.next().unwrap(), parts.next().unwrap());
            blocks.insert(b, (o, p));
        }
        for blk in first..=last {
            let (o, p) = &blocks[&blk];
            let start = (self.cursor % n) as usize;
            let k = (PCG_BLOCK - start).min(len - own.len());
            own.extend_from_slice(&o[start..start + k]);
            prev.extend_from_slice(&p[start..start + k]);
            self.cursor += k as u64;
        }
        let (o, p) = blocks.remove(&last).unwrap();
        self.block = Some((last, o, p));
        (own, prev)
    }
}

/// The symmetric pair-seeded PRG state of one custodian across both prime planes (`p61` and `m61`).
/// Every custodian requests the same lengths in the same order, so both members of a pair read the
/// exact same stream segment for every masked vector, and no slot is ever read twice.
pub struct Pcg {
    p61: PlaneStream,
    m61: PlaneStream,
}

impl Pcg {
    pub fn new(id: usize, pair: &[[u8; 32]; 3]) -> Self {
        // S_id = {id, id+1} is held with id + 1; S_{id-1} = {id-1, id} with id - 1.
        let own_seed = pair[(id + 1) % 3];
        let prev_seed = pair[(id + 2) % 3];
        Self {
            p61: PlaneStream::new(own_seed, prev_seed, "pcg/p61/blk"),
            m61: PlaneStream::new(own_seed, prev_seed, "pcg/m61/blk"),
        }
    }

    pub(super) fn cursor(&self) -> u64 {
        self.p61.cursor
    }

    pub(super) fn take_fp61(&mut self, len: usize) -> (Vec<u64>, Vec<u64>) {
        self.p61.take::<Fp61>(len)
    }

    pub(super) fn take_zm(&mut self, len: usize) -> (Vec<(u64, u64)>, Vec<(u64, u64)>) {
        let (po, pp) = self.p61.take::<Fp61>(len);
        let (qo, qp) = self.m61.take::<Fm61>(len);
        (po.into_iter().zip(qo).collect(), pp.into_iter().zip(qp).collect())
    }

    fn take(&mut self, len: usize) -> Rep {
        let (own, prev) = self.take_fp61(len);
        Rep { own, prev }
    }
}

/// The sacrifice coin of call `c` from both evaluators' contributions (`a`'s first).
fn sacrifice_coin(c: u64, ra: &[u8], rb: &[u8]) -> Stream {
    let mut seed = [0u8; 32];
    dark_nonlin::turboshake::turboshake256(&[&b"bonsai27b-3proc/pcg/sacrifice-coin/v1"[..], &c.to_le_bytes(), ra, rb].concat(), 0x1F, &mut seed);
    Stream::new(&seed, "pcg/sacrifice", c)
}

fn add_into(acc: &mut [u64], v: &[u64]) {
    for (a, &b) in acc.iter_mut().zip(v) {
        *a = fp61_add(*a, b);
    }
}

fn scaled(v: &[u64], k: u64) -> Vec<u64> {
    v.iter().map(|&x| fp61_mul(x, k)).collect()
}

impl Party {
    /// Pseudorandom zero share of length `len`: `PRF(S_i) - PRF(S_{i-1})`, summing to zero over the custodians.
    /// `cur` is the PCG stream position at the start of the correlation: a custodian whose stream is out of step
    /// draws different zero shares, so the shares stop summing correctly and the MAC check fails instead of the
    /// masks drifting silently (review finding).
    fn zero_share(&self, c: u64, cur: u64, lab: &str, len: usize) -> Vec<u64> {
        let me = self.id;
        let a = Stream::new(&self.pair[(me + 1) % 3], &format!("pcg/zero/{cur}/{lab}"), c).fps(len);
        let b = Stream::new(&self.pair[(me + 2) % 3], &format!("pcg/zero/{cur}/{lab}"), c).fps(len);
        vsub(&a, &b)
    }

    /// MAC share of a replicated vector: `delta_own x_own + delta_prev x_own + delta_own x_prev` + zero share,
    /// with `delta_{S_me} = Delta_{me+2}`, `delta_{S_{me-1}} = Delta_{me+1}`.
    fn rep_mac(&self, c: u64, cur: u64, lab: &str, r: &Rep) -> Vec<u64> {
        let me = self.id;
        let (d_own, d_prev) = (self.dk[(me + 2) % 3], self.dk[(me + 1) % 3]);
        let mut m: Vec<u64> = r.own.iter().zip(&r.prev).map(|(&o, &p)| fp61_add(fp61_mul(fp61_add(d_own, d_prev), o), fp61_mul(d_own, p))).collect();
        let zs = self.zero_share(c, cur, &format!("mac/{lab}"), m.len());
        add_into(&mut m, &zs);
        m
    }

    /// Dealer-free product correlation for call `c` with helper `d`: every product in `prods` shares one masked `Y`
    /// (`ny` entries, or the first product's `X` when `ny` is `None`). Returns the pair-held shares at `a` and `b`,
    /// `None` at `d`. Communication: one MAC re-share message per custodian per MAC'd product, and `d`'s hand-off to `a`.
    /// `coin` is the label of the caller's sacrifice coin stream (used only by the `pcg_oracle` exploit test).
    pub(super) fn pcg_corr(&mut self, c: u64, d: usize, ny: Option<usize>, prods: &[ProdSpec], coin: &str) -> Option<PairCorr> {
        let t0 = std::time::Instant::now();
        let r = self.pcg_corr_inner(c, d, ny, prods, coin);
        *self.comp_ms.entry("pcg_corr").or_default() += t0.elapsed().as_secs_f64() * 1e3;
        r
    }

    fn pcg_corr_inner(&mut self, c: u64, d: usize, ny: Option<usize>, prods: &[ProdSpec], coin: &str) -> Option<PairCorr> {
        let me = self.id;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        // Malicious-custodian test: one custodian's stream skips a slot (caught by the MAC check via `cur`).
        let desync = self.fire("pcg_desync");
        let pcg = self.pcg.get_or_insert_with(|| Pcg::new(me, &self.pair));
        if desync {
            pcg.take(1);
        }
        let cur = pcg.cursor();
        let xs: Vec<Rep> = prods.iter().map(|p| pcg.take(p.nx)).collect();
        let y_own;
        let yr: &Rep = match ny {
            Some(n) => {
                y_own = pcg.take(n);
                &y_own
            }
            None => &xs[0],
        };
        // Additive shares.
        let mut y = yr.own.clone();
        let mut my = self.rep_mac(c, cur, "y", yr);
        let mut out: Vec<PairProd> = Vec::with_capacity(prods.len());
        let mut reshare_to: Vec<u64> = Vec::new();
        let mut zs = Vec::with_capacity(prods.len());
        // Regression test: evaluator `a` shifts its share of the MAC'd product by `delta` before
        // the re-share (so the computed MAC follows it) and its unauthenticated sacrifice share by `t delta`, with `t`
        // read from the coin seed it shares with `b`. The sacrifice residual is unchanged.
        let oracle = me == a && prods.len() >= 2 && prods[1].checks == Some(0) && self.fire("pcg_oracle");
        let t_coin = if oracle { Stream::new(&self.pair[b], coin, c).fp() } else { 0 };
        for (k, p) in prods.iter().enumerate() {
            let xr = &xs[k];
            let mut z = (p.f)(&xr.own, &yr.own);
            add_into(&mut z, &(p.f)(&xr.prev, &yr.own));
            add_into(&mut z, &(p.f)(&xr.own, &yr.prev));
            assert_eq!(z.len(), p.nz);
            add_into(&mut z, &self.zero_share(c, cur, &format!("z{k}"), p.nz));
            if oracle && k == 0 {
                z[0] = fp61_add(z[0], TAMPER_DELTA);
            }
            if oracle && k == 1 {
                z[0] = fp61_add(z[0], fp61_mul(t_coin, TAMPER_DELTA));
            }
            {
                // Delta_me z_me needs a re-share: rho from the seed of S_me (known to me + 1), z_me - rho to me + 2.
                let rho = Stream::new(&self.pair[(me + 1) % 3], &format!("pcg/rho{k}"), c).fps(p.nz);
                reshare_to.extend(vsub(&z, &rho));
            }
            zs.push(z);
        }
        // Malicious-custodian test: a wrong MAC re-share (caught by the MAC checks).
        if !reshare_to.is_empty() && self.fire("pcg_reshare") {
            reshare_to[0] = fp61_add(reshare_to[0], TAMPER_DELTA);
        }
        // Regression test: `a` withholds its re-share, reads `b`'s coin contribution
        // first, and only then adapts its two errors to the coin and sends the re-share. Under the release ordering
        // (`checks.pcg_order`) `b` reveals nothing before `a`'s re-share has reached `d`, so waiting would stall
        // forever; the best `a` can do is commit its errors against a guessed coin, which the sacrifice rejects.
        let rush = me == a && prods.len() >= 2 && prods[1].checks == Some(0) && self.fire("pcg_rush");
        let got = if rush {
            let ra = [0x5au8; 32];
            let nz0 = prods[0].nz;
            let adapt = |t: u64, zs: &mut Vec<Vec<u64>>, rt: &mut Vec<u64>| {
                zs[0][0] = fp61_add(zs[0][0], TAMPER_DELTA);
                zs[1][0] = fp61_add(zs[1][0], fp61_mul(t, TAMPER_DELTA));
                rt[0] = fp61_add(rt[0], TAMPER_DELTA);
                rt[nz0] = fp61_add(rt[nz0], fp61_mul(t, TAMPER_DELTA));
            };
            if self.checks.pcg_order {
                adapt(sacrifice_coin(c, &ra, &[0u8; 32]).fp(), &mut zs, &mut reshare_to);
                self.rush_coin = Some((ra, None));
                self.net.exchange(vec![(d, enc_u64(&reshare_to))], &[b], Traffic::Offline).pop().unwrap()
            } else {
                let got = self.net.recv_from(b, Traffic::Offline);
                let rb = self.net.recv_from(b, Traffic::Offline);
                adapt(sacrifice_coin(c, &ra, &rb).fp(), &mut zs, &mut reshare_to);
                self.net.send_to(d, enc_u64(&reshare_to), Traffic::Offline);
                self.rush_coin = Some((ra, Some(rb)));
                got
            }
        } else {
            self.net.exchange(vec![((me + 2) % 3, enc_u64(&reshare_to))], &[(me + 1) % 3], Traffic::Offline).pop().unwrap()
        };
        let got = wire_value(dec_u64(&got));
        let mut off = 0;
        for (k, p) in prods.iter().enumerate() {
            let xr = &xs[k];
            let x = xr.own.clone();
            let (mx, mz) = {
                let mx = self.rep_mac(c, cur, &format!("x{k}"), xr);
                let z = &zs[k];
                // Local Delta_k z_me for k != me; Delta_{me-1} rho_{me-1} (me is (me-1) + 1); Delta_{me+1} w_{me+1}
                // (received from me + 1, for which me is (me+1) + 2).
                let (pm, nx_) = ((me + 2) % 3, (me + 1) % 3);
                let mut mz = scaled(z, fp61_add(self.dk[nx_], self.dk[pm]));
                let rho_prev = Stream::new(&self.pair[pm], &format!("pcg/rho{k}"), c).fps(p.nz);
                add_into(&mut mz, &scaled(&rho_prev, self.dk[pm]));
                add_into(&mut mz, &scaled(&got[off..off + p.nz], self.dk[nx_]));
                off += p.nz;
                add_into(&mut mz, &self.zero_share(c, cur, &format!("mz{k}"), p.nz));
                (mx, mz)
            };
            out.push(PairProd { x, mx, z: zs[k].clone(), mz });
        }
        assert_eq!(off, got.len(), "PCG MAC re-share length");
        // Hand-off: d's shares to a.
        if me == d {
            // Malicious-helper test: a wrong product share in the hand-off (caught by the sacrifice).
            if self.fire("pcg_handoff") {
                out[0].z[0] = fp61_add(out[0].z[0], TAMPER_DELTA);
            }
            let mut msg = enc_u64(&y);
            msg.extend(enc_u64(&my));
            for p in &out {
                for v in [&p.x, &p.mx, &p.z, &p.mz] {
                    msg.extend(enc_u64(v));
                }
            }
            self.net.exchange(vec![(a, msg)], &[], Traffic::Offline);
            // Release: `d` has `a`'s re-share (it arrived before the hand-off), so every product share is now bound and
            // `b` may reveal its coin contribution.
            if self.checks.pcg_verify && self.checks.pcg_order {
                self.net.send_to(b, vec![1], Traffic::Offline);
            }
            return None;
        }
        if me == a {
            let v = wire_value(dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap()));
            let mut o = 0;
            let mut take = |dst: &mut Vec<u64>| {
                let n = dst.len();
                add_into(dst, &v[o..o + n]);
                o += n;
            };
            take(&mut y);
            take(&mut my);
            for p in out.iter_mut() {
                take(&mut p.x);
                take(&mut p.mx);
                take(&mut p.z);
                take(&mut p.mz);
            }
            assert_eq!(o, v.len(), "PCG hand-off length");
        }
        if self.checks.pcg_verify {
            self.pcg_sacrifice(c, d, prods, &my, &out);
        }
        Some(PairCorr { y, my, prods: out })
    }

    /// Sacrifice of every main product against its sacrifice product, run by `a` and `b` once every share is fixed.
    ///
    /// A custodian is bound to its share of `Z` once it has sent its MAC re-share: changing the share later needs a
    /// MAC shift by `Delta_i`, which it does not hold. But through the re-share it can give its share any value with a
    /// consistent MAC, so the sacrifice is what binds `Z` to `F(X, Y)`. Its coin is fixed only after that: `a` and `b`
    /// swap fresh OS randomness now and hash both contributions with the call index, so the coin comes from no
    /// party's seed. A cheater whose errors `delta`, `delta'` are already fixed passes only if the coin `t` satisfies
    /// `delta' = t delta`, a hash preimage even when it sends its contribution last. The evaluators open
    /// `rho = t X - X_2` (MAC-checked) and zero-test, by MACs alone, `sum_e tau_e (t Z - Z_2 - F(rho, Y))_e`. A
    /// value-only test would let the cheater cancel the residual in the share it reports.
    fn pcg_sacrifice(&mut self, c: u64, d: usize, prods: &[ProdSpec], my: &[u64], out: &[PairProd]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let other = if me == a { b } else { a };
        // `b` reveals its contribution only after `d`'s release, i.e. after `a`'s re-share has been delivered (`a` sees `b`'s
        // re-share before its own contribution is due, so `b` is bound first in any case; `d` never sees the coin).
        if me == b && self.checks.pcg_order {
            let rel = self.net.recv_from(d, Traffic::Offline);
            assert_eq!(rel, vec![1], "PCG sacrifice release");
        }
        let (ra, rb) = match self.rush_coin.take() {
            // The rushing `a` (old order) already read `rb`; it only sends the `ra` it adapted to.
            Some((ra, Some(rb))) => {
                self.net.send_to(b, ra.to_vec(), Traffic::Offline);
                (ra.to_vec(), rb)
            }
            // The rushing `a` under the release order: it committed against `ra` and a guessed `rb`, and must use that `ra`.
            Some((ra, None)) => {
                let rb = self.net.exchange(vec![(b, ra.to_vec())], &[b], Traffic::Offline).pop().unwrap();
                (ra.to_vec(), rb)
            }
            None => {
                let mine = os_random_32();
                let theirs = self.net.exchange(vec![(other, mine.to_vec())], &[other], Traffic::Offline).pop().unwrap();
                assert_eq!(theirs.len(), 32, "PCG sacrifice coin length");
                if me == a { (mine.to_vec(), theirs) } else { (theirs, mine.to_vec()) }
            }
        };
        let mut coin = sacrifice_coin(c, &ra, &rb);
        let mut rho_sh = Vec::new();
        let mut checks = Vec::new();
        for (s, p) in prods.iter().enumerate() {
            let Some(k) = p.checks else { continue };
            assert!(prods[k].checks.is_none() && (prods[k].nx, prods[k].nz) == (p.nx, p.nz), "sacrifice product does not match its main product");
            let t = coin.fp();
            let tau = coin.fps(p.nz);
            let (xk, xs) = (&out[k], &out[s]);
            rho_sh.extend((0..p.nx).map(|i| fp61_sub(fp61_mul(t, xk.x[i]), xs.x[i])));
            checks.push((s, k, t, tau));
        }
        let th = wire_value(dec_u64(&self.net.exchange(vec![(other, enc_u64(&rho_sh))], &[other], Traffic::Offline).pop().unwrap()));
        assert_eq!(th.len(), rho_sh.len(), "PCG sacrifice opening length");
        let mut off = 0;
        for (s, k, t, tau) in checks {
            let p = &prods[s];
            let (xk, xs) = (&out[k], &out[s]);
            let rho: Vec<u64> = (0..p.nx).map(|i| fp61_add(rho_sh[off + i], th[off + i])).collect();
            #[cfg(test)]
            self.sac_views.push((t, rho.clone()));
            let mrho: Vec<u64> = (0..p.nx).map(|i| fp61_sub(fp61_mul(t, xk.mx[i]), xs.mx[i])).collect();
            off += p.nx;
            self.record(d, &rho, &mrho);
            let f_my = (p.f)(&rho, my);
            let mut mres = 0u64;
            for e in 0..p.nz {
                let r = fp61_sub(fp61_sub(fp61_mul(t, xk.mz[e]), xs.mz[e]), f_my[e]);
                mres = fp61_add(mres, fp61_mul(tau[e], r));
            }
            self.record_test(d, &[mres]);
        }
    }

    fn zero_share_r<R: AuthRing>(&self, c: u64, cur: u64, lab: &str, len: usize) -> Vec<R::E> {
        let me = self.id;
        let a = R::rands(&mut Stream::new(&self.pair[(me + 1) % 3], &format!("pcg/zero/{cur}/{lab}"), c), len);
        let b = R::rands(&mut Stream::new(&self.pair[(me + 2) % 3], &format!("pcg/zero/{cur}/{lab}"), c), len);
        R::vsub(&a, &b)
    }

    fn zero_share_mac_r<R: AuthRing>(&self, c: u64, cur: u64, lab: &str, len: usize) -> Vec<R::Mac> {
        let me = self.id;
        let a = R::mac_rands(&mut Stream::new(&self.pair[(me + 1) % 3], &format!("pcg/zero/{cur}/{lab}"), c), len);
        let b = R::mac_rands(&mut Stream::new(&self.pair[(me + 2) % 3], &format!("pcg/zero/{cur}/{lab}"), c), len);
        R::mac_vsub(&a, &b)
    }

    fn rep_mac_r<R: AuthRing>(&self, c: u64, cur: u64, lab: &str, own: &[R::E], prev: &[R::E]) -> Vec<R::Mac> {
        let me = self.id;
        let (d_own, d_prev) = (R::key_mac(self, (me + 2) % 3), R::key_mac(self, (me + 1) % 3));
        let d_sum = R::mac_add(d_own, d_prev);
        let mut m: Vec<R::Mac> = own.iter().zip(prev).map(|(&o, &p)| R::mac_add(R::mac_scale(o, d_sum), R::mac_scale(p, d_own))).collect();
        let zs = self.zero_share_mac_r::<R>(c, cur, &format!("mac/{lab}"), m.len());
        for (a, &b) in m.iter_mut().zip(&zs) {
            *a = R::mac_add(*a, b);
        }
        m
    }

    /// Ring-generic dealer-free product correlation (`--dealer-free` over `Fp61`, `Zm`, or `ZmExt2`): CNF pair-seeded
    /// replicated expansion + cyclic base-ring MAC reshare (0 extra wire bytes for `Ext2` MACs!) + helper hand-off
    /// + post-commitment OS-random coin sacrifice (`dealt_elements == 0`).
    pub(super) fn pcg_corr_r<R: AuthRing>(&mut self, c: u64, d: usize, ny: Option<usize>, prods: &[ProdSpecR<'_, R>]) -> Option<PairCorrR<R>> {
        self.pcg_corr_r_with::<R>(c, d, ny, None, prods)
    }

    /// [`Party::pcg_corr_r`] against a persistent mask `Y` ([`RepMaskR`]) instead of a fresh one: the products are
    /// `F(X, Y)` for fresh `X` components and the stored `Y` components, and `d`'s hand-off carries only the products'
    /// `X`, `Z` shares (the mask's pair-held shares were handed over once, in [`Party::pcg_mask_r`]). `my` is the pair-held MAC
    /// share of `Y` the sacrifice needs (empty at `d`).
    pub(super) fn pcg_corr_given_r<R: AuthRing>(&mut self, c: u64, d: usize, y: GivenY<'_, R>, prods: &[ProdSpecR<'_, R>]) -> Option<PairCorrR<R>> {
        self.pcg_corr_r_with::<R>(c, d, None, Some(y), prods)
    }

    fn pcg_corr_r_with<R: AuthRing>(&mut self, c: u64, d: usize, ny: Option<usize>, given: Option<GivenY<'_, R>>, prods: &[ProdSpecR<'_, R>]) -> Option<PairCorrR<R>> {
        let t0 = std::time::Instant::now();
        // An extension challenge times a base-ring operand has two independent
        // coordinates. Each coordinate needs its own blinded sacrifice product.
        let mut specs: Vec<_> = prods.iter().map(|p| ProdSpecR { nx: p.nx, nz: p.nz, checks: p.checks, f: p.f }).collect();
        if R::MAC_BYTES > R::BYTES {
            specs.extend(prods.iter().filter(|p| p.checks.is_some()).map(|p| ProdSpecR {
                nx: p.nx, nz: p.nz, checks: p.checks, f: p.f,
            }));
        }
        let mut r = self.pcg_corr_r_inner(c, d, ny, given, &specs);
        if let Some(corr) = &mut r { corr.prods.truncate(prods.len()); }
        *self.comp_ms.entry("pcg_corr").or_default() += t0.elapsed().as_secs_f64() * 1e3;
        r
    }

    fn pcg_corr_r_inner<R: AuthRing>(&mut self, c: u64, d: usize, ny: Option<usize>, given: Option<GivenY<'_, R>>, prods: &[ProdSpecR<'_, R>]) -> Option<PairCorrR<R>> {
        let me = self.id;
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let desync = self.fire("pcg_desync");
        let pair = self.pair;
        let pcg = self.pcg.get_or_insert_with(|| Pcg::new(me, &pair));
        if desync {
            let _ = R::pcg_take_w(pcg, 1);
        }
        let cur = pcg.cursor();
        let xs: Vec<(Vec<R::E>, Vec<R::E>)> = prods.iter().map(|p| R::pcg_take_w(pcg, p.nx)).collect();
        let y_own;
        let y_given;
        let yr: &(Vec<R::E>, Vec<R::E>) = match (&given, ny) {
            (Some(g), _) => {
                y_given = (g.own.to_vec(), g.prev.to_vec());
                &y_given
            }
            (None, Some(n)) => {
                y_own = R::pcg_take_w(pcg, n);
                &y_own
            }
            (None, None) => &xs[0],
        };
        let (mut y, mut my) = match &given {
            Some(g) => (Vec::new(), g.my.to_vec()),
            None => (yr.0.clone(), self.rep_mac_r::<R>(c, cur, "y", &yr.0, &yr.1)),
        };
        let mut out: Vec<PairProdR<R>> = Vec::with_capacity(prods.len());
        let mut reshare_to: Vec<R::E> = Vec::new();
        let mut zs = Vec::with_capacity(prods.len());
        let add_into_r = |acc: &mut [R::E], v: &[R::E]| {
            for (x, &y) in acc.iter_mut().zip(v) {
                *x = R::add(*x, y);
            }
        };
        let add_into_mac = |acc: &mut [R::Mac], v: &[R::Mac]| {
            for (x, &y) in acc.iter_mut().zip(v) {
                *x = R::mac_add(*x, y);
            }
        };
        let scaled_mac = |v: &[R::E], k: R::Mac| -> Vec<R::Mac> { v.iter().map(|&x| R::mac_scale(x, k)).collect() };
        for (k, p) in prods.iter().enumerate() {
            let xr = &xs[k];
            let mut z = (p.f)(&xr.0, &yr.0);
            add_into_r(&mut z, &(p.f)(&xr.1, &yr.0));
            add_into_r(&mut z, &(p.f)(&xr.0, &yr.1));
            assert_eq!(z.len(), p.nz);
            add_into_r(&mut z, &self.zero_share_r::<R>(c, cur, &format!("z{k}"), p.nz));
            let rho = R::rands(&mut Stream::new(&self.pair[(me + 1) % 3], &format!("pcg/rho{k}"), c), p.nz);
            reshare_to.extend(R::vsub(&z, &rho));
            zs.push(z);
        }
        if !reshare_to.is_empty() && self.fire("pcg_reshare") {
            reshare_to[0] = R::add(reshare_to[0], R::from_i128(TAMPER_DELTA as i128));
        }
        let got = wire_value(R::dec(&self.net.exchange(vec![((me + 2) % 3, R::enc(&reshare_to))], &[(me + 1) % 3], Traffic::Offline).pop().unwrap()));
        let mut off = 0;
        let (pm, nx_) = ((me + 2) % 3, (me + 1) % 3);
        let (k_pm, k_nx) = (R::key_mac(self, pm), R::key_mac(self, nx_));
        let k_both = R::mac_add(k_nx, k_pm);
        for (k, p) in prods.iter().enumerate() {
            let xr = &xs[k];
            let x = xr.0.clone();
            let mx = self.rep_mac_r::<R>(c, cur, &format!("x{k}"), &xr.0, &xr.1);
            let z = &zs[k];
            let mut mz = scaled_mac(z, k_both);
            let rho_prev = R::rands(&mut Stream::new(&self.pair[pm], &format!("pcg/rho{k}"), c), p.nz);
            add_into_mac(&mut mz, &scaled_mac(&rho_prev, k_pm));
            add_into_mac(&mut mz, &scaled_mac(&got[off..off + p.nz], k_nx));
            off += p.nz;
            add_into_mac(&mut mz, &self.zero_share_mac_r::<R>(c, cur, &format!("mz{k}"), p.nz));
            out.push(PairProdR { x, mx, z: zs[k].clone(), mz });
        }
        assert_eq!(off, got.len(), "PCG MAC re-share length");
        if me == d {
            if self.fire("pcg_handoff") {
                out[0].z[0] = R::add(out[0].z[0], R::from_i128(TAMPER_DELTA as i128));
            }
            let mut msg = R::enc(&y);
            if given.is_none() {
                msg.extend(R::mac_enc(&my));
            }
            for p in &out {
                msg.extend(R::enc(&p.x));
                msg.extend(R::mac_enc(&p.mx));
                msg.extend(R::enc(&p.z));
                msg.extend(R::mac_enc(&p.mz));
            }
            for frame in msg.chunks(super::MAX_FRAME) {
                self.net.send_to(a, frame.to_vec(), Traffic::Offline);
            }
            if self.checks.pcg_verify && self.checks.pcg_order {
                self.net.send_to(b, vec![1], Traffic::Offline);
            }
            return None;
        }
        if me == a {
            // The public product shapes fix the total size before reading any frame.
            let words = y.len() + out.iter().map(|p| p.x.len() + p.z.len()).sum::<usize>();
            let bytes = words * (R::BYTES + R::MAC_BYTES);
            let mut raw = Vec::with_capacity(bytes);
            while raw.len() < bytes {
                let frame = self.net.recv_from(d, Traffic::Offline);
                if frame.len() != (bytes - raw.len()).min(super::MAX_FRAME) {
                    wire_value::<()>(Err(super::WireError::InvalidLength));
                }
                raw.extend_from_slice(&frame);
            }
            let mut bo = 0usize;
            let take_v = |bo: &mut usize, dst: &mut Vec<R::E>| {
                let nb = dst.len() * R::BYTES;
                let dec = wire_value(R::dec(&raw[*bo..*bo + nb]));
                *bo += nb;
                add_into_r(dst, &dec);
            };
            let take_m = |bo: &mut usize, dst: &mut Vec<R::Mac>| {
                let nb = dst.len() * R::MAC_BYTES;
                let dec = wire_value(R::mac_dec(&raw[*bo..*bo + nb]));
                *bo += nb;
                add_into_mac(dst, &dec);
            };
            take_v(&mut bo, &mut y);
            if given.is_none() {
                take_m(&mut bo, &mut my);
            }
            for p in out.iter_mut() {
                take_v(&mut bo, &mut p.x);
                take_m(&mut bo, &mut p.mx);
                take_v(&mut bo, &mut p.z);
                take_m(&mut bo, &mut p.mz);
            }
            assert_eq!(bo, raw.len(), "PCG hand-off length");
        }
        if self.checks.pcg_verify {
            self.pcg_sacrifice_r::<R>(c, d, prods, &my, &out);
        }
        Some(PairCorrR { y, my, prods: out })
    }

    /// A fresh mask `B` of `n` entries from the PCG stream (replicated components, pair-held share and MAC share at the
    /// evaluators of helper `d`): `d` hands its share and MAC share to `a` (one offline message of `n (BYTES +
    /// MAC_BYTES)` bytes); nothing else is sent. The mask is only ever used opened against a MAC-checked value
    /// (`Y - B`), so a wrong hand-off fails that opening's MAC check.
    pub(super) fn pcg_mask_r<R: AuthRing>(&mut self, c: u64, d: usize, n: usize) -> RepMaskR<R> {
        let me = self.id;
        let a = (d + 1) % 3;
        let pair = self.pair;
        let pcg = self.pcg.get_or_insert_with(|| Pcg::new(me, &pair));
        let cur = pcg.cursor();
        let (own, prev) = R::pcg_take_w(pcg, n);
        let mut b = own.clone();
        let mut mb = self.rep_mac_r::<R>(c, cur, "mask", &own, &prev);
        if me == d {
            let mut msg = R::enc(&b);
            msg.extend(R::mac_enc(&mb));
            for frame in msg.chunks(super::MAX_FRAME) {
                self.net.send_to(a, frame.to_vec(), Traffic::Offline);
            }
            return RepMaskR { own, prev, b: Vec::new(), mb: Vec::new() };
        }
        if me == a {
            let bytes = n * (R::BYTES + R::MAC_BYTES);
            let mut raw = Vec::with_capacity(bytes);
            while raw.len() < bytes {
                let frame = self.net.recv_from(d, Traffic::Offline);
                if frame.len() != (bytes - raw.len()).min(super::MAX_FRAME) {
                    wire_value::<()>(Err(super::WireError::InvalidLength));
                }
                raw.extend_from_slice(&frame);
            }
            let vb = n * R::BYTES;
            let dv = wire_value(R::dec(&raw[..vb]));
            let dm = wire_value(R::mac_dec(&raw[vb..]));
            b = R::vadd(&b, &dv);
            mb = R::mac_vadd(&mb, &dm);
        }
        RepMaskR { own, prev, b, mb }
    }

    fn pcg_sacrifice_r<R: AuthRing>(&mut self, c: u64, d: usize, prods: &[ProdSpecR<'_, R>], my: &[R::Mac], out: &[PairProdR<R>]) {
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        let other = if me == a { b } else { a };
        if me == b && self.checks.pcg_order {
            let rel = self.net.recv_from(d, Traffic::Offline);
            assert_eq!(rel, vec![1], "PCG sacrifice release");
        }
        let mine = os_random_32();
        let domain = b"bonsai3proc/pcg-sacrifice/coin-commit/v1";
        let commitment = super::ringmpc::coin_commitment(domain, c, d, me, &mine);
        let expected = self.net.exchange(vec![(other, commitment.to_vec())], &[other], Traffic::Offline).pop().unwrap();
        let theirs = self.net.exchange(vec![(other, mine.to_vec())], &[other], Traffic::Offline).pop().unwrap();
        assert_eq!(theirs.len(), 32, "PCG sacrifice coin length");
        let opening: &[u8; 32] = theirs.as_slice().try_into().unwrap();
        assert_eq!(expected.as_slice(), super::ringmpc::coin_commitment(domain, c, d, other, opening), "PCG coin opening");
        let (ra, rb) = if me == a { (mine.to_vec(), theirs) } else { (theirs, mine.to_vec()) };
        let mut coin = sacrifice_coin(c, &ra, &rb);
        let mut rho_sh = Vec::new();
        let mut checks = Vec::new();
        for (s, p) in prods.iter().enumerate() {
            let Some(k) = p.checks else { continue };
            assert!(prods[k].checks.is_none() && (prods[k].nx, prods[k].nz) == (p.nx, p.nz));
            let t = R::rand(&mut coin);
            let (xk, xs) = (&out[k], &out[s]);
            rho_sh.extend((0..p.nx).map(|i| R::sub(R::mul(t, xk.x[i]), xs.x[i])));
            checks.push((s, k, t));
        }
        let th = wire_value(R::dec(&self.net.exchange(vec![(other, R::enc(&rho_sh))], &[other], Traffic::Offline).pop().unwrap()));
        assert_eq!(th.len(), rho_sh.len(), "PCG sacrifice opening length");
        let mut off = 0;
        for (s, k, t) in checks {
            let p = &prods[s];
            let (xk, xs) = (&out[k], &out[s]);
            let rho: Vec<R::E> = (0..p.nx).map(|i| R::add(rho_sh[off + i], th[off + i])).collect();
            let mrho: Vec<R::Mac> = (0..p.nx).map(|i| R::mac_sub(R::mac_scale(t, xk.mx[i]), xs.mx[i])).collect();
            off += p.nx;
            self.record_a::<R>(d, &rho, &mrho);
            // Apply bilinear `f(rho, my)` componentwise over the MAC coordinates:
            // for scalar MACs (`MAC_BYTES == BYTES`), `my` is a single `R::E` slice; for `ZmExt2` (`MAC_BYTES == 32`),
            // apply `f` once to `m0` and once to `m1`.
            let f_my: Vec<R::Mac> = if R::MAC_BYTES == R::BYTES {
                let my_e = wire_value(R::dec(&R::mac_enc(my)));
                wire_value(R::mac_dec(&R::enc(&(p.f)(&rho, &my_e))))
            } else {
                // Ext2 MAC: `my` encodes `[m0 (16B), m1 (16B)]` per entry.
                let raw = R::mac_enc(my);
                let mut m0_b = Vec::with_capacity(my.len() * R::BYTES);
                let mut m1_b = Vec::with_capacity(my.len() * R::BYTES);
                for ch in raw.chunks_exact(R::MAC_BYTES) {
                    m0_b.extend_from_slice(&ch[..R::BYTES]);
                    m1_b.extend_from_slice(&ch[R::BYTES..]);
                }
                let f0 = R::enc(&(p.f)(&rho, &wire_value(R::dec(&m0_b))));
                let f1 = R::enc(&(p.f)(&rho, &wire_value(R::dec(&m1_b))));
                let mut combined = Vec::with_capacity(p.nz * R::MAC_BYTES);
                for (c0, c1) in f0.chunks_exact(R::BYTES).zip(f1.chunks_exact(R::BYTES)) {
                    combined.extend_from_slice(c0);
                    combined.extend_from_slice(c1);
                }
                wire_value(R::mac_dec(&combined))
            };
            let mut residuals = Vec::with_capacity(p.nz);
            for e in 0..p.nz {
                let r = R::mac_sub(R::mac_sub(R::mac_scale(t, xk.mz[e]), xs.mz[e]), f_my[e]);
                residuals.push(r);
            }
            self.record_test_a::<R>(d, &residuals);
            self.sacrificed += 1;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_nonlin::field61::fp61_pow;

    /// The symmetric stream never repeats a slot on either plane (`p61` or `m61`): consecutive takes, also across
    /// block boundaries and past 2^20 blocks, give distinct values; two custodians sharing a pair read the exact same
    /// component on both planes.
    #[test]
    fn stream_slots_are_fresh_and_shared_by_the_pair() {
        let pairs = [[[0u8; 32], [7u8; 32], [8u8; 32]], [[7u8; 32], [0u8; 32], [9u8; 32]]]; // custodians 0 and 1
        let (mut p0, mut p1) = (Pcg::new(0, &pairs[0]), Pcg::new(1, &pairs[1]));
        // Pair S_0 = {0, 1}: custodian 0's own component is custodian 1's prev component on BOTH planes.
        let (a0, a1) = (p0.take_zm(PCG_BLOCK + 10), p1.take_zm(PCG_BLOCK + 10));
        assert_eq!(a0.0, a1.1);
        assert_ne!(a0.0, a0.1);
        let c0 = p0.take_zm(PCG_BLOCK + 10);
        assert_ne!(a0.0, c0.0);
        // A second round of a different length, crossing a block boundary, stays aligned across the pair.
        let (d0, d1) = (p0.take_zm(3 * PCG_BLOCK / 2), { p1.take_zm(PCG_BLOCK + 10); p1.take_zm(3 * PCG_BLOCK / 2) });
        assert_eq!(d0.0, d1.1);
        assert_ne!(a0.0[..10], a0.0[PCG_BLOCK..PCG_BLOCK + 10]);
        // Distinct block indices never collide on either plane.
        let (b0_p, _) = p0.p61.expand_block::<Fp61>(0);
        let (bw_p, _) = p0.p61.expand_block::<Fp61>(1 << 20);
        assert_ne!(b0_p, bw_p);
        let (b0_q, _) = p0.m61.expand_block::<Fm61>(0);
        let (bw_q, _) = p0.m61.expand_block::<Fm61>(1 << 20);
        assert_ne!(b0_q, bw_q);
        // Domain separation between p61 and m61 streams under identical pair seeds.
        assert_ne!(b0_p, b0_q);
    }

    /// Three custodians on threads over a real `Mesh`; `f(party)` runs on each. `Err` for a custodian that panicked.
    fn run3<R: Send + 'static>(tag: &str, f: impl Fn(&mut Party) -> R + Send + Sync + Copy + 'static) -> Vec<std::thread::Result<R>> {
        let dir = std::env::temp_dir().join(format!("pcgcorr-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        let listener = std::os::unix::net::UnixListener::bind(dir.join("client.sock")).unwrap();
        let client = std::thread::spawn(move || (0..3).map(|_| Link::new(listener.accept().unwrap().0).unwrap()).collect::<Vec<_>>());
        let hs: Vec<_> = (0..3)
            .map(|id| {
                let dir = dir.clone();
                std::thread::spawn(move || {
                    let pair: [[u8; 32]; 3] = std::array::from_fn(|j| [(id.min(j) * 3 + id.max(j)) as u8 + 31; 32]);
                    let mut p = Party::new(Mesh::start(id, &dir, false).unwrap(), pair, [id as u8 + 90; 32]);
                    p.dealer_free = true;
                    let r = f(&mut p);
                    p.flush();
                    r
                })
            })
            .collect();
        let out = hs.into_iter().map(|h| h.join()).collect();
        drop(client.join());
        let _ = std::fs::remove_dir_all(&dir);
        out
    }

    fn share3(id: usize, xs: &[u64]) -> Vec<u64> {
        xs.iter().enumerate().map(|(i, &x)| match id { 0 => fp61_sub(x, 1000 + i as u64), 1 => 1000 + i as u64, _ => 0 }).collect()
    }

    /// Opening of an arbitrary sharing to `d`'s evaluators (`None` at `d`).
    fn reveal(p: &mut Party, y: &Au, d: usize) -> Option<Vec<u64>> {
        let y = p.to_pair(y, d);
        let o = p.open_pair(d, &y, "test/reveal");
        (p.id != d).then_some(o)
    }

    /// The input of a dealer-free `mul_map` is hidden from each evaluator only if the PCG sacrifice mask is opened once.
    /// With the primitive's own sacrifice also run (the 78e1e4e construction, `force_prim_sac`), an evaluator holds
    /// `t X - X_2` and `t' X - X_2`, solves for the Beaver mask `X`, and adds it to the opened `x - X`.
    #[test]
    fn evaluator_recovers_mul_input_when_the_pcg_sacrifice_mask_is_opened_twice() {
        const X0: u64 = 4_242_424_242;
        let mut recovered = Vec::new();
        for force in [true, false] {
            let per = run3(if force { "twice" } else { "once" }, move |p| {
                p.force_prim_sac = force;
                let x = p.auth3(&share3(p.id, &[X0, 7]));
                let y = p.auth3(&share3(p.id, &[3, 5]));
                let _ = p.mul(&x, &y);
                // The curious evaluator's best reading from what it saw.
                if p.sac_views.len() < 2 || p.e_views.is_empty() {
                    return false;
                }
                let ((t1, r1), (t2, r2)) = (&p.sac_views[0], &p.sac_views[1]);
                let mask = fp61_mul(fp61_sub(r1[0], r2[0]), fp61_pow(fp61_sub(*t1, *t2), P61 - 2));
                fp61_add(p.e_views[0][0], mask) == X0
            });
            recovered.push(per.into_iter().map(|r| r.expect("honest run must pass every check")).any(|b| b));
        }
        assert_eq!(recovered, vec![true, false], "input readable with the double opening, and only then");
    }

    /// `df_bits`: authenticated, pair-held values that open to bits (both values occur), with every check passing.
    #[test]
    fn dealer_free_bits_open_to_bits() {
        let per = run3("bits", |p| {
            let b = p.df_bits(0, 256);
            reveal(p, &b, 0)
        });
        let opened: Vec<Vec<u64>> = per.into_iter().filter_map(|r| r.expect("honest run")).collect();
        assert_eq!(opened.len(), 2);
        assert_eq!(opened[0], opened[1]);
        assert!(opened[0].iter().all(|&v| v <= 1), "a non-bit was produced");
        let ones = opened[0].iter().filter(|&&v| v == 1).count();
        assert!((64..=192).contains(&ones), "{ones} ones of 256");
    }

    /// A holder of a pair bit that authenticates the non-bit 2 is rejected by the MAC check (deviation `dfbit_pair`).
    #[test]
    fn pair_bit_holder_authenticating_a_non_bit_is_rejected() {
        let per = run3("bitcheat", |p| {
            p.tamper = Some("dfbit_pair".into());
            let b = p.df_bits(0, 16);
            let _ = reveal(p, &b, 0);
        });
        assert!(per.iter().any(|r| r.is_err()), "the non-bit pair input went undetected");
    }

    /// `prod_r (x - r) = 0` by the product tree: values among the roots pass, a value outside them aborts.
    #[test]
    fn dealer_free_root_check_rejects_a_value_outside_the_roots() {
        for (tag, v, ok) in [("in", 2u64, true), ("out", 3u64, false)] {
            let per = run3(tag, move |p| {
                let x = p.auth3(&share3(p.id, &[0, 1, v, 1, 0]));
                p.poly_check(&x, &[0, 1, 2], 0, true, "test/roots");
            });
            assert_eq!(per.iter().all(|r| r.is_ok()), ok, "value {v}");
        }
    }

    /// Horner evaluation on verified products equals the cleartext polynomial.
    #[test]
    fn dealer_free_poly_eval_matches_cleartext() {
        let xs = [0u64, 1, 2, 9, fp61_sub(0, 4)];
        let coef = [5u64, 2, 0, 1]; // x^3 + 2x + 5
        let per = run3("horner", move |p| {
            let x = p.auth3(&share3(p.id, &xs));
            let y = p.poly_eval(&x, &coef, "test/horner");
            reveal(p, &y, 1)
        });
        let want: Vec<u64> = xs.iter().map(|&x| fp61_add(fp61_add(fp61_mul(fp61_mul(x, x), x), fp61_mul(2, x)), 5)).collect();
        for o in per.into_iter().filter_map(|r| r.expect("honest run")) {
            assert_eq!(o, want);
        }
    }

    /// Dealer-free truncation masks must be uniform mod `p`: with the rejection every mask is below `p - 1`; without
    /// it (the 5c0efdc construction) masks at or above `p - 1` occur at rate `2^-7`, which skews `x + u mod p`.
    #[test]
    fn dealer_free_masks_at_or_above_p_minus_one_are_rejected() {
        const N: usize = 2048;
        let mut over = Vec::new();
        for reject in [true, false] {
            let per = run3(if reject { "mask-rej" } else { "mask-raw" }, move |p| {
                p.no_mask_reject = !reject;
                let b = p.df_mask_bits(0, N);
                reveal(p, &b, 0)
            });
            let opened: Vec<Vec<u64>> = per.into_iter().filter_map(|r| r.expect("honest run")).collect();
            assert_eq!(opened[0], opened[1]);
            assert!(opened[0].iter().all(|&v| v <= 1));
            let us: Vec<u64> = opened[0].chunks_exact(61).map(|ch| ch.iter().enumerate().fold(0u64, |a, (i, &v)| a | (v << i))).collect();
            assert_eq!(us.len(), N);
            over.push(us.iter().filter(|&&u| u >= P61 - 1).count());
        }
        assert_eq!(over[0], 0, "a mask at or above p - 1 was kept");
        assert!(over[1] > 0, "without the rejection no mask reached p - 1 in {N} draws");
    }

    /// `mask_slack(n)` extra masks run out with probability below `2^-40` (exact binomial tail, rejection rate `2^-7`),
    /// and are within 20 % (plus 3) of the least slack that does.
    #[test]
    fn mask_slack_keeps_the_run_out_probability_below_two_to_minus_forty() {
        use super::super::dfgates::mask_slack;
        // P[more than k of m rejected], summed from r = k + 1 until the terms are negligible.
        let tail = |m: usize, k: usize| -> f64 {
            let (lq, l1q) = ((1.0f64 / 128.0).ln(), (127.0f64 / 128.0).ln());
            let lnfact = |x: usize| -> f64 { (1..=x).map(|i| (i as f64).ln()).sum() };
            let mut lc = lnfact(m) - lnfact(k + 1) - lnfact(m - k - 1);
            let mut t = 0.0;
            for r in k + 1..=m {
                if r > k + 1 {
                    lc += ((m - r + 1) as f64).ln() - (r as f64).ln();
                }
                let term = (lc + r as f64 * lq + (m - r) as f64 * l1q).exp();
                t += term;
                if term < t * 1e-30 {
                    break;
                }
            }
            t
        };
        for n in [1usize, 2, 64, 4096, 100_000] {
            let k = mask_slack(n);
            assert!(tail(n + k, k) < 2f64.powi(-40), "n {n}: slack {k} runs out too often");
            // Below the mean number of rejections the tail is about 1/2, so the search can start there.
            let mut kmin = n / 128;
            while tail(n + kmin, kmin) >= 2f64.powi(-40) {
                kmin += 1;
            }
            assert!(k <= kmin + kmin / 5 + 3, "n {n}: slack {k}, least sufficient {kmin}");
        }
    }

    /// Pooled masks are consumed in order, never twice, and a request the pool cannot cover is generated inline
    /// (and counted), with every custodian taking the same branch.
    #[test]
    fn pooled_masks_are_used_once_and_shortfalls_go_inline() {
        let per = run3("pool", |p| {
            p.prefill_masks([0, 10, 0]);
            let a = p.masks_for(1, 4);
            let b = p.masks_for(1, 4);
            let c = p.masks_for(1, 4); // 2 left in the pool: generated inline
            let opened: Vec<Option<Vec<u64>>> = [a, b, c].iter().map(|m| reveal(p, m, 1)).collect();
            (p.masks_used, p.masks_inline, opened)
        });
        let mut views = Vec::new();
        for r in per {
            let (used, inline, opened) = r.expect("honest run");
            assert_eq!(used, [0, 12, 0]);
            assert_eq!(inline, [0, 4, 0]);
            if let [Some(a), Some(b), Some(c)] = &opened[..] {
                views.push((a.clone(), b.clone(), c.clone()));
            }
        }
        assert_eq!(views.len(), 2);
        assert_eq!(views[0], views[1]);
        let (a, b, c) = &views[0];
        assert!(a.iter().chain(b).chain(c).all(|&v| v <= 1));
        // Every 61-bit mask handed out is distinct (a reused mask would repeat a chunk).
        let chunks: Vec<&[u64]> = a.chunks_exact(61).chain(b.chunks_exact(61)).chain(c.chunks_exact(61)).collect();
        assert_eq!(chunks.len(), 12);
        let distinct: std::collections::BTreeSet<&[u64]> = chunks.iter().copied().collect();
        assert_eq!(distinct.len(), 12, "a mask was handed out twice");
    }
}
