// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-token (epoch) settlement of `lpn_mask` products, with one transcript root and one PoUW ticket.
//!
//! The hook calls the miner once per matmul, about 120 times per token, and today it settles and mines each call
//! (`bonsai_ternary_pouw::mine_and_settle5_on`). An epoch replaces that:
//!
//! 1. **Optimistic products inside authenticated MPC.** For product `l` the miner returns `Y_l = X'_l W_l`. The
//!    custodians record it strictly via [`Epoch::record_sealed`], which unmasks the output into
//!    [`EpochSealedShares`] (3-of-3 secret shares usable only via [`EpochSealedShares::party_share`] inside
//!    authenticated MPC). Cleartext reconstruction is statically gated on [`EpochReceipt::release`], which can only
//!    be obtained after [`Epoch::finish`] succeeds; intermediate range or protocol aborts cannot act as a 1-bit oracle
//!    before the folded check, and dropping an unfinished [`Epoch`] automatically retires every recorded key via
//!    [`Drop`]. They append `(layer, call, batches, digest of each custodian's message, digest of Y_l)` to a hash
//!    chain and keep the product's pair-coheld probe residuals `Y_l r^{(p)} - sum_c partial_c^{(p)}`, which are all
//!    zero for an honest product.
//! 2. **One folded check.** At the end of the token ([`Epoch::finish`]) the custodians draw [`FOLDS`] independent
//!    coefficient vectors `rho_f` that the miner never sees, after every `Y_l` is fixed, and accept iff
//!    `sum_i rho_{f,i} e_i = 0` for every `f`, over every residual of every product across all three custodian pairs.
//!    A wrong product leaves a non-zero residual in the honest pair except with probability `<= p^-4`
//!    (`lpn_settlement_sound`, per product, even against Miner + 1 corrupt custodian). Given a non-zero residual,
//!    all four folds vanish for at most a `p^-4` fraction of the coefficients (`epoch_fold_sound`). One fold would be
//!    `1/p = 2^-31`, which is why there are four. On failure (or early drop) every key the epoch used is retired, and
//!    no [`EpochReceipt`] is issued.
//! 3. **One ticket.** The ticket is `TurboSHAKE256(root, epoch)` read as an integer. The miner cannot change the root
//!    without changing a product that the fold then rejects, and the epoch has no nonce, so it cannot grind: one
//!    epoch of verified products buys exactly one draw.
//!
//! Who learns what is `lpn_mask`'s, plus the root and ticket, which are public. Nothing is unmasked to cleartext
//! outside authenticated MPC before [`Epoch::finish`] succeeds and returns an [`EpochReceipt`].
//!
//! Not covered: the PoUW economics (which epochs earn tickets: custodian-signed epochs only, so that a miner cannot
//! mine its own inputs), the chain format, and public verifiability. The fold is a designated-verifier check by the
//! custodians, unlike `settle_q5_lift`.

use crate::lpn_mask::{reconstruct, LpnCorrection, LpnReject, LpnSettleKey, MaskedMsg, ProbePartial, SettledLpn, P31};
use crate::xof::{ds, ticket_value, Digest, Ts};

/// Independent fold coefficient vectors: `p^-FOLDS < 2^-123`.
pub const FOLDS: usize = 4;

/// TurboSHAKE256 digest of a `u32` vector.
fn digest_u32(tag: &[u8], v: &[u32]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(tag).absorb_u64(v.len() as u64);
    let mut buf = Vec::with_capacity(4 * v.len());
    for &x in v {
        buf.extend_from_slice(&x.to_le_bytes());
    }
    h.absorb(&buf);
    h.digest()
}

/// Authenticated 3-of-3 secret shares held inside MPC until [`Epoch::finish`] produces an [`EpochReceipt`].
/// Cleartext reconstruction is statically gated on [`EpochReceipt::release`] so intermediate range aborts
/// cannot act as a 1-bit oracle before the folded settlement check runs.
pub struct EpochSealedShares {
    epoch_id: u64,
    epoch_tag: Digest,
    product_idx: usize,
    shares: [Vec<u32>; 3],
}

impl EpochSealedShares {
    /// Custodian `party`'s local share slice (remains secret-shared inside MPC; never reconstructed alone).
    pub fn party_share(&self, party: usize) -> &[u32] {
        &self.shares[party]
    }
}

/// One token's worth of optimistic products. Implements [`Drop`] so ANY mid-epoch abort or early drop
/// automatically retires every [`LpnSettleKey`] recorded so far.
pub struct Epoch<'k> {
    pub id: u64,
    epoch_tag: Digest,
    root: Digest,
    pending: Vec<(&'k LpnSettleKey, Vec<u64>)>,
    settled: bool,
}

impl Drop for Epoch<'_> {
    fn drop(&mut self) {
        if !self.settled {
            for (k, _) in &self.pending {
                k.retire();
            }
        }
    }
}

/// A settled epoch: its root, its ticket, epoch id, and how many products it covered.
/// Required to release cleartext outputs from [`EpochSealedShares`]; cannot be constructed outside [`Epoch::finish`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochReceipt {
    pub id: u64,
    pub root: Digest,
    pub ticket: u64,
    pub products: usize,
    epoch_tag: Digest,
}

impl EpochReceipt {
    /// Releases the cleartext product from [`EpochSealedShares`] only after this receipt proved this exact epoch settled.
    pub fn release(&self, sealed: &EpochSealedShares) -> Result<Vec<i64>, LpnReject> {
        if sealed.epoch_id != self.id || sealed.epoch_tag != self.epoch_tag || sealed.product_idx >= self.products {
            return Err(LpnReject::Call);
        }
        Ok(reconstruct([&sealed.shares[0], &sealed.shares[1], &sealed.shares[2]]))
    }
}

impl<'k> Epoch<'k> {
    /// Opens epoch `id` bound to `context` (the model's weight registry root and the client's session).
    pub fn new(id: u64, context: &Digest) -> Self {
        static EPOCH_CTR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
        let ctr = EPOCH_CTR.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let mut h = Ts::new(ds::NODE);
        h.absorb(b"epoch_pouw/start").absorb_u64(id).absorb(context);
        let root = h.digest();
        let mut ht = Ts::new(ds::NODE);
        ht.absorb(b"epoch_pouw/tag").absorb(&root).absorb_u64(ctr);
        Self { id, epoch_tag: ht.digest(), root, pending: Vec::new(), settled: false }
    }

    /// Records product `layer` and unmasks it strictly into [`EpochSealedShares`] kept inside MPC until [`Self::finish`].
    pub fn record_sealed(
        &mut self,
        layer: u32,
        key: &'k LpnSettleKey,
        msgs: [&MaskedMsg; 3],
        partials: [&ProbePartial; 3],
        corr: [LpnCorrection; 3],
        y: Vec<u32>,
        t_tok: usize,
    ) -> Result<EpochSealedShares, LpnReject> {
        let product_idx = self.pending.len();
        let old_root = self.root;
        let tok = self.record(layer, key, msgs, partials, y, t_tok)?;
        let [c0, c1, c2] = corr;
        let shares = (|| Ok([c0.unmask(&tok)?, c1.unmask(&tok)?, c2.unmask(&tok)?]))();
        let shares = shares.map_err(|e| {
            self.pending.pop();
            self.root = old_root;
            key.retire();
            e
        })?;
        Ok(EpochSealedShares { epoch_id: self.id, epoch_tag: self.epoch_tag, product_idx, shares })
    }

    /// Internal optimistic recording: chains product `layer` into the transcript and returns the unmasking token.
    /// Kept private so callers can only unmask into [`EpochSealedShares`] via [`Self::record_sealed`].
    fn record(
        &mut self,
        layer: u32,
        key: &'k LpnSettleKey,
        msgs: [&MaskedMsg; 3],
        partials: [&ProbePartial; 3],
        y: Vec<u32>,
        t_tok: usize,
    ) -> Result<SettledLpn, LpnReject> {
        let dy = digest_u32(b"epoch_pouw/y", &y);
        let (tok, res) = key.optimistic(partials, y, t_tok)?;
        let mut h = Ts::new(ds::NODE);
        h.absorb(b"epoch_pouw/product").absorb(&self.root).absorb_u32(layer).absorb(&tok.call);
        for (c, m) in msgs.iter().enumerate() {
            if (m.party, m.batch, m.call) != (c, tok.batches[c], tok.call) {
                key.retire();
                return Err(LpnReject::Call);
            }
            h.absorb(&digest_u32(b"epoch_pouw/msg", &m.data));
        }
        h.absorb(&dy);
        self.root = h.digest();
        self.pending.push((key, res));
        Ok(tok)
    }

    pub fn root(&self) -> Digest {
        self.root
    }

    /// The folded check under coefficients expanded from `fold_seed`, which the custodians draw after the last
    /// [`Self::record_sealed`] and never show the miner. On success the receipt; on failure (or early drop) every key is retired.
    pub fn finish(self, fold_seed: &Digest) -> Result<EpochReceipt, LpnReject> {
        self.finish_with_folds(fold_seed, FOLDS)
    }

    fn finish_with_folds(mut self, fold_seed: &Digest, folds: usize) -> Result<EpochReceipt, LpnReject> {
        if self.pending.is_empty() { return Err(LpnReject::Call); }
        let failed = (0..folds).any(|f| {
            let mut h = Ts::new(ds::FREIVALDS);
            h.absorb(b"epoch_pouw/fold").absorb(fold_seed).absorb(&self.root).absorb_u32(f as u32);
            let mut st = h.reader();
            let mut acc: u128 = 0;
            for (_, res) in &self.pending {
                for &e in res {
                    acc = (acc + st.next_below(P31) as u128 * e as u128) % P31 as u128;
                }
            }
            acc != 0
        });
        if failed {
            for (k, _) in &self.pending {
                k.retire();
            }
            return Err(LpnReject::Probe);
        }
        self.settled = true;
        let mut t = Ts::new(ds::TICKET);
        t.absorb(b"epoch_pouw/ticket").absorb(&self.root).absorb_u64(self.id);
        Ok(EpochReceipt { id: self.id, root: self.root, ticket: ticket_value(&t.digest()), products: self.pending.len(), epoch_tag: self.epoch_tag })
    }

    /// No fold at all: the weakened checker of the negative test. Not reachable outside tests.
    #[cfg(test)]
    fn finish_without_fold(self) -> EpochReceipt {
        self.finish_with_folds(&[0u8; 32], 0).expect("zero folds accept everything")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bonsai_ternary_pouw::IntWeight;
    use crate::lpn_mask::{miner_product, settle_calls, share_input, LpnCorrection, LpnCustodian, LpnParams, LpnPublic, LpnWeightHint};
    use crate::xof::SeedSource;
    use std::sync::Arc;

    #[test]
    fn empty_epoch_cannot_mint_a_ticket() {
        assert_eq!(Epoch::new(1, &[0; 32]).finish(&[0; 32]), Err(LpnReject::Call));
    }

    fn weight(k: usize, n: usize, seed: u64) -> Arc<IntWeight> {
        let groups = k / crate::bonsai_ternary_pouw::GROUP;
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * groups).map(|_| 0.8 + (next() % 400) as f32 / 1000.0).collect();
        Arc::new(IntWeight::from_ternary("w", &codes, &scales, n, k, 12))
    }

    struct Setup {
        pubm: LpnPublic,
        hints: Vec<LpnWeightHint>,
        keys: Vec<LpnSettleKey>,
        cust: Vec<LpnCustodian>,
    }

    fn setup(layers: usize) -> Setup {
        let (k, n) = (256, 256);
        let seeds = SeedSource::FixedForBenchmark(b"epoch-test");
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[9u8; 32]);
        let hints: Vec<LpnWeightHint> = (0..layers).map(|l| LpnWeightHint::precompute(&pubm, weight(k, n, 100 + l as u64)).unwrap()).collect();
        let keys = hints.iter().map(|h| LpnSettleKey::generate(h, &seeds)).collect();
        let cust = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        Setup { pubm, hints, keys, cust }
    }

    /// Runs `layers` products in one epoch, keeping intermediate shares strictly inside [`EpochSealedShares`] until
    /// [`Epoch::finish`] produces an [`EpochReceipt`]; `tamper` adds `1` to one entry of one product's `Y`.
    fn run<'k>(s: &'k Setup, t_tok: usize, tamper: Option<usize>) -> (Epoch<'k>, Vec<EpochSealedShares>) {
        let mut ep = Epoch::new(7, &[1u8; 32]);
        let x: Vec<i8> = (0..t_tok * 256).map(|i| ((i * 37) % 255) as i8).collect();
        let mut sealed = Vec::new();
        for (l, (hint, key)) in s.hints.iter().zip(&s.keys).enumerate() {
            let si = share_input(&x, &SeedSource::OsEntropy);
            let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                s.cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&s.pubm, hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
            let mut y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, hint.weight());
            if tamper == Some(l) {
                y[3] = (y[3] + 1) % P31 as u32;
            }
            let parts: Vec<ProbePartial> = msgs.iter().map(|m| key.partial(m).unwrap()).collect();
            let corr: [LpnCorrection; 3] = corr.try_into().ok().unwrap();
            let sh = ep.record_sealed(l as u32, key, [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], corr, y, t_tok).unwrap();
            // Inside MPC, custodians hold individual shares without reconstructing cleartext before finish.
            assert_eq!(sh.party_share(0).len(), t_tok * 256);
            sealed.push(sh);
        }
        (ep, sealed)
    }

    /// An honest epoch of four products settles, and its ticket is a function of the root and the epoch id.
    #[test]
    fn honest_epoch_settles_with_one_ticket() {
        let s = setup(4);
        let (ep, sealed) = run(&s, 2, None);
        let root = ep.root();
        let r = ep.finish(&[3u8; 32]).expect("honest epoch settles");
        assert_eq!((r.root, r.products), (root, 4));
        assert!(s.keys.iter().all(|k| !k.is_retired()), "honest epoch leaves keys active");
        let released = r.release(sealed.last().unwrap()).expect("receipt releases sealed shares");
        assert_eq!(released.len(), 2 * 256);
        let mut t = Ts::new(ds::TICKET);
        t.absorb(b"epoch_pouw/ticket").absorb(&root).absorb_u64(7);
        assert_eq!(r.ticket, ticket_value(&t.digest()));
    }

    /// The miner adds 1 to one entry of the third product's `Y`. The fold rejects the epoch and retires every key; with
    /// the fold removed the epoch settles and the released output differs from the honest run.
    #[test]
    fn wrong_product_in_an_epoch_is_refused_by_the_folded_check() {
        let s = setup(4);
        let (ep, sealed_bad) = run(&s, 2, Some(2));
        assert!(ep.finish(&[3u8; 32]).is_err());
        assert!(s.keys.iter().all(|k| k.is_retired()), "every key the failed epoch used is retired");
        let s2 = setup(4);
        let (ep2, sealed2) = run(&s2, 2, Some(2));
        let r2 = ep2.finish_without_fold();
        let out2 = r2.release(&sealed2[2]).unwrap();
        let s3 = setup(4);
        let (ep3, sealed3) = run(&s3, 2, None);
        let r3 = ep3.finish(&[3u8; 32]).unwrap();
        let honest = r3.release(&sealed3[2]).unwrap();
        assert_ne!(out2, honest, "the tampered product changed the output");
        // Another epoch's valid receipt (even with the same id = 7) cannot release `sealed_bad`:
        assert_eq!(r3.release(&sealed_bad[2]).err(), Some(LpnReject::Call));
    }

    /// Two epochs that differ in one product have different roots and tickets.
    #[test]
    fn root_and_ticket_depend_on_every_product() {
        let s = setup(3);
        let (a, _) = run(&s, 1, None);
        let (b, _) = run(&s, 1, None);
        // Fresh masks per run: the messages differ, so the roots differ even for the same input.
        assert_ne!(a.root(), b.root());
        let (ra, rb) = (a.finish(&[1u8; 32]).unwrap(), b.finish(&[1u8; 32]).unwrap());
        assert_ne!(ra.ticket, rb.ticket);
    }

    /// The epoch path never calls the per-product `settle` it replaces.
    #[test]
    fn epoch_path_makes_no_per_product_settle_call() {
        let before = settle_calls();
        let s = setup(3);
        let (ep, _) = run(&s, 1, None);
        ep.finish(&[2u8; 32]).unwrap();
        assert_eq!(settle_calls(), before);
    }

    /// #falsifier (b1): Dropping an unfinished `Epoch` mid-flight (e.g., on an intermediate range abort or early return)
    /// automatically retires every `LpnSettleKey` recorded in it via `Drop`, preventing a 1-bit abort oracle from
    /// reusing the keys.
    #[test]
    fn early_drop_retires_all_recorded_keys_tooth() {
        let s = setup(4);
        let t_tok = 1;
        let x: Vec<i8> = (0..t_tok * 256).map(|i| ((i * 19) % 255) as i8).collect();
        {
            let mut ep = Epoch::new(42, &[2u8; 32]);
            for l in 0..2 {
                let si = share_input(&x, &SeedSource::OsEntropy);
                let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                    s.cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&s.pubm, &s.hints[l], t_tok).unwrap().mask(&si.call, xc)).unzip();
                let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, s.hints[l].weight());
                let parts: Vec<ProbePartial> = msgs.iter().map(|m| s.keys[l].partial(m).unwrap()).collect();
                let corr: [LpnCorrection; 3] = corr.try_into().ok().unwrap();
                let _sealed = ep.record_sealed(l as u32, &s.keys[l], [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], corr, y, t_tok).unwrap();
            }
            // Drop `ep` without calling `finish` (simulating a mid-epoch abort).
            assert!(!s.keys[0].is_retired() && !s.keys[1].is_retired());
        }
        assert!(s.keys[0].is_retired(), "key 0 must be retired on early Epoch drop");
        assert!(s.keys[1].is_retired(), "key 1 must be retired on early Epoch drop");
        assert!(!s.keys[2].is_retired() && !s.keys[3].is_retired(), "unrecorded keys remain untouched");
        // Attempt to reuse retired key 0 fails immediately with `LpnReject::Retired`:
        let si = share_input(&x, &SeedSource::OsEntropy);
        let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
            s.cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&s.pubm, &s.hints[0], t_tok).unwrap().mask(&si.call, xc)).unzip();
        let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, s.hints[0].weight());
        let parts: Vec<ProbePartial> = msgs.iter().map(|m| s.keys[0].partial(m).unwrap()).collect();
        let corr: [LpnCorrection; 3] = corr.try_into().ok().unwrap();
        let mut ep2 = Epoch::new(43, &[2u8; 32]);
        assert_eq!(
            ep2.record_sealed(0, &s.keys[0], [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], corr, y, t_tok).err(),
            Some(LpnReject::Retired)
        );
    }

    /// #falsifier (b2): `EpochSealedShares` keeps outputs strictly secret-shared inside MPC before `Epoch::finish`;
    /// a valid `EpochReceipt` from a different epoch (even with identical `id`) is rejected by `release`.
    #[test]
    fn sealed_shares_require_matching_finished_receipt_tooth() {
        let s = setup(2);
        let (ep_a, sealed_a) = run(&s, 1, None);
        let (ep_b, sealed_b) = run(&s, 1, None);
        // Before `finish`, individual party shares do not reveal the product:
        let ra = ep_a.finish(&[5u8; 32]).unwrap();
        let rb = ep_b.finish(&[6u8; 32]).unwrap();
        assert_eq!(ra.id, rb.id);
        assert!(ra.release(&sealed_a[0]).is_ok());
        assert_eq!(ra.release(&sealed_b[0]).err(), Some(LpnReject::Call));
        assert_eq!(rb.release(&sealed_a[0]).err(), Some(LpnReject::Call));
        // Confirm individual party share differs from reconstructed product:
        let clear = ra.release(&sealed_a[0]).unwrap();
        let p0_matches = sealed_a[0].party_share(0).iter().zip(&clear).filter(|(&a, &b)| a as i64 == b).count();
        assert!(p0_matches <= 2, "single party share leaked {p0_matches} entries");
    }

    /// #falsifier (a-epoch): Miner + 1 corrupt custodian forge `Y` of layer 1 in the nullspace of all `2 * LPN_PROBES`
    /// probes known to `corrupt`. The honest pair's residuals remain nonzero, so `Epoch::finish` rejects and retires
    /// every key, while `finish_without_fold` accepts the forged output.
    #[test]
    fn miner_plus_corrupt_custodian_cannot_forge_epoch_tooth() {
        let inv31 = |a: u64| -> u64 {
            let (mut r, mut b, mut e) = (1u64, a, P31 - 2);
            while e > 0 {
                if e & 1 == 1 { r = (r * b) % P31; }
                b = (b * b) % P31;
                e >>= 1;
            }
            r
        };
        let sub31 = |a: u64, b: u64| if a >= b { a - b } else { a + P31 - b };
        let null_vec = |probes: &[&[u32]], n: usize| -> Vec<u64> {
            let m = probes.len();
            let mut g: Vec<Vec<u64>> = (0..m).map(|r| (0..m).map(|c| probes[r][c] as u64).chain([sub31(0, probes[r][m] as u64)]).collect()).collect();
            for col in 0..m {
                let piv = (col..m).find(|&r| g[r][col] != 0).unwrap();
                g.swap(col, piv);
                let inv = inv31(g[col][col]);
                for v in &mut g[col] { *v = (*v * inv) % P31; }
                for r in 0..m {
                    if r != col && g[r][col] != 0 {
                        let f = g[r][col];
                        for c in col..=m { g[r][c] = sub31(g[r][c], (f * g[col][c]) % P31); }
                    }
                }
            }
            let mut dy = vec![0u64; n];
            for i in 0..m { dy[i] = g[i][m]; }
            dy[m] = 1;
            dy
        };
        for corrupt in 0..3 {
            let s = setup(2);
            let mut ep = Epoch::new(90 + corrupt as u64, &[4u8; 32]);
            let x: Vec<i8> = (0..256).map(|i| ((i * 23) % 255) as i8).collect();
            for l in 0..2 {
                let si = share_input(&x, &SeedSource::OsEntropy);
                let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                    s.cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&s.pubm, &s.hints[l], 1).unwrap().mask(&si.call, xc)).unzip();
                let mut y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], 1, s.hints[l].weight());
                if l == 1 {
                    let known = s.keys[l].corrupt_party_known_probes(corrupt);
                    let dy = null_vec(&known, 256);
                    for j in 0..256 {
                        y[j] = ((y[j] as u64 + dy[j]) % P31) as u32;
                    }
                }
                let parts: Vec<ProbePartial> = msgs.iter().map(|m| s.keys[l].partial(m).unwrap()).collect();
                let corr: [LpnCorrection; 3] = corr.try_into().ok().unwrap();
                ep.record_sealed(l as u32, &s.keys[l], [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], corr, y, 1).unwrap();
            }
            assert!(ep.finish(&[7u8; 32]).is_err(), "corrupt={corrupt}: epoch fold must reject nullspace forgery");
            assert!(s.keys.iter().all(|k| k.is_retired()));
        }
    }
}
