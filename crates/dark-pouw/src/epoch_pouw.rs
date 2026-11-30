// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Per-token (epoch) settlement of `lpn_mask` products, with one transcript root and one PoUW ticket.
//!
//! The hook calls the miner once per matmul, about 120 times per token, and today it settles and mines each call
//! (`bonsai_ternary_pouw::mine_and_settle5_on`). An epoch replaces that:
//!
//! 1. **Optimistic products.** For product `l` the miner returns `Y_l = X'_l W_l`. The custodians take the
//!    unmasking token at once ([`Epoch::record`]), so the client can run the next layer. They append
//!    `(layer, call, batches, digest of each custodian's message, digest of Y_l)` to a hash chain and keep the
//!    product's probe residuals `Y_l r - sum_c partial_c`, which are all zero for an honest product.
//! 2. **One folded check.** At the end of the token ([`Epoch::finish`]) the custodians draw [`FOLDS`] independent
//!    coefficient vectors `rho_f` that the miner never sees, after every `Y_l` is fixed, and accept iff
//!    `sum_i rho_{f,i} e_i = 0` for every `f`, over every residual of every product. A wrong product leaves a non-zero
//!    residual except with probability `<= p^-4` (`lpn_settlement_sound`, per product). Given a non-zero residual,
//!    all four folds vanish for at most a `p^-4` fraction of the coefficients (`epoch_fold_sound`). One fold would be
//!    `1/p = 2^-31`, which is why there are four. On failure every key the epoch used is retired, and nothing is
//!    released.
//! 3. **One ticket.** The ticket is `TurboSHAKE256(root, epoch)` read as an integer. The miner cannot change the root
//!    without changing a product that the fold then rejects, and the epoch has no nonce, so it cannot grind: one
//!    epoch of verified products buys exactly one draw.
//!
//! Who learns what is `lpn_mask`'s, plus the root and ticket, which are public. The client receives each `Z_l`
//! before the fold, as the hook needs: a wrong `Y_l` only changes the client's own later activations, which reach the
//! miner masked, and the fold rejects the epoch whatever the data, so an abort carries no information about `X`.
//!
//! Not covered: the PoUW economics (which epochs earn tickets: custodian-signed epochs only, so that a miner cannot
//! mine its own inputs), the chain format, and public verifiability. The fold is a designated-verifier check by the
//! custodians, unlike `settle_q5_lift`.

use crate::lpn_mask::{LpnReject, LpnSettleKey, MaskedMsg, ProbePartial, SettledLpn, P31};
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

/// One token's worth of optimistic products.
pub struct Epoch<'k> {
    pub id: u64,
    root: Digest,
    pending: Vec<(&'k LpnSettleKey, Vec<u64>)>,
}

/// A settled epoch: its root, its ticket and how many products it covered.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EpochReceipt {
    pub root: Digest,
    pub ticket: u64,
    pub products: usize,
}

impl<'k> Epoch<'k> {
    /// Opens epoch `id` bound to `context` (the model's weight registry root and the client's session).
    pub fn new(id: u64, context: &Digest) -> Self {
        let mut h = Ts::new(ds::NODE);
        h.absorb(b"epoch_pouw/start").absorb_u64(id).absorb(context);
        Self { id, root: h.digest(), pending: Vec::new() }
    }

    /// Records product `layer`: chains it into the transcript and returns the unmasking token. The residuals are
    /// kept for [`Self::finish`]; nothing derived from this token may leave the custodians before then.
    pub fn record(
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
            assert_eq!((m.party, m.batch, m.call), (c, tok.batches[c], tok.call), "message is not the one these partials came from");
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
    /// [`Self::record`] and never show the miner. On success the receipt; on failure every key used is retired.
    pub fn finish(self, fold_seed: &Digest) -> Result<EpochReceipt, LpnReject> {
        self.finish_with_folds(fold_seed, FOLDS)
    }

    fn finish_with_folds(self, fold_seed: &Digest, folds: usize) -> Result<EpochReceipt, LpnReject> {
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
            return Err(LpnReject::Probe { row: 0, probe: 0 });
        }
        let mut t = Ts::new(ds::TICKET);
        t.absorb(b"epoch_pouw/ticket").absorb(&self.root).absorb_u64(self.id);
        Ok(EpochReceipt { root: self.root, ticket: ticket_value(&t.digest()), products: self.pending.len() })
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
    use crate::lpn_mask::{miner_product, reconstruct, settle_calls, share_input, LpnCorrection, LpnCustodian, LpnParams, LpnPublic, LpnWeightHint};
    use crate::xof::SeedSource;
    use std::sync::Arc;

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

    /// Runs `layers` products in one epoch (the output of layer `l`, clamped to `i8`, is the input of layer `l + 1`);
    /// `tamper` adds 1 to one entry of one product's `Y`. Returns the epoch (unfinished) and the last output.
    fn run<'k>(s: &'k Setup, t_tok: usize, tamper: Option<usize>) -> (Epoch<'k>, Vec<i64>) {
        let mut ep = Epoch::new(7, &[1u8; 32]);
        let mut x: Vec<i8> = (0..t_tok * 256).map(|i| ((i * 37) % 255) as i8).collect();
        let mut out = Vec::new();
        for (l, (hint, key)) in s.hints.iter().zip(&s.keys).enumerate() {
            let si = share_input(&x, &SeedSource::OsEntropy);
            let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                s.cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&s.pubm, hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
            let mut y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, hint.weight());
            if tamper == Some(l) {
                y[3] = (y[3] + 1) % P31 as u32;
            }
            let parts: Vec<ProbePartial> = msgs.iter().map(|m| key.partial(m).unwrap()).collect();
            let tok = ep.record(l as u32, key, [&msgs[0], &msgs[1], &msgs[2]], [&parts[0], &parts[1], &parts[2]], y, t_tok).unwrap();
            let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&tok).unwrap()).collect();
            out = reconstruct([&shares[0], &shares[1], &shares[2]]);
            x = out.iter().map(|&v| (v >> 8).clamp(-128, 127) as i8).collect();
        }
        (ep, out)
    }

    /// An honest epoch of four products settles, and its ticket is a function of the root and the epoch id.
    #[test]
    fn honest_epoch_settles_with_one_ticket() {
        let s = setup(4);
        let (ep, _) = run(&s, 2, None);
        let root = ep.root();
        let r = ep.finish(&[3u8; 32]).expect("honest epoch settles");
        assert_eq!((r.root, r.products), (root, 4));
        let mut t = Ts::new(ds::TICKET);
        t.absorb(b"epoch_pouw/ticket").absorb(&root).absorb_u64(7);
        assert_eq!(r.ticket, ticket_value(&t.digest()));
    }

    /// The miner adds 1 to one entry of the third product's `Y`. The fold rejects the epoch and retires every key; with
    /// the fold removed the epoch settles and the client's output differs from the honest run.
    #[test]
    fn wrong_product_in_an_epoch_is_refused_by_the_folded_check() {
        let s = setup(4);
        let (ep, bad_out) = run(&s, 2, Some(2));
        assert!(ep.finish(&[3u8; 32]).is_err());
        assert!(s.keys.iter().all(|k| k.is_retired()), "every key the failed epoch used is retired");
        let s2 = setup(4);
        let (ep2, out2) = run(&s2, 2, Some(2));
        let _ = ep2.finish_without_fold();
        let s3 = setup(4);
        let (ep3, honest) = run(&s3, 2, None);
        ep3.finish(&[3u8; 32]).unwrap();
        assert_eq!(bad_out, out2);
        assert_ne!(out2, honest, "the tampered product changed the client's output");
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
}
