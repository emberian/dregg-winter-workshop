// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One custodian's state machine. The transport is the caller's: every method consumes or produces plain
//! messages, so the same code runs in one process (tests) and across OS processes (`fhe_active_3proc`).
//!
//! There is no key-generation round: custodian `p`'s key share is `T_{p,next} + T_{p,prev}`, expanded from the
//! pair seeds, and each co-holder expands its component itself ([`crate::coheld`]).

use crate::coheld::{self, next, prev, BatchCtx, BodyShare, DecCtx, Fingerprint, FpKey, HeldKey, PartialDec};
use crate::decrypt::{self, masked_flood, ActivePlan, Product, Release, RhoComponent, SampleBudget};
use crate::gate::{Checked, Policy, Reject};
use crate::zq::Q5;
use dark_pouw::bonsai_ternary_pouw::{expand_a5, settle_q5_lift, IntWeight, Mlwe5Ct};
use dark_pouw::proof_freivalds::weight_digest_i8;
use dark_pouw::xof::{ds, Digest, Ts};

/// The public `seed_a` of every batch under one key.
pub fn seed_a_of(key_id: &Digest) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"fhe-active/seed_a").absorb(key_id);
    h.digest()
}

/// A custodian's view of one of the other two owners.
struct Peer {
    held: HeldKey,
    fp_key: Option<FpKey>,
    fp: Option<Fingerprint>,
    /// The message component of this owner that this custodian co-holds (only as `next(owner)`).
    x_comp: Option<Vec<u64>>,
    body: Option<Checked<BodyShare>>,
    partial: Option<Checked<PartialDec>>,
}

struct Loaded {
    w: IntWeight,
    w_digest: Digest,
    plan: ActivePlan,
    hint: Vec<i32>,
}

pub struct Custodian {
    pub me: usize,
    policy: Policy,
    k: usize,
    /// `seeds[c]` is the pair seed with custodian `c` (`seeds[me]` is unused).
    seeds: [Digest; 3],
    key_id: Digest,
    s: Vec<i8>,
    peers: [Option<Peer>; 3],
    retired: std::cell::Cell<bool>,
    budget: SampleBudget,
    loaded: Option<Loaded>,
    batch: Option<BatchCtx>,
    x_own: Vec<u64>,
    own_body: Option<BodyShare>,
    ct: Option<Mlwe5Ct>,
    product: Option<Product>,
    own_partial: Option<PartialDec>,
}

/// The message components a client hands one custodian.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientInput {
    /// This custodian's own message share.
    pub own: Vec<u64>,
    /// `prev(me)`'s message share, which this custodian co-holds.
    pub held: Vec<u64>,
}

impl ClientInput {
    pub fn for_custodian(split: &[Vec<u64>; 3], c: usize) -> Self {
        Self { own: split[c].clone(), held: split[prev(c)].clone() }
    }
}

// Every failed protocol operation is terminal for this key, including retries
// of the current batch. Keep this rule at the public protocol entry points.
macro_rules! checked_round {
    ($party:ident, $body:block) => {{
        if $party.retired.get() { return Err(Reject::Retired); }
        let result = (|| $body)();
        if result.is_err() { $party.retired.set(true); }
        result
    }};
}

impl Custodian {
    pub fn new(me: usize, k: usize, seeds: [Digest; 3], key_id: Digest, policy: Policy) -> Self {
        #[cfg(not(feature = "fault-injection"))]
        assert!(policy.is_strict(), "diagnostic policies require fault-injection");
        let s = coheld::key_share(&coheld::key_component(&seeds[next(me)], me, &key_id, k), &coheld::key_component(&seeds[prev(me)], me, &key_id, k));
        let peer = |owner: usize| {
            Some(Peer { held: HeldKey::derive(&seeds[owner], owner, me, &key_id, k), fp_key: None, fp: None, x_comp: None, body: None, partial: None })
        };
        let mut peers: [Option<Peer>; 3] = [None, None, None];
        peers[next(me)] = peer(next(me));
        peers[prev(me)] = peer(prev(me));
        Self {
            me,
            policy,
            k,
            seeds,
            key_id,
            s,
            peers,
            retired: std::cell::Cell::new(false),
            budget: SampleBudget::new(&[seeds[next(me)], seeds[prev(me)], key_id]),
            loaded: None,
            batch: None,
            x_own: Vec::new(),
            own_body: None,
            ct: None,
            product: None,
            own_partial: None,
        }
    }

    /// Deviation hook of the malicious-custodian suite: one key coordinate off by one, used from here on in the
    /// body shares and the hint alike. Call before [`Custodian::load_weight`].
    #[cfg(feature = "fault-injection")]
    pub fn deviate_key(&mut self) {
        self.s[0] += if self.s[0] < 2 { 1 } else { -1 };
    }

    fn peer(&self, owner: usize) -> Result<&Peer, Reject> {
        self.peers.get(owner).and_then(Option::as_ref).ok_or(Reject::Shape)
    }

    fn peer_mut(&mut self, owner: usize) -> Result<&mut Peer, Reject> {
        self.peers.get_mut(owner).and_then(Option::as_mut).ok_or(Reject::Shape)
    }

    fn loaded(&self) -> Result<&Loaded, Reject> {
        self.loaded.as_ref().ok_or(Reject::Shape)
    }

    /// Offline work for one weight: the decryption plan, this custodian's hint and its two fingerprints. Returns
    /// the fingerprint bytes.
    pub fn load_weight(&mut self, w: IntWeight, entries: usize, flood_bound: u64) -> Result<usize, Reject> {
        checked_round!(self, {
            if w.k != self.k {
                return Err(Reject::Shape);
            }
            let plan = ActivePlan::for_weight(&w, entries, flood_bound).ok_or(Reject::Shape)?;
            let w_digest = weight_digest_i8(&w.w, w.k, w.n);
            let mut fp_bytes = 0;
            let key_id = self.key_id;
            for owner in [next(self.me), prev(self.me)] {
                let other = 3 - owner - self.me;
                let key = FpKey::derive(&self.seeds[other], owner, &key_id, &w_digest, w.k, w.n);
                let peer = self.peer_mut(owner)?;
                let fp = Fingerprint::build(&peer.held, &key, &w);
                fp_bytes += fp.bytes();
                peer.fp = Some(fp);
                peer.fp_key = Some(key);
            }
            self.loaded = Some(Loaded { hint: coheld::hint(&self.s, &w), w, w_digest, plan });
            Ok(fp_bytes)
        })
    }

    pub fn plan(&self) -> Result<ActivePlan, Reject> {
        checked_round!(self, { Ok(self.loaded()?.plan) })
    }

    // ----- one batch --------------------------------------------------------------------------------------

    pub fn begin_batch(&mut self, batch: u64, t: usize, input: ClientInput) -> Result<BatchCtx, Reject> {
        checked_round!(self, {
            if self.batch.is_some_and(|last| batch <= last.batch) { return Err(Reject::Stale); }
            if [&input.own, &input.held].iter().any(|v| t.checked_mul(self.k) != Some(v.len()) || v.iter().any(|&x| x >= Q5)) {
                return Err(Reject::Shape);
            }
            self.budget.reserve_batch(batch, t)?;
            let ctx = BatchCtx { key_id: self.key_id, seed_a: seed_a_of(&self.key_id), batch, t };
            self.batch = Some(ctx);
            self.x_own = input.own;
            for c in [next(self.me), prev(self.me)] {
                let p = self.peer_mut(c)?;
                p.body = None;
                p.partial = None;
                p.x_comp = None;
            }
            self.peer_mut(prev(self.me))?.x_comp = Some(input.held);
            (self.own_body, self.ct, self.product, self.own_partial) = (None, None, None, None);
            Ok(ctx)
        })
    }

    fn a_of(ctx: &BatchCtx) -> Vec<u64> {
        expand_a5(&ctx.seed_a, ctx.batch, ctx.t)
    }

    pub fn body(&mut self) -> Result<BodyShare, Reject> {
        checked_round!(self, {
            let ctx = self.batch.ok_or(Reject::Shape)?;
            let delta = self.loaded()?.plan.jr.delta();
            let e = [next(self.me), prev(self.me)].map(|c| coheld::noise_component(&self.seeds[c], &ctx, self.me, self.k));
            let pi = [coheld::body_mask(&self.seeds[prev(self.me)], &ctx, self.me, self.k), coheld::body_mask(&self.seeds[next(self.me)], &ctx, next(self.me), self.k)];
            let msg = coheld::body_share(self.me, &ctx, &Self::a_of(&ctx), &self.s, self.k, delta, &self.x_own, [&e[0], &e[1]], [&pi[0], &pi[1]]);
            self.own_body = Some(msg.clone());
            Ok(msg)
        })
    }

    /// Deviation hook of the malicious-custodian suite: from here on this custodian treats `msg` as the body
    /// share it published, so that its own ciphertext matches what its peers assemble.
    #[cfg(feature = "fault-injection")]
    pub fn deviate_own_body(&mut self, msg: BodyShare) {
        self.own_body = Some(msg);
    }

    /// The batch a verifier computes its halves for: the current one, or the claimed one under a verifier
    /// that does not check freshness.
    fn half_batch(&self, claimed: &BatchCtx) -> Result<BatchCtx, Reject> {
        let current = self.batch.ok_or(Reject::Shape)?;
        Ok(if self.policy.freshness { current } else { *claimed })
    }

    pub fn body_half(&self, msg: &BodyShare) -> Result<Vec<u64>, Reject> {
        checked_round!(self, {
            let ctx = self.half_batch(&msg.ctx)?;
            let peer = self.peer(msg.owner)?;
            let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
            let e = coheld::noise_component(&self.seeds[msg.owner], &ctx, msg.owner, self.k);
            let mask_c = coheld::body_mask_part(&self.seeds[msg.owner], &ctx, msg.owner, self.me, self.k);
            Ok(coheld::body_half(fp, key, &Self::a_of(&ctx), ctx.t, self.loaded()?.plan.jr.delta(), peer.x_comp.as_deref(), &e, &mask_c))
        })
    }

    pub fn admit_body(&mut self, msg: BodyShare, my_half: &[u64], peer_half: &[u64]) -> Result<(), Reject> {
        checked_round!(self, {
            let current = self.batch.ok_or(Reject::Shape)?;
            let half_ctx = self.half_batch(&msg.ctx)?;
            let policy = self.policy;
            let peer = self.peer_mut(msg.owner)?;
            let key = peer.fp_key.as_ref().ok_or(Reject::Shape)?;
            peer.body = Some(coheld::verify_body(&policy, &current, &half_ctx, msg, key, my_half, peer_half)?);
            Ok(())
        })
    }

    /// The ciphertext, available once both peers' body shares are admitted.
    pub fn ciphertext(&mut self) -> Result<&Mlwe5Ct, Reject> {
        if self.retired.get() { return Err(Reject::Retired); }
        let ct = self.assemble().inspect_err(|_| self.retired.set(true))?;
        Ok(self.ct.insert(ct))
    }

    fn assemble(&self) -> Result<Mlwe5Ct, Reject> {
        let own = self.own_body.as_ref().ok_or(Reject::Shape)?;
        let get = |c: usize| self.peers[c].as_ref().and_then(|p| p.body.as_ref()).ok_or(Reject::Shape);
        decrypt::assemble_ciphertext(&self.policy, self.k, own, [get(next(self.me))?, get(prev(self.me))?])
    }

    pub fn dec_ctx(&self) -> Result<DecCtx, Reject> {
        checked_round!(self, {
            let ct = self.ct.as_ref().ok_or(Reject::Shape)?;
            Ok(DecCtx { batch: self.batch.ok_or(Reject::Shape)?, ct_digest: decrypt::ciphertext_digest(ct), w_digest: self.loaded()?.w_digest })
        })
    }

    /// Public settlement of the miner's product for the assembled ciphertext.
    pub fn settle(&mut self, y5: &[i64], z: &[i32], context: &Digest) -> Result<(), Reject> {
        checked_round!(self, {
            let ct = self.ct.as_ref().ok_or(Reject::Shape)?;
            let product = if self.policy.settle {
                Product::settled(settle_q5_lift(&ct.centered(), &self.loaded()?.w, y5, z, ct.t_tok, context).ok_or(Reject::Settlement)?)
            } else {
                #[cfg(feature = "fault-injection")]
                { Product::unsettled(y5.to_vec()) }
                #[cfg(not(feature = "fault-injection"))]
                return Err(Reject::Settlement);
            };
            self.product = Some(product);
            Ok(())
        })
    }

    fn mask_parts(&self, ctx: &DecCtx, owner: usize, with: usize) -> Result<(Vec<u64>, Vec<u64>), Reject> {
        let l = self.loaded()?;
        let seed = &self.seeds[if owner == self.me { with } else { owner }];
        let rho = coheld::mask_component(seed, ctx, owner, l.w.n);
        let phi = decrypt::flood_component(seed, ctx, owner, l.w.n, l.plan.flood_bound);
        let m = masked_flood(&rho, &phi);
        Ok((rho, m))
    }

    /// This custodian's partial decryption. Requires the miner's product: nothing is decrypted before it.
    pub fn partial(&mut self) -> Result<PartialDec, Reject> {
        checked_round!(self, {
            if self.product.is_none() {
                return Err(Reject::Settlement);
            }
            let ctx = self.dec_ctx()?;
            let l = self.loaded()?;
            let m0 = self.mask_parts(&ctx, self.me, next(self.me))?.1;
            let m1 = self.mask_parts(&ctx, self.me, prev(self.me))?.1;
            let msg = coheld::partial_dec(self.me, &ctx, &Self::a_of(&ctx.batch), &l.hint, l.w.n, [&m0, &m1]);
            self.own_partial = Some(msg.clone());
            Ok(msg)
        })
    }

    fn half_dec_ctx(&self, claimed: &DecCtx) -> Result<DecCtx, Reject> {
        Ok(if self.policy.freshness { self.dec_ctx()? } else { *claimed })
    }

    pub fn dec_half(&self, msg: &PartialDec) -> Result<Vec<u64>, Reject> {
        checked_round!(self, {
            let ctx = self.half_dec_ctx(&msg.ctx)?;
            let peer = self.peer(msg.owner)?;
            let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
            let m = self.mask_parts(&ctx, msg.owner, msg.owner)?.1;
            Ok(coheld::dec_half(fp, key, &Self::a_of(&ctx.batch), ctx.batch.t, &m))
        })
    }

    pub fn admit_partial(&mut self, msg: PartialDec, my_half: &[u64], peer_half: &[u64]) -> Result<(), Reject> {
        checked_round!(self, {
            let current = self.dec_ctx()?;
            let half_ctx = self.half_dec_ctx(&msg.ctx)?;
            let policy = self.policy;
            let peer = self.peer_mut(msg.owner)?;
            let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
            peer.partial = Some(coheld::verify_partial(&policy, &current, &half_ctx, msg, fp, key, my_half, peer_half)?);
            Ok(())
        })
    }

    /// The release to the client, available once both peers' partial decryptions are admitted.
    pub fn release(&self) -> Result<Release, Reject> {
        checked_round!(self, {
            let ctx = self.dec_ctx()?;
            let l = self.loaded()?;
            let (me, nx, pv) = (self.me, next(self.me), prev(self.me));
            let own = self.own_partial.as_ref().ok_or(Reject::Shape)?;
            let product = self.product.as_ref().ok_or(Reject::Settlement)?;
            let get = |c: usize| self.peers[c].as_ref().and_then(|p| p.partial.as_ref()).ok_or(Reject::Shape);
            let rho = [(me, nx, nx), (me, pv, pv), (nx, me, nx), (pv, me, pv)]
                .into_iter()
                .map(|(owner, holder, with)| Ok(RhoComponent { owner, holder, rho: self.mask_parts(&ctx, owner, with)?.0 }))
                .collect::<Result<Vec<_>, Reject>>()?;
            decrypt::release(&self.policy, me, &ctx, &l.plan, l.w.n, product, own, [get(nx)?, get(pv)?], rho)
        })
    }

    /// The key share this custodian encrypts under (for tests).
    pub fn key_share(&self) -> &[i8] {
        &self.s
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn restarted_custodian_rejects_previously_reserved_batches() {
        let id = dark_pouw::xof::from_os_rng();
        let open = || Custodian::new(0, 1, [[0; 32], [1; 32], [2; 32]], id, Policy::STRICT);
        let input = || ClientInput { own: vec![0], held: vec![0] };
        open().begin_batch(9, 1, input()).unwrap();
        assert!(matches!(open().begin_batch(9, 1, input()), Err(Reject::Stale)));
        open().begin_batch(10, 1, input()).unwrap();
    }

    #[test]
    fn co_holders_derive_exactly_the_components_of_the_owners_key_share() {
        let pair = |a: usize, b: usize| [(10 * a.min(b) + a.max(b)) as u8; 32];
        let cs: Vec<Custodian> = (0..3).map(|me| Custodian::new(me, 4, std::array::from_fn(|c| pair(me, c)), [7u8; 32], Policy::STRICT)).collect();
        for owner in 0..3 {
            let sum: Vec<i8> = (0..cs[owner].s.len())
                .map(|i| cs[next(owner)].peers[owner].as_ref().unwrap().held.s[i] + cs[prev(owner)].peers[owner].as_ref().unwrap().held.s[i])
                .collect();
            assert_eq!(sum, cs[owner].s);
        }
    }
}
