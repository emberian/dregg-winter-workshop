// SPDX-License-Identifier: Apache-2.0 OR MIT
//! One custodian's state machine. The transport is the caller's: every method consumes or produces plain
//! messages, so the same code runs in one process (tests) and across OS processes (`fhe_active_3proc`).

use crate::coheld::{self, next, prev, BatchCtx, BodyShare, DecCtx, Fingerprint, FpKey, HeldKey, PartialDec};
use crate::decrypt::{self, ActivePlan, Release, RhoComponent, SampleBudget};
use crate::gate::{Checked, Policy, Reject};
use crate::wf::{self, KeyCommitState, KeygenProof, PublishedKeyShare, WfParams, KEY_ROWS};
use crate::zq::{self, D_LWE5, Q5};
use dark_pouw::bonsai_ternary_pouw::{expand_a5, settle_q5_lift, IntWeight, Mlwe5Ct, Mlwe5Key};
use dark_pouw::proof_freivalds::{weight_digest_i8, Settled};
use dark_pouw::xof::{ds, Digest, Ts};
use dsig_lattice_pcs::commit::AkitaCommitment;

fn sub_seed(seed: &Digest, label: &[u8]) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"fhe-active/sub-seed").absorb(seed).absorb(label);
    h.digest()
}

/// `A_key` is drawn from the three commitment roots and the six component digests, all fixed before it.
pub fn a_key_seed(roots: &[AkitaCommitment; 3], component_digests: &[[Digest; 2]; 3]) -> Digest {
    let mut h = Ts::new(ds::SEED);
    h.absorb(b"fhe-active/a-key-seed");
    for r in roots {
        h.absorb(&r.to_wire_bytes());
    }
    for d in component_digests.iter().flatten() {
        h.absorb(d);
    }
    h.digest()
}

pub fn key_id(shares: [&PublishedKeyShare; 3]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"fhe-active/key-id");
    for ks in shares {
        h.absorb(&ks.s_root.to_wire_bytes()).absorb(&ks.ez_root.to_wire_bytes()).absorb(&zq::digest_u64(b"fhe-active/key-share", &[ks.owner as u64], &ks.p));
    }
    h.digest()
}

/// The public `seed_a` of every batch under one key.
pub fn seed_a_of(key_id: &Digest) -> Digest {
    sub_seed(key_id, b"seed_a")
}

/// A custodian's view of one of the other two owners.
struct Peer {
    held: HeldKey,
    s_root: Option<AkitaCommitment>,
    key_share: Option<PublishedKeyShare>,
    my_half: Option<Vec<u64>>,
    fp_key: Option<FpKey>,
    fp: Option<Fingerprint>,
    x_comp: Vec<u64>,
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
    pub policy: Policy,
    k: usize,
    /// `seeds[c]` is the pair seed with custodian `c`; `seeds[me]` is this custodian's own seed.
    seeds: [Digest; 3],
    s: Vec<i8>,
    e_key: Vec<i8>,
    commit: Option<KeyCommitState>,
    own_share: Option<PublishedKeyShare>,
    peers: [Option<Peer>; 3],
    key_id: Option<Digest>,
    budget: SampleBudget,
    loaded: Option<Loaded>,
    batch: Option<BatchCtx>,
    x_own: [Vec<u64>; 2],
    own_body: Option<BodyShare>,
    ct: Option<Mlwe5Ct>,
    settled: Option<Settled<Vec<i64>>>,
    own_partial: Option<PartialDec>,
}

/// The key-share component an owner sends to `prev(owner)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExplicitComponent {
    pub owner: usize,
    pub s: Vec<u64>,
    pub e: Vec<u64>,
}

/// The message components a client hands one custodian.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClientInput {
    /// For `next(me)` and `prev(me)`.
    pub own: [Vec<u64>; 2],
    /// The component of `next(me)`'s share and of `prev(me)`'s share that this custodian co-holds.
    pub held: [Vec<u64>; 2],
}

impl ClientInput {
    pub fn for_custodian(split: &[[Vec<u64>; 2]; 3], c: usize) -> Self {
        // `c` is `prev` of `next(c)` (component 1) and `next` of `prev(c)` (component 0).
        Self { own: split[c].clone(), held: [split[next(c)][1].clone(), split[prev(c)][0].clone()] }
    }
}

impl Custodian {
    pub fn new(me: usize, k: usize, seeds: [Digest; 3], policy: Policy) -> Self {
        let own = seeds[me];
        Self {
            me,
            policy,
            k,
            seeds,
            s: Mlwe5Key::keygen_share(k, me, &sub_seed(&own, b"key-share")),
            e_key: wf::sample_key_error(&sub_seed(&own, b"key-error"), me, k),
            commit: None,
            own_share: None,
            peers: [None, None, None],
            key_id: None,
            budget: SampleBudget::after_keygen(),
            loaded: None,
            batch: None,
            x_own: [Vec::new(), Vec::new()],
            own_body: None,
            ct: None,
            settled: None,
            own_partial: None,
        }
    }

    fn peer(&self, owner: usize) -> Result<&Peer, Reject> {
        self.peers[owner].as_ref().ok_or(Reject::Shape)
    }

    fn peer_mut(&mut self, owner: usize) -> Result<&mut Peer, Reject> {
        self.peers[owner].as_mut().ok_or(Reject::Shape)
    }

    fn loaded(&self) -> Result<&Loaded, Reject> {
        self.loaded.as_ref().ok_or(Reject::Shape)
    }

    // ----- key generation ---------------------------------------------------------------------------------

    /// Round 1: commit to the key share; the explicit component goes to `prev(me)` only.
    pub fn keygen_commit(&mut self, params: &WfParams) -> (AkitaCommitment, ExplicitComponent) {
        let st = wf::commit_key(params, self.me, &self.s, &sub_seed(&self.seeds[self.me], b"blind-s")).expect("ternary key share");
        let root = st.s_root();
        self.commit = Some(st);
        let seed = &self.seeds[next(self.me)];
        let comp = ExplicitComponent {
            owner: self.me,
            s: coheld::explicit_component(&self.s, &coheld::derived_key_component(seed, self.me, self.k)),
            e: coheld::explicit_component(&self.e_key, &coheld::derived_error_component(seed, self.me, self.k)),
        };
        (root, comp)
    }

    /// Round 1, receiving side: take the component of `owner`'s key share this custodian co-holds (derived
    /// if `me == next(owner)`, the explicit message if `me == prev(owner)`) and return its digest.
    pub fn hold_component(&mut self, owner: usize, explicit: Option<ExplicitComponent>) -> Result<Digest, Reject> {
        let held = if self.me == next(owner) {
            let seed = &self.seeds[owner];
            HeldKey {
                owner,
                holder: self.me,
                k: self.k,
                s: coheld::derived_key_component(seed, owner, self.k),
                e: coheld::derived_error_component(seed, owner, self.k),
            }
        } else {
            let c = explicit.filter(|c| c.owner == owner && self.me == prev(owner)).ok_or(Reject::Shape)?;
            HeldKey { owner, holder: self.me, k: self.k, s: c.s, e: c.e }
        };
        if !held.well_shaped() {
            return Err(Reject::Shape);
        }
        let digest = held.digest();
        self.peers[owner] =
            Some(Peer { held, s_root: None, key_share: None, my_half: None, fp_key: None, fp: None, x_comp: Vec::new(), body: None, partial: None });
        Ok(digest)
    }

    pub fn note_root(&mut self, owner: usize, root: AkitaCommitment) -> Result<(), Reject> {
        self.peer_mut(owner)?.s_root = Some(root);
        Ok(())
    }

    /// Round 2: the key share and its proof.
    pub fn keygen_publish(&mut self, params: &WfParams, a_key_seed: &Digest) -> (PublishedKeyShare, KeygenProof) {
        let st = self.commit.as_ref().expect("keygen_commit first");
        let (ks, pf) =
            wf::prove_key_share(params, st, &self.s, &self.e_key, a_key_seed, &sub_seed(&self.seeds[self.me], b"blind-ez")).expect("shapes");
        self.own_share = Some(ks.clone());
        (ks, pf)
    }

    /// A deviating round 2: publishes a key share whose error has `spike` added at entry `at`, while
    /// committing to the honest error. Used by the malicious-custodian suite.
    pub fn keygen_publish_malformed(&mut self, params: &WfParams, a_key_seed: &Digest, at: usize, spike: i64) -> (PublishedKeyShare, KeygenProof) {
        let st = self.commit.as_ref().expect("keygen_commit first");
        let a_key = wf::expand_key_a(a_key_seed);
        let e_res: Vec<u64> = self.e_key.iter().map(|&v| zq::from_i64(v as i64)).collect();
        let honest = zq::add_vec(&zq::matmul_small_right(&a_key, KEY_ROWS, D_LWE5, &self.s, self.k), &e_res);
        let mut p = honest;
        p[at] = zq::add(p[at], zq::from_i64(spike));
        let z = wf::quotients(&a_key, &self.s, &self.e_key, self.k, at, spike);
        let (ks, pf) = wf::prove_published(params, st, a_key_seed, &self.e_key, &z, p, &sub_seed(&self.seeds[self.me], b"blind-ez")).expect("shapes");
        self.own_share = Some(ks.clone());
        (ks, pf)
    }

    /// Round 3: check `owner`'s published key share and return the digest of this custodian's half of it.
    pub fn check_key_share(&mut self, params: &WfParams, a_key_seed: &Digest, ks: PublishedKeyShare, proof: &KeygenProof) -> Result<Digest, Reject> {
        let policy = self.policy;
        let owner = ks.owner;
        let peer = self.peer_mut(owner)?;
        if peer.s_root.as_ref() != Some(&ks.s_root) || ks.p.len() != KEY_ROWS * params.k || ks.p.iter().any(|&v| v >= Q5) {
            return Err(Reject::Shape);
        }
        if policy.wf {
            wf::verify_key_share(params, a_key_seed, &ks, proof).map_err(Reject::KeyShareProof)?;
        }
        let half = peer.held.key_share_half(&wf::expand_key_a(a_key_seed));
        let digest = coheld::half_digest(owner, &half);
        peer.my_half = Some(half);
        peer.key_share = Some(ks);
        Ok(digest)
    }

    /// Round 3, second half: compare with the other co-holder's digest.
    pub fn check_key_halves(&self, owner: usize, peer_half_digest: &Digest) -> Result<(), Reject> {
        let peer = self.peer(owner)?;
        let (Some(ks), Some(half)) = (&peer.key_share, &peer.my_half) else { return Err(Reject::Shape) };
        coheld::check_key_share_halves(&self.policy, owner, &ks.p, half, peer_half_digest)
    }

    pub fn finish_keygen(&mut self) -> Result<Digest, Reject> {
        let own = self.own_share.as_ref().ok_or(Reject::Shape)?;
        let get = |c: usize| if c == self.me { Some(own) } else { self.peers[c].as_ref().and_then(|p| p.key_share.as_ref()) };
        let (Some(a), Some(b), Some(c)) = (get(0), get(1), get(2)) else { return Err(Reject::Shape) };
        let id = key_id([a, b, c]);
        self.key_id = Some(id);
        Ok(id)
    }

    // ----- weight -----------------------------------------------------------------------------------------

    /// Offline work for one weight: the decryption plan, this custodian's hint and its two fingerprints.
    pub fn load_weight(&mut self, w: IntWeight, entries: usize, flood_bound: u64) -> Result<usize, Reject> {
        let key_id = self.key_id.ok_or(Reject::Shape)?;
        if w.k != self.k {
            return Err(Reject::Shape);
        }
        let plan = ActivePlan::for_weight(&w, entries, flood_bound).ok_or(Reject::Shape)?;
        let w_digest = weight_digest_i8(&w.w, w.k, w.n);
        let mut fp_bytes = 0;
        for owner in [next(self.me), prev(self.me)] {
            let other = 3 - owner - self.me;
            let key = FpKey::derive(&self.seeds[other], owner, &key_id, &w_digest, w.k, w.n);
            let peer = self.peer_mut(owner)?;
            let fp = Fingerprint::build(&peer.held, &key, &w);
            fp_bytes += fp.bytes();
            peer.fp = Some(fp);
            peer.fp_key = Some(key);
        }
        self.loaded = Some(Loaded { hint: decrypt::hint(&self.s, &w), w, w_digest, plan });
        Ok(fp_bytes)
    }

    pub fn plan(&self) -> Result<ActivePlan, Reject> {
        Ok(self.loaded()?.plan)
    }

    // ----- one batch --------------------------------------------------------------------------------------

    pub fn begin_batch(&mut self, batch: u64, t: usize, input: ClientInput) -> Result<BatchCtx, Reject> {
        let key_id = self.key_id.ok_or(Reject::Shape)?;
        if input.own.iter().chain(&input.held).any(|v| v.len() != t * self.k || v.iter().any(|&x| x >= Q5)) {
            return Err(Reject::Shape);
        }
        self.budget.charge(t)?;
        let ctx = BatchCtx { key_id, seed_a: seed_a_of(&key_id), batch, t };
        self.batch = Some(ctx);
        self.x_own = input.own;
        let [h_next, h_prev] = input.held;
        self.peer_mut(next(self.me))?.x_comp = h_next;
        self.peer_mut(prev(self.me))?.x_comp = h_prev;
        for c in [next(self.me), prev(self.me)] {
            let p = self.peer_mut(c)?;
            p.body = None;
            p.partial = None;
        }
        (self.own_body, self.ct, self.settled, self.own_partial) = (None, None, None, None);
        Ok(ctx)
    }

    fn a_of(ctx: &BatchCtx) -> Vec<u64> {
        expand_a5(&ctx.seed_a, ctx.batch, ctx.t)
    }

    pub fn body(&mut self) -> Result<BodyShare, Reject> {
        let ctx = self.batch.ok_or(Reject::Shape)?;
        let delta = self.loaded()?.plan.jr.delta();
        let e = [next(self.me), prev(self.me)].map(|c| coheld::noise_component(&self.seeds[c], &ctx, self.me, self.k));
        let msg = coheld::body_share(self.me, &ctx, &Self::a_of(&ctx), &self.s, self.k, delta, [&self.x_own[0], &self.x_own[1]], [&e[0], &e[1]]);
        self.own_body = Some(msg.clone());
        Ok(msg)
    }

    /// Deviation hook of the malicious-custodian suite: from here on this custodian treats `msg` as the body
    /// share it published, so that its own ciphertext matches what its peers assemble.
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
        let ctx = self.half_batch(&msg.ctx)?;
        let peer = self.peer(msg.owner)?;
        let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
        if peer.x_comp.len() != ctx.t * self.k {
            return Err(Reject::Stale);
        }
        let e = coheld::noise_component(&self.seeds[msg.owner], &ctx, msg.owner, self.k);
        Ok(coheld::body_half(fp, key, &Self::a_of(&ctx), ctx.t, self.loaded()?.plan.jr.delta(), &peer.x_comp, &e))
    }

    pub fn admit_body(&mut self, msg: BodyShare, my_half: &[u64], peer_half: &[u64]) -> Result<(), Reject> {
        let current = self.batch.ok_or(Reject::Shape)?;
        let half_ctx = self.half_batch(&msg.ctx)?;
        let policy = self.policy;
        let owner = msg.owner;
        let peer = self.peer_mut(owner)?;
        let key = peer.fp_key.as_ref().ok_or(Reject::Shape)?;
        peer.body = Some(coheld::verify_body(&policy, &current, &half_ctx, msg, key, my_half, peer_half)?);
        Ok(())
    }

    /// The ciphertext, available once both peers' body shares are admitted.
    pub fn ciphertext(&mut self) -> Result<&Mlwe5Ct, Reject> {
        let own = self.own_body.as_ref().ok_or(Reject::Shape)?;
        let get = |c: usize| self.peers[c].as_ref().and_then(|p| p.body.as_ref()).ok_or(Reject::Shape);
        let ct = decrypt::assemble_ciphertext(&self.policy, self.k, own, [get(next(self.me))?, get(prev(self.me))?])?;
        Ok(self.ct.insert(ct))
    }

    pub fn dec_ctx(&self) -> Result<DecCtx, Reject> {
        let ct = self.ct.as_ref().ok_or(Reject::Shape)?;
        Ok(DecCtx { batch: self.batch.ok_or(Reject::Shape)?, ct_digest: decrypt::ciphertext_digest(ct), w_digest: self.loaded()?.w_digest })
    }

    /// Public settlement of the miner's product for the assembled ciphertext.
    pub fn settle(&mut self, y5: &[i64], z: &[i32], context: &Digest) -> Result<(), Reject> {
        let ct = self.ct.as_ref().ok_or(Reject::Shape)?;
        let settled = settle_q5_lift(&ct.centered(), &self.loaded()?.w, y5, z, ct.t_tok, context).ok_or(Reject::Settlement)?;
        self.settled = Some(settled);
        Ok(())
    }

    fn mask_parts(&self, ctx: &DecCtx, owner: usize, with: usize) -> Result<(Vec<u64>, Vec<u64>), Reject> {
        let l = self.loaded()?;
        let rho = coheld::mask_component(&self.seeds[with], ctx, owner, l.w.n);
        let phi = coheld::flood_component(&self.seeds[with], ctx, owner, l.w.n, l.plan.flood_bound);
        let m = coheld::masked_flood(&rho, &phi);
        Ok((rho, m))
    }

    /// This custodian's partial decryption. Requires the settled product: nothing is decrypted before it.
    pub fn partial(&mut self) -> Result<PartialDec, Reject> {
        if self.settled.is_none() {
            return Err(Reject::Settlement);
        }
        let ctx = self.dec_ctx()?;
        let l = self.loaded()?;
        let m0 = self.mask_parts(&ctx, self.me, next(self.me))?.1;
        let m1 = self.mask_parts(&ctx, self.me, prev(self.me))?.1;
        let msg = coheld::partial_dec(self.me, &ctx, &Self::a_of(&ctx.batch), &l.hint, l.w.n, [&m0, &m1]);
        self.own_partial = Some(msg.clone());
        Ok(msg)
    }

    fn half_dec_ctx(&self, claimed: &DecCtx) -> Result<DecCtx, Reject> {
        Ok(if self.policy.freshness { self.dec_ctx()? } else { *claimed })
    }

    pub fn dec_half(&self, msg: &PartialDec) -> Result<Vec<u64>, Reject> {
        let ctx = self.half_dec_ctx(&msg.ctx)?;
        let peer = self.peer(msg.owner)?;
        let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
        let m = self.mask_parts(&ctx, msg.owner, msg.owner)?.1;
        Ok(coheld::dec_half(fp, key, &Self::a_of(&ctx.batch), ctx.batch.t, &m))
    }

    pub fn admit_partial(&mut self, msg: PartialDec, my_half: &[u64], peer_half: &[u64]) -> Result<(), Reject> {
        let current = self.dec_ctx()?;
        let half_ctx = self.half_dec_ctx(&msg.ctx)?;
        let policy = self.policy;
        let owner = msg.owner;
        let peer = self.peer_mut(owner)?;
        let (Some(fp), Some(key)) = (&peer.fp, &peer.fp_key) else { return Err(Reject::Shape) };
        peer.partial = Some(coheld::verify_partial(&policy, &current, &half_ctx, msg, fp, key, my_half, peer_half)?);
        Ok(())
    }

    /// The release to the client, available once both peers' partial decryptions are admitted.
    pub fn release(&self) -> Result<Release, Reject> {
        let ctx = self.dec_ctx()?;
        let l = self.loaded()?;
        let (me, nx, pv) = (self.me, next(self.me), prev(self.me));
        let own = self.own_partial.as_ref().ok_or(Reject::Shape)?;
        let settled = self.settled.as_ref().ok_or(Reject::Settlement)?;
        let get = |c: usize| self.peers[c].as_ref().and_then(|p| p.partial.as_ref()).ok_or(Reject::Shape);
        let rho = [(me, nx, nx), (me, pv, pv), (nx, me, nx), (pv, me, pv)]
            .into_iter()
            .map(|(owner, holder, with)| Ok(RhoComponent { owner, holder, rho: self.mask_parts(&ctx, owner, with)?.0 }))
            .collect::<Result<Vec<_>, Reject>>()?;
        decrypt::release(&self.policy, me, &ctx, &l.plan, l.w.n, settled, own, [get(nx)?, get(pv)?], rho)
    }
}
