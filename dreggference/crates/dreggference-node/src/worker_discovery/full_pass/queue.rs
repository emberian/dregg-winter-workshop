//! Operator capacity holds. A buyer verifies the operator's signature
//! before committing a spend. After inclusion, the operator independently
//! checks the funded leaf and the directory again before starting service.
//! One trusted private queue per operator. Protect against rollback. This
//! cannot force a dishonest operator to use only one queue or to serve.
use super::{Award, Bidder, Digest, FullPassTender, SignedOffer, WorkerClusterDirectory};
use crate::{paid_service::LiveLease, receipt_pq::ReceiptPqKey};
use dreggference_wire::{
    mldsa44::{mldsa44_verify, MLDSA44_SIG_LEN},
    pool5_payword::{Pool5PayWordChannelTerms, POOL5_PAYWORD_DEFAULT_MAX_STEPS},
    receipt::sha256,
};
use serde::{Deserialize, Serialize};
use std::{
    fs::{File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

const DOMAIN: &[u8] = b"dreggference/full-pass/capacity/v1";
/// Detached signature over the reservation reconstructed by each side.
pub type Acceptance = [u8; MLDSA44_SIG_LEN];

/// The proposed channel commitment is known before funding. Never send
/// payer custody material to either the directory or the operator.
#[derive(Clone, Copy)]
pub struct Proposal<'a> {
    pub tender: &'a FullPassTender,
    pub award: &'a Award,
    pub lease_index: usize,
    pub offer: &'a SignedOffer,
    pub terms: Pool5PayWordChannelTerms,
    pub leaf: Digest,
    /// Exclusive deadline to present the confirmed lease to the worker.
    pub activate_before: u64,
}

/// Independently observed directory, operator states and current slot.
#[derive(Clone, Copy)]
pub struct Observation<'a> {
    pub directory: &'a WorkerClusterDirectory,
    pub bidders: &'a [Bidder<'a>],
    pub slot: u64,
}

impl Proposal<'_> {
    fn checked(&self, obs: Observation<'_>) -> Result<Digest, String> {
        let t = self.tender;
        let now = obs.slot;
        let req = t.request();
        if now < t.invited_at
            || now >= self.activate_before
            || self.activate_before > req.deadline
            || self.award.plan.request != req
            || self.leaf == [0; 32]
        {
            return Err("invalid or expired reservation".into());
        }
        let roster = obs
            .directory
            .full_pass_roster(&t.original, &t.pool_id, obs.bidders, now)
            .map_err(|e| e.to_string())?;
        if roster.policy != req.policy {
            return Err("operator roster changed".into());
        }
        let lease = self
            .award
            .plan
            .leases
            .get(self.lease_index)
            .ok_or("missing lease")?;
        let pin = roster
            .pins
            .iter()
            .find(|p| p.key_hash == lease.key_hash)
            .ok_or("unknown worker key")?;
        let route = &roster.routes[&lease.key_hash];
        self.offer
            .verify(&req, *pin, now)
            .map_err(|e| e.to_string())?;
        let ask = self.offer.offer;
        let terms = self.terms;
        let duration = u64::from(lease.ticks)
            .checked_mul(ask.slots_per_tick)
            .ok_or("duration overflow")?;
        let finish = ask
            .ready_at
            .max(self.activate_before - 1)
            .checked_add(duration)
            .ok_or("finish overflow")?;
        if self.award.routes.get(self.lease_index) != Some(route)
            || lease.payee != pin.payee
            || lease.unit_price != ask.unit_price
            || lease.ticks == 0
            || lease.ticks > ask.capacity
            || lease.ticks as usize > POOL5_PAYWORD_DEFAULT_MAX_STEPS
            || lease.unit_price.checked_mul(u64::from(lease.ticks)) != Some(lease.reserved)
            || finish > lease.finish_by
            || lease.finish_by >= req.deadline
            || terms.pay_root == [0; 32]
            || terms.max_ticks != u64::from(lease.ticks)
            || terms.unit_price != ask.unit_price
            || terms.expiry_slot != req.deadline
            || terms.payee_owner_root != pin.payee
            || terms.payer_refund_owner_root != req.buyer
        {
            return Err("reservation differs from award or cannot finish in time".into());
        }
        Ok(sha256(&[
            DOMAIN,
            &self.offer.to_bytes(),
            &route.operator,
            &terms.app_tag(),
            &self.leaf,
            &lease.finish_by.to_le_bytes(),
            &self.activate_before.to_le_bytes(),
        ]))
    }

    /// Buyer-side check immediately before funding. Rebuild the proposal
    /// with the exact output commitment from the locally prepared spend.
    pub fn verify(&self, obs: Observation<'_>, receipt: &Acceptance) -> Result<Digest, String> {
        let digest = self.checked(obs)?;
        if !mldsa44_verify(&self.offer.attestation.pk, &digest, DOMAIN, receipt) {
            return Err("wrong reservation signature".into());
        }
        Ok(digest)
    }
}

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Eq)]
enum Phase {
    Held,
    Active,
}

#[derive(Serialize, Deserialize)]
struct Entry {
    id: Digest,
    leaf: Digest,
    digest: Digest,
    until: u64,
    deadline: u64,
    phase: Phase,
    scope: Digest,
}
#[derive(Serialize, Deserialize)]
struct State {
    owner: Digest,
    slot: u64,
    entries: Vec<Entry>,
    // Keep only the two replay identifiers and their last valid slot bound.
    finished: Vec<(Digest, Digest, u64)>,
}

/// The stable lock survives atomic replacement of the queue snapshot.
/// Separate create and resume avoid silently resetting missing reservations.
pub struct Queue<'a> {
    _guard: File,
    path: PathBuf,
    signer: &'a ReceiptPqKey,
    capacity: usize,
    max_hold: u64,
}
/// Operator policy. A full replay table refuses new reservations rather
/// than dropping an unexpired ID. The bound includes active/held slots.
pub const MAX_LEASE_SLOTS: u64 = 65536;
pub const RETAINED_PER_SLOT: usize = 256;
impl<'a> Queue<'a> {
    pub fn create(
        path: &Path,
        signer: &'a ReceiptPqKey,
        capacity: usize,
        max_hold: u64,
    ) -> Result<Self, String> {
        let q = Self::lock(path, signer, capacity, max_hold)?;
        let initial = State {
            owner: q.owner(),
            slot: 0,
            entries: vec![],
            finished: vec![],
        };
        q.save(&initial, true).map_err(|e| e.to_string())?;
        Ok(q)
    }
    pub fn resume(
        path: &Path,
        signer: &'a ReceiptPqKey,
        capacity: usize,
        max_hold: u64,
    ) -> Result<Self, String> {
        let q = Self::lock(path, signer, capacity, max_hold)?;
        q.read()?;
        Ok(q)
    }
    fn owner(&self) -> Digest {
        sha256(&[
            DOMAIN,
            &self.signer.pk_hash(),
            &(self.capacity as u64).to_le_bytes(),
            &self.max_hold.to_le_bytes(),
        ])
    }
    fn lock(
        path: &Path,
        signer: &'a ReceiptPqKey,
        capacity: usize,
        max_hold: u64,
    ) -> Result<Self, String> {
        if capacity == 0 || max_hold == 0 {
            return Err("empty queue limits".into());
        }
        let mut name = path.as_os_str().to_owned();
        name.push(".lock");
        let guard = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(name)
            .map_err(|e| e.to_string())?;
        guard.try_lock().map_err(|_| "queue already in use")?;
        Ok(Self {
            _guard: guard,
            path: path.into(),
            signer,
            capacity,
            max_hold,
        })
    }
    fn read(&self) -> Result<State, String> {
        let f = File::open(&self.path).map_err(|e| e.to_string())?;
        let s: State = serde_json::from_reader(f).map_err(|_| "invalid reservation snapshot")?;
        if s.entries.len() > self.capacity
            || s.finished.len().saturating_add(s.entries.len())
                > self.capacity.saturating_mul(RETAINED_PER_SLOT)
        {
            return Err("oversize reservation history".into());
        }
        if s.owner != self.owner() {
            return Err("wrong queue signer or limits".into());
        }
        Ok(s)
    }
    fn save(&self, s: &State, new: bool) -> std::io::Result<()> {
        let parent = self
            .path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = NamedTempFile::new_in(parent)?;
        serde_json::to_writer(&mut tmp, s)?;
        tmp.flush()?;
        tmp.as_file().sync_all()?;
        if new {
            tmp.persist_noclobber(&self.path)?;
        } else {
            tmp.persist(&self.path)?;
        }
        File::open(parent)?.sync_all()
    }
    fn load(&self, now: u64) -> Result<State, String> {
        let mut s = self.read()?;
        if now < s.slot {
            return Err("queue clock regressed".into());
        }
        s.slot = now;
        s.entries.retain(|e| match e.phase {
            Phase::Held => e.until > now,
            Phase::Active => true,
        });
        s.finished.retain(|(_, _, deadline)| *deadline > now);
        Ok(s)
    }

    /// Retry an identical hold without taking a second slot. Return the
    /// signature only after committing the hold to durable storage.
    pub fn reserve(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
    ) -> Result<Acceptance, String> {
        if p.tender.request().deadline.saturating_sub(obs.slot) > MAX_LEASE_SLOTS {
            return Err("lease exceeds operator retention horizon".into());
        }
        let digest = p.checked(obs)?;
        if self.signer.pk() != &p.offer.attestation.pk
            || p.activate_before - obs.slot > self.max_hold
        {
            return Err("wrong operator or excessive hold".into());
        }
        let mut s = self.load(obs.slot)?;
        let req = p.tender.request();
        if s.finished
            .iter()
            .any(|(id, leaf, _)| *id == req.id || *leaf == p.leaf)
        {
            return Err("already finished reservation".into());
        }
        match s
            .entries
            .iter()
            .find(|e| e.id == req.id || e.leaf == p.leaf)
        {
            Some(e) if e.digest == digest && e.phase == Phase::Held => {}
            Some(_) => return Err("conflicting or consumed reservation".into()),
            None => {
                if s.entries.len() >= self.capacity {
                    return Err("no free operator slot".into());
                }
                if s.finished.len() + s.entries.len()
                    >= self.capacity.saturating_mul(RETAINED_PER_SLOT)
                {
                    return Err("operator replay history full".into());
                }
                s.entries.push(Entry {
                    id: req.id,
                    scope: req.scope,
                    leaf: p.leaf,
                    digest,
                    until: p.activate_before,
                    deadline: req.deadline,
                    phase: Phase::Held,
                });
            }
        }
        let sig = self
            .signer
            .sign_message(&digest, DOMAIN)
            .ok_or("reservation signing failed")?;
        self.save(&s, false).map_err(|e| e.to_string())?;
        Ok(sig)
    }

    /// Before activation persist the worker journal location and private
    /// opening under the digest returned by Proposal::verify. The queue saves
    /// that key, the scope and leaf without copying the secret.
    /// Consume a hold exactly once after independent live funding admission.
    /// The returned handle belongs to the operator, never to the buyer.
    pub fn activate(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        receipt: &Acceptance,
        lease: &LiveLease,
    ) -> Result<Active, String> {
        let digest = p.verify(obs, receipt)?;
        let req = p.tender.request();
        if lease.reservation_binding() != (req.scope, req.asset, p.leaf, p.terms, obs.slot) {
            return Err("wrong funded lease or bank slot".into());
        }
        let mut s = self.load(obs.slot)?;
        let e = s
            .entries
            .iter_mut()
            .find(|e| e.id == req.id && e.phase == Phase::Held)
            .ok_or("missing or consumed hold")?;
        if e.digest != digest {
            return Err("hold differs from proposal".into());
        }
        e.phase = Phase::Active;
        let handle = Active {
            digest: e.digest,
            request: e.id,
            scope: e.scope,
            leaf: e.leaf,
        };
        self.save(&s, false).map_err(|e| e.to_string())?;
        Ok(handle)
    }

    /// Recover outstanding handles after a process restart. Ending a worker
    /// job only frees computing capacity, never the monetary obligation.
    pub fn active(&self) -> Result<Vec<Active>, String> {
        Ok(self
            .read()?
            .entries
            .iter()
            .filter(|e| e.phase == Phase::Active)
            .map(|e| Active {
                digest: e.digest,
                request: e.id,
                scope: e.scope,
                leaf: e.leaf,
            })
            .collect())
    }
    pub fn finish(&mut self, handle: Active, now: u64) -> Result<(), String> {
        let mut s = self.load(now)?;
        let index = s
            .entries
            .iter()
            .position(|e| e.digest == handle.digest && e.phase == Phase::Active)
            .ok_or("unknown active reservation")?;
        let entry = s.entries.swap_remove(index);
        if now < entry.deadline {
            s.finished.push((entry.id, entry.leaf, entry.deadline));
        }
        self.save(&s, false).map_err(|e| e.to_string())
    }
}
pub struct Active {
    digest: Digest,
    request: Digest,
    scope: Digest,
    leaf: Digest,
}
impl Active {
    /// Use the exact digest returned by Proposal::verify as the key of
    /// the private operator journal and opening record before activation.
    /// Its value survives queue restart. Never store openings in this queue.
    pub fn record_id(&self) -> Digest {
        self.digest
    }
    pub fn recover(
        &self,
        lookup: impl FnOnce(Digest) -> Result<(LiveLease, PathBuf), String>,
    ) -> Result<crate::paid_service::PaidWorker<'static>, String> {
        let (lease, path) = lookup(self.record_id())?;
        let (scope, _, leaf, terms, _) = lease.reservation_binding();
        if (scope, leaf) != (self.scope, self.leaf) {
            return Err("operator store returned another reservation".into());
        }
        crate::paid_service::PaidWorker::recover(
            &lease,
            terms.payee_owner_root,
            terms.unit_price,
            &path,
        )
    }
    pub fn request_id(&self) -> Digest {
        self.request
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::worker_discovery::tests::{advert_with, directory, keys};
    use dreggference_sdk::provider_market::{BuyerPolicy, Market, Offer, Request};
    use dreggference_wire::{pool5::pool5_scope, pool5_payword::ShieldedPayWordPayer};

    struct Job {
        tender: FullPassTender,
        award: Award,
        ask: SignedOffer,
        terms: Pool5PayWordChannelTerms,
        secret: Digest,
        leaf: Digest,
    }

    impl Job {
        fn new(obs: Observation<'_>, key: &ReceiptPqKey, buyer: u8) -> Self {
            let request = Request {
                id: [buyer; 32],
                buyer: [buyer; 32],
                model_plan: [2; 32],
                policy: [3; 32],
                asset: [0; 32],
                deadline: 600,
                scope: pool5_scope(&[9; 32], &[7; 32], &[8; 32]),
            };
            let tender = obs
                .directory
                .full_pass_tender(request, [8; 32], obs.bidders, obs.slot)
                .unwrap();
            let payee = [71; 32];
            let ask = Offer {
                request: tender.request(),
                payee,
                unit_price: 2,
                capacity: 5,
                ready_at: 550,
                slots_per_tick: 5,
            }
            .sign(*key.pk(), |m, c| key.sign_message(m, c))
            .unwrap();
            let policy = BuyerPolicy {
                ticks: 3,
                cap: 6,
                max_price: 2,
                incumbent: None,
                switch_cost: 0,
            };
            let award = tender
                .award(
                    obs.directory,
                    obs.bidders,
                    obs.slot,
                    &mut Market::default(),
                    &policy,
                    std::slice::from_ref(&ask),
                )
                .unwrap();
            let terms = *ShieldedPayWordPayer::new(
                [buyer; 32],
                request.scope,
                3,
                2,
                600,
                payee,
                request.buyer,
            )
            .unwrap()
            .terms();
            let secret = [buyer; 32];
            let leaf = terms
                .channel_note(request.asset, 6, &secret, [7; 24])
                .commitment();
            Self {
                tender,
                award,
                ask,
                terms,
                secret,
                leaf,
            }
        }
        fn proposal(&self, activate_before: u64) -> Proposal<'_> {
            Proposal {
                tender: &self.tender,
                award: &self.award,
                lease_index: 0,
                offer: &self.ask,
                terms: self.terms,
                leaf: self.leaf,
                activate_before,
            }
        }
        fn observed(&self, slot: u64) -> LiveLease {
            let r = self.tender.request();
            // The bank adapter has separate RPC tests. This stand-in pins
            // the leaf and amount independently at the chosen bank slot.
            LiveLease::admit_confirmed(
                r.scope,
                r.asset,
                0,
                self.terms,
                self.secret,
                [7; 24],
                |leaf, _, amount| {
                    assert_eq!((leaf, amount), (self.leaf, 6));
                    Ok(slot)
                },
            )
            .unwrap()
            .0
        }
    }

    #[test]
    fn two_buyers_one_slot_and_restart() {
        let mut directory = directory();
        let (advert, state) = advert_with(1, "https://alpha.test", None, 4, 500, 500, 1000);
        directory.ingest_verified(&advert, &state, 500).unwrap();
        let bidders = [Bidder {
            operator: [1; 32],
            payee: [71; 32],
            endpoint: advert.endpoint_url(),
            state: &state,
        }];
        let at = |slot| Observation {
            directory: &directory,
            bidders: &bidders,
            slot,
        };
        let (_, signer) = keys(1);
        let (_, other) = keys(2);
        let a = Job::new(at(500), &signer, 11);
        let b = Job::new(at(500), &signer, 12);
        let first = a.proposal(510);
        let next = b.proposal(520);
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("queue");
        let mut queue = Queue::create(&file, &signer, 1, 25).unwrap();
        assert!(Queue::resume(&file, &signer, 1, 25).is_err());
        let ack = queue.reserve(&first, at(500)).unwrap();
        assert_eq!(queue.reserve(&first, at(500)).unwrap(), ack);
        assert!(queue.reserve(&next, at(500)).is_err());
        drop(queue);
        assert!(Queue::create(&file, &signer, 1, 25).is_err());
        assert!(Queue::resume(&file, &other, 1, 25).is_err());
        let mut queue = Queue::resume(&file, &signer, 1, 25).unwrap();
        assert!(queue.reserve(&next, at(509)).is_err());
        assert!(first.verify(at(510), &ack).is_err());
        let ack = queue.reserve(&next, at(510)).unwrap();
        let funded = b.observed(515);
        assert!(queue
            .activate(&next, at(515), &ack, &a.observed(515))
            .is_err());
        assert!(queue
            .activate(&next, at(515), &ack, &b.observed(514))
            .is_err());
        // Private store indexed by the accepted digest, separate from the
        // queue snapshot. Only this store holds the opening and journal.
        use crate::bonsai_engine::meter::{WorkerJournal, WorkerMeter};
        let locator = next.verify(at(515), &ack).unwrap();
        let journal = dir.path().join("worker");
        let scope = b.tender.request().scope;
        let terms = b.terms;
        let secret = b.secret;
        let mut worker = WorkerMeter::open(
            scope,
            b.leaf,
            [0; 32],
            [71; 32],
            2,
            terms,
            &secret,
            [7; 24],
            WorkerJournal::Create(&journal),
        )
        .unwrap();
        #[cfg(feature = "litesvm-harness")]
        {
            let model = crate::bonsai_engine::synth_bonsai_model(false, &mut 77);
            let mut generation = worker
                .generation(&model, &crate::paid_service::config(), &[3, 4], 65536)
                .unwrap();
            worker.offer(515).unwrap();
            generation.respond(&mut worker, [93; 32], 515).unwrap();
            let mut payer =
                ShieldedPayWordPayer::new([12; 32], scope, 3, 2, 600, [71; 32], [12; 32]).unwrap();
            worker
                .acknowledge(&payer.issue_tick(1).unwrap().to_wire_bytes())
                .unwrap();
        }
        let tip = worker.voucher();
        drop(worker);
        let active = queue.activate(&next, at(515), &ack, &funded).unwrap();
        assert_eq!(active.request_id(), [12; 32]);
        assert!(queue.activate(&next, at(515), &ack, &funded).is_err());
        drop(queue);
        let mut queue = Queue::resume(&file, &signer, 1, 25).unwrap();
        // Expiry frees an unused hold. It never evicts an active worker.
        assert!(queue.reserve(&a.proposal(530), at(520)).is_err());
        let mut jobs = queue.active().unwrap();
        assert_eq!(jobs.len(), 1);
        assert!(jobs[0]
            .recover(|_| Ok((a.observed(520), journal.clone())))
            .is_err());
        let reopened = jobs[0]
            .recover(|id| {
                assert_eq!(id, locator);
                let (lease, _) = LiveLease::admit_confirmed(
                    scope,
                    [0; 32],
                    0,
                    terms,
                    secret,
                    [7; 24],
                    |_, _, _| Ok(520),
                )?;
                Ok((lease, journal))
            })
            .unwrap();
        assert_eq!(reopened.voucher(), tip);
        drop(reopened);
        queue.finish(jobs.pop().unwrap(), 521).unwrap();
        assert!(queue.finish(active, 521).is_err());
        let compact = queue.read().unwrap();
        assert!(compact.entries.is_empty());
        assert_eq!(compact.finished.len(), 1);
        assert!(queue.load(600).unwrap().finished.is_empty());
        assert!(queue.reserve(&b.proposal(530), at(522)).is_err());
        assert!(queue.reserve(&a.proposal(530), at(520)).is_err());
        queue.reserve(&a.proposal(530), at(522)).unwrap();
    }

    #[test]
    fn reservation_binds_leaf_ask_deadline_and_fresh_identity() {
        let mut d = directory();
        let (ad, mut state) = advert_with(1, "https://alpha.test", None, 4, 500, 500, 1000);
        d.ingest_verified(&ad, &state, 500).unwrap();
        let (_, signer) = keys(1);
        let (_, other) = keys(2);
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("queue");
        let mut queue = Queue::create(&file, &signer, 1, 75).unwrap();
        let pin = Bidder {
            operator: [1; 32],
            payee: [71; 32],
            endpoint: ad.endpoint_url(),
            state: &state,
        };
        let obs = Observation {
            directory: &d,
            bidders: &[pin],
            slot: 500,
        };
        let job = Job::new(obs, &signer, 11);
        let p = job.proposal(510);
        assert!(queue.reserve(&job.proposal(552), obs).is_err());
        let mut wrong = Queue::create(&dir.path().join("other"), &other, 1, 75).unwrap();
        assert!(wrong.reserve(&p, obs).is_err());
        let receipt = queue.reserve(&p, obs).unwrap();
        p.verify(obs, &receipt).unwrap();
        let changed = Proposal { leaf: [7; 32], ..p };
        assert!(changed.verify(obs, &receipt).is_err());
        assert!(queue.reserve(&changed, obs).is_err());
        assert!(job.proposal(511).verify(obs, &receipt).is_err());
        let mut damaged = receipt;
        damaged[0] ^= 1;
        assert!(p.verify(obs, &damaged).is_err());
        let mut bad_terms = job.terms;
        bad_terms.expiry_slot += 1;
        assert!((Proposal {
            terms: bad_terms,
            ..p
        })
        .verify(obs, &receipt)
        .is_err());
        state.bond.unbonding_amount = 1;
        let now = Observation {
            directory: &d,
            bidders: &[Bidder {
                operator: [1; 32],
                payee: [71; 32],
                endpoint: ad.endpoint_url(),
                state: &state,
            }],
            slot: 501,
        };
        assert!(p.verify(now, &receipt).is_err());
        assert!(queue
            .activate(&p, now, &receipt, &job.observed(501))
            .is_err());
        assert!(queue.active().unwrap().is_empty());
    }

    #[test]
    fn replay_storage_is_bounded_and_deadline_checked() {
        let mut d = directory();
        let (ad, state) = advert_with(1, "https://alpha.test", None, 4, 500, 500, 1000);
        d.ingest_verified(&ad, &state, 500).unwrap();
        let (_, signer) = keys(1);
        let dir = tempfile::tempdir().unwrap();
        let mut q = Queue::create(&dir.path().join("queue"), &signer, 1, 25).unwrap();
        let obs = Observation {
            directory: &d,
            bidders: &[Bidder {
                operator: [1; 32],
                payee: [71; 32],
                endpoint: ad.endpoint_url(),
                state: &state,
            }],
            slot: 500,
        };
        let mut job = Job::new(obs, &signer, 11);
        let mut state = q.read().unwrap();
        state.finished = (0..RETAINED_PER_SLOT)
            .map(|i| {
                let mut id = [0; 32];
                id[..8].copy_from_slice(&(i as u64).to_le_bytes());
                (id, id, 501)
            })
            .collect();
        q.save(&state, false).unwrap();
        assert_eq!(
            q.reserve(&job.proposal(510), obs).unwrap_err(),
            "operator replay history full"
        );
        let next = Observation { slot: 501, ..obs };
        q.reserve(&job.proposal(510), next).unwrap();
        assert!(q.read().unwrap().finished.is_empty());
        job.tender.request.deadline = next.slot + MAX_LEASE_SLOTS + 1;
        assert_eq!(
            q.reserve(&job.proposal(510), next).unwrap_err(),
            "lease exceeds operator retention horizon"
        );
    }
}
