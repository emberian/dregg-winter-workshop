//! Operator capacity holds. A buyer verifies the operator's signature
//! before committing a spend. After inclusion, the operator independently
//! checks the funded leaf and the directory again before starting service.
//! One trusted private queue per operator. Protect against rollback. This
//! cannot force a dishonest operator to use only one queue or to serve.
//! Retain Queue::snapshot_pin in independent operator custody after each
//! operation, including refusals which can advance the observed slot. Use Queue::resume_pinned
//! when the local snapshot could have been rolled back.
use super::{Award, Bidder, Digest, FullPassTender, SignedOffer, WorkerClusterDirectory};
use crate::{paid_service::LiveLease, receipt_pq::ReceiptPqKey};
use dreggference_wire::{
    mldsa44::mldsa44_verify, pool5_payword::Pool5PayWordChannelTerms, receipt::sha256,
};
use serde::{Deserialize, Serialize};
use std::{
    fs::{File, OpenOptions},
    io::Write,
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

pub use dreggference_sdk::provider_market::Acceptance;
use dreggference_sdk::provider_market::{Reservation, RESERVATION_DOMAIN as DOMAIN};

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
    pub(super) fn checked(&self, obs: Observation<'_>, hold_slot: u64) -> Result<Digest, String> {
        let t = self.tender;
        let now = obs.slot;
        let req = t.request();
        // Recovery replays the actual activation slot recorded in the
        // queue. The roster, bank and service deadline still use today's slot.
        if hold_slot < t.invited_at
            || hold_slot > now
            || now >= req.deadline
            || self.award.plan.request != req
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
        if self.award.routes.get(self.lease_index) != Some(route) || lease.payee != pin.payee {
            return Err("reservation differs from approved route".into());
        }
        let reservation = Reservation {
            operator: route.operator,
            offer: self.offer,
            terms: self.terms,
            leaf: self.leaf,
            activate_before: self.activate_before,
        };
        self.award
            .plan
            .reservation_digest(self.lease_index, &reservation, hold_slot)
            .map_err(|e| e.to_string())
    }

    /// Buyer-side check immediately before funding. Rebuild the proposal
    /// with the exact output commitment from the locally prepared spend.
    pub fn verify(&self, obs: Observation<'_>, receipt: &Acceptance) -> Result<Digest, String> {
        let digest = self.checked(obs, obs.slot)?;
        if !mldsa44_verify(self.offer.pk(), &digest, DOMAIN, receipt) {
            return Err("wrong reservation signature".into());
        }
        Ok(digest)
    }
}

#[derive(Serialize, Deserialize, Clone, Copy, PartialEq, Eq)]
enum Phase {
    Held,
    Active(u64),
}

#[derive(Serialize, Deserialize)]
struct Entry {
    id: Digest,
    leaf: Digest,
    digest: Digest,
    until: u64,
    deadline: u64,
    phase: Phase,
    /// Highest locally confirmed voucher. The journal retains the preimage.
    #[serde(default)]
    paid: u32,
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
    head: std::cell::Cell<Option<Digest>>,
    // One operator-local response. Never serialized or used as admission evidence.
    last_hold: Option<Box<(Digest, u64, Acceptance)>>,
    #[cfg(test)]
    signatures: usize,
    path: PathBuf,
    signer: &'a ReceiptPqKey,
    capacity: usize,
    max_hold: u64,
}
/// Operator policy. A full replay table refuses new reservations rather
/// than dropping an unexpired ID. The bound includes active/held slots.
pub const MAX_LEASE_SLOTS: u64 = 65536;
pub const RETAINED_PER_SLOT: usize = 256;

/// Recovery inventory after a trusted slot observation. A live worker
/// may still be winding down at expiry. Stop it before calling finish.
/// No payment data or private openings are included.
#[derive(Debug, PartialEq, Eq)]
pub struct Capacity {
    pub held: usize,
    pub active: usize,
    pub past_deadline: usize,
    pub available: usize,
    pub next_hold_expiry: Option<u64>,
    pub snapshot_pin: Digest,
}

/// This guard owns the journal and the capacity lock. Both survive
/// a manager restart without permitting simultaneous use of this slot.
pub struct Service<'model> {
    worker: crate::paid_service::PaidWorker<'model>,
    digest: Digest,
    owner: Digest,
    _lock: File,
}
impl<'model> Service<'model> {
    pub fn worker(&mut self) -> &mut crate::paid_service::PaidWorker<'model> {
        &mut self.worker
    }
}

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
    /// The caller supplies the latest pin from outside this snapshot.
    /// A mismatch may also indicate interrupted publication. Reconcile
    /// independently instead of trusting either version and freeing capacity.
    pub fn resume_pinned(
        path: &Path,
        signer: &'a ReceiptPqKey,
        capacity: usize,
        max_hold: u64,
        expected: Digest,
    ) -> Result<Self, String> {
        let q = Self::lock(path, signer, capacity, max_hold)?;
        q.head.set(Some(expected));
        q.read()?;
        Ok(q)
    }

    /// Preserve this after every successful state change. A matching digest
    /// authenticates a snapshot only if the caller can establish freshness.
    pub fn snapshot_pin(&self) -> Result<Digest, String> {
        // No need to decode the history again just to attest the file.
        self.checked_bytes().map(|(_, pin)| pin)
    }

    fn pin(&self, bytes: &[u8]) -> Digest {
        sha256(&[b"dreggference/full-pass/queue/v1", &self.owner(), bytes])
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
            head: std::cell::Cell::new(None),
            last_hold: None,
            #[cfg(test)]
            signatures: 0,
            path: path.into(),
            signer,
            capacity,
            max_hold,
        })
    }
    fn checked_bytes(&self) -> Result<(Vec<u8>, Digest), String> {
        let bytes = std::fs::read(&self.path).map_err(|e| e.to_string())?;
        let pin = self.pin(&bytes);
        if self.head.get().is_some_and(|previous| previous != pin) {
            return Err("reservation snapshot differs from current operator pin".into());
        }
        Ok((bytes, pin))
    }

    fn read(&self) -> Result<State, String> {
        let (bytes, pin) = self.checked_bytes()?;
        let s: State =
            serde_json::from_slice(&bytes).map_err(|_| "invalid reservation snapshot")?;
        if s.entries.len() > self.capacity
            || s.finished.len().saturating_add(s.entries.len())
                > self.capacity.saturating_mul(RETAINED_PER_SLOT)
        {
            return Err("oversize reservation history".into());
        }
        if s.owner != self.owner() {
            return Err("wrong queue signer or limits".into());
        }
        // Pinning establishes freshness. Independently refuse impossible
        // on-disk phases before issuing capacity, even on trusted resume.
        if s.entries.iter().any(|e| {
            e.until > e.deadline
                || e.until == 0
                || match e.phase {
                    Phase::Held => e.until <= s.slot || e.paid != 0,
                    Phase::Active(at) => at > s.slot || at >= e.until,
                }
        }) {
            return Err("inconsistent reservation phase or clock".into());
        }
        self.head.set(Some(pin));
        Ok(s)
    }
    fn save(&self, s: &State, new: bool) -> std::io::Result<()> {
        let parent = self
            .path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let mut tmp = NamedTempFile::new_in(parent)?;
        let bytes = serde_json::to_vec(s)?;
        tmp.write_all(&bytes)?;
        tmp.flush()?;
        tmp.as_file().sync_all()?;
        if new {
            tmp.persist_noclobber(&self.path)?;
        } else {
            tmp.persist(&self.path)?;
        }
        File::open(parent)?.sync_all()?;
        self.head.set(Some(self.pin(&bytes)));
        Ok(())
    }
    fn advance(&mut self, now: u64) -> Result<(State, bool), String> {
        let mut s = self.read()?;
        if now < s.slot {
            return Err("queue clock regressed".into());
        }
        if now == s.slot {
            return Ok((s, false));
        }
        if self.last_hold.as_ref().is_some_and(|h| now >= h.1) {
            self.last_hold = None;
        }
        s.slot = now;
        s.entries.retain(|e| match e.phase {
            Phase::Held => e.until > now,
            Phase::Active(_) => true,
        });
        s.finished.retain(|(_, _, deadline)| *deadline > now);
        Ok((s, true))
    }

    fn load(&mut self, now: u64) -> Result<State, String> {
        let (s, advanced) = self.advance(now)?;
        // This is a trusted operator observation. Even a later refusal,
        // interrupted journal lookup or process death must leave the new
        // floor in force. Persist before starting any external work.
        if advanced {
            self.save(&s, false).map_err(|e| e.to_string())?;
        }
        Ok(s)
    }

    /// Startup and idle-time sweep. Only unused holds expire automatically.
    /// The replay-history bound may limit admissions before physical slots run out.
    pub fn observe(&mut self, now: u64) -> Result<Capacity, String> {
        let s = self.load(now)?;
        let mut active = 0;
        let mut past_deadline = 0;
        let mut next_hold_expiry = None;
        for entry in &s.entries {
            match entry.phase {
                Phase::Held => {
                    next_hold_expiry = Some(entry.until.min(next_hold_expiry.unwrap_or(u64::MAX)))
                }
                Phase::Active(_) => {
                    active += 1;
                    if now >= entry.deadline {
                        past_deadline += 1;
                    }
                }
            }
        }
        let physical = self.capacity - s.entries.len();
        let history =
            self.capacity.saturating_mul(RETAINED_PER_SLOT) - s.entries.len() - s.finished.len();
        Ok(Capacity {
            held: s.entries.len() - active,
            active,
            past_deadline,
            next_hold_expiry,
            available: physical.min(history),
            snapshot_pin: self.head.get().ok_or("missing operator snapshot")?,
        })
    }

    /// Retry an identical hold without taking a second slot. Return the
    /// signature only after committing the hold to durable storage.
    pub fn reserve(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
    ) -> Result<Acceptance, String> {
        let (mut s, advanced) = self.advance(obs.slot)?;
        // Eligibility always uses current observations. A cached signature
        // is usable only after matching the live digest in the durable queue.
        let mut changed = advanced;
        let result = self.prepare_hold(&s, p, obs).and_then(|(digest, entry)| {
            if entry.is_none() {
                if let Some(hit) = self.last_hold.as_ref().filter(|hit| hit.0 == digest) {
                    return Ok((digest, hit.2, true));
                }
            }
            #[cfg(test)]
            {
                self.signatures += 1;
            }
            let sig = self
                .signer
                .sign_message(&digest, DOMAIN)
                .ok_or_else(|| "reservation signing failed".to_string())?;
            if let Some(e) = entry {
                s.entries.push(e);
                changed = true;
            }
            Ok((digest, sig, false))
        });
        if changed {
            self.save(&s, false).map_err(|e| e.to_string())?;
        }
        let (digest, sig, cached) = result?;
        if !cached {
            self.last_hold = Some(Box::new((digest, p.activate_before, sig)));
        }
        Ok(sig)
    }
    fn prepare_hold(
        &self,
        s: &State,
        p: &Proposal<'_>,
        obs: Observation<'_>,
    ) -> Result<(Digest, Option<Entry>), String> {
        if p.tender.request().deadline.saturating_sub(obs.slot) > MAX_LEASE_SLOTS {
            return Err("lease exceeds operator retention horizon".into());
        }
        let digest = p.checked(obs, obs.slot)?;
        if self.signer.pk() != p.offer.pk()
            || p.activate_before - obs.slot > self.max_hold
        {
            return Err("wrong operator or excessive hold".into());
        }
        let req = p.tender.request();
        if s.finished
            .iter()
            .any(|(id, leaf, _)| *id == req.id || *leaf == p.leaf)
        {
            return Err("already finished reservation".into());
        }
        let pending = match s
            .entries
            .iter()
            .find(|e| e.id == req.id || e.leaf == p.leaf)
        {
            Some(e) if e.digest == digest && e.phase == Phase::Held => None,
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
                Some(Entry {
                    id: req.id,
                    scope: req.scope,
                    leaf: p.leaf,
                    digest,
                    until: p.activate_before,
                    deadline: req.deadline,
                    phase: Phase::Held,
                    paid: 0,
                })
            }
        };
        Ok((digest, pending))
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
        let state = self.load(obs.slot)?;
        self.activate_inner(state, p, obs, receipt, lease, 0)
    }

    /// Open the operator's independent journal before committing the hold.
    /// The lock spans both the verified read and the durable queue write.
    /// The external paid tick comes from the operator's retained record,
    /// never from the offered lease or the candidate worker journal.
    pub fn activate_prepared(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        receipt: &Acceptance,
        lease: &LiveLease,
        journal: &Path,
        expected_tick: u32,
    ) -> Result<Active, String> {
        let state = self.load(obs.slot)?;
        let worker = crate::paid_service::PaidWorker::recover(
            lease,
            p.terms.payee_owner_root,
            p.terms.unit_price,
            journal,
        )?;
        if worker.voucher().tick != expected_tick {
            return Err("worker journal differs from retained payment".into());
        }
        let result = self.activate_inner(state, p, obs, receipt, lease, expected_tick);
        drop(worker);
        result
    }

    fn activate_inner(
        &mut self,
        mut s: State,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        receipt: &Acceptance,
        lease: &LiveLease,
        paid: u32,
    ) -> Result<Active, String> {
        let digest = p.verify(obs, receipt)?;
        let req = p.tender.request();
        if lease.reservation_binding() != (req.scope, req.asset, p.leaf, p.terms, obs.slot) {
            return Err("wrong funded lease or bank slot".into());
        }
        let e = s
            .entries
            .iter_mut()
            .find(|e| e.id == req.id && e.phase == Phase::Held)
            .ok_or("missing or consumed hold")?;
        if e.digest != digest {
            return Err("hold differs from proposal".into());
        }
        e.phase = Phase::Active(obs.slot);
        e.paid = paid;
        let handle = Active {
            digest: e.digest,
            request: e.id,
            paid: e.paid,
            deadline: e.deadline,
            slot: s.slot,
            scope: e.scope,
            leaf: e.leaf,
        };
        self.save(&s, false).map_err(|e| e.to_string())?;
        if self.last_hold.as_ref().is_some_and(|h| h.0 == digest) {
            self.last_hold = None;
        }
        Ok(handle)
    }

    /// Reconcile a resumed assignment against current directory evidence,
    /// exact bank slot, accepted proposal and independently retained tick.
    /// The original hold window gates activation only. An already active
    /// worker may recover later, but the returned worker cannot generate
    /// new work. Use the standalone collection path after service expiry.
    pub fn recover_active(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        expected_tick: u32,
        lookup: impl FnOnce(Digest) -> Result<(LiveLease, PathBuf), String>,
    ) -> Result<crate::paid_service::PaidWorker<'static>, String> {
        let mut state = self.load(obs.slot)?;
        let (entry, lease, path) = Self::reopen(&mut state, p, obs, expected_tick, lookup)?;
        let worker = crate::paid_service::PaidWorker::recover(
            &lease,
            p.terms.payee_owner_root,
            p.terms.unit_price,
            &path,
        )?;
        if worker.voucher().tick != expected_tick {
            return Err("worker journal differs from retained payment".into());
        }
        if entry.paid != expected_tick {
            entry.paid = expected_tick;
            self.save(&state, false).map_err(|e| e.to_string())?;
        }
        Ok(worker)
    }

    fn reopen<'s>(
        s: &'s mut State,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        expected_tick: u32,
        lookup: impl FnOnce(Digest) -> Result<(LiveLease, PathBuf), String>,
    ) -> Result<(&'s mut Entry, LiveLease, PathBuf), String> {
        let req = p.tender.request();

        let entry = s
            .entries
            .iter_mut()
            .find(|e| e.id == req.id && e.scope == req.scope && e.leaf == p.leaf)
            .ok_or("unknown active reservation")?;
        let Phase::Active(activated) = entry.phase else {
            return Err("inactive hold".into());
        };
        let digest = p.checked(obs, activated)?;
        if digest != entry.digest {
            return Err("different accepted reservation".into());
        }
        if expected_tick < entry.paid || u64::from(expected_tick) > p.terms.max_ticks {
            return Err("invalid operator payment frontier".into());
        }
        let (lease, path) = lookup(digest)?;
        if lease.reservation_binding() != (req.scope, req.asset, p.leaf, p.terms, obs.slot) {
            return Err("wrong funded lease or bank slot".into());
        }
        Ok((entry, lease, path))
    }

    // Only the manager holding the stable queue lock may create or
    // remove these sidecars. Remove one only after durable release.
    fn service_lock(&self, digest: Digest) -> Result<(File, PathBuf), String> {
        let mut name = self.path.as_os_str().to_owned();
        name.push(".service-");
        for b in digest {
            name.push(format!("{b:02x}"));
        }
        let path = PathBuf::from(name);
        let guard = OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(&path)
            .map_err(|e| e.to_string())?;
        guard
            .try_lock()
            .map_err(|_| "operator service still running")?;
        Ok((guard, path))
    }

    /// The private store supplies the original authenticated job, fresh bank
    /// observation and paid tick independently of the worker journal.
    /// Attach any authorized handoff and match the original offer before
    /// retrying a draw. No queue borrow is held during proof generation.
    #[allow(clippy::too_many_arguments)]
    pub fn resume_service<'m>(
        &mut self,
        p: &Proposal<'_>,
        obs: Observation<'_>,
        expected_tick: u32,
        lookup: impl FnOnce(Digest) -> Result<(LiveLease, PathBuf), String>,
        model: &'m crate::paid_service::PaidModel,
        prompt: &[u32],
        temperature_q16: u32,
        cache: &Path,
    ) -> Result<Service<'m>, String> {
        let mut state = self.load(obs.slot)?;
        let (entry, lease, path) = Self::reopen(&mut state, p, obs, expected_tick, lookup)?;
        let digest = entry.digest;
        let (guard, _) = self.service_lock(digest)?;
        let worker = crate::paid_service::PaidWorker::open(
            model,
            &lease,
            p.terms.payee_owner_root,
            p.terms.unit_price,
            prompt,
            temperature_q16,
            crate::bonsai_engine::meter::WorkerJournal::ResumeAt(&path, expected_tick),
            cache,
        )?;
        if entry.paid != expected_tick {
            entry.paid = expected_tick;
            self.save(&state, false).map_err(|e| e.to_string())?;
        }
        Ok(Service {
            worker,
            digest,
            owner: self.owner(),
            _lock: guard,
        })
    }

    /// Call after the worker journals a payment and before reporting it.
    /// Persist the latest queue pin separately. A lost manager reply can
    /// be retried while the worker and its journal remain locked.
    pub fn checkpoint_service(
        &mut self,
        service: &Service<'_>,
        now: u64,
    ) -> Result<Digest, String> {
        let mut s = self.load(now)?;
        if service.owner != self.owner() {
            return Err("wrong service operator".into());
        }
        let entry = s
            .entries
            .iter_mut()
            .find(|e| e.digest == service.digest && matches!(e.phase, Phase::Active(_)))
            .ok_or("unknown active reservation")?;
        let paid = service.worker.voucher().tick;
        if paid < entry.paid {
            return Err("service payment regressed".into());
        }
        if entry.paid != paid {
            entry.paid = paid;
            self.save(&s, false).map_err(|e| e.to_string())?;
        }
        self.head.get().ok_or("missing operator snapshot".into())
    }

    /// Recover outstanding handles after a process restart. Ending a worker
    /// job only frees computing capacity, never the monetary obligation.
    pub fn active(&self) -> Result<Vec<Active>, String> {
        let s = self.read()?;
        Ok(s.entries
            .iter()
            .filter(|e| matches!(e.phase, Phase::Active(_)))
            .map(|e| Active {
                digest: e.digest,
                request: e.id,
                paid: e.paid,
                deadline: e.deadline,
                slot: s.slot,
                scope: e.scope,
                leaf: e.leaf,
            })
            .collect())
    }
    /// Release computation only after the associated worker has stopped.
    /// A stale payment handle must be refreshed through active() first.
    pub fn finish(&mut self, handle: Active, now: u64) -> Result<(), String> {
        let mut s = self.load(now)?;
        let index = s
            .entries
            .iter()
            .position(|e| e.digest == handle.digest && matches!(e.phase, Phase::Active(_)))
            .ok_or("unknown active reservation")?;
        if handle.paid != s.entries[index].paid {
            return Err("operator handle predates latest payment".into());
        }
        let (_guard, path) = self.service_lock(handle.digest)?;
        let entry = s.entries.swap_remove(index);
        if now < entry.deadline {
            s.finished.push((entry.id, entry.leaf, entry.deadline));
        }
        self.save(&s, false).map_err(|e| e.to_string())?;
        // An orphaned empty lock file after interruption is harmless.
        let _ = std::fs::remove_file(path);
        Ok(())
    }
}
pub struct Active {
    deadline: u64,
    paid: u32,
    slot: u64,
    digest: Digest,
    request: Digest,
    scope: Digest,
    leaf: Digest,
}
impl Active {
    /// Refresh via Queue::observe and active before deciding which workers
    /// to stop. Expiry ends service but outstanding claims still need delivery.
    pub fn past_deadline(&self) -> bool {
        self.slot >= self.deadline
    }

    /// A lower bound for the private journal, never a replacement for the
    /// independently retained voucher or its current operator checkpoint.
    pub fn recorded_tick(&self) -> u32 {
        self.paid
    }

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
        let (scope, _, leaf, terms, slot) = lease.reservation_binding();
        if slot < self.slot {
            return Err("worker opening predates active snapshot".into());
        }
        if (scope, leaf) != (self.scope, self.leaf) {
            return Err("operator store returned another reservation".into());
        }
        let worker = crate::paid_service::PaidWorker::recover(
            &lease,
            terms.payee_owner_root,
            terms.unit_price,
            &path,
        )?;
        if worker.voucher().tick < self.paid {
            return Err("worker journal predates recorded payment".into());
        }
        Ok(worker)
    }
    pub fn request_id(&self) -> Digest {
        self.request
    }
}

#[cfg(test)]
mod disruption;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::worker_discovery::tests::{advert_with, directory, keys};
    use dreggference_sdk::provider_market::{BuyerPolicy, Market, Offer, Request};
    use dreggference_wire::{pool5::pool5_scope, pool5_payword::ShieldedPayWordPayer};

    pub(super) struct Job {
        tender: FullPassTender,
        award: Award,
        ask: SignedOffer,
        terms: Pool5PayWordChannelTerms,
        secret: Digest,
        leaf: Digest,
    }

    impl Job {
        pub(super) fn new(obs: Observation<'_>, key: &ReceiptPqKey, buyer: u8) -> Self {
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
            .sign(crate::service_offer::fixture_standing(), *key.pk(), |m, c| key.sign_message(m, c))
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
        pub(super) fn proposal(&self, activate_before: u64) -> Proposal<'_> {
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
        pub(super) fn observed(&self, slot: u64) -> LiveLease {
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
        let held_snapshot = std::fs::read(&file).unwrap();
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
        let hold = Reservation {
            operator: [1; 32],
            offer: next.offer,
            terms: next.terms,
            leaf: next.leaf,
            activate_before: next.activate_before,
        };
        next.award
            .plan
            .verify_reservations(&[hold], &[ack], 515)
            .unwrap();
        assert!(next
            .award
            .plan
            .verify_reservations(&[hold], &[ack], 520)
            .is_err());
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
        let before_payment = std::fs::read(&journal).unwrap();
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
        assert!(queue
            .activate_prepared(&next, at(515), &ack, &funded, &journal, tip.tick + 1)
            .is_err());
        let active = queue
            .activate_prepared(&next, at(515), &ack, &funded, &journal, tip.tick)
            .unwrap();
        assert_eq!(active.request_id(), [12; 32]);
        assert!(queue.activate(&next, at(515), &ack, &funded).is_err());
        let active_pin = queue.snapshot_pin().unwrap();
        drop(queue);
        let mut queue = Queue::resume_pinned(&file, &signer, 1, 25, active_pin).unwrap();
        // Expiry frees an unused hold. It never evicts an active worker.
        assert!(queue.reserve(&a.proposal(530), at(520)).is_err());
        let mut jobs = queue.active().unwrap();
        assert_eq!(jobs.len(), 1);
        assert!(jobs[0]
            .recover(|_| Ok((b.observed(514), journal.clone())))
            .is_err());
        // The activation deadline has passed. Only the existing lease
        // can reopen and only at the current operator-observed bank.
        assert!(queue
            .recover_active(&first, at(520), 0, |_| panic!("wrong reservation"))
            .is_err());
        assert!(queue
            .recover_active(&next, at(520), tip.tick, |_| Ok((
                b.observed(519),
                journal.clone()
            )))
            .is_err());
        assert!(queue
            .recover_active(&next, at(520), tip.tick + 1, |_| Ok((
                b.observed(520),
                journal.clone()
            )))
            .is_err());
        #[cfg(feature = "litesvm-harness")]
        {
            assert_eq!(tip.tick, 1);
            let stale = dir.path().join("stale-journal");
            std::fs::write(&stale, before_payment).unwrap();
            assert!(queue
                .recover_active(&next, at(520), 0, |_| panic!("regressed tick"))
                .is_err());
            assert!(queue
                .recover_active(&next, at(520), tip.tick, |_| Ok((b.observed(520), stale)))
                .is_err());
        }
        let mut recovered = queue
            .recover_active(&next, at(520), tip.tick, |id| {
                assert_eq!(id, locator);
                Ok((b.observed(520), journal.clone()))
            })
            .unwrap();
        assert_eq!(recovered.voucher(), tip);
        assert!(recovered.offer(520).is_err());
        drop(recovered);
        assert!(queue.reserve(&a.proposal(530), at(520)).is_err());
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
        assert!(queue
            .recover_active(&next, at(522), tip.tick, |_| panic!("completed lease"))
            .is_err());
        let finished = std::fs::read(&file).unwrap();
        let finished_pin = queue.snapshot_pin().unwrap();
        assert_ne!(active_pin, finished_pin);
        // Replacing a valid queue with its earlier image, while open
        // or across restart, must not admit a competitor or undo a finish.
        std::fs::write(&file, &held_snapshot).unwrap();
        assert!(queue.reserve(&a.proposal(530), at(522)).is_err());
        drop(queue);
        assert!(Queue::resume_pinned(&file, &signer, 1, 25, finished_pin).is_err());
        std::fs::write(&file, finished).unwrap();
        assert!(Queue::resume_pinned(&file, &signer, 1, 25, active_pin).is_err());
        let mut queue = Queue::resume_pinned(&file, &signer, 1, 25, finished_pin).unwrap();
        let compact = queue.read().unwrap();
        assert!(compact.entries.is_empty());
        assert_eq!(compact.finished.len(), 1);
        assert_eq!(compact.slot, 522);
        assert!(queue.reserve(&b.proposal(530), at(522)).is_err());
        assert!(queue.reserve(&a.proposal(530), at(520)).is_err());
        queue.reserve(&a.proposal(530), at(522)).unwrap();
        assert!(queue.load(600).unwrap().finished.is_empty());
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
