//! Exclusive admission for a serial, independently pinned Unix operator.
//! The listener owns the private state directory lock for this object's
//! lifetime. Publish a signed acceptance only after hold succeeds. A lost
//! response preserves the hold; a disconnect preserves the active job.
//!
//! FullPassTender's discovery queue additionally validates a live chain
//! roster. Here the buyer pins the key directly. Reuse the signed SDK
//! reservation statement and the queue's replay bound.
//!
//! Time is the operator's network clock, passed in by the listener. A hold is
//! taken only before the reservation's `activate_before`. A hold that was
//! never activated by then is released, and its replay pair is kept. A replay
//! pair is kept until the tender deadline, which is also the channel expiry:
//! from that slot on the same leaf can never be reserved or admitted again,
//! so the pair is dropped and its place in the bound is free. Under a manual
//! clock that is never told a later slot nothing expires, and the book fails
//! closed at the bound as before.
use dreggference_node::market_network::Schedule;
use dreggference_node::paid_service::unix::funding_peer::{self, Observation};
use dreggference_node::worker_discovery::full_pass::queue::RETAINED_PER_SLOT;
use dreggference_sdk::dreggfi_router::local_market::LocalMarket;
use dreggference_sdk::provider_market::ReservationRequest;
use dreggference_wire::pool5::pool5_nullifier;
use dreggference_wire::receipt::sha256;
use serde::{Deserialize, Serialize};
use std::{
    fs::File,
    io::{Read, Write},
    path::{Path, PathBuf},
};
use tempfile::NamedTempFile;

type Word = [u8; 32];
const DOMAIN: &[u8] = b"dreggference/local-capacity/v2";
const FILE: &str = "capacity.v2";

#[derive(Serialize, Deserialize, PartialEq, Eq, Clone, Copy)]
struct Ticket {
    request: Word,
    leaf: Word,
    digest: Word,
    /// Exclusive slot by which the funded reservation must be activated.
    activate_before: u64,
    /// The tender deadline and channel expiry.
    deadline: u64,
}

#[derive(Serialize, Deserialize, Clone)]
struct State {
    owner: Word,
    current: Option<(Ticket, Option<Observation>)>, // funded once admitted
    /// Request, leaf and the deadline until which the pair refuses replay.
    retired: Vec<(Word, Word, u64)>,
}

pub(super) struct Capacity {
    file: PathBuf,
    state: State,
    uncertain: bool,
    schedule: Schedule,
}

// Written before the reservation RPC and held until publication. An
// abandoned attempt is reclaimable only under BOTH this lock and the
// authoritative market lock. Deleting an order never releases capacity.
fn guard_path(root: &Path, leaf: Word) -> PathBuf {
    root.join(format!("funding-{}", bs58::encode(leaf).into_string()))
}

pub(super) fn funding_guard(leaf: Word) -> Result<Option<File>, String> {
    std::env::var_os("DREGG_MARKET_ROOT")
        .map(|root| new_guard(Path::new(&root), leaf).map_err(|e| e.to_string()))
        .transpose()
}

fn new_guard(root: &Path, leaf: Word) -> super::Result<File> {
    use std::os::unix::fs::OpenOptionsExt;
    if !root.try_exists()? {
        drop(LocalMarket::open(root)?);
    }
    let guard = File::options()
        .write(true)
        .create_new(true)
        .mode(0o600)
        .open(guard_path(root, leaf))?;
    guard.try_lock()?;
    guard.sync_all()?;
    File::open(root)?.sync_all()?;
    Ok(guard)
}

fn locator(leaf: Word) -> String {
    format!(".funding-order-{}", bs58::encode(leaf).into_string())
}

// A locator is a hint only. The operator independently checks the opening,
// the ordered funding pin and the exact spend. It never reads order.json,
// the user's prompt, a wallet key or the buyer checkpoint.
pub(super) fn index_order(dir: &Path, reservation: &ReservationRequest) -> super::Result<()> {
    if std::env::var_os("DREGG_MARKET_ROOT").is_none() {
        return Ok(());
    }
    index(dir, reservation)
}

fn index(dir: &Path, r: &ReservationRequest) -> super::Result<()> {
    super::resident::validate_dir(dir)?;
    let parent = dir
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let key = locator(r.leaf);
    let name = dir
        .file_name()
        .and_then(|p| p.to_str())
        .ok_or("invalid funding locator")?;
    let bytes = [
        r.terms.max_ticks.to_le_bytes().as_slice(),
        &r.terms.unit_price.to_le_bytes(),
        &r.terms.expiry_slot.to_le_bytes(),
        name.as_bytes(),
    ]
    .concat();
    let path = parent.join(&key);
    if path.try_exists()? {
        if read_exact_size(&path, bytes.len())? != bytes {
            return Err("conflicting funding locator".into());
        }
        return Ok(());
    }
    super::close::retain(parent, &key, &bytes)
}

fn read_exact_size(path: &Path, size: usize) -> super::Result<Vec<u8>> {
    let meta = path.symlink_metadata()?;
    if !meta.is_file() || meta.len() != size as u64 {
        return Err("invalid funding metadata".into());
    }
    let mut data = vec![0; size];
    File::open(path)?.read_exact(&mut data)?;
    Ok(data)
}

fn spent(market: &LocalMarket, ledger_root: &Path, leaf: Word) -> super::Result<bool> {
    let path = ledger_root.join(locator(leaf));
    if !path.try_exists()? {
        return Ok(false);
    }
    let n = usize::try_from(path.symlink_metadata()?.len())?;
    if !(25..=124).contains(&n) {
        return Err("invalid funding locator".into());
    }
    let data = read_exact_size(&path, n)?;
    let id = std::str::from_utf8(&data[24..])?;
    // Validate the entire component before joining the trusted root.
    if Path::new(id).file_name().and_then(|n| n.to_str()) != Some(id) {
        return Err("invalid funding component".into());
    }
    let dir = ledger_root.join(id);
    super::resident::validate_dir(&dir)?;
    // A crash after host.commit can precede publication of funded.pin.
    // The earlier candidate pin is usable only if ordered by this host.
    let head = dir.join("market.pin");
    let head = if head.try_exists()? {
        head
    } else {
        dir.join("funded.pin")
    };
    if !head.try_exists()? {
        return Ok(false);
    }
    let pin = read_exact_size(&head, 32)?.as_slice().try_into()?;
    if !market.contains(pin)? {
        return Ok(false);
    }
    let (o, terms) = super::codec::read_opening(
        &dir,
        u64::from_le_bytes(data[0..8].try_into()?),
        u64::from_le_bytes(data[8..16].try_into()?),
        u64::from_le_bytes(data[16..24].try_into()?),
    )?;
    let amount = terms
        .registered_amount()
        .map_err(|_| "invalid reservation amount")?;
    let channel = terms.channel_note(super::quote(), amount, &o.secret, o.salt);
    let idx = u64::from(o.index);
    let nf = pool5_nullifier(&terms.channel_key(&o.secret), &leaf, idx, &o.scope);
    if !market
        .pool()
        .is_some_and(|pool| pool.is_nullifier_spent(&nf))
    {
        return Ok(false);
    }
    let funded = market.snapshot(pin)?;
    if funded.current_root() != o.root
        || funded.pool_scope() != o.scope
        || funded.live_payword_leaf(&terms, &channel, idx, &o.secret) != Some(leaf)
    {
        return Err("funding locator differs from held leaf".into());
    }
    // The authoritative nullifier closes the lease for both timeout
    // and worker collection, regardless of unrelated later appends.
    Ok(true)
}

impl Capacity {
    /// Run only between connections under the serial operator lock. A
    /// missing FINISH does not keep a spent lease active indefinitely.
    pub(super) fn reconcile(&mut self, ledger_root: &Path) -> Result<bool, String> {
        if self.uncertain {
            return Err("reopen operator after uncertain reservation write".into());
        }
        if super::pool5::deployment().is_some() {
            // An active lease ends when its channel's nullifier exists on
            // chain. An unactivated hold ends at its window ([`Self::expire`]).
            let Some((ticket, Some(obs))) = self.state.current else {
                return Ok(false);
            };
            if !super::pool5::spent(&obs).map_err(|e| e.to_string())? {
                return Ok(false);
            }
            self.retire(ticket)?;
            return Ok(true);
        }
        if let Some(peer) = std::env::var_os("DREGG_FUNDING_PEER") {
            let Some((ticket, observed)) = self.state.current else {
                return Ok(false);
            };
            let peer = Path::new(&peer);
            // Before activation the ticket has no verified nullifier. Only
            // the pinned host can attest that the funding writer has gone
            // and the proposed leaf never entered its ordered history.
            let released = match observed {
                Some(obs) => funding_peer::observe(peer, &obs)?,
                None => funding_peer::abandoned(peer, ticket.leaf)?,
            };
            if !released {
                return Ok(false);
            }
            self.retire(ticket)?;
            return Ok(true);
        }
        let Some(root) = std::env::var_os("DREGG_MARKET_ROOT") else {
            return Ok(false);
        };
        self.reconcile_at(ledger_root, Path::new(&root))
            .map_err(|e| e.to_string())
    }

    fn reconcile_at(&mut self, ledger_root: &Path, root: &Path) -> super::Result<bool> {
        if self.uncertain {
            return Err("reopen operator after uncertain reservation write".into());
        }
        let Some((ticket, active)) = self.state.current else {
            return Ok(false);
        };
        let guard_path = guard_path(root, ticket.leaf);
        let guard = if active.is_none() && guard_path.try_exists()? {
            let f = File::options().write(true).open(&guard_path)?;
            match f.try_lock() {
                Ok(()) => Some(f),
                Err(std::fs::TryLockError::WouldBlock) => return Ok(false),
                Err(e) => return Err(e.into()),
            }
        } else {
            None
        };
        if active.is_none()
            && guard.is_none()
            && !ledger_root.join(locator(ticket.leaf)).try_exists()?
        {
            return Ok(false);
        }
        let market = LocalMarket::open(root)?;
        if let Some(obs) = active {
            let current = market.pool().ok_or("missing ordered market")?;
            if !market.contains(obs.pin)?
                || current.pool_scope() != obs.scope
                || current.leaf_commitment(obs.index) != Some(ticket.leaf)
            {
                return Err("operator admission differs from ordered funding".into());
            }
            if !current.is_nullifier_spent(&obs.nf) {
                return Ok(false);
            }
            self.retire(ticket)?;
            return Ok(true);
        }
        let abandoned = guard.is_some()
            && market.pool().is_none_or(|p| {
                !(0..p.tree().len()).any(|i| p.leaf_commitment(i.into()) == Some(ticket.leaf))
            });
        if !abandoned && !spent(&market, ledger_root, ticket.leaf)? {
            return Ok(false);
        }
        self.retire(ticket)?;
        Ok(true)
    }

    pub(super) fn open(
        dir: &Path,
        operator: Word,
        restart: bool,
        schedule: Schedule,
    ) -> Result<Self, String> {
        if operator == [0; 32] {
            return Err("missing operator key".into());
        }
        let file = dir.join(FILE);
        let state = if restart {
            let mut bytes = Vec::new();
            File::open(&file)
                .and_then(|f| {
                    f.take((RETAINED_PER_SLOT * 72 + 512) as u64)
                        .read_to_end(&mut bytes)
                })
                .map_err(|e| format!("cannot reopen operator capacity: {e}"))?;
            // Detect a damaged private snapshot before interpreting a phase or
            // sequence length. The directory owner remains the rollback authority.
            let (checksum, body) = bytes.split_at_checked(32).ok_or("short capacity record")?;
            if sha256(&[DOMAIN, body]).as_slice() != checksum {
                return Err("damaged capacity record".into());
            }
            let state: State = bincode::deserialize(body).map_err(|_| "invalid capacity record")?;
            if state.owner != operator
                || state.retired.len() + usize::from(state.current.is_some()) > RETAINED_PER_SLOT
                || bincode::serialize(&state)
                    .map_err(|e| e.to_string())?
                    .as_slice()
                    != body
            {
                return Err("wrong operator or invalid capacity snapshot".into());
            }
            state
        } else {
            State {
                owner: operator,
                current: None,
                retired: Vec::new(),
            }
        };
        let mut cap = Self {
            file,
            state,
            uncertain: false,
            schedule,
        };
        if !restart {
            cap.commit(cap.state.clone(), true)?;
        }
        Ok(cap)
    }

    fn commit(&mut self, next: State, initial: bool) -> Result<(), String> {
        let dir = self.file.parent().ok_or("missing capacity directory")?;
        let mut tmp = NamedTempFile::new_in(dir).map_err(|e| e.to_string())?;
        let bytes = bincode::serialize(&next).map_err(|e| e.to_string())?;
        tmp.write_all(&sha256(&[DOMAIN, &bytes]))
            .and_then(|_| tmp.write_all(&bytes))
            .and_then(|_| tmp.as_file().sync_all())
            .map_err(|e| e.to_string())?;
        // A failed directory sync after publication must never re-offer
        // the slot based on stale in-memory state. Reopen it first.
        self.uncertain = true;
        if initial {
            tmp.persist_noclobber(&self.file)
                .map_err(|e| e.to_string())?;
        } else {
            tmp.persist(&self.file).map_err(|e| e.to_string())?;
        }
        File::open(dir)
            .and_then(|d| d.sync_all())
            .map_err(|e| e.to_string())?;
        self.state = next;
        self.uncertain = false;
        Ok(())
    }

    /// The reservation as the operator signs it, checked at slot `at`: the
    /// operator's clock for a new hold, and the reservation's own acceptance
    /// slot when a held or active reservation is presented again.
    fn ticket(&self, r: &ReservationRequest, at: u64) -> Result<Ticket, String> {
        if self.uncertain {
            return Err("reopen operator after uncertain reservation write".into());
        }
        if r.operator != self.state.owner
            || r.index != 0
            || r.plan.leases.len() != 1
            || r.plan.leases[0].key_hash != self.state.owner
        {
            return Err("different operator or split allocation".into());
        }
        r.plan.check_terms(&[r.terms]).map_err(|e| e.to_string())?;
        let digest = r
            .plan
            .reservation_digest(0, &r.reservation(), at)
            .map_err(|e| e.to_string())?;
        Ok(Ticket {
            request: r.plan.request.id,
            leaf: r.leaf,
            digest,
            activate_before: r.activate_before,
            deadline: r.plan.request.deadline,
        })
    }

    fn retained(&self, r: &ReservationRequest) -> Result<Ticket, String> {
        self.ticket(r, self.schedule.accepted_at(r.offer.offer.ready_at))
    }

    /// Apply the operator's clock to the book. Returns whether it changed.
    pub(super) fn expire(&mut self, now: u64) -> Result<bool, String> {
        if self.uncertain {
            return Err("reopen operator after uncertain reservation write".into());
        }
        let mut next = self.state.clone();
        match next.current {
            // Never activated in its window. No later slot can activate it.
            Some((ticket, None)) if now >= ticket.activate_before => {
                next.current = None;
                next.retired
                    .push((ticket.request, ticket.leaf, ticket.deadline));
            }
            // The channel has expired. Nothing more can be served on it.
            Some((ticket, Some(_))) if now >= ticket.deadline => next.current = None,
            _ => {}
        }
        next.retired.retain(|&(_, _, deadline)| deadline > now);
        if next.current == self.state.current && next.retired.len() == self.state.retired.len() {
            return Ok(false);
        }
        self.commit(next, false)?;
        Ok(true)
    }

    // Each completion retires one replay identifier pair. A current
    // reservation can still complete, so count it toward the job target.
    // Abandonment also consumes a pair without completing a job.
    pub(super) fn remaining_jobs(&self) -> usize {
        RETAINED_PER_SLOT - self.state.retired.len()
    }

    pub(super) fn check_jobs(&self, requested: usize) -> Result<(), String> {
        if self.uncertain {
            return Err("reopen operator after uncertain reservation write".into());
        }
        let remaining = self.remaining_jobs();
        if requested > remaining {
            return Err(format!(
                "operator replay capacity cannot cover {requested} more jobs, {remaining} remaining of {RETAINED_PER_SLOT}"
            ));
        }
        Ok(())
    }

    pub(super) fn available(&self) -> bool {
        !self.uncertain && self.state.current.is_none() && self.remaining_jobs() > 0
    }

    /// Hold capacity for a reservation that reaches the operator at `now`.
    /// The signed statement refuses one that arrives at or after its
    /// `activate_before` or the tender deadline.
    pub(super) fn hold(&mut self, r: &ReservationRequest, now: u64) -> Result<Word, String> {
        self.expire(now)?;
        let ticket = self.ticket(r, now)?;
        if self.state.current == Some((ticket, None)) {
            return Ok(ticket.digest);
        }
        self.check_jobs(1)?;
        if !self.available()
            || self
                .state
                .retired
                .iter()
                .any(|&(id, leaf, _)| id == ticket.request || leaf == ticket.leaf)
        {
            return Err("provider busy or reservation previously closed".into());
        }
        let mut next = self.state.clone();
        next.current = Some((ticket, None));
        self.commit(next, false)?;
        Ok(ticket.digest)
    }

    /// Call only after funding observation and authentication. The first
    /// activation must reach the operator before `activate_before`. The same
    /// active lease may reconnect later to recover its original journal.
    pub(super) fn activate_funded(
        &mut self,
        r: &ReservationRequest,
        observed: Observation,
        now: u64,
    ) -> Result<(), String> {
        let ticket = self.retained(r)?;
        if observed.leaf != ticket.leaf
            || observed.scope != r.plan.request.scope
            || observed.asset != r.plan.request.asset
            || observed.amount != r.plan.reserved
            || observed.pin == [0; 32]
            || observed.nf == [0; 32]
            || observed.index >= 1 << 24
        {
            return Err("funding observation differs from reservation".into());
        }
        match self.state.current {
            Some((current, None)) if current == ticket => {
                if now >= ticket.activate_before {
                    return Err("funded reservation arrived after its activation window".into());
                }
                let mut next = self.state.clone();
                next.current = Some((ticket, Some(observed)));
                self.commit(next, false)
            }
            Some((current, Some(old))) if current == ticket && old == observed => Ok(()),
            _ => Err("missing or conflicting operator reservation".into()),
        }
    }

    pub(super) fn finish(&mut self, r: &ReservationRequest) -> Result<(), String> {
        self.release(r, true)
    }

    /// Local wallet coordination only. The caller must independently
    /// establish abandonment before funding. A missing socket reply or
    /// missing file is never a reason to cancel.
    #[allow(dead_code)]
    pub(super) fn cancel(&mut self, r: &ReservationRequest) -> Result<(), String> {
        self.release(r, false)
    }

    fn release(&mut self, r: &ReservationRequest, active: bool) -> Result<(), String> {
        let ticket = self.retained(r)?;
        if self.state.current.map(|(held, obs)| (held, obs.is_some())) != Some((ticket, active)) {
            return Err("reservation identity or phase differs".into());
        }
        self.retire(ticket)
    }

    fn retire(&mut self, ticket: Ticket) -> Result<(), String> {
        let mut next = self.state.clone();
        next.current = None;
        next.retired
            .push((ticket.request, ticket.leaf, ticket.deadline));
        self.commit(next, false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_node::receipt_pq::ReceiptPqKey;
    use dreggference_sdk::provider_market::{
        BuyerPolicy, Market, Offer, Request, Reservation, WorkerPin, RESERVATION_DOMAIN,
    };
    use dreggference_wire::pool5_payword::Pool5PayWordChannelTerms;
    use std::fs;

    const SLOT: u64 = 20;
    fn workshop() -> Schedule {
        dreggference_node::market_network::Deployment::workshop().schedule
    }

    fn order(key: &ReceiptPqKey, id: u8, leaf: u8) -> ReservationRequest {
        let terms =
            Pool5PayWordChannelTerms::open_from_seed(&[leaf; 32], 2, 2, 500, [7; 32], [6; 32])
                .unwrap();
        proposal(
            key,
            id,
            [4; 32],
            terms,
            terms
                .channel_note(super::super::quote(), 4, &[8; 32], [9; 24])
                .commitment(),
        )
    }

    fn proposal(
        key: &ReceiptPqKey,
        id: u8,
        scope: Word,
        terms: Pool5PayWordChannelTerms,
        leaf: Word,
    ) -> ReservationRequest {
        let request = Request {
            id: [id; 32],
            model_plan: [2; 32],
            policy: [3; 32],
            scope,
            asset: super::super::quote(),
            buyer: terms.payer_refund_owner_root,
            deadline: 500,
        };
        let payee = terms.payee_owner_root;
        let bid = Offer {
            request,
            payee,
            unit_price: 2,
            capacity: 5,
            ready_at: SLOT,
            slots_per_tick: 1,
        }
        .sign(
            dreggference_node::market_authority::workshop_standing(
                [5; 32],
                dreggference_node::market_authority::local_endpoint("/operator.sock").unwrap(),
            ),
            *key.pk(),
            |m, c| key.sign_message(m, c),
        )
        .unwrap();
        let policy = BuyerPolicy {
            ticks: 2,
            cap: 4,
            max_price: 2,
            incumbent: None,
            switch_cost: 0,
        };
        let plan = Market::default()
            .award(
                &request,
                &policy,
                &[WorkerPin {
                    key_hash: key.pk_hash(),
                    payee,
                }],
                std::slice::from_ref(&bid),
                SLOT,
            )
            .unwrap();
        ReservationRequest::new(
            &plan,
            0,
            Reservation {
                operator: key.pk_hash(),
                offer: &bid,
                terms,
                leaf,
                activate_before: SLOT + 1,
            },
        )
        .unwrap()
    }

    fn observation(r: &ReservationRequest) -> Observation {
        Observation {
            pin: [23; 32],
            scope: r.plan.request.scope,
            asset: r.plan.request.asset,
            leaf: r.leaf,
            index: 2,
            nf: [33; 32],
            amount: r.plan.reserved,
        }
    }

    #[test]
    fn replay_capacity_survives_restart_and_counts_abandonment() {
        let dir = tempfile::tempdir().unwrap();
        let key = ReceiptPqKey::from_xi(&[99; 32]);
        let open = |resume| Capacity::open(dir.path(), key.pk_hash(), resume, workshop()).unwrap();
        let mut cap = open(false);
        cap.check_jobs(RETAINED_PER_SLOT).unwrap();
        assert!(cap.check_jobs(RETAINED_PER_SLOT + 1).is_err());
        // Seed the history without hundreds of unrelated signer and fsync calls.
        let mut state = cap.state.clone();
        for i in 1..RETAINED_PER_SLOT {
            let mut id = [0; 32];
            id[..8].copy_from_slice(&(i as u64).to_le_bytes());
            let mut leaf = id;
            leaf[31] = 1;
            state.retired.push((id, leaf, 500));
        }
        cap.commit(state, false).unwrap();
        let last = order(&key, 11, 12);
        cap.hold(&last, SLOT).unwrap();
        drop(cap);
        let mut cap = open(true);
        assert!(!cap.available());
        cap.check_jobs(1).unwrap();
        assert!(cap.check_jobs(2).is_err());
        cap.hold(&last, SLOT).unwrap();
        cap.cancel(&last).unwrap();
        assert!(cap.check_jobs(1).is_err());
        drop(cap);
        let mut cap = open(true);
        assert_eq!(cap.remaining_jobs(), 0);
        assert!(!cap.available());
        cap.check_jobs(0).unwrap();
        assert!(cap.hold(&last, SLOT).is_err());
        assert!(cap
            .hold(&order(&key, 13, 14), SLOT)
            .unwrap_err()
            .contains("replay capacity"));
    }

    #[test]
    fn lost_hold_reply_and_active_disconnect_keep_the_original_reservation() {
        let dir = tempfile::tempdir().unwrap();
        let key = ReceiptPqKey::from_xi(&[99; 32]);
        let open = |resume| Capacity::open(dir.path(), key.pk_hash(), resume, workshop()).unwrap();
        let mut first = open(false);
        let a = order(&key, 11, 12);
        let b = order(&key, 13, 14);
        assert!(first.available());
        assert!(first.activate_funded(&a, observation(&a), SLOT).is_err());
        first.hold(&a, SLOT).unwrap();
        let receipt = key
            .sign_message(&first.ticket(&a, SLOT).unwrap().digest, RESERVATION_DOMAIN)
            .unwrap();
        drop(first);
        // The acceptance was lost before delivery. The same proposal
        // can recover the original deterministic signature.
        let mut resumed = open(true);
        assert!(!resumed.available());
        assert!(resumed.hold(&b, SLOT).is_err());
        assert!(resumed.hold(&order(&key, 11, 14), SLOT).is_err());
        resumed.hold(&a, SLOT).unwrap();
        let retry = key
            .sign_message(&resumed.ticket(&a, SLOT).unwrap().digest, RESERVATION_DOMAIN)
            .unwrap();
        assert_eq!(receipt, retry);
        a.plan
            .verify_reservations(&[a.reservation()], &[retry], SLOT)
            .unwrap();
        assert!(resumed.finish(&a).is_err());
        assert!(resumed.activate_funded(&b, observation(&b), SLOT).is_err());
        resumed.activate_funded(&a, observation(&a), SLOT).unwrap();
        drop(resumed);
        let mut active = open(true);
        assert!(active.cancel(&a).is_err());
        assert!(active.hold(&b, SLOT).is_err());
        assert!(active.finish(&b).is_err());
        let mut wrong = observation(&a);
        wrong.nf[0] ^= 1;
        assert!(active.activate_funded(&a, wrong, SLOT).is_err());
        active.activate_funded(&a, observation(&a), SLOT).unwrap();
        active.finish(&a).unwrap();
        drop(active);
        let mut next = open(true);
        assert!(next.available());
        assert!(next.hold(&a, SLOT).is_err());
        assert!(next.hold(&order(&key, 11, 14), SLOT).is_err());
        assert!(next.hold(&order(&key, 13, 12), SLOT).is_err());
        next.hold(&b, SLOT).unwrap();
        next.cancel(&b).unwrap();
        assert!(next.available());
        assert!(next.activate_funded(&b, observation(&b), SLOT).is_err());
        assert!(next.hold(&b, SLOT).is_err());
    }

    #[test]
    fn restart_refuses_missing_changed_and_wrong_owner_state() {
        let dir = tempfile::tempdir().unwrap();
        let owner = [23; 32];
        assert!(Capacity::open(dir.path(), owner, true, workshop()).is_err());
        let cap = Capacity::open(dir.path(), owner, false, workshop()).unwrap();
        let path = cap.file.clone();
        drop(cap);
        assert!(Capacity::open(dir.path(), owner, false, workshop()).is_err());
        assert!(Capacity::open(dir.path(), [24; 32], true, workshop()).is_err());
        let mut bytes = fs::read(&path).unwrap();
        bytes[0] ^= 1;
        fs::write(&path, &bytes).unwrap();
        assert!(Capacity::open(dir.path(), owner, true, workshop()).is_err());
        bytes[0] ^= 1;
        bytes.push(0);
        fs::write(&path, bytes).unwrap();
        assert!(Capacity::open(dir.path(), owner, true, workshop()).is_err());
    }

    #[test]
    fn missing_or_busy_guard_never_releases_a_hold() -> super::super::Result<()> {
        let tmp = tempfile::tempdir()?;
        let key = ReceiptPqKey::from_xi(&[35; 32]);
        let proposal = order(&key, 43, 14);
        let mut capacity = Capacity::open(tmp.path(), key.pk_hash(), false, workshop())?;
        let market = tmp.path().join("market");
        capacity.hold(&proposal, SLOT)?;
        assert!(!capacity.reconcile_at(tmp.path(), &market)?);
        let guard = new_guard(&market, proposal.leaf)?;
        assert!(new_guard(&market, proposal.leaf).is_err());
        assert!(!capacity.reconcile_at(tmp.path(), &market)?);
        assert!(!capacity.available());
        drop(guard);
        assert!(capacity.reconcile_at(tmp.path(), &market)?);
        assert!(capacity.available());
        assert!(capacity.hold(&proposal, SLOT).is_err());
        let next = order(&key, 44, 15);
        let guard = new_guard(&market, next.leaf)?;
        capacity.hold(&next, SLOT)?;
        capacity.activate_funded(&next, observation(&next), SLOT)?;
        drop(guard);
        assert!(capacity.reconcile_at(tmp.path(), &market).is_err());
        assert!(!capacity.available());
        Ok(())
    }

    #[test]
    fn only_committed_refund_or_collection_releases_a_funded_booking() -> super::super::Result<()> {
        use super::super::{close, codec, escrow, tier, quote};
        use dreggference_wire::pool5::DrgPool5Note;
        let tmp = tempfile::tempdir()?;
        let root = tmp.path().join("market");
        let dir = tmp.path().join("order");
        fs::create_dir(&dir)?;
        let key = ReceiptPqKey::from_xi(&[37; 32]);
        let (pool, delivery) = escrow::auction()?;
        let scope = pool.pool_scope();
        let mut payer = dreggference_wire::pool5_payword::ShieldedPayWordPayer::new(
            [35; 32],
            scope,
            2,
            2,
            500,
            escrow::worker_root()?,
            escrow::buyer_root()?,
        )
        .unwrap();
        let terms = *payer.terms();
        let bank = escrow::fund(pool, delivery, terms)?;
        let r = proposal(&key, 30, scope, terms, bank.leaf);
        let guard = new_guard(&root, r.leaf)?;
        let mut cap = Capacity::open(tmp.path(), key.pk_hash(), false, workshop())?;
        cap.hold(&r, SLOT)?;
        codec::provision(&dir, bank.opening()?, terms)?;
        let pin = LocalMarket::open(&root)?.commit(bank.funded_pool().clone())?;
        // Exercise a lost post-commit publication. Only the candidate and
        // independently ordered market checkpoint survived.
        close::retain(&dir, "market.pin", &pin)?;
        index(&dir, &r)?;
        index(&dir, &r)?;
        assert!(index(&tmp.path().join("other"), &r).is_err());
        drop(guard);
        // Unlocked marker with a committed funding leaf is not abandonment.
        assert!(!cap.reconcile_at(tmp.path(), &root)?);
        let o = bank.opening()?;
        let admitted = Observation {
            pin,
            scope,
            asset: super::super::quote(),
            leaf: r.leaf,
            index: o.index.into(),
            nf: pool5_nullifier(
                &terms.channel_key(&o.secret),
                &r.leaf,
                o.index.into(),
                &scope,
            ),
            amount: r.plan.reserved,
        };
        // Same admission, different terminal path. The worker can collect
        // after the buyer paid but vanished before sending FINISH. Only the
        // operator state and ordered host survive; no buyer locator is needed.
        let paid = tmp.path().join("paid");
        fs::create_dir(&paid)?;
        let cold = paid.join("ledger");
        let mut snapshot = bank.funded_pool().clone();
        assert_eq!(LocalMarket::open(&cold)?.commit(snapshot.clone())?, pin);
        let mut worker = Capacity::open(&paid, key.pk_hash(), false, workshop())?;
        worker.hold(&r, SLOT)?;
        worker.activate_funded(&r, admitted, SLOT)?;
        drop(worker);
        let mut worker = Capacity::open(&paid, key.pk_hash(), true, workshop())?;
        let frame = payer.issue_tick(1).unwrap();
        let pay = bank.opening()?.prove(terms, 1, frame.preimage)?;
        snapshot
            .settle_payword(
                &pay.stmt,
                &pay.proof,
                tier(),
                450,
                [79; 32],
                [80; 32],
                pay.envelopes,
            )
            .map_err(|e| format!("{e:?}"))?;
        assert!(!worker.reconcile_at(&paid, &cold)?);
        LocalMarket::open(&cold)?.commit(snapshot)?;
        assert!(worker.reconcile_at(&paid, &cold)?);
        assert!(worker.hold(&r, SLOT).is_err());
        assert!(worker.available());
        let claim = o.prove(terms, 0, terms.pay_root)?;
        let mut host = bank.into_funded_pool();
        host.settle_payword(
            &claim.stmt,
            &claim.proof,
            tier(),
            500,
            [79; 32],
            [80; 32],
            claim.envelopes,
        )
        .map_err(|e| format!("{e:?}"))?;
        // An uncommitted candidate has no authority to reclaim a slot.
        assert!(!cap.reconcile_at(tmp.path(), &root)?);
        cap.activate_funded(&r, admitted, SLOT)?;
        drop(cap);
        let mut cap = Capacity::open(tmp.path(), key.pk_hash(), true, workshop())?;
        assert!(!cap.reconcile_at(tmp.path(), &root)?);
        let mut market = LocalMarket::open(&root)?;
        market.commit(host.clone())?;
        host.deposit_note(DrgPool5Note::standard(quote(), 8, [36; 32], [37; 24]))
            .map_err(|e| format!("{e:?}"))?;
        market.commit(host)?;
        drop(market);
        assert!(cap.reconcile_at(tmp.path(), &root)?);
        assert!(cap.available());
        assert!(cap.hold(&r, SLOT).is_err());
        Ok(())
    }
}
