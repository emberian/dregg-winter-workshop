// SPDX-License-Identifier: AGPL-3.0-or-later
//! One custody epoch per vault. The closing batch still runs with the outgoing keys. A finalized
//! OP_SETTLE installs its successor. Only the old window opener survives while late entries drain.
//! What is still in the inbox never keeps an epoch from closing: anybody can post there at any time.
//! A member that was away over several turns goes to the epoch that L1 is in at once, and one that
//! starts again begins there.
//!
//! The public seed of the window setup binds the other public keys. In particular a different
//! flow deal, round tree or registered slab cannot use the same SSQROT01 opening. No extra vault
//! words are needed. Each seat keeps its own secrets. A follower needs only the public bundle.

use std::collections::VecDeque;
use std::os::unix::fs::MetadataExt as _;
use std::path::PathBuf;
use std::sync::Arc;

use panzk_zkvm::solana_squared::{
    flow_curve::{FlowEpochKey, FlowSeatSecret},
    flow_share_proof::FlowShareKeys,
    round_layer::{RoundBook, RoundKeys, RoundSetup},
    slot_encrypt::{
        GgmTicketMaster, GgmTicketVerdict, Hash, L1WindowEpoch, L1WindowSeatTree,
        Release, SingleUseTicketColumn, TicketSlab, l1_entry_header, l1_window_slab_ticket,
        open_l1_window_ticket,
    },
};
use zeroize::Zeroize;

use crate::anchor::{SealWire, Sealers, batch_seal};
use crate::inputs::Inputs;
use crate::book::{Assembled, DeskState, Env, PublicPart};
use crate::durable::forget;
use crate::l1::{L1Rpc, VaultClient, clean::{Frame, Head, Kind, Record, Rotation}};
use crate::quorum_seat::Quorum;
use crate::tickets::{self, Opening, Tickets};

/// Construct this from the roster and the public results of the deals, before the seats build
/// the window trees. Each member checks its own contributions before endorsing the successor.
#[derive(Clone)]
pub struct EpochKeys {
    pub committee: Quorum,
    pub members: Vec<Hash>,
    pub slab: TicketSlab,
    pub rounds: Arc<RoundKeys>,
    pub flow: FlowEpochKey,
    pub checks: FlowShareKeys,
}

impl EpochKeys {
    pub fn window_seed(&self) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("solana-squared/custody-window-setup/v1");
        let s = &self.slab;
        h.update(&self.rounds.setup.id).update(&self.committee.root()).update(self.members.as_flattened());
        h.update(&s.seed).update(&s.epoch.to_le_bytes()).update(&s.slab_id.to_le_bytes());
        h.update(&s.tickets.to_le_bytes()).update(&s.threshold.to_le_bytes()).update(s.roots.as_flattened());
        for (seat, root) in &self.rounds.roots {
            h.update(&seat.to_le_bytes()).update(root);
        }
        h.update(&self.flow.to_bytes()).update(&self.checks.to_bytes());
        h.finalize().into()
    }

    /// Check against the state *before* the closing batch. A word registering a slab in the
    /// closing batch itself cannot be used to change the successor after members lock it.
    /// Supports dynamic committee sizes `N_e -> N_{e+1}`, stake-weighted active quorums (where
    /// passive keyless stake has `0` voting weight), and Flow `Seating` up to `128` seats.
    pub fn bind(self, env: &Env, state: &DeskState, first: &Tickets, windows: L1WindowEpoch) -> Result<Epoch, String> {
        let (r, w) = (&self.rounds.setup, windows.keys());
        let epoch = w.epoch;
        let roster = state.seats.roster(env, epoch);
        let (n, f) = (roster.committee_size as usize, roster.fault_bound as usize);
        if epoch == u64::MAX || n < 4 || f >= n || self.members != state.seats.members(env, epoch) {
            return Err("custody keys for another roster".into());
        }
        // A producer network can have one header committee for the
        // lifetime of the ledger and several custody epochs within it.
        let schedule = env.seated.as_ref().ok_or("no custody schedule")?.shares;
        let numbers = schedule.numbers(epoch);
        let slots = u32::try_from(numbers.end - numbers.start).map_err(|_| "too many batches for round keys")?;
        let setup = RoundSetup::new(env.instance, epoch, n, f, numbers.start, slots, r.rounds).ok_or("invalid custody round schedule")?;
        let (stakes, passive) = state.seats.stakes_of(env, epoch);
        // Check the actual registered keys and their weights. Shape
        // alone says nothing about who can approve the next settlement.
        let committee_ok = state.seats.quorum(env, epoch).as_ref() == Some(&self.committee);
        if !committee_ok || r.id != setup.id || r.instance != env.instance
            || (r.epoch, r.n, r.f, r.first_seq, r.seqs) != (epoch, n, f, numbers.start, slots)
            || !self.rounds.roots.keys().copied().eq(0..n as u32)
            || w.roots.len() != n || w.threshold as usize != n - f
        {
            return Err("custody committee, window and round schedule disagree".into());
        }
        let deal = crate::flow_member::checked_deal(schedule, epoch, n, &stakes, passive, &self.flow, &self.checks)?;
        if stakes.is_empty() && self.flow.threshold_weight != u64::from(roster.quorum) {
            return Err("flow keys do not cover the custody epoch".into());
        }
        let tickets = first.first();
        let tickets = tickets.with(state.seats.later(env, &tickets.slab))?.unwrap_or(tickets);
        if tickets.given(epoch).next() != Some(&self.slab) || tickets.members_of(self.slab.slab_id) != Some(self.members.as_slice())
            || self.slab.tickets != env.slab_tickets || w.seed != self.window_seed()
        {
            return Err("window setup does not bind the active slab and keys".into());
        }
        Ok(Epoch { keys: self, tickets, windows, deal, local: None, files: vec![] })
    }
}

/// One member's material, moved into the epoch. Files must be dedicated to this generation:
/// never pass the long-lived seat identity or a seed reused by another generation.
pub struct Local {
    pub member: u32,
    pub tickets: tickets::Keys,
    pub rounds: RoundBook,
    pub flow: Vec<FlowSeatSecret>,
    pub master: GgmTicketMaster,
    pub tree: L1WindowSeatTree,
    pub files: Vec<PathBuf>,
}

pub struct Epoch {
    deal: crate::flow_member::CheckedDeal,
    pub(crate) keys: EpochKeys,
    pub(crate) tickets: Tickets,
    pub(crate) windows: L1WindowEpoch,
    files: Vec<SecretFile>,
    local: Option<Local>,
}

// A path can be reused or hard-linked. Never overwrite a different generation's file.
struct SecretFile {
    path: PathBuf,
    id: (u64, u64),
}

impl SecretFile {
    fn at(path: PathBuf) -> Result<Self, String> {
        let m = std::fs::symlink_metadata(&path).map_err(super::why)?;
        if !m.is_file() { return Err("epoch secret must be a regular file".into()) }
        Ok(Self { path, id: (m.dev(), m.ino()) })
    }

    fn same(&self, other: &Self) -> bool {
        self.id == other.id || self.path == other.path
    }

    fn erase(&self) -> Result<(), String> {
        match std::fs::symlink_metadata(&self.path) {
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(()),
            Err(e) => return Err(super::why(e)),
            Ok(m) if !m.is_file() || self.id != (m.dev(), m.ino()) => return Err("epoch secret file changed".into()),
            Ok(_) => {}
        }
        forget(&self.path).map_err(super::why)
    }
}

impl Epoch {
    pub fn keys(&self) -> &EpochKeys { &self.keys }
    pub fn tickets(&self) -> &Tickets { &self.tickets }
    pub fn windows(&self) -> &L1WindowEpoch { &self.windows }

    pub fn with_local(mut self, mut local: Local) -> Result<Self, String> {
        let i = local.member as usize;
        let checks = &self.keys.checks;
        let slab = &self.keys.slab;
        if self.local.is_some() || i >= self.keys.members.len() || local.master.member() != i || local.master.epoch() != self.number()
            || local.tree.member() != i || local.tree.root() != self.windows.keys().roots[i]
            || !local.flow.iter().map(|s| u32::from(s.seat)).eq(self.deal.seating.of(local.member))
            || (local.rounds.keys.setup.id, &local.rounds.keys.roots) != (self.keys.rounds.setup.id, &self.keys.rounds.roots)
            || self.keys.rounds.roots.get(&local.member) != Some(&local.rounds.seeds.root())
            || !local.tickets.has(slab.epoch) || local.tickets.differs(&self.tickets).is_some()
            || local.tickets.lacks(&self.tickets).is_some()
        {
            return Err("member secrets do not match the agreed custody keys".into());
        }
        for share in &local.flow {
            if !share.is_of(&self.keys.flow)
                || !share.share_prover(checks.first, checks.slots).map_err(crate::book::why)?.is_of(checks)
            {
                return Err("member Flow secrets do not match the custody keys".into());
            }
        }
        self.files = local.files.drain(..).map(SecretFile::at).collect::<Result<_, _>>()?;
        self.local = Some(local);
        Ok(self)
    }

    pub fn rotation(&self) -> Rotation {
        Rotation { committee: self.keys.committee.root(), epoch_key_hash: self.windows.key_hash() }
    }

    pub fn number(&self) -> u64 {
        self.windows.keys().epoch
    }

    /// Build the self-verifying [`crate::l1::clean::EpochKeyDescriptor`] for this timed epoch, pinned
    /// against `VaultV3.epoch_enc_key_hash` for persistence in certified batch ZODA payloads & `After` checkpoints.
    pub fn key_descriptor(&self, vault: Hash, seal_window_log2: u8) -> Result<crate::l1::clean::EpochKeyDescriptor, String> {
        crate::l1::clean::EpochKeyDescriptor::from_window_keys(vault, seal_window_log2, self.windows.keys())
    }

    fn shares(&self, other: &Epoch) -> bool {
        self.files.iter().any(|a| other.files.iter().any(|b| a.same(b)))
    }

    fn matches(&self, h: &Head) -> bool {
        self.number() == h.epoch && h.committee == self.keys.committee.root()
            && h.epoch_key_hash == self.windows.key_hash() && !h.frozen
            && self.windows.keys().seed == self.keys.window_seed()
    }
}

/// An epoch that is over. The exclusive watermark includes entries that landed between signing and settlement.
/// They can still be read, but no old member can issue a ticket, vote or open another flow sum.
struct Draining {
    until: u64,
    windows: L1WindowEpoch,
    opener: Option<(GgmTicketMaster, L1WindowSeatTree)>,
    files: Vec<SecretFile>,
}

impl Draining {
    /// `over`: the first epoch after it that is not. RoundBook and FlowSeatSecret zeroize their secrets on drop.
    fn new(e: Epoch, until: u64, over: u64) -> Self {
        let opener = e.local.map(|mut seat| {
            seat.tickets.forget(over);
            (seat.master, seat.tree)
        });
        Draining { until, windows: e.windows, opener, files: e.files }
    }
}

pub(crate) struct Custody {
    active: Epoch,
    // Keep the previous material on a failed observation. It must no
    // longer be used for new sums until finality matches again.
    flow_live: bool,
    /// The epochs after it, one after another. A node that is behind L1 has more than one.
    next: VecDeque<Epoch>,
    draining: Vec<Draining>,
}

impl Custody {
    fn window(&self, seq: u64, epoch: u64) -> Option<&L1WindowEpoch> {
        if self.active.number() == epoch {
            return Some(&self.active.windows);
        }
        self.draining.iter().find(|d| seq < d.until && d.windows.keys().epoch == epoch).map(|d| &d.windows)
    }

    fn drain(&mut self, consumed: u64) -> Result<(), String> {
        for d in self.draining.iter_mut().filter(|d| d.until <= consumed) {
            // Idempotent after an interrupted overwrite. Do not serve this opener again on error.
            d.opener = None;
            for file in &d.files {
                file.erase()?;
            }
        }
        self.draining.retain(|d| d.until > consumed);
        Ok(())
    }
}

impl Env {
    pub fn custody_epoch(&self) -> Option<&Epoch> {
        self.custody.as_ref().map(|c| &c.active)
    }

    /// The complete preimage was bound at installation. Check that the
    /// pool consumed by admission still names that same epoch at this
    /// logical number. No staged or draining keys are candidates.
    pub(crate) fn custody_flow_at(&self, seq: u64) -> Result<&FlowEpochKey, String> {
        let custody = self.custody.as_ref().filter(|c| c.flow_live)
            .ok_or("no finalized Flow deal for this custody epoch")?;
        let epoch = &custody.active;
        let pool = self.pool.as_ref().ok_or("no Flow pool")?;
        let key = pool.flow_key.as_ref().ok_or("no installed Flow key")?;
        let checks = pool.flow_checks.as_ref().ok_or("no installed Flow checks")?;
        if !checks.covers(seq) || pool.flow_seating.as_ref() != Some(&epoch.deal.seating)
            || self.seated.as_ref().is_none_or(|s| s.shares.epoch_of(seq) != epoch.number())
            || checks.epoch_ref(epoch.number(), key) != epoch.deal.epoch_ref
        {
            return Err("Flow deal differs from the installed custody epoch".into());
        }
        Ok(key)
    }

    pub fn custody_local(&mut self, seq: u64) -> Option<&mut Local> {
        let c = self.custody.as_mut()?;
        c.active.keys.checks.covers(seq).then_some(())?;
        c.active.local.as_mut()
    }

    pub fn draining_until(&self) -> Option<u64> {
        self.custody.as_ref()?.draining.iter().map(|d| d.until).max()
    }

    /// Begin in the epoch that L1 is in, the first or a later one: a node that starts again has its secrets from its files. `over` are the epochs before it whose files it still has. L1 says
    /// nothing of how far their entries go, so all that are in the inbox now may be theirs, and what is not needed for those is erased here.
    pub fn start_custody<R: L1Rpc>(&mut self, l1: &VaultClient<R>, epoch: Epoch, over: Vec<Epoch>) -> Result<(), String> {
        let (h, _) = l1.finalized_custody(None)?;
        if over.iter().any(|e| e.number() >= h.epoch || e.keys.rounds.setup.instance != self.instance || e.shares(&epoch)) {
            return Err("not the epochs before the vault's".into());
        }
        // The finalized hash selects a complete bound epoch. A settlement
        // count is not a logical header number. Check the latter at input
        // lock using the range authenticated by the bound preimage.
        if self.custody.is_some() || self.instance != l1.vault_address || !epoch.matches(&h)
            || epoch.keys.rounds.setup.instance != self.instance
        {
            return Err("custody keys differ from the finalized vault".into());
        }
        let pool = self.pool.as_mut().ok_or("no flow pool")?;
        pool.flow_key = Some(epoch.keys.flow.clone());
        pool.flow_seating = Some(epoch.deal.seating.clone());
        pool.flow_checks = Some(epoch.keys.checks.clone());
        let draining = over.into_iter().map(|e| Draining::new(e, h.total, h.epoch)).collect();
        let c = self.custody.insert(Custody { active: epoch, flow_live: false, next: VecDeque::new(), draining });
        c.drain(h.consumed)?;
        c.flow_live = true;
        Ok(())
    }

    pub fn stage_custody(&mut self, next: Epoch) -> Result<Rotation, String> {
        let c = self.custody.as_mut().ok_or("no active custody epoch")?;
        let last = c.next.back().unwrap_or(&c.active);
        // A reshare keeps the encryption key of resting ciphertexts. The
        // signing rows and proof roots belong to the new owners and range.
        if next.number() != last.number() + 1 || next.keys.rounds.setup.instance != self.instance
            || next.windows.keys().seed != next.keys.window_seed()
            || next.keys.checks.first != last.keys.checks.first.checked_add(u64::from(last.keys.checks.slots)).ok_or("Flow interval overflow")?
            || next.keys.flow.matrix_seed != last.keys.flow.matrix_seed || next.keys.flow.b_agg != last.keys.flow.b_agg
            || next.keys.flow.seat_pubkeys.iter().any(|key| last.keys.flow.seat_pubkeys.contains(key))
            || next.keys.checks.keys.iter().any(|key| last.keys.checks.keys.contains(key))
            || c.next.iter().chain([&c.active]).any(|e| next.keys.committee.root() == e.keys.committee.root() || next.keys.flow == e.keys.flow || next.shares(e))
            || c.draining.iter().flat_map(|d| &d.files).any(|a| next.files.iter().any(|b| a.same(b)))
        {
            return Err("not a fresh custody successor".into());
        }
        let rotation = next.rotation();
        c.next.push_back(next);
        Ok(rotation)
    }

    pub fn custody_key_hash(&self, seq: u64) -> Option<Hash> {
        let c = self.custody.as_ref()?;
        let next = c.next.front()?;
        (seq.checked_add(1)? == next.keys.checks.first).then(|| next.windows.key_hash())
    }

    /// Before an input lock: the registered successor is mandatory exactly at the boundary.
    pub(crate) fn check_custody_inputs(&self, seq: u64, public: &PublicPart) -> Result<(), String> {
        let Some(c) = &self.custody else { return Ok(()) };
        if seq == u64::MAX || !c.active.keys.checks.covers(seq) {
            return Err("batch outside the active custody epoch".into());
        }
        if !public.flow_items.is_empty() {
            self.custody_flow_at(seq)?;
        }
        let closing = self.seated.as_ref().ok_or("no custody schedule")?.closes(seq);
        let expected = if closing {
            Some(c.next.front().ok_or("no staged custody successor")?.rotation())
        } else { None };
        if public.rotation != expected {
            return Err("different custody successor".into());
        }
        let mut required = std::collections::BTreeSet::new();
        for e in public.envelopes()? {
            if !c.active.tickets.names(&e, c.active.number()) || !c.active.tickets.owned(&e) {
                return Err("stale or unleased custody ticket".into());
            }
            required.insert(tickets::number(tickets::ticket_of(&e)));
        }
        if public.open_tickets.iter().any(|j| !required.remove(j)) || !required.is_empty() {
            return Err("unresolved custody ticket selection".into());
        }
        Ok(())
    }

    /// Before signing, every locked ticket and sum must have a result. A void is a result.
    /// A payment by FlowSelfSettle is an owner's subsequent action and needs no old decryption key.
    pub(crate) fn check_custody_openings(&self, seq: u64, public: &PublicPart) -> Result<(), String> {
        if self.custody.is_none() { return Ok(()) }
        self.check_custody_inputs(seq, public)?;
        if public.open_tickets.len() != public.opened_ggm_hex.len()
            || public.flow_items.is_empty() != (public.flow_shares_hex.is_empty() && public.flow_clearing_hex.is_none())
            || !public.flow_items.is_empty() && !self.world.flow.as_ref().is_some_and(|o| o.seq() == seq)
        {
            return Err("unresolved custody opening".into());
        }
        Ok(())
    }

    /// The signatures are of exactly this batch and of the two successor commitments.
    /// Refuse a closing draft which silently truncated the locked inbox prefix. What came into the inbox after that prefix is no reason: it drains in the next epoch, and if it were one,
    /// whoever posts an entry for each settlement would keep the epoch open for good.
    pub fn custody_frame<R: L1Rpc>(&self, l1: &VaultClient<R>, batch: &Assembled) -> Result<Frame, String> {
        let c = self.custody.as_ref().ok_or("no active custody epoch")?;
        let p = batch.settlement_public()?;
        self.check_custody_inputs(batch.header.seq, &p)?;
        let frame = batch.settlement_to_sign(l1)?;
        let (h, _) = l1.finalized_custody(None)?;
        if !c.active.matches(&h) || frame.statement.proved_committee_root != h.committee || frame.batch != h.batch
            || batch.header.epoch != h.epoch || batch.header.instance != self.instance
            || frame.rotation.is_some() && batch.deposits.len() != p.deposits.len()
        {
            return Err("custody settlement is not of the vault's present state and the whole locked prefix".into());
        }
        Ok(frame)
    }

    /// Call on finality, never on submission. A later entry may have arrived after the prefix
    /// was signed. The first finalized observation is a conservative upper bound on all such
    /// old-epoch entries. New arrivals cannot keep moving that bound.
    pub fn observe_custody<R: L1Rpc>(&mut self, l1: &VaultClient<R>) -> Result<(), String> {
        let c = self.custody.as_mut().ok_or("no active custody epoch")?;
        c.flow_live = false;
        let (h, _) = l1.finalized_custody(None)?;
        if l1.vault_address != self.instance || h.frozen {
            return Err("different or frozen custody vault".into());
        }
        if !c.active.matches(&h) {
            // The one that L1 is in. Those before it are over, the active one and any that this node never came to.
            let at = c.next.iter().position(|e| e.matches(&h)).ok_or("finalized vault does not match the staged custody keys")?;
            let pool = self.pool.as_mut().ok_or("no flow pool")?;
            let mut over: Vec<Epoch> = c.next.drain(..=at).collect();
            let now = over.pop().expect("found above");
            pool.flow_key = Some(now.keys.flow.clone());
            pool.flow_seating = Some(now.deal.seating.clone());
            pool.flow_checks = Some(now.keys.checks.clone());
            let was = std::mem::replace(&mut c.active, now);
            c.draining.extend([was].into_iter().chain(over).map(|e| Draining::new(e, h.total, h.epoch)));
        }
        c.drain(h.consumed)?;
        c.flow_live = true;
        self.forget_settled_openings(h.consumed);
        Ok(())
    }

    /// Authenticate both the slot and the record. The lock protocol asks for the window once,
    /// after finality. Its public releases can be used for *every* record in that window.
    fn finalized_window<R: L1Rpc>(&self, l1: &VaultClient<R>, seq: u64) -> Result<(Head, Record, u64, u64), String> {
        let (h, record) = l1.finalized_custody(Some(seq))?;
        let c = self.custody.as_ref().ok_or("no active custody epoch")?;
        let r = record.ok_or("missing window record")?;
        if self.instance != l1.vault_address || !c.active.matches(&h) || r.kind != Kind::EpochEnvelope {
            return Err("not an envelope of this finalized vault".into());
        }
        let window = h.closed_ticket_window(r.posted_slot)?;
        let epoch = r.payload.get(8..16).map(|e| u64::from_le_bytes(e.try_into().unwrap())).unwrap_or(u64::MAX);
        Ok((h, r, window, epoch))
    }

    pub fn release_window<R: L1Rpc>(&mut self, l1: &VaultClient<R>, seq: u64, public: &PublicPart, seal: &SealWire) -> Result<(SingleUseTicketColumn, Release), String> {
        self.release_window_with_sealers(l1, seq, public, seal, None, None)
    }

    /// Release a finalized L1 window ticket, supporting both Ed25519 (`<= 27` seats) and `QAx` (`> 27` seats)
    /// witness seals as well as unequal-stake rosters (where passive keyless stake holds `0` active voting weight).
    pub fn release_window_with_sealers<R: L1Rpc>(
        &mut self,
        l1: &VaultClient<R>,
        seq: u64,
        public: &PublicPart,
        seal: &SealWire,
        weights: Option<&panzk_zkvm::solana_squared::blind_seq::Weights>,
        qax: Option<&crate::anchor::QAxEpochConfig>,
    ) -> Result<(SingleUseTicketColumn, Release), String> {
        use panzk_zkvm::solana_squared::blind_seq::Weights;
        let (h, record, w, e) = self.finalized_window(l1, seq)?;
        let active = self.custody_epoch().expect("checked above");
        let members = &active.keys.members;
        let default_weights = Weights { of: vec![1; members.len()], total: members.len() as u64, before: vec![] };
        let weights = weights.unwrap_or(&default_weights);
        // A member signs a batch's inputs when it gives what the batch's lock opens, so a quorum's signatures are of a locked batch.
        let inputs = public.inputs();
        Inputs::read(self, Some(&active.tickets), h.batch, &inputs)?;
        Sealers::new(members, weights, qax).check(seal, &batch_seal(&self.instance, h.batch, &inputs)?)?;
        let at = usize::try_from(seq - h.consumed).map_err(|_| "window index too large")?;
        if public.inbox != h.consumed || public.entries()?.get(at) != Some(&record.clone().wire().to_entry()?) {
            return Err("window entry outside the locked prefix".into());
        }
        if !record.payload.starts_with(&w.to_le_bytes()) {
            return Err("wrong window".into());
        }
        let c = self.custody.as_mut().expect("checked above");
        let (keys, master, tree) = if c.active.number() == e {
            let s = c.active.local.as_mut().ok_or("no local seat")?;
            (&c.active.windows, &mut s.master, &s.tree)
        } else {
            let d = c.draining.iter_mut().find(|d| d.windows.keys().epoch == e && seq < d.until).ok_or("stale window epoch")?;
            let (master, tree) = d.opener.as_mut().ok_or("no draining seat")?;
            (&d.windows, master, &*tree)
        };
        let (slab, j) = l1_window_slab_ticket(w, keys.keys().tickets_log2).ok_or("no ticket for window")?;
        let column = tree.column(keys.setup(), master, w).map_err(crate::book::why)?;
        let release = master.release_and_puncture(keys.setup(), slab, j).map_err(crate::book::why)?;
        Ok((column, release.into_release()))
    }

    /// A malformed/stale payload has a definite void. Missing opening material for a live
    /// ciphertext leaves the batch pending. No public proposal may provide the plaintext.
    pub fn open_finalized_window<R: L1Rpc>(&mut self, l1: &VaultClient<R>, seq: u64, by: &Opening) -> Result<(), String> {
        let (_, r, w, e) = self.finalized_window(l1, seq)?;
        let c = self.custody.as_ref().expect("checked above");
        let mut outcome = None;
        if let Some(keys) = c.window(seq, e).filter(|k| k.keys().covers(w)) {
            let mut ticket = keys.ticket(w, &by.columns).map_err(crate::book::why)?;
            for release in &by.releases {
                ticket.admit_release(release).map_err(crate::book::why)?;
            }
            let header = l1_entry_header(&r.mint, r.amount, &r.refund, &r.recipient, r.kind as u32, r.decimals);
            if let GgmTicketVerdict::Valid { mut tape, plaintext } =
                open_l1_window_ticket(&ticket, &self.instance, &header, &r.payload).map_err(crate::book::why)?
            {
                tape.zeroize();
                outcome = Some(plaintext);
            }
        }
        let entry = r.wire().to_entry()?;
        self.record_window(seq, &entry, outcome)
    }
}
