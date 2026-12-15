//! Canonical Sovereign Private Execution & Confinement Home (`Lair`).
//!
//! Mirrors `PanZk.Bushel.Lair` (`#assert_std_axioms`) and unifies:
//! - [`BushelHost`] durable `Cell` execution, `Authmesh` caveats, co-receipts, and migrations,
//! - [`CapTpVat`] positional-to-epistemic membranes, `SwissCap`s, 3-party `WormholeHandoff`,
//!   and Project Xanadu transclusion,
//! - [`SoonTable`] / [`Soonvar`] constrained lattice-narrowing (`LVar`) & callee-target pipelining,
//! - [`UnifiedPool5CellLedger`] verified [`AuthorizedCellTurn`] + `DRGPOOL5` value bridge,
//! - [`EventStream`] + [`ReactiveTrigger`] standing multi-fire reactivity,
//! - [`BeltLatch`] monotonic outbound anti-equivocation with self-proving [`EquivocationProof`],
//! - [`AnchorPortalHost`] downcalls (`Anchorcall`) & upcalls (`Powercall`).

pub mod interchain;

use std::collections::BTreeMap;

use dreggference_wire::mldsa44::{MLDSA44_PK_LEN, MLDSA44_SIG_LEN, mldsa44_verify};

use crate::anchor_powercall::{
    AnchorPortalHost, AnchorPowercallError, AnchorcallFrame, AnchorcallReceipt,
    AsyncPowercallHandle,
};
use crate::sorted_gap_nft::BatchInsertWitness;
use crate::bushel_host::{
    BushelHost, BushelId, CallAuthenticator, Digest50, FloorChecker, HostError, HostOp,
    META_BUSHEL_ID, MetaOp, PrincipalId, SignedCall, Submitted, Target, digest50, table_digest,
    words_bytes,
};
use crate::captp_vat::{CapTpError, CapTpVat, MembraneId, MembraneRegistry, WormholeSigner};
use crate::pool5_cell_port::{
    AuthorizedCellTurn, Pool5CellPortError, Pool5CellPortReceipt, Pool5CellValuePort,
    Pool5NoteSpendInput, UnifiedPool5CellLedger,
};
use crate::prefix_umem::{PrefixRadixUmem, RegionScope};
use crate::soonvar::{
    BrokenReason, EventStream, IntervalBound, PipelineMode, ReactiveTrigger, SoonConstraint,
    SoonError, SoonId, SoonRecord, SoonTable, StreamEvent,
};

/// Canonical sovereign private execution home identifier (`PanZk.Bushel.Lair.LairId`).
pub type LairId = u64;

/// FIPS 204 `ML-DSA-44` context string for [`BeltLatch`] monotonic outbound anti-equivocation.
pub const BELT_LATCH_MLDSA_CTX: &[u8] = b"panzk-lair/belt-latch/v1";

/// Typed errors emitted by unified [`Lair`] operations.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LairError {
    Host(String),
    CapTp(CapTpError),
    Soon(SoonError),
    Pool5(Pool5CellPortError),
    AnchorPowercall(AnchorPowercallError),
    Pool5LedgerNotAttached,
    StreamNotFound(u64),
    LatchSequenceExhausted,
    LatchSigningFailed,
    EquivocationCheckFailed(&'static str),
    /// The call handed to [`Lair::ratchet_optimize_class`] is not a ratchet on a class object.
    NotARatchet,
    /// A stapled [`RatchetBounty`] does not pay for this ratchet: another class, or code whose
    /// measure is above the bounty's target.
    BountyTermsUnmet(&'static str),
}

impl From<HostError> for LairError {
    fn from(e: HostError) -> Self {
        Self::Host(format!("{e:?}"))
    }
}

impl From<CapTpError> for LairError {
    fn from(e: CapTpError) -> Self {
        Self::CapTp(e)
    }
}

impl From<SoonError> for LairError {
    fn from(e: SoonError) -> Self {
        Self::Soon(e)
    }
}

impl From<Pool5CellPortError> for LairError {
    fn from(e: Pool5CellPortError) -> Self {
        Self::Pool5(e)
    }
}

impl From<AnchorPowercallError> for LairError {
    fn from(e: AnchorPowercallError) -> Self {
        Self::AnchorPowercall(e)
    }
}

// ================================================================================================
// BeltLatch: Monotonic Outbound Anti-Equivocation + Self-Proving Equivocation Court Check
// ================================================================================================

/// One signed outbound record committed by a `Lair`'s [`BeltLatch`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BeltLatchEntry {
    pub lair_id: LairId,
    pub seq: u64,
    pub prev_head: Digest50,
    pub payload_digest: Digest50,
    pub next_head: Digest50,
    pub signer_pk: [u8; MLDSA44_PK_LEN],
    pub signature: [u8; MLDSA44_SIG_LEN],
}

impl BeltLatchEntry {
    pub fn compute_next_head(
        lair_id: LairId,
        seq: u64,
        prev_head: &Digest50,
        payload_digest: &Digest50,
    ) -> Digest50 {
        digest50(
            b"lair.belt_latch.head.v1",
            &[&words_bytes(&[lair_id, seq]), prev_head, payload_digest],
        )
    }

    pub fn sign_message(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(192);
        out.extend_from_slice(b"DRGLAIR.BELTLATCH.V1");
        out.extend_from_slice(&self.lair_id.to_le_bytes());
        out.extend_from_slice(&self.seq.to_le_bytes());
        out.extend_from_slice(&self.prev_head);
        out.extend_from_slice(&self.payload_digest);
        out.extend_from_slice(&self.next_head);
        out
    }

    /// Verify both hash-chain head derivation AND FIPS 204 `ML-DSA-44` signature.
    pub fn verify(&self, expected_pk: &[u8; MLDSA44_PK_LEN]) -> bool {
        if &self.signer_pk != expected_pk {
            return false;
        }
        let expected_head =
            Self::compute_next_head(self.lair_id, self.seq, &self.prev_head, &self.payload_digest);
        if self.next_head != expected_head {
            return false;
        }
        mldsa44_verify(
            &self.signer_pk,
            &self.sign_message(),
            BELT_LATCH_MLDSA_CTX,
            &self.signature,
        )
    }
}

/// Self-proving equivocation evidence for court slashing: proves a split-brain Lair signed two
/// DISTINCT outbound payloads at the SAME `(lair_id, seq)` (can NEVER slash an honest Lair!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EquivocationProof {
    pub entry_a: BeltLatchEntry,
    pub entry_b: BeltLatchEntry,
}

impl EquivocationProof {
    pub fn verify(&self, expected_pk: &[u8; MLDSA44_PK_LEN]) -> Result<(), LairError> {
        if self.entry_a.lair_id != self.entry_b.lair_id || self.entry_a.seq != self.entry_b.seq {
            return Err(LairError::EquivocationCheckFailed(
                "entries do not share (lair_id, seq)",
            ));
        }
        if self.entry_a.payload_digest == self.entry_b.payload_digest
            && self.entry_a.prev_head == self.entry_b.prev_head
        {
            return Err(LairError::EquivocationCheckFailed(
                "entries are identical (not an equivocation)",
            ));
        }
        if !self.entry_a.verify(expected_pk) || !self.entry_b.verify(expected_pk) {
            return Err(LairError::EquivocationCheckFailed(
                "one or both latch entries fail ML-DSA-44 verification",
            ));
        }
        Ok(())
    }
}

/// Monotonic outbound anti-equivocation latch carried by every [`Lair`].
#[derive(Clone, Debug)]
pub struct BeltLatch {
    lair_id: LairId,
    next_seq: u64,
    head: Digest50,
    history: Vec<BeltLatchEntry>,
}

impl BeltLatch {
    pub fn new(lair_id: LairId, genesis_head: Digest50) -> Self {
        Self {
            lair_id,
            next_seq: 0,
            head: genesis_head,
            history: Vec::new(),
        }
    }

    pub fn lair_id(&self) -> LairId {
        self.lair_id
    }

    pub fn next_seq(&self) -> u64 {
        self.next_seq
    }

    pub fn head(&self) -> Digest50 {
        self.head
    }

    pub fn history(&self) -> &[BeltLatchEntry] {
        &self.history
    }

    /// Monotonically advance the latch by one FIPS 204 `ML-DSA-44`-signed outbound commitment.
    pub fn emit(
        &mut self,
        signer: &dyn WormholeSigner,
        payload_digest: Digest50,
    ) -> Result<BeltLatchEntry, LairError> {
        let seq = self.next_seq;
        let next = seq
            .checked_add(1)
            .ok_or(LairError::LatchSequenceExhausted)?;
        let prev_head = self.head;
        let next_head =
            BeltLatchEntry::compute_next_head(self.lair_id, seq, &prev_head, &payload_digest);
        let mut entry = BeltLatchEntry {
            lair_id: self.lair_id,
            seq,
            prev_head,
            payload_digest,
            next_head,
            signer_pk: signer.public_key(),
            signature: [0u8; MLDSA44_SIG_LEN],
        };
        let msg = entry.sign_message();
        entry.signature = signer
            .sign(&msg, BELT_LATCH_MLDSA_CTX)
            .map_err(|_| LairError::LatchSigningFailed)?;
        self.next_seq = next;
        self.head = next_head;
        self.history.push(entry.clone());
        Ok(entry)
    }
}

// ================================================================================================
// Unified Sovereign `Lair`
// ================================================================================================

/// An optimization bounty stapled to a ratchet: a `DRGPOOL5` cell turn that pays out when a
/// ratchet on class `class_id` is accepted and brings its measure to `max_new_measure` or below.
/// Who may spend the bounty cell is the cell's own business: `authorized_turn` carries its
/// authorization, which the ledger checks as for any other cell turn.
#[derive(Clone, Debug)]
pub struct RatchetBounty {
    pub class_id: BushelId,
    pub max_new_measure: u64,
    pub port: Pool5CellValuePort,
    pub authorized_turn: AuthorizedCellTurn,
    pub in_witnesses: Vec<Pool5NoteSpendInput>,
    pub bus_salt: [u8; 32],
}

/// What [`Lair::ratchet_optimize_class`] did: the host's verdict on the ratchet and, when a
/// bounty was stapled and the ratchet accepted, its settlement receipt and latch entry.
#[derive(Clone, Debug)]
pub struct RatchetOutcome {
    pub submitted: Submitted,
    pub bounty: Option<(Pool5CellPortReceipt, BeltLatchEntry)>,
}

/// Sovereign private execution & confinement home hosting `1..N` `Cell`s:
/// unifies [`BushelHost`], [`CapTpVat`], [`SoonTable`], [`UnifiedPool5CellLedger`],
/// standing multi-fire [`EventStream`] / [`ReactiveTrigger`] reactivity, and [`BeltLatch`].
pub struct Lair<A: CallAuthenticator, F: FloorChecker> {
    pub lair_id: LairId,
    pub bushel: BushelHost<A, F>,
    pub vat: CapTpVat,
    pub soons: SoonTable,
    pub pool5: Option<UnifiedPool5CellLedger>,
    pub streams: BTreeMap<u64, EventStream>,
    pub triggers: BTreeMap<u64, ReactiveTrigger>,
    pub latch: BeltLatch,
}

impl<A: CallAuthenticator, F: FloorChecker> Lair<A, F> {
    pub fn new(
        lair_id: LairId,
        principal: PrincipalId,
        mldsa44_pk: [u8; MLDSA44_PK_LEN],
        bushel: BushelHost<A, F>,
    ) -> Self {
        let genesis_head = digest50(b"lair.genesis.v1", &[&words_bytes(&[lair_id, principal])]);
        Self {
            lair_id,
            bushel,
            vat: CapTpVat::new(lair_id, principal, mldsa44_pk),
            soons: SoonTable::default(),
            pool5: None,
            streams: BTreeMap::new(),
            triggers: BTreeMap::new(),
            latch: BeltLatch::new(lair_id, genesis_head),
        }
    }

    pub fn attach_pool5_ledger(&mut self, ledger: UnifiedPool5CellLedger) {
        self.pool5 = Some(ledger);
    }

    pub fn open_event_stream(&mut self, stream_id: u64) -> &mut EventStream {
        self.streams
            .entry(stream_id)
            .or_insert_with(|| EventStream::new(stream_id))
    }

    pub fn register_standing_trigger(&mut self, trigger: ReactiveTrigger) {
        self.triggers.insert(trigger.trigger_id, trigger);
    }

    /// Monotonically commit an outbound message/receipt through `self.latch` (`BeltLatch`).
    pub fn emit_outbound(
        &mut self,
        signer: &dyn WormholeSigner,
        payload_digest: Digest50,
    ) -> Result<BeltLatchEntry, LairError> {
        self.latch.emit(signer, payload_digest)
    }

    /// Settle a verified `Pool5CellValuePort` turn (with mandatory [`AuthorizedCellTurn`]!),
    /// commit its receipt monotonically onto `BeltLatch`, and optionally emit a standing reactivity
    /// event onto `notify_stream_id`!
    #[allow(clippy::too_many_arguments)]
    pub fn settle_pool5_cell_turn(
        &mut self,
        port: &Pool5CellValuePort,
        authorized_turn: &AuthorizedCellTurn,
        in_witnesses: &[Pool5NoteSpendInput],
        bus_salt: &[u8; 32],
        signer: &dyn WormholeSigner,
        notify_stream_id: Option<u64>,
        now_era: u64,
    ) -> Result<(Pool5CellPortReceipt, BeltLatchEntry), LairError> {
        let ledger = self
            .pool5
            .as_mut()
            .ok_or(LairError::Pool5LedgerNotAttached)?;
        let rcpt = ledger.settle_cell_port_turn(port, authorized_turn, in_witnesses, bus_salt)?;
        let digest = digest50(
            b"lair.pool5.receipt.v1",
            &[&rcpt.bus_commit48, &rcpt.journal_head, &rcpt.post_state_commit],
        );
        let latch_entry = self.latch.emit(signer, digest)?;
        if let Some(sid) = notify_stream_id {
            let stream = self.open_event_stream(sid);
            let _ = stream.append(now_era, [rcpt.seq, port.cell_id.0, port.cell_id.1, 1]);
        }
        Ok((rcpt, latch_entry))
    }

    /// Submit a `MetaOp::RatchetOptimize` (`PanZk.Bushel.metaStep`, `ratchetOptimize`) and, when
    /// it is accepted, settle a stapled [`RatchetBounty`].
    ///
    /// The host's meta step holds the ratchet to the floor, to every behaviour of the current code
    /// (`FloorChecker::check_preserves`), and to a measure at least the class's drop below the
    /// current one; when the class's `ratchet_min_drop` is positive the caller need not be the
    /// controller. The bounty is all-or-nothing with the ratchet: its terms are checked and its
    /// cell turn is settled on a staged copy of the ledger before the ratchet is submitted, and the
    /// staged ledger replaces the live one only if the ratchet is accepted. A refused ratchet pays
    /// nothing and leaves the ledger as it was.
    pub fn ratchet_optimize_class(
        &mut self,
        call: &SignedCall<A::Folded>,
        bounty: Option<&RatchetBounty>,
        signer: &dyn WormholeSigner,
    ) -> Result<RatchetOutcome, LairError> {
        let HostOp::Meta(MetaOp::RatchetOptimize { new_table, .. }) = &call.op else {
            return Err(LairError::NotARatchet);
        };
        if call.bushel_id != META_BUSHEL_ID {
            return Err(LairError::NotARatchet);
        }
        let staged = match bounty {
            None => None,
            Some(b) => {
                if b.class_id != call.instance_id {
                    return Err(LairError::BountyTermsUnmet("bounty is for another class"));
                }
                let new_measure = self.bushel.floor_checker().measure_of(&table_digest(new_table));
                if new_measure > b.max_new_measure {
                    return Err(LairError::BountyTermsUnmet("new measure above the bounty target"));
                }
                let mut ledger = self
                    .pool5
                    .clone()
                    .ok_or(LairError::Pool5LedgerNotAttached)?;
                let rcpt = ledger.settle_cell_port_turn(
                    &b.port,
                    &b.authorized_turn,
                    &b.in_witnesses,
                    &b.bus_salt,
                )?;
                Some((ledger, rcpt))
            }
        };
        let submitted = self.bushel.ratchet_bushel_vk(call)?;
        let bounty = match (submitted.accepted(), staged) {
            (Some(_), Some((ledger, rcpt))) => {
                let digest = digest50(
                    b"lair.ratchet.bounty.v1",
                    &[&rcpt.bus_commit48, &rcpt.journal_head, &rcpt.post_state_commit],
                );
                let latch_entry = self.latch.emit(signer, digest)?;
                self.pool5 = Some(ledger);
                Some((rcpt, latch_entry))
            }
            _ => None,
        };
        Ok(RatchetOutcome { submitted, bounty })
    }

    /// Execute a canonical 4-verb `Anchorcall` downcall (`Lair -> Anchor`) on `portal` and commit
    /// the resulting [`AnchorcallReceipt`] monotonically onto `self.latch`!
    pub fn dispatch_anchorcall<P>(
        &mut self,
        portal: &mut AnchorPortalHost,
        frame: &AnchorcallFrame,
        eternal_wit: Option<&BatchInsertWitness>,
        mortal_wits: &BTreeMap<u64, BatchInsertWitness>,
        verify_kernel_proof: P,
        signer: &dyn WormholeSigner,
    ) -> Result<(AnchorcallReceipt, BeltLatchEntry), LairError>
    where
        P: FnOnce(&[u8; 32], &[u8; 32]) -> bool,
    {
        let rcpt = portal.execute_anchorcall(frame, eternal_wit, mortal_wits, verify_kernel_proof)?;
        let dig = digest50(
            b"lair.anchorcall.receipt.v1",
            &[&rcpt.statement_digest, &rcpt.post_state_root, &rcpt.post_eternal_gap_root],
        );
        let latch_entry = self.latch.emit(signer, dig)?;
        Ok((rcpt, latch_entry))
    }

    /// Accept an external `Powercall` async handle (`External Host Contract -> Lair`) by allocating
    /// its offer-safe callback [`Soonvar`] inside `self.soons` (`SoonTable`).
    #[allow(clippy::too_many_arguments)]
    pub fn accept_powercall_async(
        &mut self,
        handle: &AsyncPowercallHandle,
        registry: &MembraneRegistry,
        constraint_book_vk: Digest50,
        membranes: Vec<MembraneId>,
        open_era: u64,
        expiry_era: u64,
        salt: [u64; 4],
    ) -> Result<SoonRecord, LairError> {
        let mut stapled = [0u8; 32];
        stapled.copy_from_slice(&handle.request_port_commit48[..32]);
        let rec = self.soons.allocate_with_id(
            handle.soon_id,
            registry,
            0,
            self.lair_id,
            PipelineMode::Arg,
            constraint_book_vk,
            membranes,
            vec![],
            open_era,
            expiry_era,
            stapled,
            IntervalBound::Unbounded,
            vec![SoonConstraint::LightconeWindow {
                causal_ancestor_commit48: handle.request_port_commit48,
                open_era,
                expiry_era,
            }],
            salt,
        )?;
        Ok(rec)
    }

    /// Advance the Lair's `ClockWheel` to `now_era`, breaking expired `Soonvar`s and transitively
    /// cascading [`BrokenReason::UpstreamBroken`] across dependent chains.
    pub fn tick_era(
        &mut self,
        now_era: u64,
        registry: &MembraneRegistry,
    ) -> Vec<(SoonId, BrokenReason)> {
        self.soons.evict_expired_and_cascade(now_era, registry)
    }

    /// Append a new event to `stream_id` and fire EVERY active standing [`ReactiveTrigger`] bound
    /// to `stream_id` (keeping triggers alive for future events!).
    pub fn publish_and_react<FF, HF, R>(
        &mut self,
        stream_id: u64,
        era: u64,
        payload_words: [u64; 4],
        mut filter_fn: FF,
        mut handler_fn: HF,
    ) -> Result<(StreamEvent, Vec<(u64, R)>), LairError>
    where
        FF: FnMut(&Digest50, &StreamEvent) -> bool,
        HF: FnMut(u64, &StreamEvent) -> Result<R, SoonError>,
    {
        let ev = {
            let stream = self
                .streams
                .get_mut(&stream_id)
                .ok_or(LairError::StreamNotFound(stream_id))?;
            stream.append(era, payload_words)?
        };
        let mut fired = Vec::new();
        for (&tid, trig) in &mut self.triggers {
            if trig.stream_id == stream_id && trig.active {
                if let Some(res) = trig.fire_on_event(&ev, &mut filter_fn, &mut handler_fn)? {
                    fired.push((tid, res));
                }
            }
        }
        Ok((ev, fired))
    }

    /// Emit `PrefixRadixUmem::diff_since` spatial changes inside `frustum_scope` directly into
    /// `stream_id` and fire all matching standing triggers!
    #[allow(clippy::too_many_arguments)]
    pub fn publish_umem_diff_and_react<FF, HF, R>(
        &mut self,
        stream_id: u64,
        era: u64,
        old_tree: &PrefixRadixUmem,
        new_tree: &PrefixRadixUmem,
        frustum_scope: &RegionScope,
        target: Target,
        mut filter_fn: FF,
        mut handler_fn: HF,
    ) -> Result<(Vec<StreamEvent>, Vec<(u64, R)>, usize), LairError>
    where
        FF: FnMut(&Digest50, &StreamEvent) -> bool,
        HF: FnMut(u64, &StreamEvent) -> Result<R, SoonError>,
    {
        let (evs, _diffs, visited) = {
            let stream = self
                .streams
                .get_mut(&stream_id)
                .ok_or(LairError::StreamNotFound(stream_id))?;
            stream.emit_umem_diff(era, old_tree, new_tree, frustum_scope, target)?
        };
        let mut fired = Vec::new();
        for ev in &evs {
            for (&tid, trig) in &mut self.triggers {
                if trig.stream_id == stream_id && trig.active {
                    if let Some(res) = trig.fire_on_event(ev, &mut filter_fn, &mut handler_fn)? {
                        fired.push((tid, res));
                    }
                }
            }
        }
        Ok((evs, fired, visited))
    }
}

#[cfg(test)]
mod tests {
    mod interchain;

    use super::*;
    use crate::anchor_powercall::AsyncPowercallRequest;
    use crate::bushel_host::{AnchorView, CertGrade, MacKeyring, MetaState, OrderingDomain};
    use crate::captp_vat::MlDsa44VatSigner;
    use crate::prefix_umem::{BitPrefix, UmemRegionSlot};

    #[derive(Clone, Copy)]
    struct AcceptFloor;
    impl FloorChecker for AcceptFloor {
        fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            true
        }
    }

    fn make_test_lair(lair_id: LairId, seed: u8) -> (Lair<MacKeyring, AcceptFloor>, MlDsa44VatSigner) {
        let signer = MlDsa44VatSigner::from_seed([seed; 32]);
        let meta = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: 1,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: None,
            current_measure: 0,
        };
        let host = BushelHost::new(
            MacKeyring::new(),
            AcceptFloor,
            meta,
            AnchorView { root_era: 10, now_era: 10 },
        );
        let lair = Lair::new(lair_id, 1, signer.public_key(), host);
        (lair, signer)
    }

    /// Code with no methods costs `1000`; any other `10`. Every certificate checks.
    struct CheapFloor;
    impl FloorChecker for CheapFloor {
        fn check(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            true
        }
        fn measure_of(&self, vk: &Digest50) -> u64 {
            if *vk == table_digest(&[]) { 1000 } else { 10 }
        }
        fn check_preserves(&self, _: &Digest50, _: &Digest50, _: &[u8]) -> bool {
            true
        }
    }

    fn signed_meta(k: &MacKeyring, caller: PrincipalId, class_id: u64, seq: u64, op: HostOp) -> SignedCall {
        let mut c = SignedCall {
            caller,
            root: caller,
            authority: crate::bushel_host::CallAuthority::Chain(Vec::new()),
            evidence: crate::bushel_host::CallEvidence::default(),
            bushel_id: META_BUSHEL_ID,
            instance_id: class_id,
            seq,
            op,
            tag: Vec::new(),
        };
        c.tag = k
            .tag(caller, &crate::bushel_host::host_bound_message(&crate::bushel_host::DEFAULT_LOCAL_HOST_ID, &c.message()))
            .unwrap();
        c
    }

    #[test]
    fn lair_ratchet_is_open_to_strangers_and_takes_only_ratchets() {
        let signer = MlDsa44VatSigner::from_seed([0x44; 32]);
        let mut k = MacKeyring::new();
        k.enroll(1, [1u8; 32]);
        k.enroll(2, [2u8; 32]);
        let genesis = MetaState {
            vk: table_digest(&[]),
            floor_spec: [0u8; 50],
            controller: 1,
            default_domain: Some(OrderingDomain::LocalPeer),
            min_conservation_grade: CertGrade::ImmediateZk,
            transfer_hook: None,
            method_table: Vec::new(),
            layout: [1u8; 50],
            layout_epoch: 0,
            ratchet_min_drop: Some(100),
            current_measure: 1000,
        };
        let host = BushelHost::new(k.clone(), CheapFloor, genesis.clone(), AnchorView { root_era: 10, now_era: 10 });
        let mut lair = Lair::new(9, 1, signer.public_key(), host);
        let reg = signed_meta(&k, 1, 5, 0, HostOp::Register { genesis: genesis.clone(), cert: Vec::new() });
        let r = lair.bushel.register_bushel(&reg).unwrap();
        assert!(r.accepted().is_some(), "{:?}", r.refusal());

        let table = vec![crate::bushel_host::MethodEntry { selector: 1, circuit: [7u8; 50], confluent: false, reads_era: false }];
        let upgrade = signed_meta(&k, 2, 5, 1, HostOp::Meta(MetaOp::UpgradeVk { new_table: table.clone(), new_layout: [1u8; 50], cert: Vec::new() }));
        assert!(matches!(lair.ratchet_optimize_class(&upgrade, None, &signer), Err(LairError::NotARatchet)));

        let ratchet = signed_meta(&k, 2, 5, 1, HostOp::Meta(MetaOp::RatchetOptimize { new_table: table.clone(), new_layout: [1u8; 50], cert: Vec::new() }));
        let out = lair.ratchet_optimize_class(&ratchet, None, &signer).unwrap();
        assert!(out.submitted.accepted().is_some());
        assert!(out.bounty.is_none());
        let cls = lair.bushel.class(5).unwrap();
        assert_eq!((cls.vk, cls.current_measure, cls.controller), (table_digest(&table), 10, 1));
        assert_eq!(lair.latch.next_seq(), 0);
    }

    #[test]
    fn belt_latch_monotonic_and_self_proving_equivocation_court_check() {
        let (mut lair, signer) = make_test_lair(7, 0x33);
        let e0 = lair.emit_outbound(&signer, [0x11; 50]).unwrap();
        let e1 = lair.emit_outbound(&signer, [0x22; 50]).unwrap();
        assert_eq!(e0.seq, 0);
        assert_eq!(e1.seq, 1);
        assert_eq!(e1.prev_head, e0.next_head);
        assert!(e0.verify(&signer.public_key()));
        assert!(e1.verify(&signer.public_key()));

        // Honest Lair CANNOT be framed: identical entry or different seq fails equivocation check!
        assert!(EquivocationProof {
            entry_a: e0.clone(),
            entry_b: e0.clone(),
        }
        .verify(&signer.public_key())
        .is_err());
        assert!(EquivocationProof {
            entry_a: e0.clone(),
            entry_b: e1.clone(),
        }
        .verify(&signer.public_key())
        .is_err());

        // Split-brain equivocating fork signing a DIFFERENT payload at seq = 0 produces valid court proof!
        let mut fork_latch = BeltLatch::new(7, e0.prev_head);
        let e0_evil = fork_latch.emit(&signer, [0xFF; 50]).unwrap();
        EquivocationProof {
            entry_a: e0,
            entry_b: e0_evil,
        }
        .verify(&signer.public_key())
        .expect("real split-brain equivocation at same (lair_id, seq) must verify");
    }

    #[test]
    fn lair_powercall_async_soonvar_and_standing_umem_diff_reactivity_e2e() {
        let (mut lair, _signer) = make_test_lair(42, 0x55);
        let mut reg = MembraneRegistry::new();
        reg.create_membrane(1, 42, [0x01; 50]).unwrap();

        // External contract sends an offer-safe async Powercall through AnchorPortalHost -> Lair SoonTable!
        let mut portal = AnchorPortalHost::new([0xAA; 32], 10, 6, true).unwrap();
        let caller = [0xCC; 32];
        portal.credit_caller_balance(caller, 1, 500).unwrap();
        let req = AsyncPowercallRequest {
            caller,
            target_cell_or_class: [0x42; 32],
            method_tag: [0x09; 32],
            payload: vec![1, 2, 3, 4],
            attached_asset: 1,
            attached_amount: 200,
            return_asset: 2,
            min_return_floor: 180,
            expiry_era: 20,
            callback_target: caller,
            bus_salt: [1, 2, 3, 4],
        };
        let handle = portal.powercall_send_async(req).unwrap();
        let soon_rec = lair
            .accept_powercall_async(&handle, &reg, [0x09; 50], vec![1], 10, 20, [9, 8, 7, 6])
            .unwrap();
        assert_eq!(soon_rec.soon_id, handle.soon_id);

        // Standing multi-fire reactivity driven by `PrefixRadixUmem::diff_since`!
        lair.open_event_stream(100);
        lair.register_standing_trigger(ReactiveTrigger::new(1, 100, [0xBB; 50], 7));

        let t0 = PrefixRadixUmem::branch(
            PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [1; 50] }),
            PrefixRadixUmem::BlindSibling([2; 50]),
        );
        let t1 = t0
            .set_at(
                &BitPrefix::from_bits([false]),
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [3; 50] }),
            )
            .unwrap();
        let t2 = t1
            .set_at(
                &BitPrefix::from_bits([false]),
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [4; 50] }),
            )
            .unwrap();

        let (evs1, fired1, _) = lair
            .publish_umem_diff_and_react(
                100,
                11,
                &t0,
                &t1,
                &RegionScope::Any,
                (9, 1),
                |_, _| true,
                |op, ev| Ok((op, ev.seq)),
            )
            .unwrap();
        assert_eq!(evs1.len(), 1);
        assert_eq!(fired1, vec![(1, (7, 1))]);

        let (evs2, fired2, _) = lair
            .publish_umem_diff_and_react(
                100,
                12,
                &t1,
                &t2,
                &RegionScope::Any,
                (9, 1),
                |_, _| true,
                |op, ev| Ok((op, ev.seq)),
            )
            .unwrap();
        assert_eq!(evs2.len(), 1);
        assert_eq!(fired2, vec![(1, (7, 2))]);
        assert_eq!(lair.triggers.get(&1).unwrap().fire_count, 2);

        // Advance era past `expiry_era = 20`: Powercall Soonvar breaks cleanly!
        let broken = lair.tick_era(25, &reg);
        assert_eq!(
            broken,
            vec![(handle.soon_id, BrokenReason::Expired { at_era: 25 })]
        );
    }
}
