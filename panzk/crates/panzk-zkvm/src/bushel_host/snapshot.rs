//! Canonical persistent state of the `BushelHost` embedded in `spined`.
//!
//! V2 appends a nonempty agent table to the existing V1 payload, rebuilding its
//! expiry index on load. Empty agent tables retain V1 for byte-stable checkpoints.
//! V3 commits to oracle policy supplied by the restoring host. Directly installed
//! method and identity registries are still unsupported.

use std::collections::{BTreeMap, BTreeSet};

use dsig_binfield::BinZkProfile;
use dsig_slab::zk::ZkPcsMode;

use super::*;
use crate::residual_membrane::ResidualCircuitVk;
use crate::spined::{
    Dec, SpinedError, get_domain, get_grant, get_meta_state, get_table, put_domain, put_grant,
    put_meta_state, put_table, put_u32, put_u64,
};

const MAGIC: &[u8; 8] = b"BUSHSNP1";
const AGENT_MAGIC: &[u8; 8] = b"BUSHSNP2";
const ORACLE_MAGIC: &[u8; 8] = b"BUSHSNP3";

pub(super) fn count(out: &mut Vec<u8>, n: usize) {
    put_u64(out, n as u64);
}

pub(super) fn get_count(d: &mut Dec<'_>, width: usize) -> Result<usize, SpinedError> {
    let n = usize::try_from(d.u64()?)
        .map_err(|_| SpinedError::Malformed("snapshot count does not fit usize"))?;
    if width == 0 || n > d.remaining() / width {
        return Err(SpinedError::Malformed("snapshot count exceeds its input"));
    }
    Ok(n)
}

pub(super) fn put_blob(out: &mut Vec<u8>, bytes: &[u8]) {
    put_u64(out, bytes.len() as u64);
    out.extend_from_slice(bytes);
}

pub(super) fn get_blob<'a>(d: &mut Dec<'a>) -> Result<&'a [u8], SpinedError> {
    let n =
        usize::try_from(d.u64()?).map_err(|_| SpinedError::Malformed("snapshot blob length"))?;
    d.take(n)
}

fn put_optional_u64(out: &mut Vec<u8>, value: Option<u64>) {
    out.push(u8::from(value.is_some()));
    put_u64(out, value.unwrap_or(0));
}

fn get_optional_u64(d: &mut Dec<'_>) -> Result<Option<u64>, SpinedError> {
    let present = d.flag()?;
    let value = d.u64()?;
    match (present, value) {
        (false, 0) => Ok(None),
        (true, _) => Ok(Some(value)),
        _ => Err(SpinedError::Malformed(
            "non-canonical optional snapshot word",
        )),
    }
}

fn put_deltas(out: &mut Vec<u8>, deltas: &[AssetDelta]) {
    count(out, deltas.len());
    for delta in deltas {
        put_u64(out, delta.asset);
        put_u64(out, delta.delta);
    }
}

fn get_deltas(d: &mut Dec<'_>) -> Result<Vec<AssetDelta>, SpinedError> {
    let n = get_count(d, 16)?;
    let mut deltas = Vec::with_capacity(n);
    for _ in 0..n {
        deltas.push(AssetDelta {
            asset: d.u64()?,
            delta: d.u64()?,
        });
    }
    Ok(deltas)
}

fn put_tab_state(out: &mut Vec<u8>, state: &TabState) {
    for cell in state.cells() {
        put_u64(out, cell);
    }
}

fn get_tab_state(d: &mut Dec<'_>) -> Result<TabState, SpinedError> {
    Ok(TabState {
        asset: d.u64()?,
        budget: d.u64()?,
        grace: d.u64()?,
        expiry: d.u64()?,
        settled: d.u64()?,
        closed: d.u64()?,
        payer: d.u64()?,
        payee: d.u64()?,
    })
}

fn put_cap_turn(out: &mut Vec<u8>, turn: &CapTurn) {
    match turn {
        CapTurn::Mint { slot } => {
            out.push(0);
            put_u32(out, *slot);
        }
        CapTurn::Delegate {
            cap_slot,
            via_slot,
            child,
            dst_slot,
        } => {
            out.push(1);
            put_u32(out, *cap_slot);
            put_u32(out, *via_slot);
            put_u32(out, *dst_slot);
            put_grant(out, child);
        }
        CapTurn::Revoke { slot } => {
            out.push(2);
            put_u32(out, *slot);
        }
        CapTurn::Drop { slot } => {
            out.push(3);
            put_u32(out, *slot);
        }
    }
}

fn get_cap_turn(d: &mut Dec<'_>) -> Result<CapTurn, SpinedError> {
    Ok(match d.u8()? {
        0 => CapTurn::Mint { slot: d.u32()? },
        1 => CapTurn::Delegate {
            cap_slot: d.u32()?,
            via_slot: d.u32()?,
            dst_slot: d.u32()?,
            child: get_grant(d)?,
        },
        2 => CapTurn::Revoke { slot: d.u32()? },
        3 => CapTurn::Drop { slot: d.u32()? },
        _ => return Err(SpinedError::Malformed("capability turn tag")),
    })
}

fn refusal_from_code(code: [u8; 2]) -> Option<Refusal> {
    use AuthFailure::*;
    Some(match code {
        [0, 0] => Refusal::Auth(BadCallTag),
        [0, 1] => Refusal::Auth(BadLinkTag),
        [0, 2] => Refusal::Auth(NotAnAttenuation),
        [0, 3] => Refusal::Auth(GrantExpired),
        [0, 4] => Refusal::Auth(WrongSequence),
        [0, 5] => Refusal::Auth(AnchorExpired),
        [0, 6] => Refusal::Auth(UnknownTarget),
        [0, 7] => Refusal::Auth(BadAuthorityProof),
        [0, 8] => Refusal::Auth(BadRuleTag),
        [0, 9] => Refusal::Auth(BadDischargeTag),
        [0, 10] => Refusal::Auth(BadOracleTranscript),
        [0, 11] => Refusal::Auth(BadOracleCaveat),
        [0, 12] => Refusal::Auth(DischargeExpired),
        [0, 13] => Refusal::Auth(DischargeReplayed),
        [0, 14] => Refusal::Auth(TargetMismatch),
        [0, 15] => Refusal::Auth(NoCapability),
        [0, 16] => Refusal::Auth(UnboundIdentity),
        [0, 17] => Refusal::Auth(GenesisMismatch),
        [0, 18] => Refusal::Auth(UnusedOrForeignDischarge),
        [1, 0] => Refusal::Tab(TabRefusal::UnauthorizedCaller),
        [1, 1] => Refusal::Tab(TabRefusal::BudgetExceeded),
        [1, 2] => Refusal::Tab(TabRefusal::GraceNotElapsed),
        [1, 3] => Refusal::Tab(TabRefusal::AlreadyClosed),
        [1, 4] => Refusal::Tab(TabRefusal::StaleTick),
        [1, 5] => Refusal::Tab(TabRefusal::ExpiryRegress),
        [2, 0] => Refusal::Meta(MetaRefusal::UnauthorizedCaller),
        [2, 1] => Refusal::Meta(MetaRefusal::FloorRegression),
        [2, 2] => Refusal::Meta(MetaRefusal::LayoutIncompatible),
        [2, 3] => Refusal::Meta(MetaRefusal::MeasureNotReduced),
        [2, 4] => Refusal::Meta(MetaRefusal::GoodhartFeatureLoss),
        [2, 5] => Refusal::Meta(MetaRefusal::PendingHandler),
        [3, 0] => Refusal::Register(RegisterRefusal::IdTaken),
        [3, 1] => Refusal::Register(RegisterRefusal::FloorRegression),
        [3, 2] => Refusal::Register(RegisterRefusal::VkNotTableDigest),
        [3, 3] => Refusal::Register(RegisterRefusal::NotController),
        [3, 4] => Refusal::Register(RegisterRefusal::MeasureMismatch),
        [4, 0] => Refusal::OffSpine(OffSpineRefusal::NeedsAnchor),
        [4, 1] => Refusal::OffSpine(OffSpineRefusal::HeldOffSpine),
        [4, 2] => Refusal::OffSpine(OffSpineRefusal::NotHeld),
        [4, 3] => Refusal::OffSpine(OffSpineRefusal::NotUnanimous),
        [4, 4] => Refusal::OffSpine(OffSpineRefusal::BrokenChain),
        [4, 5] => Refusal::OffSpine(OffSpineRefusal::ChallengeOpen),
        [4, 6] => Refusal::OffSpine(OffSpineRefusal::CellNotOwned),
        [4, 7] => Refusal::OffSpine(OffSpineRefusal::CellExited),
        [4, 8] => Refusal::OffSpine(OffSpineRefusal::BadCellOpening),
        [4, 9] => Refusal::OffSpine(OffSpineRefusal::EscrowExceeded),
        [5, 0] => Refusal::Migration(MigrationRefusal::Frozen),
        [5, 1] => Refusal::Migration(MigrationRefusal::NoFinality),
        [5, 2] => Refusal::Migration(MigrationRefusal::StaleEpoch),
        [5, 3] => Refusal::Migration(MigrationRefusal::SnapshotMismatch),
        [5, 4] => Refusal::Migration(MigrationRefusal::WrongTarget),
        [6, 0] => Refusal::Payword(PaywordRefusal::PayeeNotWorker),
        [6, 1] => Refusal::Payword(PaywordRefusal::ForeignChainId),
        [6, 2] => Refusal::Payword(PaywordRefusal::InvalidParams),
        [6, 3] => Refusal::Payword(PaywordRefusal::AlreadyPinned),
        [6, 4] => Refusal::Payword(PaywordRefusal::NotPinned),
        [6, 5] => Refusal::Payword(PaywordRefusal::MalformedVoucher),
        [6, 6] => Refusal::Payword(PaywordRefusal::TabIdMismatch),
        [6, 7] => Refusal::Payword(PaywordRefusal::AllowanceIdMismatch),
        [6, 8] => Refusal::Payword(PaywordRefusal::StaleOrOutOfRange),
        [6, 9] => Refusal::Payword(PaywordRefusal::StepTooLarge),
        [6, 10] => Refusal::Payword(PaywordRefusal::InvalidPreimage),
        [6, 11] => Refusal::Payword(PaywordRefusal::BudgetExceeded),
        [6, 12] => Refusal::Payword(PaywordRefusal::AlreadyClosed),
        _ => return None,
    })
}

fn put_log_entry(out: &mut Vec<u8>, entry: &LogEntry) {
    match entry {
        LogEntry::Accepted(receipt) => {
            out.push(0);
            put_u64(out, receipt.bushel_id);
            put_u64(out, receipt.instance_id);
            out.extend_from_slice(&receipt.nullifier);
            out.extend_from_slice(&receipt.next_commit);
            put_deltas(out, &receipt.deltas);
            put_domain(out, &receipt.domain);
            put_optional_u64(out, receipt.stale_lag_eras);
        }
        LogEntry::Refused(receipt) => {
            out.push(1);
            put_u64(out, receipt.bushel_id);
            put_u64(out, receipt.instance_id);
            out.extend_from_slice(&receipt.commit);
            put_u64(out, receipt.caller);
            put_u64(out, receipt.era);
            out.extend_from_slice(&receipt.reason.code());
        }
        LogEntry::CapTurn(receipt) => {
            out.push(2);
            put_u64(out, receipt.actor);
            put_u64(out, receipt.seq);
            put_u64(out, receipt.affected_node);
            put_cap_turn(out, &receipt.turn);
            out.extend_from_slice(&receipt.pre_root);
            out.extend_from_slice(&receipt.post_root);
            out.push(u8::from(receipt.cap_digest.is_some()));
            if let Some(digest) = &receipt.cap_digest {
                out.extend_from_slice(digest);
            }
            put_u64(out, receipt.revoked_count as u64);
        }
    }
}

fn get_log_entry(d: &mut Dec<'_>) -> Result<LogEntry, SpinedError> {
    Ok(match d.u8()? {
        0 => LogEntry::Accepted(AcceptedReceipt {
            bushel_id: d.u64()?,
            instance_id: d.u64()?,
            nullifier: d.arr()?,
            next_commit: d.arr()?,
            deltas: get_deltas(d)?,
            domain: get_domain(d)?,
            stale_lag_eras: get_optional_u64(d)?,
        }),
        1 => {
            let receipt = RefusalReceipt {
                bushel_id: d.u64()?,
                instance_id: d.u64()?,
                commit: d.arr()?,
                caller: d.u64()?,
                era: d.u64()?,
                reason: refusal_from_code(d.arr()?)
                    .ok_or(SpinedError::Malformed("unknown refusal code"))?,
            };
            LogEntry::Refused(receipt)
        }
        2 => {
            let actor = d.u64()?;
            let seq = d.u64()?;
            let affected_node = d.u64()?;
            let turn = get_cap_turn(d)?;
            let pre_root = d.arr()?;
            let post_root = d.arr()?;
            let cap_digest = if d.flag()? { Some(d.arr()?) } else { None };
            let revoked_count =
                usize::try_from(d.u64()?).map_err(|_| SpinedError::Malformed("revoked count"))?;
            LogEntry::CapTurn(CapTurnReceipt {
                actor,
                seq,
                turn,
                affected_node,
                pre_root,
                post_root,
                cap_digest,
                revoked_count,
            })
        }
        _ => return Err(SpinedError::Malformed("bushel log entry tag")),
    })
}

fn put_payword(out: &mut Vec<u8>, anchor: &TabPaywordAnchor) {
    for bytes in [
        &anchor.payword_id,
        &anchor.allowance_id,
        &anchor.chain_id,
        &anchor.pay_root,
        &anchor.last_tip,
    ] {
        out.extend_from_slice(bytes);
    }
    put_u32(out, anchor.settled_ticks);
    put_u32(out, anchor.max_ticks);
    put_u64(out, anchor.fee_per_tick);
    put_u32(out, anchor.max_step_ticks);
    put_u64(out, anchor.worker);
}

fn get_payword(d: &mut Dec<'_>) -> Result<TabPaywordAnchor, SpinedError> {
    Ok(TabPaywordAnchor {
        payword_id: d.arr()?,
        allowance_id: d.arr()?,
        chain_id: d.arr()?,
        pay_root: d.arr()?,
        last_tip: d.arr()?,
        settled_ticks: d.u32()?,
        max_ticks: d.u32()?,
        fee_per_tick: d.u64()?,
        max_step_ticks: d.u32()?,
        worker: d.u64()?,
    })
}

fn put_peer_params(out: &mut Vec<u8>, params: &PeerCohortParams) {
    put_u64(out, params.asset);
    put_u64(out, params.escrow);
    put_u32(out, params.depth);
    put_u64(out, params.challenge_eras);
    count(out, params.cohort.len());
    for member in &params.cohort {
        put_u64(out, *member);
    }
    count(out, params.owners.len());
    for (cell, owner) in &params.owners {
        put_u64(out, *cell);
        put_u64(out, *owner);
    }
}

fn get_peer_params(d: &mut Dec<'_>) -> Result<PeerCohortParams, SpinedError> {
    let asset = d.u64()?;
    let escrow = d.u64()?;
    let depth = d.u32()?;
    let challenge_eras = d.u64()?;
    let n = get_count(d, 8)?;
    let mut cohort = Vec::with_capacity(n);
    for _ in 0..n {
        cohort.push(d.u64()?);
    }
    let n = get_count(d, 16)?;
    let mut owners = BTreeMap::new();
    for _ in 0..n {
        let cell = d.u64()?;
        let owner = d.u64()?;
        if owners.insert(cell, owner).is_some() {
            return Err(SpinedError::Malformed("duplicate peer cell owner"));
        }
    }
    let params = PeerCohortParams {
        cohort,
        asset,
        escrow,
        depth,
        challenge_eras,
        owners,
    };
    if !params.well_formed() {
        return Err(SpinedError::Malformed("invalid peer cohort parameters"));
    }
    Ok(params)
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// Bind registered oracle terms and the delegated calls that require them.
    /// Verifier keys, current credential and grant roots and the latest snapshot
    /// must be authenticated independently of this policy commitment.
    pub fn oracle_policy_digest(&self) -> Option<Digest50> {
        if self.zktls_caveats.is_empty() && self.pqtlsn_caveats.is_empty()
            && self.zkml_caveats.is_empty() && self.delegated_oracles.is_empty()
        {
            return None;
        }
        fn registry<T>(out: &mut Vec<u8>, entries: &BTreeMap<(u64, u64), T>, digest: impl Fn(&T) -> Digest50) {
            count(out, entries.len());
            for (&(verifier, id), terms) in entries {
                put_u64(out, verifier);
                put_u64(out, id);
                out.extend_from_slice(&digest(terms));
            }
        }
        let mut out = Vec::new();
        registry(&mut out, &self.zktls_caveats, |c| c.digest());
        registry(&mut out, &self.pqtlsn_caveats, |c| c.digest());
        registry(&mut out, &self.zkml_caveats, |c| c.caveat.digest());
        count(&mut out, self.delegated_oracles.len());
        for (&(root, (bushel, object)), conditions) in &self.delegated_oracles {
            put_u64(&mut out, root);
            put_u64(&mut out, bushel);
            put_u64(&mut out, object);
            let mut keys: Vec<_> = conditions.iter().map(|c| (c.verifier, c.caveat_id)).collect();
            keys.sort_unstable();
            count(&mut out, keys.len());
            for (verifier, id) in keys {
                put_u64(&mut out, verifier);
                put_u64(&mut out, id);
            }
        }
        Some(digest50(b"bushel.snapshot.oracle-policy/v1", &[&out]))
    }
}

impl<A: CallAuthenticator + Clone, F: FloorChecker + Clone> BushelHost<A, F> {
    /// Save a local Bushel checkpoint. Keep the bytes private and durably pin
    /// the returned digest outside the backup before acknowledging the action.
    /// This covers Bushel state only. A Spine node also needs its own journal.
    pub fn export_checkpoint(&self) -> Result<(Vec<u8>, Digest50), SpinedError> {
        if self.pay_vaults.settle_dom() != self.host_id {
            return Err(SpinedError::Unencodable("vault ledger must be bound to host"));
        }
        let bytes = self.snapshot_bytes()?;
        let pin = digest50(b"bushel.checkpoint/v1", &[&bytes]);
        Ok((bytes, pin))
    }

    /// Restore using a freshly configured base and the latest independently
    /// authenticated checkpoint digest. Loading a digest from the backup itself
    /// cannot detect rollback. The embedder supplies current authority roots
    /// and must advance the clock before admitting new work.
    pub fn restore_checkpoint(base: &Self, bytes: &[u8], latest: &Digest50) -> Result<Self, SpinedError> {
        if digest50(b"bushel.checkpoint/v1", &[bytes]) != *latest {
            return Err(SpinedError::Malformed("bushel checkpoint differs from trusted head"));
        }
        Self::from_snapshot_bytes(base, bytes)
    }

    // AgentTable::valid_for checks agent intersections on both codec paths.
    // Also check the three ordinary maps, including images without agents.
    fn snapshot_cells_disjoint(&self) -> bool {
        self.class_instances.keys().all(|key| !self.tabs.contains_key(key))
            && self.peer_cohorts.keys().all(|key| {
                !self.tabs.contains_key(key) && !self.class_instances.contains_key(key)
            })
            && self.paywords.keys().all(|key| !self.holds.contains_key(key))
    }

    pub(crate) fn snapshot_bytes(&self) -> Result<Vec<u8>, SpinedError> {
        if !self.snapshot_cells_disjoint() {
            return Err(SpinedError::Unencodable("incompatible cell states"));
        }
        if !self.issuer_hooks.is_empty()
            || !self.method_circuits.is_empty()
            || self.content_addressed
            || self.identities != Default::default()
        {
            return Err(SpinedError::Unencodable(
                "snapshot codec needs extending for a directly installed method, issuer hook or identity registry",
            ));
        }
        let include_agents = !self.agents.snapshot_is_empty();
        let mut out = if let Some(pin) = self.oracle_policy_digest() {
            let mut header = ORACLE_MAGIC.to_vec();
            header.extend_from_slice(&pin);
            header.push(u8::from(include_agents));
            header
        } else if include_agents {
            AGENT_MAGIC.to_vec()
        } else {
            MAGIC.to_vec()
        };
        out.extend_from_slice(&self.host_id);
        out.push(self.zk_profile.id());
        out.push(match self.zk_pcs_mode {
            ZkPcsMode::Uniform => 2,
        });
        put_u64(&mut out, self.anchor.root_era);
        put_u64(&mut out, self.anchor.now_era);
        put_domain(&mut out, &self.home);

        count(&mut out, self.classes.len());
        for (bushel, (meta, seq)) in &self.classes {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *seq);
            put_meta_state(&mut out, meta);
        }
        count(&mut out, self.tabs.len());
        for ((bushel, instance), (state, seq)) in &self.tabs {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *instance);
            put_u64(&mut out, *seq);
            put_tab_state(&mut out, state);
        }
        count(&mut out, self.holds.len());
        for ((bushel, instance), hold) in &self.holds {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *instance);
            put_u64(&mut out, hold.base_seq);
            out.extend_from_slice(&hold.base_commit);
            put_u64(&mut out, hold.held_at_era);
            put_optional_u64(&mut out, hold.contest_initiated_era);
            put_deltas(&mut out, &hold.deltas);
            put_u64(&mut out, hold.turns);
            out.extend_from_slice(&hold.chain);
            out.push(u8::from(hold.membrane.is_some()));
            if let Some(membrane) = &hold.membrane {
                out.push(membrane.profile.id());
                out.extend_from_slice(&membrane.c_membrane);
                put_blob(&mut out, &membrane.vk.to_wire_bytes());
            }
        }
        count(&mut out, self.anchors.len());
        for (&(bushel, instance), slot) in &self.anchors {
            put_u64(&mut out, bushel);
            put_u64(&mut out, instance);
            put_domain(&mut out, &slot.domain);
            put_u64(&mut out, slot.epoch);
            out.push(u8::from(slot.frozen_to.is_some()));
            if let Some(domain) = &slot.frozen_to {
                put_domain(&mut out, domain);
            }
        }

        put_u64(&mut out, self.caps.next);
        count(&mut out, self.caps.nodes.len());
        for (node_id, node) in &self.caps.nodes {
            put_u64(&mut out, *node_id);
            count(&mut out, node.slots.len());
            for (slot, cap) in &node.slots {
                put_u32(&mut out, *slot);
                put_u64(&mut out, cap.id);
                count(&mut out, cap.ancestors.len());
                for ancestor in &cap.ancestors {
                    put_u64(&mut out, *ancestor);
                }
                put_grant(&mut out, &cap.grant);
            }
        }
        count(&mut out, self.caps.turns.len());
        for (actor, turns) in &self.caps.turns {
            put_u64(&mut out, *actor);
            put_u64(&mut out, *turns);
        }
        count(&mut out, self.consumed_discharges.len());
        for (verifier, nonce) in &self.consumed_discharges {
            put_u64(&mut out, *verifier);
            put_u64(&mut out, *nonce);
        }
        count(&mut out, self.dark_settled_slots.len());
        for (auction, slot) in &self.dark_settled_slots {
            out.extend_from_slice(auction);
            put_u32(&mut out, *slot);
        }
        count(&mut out, self.consumed_co_receipt_nullifiers.len());
        for nf in &self.consumed_co_receipt_nullifiers {
            out.extend_from_slice(nf);
        }
        count(&mut out, self.consumed_issuer_hooks.len());
        for (asset, c48) in &self.consumed_issuer_hooks {
            put_u64(&mut out, *asset);
            out.extend_from_slice(c48);
        }
        count(&mut out, self.paywords.len());
        for ((bushel, instance), anchor) in &self.paywords {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *instance);
            put_payword(&mut out, anchor);
        }
        count(&mut out, self.floor_tables.len());
        for (digest, table) in &self.floor_tables {
            out.extend_from_slice(digest);
            put_table(&mut out, table);
        }
        count(&mut out, self.class_turn_nullifiers.len());
        for nullifier in &self.class_turn_nullifiers {
            out.extend_from_slice(nullifier);
        }
        count(&mut out, self.class_instances.len());
        for ((bushel, instance), state) in &self.class_instances {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *instance);
            out.extend_from_slice(state);
        }
        count(&mut out, self.peer_cohorts.len());
        for ((bushel, instance), hold) in &self.peer_cohorts {
            put_u64(&mut out, *bushel);
            put_u64(&mut out, *instance);
            put_peer_params(&mut out, &hold.params);
            let leaves: Vec<_> = hold
                .object
                .nodes
                .iter()
                .filter(|((height, _), _)| *height == 0)
                .collect();
            count(&mut out, leaves.len());
            for ((_, index), leaf) in leaves {
                put_u64(&mut out, *index);
                out.extend_from_slice(leaf);
            }
            put_u64(&mut out, hold.seq);
            put_optional_u64(&mut out, hold.synced_at_era);
            put_optional_u64(&mut out, hold.contest_initiated_era);
            count(&mut out, hold.exited.len());
            for cell in &hold.exited {
                put_u64(&mut out, *cell);
            }
            put_u64(&mut out, hold.paid);
            put_u64(&mut out, hold.calls);
        }
        count(&mut out, self.log.len());
        for entry in &self.log {
            put_log_entry(&mut out, entry);
        }
        put_blob(&mut out, &self.pay_vaults.snapshot_bytes());
        put_blob(&mut out, &self.op_bonds.snapshot_bytes());
        if include_agents {
            self.agents.put_snapshot(self, &mut out)?;
        }
        Ok(out)
    }

    pub(crate) fn from_snapshot_bytes(base: &Self, bytes: &[u8]) -> Result<Self, SpinedError> {
        let mut d = Dec(bytes);
        let magic = d.take(8)?;
        let (pin, include_agents) = if magic == ORACLE_MAGIC {
            (Some(d.arr::<50>()?), d.flag()?)
        } else if magic == MAGIC || magic == AGENT_MAGIC {
            (None, magic == AGENT_MAGIC)
        } else {
            return Err(SpinedError::Malformed("bushel snapshot magic"));
        };
        if pin != base.oracle_policy_digest() {
            return Err(SpinedError::Malformed("bushel snapshot oracle policy differs from deployment"));
        }
        let mut out = base.clone();
        out.agents = agent::AgentTable::default();
        out.host_id = d.arr()?;
        out.zk_profile = BinZkProfile::from_id(d.u8()?)
            .ok_or(SpinedError::Malformed("snapshot proof profile"))?;
        out.zk_pcs_mode = match d.u8()? {
            2 => ZkPcsMode::Uniform,
            _ => return Err(SpinedError::Malformed("snapshot PCS mode")),
        };
        if out.host_id != base.host_id
            || out.zk_profile != base.zk_profile
            || out.zk_pcs_mode != base.zk_pcs_mode
        {
            return Err(SpinedError::Malformed(
                "bushel snapshot deployment or proof floor differs from genesis",
            ));
        }
        out.anchor = AnchorView {
            root_era: d.u64()?,
            now_era: d.u64()?,
        };
        out.home = get_domain(&mut d)?;

        let n = get_count(&mut d, 16)?;
        out.classes.clear();
        for _ in 0..n {
            let bushel = d.u64()?;
            let seq = d.u64()?;
            let meta = get_meta_state(&mut d)?;
            if meta.vk != table_digest(&meta.method_table)
                || out.classes.insert(bushel, (meta, seq)).is_some()
            {
                return Err(SpinedError::Malformed(
                    "invalid or duplicate class in snapshot",
                ));
            }
        }
        let n = get_count(&mut d, 88)?;
        out.tabs.clear();
        for _ in 0..n {
            let key = (d.u64()?, d.u64()?);
            let seq = d.u64()?;
            let state = get_tab_state(&mut d)?;
            if out.tabs.insert(key, (state, seq)).is_some() {
                return Err(SpinedError::Malformed("duplicate tab in snapshot"));
            }
        }
        let n = get_count(&mut d, 8 + 8 + 50 + 8 + 9 + 8 + 8 + 50 + 1)?;
        out.holds.clear();
        for _ in 0..n {
            let key = (d.u64()?, d.u64()?);
            let base_seq = d.u64()?;
            let base_commit = d.arr()?;
            let held_at_era = d.u64()?;
            let contest_initiated_era = get_optional_u64(&mut d)?;
            let deltas = get_deltas(&mut d)?;
            let turns = d.u64()?;
            let chain = d.arr()?;
            let membrane = if d.flag()? {
                let profile = BinZkProfile::from_id(d.u8()?)
                    .ok_or(SpinedError::Malformed("membrane proof profile"))?;
                let c_membrane = d.arr()?;
                let vk = ResidualCircuitVk::from_wire_bytes(get_blob(&mut d)?)
                    .map_err(|_| SpinedError::Malformed("residual membrane verification key"))?;
                Some(PinnedMembrane {
                    vk,
                    c_membrane,
                    profile,
                })
            } else {
                None
            };
            let hold = OffSpineSession {
                base_seq,
                base_commit,
                held_at_era,
                contest_initiated_era,
                deltas,
                turns,
                chain,
                membrane,
            };
            if out.holds.insert(key, hold).is_some() {
                return Err(SpinedError::Malformed("duplicate off-spine hold"));
            }
        }
        let n = get_count(&mut d, 26)?;
        out.anchors.clear();
        for _ in 0..n {
            let bushel = d.u64()?;
            let instance = d.u64()?;
            let domain = get_domain(&mut d)?;
            let epoch = d.u64()?;
            let frozen_to = if d.flag()? {
                Some(get_domain(&mut d)?)
            } else {
                None
            };
            if out
                .anchors
                .insert((bushel, instance), AnchorSlot { domain, epoch, frozen_to })
                .is_some()
            {
                return Err(SpinedError::Malformed("duplicate cell anchor"));
            }
        }

        out.caps = CapTable::new();
        out.caps.next = d.u64()?;
        let n = get_count(&mut d, 16)?;
        let mut cap_ids = BTreeSet::new();
        for _ in 0..n {
            let node_id = d.u64()?;
            if out.caps.nodes.contains_key(&node_id) {
                return Err(SpinedError::Malformed("duplicate capability node"));
            }
            let slots = get_count(&mut d, 12)?;
            let node = out.caps.nodes.entry(node_id).or_insert_with(CapNode::new);
            for _ in 0..slots {
                let slot = d.u32()?;
                let id = d.u64()?;
                let ancestors_n = get_count(&mut d, 8)?;
                let mut ancestors = Vec::with_capacity(ancestors_n);
                for _ in 0..ancestors_n {
                    let ancestor = d.u64()?;
                    if ancestor >= out.caps.next {
                        return Err(SpinedError::Malformed("capability ancestor beyond next id"));
                    }
                    ancestors.push(ancestor);
                }
                let grant = get_grant(&mut d)?;
                if slot >= CAP_NODE_SLOTS
                    || id >= out.caps.next
                    || grant.holder != node_id
                    || grant.slice_end().is_none()
                    || !cap_ids.insert(id)
                {
                    return Err(SpinedError::Malformed("invalid capability slot"));
                }
                node.write(
                    slot,
                    Some(CapSlot {
                        id,
                        ancestors,
                        grant,
                    }),
                );
            }
        }
        let n = get_count(&mut d, 16)?;
        out.caps.turns.clear();
        for _ in 0..n {
            let actor = d.u64()?;
            let turns = d.u64()?;
            if out.caps.turns.insert(actor, turns).is_some() {
                return Err(SpinedError::Malformed("duplicate capability turn counter"));
            }
        }
        let n = get_count(&mut d, 16)?;
        out.consumed_discharges.clear();
        for _ in 0..n {
            if !out.consumed_discharges.insert((d.u64()?, d.u64()?)) {
                return Err(SpinedError::Malformed("duplicate consumed discharge"));
            }
        }
        let n = get_count(&mut d, 54)?;
        out.dark_settled_slots.clear();
        for _ in 0..n {
            if !out.dark_settled_slots.insert((d.arr()?, d.u32()?)) {
                return Err(SpinedError::Malformed(
                    "duplicate settled dark-auction slot",
                ));
            }
        }
        let n = get_count(&mut d, 50)?;
        out.consumed_co_receipt_nullifiers.clear();
        for _ in 0..n {
            if !out.consumed_co_receipt_nullifiers.insert(d.arr()?) {
                return Err(SpinedError::Malformed(
                    "duplicate consumed co-receipt nullifier",
                ));
            }
        }
        let n = get_count(&mut d, 56)?;
        out.consumed_issuer_hooks.clear();
        for _ in 0..n {
            if !out.consumed_issuer_hooks.insert((d.u64()?, d.arr()?)) {
                return Err(SpinedError::Malformed(
                    "duplicate consumed issuer hook discharge",
                ));
            }
        }
        let n = get_count(&mut d, 16 + 192)?;
        out.paywords.clear();
        for _ in 0..n {
            let key = (d.u64()?, d.u64()?);
            let anchor = get_payword(&mut d)?;
            if !out.tabs.contains_key(&key) || out.paywords.insert(key, anchor).is_some() {
                return Err(SpinedError::Malformed(
                    "PayWord anchor without one tab, or duplicated",
                ));
            }
        }
        let n = get_count(&mut d, 54)?;
        out.floor_tables.clear();
        for _ in 0..n {
            let digest = d.arr()?;
            let table = get_table(&mut d)?;
            if table_digest(&table) != digest || out.floor_tables.insert(digest, table).is_some() {
                return Err(SpinedError::Malformed("invalid or duplicate floor table"));
            }
        }
        let n = get_count(&mut d, 50)?;
        out.class_turn_nullifiers.clear();
        for _ in 0..n {
            if !out.class_turn_nullifiers.insert(d.arr()?) {
                return Err(SpinedError::Malformed("duplicate class-turn nullifier"));
            }
        }
        let n = get_count(&mut d, 66)?;
        out.class_instances.clear();
        for _ in 0..n {
            let key = (d.u64()?, d.u64()?);
            if out.class_instances.insert(key, d.arr()?).is_some() {
                return Err(SpinedError::Malformed("duplicate class instance"));
            }
        }
        let n = get_count(&mut d, 16)?;
        out.peer_cohorts.clear();
        for _ in 0..n {
            let key = (d.u64()?, d.u64()?);
            let params = get_peer_params(&mut d)?;
            let leaves = get_count(&mut d, 58)?;
            let mut object = SaltedSparseMerkleObject::new(params.depth)
                .ok_or(SpinedError::Malformed("peer object depth"))?;
            let mut seen_leaves = BTreeSet::new();
            for _ in 0..leaves {
                let index = d.u64()?;
                let leaf = d.arr()?;
                if !seen_leaves.insert(index) || !object.set_leaf(index, leaf) {
                    return Err(SpinedError::Malformed(
                        "duplicate or invalid peer object leaf index",
                    ));
                }
            }
            let seq = d.u64()?;
            let synced_at_era = get_optional_u64(&mut d)?;
            let contest_initiated_era = get_optional_u64(&mut d)?;
            let exited_n = get_count(&mut d, 8)?;
            let mut exited = BTreeSet::new();
            for _ in 0..exited_n {
                let cell = d.u64()?;
                if cell >> params.depth != 0 || !exited.insert(cell) {
                    return Err(SpinedError::Malformed(
                        "duplicate or invalid exited peer cell",
                    ));
                }
            }
            let paid = d.u64()?;
            let calls = d.u64()?;
            if paid > params.escrow {
                return Err(SpinedError::Malformed(
                    "peer cohort paid more than its escrow",
                ));
            }
            let hold = PeerCohortHold {
                params,
                object,
                seq,
                synced_at_era,
                contest_initiated_era,
                exited,
                paid,
                calls,
            };
            if out.peer_cohorts.insert(key, hold).is_some() {
                return Err(SpinedError::Malformed("duplicate peer cohort"));
            }
        }
        if !out.snapshot_cells_disjoint() {
            return Err(SpinedError::Malformed("incompatible cell states"));
        }
        let n = get_count(&mut d, 1)?;
        out.log.clear();
        out.heads.clear();
        for _ in 0..n {
            let entry = get_log_entry(&mut d)?;
            let head = digest50(b"bushel.log.chain", &[&out.log_head(), &entry.digest()]);
            out.log.push(entry);
            out.heads.push(head);
        }
        out.pay_vaults = VaultLedger::from_snapshot_bytes(get_blob(&mut d)?)
            .ok_or(SpinedError::Malformed("vault ledger snapshot"))?;
        out.op_bonds = BondLedger::from_snapshot_bytes(get_blob(&mut d)?)
            .ok_or(SpinedError::Malformed("bond ledger snapshot"))?;
        if include_agents {
            out.agents = agent::AgentTable::read_snapshot(&out, &mut d)?;
        }
        d.end()?;
        if out.pay_vaults.settle_dom() != out.host_id || !out.verify_log() {
            return Err(SpinedError::Malformed(
                "bushel snapshot ledger domain or log chain",
            ));
        }
        Ok(out)
    }
}
