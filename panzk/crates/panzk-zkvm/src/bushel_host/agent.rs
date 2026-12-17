//! Non-blocking reactive agents on the host: one umem boundary per agent instance, a concurrent
//! `PendingHoleMap` (`HoleId -> AgentPendingForm`) indexed by Clock-Wheel `expiry_era` buckets
//! (`EXPIRY_BUCKET_STRIDE = 64`), an seL4-asymmetric `NotifyCap` `@confluent` mailbox (`0` anchor
//! touches), and the journal entry of every resumed turn ([`crate::agent_continuation`]).

mod snapshot;
mod live;
mod charge;
use charge::Consent;
pub use live::{AgentCallStatus, agent_handler_message};
use live::covers;

use std::collections::{BTreeMap, BTreeSet};

use dsig_hypergraph::kernel_receipt::{ChainKernel, KernelDigest, RegionKernel};

use super::{
    AcceptedReceipt, AssetDelta, BushelHost, BushelId, CallAuthenticator, Digest50, FloorChecker,
    HostError, InstanceId, LogEntry, MethodEntry, NotifyCap, PrincipalId, Submitted, Target, cap_turn_message, cell_target, target_cell,
    digest50, net_deltas, words_bytes,
};
use crate::agent_continuation::{
    AgentPendingForm, ContinuationError, ResumeOutcome, ToolCallSpec, ToolCallTree, ToolFill,
    ToolKernels, TwistPageTurn, TwistPageVk, UmemBoundary, resume_message, tool_call_tree_root,
    ParkedAnswer, ResumeAction, ToolEvidence, resume_with_parked,
};

/// Clock-wheel bucket stride (`PanZk.Bushel.IdealVat.defaultExpiryBucketStride = 64`).
pub const EXPIRY_BUCKET_STRIDE: u64 = 64;

#[inline]
fn expiry_bucket(expiry_era: u64) -> u64 {
    expiry_era / EXPIRY_BUCKET_STRIDE
}

#[derive(Clone, Debug)]
struct AgentSlot {
    owner: PrincipalId,
    boundary: UmemBoundary,
    /// Non-blocking map of concurrent pending holes (`hole_digest -> AgentPendingForm`).
    pending_holes: BTreeMap<Digest50, AgentPendingForm>,
    /// The owner and controller both admit an explicit handler requirement.
    handlers: BTreeMap<Digest50, MethodEntry>,
    /// A verified reply may still be waiting for authorization.
    parked: BTreeMap<Digest50, ParkedAnswer>,
    /// A slot number can refer to another grant after suspension.
    grants: BTreeMap<Digest50, Digest50>,
    /// Clock-wheel bucket index (`expiry_era / 64 -> set of hole digests`).
    expiry_buckets: BTreeMap<u64, BTreeSet<Digest50>>,
    /// `@confluent` OR-semilattice mailbox bitmask receiving `NotifyCap` wake signals (`0` anchor touches).
    mailbox_bits: u64,
    /// Digests of the forms this agent resumed: the calls a later form may name as its parent.
    resumed: BTreeSet<Digest50>,
}

impl AgentSlot {
    fn insert_hole(&mut self, digest: Digest50, form: AgentPendingForm, caps: &super::CapTable) {
        if let Some(grant) = form.bounds.and_then(|b| caps.slot(form.owner, b.cap_slot)) {
            self.grants.insert(digest, super::cap_digest(grant));
        }
        self.restore_hole(digest, form);
    }

    fn restore_hole(&mut self, digest: Digest50, form: AgentPendingForm) {
        if let Some(exp) = form.expiry_era {
            self.expiry_buckets
                .entry(expiry_bucket(exp))
                .or_default()
                .insert(digest);
        }
        self.pending_holes.insert(digest, form);
    }

    fn remove_hole(&mut self, digest: &Digest50) -> Option<AgentPendingForm> {
        let form = self.pending_holes.remove(digest)?;
        self.handlers.remove(digest);
        self.parked.remove(digest);
        self.grants.remove(digest);
        if let Some(exp) = form.expiry_era {
            let b = expiry_bucket(exp);
            if let Some(set) = self.expiry_buckets.get_mut(&b) {
                set.remove(digest);
                if set.is_empty() {
                    self.expiry_buckets.remove(&b);
                }
            }
        }
        Some(form)
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct AgentTable {
    kernels: ToolKernels,
    slots: BTreeMap<Target, AgentSlot>,
    /// Page keys a [`TwistPageTurn`] may name, by digest.
    twist_vks: BTreeMap<Digest50, TwistPageVk>,
}

impl AgentTable {
    pub(super) fn snapshot_is_empty(&self) -> bool {
        self.slots.is_empty() && self.kernels.is_empty() && self.twist_vks.is_empty()
    }

    pub(super) fn contains(&self, target: Target) -> bool {
        self.slots.contains_key(&target)
    }
}

/// The message an owner tags to move a page of its agent: the agent, the boundary root the
/// move starts from, and the turn ([`TwistPageTurn::digest`]: page, key and both page roots).
pub fn agent_twist_message(
    owner: PrincipalId,
    target: Target,
    pre_root: &Digest50,
    turn: &TwistPageTurn,
) -> Digest50 {
    digest50(
        b"bushel.agent.twist.v1",
        &[&words_bytes(&[owner]), &target.bytes(), pre_root, &turn.digest()],
    )
}

/// The message an owner tags to open its agent instance at `genesis`.
pub fn agent_open_message(
    owner: PrincipalId,
    bushel_id: BushelId,
    instance_id: InstanceId,
    genesis: &UmemBoundary,
) -> Digest50 {
    digest50(
        b"bushel.agent.open.v1",
        &[&words_bytes(&[owner, bushel_id, instance_id]), &genesis.root()],
    )
}

/// The message an owner tags to have a whole call tree accepted.
pub fn tool_call_tree_message(root: &Digest50) -> Digest50 {
    digest50(b"bushel.agent.tree.v1", &[root])
}

fn no<T>(what: &'static str) -> Result<T, HostError> {
    Err(HostError::PeerDisagrees { what })
}

fn refused(e: &ContinuationError) -> HostError {
    HostError::PeerDisagrees {
        what: match e {
            ContinuationError::UnknownKernel => "tool call names an unregistered kernel",
            ContinuationError::SpecMismatch(_) => "tool evidence does not match the pinned spec",
            ContinuationError::ToolProof(_) => "tool proof",
            ContinuationError::Membrane(_) => "resume action is not a fill of the pinned membrane",
            ContinuationError::HoleRejected(_) => "membrane refused the resume action",
            ContinuationError::Capability(_) => "capability table refused the resume action",
            ContinuationError::CapabilityBound(_) => "resume action exceeds the capability",
            ContinuationError::Expired => "pending form expired",
            ContinuationError::Tree(_) => "tool call tree",
            ContinuationError::Store(_) => "tool result cell cannot take the result",
        },
    }
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// Let tool calls name this region kernel. Returns its digest.
    pub fn register_region_kernel(&mut self, kernel: RegionKernel) -> KernelDigest {
        self.agents.kernels.register_region(kernel)
    }

    /// Let tool calls name this chain kernel. Returns its digest.
    pub fn register_chain_kernel(&mut self, kernel: ChainKernel) -> KernelDigest {
        self.agents.kernels.register_chain(kernel)
    }

    /// The kernels tool calls on this host may name.
    pub fn tool_kernels(&self) -> &ToolKernels {
        &self.agents.kernels
    }

    /// Let [`TwistPageTurn`]s name this page key. Returns its digest.
    pub fn register_twist_page_vk(&mut self, vk: TwistPageVk) -> Digest50 {
        let digest = vk.digest();
        self.agents.twist_vks.insert(digest, vk);
        digest
    }

    /// Move one `RwTwistPage` of the ready agent instance `(bushel_id, instance_id)` along the
    /// proved Twist chain `turn`, on its owner's tag over [`agent_twist_message`].
    pub fn step_agent_twist(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        turn: &TwistPageTurn,
        tag: &[u8],
    ) -> Result<Submitted, HostError> {
        let target = cell_target(bushel_id, instance_id);
        let Some(slot) = self.agents.slots.get(&target) else {
            return no("agent instance is not open");
        };
        if self.frozen_cell(bushel_id, instance_id) {
            return no("cell frozen");
        }
        if !slot.pending_holes.is_empty() {
            return no("agent is suspended: its pending form pins the boundary");
        }
        let Some(vk) = self.agents.twist_vks.get(&turn.vk) else {
            return no("twist turn names an unregistered page key");
        };
        let (owner, pre) = (slot.owner, slot.boundary.root());
        if !self.verify_tag(owner, &agent_twist_message(owner, target, &pre, turn), tag) {
            return no("twist turn tag");
        }
        let post_boundary = slot.boundary.step_twist(vk, turn).map_err(|e| HostError::PeerDisagrees {
            what: match e {
                ContinuationError::Store(_) => "twist turn does not start at the root the page holds",
                ContinuationError::SpecMismatch(_) => "twist turn names another page key",
                _ => "twist turn proof",
            },
        })?;
        let post = post_boundary.root();
        self.agents.slots.get_mut(&target).expect("checked above").boundary = post_boundary;
        Ok(self.agent_receipt(target, pre, post, &[]))
    }

    /// Open the agent instance `(bushel_id, instance_id)` of a registered bushel for `owner` at
    /// the boundary `genesis`, on the owner's tag over [`agent_open_message`].
    pub fn open_agent_instance(
        &mut self,
        owner: PrincipalId,
        bushel_id: BushelId,
        instance_id: InstanceId,
        genesis: UmemBoundary,
        tag: &[u8],
    ) -> Result<(), HostError> {
        let Some((ms, _)) = self.classes.get(&bushel_id) else {
            return Err(HostError::PeerDisagrees { what: "agent bushel is not registered" });
        };
        if self.cell_occupied(bushel_id, instance_id) {
            return Err(HostError::PeerDisagrees { what: "agent instance already open" });
        }
        if !self.verify_tag(owner, &agent_open_message(owner, bushel_id, instance_id, &genesis), tag) {
            return Err(HostError::PeerDisagrees { what: "agent open tag" });
        }
        let cell_dom = ms.default_domain.unwrap_or(self.home);
        self.agents.slots.insert(
            cell_target(bushel_id, instance_id),
            AgentSlot {
                owner,
                boundary: genesis,
                pending_holes: BTreeMap::new(),
                handlers: BTreeMap::new(),
                grants: BTreeMap::new(),
                parked: BTreeMap::new(),
                expiry_buckets: BTreeMap::new(),
                mailbox_bits: 0,
                resumed: BTreeSet::new(),
            },
        );
        self.anchors
            .entry((bushel_id, instance_id))
            .or_insert(super::AnchorSlot { domain: cell_dom, epoch: 0, frozen_to: None });
        Ok(())
    }

    /// The boundary of an open agent instance.
    pub fn agent_boundary(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&UmemBoundary> {
        self.agents.slots.get(&cell_target(bushel_id, instance_id)).map(|s| &s.boundary)
    }

    /// The first pending hole of an open agent instance (convenience for single-hole callers).
    pub fn agent_pending(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&AgentPendingForm> {
        self.agents
            .slots
            .get(&cell_target(bushel_id, instance_id))?
            .pending_holes
            .values()
            .next()
    }

    /// Full non-blocking `PendingHoleMap` of an open agent instance (`hole_digest -> AgentPendingForm`).
    pub fn agent_pending_holes(
        &self,
        bushel_id: BushelId,
        instance_id: InstanceId,
    ) -> Option<&BTreeMap<Digest50, AgentPendingForm>> {
        self.agents
            .slots
            .get(&cell_target(bushel_id, instance_id))
            .map(|s| &s.pending_holes)
    }

    /// Look up one specific pending hole by its `50 B` digest.
    pub fn agent_pending_hole(
        &self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        hole_id: &Digest50,
    ) -> Option<&AgentPendingForm> {
        self.agents
            .slots
            .get(&cell_target(bushel_id, instance_id))?
            .pending_holes
            .get(hole_id)
    }

    /// Current `@confluent` mailbox bitmask of an open agent instance.
    pub fn agent_mailbox_bits(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<u64> {
        self.agents
            .slots
            .get(&cell_target(bushel_id, instance_id))
            .map(|s| s.mailbox_bits)
    }

    /// seL4-asymmetric `NotifyCap` signal delivery (`PanZk.Bushel.IdealVat.notifyStep`):
    /// deposits `badge` via bitwise-OR into `cap.target`'s `@confluent` mailbox with `0` anchor
    /// touches and `0` spine journal entries, even while the target holds open pending holes!
    pub fn notify_agent(&mut self, cap: &NotifyCap, badge: u64) -> Result<u64, HostError> {
        if !cap.admits_signal(cap.target, badge) {
            return no("notify cap refuses signal right or badge mask");
        }
        let Some(slot) = self.agents.slots.get_mut(&cell_target(cap.target.0, cap.target.1)) else {
            return no("agent instance is not open");
        };
        slot.mailbox_bits |= badge;
        Ok(slot.mailbox_bits)
    }

    /// Clock-wheel bucketed `expiry_era` eviction (`PanZk.Bushel.IdealVat.evictBucketStep`):
    /// evicts all expired pending holes (`expiry_era < anchor.root_era`) in clock-wheel bucket
    /// `bucket_idx` (`expiry_era / EXPIRY_BUCKET_STRIDE`), preserving live holes and other buckets.
    pub fn evict_expired_agent_holes(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        bucket_idx: u64,
    ) -> Vec<Digest50> {
        let now_era = self.anchor.root_era;
        let Some(slot) = self.agents.slots.get_mut(&cell_target(bushel_id, instance_id)) else {
            return Vec::new();
        };
        let Some(candidates) = slot.expiry_buckets.get(&bucket_idx).cloned() else {
            return Vec::new();
        };
        let mut evicted = Vec::new();
        for hole_id in candidates {
            let expired = slot
                .pending_holes
                .get(&hole_id)
                .and_then(|f| f.expiry_era)
                .is_some_and(|exp| exp < now_era);
            if expired {
                slot.remove_hole(&hole_id);
                evicted.push(hole_id);
            }
        }
        evicted
    }

    /// The checks of a form against the agent's slot that do not need its owner's tag.
    fn check_suspend(&self, form: &AgentPendingForm) -> Result<(), HostError> {
        let Some(slot) = self.agents.slots.get(&form.target()) else {
            return no("agent instance is not open");
        };
        if slot.owner != form.owner {
            return no("pending form is not its agent's owner's");
        }
        if self.frozen_cell(form.bushel_id, form.instance_id) {
            return no("cell frozen");
        }
        let digest = form.digest();
        if slot.resumed.contains(&digest) {
            return no("pending hole already resumed");
        }
        if slot.pending_holes.contains_key(&digest) {
            return no("pending hole already registered");
        }
        if form.pre_boundary.root() != slot.boundary.root() {
            return no("pending form does not stop at the agent's boundary");
        }
        if form.expiry_era.is_some_and(|exp| self.anchor.root_era > exp) {
            return no("pending form expired");
        }
        if form.parent.is_some_and(|p| !slot.resumed.contains(&p)) {
            return no("pending form's parent is not a call this agent resumed");
        }
        if form.membrane_vk.is_some() != form.bounds.is_some() {
            return no("pending form pins a membrane without bounds or bounds without a membrane");
        }
        if form.bounds.is_some() && form.profile != self.zk_profile {
            return no("pending form proof profile");
        }
        let known = match &form.spec {
            ToolCallSpec::Kernel { kernel, .. } => self.agents.kernels.region(kernel).is_some(),
            ToolCallSpec::ChainedLearning { kernel, .. } => self.agents.kernels.chain(kernel).is_some(),
            ToolCallSpec::CallTree(_)
            | ToolCallSpec::NotarizedHttps(_)
            | ToolCallSpec::PqTlsnHttps(_)
            | ToolCallSpec::ModelReceipt { .. } => true,
        };
        if !known {
            return no("tool call names an unregistered kernel");
        }
        Ok(())
    }

    /// Register a non-blocking pending hole `form` in the agent's `PendingHoleMap`, on its owner's
    /// tag over [`AgentPendingForm::digest`]. Multiple distinct concurrent holes may be registered
    /// simultaneously without head-of-line blocking!
    pub fn suspend_agent_turn(&mut self, form: &AgentPendingForm, tag: &[u8]) -> Result<Digest50, HostError> {
        self.check_suspend(form)?;
        let digest = form.digest();
        if !self.verify_tag(form.owner, &digest, tag) {
            return Err(HostError::PeerDisagrees { what: "pending form tag" });
        }
        self.agents
            .slots
            .get_mut(&form.target())
            .expect("checked above")
            .insert_hole(digest, form.clone(), &self.caps);
        Ok(digest)
    }

    /// Check `fill` against a specific pending hole `hole_id` and apply it, removing ONLY that
    /// hole from `pending_holes` and preserving any sibling pending holes.
    fn resume_core_hole(
        &mut self,
        target: Target,
        hole_id: Option<&Digest50>,
        fill: &ToolFill,
    ) -> Result<(Digest50, ResumeOutcome), HostError> {
        self.resume_authorized_hole(target, hole_id, fill, Consent::Owner)
    }

    fn resume_authorized_hole(
        &mut self,
        target: Target,
        hole_id: Option<&Digest50>,
        fill: &ToolFill,
        consent: Consent<'_>,
    ) -> Result<(Digest50, ResumeOutcome), HostError> {
        let Some((digest, form)) = self.agents.slots.get(&target).and_then(|s| match hole_id {
            Some(id) => s.pending_holes.get(id).map(|f| (*id, f.clone())),
            None => s.pending_holes.iter().next().map(|(id, f)| (*id, f.clone())),
        }) else {
            return no("agent is not suspended");
        };
        if self.frozen_cell(form.bushel_id, form.instance_id) {
            return no("cell frozen");
        }
        let slot = &self.agents.slots[&target];
        if slot.handlers.get(&digest).is_some_and(|method| {
            self.class(form.bushel_id).is_none_or(|class| !covers(&class.method_table, method))
        }) {
            return no("pending handler unavailable");
        }
        if slot.parked.get(&digest).is_some_and(|e| e.evidence() != &fill.evidence) {
            return no("different reply already parked");
        }
        self.check_resume_consent(&form, fill, consent)?;
        let mut outcome =
            resume_with_parked(&form, fill, &self.agents.kernels, &self.caps, self.anchor.root_era, slot.parked.get(&digest))
                .map_err(|e| refused(&e))?;
        // Verify against the captured form. Apply just this write and debit
        // to the live state, retaining disjoint siblings' results.
        let live = &slot.boundary;
        let captured = &form.pre_boundary;
        if live.c_membrane != captured.c_membrane || live.spent < captured.spent {
            return no("agent boundary changed");
        }
        // Keep the host's fuller tree even when a form disclosed one path.
        // A fresh opening of a blind host view is usable only at the same root.
        if live.store.get_at(&form.result_cell) == captured.store.get_at(&form.result_cell) {
            outcome.post_boundary = live.write(&form.result_cell, &form.spec, &outcome.output)
                .and_then(|b| b.debited(outcome.debit)).map_err(|e| refused(&e))?;
        } else if live.root() != captured.root() {
            return no("agent result cell changed");
        }
        if fill.action.is_some() {
            let bounds = form.bounds.expect("verified action has bounds");
            let Some(cap) = self.caps.slot(form.owner, bounds.cap_slot) else {
                return no("agent capability no longer present");
            };
            if slot.grants.get(&digest) != Some(&super::cap_digest(cap)) {
                return no("agent capability changed");
            }
            if outcome.post_boundary.spent > cap.grant.cap {
                return no("resume action exceeds the capability");
            }
        }
        let handoff = fill.action.as_ref().and_then(|a| a.cap_handoff.as_ref());
        if let Some(handoff) = handoff {
            let turn = handoff.as_cap_turn();
            if !self.verify_tag(
                form.owner,
                &cap_turn_message(form.owner, handoff.cap_turn_seq, &turn),
                &handoff.cap_turn_tag,
            ) {
                return no("cap handoff turn tag");
            }
            if self.cap_turn_seq(form.owner) != handoff.cap_turn_seq {
                return no("cap handoff sequence");
            }
            if self
                .caps
                .check_delegate_slot(
                    form.owner,
                    handoff.cap_slot,
                    handoff.via_slot,
                    &handoff.child,
                    handoff.dst_slot,
                )
                .is_err()
            {
                return no("cap handoff delegation refused");
            }
        }
        if let Some(handoff) = handoff {
            let turn = handoff.as_cap_turn();
            if self
                .cap_turn_logged(form.owner, handoff.cap_turn_seq, &turn, &handoff.cap_turn_tag)
                .is_err()
            {
                return no("cap handoff apply failed");
            }
        }
        let slot = self.agents.slots.get_mut(&target).expect("the pending form's slot");
        slot.remove_hole(&digest);
        slot.boundary = outcome.post_boundary.clone();
        slot.resumed.insert(digest);
        Ok((digest, outcome))
    }

    fn agent_receipt(
        &mut self,
        target: Target,
        nullifier: Digest50,
        next_commit: Digest50,
        deltas: &[AssetDelta],
    ) -> Submitted {
        let (bushel_id, instance_id) = target_cell(target).expect("an agent slot is a host cell");
        let receipt = AcceptedReceipt {
            bushel_id,
            instance_id,
            nullifier,
            next_commit,
            deltas: net_deltas(deltas),
            domain: self.cell_domain(bushel_id, instance_id),
            stale_lag_eras: None,
        };
        self.append(LogEntry::Accepted(receipt))
    }

    /// Resume a specific pending hole `hole_id` of agent instance `(bushel_id, instance_id)`.
    pub fn resume_agent_hole(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        hole_id: &Digest50,
        fill: &ToolFill,
    ) -> Result<Submitted, HostError> {
        let target = cell_target(bushel_id, instance_id);
        let Some(pre) = self.agents.slots.get(&target).map(|s| s.boundary.root()) else {
            return Err(HostError::PeerDisagrees { what: "agent instance is not open" });
        };
        let (_, outcome) = self.resume_core_hole(target, Some(hole_id), fill)?;
        Ok(self.agent_receipt(target, pre, outcome.post_boundary.root(), &outcome.deltas))
    }

    /// Resume the agent instance `(bushel_id, instance_id)` with the fill of its pending form.
    pub fn resume_agent_turn(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        fill: &ToolFill,
    ) -> Result<Submitted, HostError> {
        let target = cell_target(bushel_id, instance_id);
        let Some(pre) = self.agents.slots.get(&target).map(|s| s.boundary.root()) else {
            return Err(HostError::PeerDisagrees { what: "agent instance is not open" });
        };
        let (_, outcome) = self.resume_core_hole(target, None, fill)?;
        Ok(self.agent_receipt(target, pre, outcome.post_boundary.root(), &outcome.deltas))
    }

    /// Accept a whole call tree of one agent, on its owner's tag over [`tool_call_tree_message`].
    pub fn accept_tool_call_tree(
        &mut self,
        tree: &ToolCallTree,
        tree_tag: &[u8],
    ) -> Result<Submitted, HostError> {
        let Some(first) = tree.hops.first() else {
            return no("tool call tree");
        };
        if tool_call_tree_root(&tree.hops) != tree.root {
            return no("tool call tree root");
        }
        let (owner, target) = (first.form.owner, first.form.target());
        if !self.verify_tag(owner, &tool_call_tree_message(&tree.root), tree_tag) {
            return no("tool call tree tag");
        }
        let Some(saved_slot) = self.agents.slots.get(&target).cloned() else {
            return no("agent instance is not open");
        };
        let (saved_caps, saved_log) = (self.caps.clone(), self.log.len());
        let pre = saved_slot.boundary.root();
        let mut deltas = Vec::new();
        let mut run = || -> Result<(), HostError> {
            for hop in &tree.hops {
                if hop.form.owner != owner || hop.form.target() != target {
                    return no("tool call tree");
                }
                self.check_suspend(&hop.form)?;
                let d = hop.form.digest();
                self.agents
                    .slots
                    .get_mut(&target)
                    .expect("checked above")
                    .insert_hole(d, hop.form.clone(), &self.caps);
                let (_, outcome) = self.resume_core_hole(target, Some(&d), &hop.fill)?;
                deltas.extend(outcome.deltas);
            }
            Ok(())
        };
        if let Err(e) = run() {
            self.caps = saved_caps;
            self.agents.slots.insert(target, saved_slot);
            self.log.truncate(saved_log);
            self.heads.truncate(saved_log);
            return Err(e);
        }
        let post = self.agents.slots[&target].boundary.root();
        Ok(self.agent_receipt(target, pre, post, &deltas))
    }
}
