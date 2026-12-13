//! Agents on the host: one umem boundary per agent instance, at most one pending tool call per
//! agent, and the journal entry of every resumed turn ([`crate::agent_continuation`]).
//!
//! An agent instance is `Ready` at a boundary or `Suspended` on one [`AgentPendingForm`].
//! [`BushelHost::suspend_agent_turn`] takes a form its owner tagged that stops at the agent's
//! current boundary; [`BushelHost::resume_agent_turn`] takes the fill of that form, checks it
//! ([`verify_resume`]) against this host's kernels, capability table and anchor era, and moves
//! the agent to the boundary the form and the proved result determine. A resume is journaled as
//! an accepted receipt that consumes the old boundary root and produces the new one.
//! [`BushelHost::accept_tool_call_tree`] takes a whole [`ToolCallTree`] the same way, all hops
//! or none, as one receipt from the first boundary to the last.
//! [`BushelHost::step_agent_twist`] moves one `RwTwistPage` of a ready agent's umem along a
//! verified hiding `UmemTwistZk` chain under a page key the host admitted
//! ([`BushelHost::register_twist_page_vk`]), on its owner's tag; it is journaled the same way.
//! It is the only way an agent's RAM changes between turns: the boundary root a later form
//! pins is the `final_root` of a proved Twist turn, never an unproved write.

use std::collections::{BTreeMap, BTreeSet};

use dsig_hypergraph::kernel_receipt::{ChainKernel, KernelDigest, RegionKernel};

use super::{
    AcceptedReceipt, AssetDelta, BushelHost, BushelId, CallAuthenticator, Digest50, FloorChecker, HostError, InstanceId,
    LogEntry, PrincipalId, Submitted, Target, cap_turn_message, digest50, net_deltas, words_bytes,
};
use crate::agent_continuation::{
    AgentPendingForm, ContinuationError, ResumeOutcome, ToolCallSpec, ToolCallTree, ToolFill, ToolKernels, TwistPageTurn,
    TwistPageVk, UmemBoundary, resume_message, tool_call_tree_root, verify_resume,
};

#[derive(Clone, Debug)]
struct AgentSlot {
    owner: PrincipalId,
    boundary: UmemBoundary,
    pending: Option<AgentPendingForm>,
    /// Digests of the forms this agent resumed: the calls a later form may name as its parent.
    resumed: BTreeSet<Digest50>,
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
}

/// The message an owner tags to move a page of its agent: the agent, the boundary root the
/// move starts from, and the turn ([`TwistPageTurn::digest`]: page, key and both page roots).
pub fn agent_twist_message(owner: PrincipalId, target: Target, pre_root: &Digest50, turn: &TwistPageTurn) -> Digest50 {
    digest50(b"bushel.agent.twist.v1", &[&words_bytes(&[owner, target.0, target.1]), pre_root, &turn.digest()])
}

/// The message an owner tags to open its agent instance at `genesis`.
pub fn agent_open_message(owner: PrincipalId, bushel_id: BushelId, instance_id: InstanceId, genesis: &UmemBoundary) -> Digest50 {
    digest50(b"bushel.agent.open.v1", &[&words_bytes(&[owner, bushel_id, instance_id]), &genesis.root()])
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
            ContinuationError::Store(_) => "tool result cell cannot take the result"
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
    /// proved Twist chain `turn`, on its owner's tag over [`agent_twist_message`]. The chain must
    /// verify under a registered page key ([`TwistPageVk::verify`]) and start at the root the page
    /// holds ([`UmemBoundary::step_twist`]). A suspended agent is refused: its pending form pins
    /// the boundary, and a resume computes the next boundary from it. The journal entry consumes
    /// the old boundary root and produces the new one; nothing moves value.
    pub fn step_agent_twist(
        &mut self,
        bushel_id: BushelId,
        instance_id: InstanceId,
        turn: &TwistPageTurn,
        tag: &[u8],
    ) -> Result<Submitted, HostError> {
        let target = (bushel_id, instance_id);
        let Some(slot) = self.agents.slots.get(&target) else {
            return no("agent instance is not open");
        };
        if self.frozen(bushel_id) {
            return no("bushel frozen");
        }
        if slot.pending.is_some() {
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
    /// the boundary `genesis`, on the owner's tag over [`agent_open_message`]. An instance is
    /// opened once.
    pub fn open_agent_instance(
        &mut self,
        owner: PrincipalId,
        bushel_id: BushelId,
        instance_id: InstanceId,
        genesis: UmemBoundary,
        tag: &[u8],
    ) -> Result<(), HostError> {
        if !self.classes.contains_key(&bushel_id) {
            return Err(HostError::PeerDisagrees { what: "agent bushel is not registered" });
        }
        if self.agents.slots.contains_key(&(bushel_id, instance_id)) {
            return Err(HostError::PeerDisagrees { what: "agent instance already open" });
        }
        if !self.verify_tag(owner, &agent_open_message(owner, bushel_id, instance_id, &genesis), tag) {
            return Err(HostError::PeerDisagrees { what: "agent open tag" });
        }
        self.agents
            .slots
            .insert((bushel_id, instance_id), AgentSlot { owner, boundary: genesis, pending: None, resumed: BTreeSet::new() });
        Ok(())
    }

    /// The boundary of an open agent instance.
    pub fn agent_boundary(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&UmemBoundary> {
        self.agents.slots.get(&(bushel_id, instance_id)).map(|s| &s.boundary)
    }

    /// The form an agent instance is suspended on.
    pub fn agent_pending(&self, bushel_id: BushelId, instance_id: InstanceId) -> Option<&AgentPendingForm> {
        self.agents.slots.get(&(bushel_id, instance_id))?.pending.as_ref()
    }

    /// The checks of a form against the agent's slot that do not need its owner's tag.
    fn check_suspend(&self, form: &AgentPendingForm) -> Result<(), HostError> {
        let Some(slot) = self.agents.slots.get(&form.target()) else {
            return no("agent instance is not open");
        };
        if slot.owner != form.owner {
            return no("pending form is not its agent's owner's");
        }
        if self.frozen(form.bushel_id) {
            return no("bushel frozen");
        }
        if slot.pending.is_some() {
            return no("agent is already suspended");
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
            ToolCallSpec::ChainedLearning { kernel, .. } => { self.agents.kernels.chain(kernel).is_some()
            }
            ToolCallSpec::NotarizedHttps(_)
            | ToolCallSpec::PqTlsnHttps(_)
            | ToolCallSpec::ModelReceipt { .. } => true,
        };
        if !known {
            return no("tool call names an unregistered kernel");
        }
        Ok(())
    }

    /// Suspend an agent's turn on `form`, on its owner's tag over [`AgentPendingForm::digest`].
    /// The form must stop at the root of the agent's current boundary (in any view of it: the
    /// form opens only the regions its call touches), and the agent must not be suspended.
    /// Returns the form's digest.
    pub fn suspend_agent_turn(&mut self, form: &AgentPendingForm, tag: &[u8]) -> Result<Digest50, HostError> {
        self.check_suspend(form)?;
        let digest = form.digest();
        if !self.verify_tag(form.owner, &digest, tag) {
            return Err(HostError::PeerDisagrees { what: "pending form tag" });
        }
        self.agents.slots.get_mut(&form.target()).expect("checked above").pending = Some(form.clone());
        Ok(digest)
    }

    /// Check `fill` against the agent's pending form and apply it: any capability delegation is
    /// taken as a logged capability turn, and the agent moves to the boundary the form and the
    /// proved result determine. Nothing changes when the fill is refused.
    fn resume_core(&mut self, target: Target, fill: &ToolFill) -> Result<(Digest50, ResumeOutcome), HostError> {
        let Some(form) = self.agents.slots.get(&target).and_then(|s| s.pending.clone()) else {
            return no("agent is not suspended");
        };
        if self.frozen(form.bushel_id) {
            return no("bushel frozen");
        }
        if !self.verify_tag(form.owner, &resume_message(&form, &fill.evidence, fill.action.as_ref()), &fill.resume_tag) {
            return no("resume tag");
        }
        let outcome =
            verify_resume(&form, fill, &self.agents.kernels, &self.caps, self.anchor.root_era).map_err(|e| refused(&e))?;
        let handoff = fill.action.as_ref().and_then(|a| a.cap_handoff.as_ref());
        if let Some(handoff) = handoff {
            let turn = handoff.as_cap_turn();
            if !self.verify_tag(form.owner, &cap_turn_message(form.owner, handoff.cap_turn_seq, &turn), &handoff.cap_turn_tag) {
                return no("cap handoff turn tag");
            }
            if self.cap_turn_seq(form.owner) != handoff.cap_turn_seq {
                return no("cap handoff sequence");
            }
            if self
                .caps
                .check_delegate_slot(form.owner, handoff.cap_slot, handoff.via_slot, &handoff.child, handoff.dst_slot)
                .is_err()
            {
                return no("cap handoff delegation refused");
            }
        }
        if let Some(handoff) = handoff {
            let turn = handoff.as_cap_turn();
            if self.cap_turn_logged(form.owner, handoff.cap_turn_seq, &turn, &handoff.cap_turn_tag).is_err() {
                return no("cap handoff apply failed");
            }
        }
        let digest = form.digest();
        let slot = self.agents.slots.get_mut(&target).expect("the pending form's slot");
        slot.pending = None;
        slot.boundary = outcome.post_boundary.clone();
        slot.resumed.insert(digest);
        Ok((digest, outcome))
    }

    fn agent_receipt(&mut self, target: Target, nullifier: Digest50, next_commit: Digest50, deltas: &[AssetDelta]) -> Submitted {
        let receipt = AcceptedReceipt {
            bushel_id: target.0,
            instance_id: target.1,
            nullifier,
            next_commit,
            deltas: net_deltas(deltas),
            domain: self.home,
            stale_lag_eras: None,
        };
        self.append(LogEntry::Accepted(receipt))
    }

    /// Resume the agent instance `(bushel_id, instance_id)` with the fill of its pending form.
    /// The journal entry consumes the root of the boundary the form stopped at and produces the
    /// root of the boundary with the proved result written, with the action's debit.
    pub fn resume_agent_turn(&mut self, bushel_id: BushelId, instance_id: InstanceId, fill: &ToolFill) -> Result<Submitted, HostError> {
        let target = (bushel_id, instance_id);
        let Some(pre) = self.agents.slots.get(&target).map(|s| s.boundary.root()) else {
            return Err(HostError::PeerDisagrees { what: "agent instance is not open" });
        };
        let (_, outcome) = self.resume_core(target, fill)?;
        Ok(self.agent_receipt(target, pre, outcome.post_boundary.root(), &outcome.deltas))
    }

    /// Accept a whole call tree of one agent, on its owner's tag over [`tool_call_tree_message`]:
    /// every hop is suspended and resumed in order as [`Self::suspend_agent_turn`] and
    /// [`Self::resume_agent_turn`] would, and when one is refused the host is as it was before
    /// the first. The one journal entry consumes the first hop's boundary root and produces the
    /// last hop's, with the hops' net debit; the boundaries in between are cut.
    pub fn accept_tool_call_tree(&mut self, tree: &ToolCallTree, tree_tag: &[u8]) -> Result<Submitted, HostError> {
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
                self.agents.slots.get_mut(&target).expect("checked above").pending = Some(hop.form.clone());
                let (_, outcome) = self.resume_core(target, &hop.fill)?;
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
