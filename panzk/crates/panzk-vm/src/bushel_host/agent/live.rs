//! A live class owes each admitted handler until delivery or expiry.
use super::*;
use crate::bushel_host::table_digest;

/// Both signers commit to the captured form and exact method descriptor.
pub fn agent_handler_message(form: &AgentPendingForm, method: &MethodEntry) -> Digest50 {
    digest50(
        b"bushel.agent.handler.v1",
        &[&form.digest(), &table_digest(std::slice::from_ref(method))],
    )
}

pub(super) fn covers(table: &[MethodEntry], required: &MethodEntry) -> bool {
    let mut matching = table.iter().filter(|m| m.selector == required.selector);
    matching.next() == Some(required) && matching.next().is_none()
}

/// Local inspection only. No proof, keys or captured state are copied.
/// Spending still requires a freshly checked membrane proof and owner tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AgentCallStatus {
    pub handler: Option<MethodEntry>,
    pub handler_available: bool,
    pub parked_output: Option<Digest50>,
    pub expired: bool,
    pub frozen: bool,
    pub spent: u64,
    /// Maximum debit allowed by the pinned grant and form alone.
    /// None for a read-only call or unavailable grant. An expired form
    /// with a still available grant has zero headroom.
    pub grant_headroom: Option<u64>,
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// Inspect a suspended call after registration or recovery. The grant
    /// limit ignores application predicates and is never a spend permit.
    pub fn agent_call_status(
        &self,
        bushel: BushelId,
        instance: InstanceId,
        id: &Digest50,
    ) -> Option<AgentCallStatus> {
        let slot = self.agents.slots.get(&cell_target(bushel, instance))?;
        let form = slot.pending_holes.get(id)?;
        let handler = slot.handlers.get(id).copied();
        let spent = slot.boundary.spent;
        let now = self.anchor.root_era;
        let expired = form.expiry_era.is_some_and(|end| now > end);
        let grant_headroom = form.bounds.and_then(|b| {
            let cap = self.caps.slot(form.owner, b.cap_slot)?;
            if slot.grants.get(id) != Some(&super::super::cap_digest(cap))
                || now > cap.grant.expiry_era
            {
                return None;
            }
            let grant = self
                .caps
                .invoke_via_slot(form.owner, b.cap_slot, b.target, b.op_bit)
                .ok()?;
            Some(if expired { 0 } else { grant.cap.checked_sub(spent)?.min(b.max_spend) })
        });
        Some(AgentCallStatus {
            handler,
            handler_available: handler.is_none_or(|m| {
                self.class(bushel)
                    .is_some_and(|c| covers(&c.method_table, &m))
            }),
            parked_output: slot.parked.get(id).map(ParkedAnswer::output),
            expired,
            frozen: self.frozen_cell(bushel, instance),
            spent,
            grant_headroom,
        })
    }

    /// Reserve a reply handler that may be installed by a later upgrade.
    /// The controller must consent because the reservation limits future upgrades.
    pub fn suspend_agent_for_method(
        &mut self,
        form: &AgentPendingForm,
        method: &MethodEntry,
        owner_tag: &[u8],
        controller_tag: &[u8],
    ) -> Result<Digest50, HostError> {
        self.check_suspend(form)?;
        let Some(class) = self.class(form.bushel_id) else {
            return no("unknown agent class");
        };
        let message = agent_handler_message(form, method);
        if !self.verify_tag(form.owner, &message, owner_tag)
            || !self.verify_tag(class.controller, &message, controller_tag)
        {
            return no("agent handler authorization");
        }
        let id = form.digest();
        let slot = self
            .agents
            .slots
            .get_mut(&form.target())
            .expect("checked above");
        slot.insert_hole(id, form.clone(), &self.caps);
        slot.handlers.insert(id, *method);
        Ok(id)
    }

    /// Inspect the first live call whose handler would become unavailable.
    pub fn missing_agent_handler(
        &self,
        bushel: BushelId,
        proposed: &[MethodEntry],
    ) -> Option<(InstanceId, Digest50, MethodEntry)> {
        for (&target, slot) in self.agents.slots.range(cell_target(bushel, 0)..=Target::new(bushel, dregg_authmesh::ObjectName([u8::MAX; dregg_authmesh::OBJECT_NAME_LEN]))) {
            let Some((_, instance)) = target_cell(target) else { continue };
            for (&id, method) in &slot.handlers {
                let form = &slot.pending_holes[&id];
                if form
                    .expiry_era
                    .is_none_or(|end| self.anchor.root_era <= end)
                    && !covers(proposed, method)
                {
                    return Some((instance, id, *method));
                }
            }
        }
        None
    }

    /// Check the answer against the captured request. Delivery and effects
    /// require a separate authorized turn.
    pub fn park_agent_reply(
        &mut self,
        bushel: BushelId,
        instance: InstanceId,
        id: &Digest50,
        evidence: &ToolEvidence,
    ) -> Result<Digest50, HostError> {
        let target = cell_target(bushel, instance);
        let Some(form) = self.agent_pending_hole(bushel, instance, id) else {
            return no("agent is not suspended");
        };
        if self.frozen_cell(bushel, instance) {
            return no("cell frozen");
        }
        if form
            .expiry_era
            .is_some_and(|end| self.anchor.root_era > end)
        {
            return no("pending form expired");
        }
        if let Some(existing) = self.agents.slots[&target].parked.get(id) {
            if existing.evidence() != evidence {
                return no("different reply already parked");
            }
            if matches!(form.spec, ToolCallSpec::CallTree(_)) {
                return Ok(existing.output());
            }
        }
        let checked = ParkedAnswer::verify(form, evidence.clone(), &self.agents.kernels)
            .map_err(|e| refused(&e))?;
        let output = checked.output();
        self.agents.slots.get_mut(&target).expect("checked above").parked.insert(*id, checked);
        Ok(output)
    }

    pub fn agent_parked_reply(
        &self,
        bushel: BushelId,
        instance: InstanceId,
        id: &Digest50,
    ) -> Option<&ToolEvidence> {
        self.agents.slots.get(&cell_target(bushel, instance))?.parked.get(id).map(ParkedAnswer::evidence)
    }

    /// Deliver the retained reply through the ordinary authorization path.
    pub fn resume_parked_agent(
        &mut self,
        bushel: BushelId,
        instance: InstanceId,
        id: &Digest50,
        action: Option<ResumeAction>,
        resume_tag: &[u8],
    ) -> Result<Submitted, HostError> {
        let Some(evidence) = self.agent_parked_reply(bushel, instance, id).cloned() else {
            return no("no parked reply");
        };
        self.resume_agent_hole(
            bushel,
            instance,
            id,
            &ToolFill {
                evidence,
                action,
                resume_tag: resume_tag.to_vec(),
            },
        )
    }
}
