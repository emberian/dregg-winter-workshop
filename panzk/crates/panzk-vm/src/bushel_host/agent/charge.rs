//! Fixed price charged resumes for a parked ModelReceipt.
//!
//! The owner approves the pending form, captured capability, designated
//! checker and *exact* membrane statement before learning the result.
//! The checker later endorses the complete parked evidence for this
//! approval. Bushel verifies the worker signature and pinned query. The
//! owner trusts the designated checker to verify the encrypted arithmetic.
//! See PanZk.Bushel.AuthorizedCharge. The resulting debit is a Bushel
//! meter entry and asset delta. External settlement is a separate action.
use super::*;
use crate::residual_membrane::MembraneFillStatement;

pub(super) enum Consent<'a> {
    Owner,
    Fixed {
        checker: PrincipalId,
        owner_tag: &'a [u8],
    },
}

impl<A: CallAuthenticator, F: FloorChecker> BushelHost<A, F> {
    /// Owner signs the host-bound version of this message for an already
    /// suspended model call. A reused capability slot cannot change the
    /// original grant or authorize another price.
    pub fn model_charge_message(
        &self,
        target: Target,
        hole: &Digest50,
        checker: PrincipalId,
        statement: &MembraneFillStatement,
    ) -> Result<Digest50, HostError> {
        let Some(slot) = self.agents.slots.get(&target) else {
            return no("agent instance is not open");
        };
        let Some(form) = slot.pending_holes.get(hole) else {
            return no("agent is not suspended");
        };
        let (ToolCallSpec::ModelReceipt { .. }, Some(bounds), Some(vk), Some(grant)) = (
            &form.spec,
            form.bounds,
            &form.membrane_vk,
            slot.grants.get(hole),
        ) else {
            return no("expected a bounded model call with a captured grant");
        };
        if form.owner == checker
            || statement.vk_digest != vk.vk_digest
            || statement.c_membrane != form.pre_boundary.c_membrane
            || statement
                .outputs
                .get(1)
                .is_none_or(|&price| price == 0 || price > bounds.max_spend)
        {
            return no("invalid fixed model charge");
        }
        Ok(digest50(
            b"bushel.agent.model.charge.v1",
            &[hole, grant, &checker.to_le_bytes(), &statement.to_bytes()],
        ))
    }

    /// The checker signs the host-bound version of this message only
    /// after validating the retained response against the original call.
    pub fn model_completion_message(
        approval: &Digest50,
        evidence: &ToolEvidence,
    ) -> Result<Digest50, HostError> {
        if !matches!(evidence, ToolEvidence::ModelReceipt { .. }) {
            return no("expected model receipt");
        }
        let encoded = evidence
            .to_wire_bytes()
            .map_err(|_| HostError::PeerDisagrees {
                what: "model receipt encoding",
            })?;
        Ok(digest50(
            b"bushel.agent.model.completion.v1",
            &[approval, &encoded],
        ))
    }

    pub(super) fn check_resume_consent(
        &self,
        form: &AgentPendingForm,
        fill: &ToolFill,
        consent: Consent<'_>,
    ) -> Result<(), HostError> {
        let (signer, message) = match consent {
            Consent::Owner => (
                form.owner,
                resume_message(form, &fill.evidence, fill.action.as_ref()),
            ),
            Consent::Fixed { checker, owner_tag } => {
                let Some(action) = &fill.action else {
                    return no("missing charge");
                };
                if action.cap_handoff.is_some() {
                    return no("fixed charge cannot delegate a capability");
                }
                let approval = self.model_charge_message(
                    form.target(),
                    &form.digest(),
                    checker,
                    &action.fill_stmt,
                )?;
                if !self.verify_tag(form.owner, &approval, owner_tag) {
                    return no("model charge tag");
                }
                (
                    checker,
                    Self::model_completion_message(&approval, &fill.evidence)?,
                )
            }
        };
        if !self.verify_tag(signer, &message, &fill.resume_tag) {
            return no("resume tag");
        }
        Ok(())
    }

    /// Consume a parked reply under prior owner consent and a fresh
    /// checker endorsement. Uses the same atomic write, spend bound,
    /// capability continuity, and journal path as owner-directed resumes.
    pub fn resume_charged_model(
        &mut self,
        target: Target,
        hole: &Digest50,
        action: ResumeAction,
        checker: PrincipalId,
        owner_tag: &[u8],
        checker_tag: &[u8],
    ) -> Result<Submitted, HostError> {
        let Some(slot) = self.agents.slots.get(&target) else {
            return no("agent instance is not open");
        };
        let pre = slot.boundary.root();
        let Some(evidence) = slot.parked.get(hole).map(|p| p.evidence().clone()) else {
            return no("no parked reply");
        };
        let fill = ToolFill {
            evidence,
            action: Some(action),
            resume_tag: checker_tag.to_vec(),
        };
        let (_, outcome) = self.resume_authorized_hole(
            target,
            Some(hole),
            &fill,
            Consent::Fixed { checker, owner_tag },
        )?;
        Ok(self.agent_receipt(target, pre, outcome.post_boundary.root(), &outcome.deltas))
    }
}
