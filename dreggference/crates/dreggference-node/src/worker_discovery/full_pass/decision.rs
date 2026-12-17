//! Delegate collection of all capacity receipts for one buyer-selected award.
//! The parent Lair records this narrow obligation. The operator queues still
//! own the holds. Neither admission nor completion authorizes a payment.
//!
//! Admit only the award and output leaves prepared by the buyer. Keep the
//! original tender, reservation wires and parent tip independently. Use one
//! publication directory across controllers and reconcile a stale book with
//! Book::catch_up before proceeding.

use super::queue::{Acceptance, Observation, Proposal};
use super::{sha256, Award, BuyerPolicy, Digest, FullPassTender};
use dreggference_sdk::provider_market::ReservationRequest;
use dreggference_wire::mldsa44::MLDSA44_PK_LEN;
use panzk_zkvm::{
    captp_vat::WormholeSigner,
    lair::obligations::{portal, Book},
};
use std::path::Path;

/// The owner signs the exact ordered reservations before delegating. A
/// replacement gets to retrieve these holds, never to run a new auction.
/// The SDK market remains responsible for one award per tender ID.
pub struct ReservationTask<'a> {
    tender: &'a FullPassTender,
    award: &'a Award,
    requests: &'a [ReservationRequest],
    id: Digest,
}

impl FullPassTender {
    /// Rebuild from retained buyer inputs on restart. This checks shape and
    /// identity only. Admission and completion each require fresh observations.
    pub fn reservation_task<'a>(
        &'a self,
        award: &'a Award,
        policy: &BuyerPolicy,
        requests: &'a [ReservationRequest],
    ) -> Result<ReservationTask<'a>, String> {
        let plan = &award.plan;
        plan.check_budget(policy).map_err(|e| e.to_string())?;
        if plan.request != self.request()
            || plan.leases.len() != requests.len()
            || award.routes.len() != requests.len()
            || plan.leases.iter().map(|l| u64::from(l.ticks)).sum::<u64>()
                != u64::from(policy.ticks)
        {
            return Err("expected the complete original award".into());
        }
        plan.check_terms(&requests.iter().map(|r| r.terms).collect::<Vec<_>>())
            .map_err(|e| e.to_string())?;
        let mut id = sha256(&[
            b"dreggference/full-pass/collect/v1",
            &self.request().to_bytes(),
            &policy.ticks.to_le_bytes(),
            &policy.cap.to_le_bytes(),
            &policy.max_price.to_le_bytes(),
            &[u8::from(policy.incumbent.is_some())],
            &policy.incumbent.unwrap_or_default(),
            &policy.switch_cost.to_le_bytes(),
        ]);
        for (index, hold) in requests.iter().enumerate() {
            if hold.index != index
                || hold.plan != *plan
                || hold.operator != award.routes[index].operator
                || requests[..index]
                    .iter()
                    .any(|prev| prev.leaf == hold.leaf || prev.operator == hold.operator)
            {
                return Err("wrong reservation, route or output".into());
            }
            let wire = hold.to_bytes().map_err(|e| e.to_string())?;
            id = sha256(&[b"dreggference/full-pass/child/v1", &id, &wire]);
        }
        Ok(ReservationTask {
            tender: self,
            award,
            requests,
            id,
        })
    }
}

impl ReservationTask<'_> {
    pub fn id(&self) -> Digest {
        self.id
    }

    /// Use the same proposal at the operator queue and the buyer verifier.
    pub fn proposal(&self, index: usize) -> Option<Proposal<'_>> {
        let r = self.requests.get(index)?;
        Some(Proposal {
            tender: self.tender,
            award: self.award,
            lease_index: index,
            offer: &r.offer,
            terms: r.terms,
            leaf: r.leaf,
            activate_before: r.activate_before,
        })
    }

    /// Owner approval does not take a provider slot.
    pub fn admit(
        &self,
        obs: Observation<'_>,
        book: &mut Book,
        dir: &Path,
        owner: &dyn WormholeSigner,
        delegate: [u8; MLDSA44_PK_LEN],
        executor: &dyn WormholeSigner,
    ) -> Result<bool, String> {
        for i in 0..self.requests.len() {
            self.proposal(i).unwrap().checked(obs, obs.slot)?;
        }
        let portal = portal().map_err(|e| e.to_string())?;
        book.admit(&portal, dir, self.id, delegate, owner, executor)
            .map_err(|e| e.to_string())
    }

    /// Recheck every hold, including the current roster and activation
    /// deadline. A renewed signature on the same statement is the same result.
    fn receipt(&self, obs: Observation<'_>, receipts: &[Acceptance]) -> Result<Digest, String> {
        if receipts.len() != self.requests.len() {
            return Err("incomplete capacity receipts".into());
        }
        let mut result = self.id;
        for (i, receipt) in receipts.iter().enumerate() {
            let statement = self.proposal(i).unwrap().verify(obs, receipt)?;
            result = sha256(&[b"dreggference/full-pass/accepted/v1", &result, &statement]);
        }
        Ok(result)
    }

    /// Verify the child evidence as well as the signed parent decision.
    /// A delegate can publish a digest directly through Book. That assertion
    /// alone never substitutes for the operators' live capacity receipts.
    pub fn check_current(
        &self,
        obs: Observation<'_>,
        receipts: &[Acceptance],
        book: &Book,
        dir: &Path,
    ) -> Result<(), String> {
        let expected = self.receipt(obs, receipts)?;
        let recorded = book.entries().get(&self.id).and_then(|job| job.terminal);
        if recorded != Some(expected) {
            return Err("missing or different reservation decision".into());
        }
        let portal = portal().map_err(|e| e.to_string())?;
        book.check_current(&portal, dir).map_err(|e| e.to_string())
    }

    /// True for a new publication, false for the same live decision after
    /// acknowledgment loss. Historical completion alone cannot reactivate a hold.
    pub fn finish(
        &self,
        obs: Observation<'_>,
        receipts: &[Acceptance],
        book: &mut Book,
        dir: &Path,
        delegate: &dyn WormholeSigner,
        executor: &dyn WormholeSigner,
    ) -> Result<bool, String> {
        let terminal = self.receipt(obs, receipts)?;
        let portal = portal().map_err(|e| e.to_string())?;
        book.finish(&portal, dir, self.id, terminal, delegate, executor)
            .map_err(|e| e.to_string())
    }
}

#[cfg(test)]
mod tests;
