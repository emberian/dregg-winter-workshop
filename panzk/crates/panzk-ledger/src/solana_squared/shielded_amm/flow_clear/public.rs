// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public verifier inputs for ShieldedFlowPublic. Keep these in process,
//! in the order of the accepted records. Nothing here reads a note opening,
//! a dealer's rows, a seat secret or an admission witness.

use super::{Admission, AdmitStatement, BinZkProfile, FlowBatchShare, FlowEpochKey, FlowShareKeys,
    FlowShareProof, Hash, OpeningInputs};
use crate::solana_squared::flow_admit::record::{self, Recording};
use std::sync::Arc;

/// Admission proofs, the accepted verifier transcripts and the original
/// signed replies with their proofs. These are inputs to the parent proof.
/// They do not authorize a closing, or replace the predecessor's epoch pin.
pub struct PublicEvidence {
    pub scope: Hash,
    pub epoch: u64,
    pub sequence: u64,
    pub installed: Hash,
    pub key: FlowEpochKey,
    pub checks: FlowShareKeys,
    pub terms: AdmitStatement,
    pub admissions: Vec<(Admission, Recording)>,
    pub replies: Vec<(FlowBatchShare, FlowShareProof)>,
}

impl OpeningInputs<'_> {
    /// Called after the native receiver has checked this very input.
    /// The flat receiver runs even when a native admission is cached.
    pub(super) fn evidence(&self, scope: Hash) -> Result<Arc<PublicEvidence>, String> {
        if self.profile != BinZkProfile::Everyday80 {
            return Err("the D12 Flow admission receiver requires Everyday80 Chain".into());
        }
        if self.shares.len() != self.proofs.len() {
            return Err("Flow replies and proof rows differ in length".into());
        }
        let mut admissions = Vec::with_capacity(self.orders.len());
        for order @ (ct, _, proof) in self.orders {
            let run = record::admission(&self.terms, &ct.escrow_note_cm, self.key, ct, proof, self.profile)?;
            admissions.push((order.clone(), run));
        }
        Ok(Arc::new(PublicEvidence {
            scope,
            epoch: self.epoch,
            sequence: self.seq,
            installed: self.installed,
            key: self.key.clone(),
            checks: self.checks.clone(),
            terms: self.terms,
            admissions,
            replies: self.shares.iter().cloned().zip(self.proofs.iter().cloned()).collect(),
        }))
    }
}

#[cfg(test)]
pub(super) fn check_retained(saved: &PublicEvidence, scope: Hash, input: OpeningInputs<'_>) {
    use crate::solana_squared::shielded_note::words;
    assert_eq!(saved.scope, scope);
    assert_eq!(saved.sequence, input.seq);
    assert_eq!(saved.epoch, input.epoch);
    assert_eq!(saved.installed, input.installed);
    assert_eq!(saved.checks.epoch_ref(saved.epoch, &saved.key), input.installed);
    assert_eq!(saved.terms, input.terms);
    assert_eq!(saved.admissions.len(), input.orders.len());
    for ((order, run), original) in saved.admissions.iter().zip(input.orders) {
        assert_eq!(order.0, original.0);
        assert_eq!(order.1, original.1);
        assert_eq!(order.2.to_bytes(), original.2.to_bytes());
        assert_eq!(run.profile, input.profile);
        assert_eq!(run.public[..4], words(&original.0.escrow_note_cm));
        assert_eq!(run.public[4..8], words(&original.2.fee_cm));
        assert_eq!(run.public[8..], words(&original.2.digest));
        assert!(run.flat.runs.iter().map(|r| r.kind).eq([0, 1, 1, 3]));
        assert!(run.tap.absorbed.starts_with(&run.flat.statement[3..3 + run.flat.statement[1] as usize]));
    }
    assert!(saved.replies.iter().map(|p| &p.0).eq(input.shares));
    assert!(saved.replies.iter().map(|p| &p.1).eq(input.proofs));
    assert!(OpeningInputs { profile: BinZkProfile::Common128, ..input }.evidence(scope).is_err());
}
