// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public verifier inputs for ShieldedFlowPublic. Keep these in process,
//! in the order of the accepted records. Nothing here reads a note opening,
//! a dealer's rows, a seat secret or an admission witness.

use super::{Admission, AdmitStatement, BinZkProfile, FlowAdmissionProof, FlowBatch, FlowBatchShare, FlowEpochKey, FlowShareKeys,
    FlowShareProof, Hash, OpenedFlow, OpeningInputs, Shielded};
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

/// Compare the entire flat verifier run, including the point where the
/// opening starts, and the complete duplex. Destructure exhaustively so
/// a new field in the recorder requires a decision here.
fn same_recording(saved: &Recording, current: &Recording) -> bool {
    use dsig_field::duplex::DuplexTap;
    use dsig_slab::slab_circuit::recording::Flat;
    let Recording {
        profile, public, context,
        flat: Flat { statement, runs, batch_sent, opening },
        tap: DuplexTap { calls, absorbed, squeezed },
    } = saved;
    *profile == current.profile && *public == current.public && *context == current.context
        && *statement == current.flat.statement && *runs == current.flat.runs
        && *batch_sent == current.flat.batch_sent && *opening == current.flat.opening
        && *calls == current.tap.calls && *absorbed == current.tap.absorbed && *squeezed == current.tap.squeezed
}

impl PublicEvidence {
    /// Reopen only at the caller's independently selected packet and
    /// pre-rotation deal. Compare all retained fields in order, including
    /// replies beyond the interpolation basis. Return the fresh signed
    /// reconstruction. Spend, predecessor, expiry and settlement checks
    /// still belong to the parent.
    pub fn reopen(
        &self, notes: &Shielded, batch: &FlowBatch, input: OpeningInputs<'_>,
    ) -> Result<OpenedFlow, String> {
        if input.profile != BinZkProfile::Everyday80 || self.scope != notes.scope()
            || self.sequence != input.seq || self.epoch != input.epoch || self.installed != input.installed
            || &self.key != input.key || &self.checks != input.checks || self.terms != input.terms
        {
            return Err("Flow opening differs from the registered market, scope or deal".into());
        }
        if self.admissions.len() != input.orders.len() || self.replies.len() != input.shares.len()
            || self.replies.len() != input.proofs.len()
        {
            return Err("different number of retained Flow orders or replies".into());
        }
        for (((ct, crowd, proof), _), (wire, rule, actual)) in self.admissions.iter().zip(input.orders) {
            let FlowAdmissionProof { digest, fee_cm, proof: slab } = proof;
            if ct != wire || crowd != rule || *digest != actual.digest || *fee_cm != actual.fee_cm
                || slab != &actual.proof
            {
                return Err("different retained Flow admission".into());
            }
        }
        if self.replies.iter().zip(input.shares.iter().zip(input.proofs))
            .any(|((a, p), (share, proof))| a != share || p != proof)
        {
            return Err("different retained Flow share or proof".into());
        }
        // This checks the waiting spends' escrow, fee and crowd digest,
        // the window, every proof on the same U, signatures and quorum.
        let opened = input.open(notes, batch)?;
        for ((_, saved), (ct, _, proof)) in self.admissions.iter().zip(input.orders) {
            let current = record::admission(&input.terms, &ct.escrow_note_cm, input.key, ct, proof, input.profile)?;
            if !same_recording(saved, &current) {
                return Err("retained Flow verifier recording differs from replay".into());
            }
        }
        Ok(opened)
    }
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

/// Exercise the actual admission, all four replies to a three-seat
/// threshold, and the compiled replay without building a VM proof table.
#[test]
fn registered_opening_requires_every_record() {
    use super::*;
    use crate::solana_squared::{
        flow_admit::FLOW_ADMIT_MAX_LOTS,
        flow_curve::{FlowKeyDeal, FlowOrderSpec, sum_flow_batch},
        flow_keeper::FlowLadder,
    };

    let key = ShieldedKey { asset: 7, pool: wide(&[9; 4]), slack: [0; 2], floor: 1, epoch_slots: 10, out: None };
    let terms = AdmitStatement {
        venue: flow_venue(&key), money: note_asset(NATIVE), goods: note_asset(7),
        ladder: FlowLadder { base: 20, step: 1, size: 100 }, most: FLOW_ADMIT_MAX_LOTS,
    };
    let owner = |asset, n: u8| {
        let (key, guard) = ([n; 32], [n + 1; 32]);
        let note = DrgPool5Note::standard(asset, 60_000, owner_of(&key, &guard), [n; 24]);
        Owned { note, key, guard }
    };
    let (buyer, seller) = (owner(terms.money, 25), owner(terms.goods, 33));
    let notes = Shielded::new(key, [12; 4], [8; 4], 0)
        .shield(vec![buyer.note, seller.note], 0, Opening { exits: vec![], keys: vec![] }, 1).unwrap().after;
    let deal = FlowKeyDeal::deal_seeded([8; 32], 4, 3, 41, 2).unwrap();
    let checks = FlowShareKeys::deal(&deal, 41, 2).unwrap();
    let make = |owned, side, lot_qty, seed| fixture::order(&notes, owned, &deal.epoch_key, terms,
        FlowOrderSpec { side, lot_qty, limit_tick: 0 }, FlowOrderCrowd::TradeNow, 19, seed);
    let (buy, a, _) = make(&buyer, FlowSide::Buy, 3, 12);
    let (sell, b, _) = make(&seller, FlowSide::Sell, 2, 17);
    let sum = sum_flow_batch(&[a.0.clone(), b.0.clone()]);
    let orders = [a, b];
    let (shares, proofs): (Vec<_>, Vec<_>) = [0usize, 2, 3, 1].into_iter().map(|i| {
        let seat = &deal.seat_secrets[i];
        let prover = seat.share_prover(41, 2).unwrap();
        let share = seat.partial_decrypt_in_slot(&prover, &sum, 42).unwrap();
        let proof = seat.prove_share(&prover, &sum, &share).unwrap();
        (share, proof)
    }).unzip();
    let input = OpeningInputs {
        seq: 42, epoch: 7, installed: checks.epoch_ref(7, &deal.epoch_key), key: &deal.epoch_key,
        checks: &checks, terms, profile: BinZkProfile::Everyday80, orders: &orders, shares: &shares, proofs: &proofs,
    };
    let demand = reconstruct_excess_demand(input.key, &sum, 42, &shares).unwrap();
    let clear = FlowClear::clearings(&terms.ladder, &demand)[0];
    let paid = FlowPaid::waiting(clear, &demand, Some(99), vec![buy.spend.made[0], sell.spend.made[0]]).unwrap();
    let batch = FlowBatch { orders: vec![], waiting: vec![buy, sell], paid };
    let prepared = prepare(&notes, batch.clone(), 19, input).unwrap();
    let mut saved = Arc::try_unwrap(prepared.evidence).ok().unwrap();
    let start = std::time::Instant::now();
    let opened = checked::deferring(|| saved.reopen(&notes, &batch, input)).unwrap().unwrap();
    assert_eq!(opened.demand_opt(), Some(&demand));
    assert_eq!(opened.seq(), 42);
    eprintln!("reopened {} admissions and {} signed replies in {:?}",
        saved.admissions.len(), saved.replies.len(), start.elapsed());

    let refused = |s: &PublicEvidence| s.reopen(&notes, &batch, input).is_err();
    saved.scope[0] ^= 1;
    assert!(refused(&saved));
    saved.scope[0] ^= 1;
    saved.admissions.swap(0, 1);
    assert!(refused(&saved));
    saved.admissions.swap(0, 1);
    saved.replies.swap(2, 3);
    assert!(refused(&saved));
    saved.replies.swap(2, 3);
    let extra = saved.replies.pop().unwrap();
    assert!(refused(&saved));
    saved.replies.push(extra);
    let mut changed = shares.clone();
    changed[3].signature[0] ^= 1;
    saved.replies[3].0 = changed[3].clone();
    assert!(saved.reopen(&notes, &batch, OpeningInputs { shares: &changed, ..input }).is_err());
    saved.replies[3].0 = shares[3].clone();

    // Both sides agree on a sequence outside the dealer's window.
    saved.sequence = 43;
    assert!(saved.reopen(&notes, &batch, OpeningInputs { seq: 43, ..input }).is_err());
    saved.sequence = input.seq;
    assert!(saved.reopen(&notes, &batch, OpeningInputs { profile: BinZkProfile::Common128, ..input }).is_err());

    // Alter only the second recording, leaving the original proof and its
    // entire pre-opening transcript in place.
    saved.admissions[1].1.tap.calls.last_mut().unwrap().post_state[0] ^= 1;
    assert_eq!(saved.reopen(&notes, &batch, input).unwrap_err(),
        "retained Flow verifier recording differs from replay");
}
