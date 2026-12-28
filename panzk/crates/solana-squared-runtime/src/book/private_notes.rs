// SPDX-License-Identifier: AGPL-3.0-or-later
//! Construct an AcrossInstances leg for a registered, context-bound notes account.
//! Proving runs with the caller, before submission. Admission rechecks the call
//! in the actual batch. The built-in pool instead has a ShieldedKey and shows
//! its banked proof directly to the vault.

use crate::core::{installed, sem_vm_dir};
use crate::wire::{AcrossLeg, AcrossProof};
use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::{
    global_nullifiers::GlobalSpend,
    shielded_amm::{ShieldedKey, View},
    step::{
        Moves, Root, StepError,
        closing::{Place, ProgramCall, ProvenLeg, payword::{PayWordLegCandidate, PayWordLegOp, payword_leg_program_from_bytes}},
    },
};
use std::sync::Mutex;

fn load(
    book: &'static Mutex<Option<&'static SemVmProgram>>,
    name: &str,
    parse: fn(&[u8]) -> Result<SemVmProgram, StepError>,
) -> Result<&'static SemVmProgram, String> {
    let mut cached = book.lock().map_err(super::why)?;
    if let Some(p) = *cached { return Ok(p); }
    let raw = std::fs::read(sem_vm_dir()?.join(name)).map_err(super::why)?;
    Ok(*cached.insert(Box::leak(Box::new(parse(&raw).map_err(super::why)?))))
}

fn across(account: Root, after: View, moves: Moves, leg: ProvenLeg) -> Result<(View, AcrossLeg), String> {
    let bytes = leg.node_bytes().map_err(super::why)?;
    // Enforce the same bounded program framing as /submit before returning it.
    ProgramCall::from_node_bytes(&bytes)?;
    let shown = AcrossProof::Proven(hex::encode(bytes));
    let next = AcrossLeg {
        account, commitment: after.commitment(), lamports: moves.lamports,
        asset: moves.asset, amount: moves.amount, shown,
    };
    Ok((after, next))
}

/// Pass the resulting leg to AcrossInstances with op.salt() and zero fee.
/// Keep the returned view only after observing its commitment in the ledger.
pub fn payword(
    before: &View, key: &ShieldedKey, place: Place, op: &PayWordLegOp, runs: &[GlobalSpend], entropy: [u8; 32],
) -> Result<(View, AcrossLeg), String> {
    static BOOK: Mutex<Option<&'static SemVmProgram>> = Mutex::new(None);
    let c = PayWordLegCandidate::prepare(before, key, place, op, runs, &installed("pool5")?, &installed("payword")?).map_err(super::why)?;
    let book = load(&BOOK, "pool5_payword_leg.semstate", payword_leg_program_from_bytes)?;
    let leg = c.proven_leg(book, installed("payword_leg")?, entropy).map_err(super::why)?;
    across(c.place.key, c.after, c.moves, leg)
}

/// The VK a D12 notes account must already carry. Never turn a legacy
/// account into a MASP as a side effect of submitting a transfer.
pub fn masp_vk(key: &ShieldedKey) -> Result<Root, String> {
    use panzk_zkvm::solana_squared::step::closing::masp::MaspTerms;
    let terms = MaspTerms::small(key, &installed("pool5")?).map_err(super::why)?;
    Ok(terms.proven_key(installed("masp_leg")?.digest()).bound_vk())
}

/// Prove a private transfer on a bound MASP account. Both notes stay
/// inside the same pool. No public asset port is touched by Renew.
pub fn masp_renew(
    before: &View, key: &ShieldedKey, place: Place, salt: Root, spend: &panzk_zkvm::solana_squared::shielded_amm::Spend,
    runs: &[GlobalSpend], entropy: [u8; 32],
) -> Result<(View, AcrossLeg), String> {
    use panzk_zkvm::solana_squared::step::closing::masp::{MaspLegCandidate, MaspSpendOp, masp_leg_program_from_bytes};
    static BOOK: Mutex<Option<&'static SemVmProgram>> = Mutex::new(None);
    let c = MaspLegCandidate::prepare_small(before, key, place, MaspSpendOp::Renew { salt }, spend, runs, &installed("pool5")?).map_err(super::why)?;
    let book = load(&BOOK, "masp_leg.semstate", masp_leg_program_from_bytes)?;
    let leg = c.bound(book, &installed("masp_leg")?, entropy).map_err(super::why)?;
    across(c.place.key, c.after, c.moves, leg)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
    use panzk_zkvm::solana_squared::{
        evidence::Proof,
        shielded_amm::{Opening, Shielded},
        shielded_note::{Owned, Spending, note_asset, owner_of, renew_binding},
        step::{claims::Claim, tx_of},
    };

    #[test]
    fn masp_renewal_binds_place_and_archive() {
        let (inst, acct, salt) = ([21; 4], [22; 4], [23; 4]);
        let key = ShieldedKey::masp([0; 50], [0, 0], 1, 16, None);
        let (sk, guard) = ([1; 32], [2; 32]);
        let owner = owner_of(&sk, &guard);
        let asset = note_asset(7);
        let note = |amount, salt| DrgPool5Note::standard(asset, amount, owner, [salt; 24]);
        let owned = Owned { key: sk, guard, note: note(900, 1) };
        let other = DrgPool5Note::standard(note_asset(8), 900, owner, [5; 24]);
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert(other.commitment()).unwrap();
        let (at, _) = tree.insert(owned.note.commitment()).unwrap();
        let pool = Shielded::new(key, inst, acct, 0)
            .shield(vec![other, owned.note], 0, Opening { exits: vec![], keys: vec![acct] }, 1).unwrap().after;
        let paid = DrgPool5Note::standard(asset, 650, owner_of(&[3; 32], &[4; 32]), [2; 24]);
        let scope = pool.scope();
        let spend = Spending::new(scope, renew_binding(&scope), &owned, at, &tree, [paid, note(250, 3), note(0, 4)], 0)
            .unwrap().prove_machine([31; 32]).unwrap();
        let place = Place { tx: tx_of(&salt, &[], std::iter::once(acct)), nonce: 1, slot: 2, key: acct, inst };
        let archived = pool.renewed(spend.clone(), salt, place.slot).unwrap();
        let (view, leg) = masp_renew(pool.view(), &key, place, salt, &spend, &archived.leg.routed, [32; 32]).unwrap();
        assert_eq!(view.commitment(), archived.after.commitment());
        let Proof::Proven(call) = leg.proof().unwrap() else { panic!("expected a bound program") };
        let vk = masp_vk(&key).unwrap();
        let claim = |slot| Claim::Leg {
            tx: place.tx, key: acct, commitment: leg.commitment, moves: Moves::lamports(0),
            before: pool.commitment(), vk, nonce: place.nonce, slot,
        };
        call.check_node(&inst, &claim(place.slot)).unwrap();
        assert!(call.check_node(&inst, &claim(place.slot + 1)).is_err());
        let mut wrong_key = claim(place.slot);
        if let Claim::Leg { vk, .. } = &mut wrong_key { vk[0] ^= 1; }
        assert!(call.check_node(&inst, &wrong_key).is_err());
        assert!(call.check_node(&[24; 4], &claim(place.slot)).is_err());
        assert!(archived.after.renewed(spend, salt, 3).is_err());
    }
}
