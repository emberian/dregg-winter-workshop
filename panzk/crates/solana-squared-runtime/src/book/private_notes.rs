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
