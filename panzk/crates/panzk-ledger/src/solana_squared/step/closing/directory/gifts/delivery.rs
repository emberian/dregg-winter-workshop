// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prover for the opt-in three-leg gift books. The directory debits a gift,
//! a state-preserving paired account checks the following credit, and the
//! shield is still owed to the ordinary notes verifier. No keys are installed.

use std::{path::{Path, PathBuf}, sync::OnceLock};

use dreggference_wire::pool5::DrgPool5Note;

use super::{Act, Beside, Binding, Brings, Frame, GiftLeg, Gifts, LIMIT, Pins, opening, pay_salt, words};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, Root, StepError, ZERO, home_of, tx_of,
    closing::{Place, ProvenKey, ProvenLeg},
    last_wire::{LastOpening, LastWireProof},
};
use crate::verifier_machine::Descriptor;

pub const DELIVERY: &str = "gift_delivery";
pub const PAYMENTS: [&str; 2] = ["gift_graduate_paired", "gift_refund_paired"];

pub fn key(directory: Root, helper: Root) -> ProvenKey {
    ProvenKey { terms: directory, asset: 0, shapes: vec![helper] }
}

pub fn address(directory: Root, notes: Root, helper: Root) -> Root {
    home_of(&key(directory, helper).paired_vk(), None, &notes, 0)
}

// The recorder must be able to prove the helper before the two payment
// programs even exist. These files supply prover inputs, never verifier pins.
fn book(dir: &Path, which: usize) -> Result<&'static SemVmProgram, StepError> {
    static BOOKS: [OnceLock<(PathBuf, SemVmProgram)>; 3] = [const { OnceLock::new() }; 3];
    let cell = &BOOKS[which];
    let name = [DELIVERY, PAYMENTS[0], PAYMENTS[1]][which];
    let file = dir.join(format!("{name}.semstate"));
    if cell.get().is_none() {
        let raw = std::fs::read(&file).map_err(|_| StepError::Shape("missing gift delivery book"))?;
        let program = SemVmProgram::from_lean_state_book_bytes(&raw)?;
        let nouts = if which == 0 { 22 } else { 17 };
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts }) {
            return Err(StepError::Shape("gift delivery ABI"));
        }
        let _ = cell.set((file.clone(), program));
    }
    let (chosen, program) = cell.get().ok_or(StepError::Refused)?;
    if chosen != &file {
        return Err(StepError::Shape("another gift program directory"));
    }
    Ok(program)
}

fn prove(program: &'static SemVmProgram, run: SemExecution, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
    let room = SemTileCounts { activations: vec![1], arena_words: 1024, hash_ops: 256 };
    if !SemTileCounts::of(&run).fits(&room) {
        return Err(StepError::Shape("gift transfer exceeds its room"));
    }
    Ok(LastWireProof::of(program, run, LastOpening::ROOM, &room, seed)?)
}

/// The recorder has no descriptor yet. A payment uses [Payment::paired] to
/// derive the actual address. Only the directory nonce enters the shield salt.
pub fn prove_delivery(dir: &Path, directory: Root, nonce: u64, notes: Root, place: Place,
                      note: &DrgPool5Note, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
    let cm = words(&note.commitment());
    let [owner, salt] = opening(note, &cm, note.amount)?;
    let tx = tx_of(&pay_salt(&cm, nonce), &[], [directory, place.key, notes].into_iter());
    if !(1..LIMIT).contains(&note.amount) || place.tx != tx {
        return Err(StepError::Refused);
    }
    let program = book(dir, 0)?;
    let arena = [place.key, place.inst, [place.nonce, place.slot, nonce, note.amount], owner, salt];
    let run = program.execute_with_args(0, 0, 0, &directory, FUEL, notes, arena.as_flattened().to_vec())?;
    let mut expected = vec![0, 0, 0];
    expected.extend(place.outs());
    expected.extend(notes);
    expected.push(note.amount);
    if run.statement.outcome != SemOutcome::Ok || run.statement.settled_root != notes || run.statement.outs != expected {
        return Err(StepError::Shape("delivery refused"));
    }
    prove(program, run, seed)
}

/// Both witnesses are derived from one opening of the committed board.
pub struct Payment {
    leg: GiftLeg,
    helper: Root,
    note: DrgPool5Note,
}

impl Payment {
    pub fn tx(act: &Act, directory: Root, nonce: u64, helper: Root) -> Result<Root, StepError> {
        let notes = act.terms().notes;
        let home = address(directory, notes, helper);
        let cm = act.pays().ok_or(StepError::Refused)?;
        if directory == notes || directory == home || notes == home || helper == ZERO || notes == ZERO
            || !(1..LIMIT).contains(&act.terms().value)
        {
            return Err(StepError::Refused);
        }
        Ok(tx_of(&pay_salt(&cm, nonce), &[], [directory, home, notes].into_iter()))
    }

    #[allow(clippy::too_many_arguments)]
    pub fn new(pins: Pins, binding: Binding, before: Frame, beside: Beside, gifts: &Gifts, act: Act,
               brings: &Brings, helper: Root) -> Result<(Self, Gifts), StepError> {
        let note = match brings {
            Brings::Back(n) | Brings::Seed(_, n) => *n,
            _ => return Err(StepError::Refused),
        };
        let (leg, board) = GiftLeg::prepare(pins, binding, before, beside, gifts, act, brings, Some(helper))?;
        Ok((Self { leg, helper, note }, board))
    }

    pub fn after(&self) -> Frame { self.leg.after() }
    pub fn shape(&self) -> usize { self.leg.shape() }
    pub fn note(&self) -> &DrgPool5Note { &self.note }
    pub fn binding(&self) -> Binding { self.leg.binding }
    pub fn notes(&self) -> Root { self.leg.act.terms().notes }
    pub fn home(&self) -> Root { address(self.binding().account, self.notes(), self.helper) }

    pub fn debit(&self, dir: &Path, seed: [u8; 32]) -> Result<LastWireProof, StepError> {
        let program = book(dir, self.shape() - 1)?;
        let run = program.execute_with_args(0, 0, 0, &self.leg.before.config, FUEL,
                                            self.leg.before.commitment(), self.leg.arena.clone())?;
        if run.statement.outcome != SemOutcome::Ok || run.statement.settled_root != self.after().commitment()
            || run.statement.outs != self.leg.outputs()
        {
            return Err(StepError::Shape("gift payment refused"));
        }
        prove(program, run, seed)
    }

    pub fn paired(&self, dir: &Path, nonce: u64, desc: &Descriptor, seed: [u8; 32]) -> Result<ProvenLeg, StepError> {
        if desc.digest() != self.helper {
            return Err(StepError::Shape("another delivery verifier"));
        }
        let b = self.binding();
        let place = Place { tx: b.tx, inst: b.instance, key: self.home(), nonce, slot: b.slot };
        let proof = prove_delivery(dir, b.account, b.nonce, self.notes(), place, &self.note, seed)?;
        Ok(ProvenLeg { key: key(b.account, self.helper), shape: desc.clone(), proof })
    }
}
