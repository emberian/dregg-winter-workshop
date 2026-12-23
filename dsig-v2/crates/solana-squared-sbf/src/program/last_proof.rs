// SPDX-License-Identifier: AGPL-3.0-or-later
//! Statements and proofs for the program of the last proof, and the checks made of what it says ([`crate::semvm::last_proof`]).
//!
//! The account of a statement and proof is made by its payer and given to this program, and only its payer writes it. The other program reads it and never
//! writes it.

use super::*;
use crate::semvm::last_proof::{P_ID, P_MARKS, P_PAYER, P_STATEMENT, PROOF_CLOSE, PROOF_MAGIC, PROOF_OPEN, PROOF_WHOLE, PROOF_WRITE, TAKE, WORDS, take};
use crate::semvm::pieces;

/// `proof` is an account of this program that `payer`, who signed, opened.
fn opened(id: &Address, payer: &AccountView, proof: &AccountView) -> ProgramResult {
    let d = proof.try_borrow()?;
    let ours = proof.owned_by(id) && d.len() > P_STATEMENT && &d[..P_PAYER] == PROOF_MAGIC && &d[P_PAYER..P_PAYER + 32] == payer.address().as_ref();
    if ours && payer.is_signer() { Ok(()) } else { Err(STATE) }
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match (op, a) {
        // Data: what the payer calls the proof, 8 bytes. Accounts: payer (signer), the proof's account, new and zero.
        (PROOF_OPEN, [payer, proof]) if data.len() == 8 => {
            if !payer.is_signer() || !proof.owned_by(id) {
                return Err(STATE);
            }
            let mut d = proof.try_borrow_mut()?;
            if d.len() <= P_STATEMENT + 8 * WORDS || pieces::count(d.len() - P_STATEMENT) > 8 * (P_STATEMENT - P_MARKS) || d[..P_STATEMENT].iter().any(|b| *b != 0) {
                return Err(STATE);
            }
            d[..P_PAYER].copy_from_slice(PROOF_MAGIC);
            d[P_PAYER..P_ID].copy_from_slice(payer.address().as_ref());
            d[P_ID..P_MARKS].copy_from_slice(data);
            Ok(())
        }
        // Data: which proof, 8 bytes, which piece of the statement and proof, 4 bytes, then the piece. Accounts: payer (signer), the proof's account.
        (PROOF_WRITE, [payer, proof]) if data.len() > 12 => {
            opened(id, payer, proof)?;
            let mut d = proof.try_borrow_mut()?;
            if d[P_ID..P_MARKS] != data[..8] {
                return Err(ProgramError::Custom(ERR_FROZEN));
            }
            let (head, to) = d.split_at_mut(P_STATEMENT);
            pieces::put(super::semvm::words_mut(&mut head[P_MARKS..])?, to, rd_u32(data, 8) as usize, &data[12..]).ok_or(BAD)
        }
        // Accounts: the proof's account. Fails while a piece is missing, and with it the transaction, in which the other program begins its check next.
        (PROOF_WHOLE, [proof]) if data.is_empty() => {
            let d = proof.try_borrow()?;
            if !proof.owned_by(id) || d.len() <= P_STATEMENT || &d[..P_PAYER] != PROOF_MAGIC {
                return Err(STATE);
            }
            let len = d.len() - P_STATEMENT;
            if pieces::written(super::semvm::words(&d[P_MARKS..P_STATEMENT])?, len) == len { Ok(()) } else { Err(STATE) }
        }
        // Accounts: payer (signer), the proof's account.
        (PROOF_CLOSE, [payer, proof]) if data.is_empty() => {
            opened(id, payer, proof)?;
            wipe_close_and_refund(proof, payer)
        }
        // Accounts: who opened the other program's state account (signer), that account, the check's account, new and zero.
        (TAKE, [payer, state, check]) if data.is_empty() => {
            if !payer.is_signer() || !check.owned_by(id) {
                return Err(STATE);
            }
            let program = state.owner();
            let (said, mut d) = (state.try_borrow()?, check.try_borrow_mut()?);
            take(&SolKeccak256, program.as_array(), &said, payer.address().as_array(), super::semvm::words_mut(&mut d)?).ok_or(STATE)
        }
        _ => Err(BAD),
    }
}
