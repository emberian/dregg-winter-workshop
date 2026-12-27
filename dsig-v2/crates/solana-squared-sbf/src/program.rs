// SPDX-License-Identifier: AGPL-3.0-or-later
//! The instructions, by [`crate::bridge_vault`]'s opcodes, and those on keys.
mod bridge;
mod claims;
mod crossing;
#[cfg(feature = "last-proof")]
mod last_proof;
mod note_out;
mod order;
mod rights;
mod sealed;
mod semvm;
mod staking;
mod token;

use crate::bridge_vault as op;
use crate::keccak::SolKeccak256;
use crate::wire::*;
use dsig_solana_accounts::{BAD, STATE, create_pda_funded, key as key_account, rd_u32, rd_u64, wipe_close_and_refund};
use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};

pub fn process(id: &Address, accounts: &mut [AccountView], ix: &[u8]) -> ProgramResult {
    let (&op, data) = ix.split_first().ok_or(BAD)?;
    // In the program because it is named here.
    core::hint::black_box(&crate::SOURCES);
    match op {
        op::STAKER_BOND..=op::CERTIFY | op::STAKER_SHARE => staking::process(id, accounts, op, data),
        op::OPEN..=op::RUN_CLOSE | op::WIND_OUT..=op::ESCAPE_CONSENT | op::DEPOSIT_CLOSE | op::POST..=op::ESCAPE_BELOW | op::ESCAPE_UNMADE => bridge::process(id, accounts, op, data),
        op::CHECK_OPEN..=op::CHECK_SETTLE | op::CHECK_AGAIN => semvm::process(id, accounts, op, data),
        op::CLAIMS_OPEN..=op::CLAIMS_PROGRAM | op::CLAIMS_ADMITTED | op::CLAIMS_NUMBER | op::CLAIMS_STUCK | op::CLAIMS_OPENED | op::CLAIMS_PROVED | op::CLAIMS_STEP | op::CLAIMS_NOTES..=op::CLAIMS_POOL => claims::process(id, accounts, op, data),
        crate::vault_order::FILL | crate::vault_order::EXPIRE => order::process(id, accounts, op, data),
        crate::sealed::SEAL | crate::sealed::RESOLVE => sealed::process(id, accounts, op, data),
        crate::crossing::TAKE..=crate::crossing::MOVER => crossing::process(id, accounts, op, data),
        crate::crossing::SEND_TOKEN | crate::crossing::FETCH_TOKEN => token::process(id, accounts, op, data),
        crate::wind_out::rights::QUOTE | crate::wind_out::rights::REDEEM | crate::wind_out::rights::CLOSE => rights::process(id, accounts, op, data),
        crate::wind_out::rights::OPEN_NOTE | crate::note_out::OPEN | crate::note_out::ITEMS | crate::note_out::OUT | crate::note_out::CLOSE | crate::note_out::OPEN_LEG => note_out::process(id, accounts, op, data),
        #[cfg(feature = "last-proof")]
        crate::semvm::last_proof::PROOF_OPEN..=crate::semvm::last_proof::TAKE => last_proof::process(id, accounts, op, data),
        _ => key_account(id, accounts, op, data, |_, payload| admitted(payload)),
    }
}

/// The key of a `SemVm` proof is whatever its digest says: whoever trusts a check has pinned that, and a check under any key writes
/// nothing outside itself ([`crate::semvm::machine`]). So is a program that a step ledger's transactions run ([`crate::claim_run`]):
/// its digest is in the ledger's name. And so are the rows of the circuits that keys run over: a key has their digest. The words of each start at a multiple of eight in the account.
fn admitted(payload: &[u8]) -> Result<bool, ProgramError> {
    let magic = payload.get(4..12).map(|m| rd_u64(m, 0));
    if matches!(magic, Some(crate::semvm::machine::KEY_MAGIC | crate::semvm::machine::BOOK_MAGIC | crate::claim_run::PROGRAM_MAGIC)) && payload[..4] == [0xFF; 4] && payload.len() % 8 == 4 {
        Ok(true)
    } else {
        Err(ProgramError::Custom(ERR_INVALID_VK))
    }
}
