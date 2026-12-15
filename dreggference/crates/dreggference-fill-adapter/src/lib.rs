// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Local checkpoint adapter. The configured checkpoint program stands in
//! for finality. It chooses the block, chain, immutable vault and Spine.
//! The witness is untrusted. Only the adapter writes the origin root.
#![cfg_attr(target_os = "solana", no_std)]

use dreggference_wire::solana_fill::{
    evidence::{verify, verify_empty, Checkpoint},
    origin::ROOT_TAG,
};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};

#[cfg(target_os = "solana")]
pinocchio::program_entrypoint!(process, 2);
#[cfg(target_os = "solana")]
pinocchio::default_allocator!();
#[cfg(target_os = "solana")]
pinocchio::nostd_panic_handler!();

const CHECKPOINT_PROGRAM: Address = Address::new_from_array([0xce; 32]);
const ABSENT: &[u8] = b"DRGXCA01";
const BAD: ProgramError = ProgramError::InvalidInstructionData;

/// [1 | fill] or [2 | gap] with read-only checkpoint and fresh writable
/// 104-byte record. [3] with writable signing record and rent recipient.
pub fn process(program: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [first, second] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    if first.address() == second.address() || !second.is_writable() {
        return Err(ProgramError::InvalidArgument);
    }
    if data == [3] {
        return close(program, first, second);
    }
    if !first.owned_by(&CHECKPOINT_PROGRAM) || !second.owned_by(program) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let checkpoint = first.try_borrow()?;
    if first.is_writable() || checkpoint.len() != 132 || &checkpoint[..8] != b"DRGXCP01" {
        return Err(ProgramError::InvalidAccountData);
    }
    let spine = &checkpoint[8..40];
    let pin = Checkpoint::decode(&checkpoint[40..]).ok_or(ProgramError::InvalidAccountData)?;
    let mut record = second.try_borrow_mut()?;
    if record.len() != 104 || record.iter().any(|&x| x != 0) {
        return Err(ProgramError::AccountAlreadyInitialized);
    }
    let (op, proof) = data.split_first().ok_or(BAD)?;
    let (tag, scope, digest) = match *op {
        1 => {
            let v = verify(&pin, proof).map_err(|_| BAD)?;
            if v.fill.claim.spine_scope != spine {
                return Err(BAD);
            }
            (
                ROOT_TAG,
                v.fill.claim.target_chain_scope,
                v.fill.leaf_hash(),
            )
        }
        2 => {
            let v = verify_empty(&pin, proof).map_err(|_| BAD)?;
            if &v.order[156..188] != spine {
                return Err(BAD);
            }
            (ABSENT, v.intent_id, v.checkpoint)
        }
        _ => return Err(BAD),
    };
    record[..8].copy_from_slice(tag);
    record[8..40].copy_from_slice(spine);
    record[40..72].copy_from_slice(&scope);
    record[72..].copy_from_slice(&digest);
    Ok(())
}

fn close(
    program: &Address,
    record: &mut AccountView,
    recipient: &mut AccountView,
) -> ProgramResult {
    if !record.owned_by(program) || !record.is_writable() || !record.is_signer() {
        return Err(ProgramError::InvalidArgument);
    }
    {
        let bytes = record.try_borrow()?;
        if bytes.len() != 104 || (&bytes[..8] != ROOT_TAG && &bytes[..8] != ABSENT) {
            return Err(ProgramError::InvalidAccountData);
        }
    }
    let total = recipient
        .lamports()
        .checked_add(record.lamports())
        .ok_or(ProgramError::ArithmeticOverflow)?;
    recipient.set_lamports(total);
    record.set_lamports(0);
    record.close()
}
