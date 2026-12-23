// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter. Its account is 40 bytes: who may count, and the count. It lives on Solana or on an instance, and this code does not ask
//! where it runs.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
mod program {
    use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};

    pinocchio::nostd_panic_handler!();
    pinocchio::no_allocator!();
    pinocchio::program_entrypoint!(process, 16);

    const LEN: usize = 40;
    /// Where the bridge program is on the test network's Solana.
    const BRIDGE: Address = Address::new_from_array([97; 32]);

    fn is_holder(counter: &AccountView, by: &AccountView) -> bool {
        by.is_signer() && counter.try_borrow().is_ok_and(|c| c.len() == LEN && &c[..32] == by.address().as_ref())
    }

    /// Instructions: the crossing's; and one byte, the number to add, or 0 for a new counter. Accounts: counter, holder (signer).
    fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
        if let Some(done) = solana_crossing::cross(id, accounts, data, &BRIDGE, |counter, rest| rest.first().is_some_and(|by| is_holder(counter, by))) {
            return done;
        }
        let ([counter, holder], &[add]) = (accounts, data) else { return Err(ProgramError::InvalidInstructionData) };
        if !counter.owned_by(id) {
            return Err(ProgramError::IllegalOwner);
        }
        if add == 0 {
            let mut c = counter.try_borrow_mut()?;
            if !holder.is_signer() || c.len() != LEN || c.iter().any(|b| *b != 0) {
                return Err(ProgramError::AccountAlreadyInitialized);
            }
            c[..32].copy_from_slice(holder.address().as_ref());
            return Ok(());
        }
        if !is_holder(counter, holder) {
            return Err(ProgramError::MissingRequiredSignature);
        }
        let mut c = counter.try_borrow_mut()?;
        let n = u64::from_le_bytes(c[32..].try_into().map_err(|_| ProgramError::InvalidAccountData)?);
        c[32..].copy_from_slice(&n.checked_add(add as u64).ok_or(ProgramError::ArithmeticOverflow)?.to_le_bytes());
        Ok(())
    }
}
