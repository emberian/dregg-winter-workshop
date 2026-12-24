// SPDX-License-Identifier: AGPL-3.0-or-later
//! Two programs that call each other's accounts by their addresses, as programs on Solana do.
//!
//! **The shares** (feature `shares`) keep an account of 48 bytes or more: who may change it, how many shares, and the price of the last change; what
//! is past them is a log of changes, one word each. Only an account that signs may change it.
//!
//! **The vault** takes lamports for shares. Its pool is at `["pool"]`; the authority of all shares is its address `["mint"]`. An instruction is
//! `[bump of the pool, bump of the mint, rounds, 0, 0, 0, 0, 0, lamports]`: it moves the lamports from who signs to the pool by the System program, works
//! out a price in `rounds` steps, and invokes the shares' program under the seeds of the mint.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
mod program {
    use pinocchio::{AccountView, Address, ProgramResult, error::ProgramError};

    pinocchio::nostd_panic_handler!();
    pinocchio::no_allocator!();
    pinocchio::program_entrypoint!(process, 8);

    fn word(data: &[u8], at: usize) -> Result<u64, ProgramError> {
        data.get(at..at + 8).and_then(|b| b.try_into().ok()).map(u64::from_le_bytes).ok_or(ProgramError::InvalidInstructionData)
    }

    #[cfg(feature = "shares")]
    fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
        let [shares, authority, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
        if !authority.is_signer() {
            return Err(ProgramError::MissingRequiredSignature);
        }
        if !shares.owned_by(id) {
            return Err(ProgramError::IllegalOwner);
        }
        let (more, price) = (word(data, 0)?, word(data, 8)?);
        let mut s = shares.try_borrow_mut()?;
        if s.len() < 56 {
            return Err(ProgramError::InvalidAccountData);
        }
        if s[..32].iter().all(|b| *b == 0) {
            s[..32].copy_from_slice(authority.address().as_ref());
        } else if s[..32] != *authority.address().as_ref() {
            return Err(ProgramError::IllegalOwner);
        }
        let n = word(&s, 32)?.checked_add(more).ok_or(ProgramError::ArithmeticOverflow)?;
        s[32..40].copy_from_slice(&n.to_le_bytes());
        s[40..48].copy_from_slice(&price.to_le_bytes());
        // The log is a ring.
        let at = 48 + 8 * (n % ((s.len() as u64 - 48) / 8)) as usize;
        s[at..at + 8].copy_from_slice(&more.to_le_bytes());
        Ok(())
    }

    #[cfg(not(feature = "shares"))]
    fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
        use pinocchio::cpi::{Seed, Signer, invoke_signed};
        use pinocchio::instruction::{InstructionAccount, InstructionView};
        let [payer, pool, shares, mint, _system, program, ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
        let (head, lamports) = (word(data, 0)?, word(data, 8)?);
        let [pool_bump, mint_bump, rounds, ..] = head.to_le_bytes();
        let pool_at = Address::create_program_address(&[b"pool", &[pool_bump]], id)?;
        if !payer.is_signer() || pool.address() != &pool_at {
            return Err(ProgramError::InvalidSeeds);
        }
        // A price that grows with what the pool has, by steps that depend on the amount.
        let mut price = pool.lamports() | 1;
        for i in 0..rounds as u64 {
            price = if price & 1 == 0 { price / 2 + i } else { price.wrapping_mul(3).wrapping_add(lamports ^ i) };
        }
        pinocchio_system::instructions::Transfer { from: payer, to: pool, lamports }.invoke()?;
        let mut ix = [0; 16];
        ix[..8].copy_from_slice(&lamports.to_le_bytes());
        ix[8..].copy_from_slice(&price.to_le_bytes());
        let bump = [mint_bump];
        let seeds = [Seed::from(b"mint"), Seed::from(&bump)];
        let metas = [InstructionAccount::writable(shares.address()), InstructionAccount::readonly_signer(mint.address())];
        invoke_signed(&InstructionView { program_id: program.address(), accounts: &metas, data: &ix }, &[&*shares, &*mint], &[Signer::from(&seeds)])
    }
}
