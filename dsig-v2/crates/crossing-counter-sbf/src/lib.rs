// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter. Its account is 40 bytes: who may count, and the count. It lives on Solana or on an instance, and is made and closed on either: this code does not
//! ask where it runs.
#![cfg_attr(target_os = "solana", no_std)]

#[cfg(target_os = "solana")]
mod program {
    use pinocchio::{
        AccountView, Address, ProgramResult,
        cpi::{Seed, Signer},
        error::ProgramError,
        sysvars::{Sysvar, rent::Rent},
    };
    use pinocchio_system::instructions::{Allocate, Assign, CreateAccount, CreateAccountAllowPrefund, Transfer};

    pinocchio::nostd_panic_handler!();
    pinocchio::no_allocator!();
    pinocchio::program_entrypoint!(process, 16);

    const LEN: usize = 40;
    /// Where the bridge program is on the test network's Solana.
    const BRIDGE: Address = Address::new_from_array([97; 32]);

    fn is_holder(counter: &AccountView, by: &AccountView) -> bool {
        by.is_signer() && counter.try_borrow().is_ok_and(|c| c.len() == LEN && &c[..32] == by.address().as_ref())
    }

    /// The counter of a holder is at `[SEED, holder]`.
    const SEED: &[u8] = b"counter";

    /// Make the holder's counter at its address, whose bump is `bump`, as programs do: in one instruction, or, `apart`, by the older ones.
    fn make(id: &Address, counter: &mut AccountView, holder: &AccountView, apart: bool, bump: u8) -> ProgramResult {
        let bump = [bump];
        let seeds = [Seed::from(SEED), Seed::from(holder.address().as_ref()), Seed::from(&bump)];
        let by = [Signer::from(&seeds)];
        if !apart {
            CreateAccountAllowPrefund::with_minimum_balance(holder, counter, LEN as u64, id, None)?.invoke_signed(&by)?;
        } else {
            let rent = Rent::get()?.try_minimum_balance(LEN)?;
            if counter.lamports() == 0 {
                CreateAccount { from: holder, to: counter, lamports: rent, space: LEN as u64, owner: id }.invoke_signed(&by)?;
            } else {
                Transfer { from: holder, to: counter, lamports: rent.saturating_sub(counter.lamports()) }.invoke()?;
                Allocate { account: counter, space: LEN as u64 }.invoke_signed(&by)?;
                Assign { account: counter, owner: id }.invoke_signed(&by)?;
            }
        }
        counter.try_borrow_mut()?[..32].copy_from_slice(holder.address().as_ref());
        Ok(())
    }

    /// Pay `lamports` of the holder's to whom the third account names.
    fn tip(holder: &AccountView, to: &AccountView, lamports: u8) -> ProgramResult {
        Transfer { from: holder, to, lamports: lamports as u64 }.invoke()
    }

    /// Instructions: the crossing's; one byte, the number to add, or 0 for a new counter in an account that has the room; two, how to [`make`] one and its bump; none,
    /// to close it; 2 and a number, to add it only if there is no account at the third address; 3 and a number, to [`tip`] as much; and 4 and a number, to add it to the holder's counter
    /// at its address, which the program looks for, and make the counter first if none is there. Accounts: counter, holder (signer), and to make one the
    /// System program, or that third one and the System program.
    fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
        // LiteSVM fixed-price venue. The till pays 42 units of its
        // inventory for 60 or 100 lamports, with both transfers in this CPI.
        if let [0xf2, paid @ (60 | 100)] = data {
            use pinocchio::{cpi::invoke_signed, instruction::{InstructionAccount, InstructionView}};
            let [user, output, stock, till, token, _system] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
            let (authority, bump) = Address::try_find_program_address(&[b"till"], id).ok_or(ProgramError::InvalidSeeds)?;
            if *till.address() != authority || !user.is_signer()
                || *token.address() != Address::new_from_array([6,221,246,225,215,101,161,147,217,203,225,70,206,235,121,172,
                    28,180,133,237,95,91,55,145,58,140,245,133,126,255,0,169]) {
                return Err(ProgramError::InvalidArgument);
            }
            Transfer { from: user, to: till, lamports: u64::from(*paid) }.invoke()?;
            let metas = [InstructionAccount::writable(stock.address()), InstructionAccount::writable(output.address()),
                InstructionAccount::readonly_signer(till.address())];
            let ix = InstructionView { program_id: token.address(), accounts: &metas, data: &[3, 42, 0, 0, 0, 0, 0, 0, 0] };
            let bump = [bump];
            let seeds = [Seed::from(&b"till"[..]), Seed::from(&bump)];
            return invoke_signed(&ix, &[&*stock, &*output, &*till], &[Signer::from(&seeds)]);
        }
        if let Some(address) = solana_crossing::empty(accounts, data, &BRIDGE) {
            // Whoever can make a counter there may send its address.
            let address = address?;
            let (&[bump], [holder, ..]) = (address.data, address.rest()) else { return Err(ProgramError::InvalidInstructionData) };
            if !holder.is_signer() {
                return Err(ProgramError::MissingRequiredSignature);
            }
            let holder = *holder.address().as_array();
            return address.send(&[SEED, &holder, &[bump]]);
        }
        if let Some(done) = solana_crossing::cross(id, accounts, data, &BRIDGE, |counter, rest| rest.first().is_some_and(|by| is_holder(counter, by))) {
            return done;
        }
        let [counter, holder, rest @ ..] = accounts else { return Err(ProgramError::NotEnoughAccountKeys) };
        if let &[how @ 0..=1, bump] = data {
            return make(id, counter, holder, how == 1, bump);
        }
        if let [4, _] = data {
            // As Anchor's `seeds, bump` and `init_if_needed` do.
            let (at, bump) = Address::try_find_program_address(&[SEED, holder.address().as_ref()], id).ok_or(ProgramError::InvalidSeeds)?;
            if &at != counter.address() {
                return Err(ProgramError::InvalidSeeds);
            }
            if counter.owned_by(&pinocchio_system::ID) {
                make(id, counter, holder, true, bump)?;
            }
        }
        if !counter.owned_by(id) {
            return Err(ProgramError::IllegalOwner);
        }
        if data.is_empty() {
            if !is_holder(counter, holder) {
                return Err(ProgramError::MissingRequiredSignature);
            }
            holder.set_lamports(holder.lamports().checked_add(counter.lamports()).ok_or(ProgramError::ArithmeticOverflow)?);
            return counter.close();
        }
        let add = match (data, &*rest) {
            (&[2, add], [stop, ..]) => {
                if !stop.owned_by(&pinocchio_system::ID) || stop.data_len() != 0 {
                    return Err(ProgramError::AccountAlreadyInitialized);
                }
                add
            }
            (&[3, lamports], [to, ..]) => return if is_holder(counter, holder) { tip(holder, to, lamports) } else { Err(ProgramError::MissingRequiredSignature) },
            (&[add] | &[4, add], _) => add,
            _ => return Err(ProgramError::InvalidInstructionData),
        };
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
