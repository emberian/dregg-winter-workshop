//! Async open-solver Powercall. Anyone can relay the terminal Anchorcall
//! or drive either timeout step. Only the maker signs funding.
use crate::cpi::{create_pda_account, transfer_pda_lamports_indexed, verify_pda, writable_data};
use crate::processor::require_program_owned;
use dreggference_wire::solana_fill::origin::*;
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult, Resize,
};
use pinocchio_system::instructions::Transfer;

#[inline(never)]
pub fn process(program: &Address, a: &mut [AccountView], op: u8, body: &[u8]) -> ProgramResult {
    const BAD: ProgramError = ProgramError::InvalidInstructionData;
    let now = u64::try_from(Clock::get()?.unix_timestamp).map_err(|_| BAD)?;
    if op == RESERVE {
        if a.len() != 3 || !a[1].is_signer() {
            return Err(BAD);
        }
        let r = Reservation::reserve(*program.as_array(), *a[1].address().as_array(), body, now)
            .ok_or(BAD)?;
        let id = r.terms.intent_id();
        let bump = [verify_pda(a[0].address(), &[SEED, &id], program)?];
        create_pda_account(
            &a[1],
            &a[0],
            r.space(),
            program,
            &[Seed::from(SEED), Seed::from(&id[..]), Seed::from(&bump)],
        )?;
        Transfer {
            from: &a[1],
            to: &a[0],
            lamports: r.terms.sell_amount as u64,
        }
        .invoke()?;
        return r.pack(&mut writable_data(&mut a[0])?).ok_or(BAD);
    }
    let escrow = a.first().ok_or(BAD)?;
    require_program_owned(escrow, program)?;
    let mut r = Reservation::unpack(&escrow.try_borrow()?).ok_or(BAD)?;
    verify_pda(escrow.address(), &[SEED, &r.terms.intent_id()], program)?;
    match op {
        REQUEST if a.len() == 1 && body.is_empty() => r.request(now).ok_or(BAD)?,
        REFUND if a.len() == 2 && body.is_empty() => {
            r.refund(now, *a[1].address().as_array(), None).ok_or(BAD)?
        }
        REFUND if a.len() == 3 && body.is_empty() => {
            require_program_owned(&a[2], &Address::new_from_array(r.adapter))?;
            r.refund(now, *a[1].address().as_array(), Some(&a[2].try_borrow()?))
                .ok_or(BAD)?;
        }
        CLAIM if a.len() == 3 => {
            require_program_owned(&a[2], &Address::new_from_array(r.adapter))?;
            r.claim(*a[1].address().as_array(), body, &a[2].try_borrow()?)
                .ok_or(BAD)?;
        }
        _ => return Err(BAD),
    }
    if op != REQUEST {
        transfer_pda_lamports_indexed(a, 0, 1, r.terms.sell_amount as u64)?
    }
    if r.destination_index != 0 {
        // Only a successful strict claim can increase storage. A signed
        // transfer in the same packet supplies the exact extra rent.
        let (dst, rest) = a.split_first_mut().ok_or(BAD)?;
        dst.resize(r.space())?;
        let verified = rest[1].try_borrow()?;
        r.pack_with_frontier(&mut writable_data(dst)?, &verified[104..])
            .ok_or(BAD)
    } else {
        r.pack(&mut writable_data(&mut a[0])?).ok_or(BAD)
    }
}
