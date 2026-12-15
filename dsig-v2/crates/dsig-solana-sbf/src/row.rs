//! Only the writer can append. Self-funded stages close to their writer.
//! Leased stages pay only the originating reserve, at spend or after expiry.
//! The first crank freezes the upload. Any payer can resume verification.
use super::{BAD, STATE, create_pda_funded, rd_u32, rd_u64, wipe_close_and_refund, wr_u32};
use crate::{
    keccak::SolKeccak256,
    row_stage::*,
    wire::{MAX_CHUNK, MAX_RESIZE_STEP},
};
use pinocchio::sysvars::{Sysvar, clock::Clock};
use pinocchio::{AccountView, Address, ProgramResult, Resize};

// A system-owned PDA holds a finite allowance. Its seeds pin every
// authorization field, so an idle reserve needs no state or receipts.
#[inline(never)]
fn move_reserve(
    id: &Address,
    reserve: &AccountView,
    to: &AccountView,
    sponsor: &[u8],
    writer: &[u8],
    until: &[u8],
    amount: u64,
) -> ProgramResult {
    use pinocchio::cpi::{Seed, Signer};
    let (key, bump) = Address::find_program_address(&[RESERVE, sponsor, writer, until], id);
    if reserve.address() != &key
        || reserve.address() == to.address()
        || !reserve.owned_by(&pinocchio_system::ID)
        || reserve.data_len() != 0
        || amount > reserve.lamports()
    {
        return Err(STATE);
    }
    if amount == 0 {
        return Ok(());
    }
    let bump = [bump];
    let seeds = [
        Seed::from(RESERVE.as_slice()),
        Seed::from(sponsor),
        Seed::from(writer),
        Seed::from(until),
        Seed::from(&bump),
    ];
    pinocchio_system::instructions::Transfer {
        from: reserve,
        to,
        lamports: amount,
    }
    .invoke_signed(&[Signer::from(&seeds[..])])
}

#[inline(never)]
pub(super) fn process(
    id: &Address,
    accounts: &mut [AccountView],
    op: u8,
    data: &[u8],
) -> ProgramResult {
    match (op, accounts) {
        (INIT, [writer, stage, system, extra @ ..])
            if matches!(data.len(), 37 | 77) && system.address() == &pinocchio_system::ID =>
        {
            let commitment = &data[0..32];
            schedule(data[32]).ok_or(BAD)?;
            let total = size(rd_u32(data, 33) as usize).ok_or(BAD)?;
            let funder = match (data.len(), extra) {
                (37, []) => None,
                (77, [reserve]) => {
                    use pinocchio::sysvars::rent::Rent;
                    if rd_u64(data, 69) <= Clock::get()?.slot || !writer.is_signer() {
                        return Err(BAD);
                    }
                    let rent = Rent::get()?;
                    let need = rent
                        .try_minimum_balance(total + LEASE_HEADER - HEADER)?
                        .saturating_sub(stage.lamports());
                    let left = reserve.lamports().checked_sub(need).ok_or(STATE)?;
                    // Avoid leaving sub-rent dust. The entire balance
                    // returns on close, including any such remainder.
                    let advance = if left < rent.try_minimum_balance(0)? {
                        reserve.lamports()
                    } else {
                        need
                    };
                    move_reserve(
                        id,
                        reserve,
                        stage,
                        &data[37..69],
                        writer.address().as_ref(),
                        &data[69..],
                        advance,
                    )?;
                    Some(reserve.address().as_ref())
                }
                _ => return Err(BAD),
            };
            let key = writer.address().as_ref();
            if let Some(from) = funder {
                // Conditional on this exact PDA allocation succeeding.
                // Any failure rolls back the preceding transfer too.
                create_pda_funded(
                    id,
                    writer,
                    stage,
                    &[MAGIC, key, commitment, from],
                    MAX_RESIZE_STEP,
                    total + LEASE_HEADER - HEADER,
                )?;
                pinocchio_system::instructions::Transfer {
                    from: writer,
                    to: stage,
                    lamports: WRITER_BOND,
                }
                .invoke()?;
            } else {
                create_pda_funded(
                    id,
                    writer,
                    stage,
                    &[MAGIC, key, commitment],
                    MAX_RESIZE_STEP,
                    total,
                )?;
            }
            let mut s = stage.try_borrow_mut()?;
            s[..8].copy_from_slice(MAGIC);
            s[WRITER..EXPECTED].copy_from_slice(key);
            s[EXPECTED..PROFILE].copy_from_slice(commitment);
            s[PROFILE] = data[32];
            s[LEASED] = if funder.is_some() { BONDED } else { 0 };
            s[LENGTH..LENGTH + 4].copy_from_slice(&data[33..37]);
            if let Some(from) = funder {
                s[FUNDER..DEADLINE].copy_from_slice(from);
                s[DEADLINE..LEASE_HEADER].copy_from_slice(&data[69..]);
            }
        }
        // Sponsor may recall idle capital at any time. Once the line
        // expires a keeper may sweep it to the same sponsor too.
        (CLOSE, [sponsor, reserve, system])
            if data.len() == 40 && system.address() == &pinocchio_system::ID =>
        {
            if !sponsor.is_signer() && Clock::get()?.slot < rd_u64(data, 32) {
                return Err(STATE);
            }
            return move_reserve(
                id,
                reserve,
                sponsor,
                sponsor.address().as_ref(),
                &data[..32],
                &data[32..],
                reserve.lamports(),
            );
        }
        (CLOSE, [refund, stage, rest @ ..]) if data.is_empty() && stage.owned_by(id) => {
            let s = stage.try_borrow()?;
            if s.get(..8) != Some(MAGIC) {
                return Err(STATE);
            }
            if payload_start(&s).ok_or(STATE)? == LEASE_HEADER {
                if &s[FUNDER..DEADLINE] != refund.address().as_ref()
                    || Clock::get()?.slot < rd_u64(&s, DEADLINE)
                {
                    return Err(STATE);
                }
                let [keeper] = rest else { return Err(BAD) };
                if !keeper.is_signer() {
                    return Err(STATE);
                }
                drop(s);
                pay_bond(stage, keeper, SWEEP_REWARD)?;
            } else {
                if !rest.is_empty()
                    || !refund.is_signer()
                    || &s[WRITER..EXPECTED] != refund.address().as_ref()
                {
                    return Err(STATE);
                }
                drop(s);
            }
            return wipe_close_and_refund(stage, refund);
        }
        (WRITE, [writer, stage]) if writer.is_signer() && stage.owned_by(id) => {
            let s = stage.try_borrow()?;
            if s.get(..8) != Some(MAGIC)
                || s.get(WRITER..EXPECTED) != Some(writer.address().as_ref())
            {
                return Err(STATE);
            }
            let header = payload_start(&s).ok_or(STATE)?;
            if !(4..=4 + MAX_CHUNK).contains(&data.len()) || s[PHASE] != WRITING {
                return Err(BAD);
            }
            let len = rd_u32(&s, LENGTH) as usize;
            let total = size(len).ok_or(STATE)? + header - HEADER;
            let start = rd_u32(&s, WRITTEN) as usize;
            let chunk = &data[4..];
            let end = start + chunk.len();
            if end > len || (!chunk.is_empty() && rd_u32(data, 0) as usize != start) {
                return Err(BAD);
            }
            drop(s);
            if stage.data_len() < total {
                stage.resize(total.min(stage.data_len() + MAX_RESIZE_STEP))?;
            }
            let mut s = stage.try_borrow_mut()?;
            s.get_mut(header + start..header + end)
                .ok_or(STATE)?
                .copy_from_slice(chunk);
            wr_u32(&mut s, WRITTEN, end as u32);
        }
        (CRANK, [stage]) if stage.owned_by(id) && data.len() == 1 && data[0] > 0 => {
            let mut s = stage.try_borrow_mut()?;
            if s.get(..8) != Some(MAGIC) {
                return Err(STATE);
            }
            let len = rd_u32(&s, LENGTH) as usize;
            let offset = payload_start(&s).ok_or(STATE)?;
            if s.len() != size(len).ok_or(STATE)? + offset - HEADER
                || rd_u32(&s, WRITTEN) as usize != len
            {
                return Err(STATE);
            }
            let (header, rest) = s.split_at_mut(offset);
            let (payload, work) = rest.split_at_mut(len);
            let (statement, proof) = payload.split_at_mut(STATEMENT);
            let sched = schedule(header[PROFILE]).ok_or(STATE)?;
            if header[PHASE] == WRITING {
                if proof.get(..8) != Some(tag(sched))
                    || expected(&SolKeccak256, sched, statement).ok_or(BAD)?
                        != header[EXPECTED..PROFILE]
                {
                    return Err(BAD);
                }
                header[PHASE] = REPLAY;
            }
            for _ in 0..data[0] {
                if header[PHASE] == SCALAR {
                    header[SCALAR_DONE] += 1;
                }
                header[PHASE] =
                    step(&SolKeccak256, header[PHASE], sched, statement, proof, work).ok_or(BAD)?;
                if header[PHASE] == COMPLETE {
                    break;
                }
            }
        }
        _ => return Err(BAD),
    }
    Ok(())
}

pub(super) fn pay_bond(
    stage: &mut AccountView,
    recipient: &mut AccountView,
    amount: u64,
) -> ProgramResult {
    if stage.address() == recipient.address() || amount > WRITER_BOND {
        return Err(BAD);
    }
    stage.set_lamports(stage.lamports().checked_sub(amount).ok_or(STATE)?);
    super::credit(recipient, amount)
}
