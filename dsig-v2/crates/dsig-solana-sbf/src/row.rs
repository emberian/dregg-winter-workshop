//! Only the writer can append or close. The first crank freezes an exact
//! upload and all subsequent steps can be submitted by any payer.
use super::{BAD, STATE, create_pda_funded, rd_u32, wipe_close_and_refund, wr_u32};
use crate::{
    keccak::SolKeccak256,
    row_stage::*,
    wire::{MAX_CHUNK, MAX_RESIZE_STEP},
};
use pinocchio::{AccountView, Address, ProgramResult, Resize};

#[inline(never)]
pub(super) fn process(
    id: &Address,
    accounts: &mut [AccountView],
    op: u8,
    data: &[u8],
) -> ProgramResult {
    match (op, accounts) {
        (INIT, [writer, stage, system])
            if data.len() == 37 && system.address() == &pinocchio_system::ID =>
        {
            let commitment = &data[0..32];
            schedule(data[32]).ok_or(BAD)?;
            let total = size(rd_u32(data, 33) as usize).ok_or(BAD)?;
            create_pda_funded(
                id,
                writer,
                stage,
                &[MAGIC, writer.address().as_ref(), commitment],
                MAX_RESIZE_STEP,
                total,
            )?;
            let mut s = stage.try_borrow_mut()?;
            s[..8].copy_from_slice(MAGIC);
            s[WRITER..EXPECTED].copy_from_slice(writer.address().as_ref());
            s[EXPECTED..PROFILE].copy_from_slice(commitment);
            s[PROFILE] = data[32];
            s[LENGTH..LENGTH + 4].copy_from_slice(&data[33..37]);
        }
        (WRITE | CLOSE, [writer, stage]) if writer.is_signer() && stage.owned_by(id) => {
            let s = stage.try_borrow()?;
            if s.get(..8) != Some(MAGIC)
                || s.get(WRITER..EXPECTED) != Some(writer.address().as_ref())
            {
                return Err(STATE);
            }
            if op == CLOSE && data.is_empty() {
                drop(s);
                return wipe_close_and_refund(stage, writer);
            }
            if op != WRITE || !(4..=4 + MAX_CHUNK).contains(&data.len()) || s[PHASE] != WRITING {
                return Err(BAD);
            }
            let len = rd_u32(&s, LENGTH) as usize;
            let total = size(len).ok_or(STATE)?;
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
            s.get_mut(HEADER + start..HEADER + end)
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
            if s.len() != size(len).ok_or(STATE)? || rd_u32(&s, WRITTEN) as usize != len {
                return Err(STATE);
            }
            let (header, rest) = s.split_at_mut(HEADER);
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
