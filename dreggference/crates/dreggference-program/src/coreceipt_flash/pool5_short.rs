// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in public D12 settlement experiment. Both recipients, amount, terms,
//! tick and input position are visible. Only the new typed lock admits this
//! close. Ordinary Pool5 notes and private PayWord channels keep their gates.

use super::{
    check_bump, create_pool5_nullifier, err, insert_pool5_leaf, perr, require_program_owned,
    AccountView, Address, Clock, DreggError, Pool5Error, Pool5State, ProgramError, ProgramResult,
    Sysvar, POOL5_QUAD_DEPTH, SEED_POOL5,
};
use dreggference_wire::pool5_short::{ShortClose, ShortReceipt};
use dreggference_d12::{Facts, Kind};

/// [sponsor (signer, w), pool (w), nullifier (w), system].
/// The sponsor has no choice of amounts or destinations. The existing
/// Pool5 asset liability is unchanged during this internal redistribution.
#[inline(never)]
pub(crate) fn close(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let (accounts, ledger) = super::pool5_ledger::split_ledger(accounts)?;
    let [payer, pool, marker, _system] = accounts else {
        return Err(ProgramError::NotEnoughAccountKeys);
    };
    require_program_owned(pool, program_id)?;
    let slot = Clock::get()?.slot;
    let (pool_id, tick, result) = {
        let data = pool.try_borrow()?;
        let state = Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?;
        check_bump(
            pool,
            program_id,
            &[SEED_POOL5, state.pool_id()],
            state.bump(),
        )?;
        if usize::from(state.depth()) != POOL5_QUAD_DEPTH {
            return Err(perr(Pool5Error::InvalidDepth));
        }
        let args = ShortClose::decode(body).ok_or(err(DreggError::InvalidInstruction))?;
        let result = args
            .check(&state.pool_scope(program_id.as_array()), slot)
            .ok_or(err(DreggError::Pool5Invalid))?;
        if args.index >= state.next_leaf_index() {
            return Err(perr(Pool5Error::UnknownRoot));
        }
        (*state.pool_id(), args.tick, result)
    };
    super::pool5_ledger::admit_append(program_id, ledger, pool, Some((&result.pool_root, &[])), 0, Facts {
        nonzero: result.nullifier != [0; 32],
        unspent: super::pool5_ledger::unspent(marker),
        n: [result.payee, result.refund].iter().filter(|cm| **cm != [0; 32]).count() as u64,
        ..super::pool5_ledger::facts(Kind::Collect)
    })?;
    create_pool5_nullifier(program_id, payer, marker, &pool_id, &result.nullifier, slot)?;
    let mut first = None;
    for cm in [result.payee, result.refund] {
        if cm != [0; 32] {
            first.get_or_insert(insert_pool5_leaf(pool, cm)?);
        }
    }
    ShortReceipt {
        tick,
        first_output: first.ok_or(err(DreggError::Pool5Invalid))?,
    }
    .attach(&mut super::writable_data(marker)?)
    .ok_or(err(DreggError::InvalidAccountData))
}
