// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `PUBLISH_OPERATOR_ENDPOINT` (`11`): the operator's on-chain endpoint record
//! ([`dreggference_wire::operator_endpoint`]).
//!
//! The key that owns an active bond writes, rewrites or (with an empty entry list) closes the
//! record at `[b"endpoint", operator]`. The record is a fixed-size account, so a rewrite never
//! reallocates; closing returns its rent to the operator.

use dreggference_wire::operator_endpoint::{
    accounts as acc, decode_publish, OperatorEndpoint, MAX_ENTRIES_LEN, SEED_OPERATOR_ENDPOINT,
};
use dreggference_wire::protocol::DreggError;
use pinocchio::{
    cpi::Seed,
    error::ProgramError,
    sysvars::{clock::Clock, Sysvar},
    AccountView, Address, ProgramResult,
};

use crate::cpi::{close_pda_account, create_pda_account, err, verify_pda, writable_data};
use crate::processor::{load_bond, require_program_owned};

pub fn publish(program: &Address, accounts: &mut [AccountView], body: &[u8]) -> ProgramResult {
    if accounts.len() != acc::LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let entries = decode_publish(body).ok_or(err(DreggError::InvalidInstruction))?;
    if !accounts[acc::OPERATOR].is_signer() {
        return Err(ProgramError::MissingRequiredSignature);
    }
    let op = *accounts[acc::OPERATOR].address().as_array();
    let bump = verify_pda(accounts[acc::ENDPOINT].address(), &[SEED_OPERATOR_ENDPOINT, &op], program)?;
    let exists = accounts[acc::ENDPOINT].data_len() != 0;

    if entries.is_empty() {
        // Closing needs only the record's own operator: a drained or closed bond must not pin
        // a stale endpoint on chain.
        if !exists {
            return Err(err(DreggError::InvalidAccountData));
        }
        require_program_owned(&accounts[acc::ENDPOINT], program)?;
        let rec = OperatorEndpoint::unpack(&accounts[acc::ENDPOINT].try_borrow()?)
            .ok_or(err(DreggError::InvalidAccountData))?;
        if rec.operator != op {
            return Err(err(DreggError::Unauthorized));
        }
        let (operator, rest) = accounts.split_at_mut(1);
        return close_pda_account(&mut rest[acc::ENDPOINT - 1], &mut operator[0]);
    }

    let bond = load_bond(&accounts[acc::BOND], program)?;
    if bond.operator != op {
        return Err(err(DreggError::Unauthorized));
    }
    if bond.active == 0 || bond.unbonding_amount != 0 {
        return Err(err(DreggError::OperatorNotActive));
    }
    if !exists {
        let bump_s = [bump];
        create_pda_account(
            &accounts[acc::OPERATOR],
            &accounts[acc::ENDPOINT],
            OperatorEndpoint::LEN,
            program,
            &[Seed::from(SEED_OPERATOR_ENDPOINT), Seed::from(&op[..]), Seed::from(&bump_s)],
        )?;
    } else {
        require_program_owned(&accounts[acc::ENDPOINT], program)?;
        let rec = OperatorEndpoint::unpack(&accounts[acc::ENDPOINT].try_borrow()?)
            .ok_or(err(DreggError::InvalidAccountData))?;
        if rec.operator != op || rec.bump != bump {
            return Err(err(DreggError::InvalidAccountData));
        }
    }
    let mut rec = OperatorEndpoint {
        operator: op,
        published_slot: Clock::get()?.slot,
        bump,
        len: entries.len() as u16,
        entries: [0u8; MAX_ENTRIES_LEN],
    };
    rec.entries[..entries.len()].copy_from_slice(entries);
    rec.pack(&mut writable_data(&mut accounts[acc::ENDPOINT])?)
        .ok_or(err(DreggError::InvalidAccountData))
}
