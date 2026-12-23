// SPDX-License-Identifier: AGPL-3.0-or-later
//! Orders from another chain ([`crate::vault_order`]): filled by a deposit of this vault, or expired. Lean `SolanaSquaredBook/OrderFill`.

use super::bridge::{deposit, vault_of};
use super::*;
use crate::vault_order::{EXPIRED, FILL, FILLED, INVOICE, MAGIC, Order, Outcome, TERMS, scope};
use pinocchio::sysvars::{Sysvar, clock::Clock};

/// Data: [`crate::vault_order::FILL`]'s. Accounts to fill: payer (signer), vault, the record of the deposit, system program, the
/// order's record; and to expire: payer (signer), vault, system program, the order's record. An order may expire at a frozen vault, which takes no
/// deposit.
#[inline(never)]
pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    let (record, a) = a.split_last_mut().ok_or(BAD)?;
    let [payer, vault, .., system] = &*a else { return Err(BAD) };
    if system.address() != &pinocchio_system::ID || data.len() < 32 + TERMS {
        return Err(BAD);
    }
    let (genesis, rest) = data.split_at(32);
    let (terms, told) = rest.split_at(TERMS);
    vault_of(id, vault)?;
    let name = scope(&SolKeccak256, id.as_array(), genesis.try_into().expect("32 bytes"), vault.address().as_array());
    let order = Order::parse(&SolKeccak256, terms, &name).ok_or(BAD)?;
    let (kind, payee) = match told.split_at_checked(INVOICE) {
        Some((_, payee)) if op == FILL && a.len() == 4 => (FILLED, payee.try_into().map_err(|_| BAD)?),
        None if op != FILL && a.len() == 3 && told.is_empty() => (EXPIRED, [0; 20]),
        _ => return Err(BAD),
    };
    let outcome = Outcome {
        intent_id: order.intent_id,
        kind,
        timestamp: Clock::get()?.unix_timestamp.try_into().map_err(|_| STATE)?,
        payer: *payer.address().as_array(),
        payee,
    };
    if !order.accepts(&outcome) {
        return Err(STATE);
    }
    // An order has one record: this fails where there is one.
    create_pda_funded(id, payer, record, &[MAGIC, &order.intent_id], Outcome::LEN, Outcome::LEN)?;
    record.try_borrow_mut()?.copy_from_slice(&outcome.encode());
    if op == FILL {
        let invoice = told[..INVOICE].try_into().expect("an invoice");
        deposit(id, a, order.deposit(&SolKeccak256, invoice).ok_or(BAD)?)?;
    }
    Ok(())
}
