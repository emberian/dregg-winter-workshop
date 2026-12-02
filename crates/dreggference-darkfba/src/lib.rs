// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Settlement of a frozen, salted batch of bounded single-good limit orders.
#![no_std]

use pinocchio::sysvars::{clock::Clock, Sysvar};
use pinocchio::{error::ProgramError, AccountView, Address, ProgramResult};
use solana_sha256_hasher::hashv;
const OBSERVATION_SLOTS: u64 = 1500;

pinocchio::program_entrypoint!(process, 6);
pinocchio::nostd_panic_handler!();
pinocchio::no_allocator!();

const REGISTRY_DISC: &[u8] = b"DRGREG02";
const OPERATOR_DISC: &[u8] = b"DRGOPBD3";
const FBA_RECORD_DISC: &[u8] = b"DRGFBA01";
const FBA_RECORD_MIN_LEN: usize = 266;
const FBA_RECORD_OFF_STATUS: usize = 226;
const MAX_ACTIVE_OPERATORS: usize = 64;
const REGISTRY_MIN_LEN: usize = 8 + 4 + 1 + 48 * MAX_ACTIVE_OPERATORS;
const OPERATOR_BOND_LEN: usize = 180;
const UNAUTHORIZED_OPERATOR: ProgramError = ProgramError::Custom(7);

pub const STATE_SIZE: usize = 77;
pub const BONDED_STATE_SIZE: usize = 142;
const OFF_REQUIRE_BONDED: usize = 77;
const OFF_BOND_PROGRAM: usize = 78;
const OFF_SOURCE_RECORD: usize = 110;
pub const MAX_ORDERS: usize = 2000;
pub const BOOK_DOMAIN: &[u8] = b"dreggference/fba/book/v1";
pub const FILL_DOMAIN: &[u8] = b"dreggference/fba/fills/v1";
const EMPTY: u8 = 64;
const MAGIC: &[u8] = b"FBA1";
const BAD: ProgramError = ProgramError::InvalidInstructionData;
const PRICE: ProgramError = ProgramError::Custom(2);
const BALANCE: ProgramError = ProgramError::Custom(3);
const LIMIT: ProgramError = ProgramError::Custom(4);
const SLACK: ProgramError = ProgramError::Custom(5);

/// Nonempty batches pay the first tick where cumulative asks cover strictly better bids.
fn verify(orders: &[u8], fills: &[u8], price: u8, dual: u8) -> Result<u32, ProgramError> {
    if price > EMPTY || dual >= EMPTY {
        return Err(PRICE);
    }

    let mut bids = [0u32; 64];
    let mut asks = [0u32; 64];
    let mut demand = 0u32;
    let mut filled = [0u32; 2];
    let mut marginal_closed = [false; 2];
    for (order, lots) in orders.chunks_exact(3).zip(fills.chunks_exact(2)) {
        let quantity = u16::from_le_bytes([order[0], order[1]]);
        let flags = order[2];
        let tick = flags & 63;
        let side = (flags >> 6) as usize;
        let fill = u16::from_le_bytes([lots[0], lots[1]]);
        if side > 1 || (quantity == 0 && flags != 0) || fill > quantity {
            return Err(BAD);
        }
        let buy = side == 1;
        if buy {
            bids[tick as usize] += u32::from(quantity);
            demand += u32::from(quantity);
        } else {
            asks[tick as usize] += u32::from(quantity);
        }
        filled[side] += u32::from(fill);
        if fill != 0 && (price == EMPTY || (buy && tick < price) || (!buy && tick > price)) {
            return Err(LIMIT);
        }
        // For the surplus LP, positive reduced surplus forces fill = quantity,
        // negative forces zero, and zero permits a partial fill.
        if tick == dual {
            if marginal_closed[side] && fill != 0 {
                return Err(ProgramError::Custom(6));
            }
            marginal_closed[side] |= fill < quantity;
        } else if fill != if (tick > dual) == buy { quantity } else { 0 } {
            return Err(SLACK);
        }
    }
    if filled[0] != filled[1] {
        return Err(BALANCE);
    }

    let mut supply = 0u32;
    let mut best_volume = 0u32;
    let mut first_cross = EMPTY;
    for t in 0..64 {
        supply += asks[t];
        let vol = supply.min(demand);
        best_volume = best_volume.max(vol);
        demand -= bids[t];
        if first_cross == EMPTY && supply >= demand {
            first_cross = t as u8;
        }
    }
    let payment = if best_volume == 0 { EMPTY } else { dual };
    if payment != price || first_cross != dual || best_volume != filled[0] {
        return Err(PRICE);
    }
    Ok(best_volume)
}

fn settle(
    state: &mut [u8],
    address: &Address,
    book: &[u8],
    price: u8,
    dual: u8,
    fills: &[u8],
) -> ProgramResult {
    if hashv(&[BOOK_DOMAIN, address.as_ref(), &state[4..6], book]).as_ref() != &state[6..38] {
        return Err(ProgramError::Custom(1));
    }
    let volume = verify(&book[32..], fills, price, dual)?;
    state[38] = 1;
    state[39] = price;
    state[40] = dual;
    state[41..45].copy_from_slice(&volume.to_le_bytes());
    let root = hashv(&[
        FILL_DOMAIN,
        address.as_ref(),
        &state[6..38],
        &state[39..45],
        fills,
    ]);
    state[45..77].copy_from_slice(root.as_ref());
    Ok(())
}

fn settle_single_packet(
    state: &mut [u8],
    address: &Address,
    args: &[u8],
) -> ProgramResult {
    if &state[..4] != MAGIC || state[38] != 0 {
        return Err(ProgramError::InvalidAccountData);
    }
    let n = u16::from_le_bytes([state[4], state[5]]) as usize;
    let book = &args[10..];
    if n > 256 || book.len() != 32 + 3 * n {
        return Err(BAD);
    }
    let mut fills = [0u8; 512];
    let fills = &mut fills[..2 * n];
    let dual = args[1];
    // At the dual, marginal lots on each side go to the earliest slots.
    // Thus two totals encode every partial or zero fill in a 256-order book.
    let mut remaining = [
        u32::from_le_bytes(args[2..6].try_into().unwrap()),
        u32::from_le_bytes(args[6..10].try_into().unwrap()),
    ];
    for (row, out) in book[32..].chunks_exact(3).zip(fills.chunks_exact_mut(2)) {
        let qty = u16::from_le_bytes([row[0], row[1]]);
        let tick = row[2] & 63;
        let buy = row[2] & 64 != 0;
        let fill = if tick == dual {
            let left = &mut remaining[buy as usize];
            let take = (*left).min(u32::from(qty));
            *left -= take;
            take as u16
        } else if (tick > dual) == buy {
            qty
        } else {
            0
        };
        out.copy_from_slice(&fill.to_le_bytes());
    }
    if remaining != [0, 0] {
        return Err(BALANCE);
    }
    settle(state, address, book, args[0], dual, fills)
}

/// Verify that `operator` is an active `$DREGG`-bonded custodian registered in
/// the pinned `expected_bond_program`'s `OperatorRegistry` (`DRGREG02`) and `OperatorBond` (`DRGOPBD3`) PDAs.
fn verify_active_bonded_operator(
    expected_bond_program: &[u8; 32],
    operator: &AccountView,
    operator_bond: &AccountView,
    registry: &AccountView,
    bond_program: &AccountView,
) -> ProgramResult {
    if *expected_bond_program == [0; 32]
        || bond_program.address().as_ref() != expected_bond_program
        || !operator.is_signer()
        || !bond_program.executable()
        || !operator_bond.owned_by(bond_program.address())
        || !registry.owned_by(bond_program.address())
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let op_bytes = operator.address().as_ref();
    let bond = operator_bond.try_borrow()?;
    if bond.len() < OPERATOR_BOND_LEN
        || &bond[..8] != OPERATOR_DISC
        || &bond[8..40] != op_bytes
        || bond[137] != 1
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let expected_bond = hashv(&[
        b"operator",
        op_bytes,
        &[bond[138]],
        bond_program.address().as_ref(),
        b"ProgramDerivedAddress",
    ]);
    if operator_bond.address().as_ref() != expected_bond.as_ref() {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let reg = registry.try_borrow()?;
    if reg.len() < REGISTRY_MIN_LEN || &reg[..8] != REGISTRY_DISC {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let expected_reg = hashv(&[
        b"registry",
        &[reg[12]],
        bond_program.address().as_ref(),
        b"ProgramDerivedAddress",
    ]);
    if registry.address().as_ref() != expected_reg.as_ref() {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let count = u32::from_le_bytes(reg[8..12].try_into().unwrap()) as usize;
    if count > MAX_ACTIVE_OPERATORS {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let in_registry = reg[13..13 + 32 * count]
        .chunks_exact(32)
        .any(|pk| pk == op_bytes);
    if !in_registry {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    Ok(())
}

/// Verify that a `$DREGG`-bonded `FBA1` batch's linked `FbaBatchRecord` is no longer `Frozen`
/// (`status != 0` or closed) before allowing a close ticket or account closure.
fn verify_bonded_batch_closable(state: &[u8], source_record: &AccountView) -> ProgramResult {
    let bond_prog: [u8; 32] = state[OFF_BOND_PROGRAM..OFF_BOND_PROGRAM + 32]
        .try_into()
        .unwrap();
    let expected_rec: [u8; 32] = state[OFF_SOURCE_RECORD..OFF_SOURCE_RECORD + 32]
        .try_into()
        .unwrap();
    if bond_prog == [0; 32]
        || expected_rec == [0; 32]
        || source_record.address().as_ref() != &expected_rec
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    if source_record.lamports() == 0 {
        return Ok(());
    }
    if !source_record.owned_by(&Address::new_from_array(bond_prog)) {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    let rec = source_record.try_borrow()?;
    if rec.len() < FBA_RECORD_MIN_LEN
        || &rec[..8] != FBA_RECORD_DISC
        || rec[FBA_RECORD_OFF_STATUS] == 0
    {
        return Err(UNAUTHORIZED_OPERATOR);
    }
    Ok(())
}

fn process(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let (tag, args) = data.split_first().ok_or(BAD)?;
    let (batch, rest) = accounts
        .split_first_mut()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    if !batch.owned_by(id) || !batch.is_writable() {
        return Err(ProgramError::InvalidAccountOwner);
    }
    // Keep the canonical batch intact while downstream observers consume it.
    // An independent 44-byte account records the batch address, state digest and request time.
    // Bonded batches (`BONDED_STATE_SIZE`, `require_bonded == 1`) additionally require proving
    // that the linked `FbaBatchRecord` is no longer `Frozen` before queuing closure.
    if *tag == 4 {
        let (ticket, source_opt) = match rest {
            [ticket] => (ticket, None),
            [ticket, source_record] => (ticket, Some(&*source_record)),
            _ => return Err(BAD),
        };
        if !args.is_empty()
            || !batch.is_signer()
            || !ticket.is_signer()
            || !ticket.is_writable()
            || !ticket.owned_by(id)
        {
            return Err(BAD);
        }
        let state = batch.try_borrow()?;
        let is_unbonded = state.len() == STATE_SIZE && &state[..4] == MAGIC;
        let is_bonded = state.len() == BONDED_STATE_SIZE
            && &state[..4] == MAGIC
            && state[OFF_REQUIRE_BONDED] == 1;
        if !is_unbonded && !is_bonded {
            return Err(BAD);
        }
        if is_bonded {
            let source_record = source_opt.ok_or(UNAUTHORIZED_OPERATOR)?;
            verify_bonded_batch_closable(&state, source_record)?;
        } else if source_opt.is_some() {
            return Err(BAD);
        }
        let mut data = ticket.try_borrow_mut()?;
        if data.len() != 44 || &data[..4] != [0; 4] {
            return Err(BAD);
        }
        data[..4].copy_from_slice(b"FBC1");
        data[4..36].copy_from_slice(
            hashv(&[
                b"dreggference/fba/close/v1",
                batch.address().as_ref(),
                &state,
            ])
            .as_ref(),
        );
        data[36..44].copy_from_slice(&Clock::get()?.slot.to_le_bytes());
        return Ok(());
    }
    if *tag == 3 {
        let (recipient, extra) = rest.split_first_mut().ok_or(BAD)?;
        if !args.is_empty()
            || !batch.is_signer()
            || !recipient.is_writable()
            || recipient.address() == batch.address()
        {
            return Err(BAD);
        }
        let mut refund = batch.lamports();
        {
            let state = batch.try_borrow()?;
            let is_unbonded = state.len() == STATE_SIZE && &state[..4] == MAGIC;
            let is_bonded = state.len() == BONDED_STATE_SIZE
                && &state[..4] == MAGIC
                && state[OFF_REQUIRE_BONDED] == 1;
            if is_unbonded || is_bonded {
                let (ticket, source_opt) = if is_bonded {
                    let [ticket, source_record] = extra else {
                        return Err(UNAUTHORIZED_OPERATOR);
                    };
                    (ticket, Some(&*source_record))
                } else {
                    let [ticket] = extra else { return Err(BAD) };
                    (ticket, None)
                };
                if let Some(source_record) = source_opt {
                    verify_bonded_batch_closable(&state, source_record)?;
                }
                if !ticket.owned_by(id)
                    || !ticket.is_writable()
                    || ticket.address() == recipient.address()
                {
                    return Err(BAD);
                }
                {
                    let data = ticket.try_borrow()?;
                    if data.len() != 44
                        || &data[..4] != b"FBC1"
                        || &data[4..36]
                            != hashv(&[
                                b"dreggference/fba/close/v1",
                                batch.address().as_ref(),
                                &state,
                            ])
                            .as_ref()
                        || Clock::get()?.slot
                            < u64::from_le_bytes(data[36..44].try_into().unwrap())
                                .saturating_add(OBSERVATION_SLOTS)
                    {
                        return Err(BAD);
                    }
                }
                refund = refund.checked_add(ticket.lamports()).ok_or(BAD)?;
                ticket.close()?;
            } else if !extra.is_empty()
                || !(state.len() == 44 && &state[..4] == b"FBC1"
                    || (state.len() == STATE_SIZE || state.len() == BONDED_STATE_SIZE)
                        && state[..4] == [0; 4])
            {
                return Err(BAD);
            }
        }
        recipient.set_lamports(recipient.lamports().checked_add(refund).ok_or(BAD)?);
        return batch.close();
    }
    let signer = batch.is_signer();
    let address = batch.address().clone();
    let mut state = batch.try_borrow_mut()?;
    if state.len() != STATE_SIZE && state.len() != BONDED_STATE_SIZE {
        return Err(ProgramError::InvalidAccountData);
    }
    match (tag, rest) {
        (0, []) if args.len() == 34 && signer && state.len() == STATE_SIZE => {
            let n = u16::from_le_bytes([args[0], args[1]]) as usize;
            if &state[..4] != [0; 4] || !(1..=MAX_ORDERS).contains(&n) {
                return Err(BAD);
            }
            state[..4].copy_from_slice(MAGIC);
            state[4..38].copy_from_slice(args);
            Ok(())
        }
        // Opcode 6: Freeze a `$DREGG`-bonded `FBA1` batch via PDA-signed CPI from `bond_program`,
        // pinning `require_bonded = 1`, `bond_program`, and `source_record` inside the batch state.
        (6, [source_record]) if args.len() == 66 && signer && state.len() == BONDED_STATE_SIZE => {
            let n = u16::from_le_bytes([args[0], args[1]]) as usize;
            let bond_prog: [u8; 32] = args[34..66].try_into().unwrap();
            if &state[..4] != [0; 4]
                || !(1..=MAX_ORDERS).contains(&n)
                || bond_prog == [0; 32]
                || !source_record.is_signer()
                || !source_record.owned_by(&Address::new_from_array(bond_prog))
            {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            state[..4].copy_from_slice(MAGIC);
            state[4..38].copy_from_slice(&args[..34]);
            state[OFF_REQUIRE_BONDED] = 1;
            state[OFF_BOND_PROGRAM..OFF_BOND_PROGRAM + 32].copy_from_slice(&bond_prog);
            state[OFF_SOURCE_RECORD..OFF_SOURCE_RECORD + 32]
                .copy_from_slice(source_record.address().as_ref());
            Ok(())
        }
        (1, [witness]) if args.len() >= 6 => {
            if state.len() != STATE_SIZE {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            if &state[..4] != MAGIC || state[38] != 0 {
                return Err(ProgramError::InvalidAccountData);
            }
            let n = u16::from_le_bytes([state[4], state[5]]) as usize;
            let offset = u32::from_le_bytes(args[..4].try_into().unwrap()) as usize;
            let data = witness.try_borrow()?;
            let book_end = offset.checked_add(32 + 3 * n).ok_or(BAD)?;
            let book = data.get(offset..book_end).ok_or(BAD)?;
            // Inline fills for small certificates, or staged directly after the opened book.
            let fills = if args.len() == 6 {
                data.get(book_end..book_end.checked_add(2 * n).ok_or(BAD)?)
                    .ok_or(BAD)?
            } else if args.len() == 6 + 2 * n {
                &args[6..]
            } else {
                return Err(BAD);
            };
            settle(&mut state, &address, book, args[4], args[5], fills)
        }
        (2, []) if args.len() >= 42 => {
            if state.len() != STATE_SIZE {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            settle_single_packet(&mut state, &address, args)
        }
        // Opcode 5: Single-packet Farkas settlement gated on an active `$DREGG`-bonded
        // operator verified directly against the pinned `bond_program`'s OperatorRegistry & Bond PDAs.
        (5, [operator, operator_bond, registry, bond_program]) if args.len() >= 42 => {
            if state.len() != BONDED_STATE_SIZE
                || &state[..4] != MAGIC
                || state[OFF_REQUIRE_BONDED] != 1
            {
                return Err(UNAUTHORIZED_OPERATOR);
            }
            let expected_bond_program: [u8; 32] = state[OFF_BOND_PROGRAM..OFF_BOND_PROGRAM + 32]
                .try_into()
                .unwrap();
            verify_active_bonded_operator(
                &expected_bond_program,
                operator,
                operator_bond,
                registry,
                bond_program,
            )?;
            settle_single_packet(&mut state, &address, args)
        }
        _ => Err(BAD),
    }
}
