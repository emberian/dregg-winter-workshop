//! Native SOL, exclusively funded by system transfers. Each append stores
//! enough public history for a stranger to rebuild paths after the writer
//! closes the proof. One durable marker per nullifier, across all roots.
use super::{BAD, STATE, create_pda_funded, credit, rd_u64};
use crate::{keccak::SolKeccak256 as H, row_order as order, row_stage as stage, row_vault::*};
use pinocchio::{AccountView, Address, ProgramResult};
use pinocchio_system::instructions::Transfer;

#[inline(never)]
fn publish(
    id: &Address,
    payer: &AccountView,
    pool: &mut AccountView,
    record: &mut AccountView,
    leaves: &[u8],
    capsule: &[u8],
) -> ProgramResult {
    let first = rd_u64(&pool.try_borrow()?, COUNT).to_le_bytes();
    let key = pool.address().as_ref();
    let len = LEAVES + leaves.len() + capsule.len();
    create_pda_funded(id, payer, record, &[RECORD, key, &first], len, len)?;
    let mut out = record.try_borrow_mut()?;
    out[..8].copy_from_slice(RECORD);
    out[8..40].copy_from_slice(key);
    out[FIRST..LEAVES].copy_from_slice(&first);
    out[LEAVES..LEAVES + leaves.len()].copy_from_slice(leaves);
    out[LEAVES + leaves.len()..].copy_from_slice(capsule);
    let mut data = pool.try_borrow_mut()?;
    for leaf in leaves.as_chunks::<32>().0 {
        let root = append(&H, &mut data, *leaf).ok_or(BAD)?;
        out[ROOT..ROOT + 32].copy_from_slice(&root);
    }
    Ok(())
}

#[inline(never)]
fn deposit(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [payer, pool, record, system] = a else {
        return Err(BAD);
    };
    if !matches!(data.len(), 97 | 129) || system.address() != &pinocchio_system::ID {
        return Err(BAD);
    }
    let genesis: &[u8; 32] = data[..32].try_into().unwrap();
    let tier = &data[32..33];
    stage::schedule(tier[0]).ok_or(BAD)?;
    let amount = rd_u64(data, 33);
    let owner = data[41..73].try_into().unwrap();
    if amount == 0 || owner == &[0; 32] {
        return Err(BAD);
    }
    let domain = scope(&H, id.as_array(), genesis, pool.address().as_array());
    if !pool.owned_by(id) {
        create_pda_funded(id, payer, pool, &[POOL, genesis, tier], POOL_LEN, POOL_LEN)?;
        let mut b = pool.try_borrow_mut()?;
        b[..8].copy_from_slice(POOL);
        b[SCOPE..TIER].copy_from_slice(&domain);
        b[TIER] = tier[0];
    }
    {
        let mut b = pool.try_borrow_mut()?;
        if b.len() != POOL_LEN || &b[..8] != POOL || b[SCOPE..TIER] != domain || b[TIER] != tier[0]
        {
            return Err(STATE);
        }
        let new = rd_u64(&b, BALANCE).checked_add(amount).ok_or(BAD)?;
        b[BALANCE..BALANCE + 8].copy_from_slice(&new.to_le_bytes());
    }
    Transfer {
        from: payer,
        to: pool,
        lamports: amount,
    }
    .invoke()?;
    let leaf = deposit_leaf(&H, amount, owner, data[73..97].try_into().unwrap());
    publish(id, payer, pool, record, &leaf, &data[97..])
}

/// FILL takes the ordinary deposit accounts plus the outcome PDA. EXPIRE
/// needs only payer, system and outcome, even if no pool exists yet.
/// Both require the same uninitialized PDA. Solana rolls back its creation
/// if the transfer, publication or any later instruction fails.
#[inline(never)]
fn settle_order(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    use order::{INVOICE, Order, Outcome, TERMS};
    use pinocchio::sysvars::{Sysvar, clock::Clock};

    let (marker, accounts) = a.split_last_mut().ok_or(BAD)?;
    let [payer, .., system] = accounts else {
        return Err(BAD);
    };
    if system.address() != &pinocchio_system::ID || data.len() < 33 + TERMS {
        return Err(BAD);
    }
    let genesis: &[u8; 32] = data[..32].try_into().unwrap();
    let tier = data[32];
    stage::schedule(tier).ok_or(BAD)?;
    let pool = Address::find_program_address(&[POOL, genesis, &[tier]], id).0;
    let domain = scope(&H, id.as_array(), genesis, pool.as_array());
    let (terms, extra) = data[33..].split_at(TERMS);
    let terms = Order::parse(&H, terms, &domain).ok_or(BAD)?;
    let (kind, payee) = match op {
        order::FILL if extra.len() == INVOICE + 20 => {
            (order::FILLED, extra[INVOICE..].try_into().unwrap())
        }
        order::EXPIRE if extra.is_empty() => (order::EXPIRED, [0; 20]),
        _ => return Err(BAD),
    };
    let outcome = Outcome {
        intent_id: terms.intent_id,
        kind,
        timestamp: Clock::get()?.unix_timestamp.try_into().map_err(|_| BAD)?,
        payer: *payer.address().as_array(),
        payee,
    };
    if !terms.accepts(&outcome) {
        return Err(BAD);
    }
    create_pda_funded(
        id,
        payer,
        marker,
        &[order::MAGIC, &terms.intent_id],
        Outcome::LEN,
        Outcome::LEN,
    )?;
    match accounts {
        [_, target, _, _] if kind == order::FILLED && target.address() == &pool => {
            let payload = terms
                .deposit(&H, genesis, tier, &extra[..INVOICE])
                .ok_or(BAD)?;
            deposit(id, accounts, &payload)?;
        }
        [_, _] if kind == order::EXPIRED => {}
        _ => return Err(BAD),
    }
    marker.try_borrow_mut()?.copy_from_slice(&outcome.encode());
    Ok(())
}

#[inline(never)]
fn spend(id: &Address, a: &mut [AccountView], data: &[u8]) -> ProgramResult {
    let [
        payer,
        pool,
        proof,
        known,
        record,
        nf0,
        nf1,
        dest,
        system,
        refunds @ ..,
    ] = a
    else {
        return Err(BAD);
    };
    if system.address() != &pinocchio_system::ID
        || !pool.owned_by(id)
        || !proof.owned_by(id)
        || !known.owned_by(id)
    {
        return Err(STATE);
    }
    let pool_key = pool.address().clone();
    let s = proof.try_borrow()?;
    if s.get(..8) != Some(stage::MAGIC) || s[stage::PHASE] != stage::COMPLETE {
        return Err(STATE);
    }
    let header = stage::payload_start(&s).ok_or(STATE)?;
    // A lease cannot be consumed without returning its entire balance.
    // Once expired, only the independent sweep path remains.
    let (refunds, payout) = if matches!(data.len(), 0 | 32) {
        refunds.split_at_mut(refunds.len())
    } else if refunds.len() == 3 && data.len() == 12 {
        refunds.split_at_mut(2)
    } else {
        return Err(BAD);
    };
    let refund = match (header, refunds) {
        (stage::HEADER, []) => None,
        (stage::LEASE_HEADER, [funder, writer]) => {
            use pinocchio::sysvars::{Sysvar, clock::Clock};
            if &s[stage::WRITER..stage::EXPECTED] != writer.address().as_ref()
                || &s[stage::FUNDER..stage::DEADLINE] != funder.address().as_ref()
                || Clock::get()?.slot >= rd_u64(&s, stage::DEADLINE)
            {
                return Err(STATE);
            }
            Some((funder, writer))
        }
        _ => return Err(STATE),
    };
    let io = s.get(header + PUBLIC.start..header + PUBLIC.end).ok_or(STATE)?;
    let amount = u64::from_be_bytes(io[280..288].try_into().unwrap());
    let to = dest.address().as_array();
    // The ordinary memo carries all 32 payout bytes. A paid exit
    // binds those bytes and the complete operator quote instead.
    let (memo, net, shares) = if let [sponsor] = payout {
        let (reserve, writer) = refund.as_ref().ok_or(BAD)?;
        let authorized = Address::find_program_address(
            &[
                stage::RESERVE,
                sponsor.address().as_ref(),
                writer.address().as_ref(),
                &s[stage::DEADLINE..stage::DEADLINE + 8],
            ],
            id,
        )
        .0;
        if reserve.address() != &authorized {
            return Err(STATE);
        }
        let fee = rd_u64(data, 4);
        let shares = fee_shares(fee, super::rd_u16(data, 0), super::rd_u16(data, 2)).ok_or(BAD)?;
        if !payer.is_signer() || fee >= amount {
            return Err(BAD);
        }
        let memo = exit_memo(
            &H,
            id.as_array(),
            to,
            sponsor.address().as_array(),
            writer.address().as_array(),
            data.try_into().map_err(|_| BAD)?,
        )
        .ok_or(BAD)?;
        (memo, amount - fee, shares)
    } else if data.len() == 32 {
        if amount == 0 || !padded_from(&H, io, 1) {
            return Err(BAD);
        }
        let memo = send_memo(&H, to, data.try_into().unwrap()).ok_or(BAD)?;
        (memo, amount, [0; 3])
    } else {
        (*to, amount, [0; 3])
    };
    if io[224..280] != [0; 56]
        || io[288..300] != [0; 12]
        || io[64..96] == io[96..128]
        || (amount == 0 && io[300..320] != [0; 20])
        || (amount != 0
            && (io[320..352] != memo
                || io[300..320] != to[12..]
                || pool.address() == dest.address()
                || proof.address() == dest.address()
                || *to == [0; 32]))
    {
        return Err(BAD);
    }
    {
        let mut b = pool.try_borrow_mut()?;
        let root = known.try_borrow()?;
        if b.len() != POOL_LEN
            || &b[..8] != POOL
            || b[TIER] != s[stage::PROFILE]
            || b[SCOPE..TIER] != io[..32]
            || leaf_bytes(root.len()).is_none()
            || &root[..8] != RECORD
            || &root[8..40] != pool_key.as_ref()
            || root[ROOT..ROOT + 32] != io[32..64]
        {
            return Err(STATE);
        }
        let balance = rd_u64(&b, BALANCE).checked_sub(amount).ok_or(STATE)?;
        b[BALANCE..BALANCE + 8].copy_from_slice(&balance.to_le_bytes());
    }
    for (marker, nf) in [(nf0, &io[64..96]), (nf1, &io[96..128])] {
        create_pda_funded(
            id,
            payer,
            marker,
            &[SPENT, pool.address().as_ref(), nf],
            8,
            8,
        )?;
        marker.try_borrow_mut()?.copy_from_slice(SPENT);
    }
    if data.len() == 32 {
        publish(id, payer, pool, record, &io[128..160], data)?;
    } else if amount == 0 || !padded_from(&H, io, 0) {
        // General spends retain every output. A full withdrawal with
        // three verified pads needs no new root, even at tree capacity.
        publish(id, payer, pool, record, &io[128..224], &[])?;
    }
    if amount != 0 {
        pool.set_lamports(pool.lamports().checked_sub(amount).ok_or(STATE)?);
        credit(dest, net)?;
    }
    drop(s);
    if let Some((funder, writer)) = refund {
        if let [sponsor] = payout {
            credit(sponsor, shares[0])?;
            credit(writer, shares[1])?;
            credit(payer, shares[2])?;
        }
        super::row::pay_bond(proof, writer, stage::WRITER_BOND)?;
        super::wipe_close_and_refund(proof, funder)?;
    }
    Ok(())
}

pub(super) fn process(id: &Address, a: &mut [AccountView], op: u8, data: &[u8]) -> ProgramResult {
    match op {
        DEPOSIT => deposit(id, a, data),
        order::FILL | order::EXPIRE => settle_order(id, a, op, data),
        SPLIT_FEE => split_fee(id, a, data),
        SPEND => spend(id, a, data),
        _ => Err(BAD),
    }
}

/// The public withdrawal funds the fee PDA independently from rent.
/// Consume all available revenue. In normal use this instruction follows
/// spend in the same transaction, so no claimable balance survives it.
#[inline(never)]
fn split_fee(id: &Address, accounts: &mut [AccountView], data: &[u8]) -> ProgramResult {
    use pinocchio::cpi::{Seed, Signer};
    let [pot, capital, writer, closer, system] = accounts else {
        return Err(BAD);
    };
    if data.len() != 4
        || !closer.is_signer()
        || system.address() != &pinocchio_system::ID
        || !pot.owned_by(&pinocchio_system::ID)
        || pot.data_len() != 0
        || pot.address() == closer.address()
    {
        return Err(BAD);
    }
    let a = capital.address().as_ref();
    let b = writer.address().as_ref();
    let (key, bump) = Address::find_program_address(&[FEE, a, b, data], id);
    if pot.address() != &key {
        return Err(STATE);
    }
    let shares = fee_shares(
        pot.lamports(),
        super::rd_u16(data, 0),
        super::rd_u16(data, 2),
    )
    .ok_or(BAD)?;
    let bump = [bump];
    let seeds = [
        Seed::from(FEE.as_slice()),
        Seed::from(a),
        Seed::from(b),
        Seed::from(data),
        Seed::from(&bump),
    ];
    for (to, lamports) in [&*capital, &*writer, &*closer].into_iter().zip(shares) {
        if lamports != 0 {
            Transfer {
                from: pot,
                to,
                lamports,
            }
            .invoke_signed(&[Signer::from(&seeds[..])])?;
        }
    }
    Ok(())
}
