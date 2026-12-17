// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Retained exit tickets of a `DRGPOOL5` pool (opcodes `118`, `119`; see
//! [`dreggference_wire::pool5_ledger`]). Each arm gathers the facts the pool's state gives about
//! its statement and asks `Dreggference.D12Room.step64`, the admission of one
//! `Dreggference.D12Ledger.step` append compiled from Lean (`dreggference-d12`), whether the
//! append is admitted, with the tree capacity less three positions for every ticket outstanding
//! afterwards (`D12Room.reserved64`). Nothing is changed before it admits. The proof receipt and the
//! operator's `ML-DSA-44` job are then consumed and the effects applied with the same helpers as
//! `98` and `102`.

use super::{
    acc, apply_spend, consume_pool5_receipt, create_pool5_nullifier, err, insert_pool5_leaf,
    load_pool5_meta, perr, writable_data, AccountView, Address, Clock, DreggError, Pool5AssetVault,
    Pool5Error, Pool5Meta, Pool5State, ProgramError, ProgramResult, Seed, SettleOrRefundPool5PayWordArgs,
    SpendPool5PrivateArgs, Sysvar,
};
use crate::cpi::{close_pda_account, create_pda_account, verify_pda};
use crate::ed448_slash::load_node_id;
use crate::pq_receipt::consume_accepted;
use dreggference_d12::{Facts, Kind};
use dreggference_wire::pool5::refresh::split_spend_body;
use dreggference_wire::pool5_ledger::{
    retain_accounts as ra, retain_digest, split_retain_body, ticket_spend_accounts as ta,
    ticket_spend_binding, ticket_spend_digest, Pool5Ledger, Pool5Ticket, SEED_POOL5_LEDGER,
    SEED_POOL5_TICKET,
};
use dreggference_wire::pool5_payword::{pool5_payword_binding, PAYWORD_SETTLE_MODE_TICKS};
use dreggference_wire::pq_receipt::MldsaJobKind;
use solana_sha256_hasher::hashv;

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    hashv(parts).to_bytes()
}

fn ticket_err() -> ProgramError {
    err(DreggError::Pool5TicketInvalid)
}

/// Ask the compiled `D12Room.step64` and map the refusal it names to the program's error.
fn admit(facts: &Facts) -> ProgramResult {
    let e = match dreggference_d12::admit(facts) {
        0 => return Ok(()),
        1 | 15 => return Err(err(DreggError::InvalidInstruction)),
        2 => return Err(err(DreggError::Pool5Invalid)),
        11 | 13 => return Err(ticket_err()),
        14 => return Err(err(DreggError::PayWordInvalid)),
        3 => Pool5Error::UnknownRoot,
        4 => Pool5Error::ZeroNullifier,
        5 => Pool5Error::DuplicateNullifier,
        6 => Pool5Error::NullifierAlreadySpent,
        7 => Pool5Error::PoolFull,
        8 => Pool5Error::InsufficientVaultFunds,
        9 => Pool5Error::ZeroLeaf,
        10 => Pool5Error::Overflow,
        _ => return Err(err(DreggError::Pool5Invalid)),
    };
    Err(perr(e))
}

/// What the pool account states for an append against `root`.
struct PoolView {
    root_known: bool,
    leaves: u64,
    capacity: u64,
    cluster_genesis: [u8; 32],
}

#[inline(never)]
fn pool_view(pool: &AccountView, root: &[u8; 32], prefix: &[u8]) -> Result<PoolView, ProgramError> {
    let data = pool.try_borrow()?;
    let state = Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?;
    Ok(PoolView {
        root_known: state.check_spend_root(root, prefix).is_ok(),
        leaves: state.next_leaf_index().into(),
        capacity: state.capacity().into(),
        cluster_genesis: *state.cluster_genesis(),
    })
}

/// The capacity an append may fill when `tickets` are outstanding after it: `D12Room.reserved64`.
fn reserved_capacity(view: &PoolView, tickets: u32) -> u64 {
    dreggference_d12::reserved(view.capacity, tickets.into())
}

pub(crate) fn unspent(marker: &AccountView) -> bool {
    marker.data_len() == 0 && marker.owned_by(&pinocchio_system::ID)
}

/// Facts of an append of `kind` before the instruction states its own: every set fact true, no
/// leaves, no value. The pool's size, capacity and root are filled in by [`admit_append`].
pub(crate) fn facts(kind: Kind) -> Facts {
    Facts {
        kind,
        scope: true,
        root: true,
        nonzero: true,
        distinct: true,
        unspent: true,
        cms: true,
        same: true,
        positive: true,
        held: true,
        leaves: 0,
        cap: 0,
        n: 0,
        bal: 0,
        amount: 0,
    }
}

/// The pool's ledger account, which every appending instruction carries as its last account,
/// and the instruction's own accounts before it.
pub(crate) fn split_ledger(
    accounts: &mut [AccountView],
) -> Result<(&mut [AccountView], &AccountView), ProgramError> {
    let (ledger, rest) = accounts
        .split_last_mut()
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    Ok((rest, ledger))
}

/// The liability of the pool's vault of `asset`, or zero when it does not exist yet.
pub(crate) fn liability(
    program_id: &Address,
    vault: &AccountView,
    pool_id: &[u8; 32],
    asset: &[u8; 32],
) -> Result<u64, ProgramError> {
    if !vault.owned_by(program_id) {
        return Ok(0);
    }
    Ok(Pool5AssetVault::unpack(&vault.try_borrow()?)
        .filter(|v| &v.pool_id == pool_id && &v.asset_mint == asset)
        .map_or(0, |v| v.liability))
}

/// Admit one append of a Pool5 instruction through `D12Room.step64` before it changes anything.
/// The tree's size `extra` positions ahead (the earlier legs of the same instruction) and the
/// capacity the pool's outstanding tickets leave come from the pool and ledger accounts; `root`
/// (the statement's root and its refresh suffix) is looked up in the pool's rings, and a
/// statement without a root has none to check.
#[inline(never)]
pub(crate) fn admit_append(
    program_id: &Address,
    ledger: &AccountView,
    pool: &AccountView,
    root: Option<(&[u8; 32], &[u8])>,
    extra: u64,
    mut f: Facts,
) -> ProgramResult {
    let data = pool.try_borrow()?;
    let state = Pool5State::load(&*data).ok_or(err(DreggError::Pool5Invalid))?;
    let (l, _) = read_ledger(program_id, ledger, state.pool_id())?;
    f.root = root.is_none_or(|(r, p)| state.check_spend_root(r, p).is_ok());
    f.leaves = u64::from(state.next_leaf_index()) + extra;
    f.cap = dreggference_d12::reserved(state.capacity().into(), l.tickets.into());
    admit(&f)
}

/// The pool's ledger account, or a new one when it does not exist yet.
fn read_ledger(
    program_id: &Address,
    ledger: &AccountView,
    pool_id: &[u8; 32],
) -> Result<(Pool5Ledger, bool), ProgramError> {
    let bump = verify_pda(ledger.address(), &[SEED_POOL5_LEDGER, pool_id], program_id)?;
    if ledger.data_len() == 0 {
        return Ok((Pool5Ledger { pool_id: *pool_id, tickets: 0, bump }, false));
    }
    if !ledger.owned_by(program_id) {
        return Err(ProgramError::IncorrectProgramId);
    }
    let l = Pool5Ledger::unpack(&ledger.try_borrow()?).ok_or_else(ticket_err)?;
    if &l.pool_id != pool_id || l.bump != bump {
        return Err(ticket_err());
    }
    Ok((l, true))
}

fn write_ledger(
    program_id: &Address,
    payer: &AccountView,
    ledger: &mut AccountView,
    l: &Pool5Ledger,
    exists: bool,
) -> ProgramResult {
    if !exists {
        let bump = [l.bump];
        create_pda_account(payer, ledger, Pool5Ledger::LEN, program_id, &[
            Seed::from(SEED_POOL5_LEDGER),
            Seed::from(&l.pool_id[..]),
            Seed::from(&bump),
        ])?;
    }
    l.pack(&mut writable_data(ledger)?).ok_or(err(DreggError::InvalidAccountData))
}

/// `RETAIN_POOL5_PAYWORD` (opcode `118`): a PayWord collection whose proceeds stay shielded with
/// a retained exit ticket. Accounts: [`ra`].
///
/// The statement is `102`'s in tick mode with the ticket account as its bound recipient. The
/// operator named by the `OperatorNodeIdentity` must have an accepted `Ledger` job, owned by the
/// fee payer and bound to this cluster, over [`retain_digest`] of the ticket, the effect in the
/// body and the statement.
#[inline(never)]
pub(crate) fn retain_payword(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    if accounts.len() != ra::LEN {
        return Err(ProgramError::NotEnoughAccountKeys);
    }
    let invalid = || err(DreggError::InvalidInstruction);
    let (body, effect) = split_retain_body(body).ok_or_else(invalid)?;
    let (body, prefix) =
        split_spend_body(body, SettleOrRefundPool5PayWordArgs::BODY_LEN).ok_or_else(invalid)?;
    let args = SettleOrRefundPool5PayWordArgs::decode(body).ok_or_else(invalid)?;
    if args.settle_mode != PAYWORD_SETTLE_MODE_TICKS {
        return Err(err(DreggError::PayWordInvalid));
    }
    let meta = load_pool5_meta(&accounts[ra::POOL5], program_id, None)?;
    let view = pool_view(&accounts[ra::POOL5], &args.pool_root, prefix)?;
    let ticket_key = *accounts[ra::TICKET].address().as_array();
    let ticket_bump = verify_pda(
        accounts[ra::TICKET].address(),
        &[SEED_POOL5_TICKET, &meta.pool_id, &args.nullifier],
        program_id,
    )?;
    if accounts[ra::TICKET].data_len() != 0 {
        return Err(ticket_err());
    }
    let (mut ledger, exists) = read_ledger(program_id, &accounts[ra::LEDGER], &meta.pool_id)?;
    ledger.tickets = ledger.tickets.checked_add(1).ok_or(err(DreggError::ArithmeticOverflow))?;

    // The proceeds, and the refund when the channel was not paid in full (a zero refund
    // commitment is its absence).
    let outputs = [args.payee_proceeds_cm, args.payer_refund_cm];
    admit(&Facts {
        kind: Kind::Collect,
        scope: true,
        root: view.root_known,
        nonzero: args.nullifier != [0; 32],
        distinct: true,
        unspent: unspent(&accounts[ra::NULLIFIER]),
        cms: args.payee_proceeds_cm != [0; 32],
        same: true,
        positive: true,
        held: true,
        leaves: view.leaves,
        cap: reserved_capacity(&view, ledger.tickets),
        n: 1 + u64::from(args.payer_refund_cm != [0; 32]),
        bal: 0,
        amount: 0,
    })?;

    let now = Clock::get()?.slot;
    let binding = pool5_payword_binding(
        program_id.as_array(),
        &meta.pool_id,
        &meta.pool_scope,
        args.expiry_slot,
        args.settle_mode,
        &ticket_key,
        &[0; 32],
        &args.memo_hash,
    );
    let stmt = args.to_public(meta.pool_scope, binding);
    stmt.check_onchain_invariants(now)
        .map_err(|e| err(DreggError::from(e)))?;
    let stmts_root = stmt.statements_root();
    consume_pool5_receipt(
        &accounts[ra::FEE_PAYER],
        &accounts[ra::ZK_STAGE],
        &accounts[ra::ZK_VERIFIER],
        &meta.verifier_program,
        &meta.payword_vk_digest,
        &stmts_root,
        meta.min_security_tier,
    )?;
    let operator = load_node_id(&accounts[ra::NODE_ID], program_id)?.operator;

    {
        let (left, right) = accounts.split_at_mut(ra::NULLIFIER);
        create_pool5_nullifier(
            program_id,
            &left[ra::FEE_PAYER],
            &mut right[0],
            &meta.pool_id,
            &args.nullifier,
            now,
        )?;
    }
    let mut first = None;
    for cm in outputs {
        if cm != [0; 32] {
            first.get_or_insert(insert_pool5_leaf(&mut accounts[ra::POOL5], cm)?);
        }
    }
    let ticket = Pool5Ticket {
        pool_id: meta.pool_id,
        channel: args.nullifier,
        operator,
        effect,
        first_output: first.ok_or(err(DreggError::PayWordInvalid))?,
        bump: ticket_bump,
    };
    let bump = [ticket_bump];
    create_pda_account(&accounts[ra::FEE_PAYER], &accounts[ra::TICKET], Pool5Ticket::LEN, program_id, &[
        Seed::from(SEED_POOL5_TICKET),
        Seed::from(&meta.pool_id[..]),
        Seed::from(&args.nullifier[..]),
        Seed::from(&bump),
    ])?;
    ticket
        .pack(&mut writable_data(&mut accounts[ra::TICKET])?)
        .ok_or(err(DreggError::InvalidAccountData))?;
    {
        let (head, tail) = accounts.split_at_mut(ra::LEDGER);
        write_ledger(program_id, &head[ra::FEE_PAYER], &mut tail[0], &ledger, exists)?;
    }
    // The approval job closes after the last CPI. Lamports moved outside a CPI are not
    // synchronized for accounts the CPI does not carry, and the runtime refuses that CPI as an
    // unbalanced instruction.
    let (head, tail) = accounts.split_at_mut(ra::JOB);
    consume_accepted(
        program_id,
        &mut tail[0],
        &mut head[ra::FEE_PAYER],
        &operator,
        MldsaJobKind::Ledger,
        &retain_digest(sha256, &ticket_key, &effect, &stmts_root),
        Some(view.cluster_genesis),
    )
    .map(|_| ())
}

/// `SPEND_POOL5_TICKET` (opcode `119`): a `2-in / 3-out` spend that releases one retained exit
/// ticket, either a private onward purchase (`pub_out = 0`) or a reserved withdrawal to the bound
/// recipient. Accounts: `SPEND_POOL5_PRIVATE`'s, then [`ta`].
///
/// The proof's binding is [`ticket_spend_binding`]. The ticket's operator must have an accepted
/// `Ledger` job, owned by the fee payer and bound to this cluster, over [`ticket_spend_digest`].
/// The ticket account closes to the fee payer.
#[inline(never)]
pub(crate) fn spend_ticket(
    program_id: &Address,
    accounts: &mut [AccountView],
    body: &[u8],
) -> ProgramResult {
    let base = accounts
        .len()
        .checked_sub(ta::EXTRA)
        .ok_or(ProgramError::NotEnoughAccountKeys)?;
    let spl = match base {
        acc::SPEND_SOL_LEN => false,
        acc::SPEND_SPL_LEN => true,
        _ => return Err(ProgramError::NotEnoughAccountKeys),
    };
    let invalid = || err(DreggError::InvalidInstruction);
    let (body, prefix) =
        split_spend_body(body, SpendPool5PrivateArgs::BODY_LEN).ok_or_else(invalid)?;
    let args = SpendPool5PrivateArgs::decode(body).ok_or_else(invalid)?;
    let meta: Pool5Meta = load_pool5_meta(&accounts[acc::SPEND_POOL5], program_id, None)?;
    let view = pool_view(&accounts[acc::SPEND_POOL5], &args.pool_root, prefix)?;

    let ticket_acc = &accounts[base + ta::TICKET];
    let ticket_key = *ticket_acc.address().as_array();
    let ticket = if ticket_acc.owned_by(program_id) {
        Pool5Ticket::unpack(&ticket_acc.try_borrow()?).filter(|t| {
            t.pool_id == meta.pool_id
                && verify_pda(ticket_acc.address(), &[SEED_POOL5_TICKET, &meta.pool_id, &t.channel], program_id)
                    .is_ok_and(|bump| bump == t.bump)
        })
    } else {
        None
    };
    let (mut ledger, exists) =
        read_ledger(program_id, &accounts[base + ta::LEDGER], &meta.pool_id)?;
    // The ticket is held when its account is this pool's and the ledger counts it.
    let held = ticket.is_some() && exists && ledger.tickets > 0;
    ledger.tickets = ledger.tickets.saturating_sub(1);

    let vault = if args.pub_out == 0 {
        0
    } else {
        let v = &accounts[acc::SPEND_VAULT];
        if !v.owned_by(program_id) {
            0
        } else {
            Pool5AssetVault::unpack(&v.try_borrow()?)
                .filter(|v| v.pool_id == meta.pool_id && v.asset_mint == args.pub_asset)
                .map_or(0, |v| v.liability)
        }
    };
    admit(&Facts {
        kind: Kind::Spend,
        scope: true,
        root: view.root_known,
        nonzero: args.nf0 != [0; 32] && args.nf1 != [0; 32],
        distinct: args.nf0 != args.nf1,
        unspent: unspent(&accounts[acc::SPEND_NF0]) && unspent(&accounts[acc::SPEND_NF1]),
        cms: !args.cm_out.contains(&[0; 32]),
        same: true,
        positive: true,
        held,
        leaves: view.leaves,
        cap: reserved_capacity(&view, ledger.tickets),
        n: args.cm_out.len() as u64,
        bal: vault,
        amount: args.pub_out.into(),
    })?;
    let ticket = ticket.ok_or_else(ticket_err)?;

    let recipient_tok = if spl {
        *accounts[acc::SPEND_RECIPIENT_TOK].address().as_array()
    } else {
        [0; 32]
    };
    let binding = ticket_spend_binding(
        sha256,
        program_id.as_array(),
        &meta.pool_id,
        accounts[acc::SPEND_RECIPIENT].address().as_array(),
        &recipient_tok,
        args.decimals,
        &args.memo_hash,
        &ticket_key,
    );
    let stmts_root = args.to_public(meta.pool_scope, binding).statements_root();
    consume_pool5_receipt(
        &accounts[acc::SPEND_FEE_PAYER],
        &accounts[acc::SPEND_ZK_STAGE],
        &accounts[acc::SPEND_ZK_VERIFIER],
        &meta.verifier_program,
        &meta.spend_vk_digest,
        &stmts_root,
        meta.min_security_tier,
    )?;
    let id = load_node_id(&accounts[base + ta::NODE_ID], program_id)?;
    if id.operator != ticket.operator {
        return Err(err(DreggError::Unauthorized));
    }
    apply_spend(program_id, &mut accounts[..base], spl, &meta, &args)?;
    // The approval job and the ticket close after apply_spend's CPIs (see retain_payword).
    {
        let (head, tail) = accounts.split_at_mut(base + ta::JOB);
        consume_accepted(
            program_id,
            &mut tail[0],
            &mut head[acc::SPEND_FEE_PAYER],
            &ticket.operator,
            MldsaJobKind::Ledger,
            &ticket_spend_digest(sha256, &ticket_key, &ticket.effect, &stmts_root),
            Some(view.cluster_genesis),
        )?;
    }
    {
        let (head, tail) = accounts.split_at_mut(base + ta::TICKET);
        close_pda_account(&mut tail[0], &mut head[acc::SPEND_FEE_PAYER])?;
    }
    let (head, tail) = accounts.split_at_mut(base + ta::LEDGER);
    write_ledger(program_id, &head[acc::SPEND_FEE_PAYER], &mut tail[0], &ledger, true)
}
