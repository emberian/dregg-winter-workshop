// SPDX-License-Identifier: AGPL-3.0-or-later
//! Client & Solver SDK for `DRGPOOL5` multi-asset shielded notes, rolling partial-fill atomic
//! flash-settled `CoReceipt`s (`FLASH_BEGIN_CORECEIPT_FILL` / `FLASH_SETTLE_CORECEIPT_FILL`),
//! instant private owner cancel / post-expiry reclaim (`CANCEL_OR_RECLAIM_CORECEIPT`),
//! `PQMMRA02` multi-ZKP `DRGLINK/BUS/v1` bus-port linking, and gasless `Pool5JoinSplit`
//! relayer execution (`EXECUTE_POOL5_JOINSPLIT`).

use dreggference_wire::anon_pool::SEED_POOL_NULLIFIER;
use dreggference_wire::coreceipt_flash::{
    CancelOrReclaimCoReceiptArgs, DepositPool5NoteArgs, FlashBeginCoReceiptFillArgs,
    FlashSettleCoReceiptFillArgs, InitPool5Args, LinkedMmrLinkArgs,
    SettleOrRefundPool5PayWordArgs, SpendPool5PrivateArgs, MAX_MMR_SIBLINGS, SEED_CORECEIPT_FLASH,
};
use dreggference_wire::pool5::{SEED_POOL5, SEED_POOL5_TOKEN_VAULT, SEED_POOL5_VAULT};
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::{config_pda, instructions_sysvar_address};

/// Canonical `dsig-solana-sbf` `StatementMmrAccumulator` PDA seed (`"pq-zk-mmr"`).
pub const ZK_MMR_SEED: &[u8] = b"pq-zk-mmr";

/// PDA of a `DRGPOOL5` multi-asset 4-ary pool account: `[SEED_POOL5, pool_id]`.
pub fn pool5_pda(program_id: &Address, pool_id: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5, pool_id], program_id)
}

/// The pool's ledger account `[drgpool5_ledger, pool_id]`, read-only. Every instruction that appends
/// to the pool carries it as its last account, and the program admits the append with the room
/// its outstanding retained exit tickets leave ([`crate::pool5_ledger`]).
pub fn pool5_ledger_meta(program_id: &Address, pool_id: &[u8; 32]) -> AccountMeta {
    AccountMeta::new_readonly(crate::pool5_ledger::pool5_ledger_pda(program_id, pool_id), false)
}

/// PDA of a per-asset `DRGPOOL5` vault (`DRGPVLT5`): `[SEED_POOL5_VAULT, pool_id, asset_mint]`.
pub fn pool5_asset_vault_pda(
    program_id: &Address,
    pool_id: &[u8; 32],
    asset_mint: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5_VAULT, pool_id, asset_mint], program_id)
}

/// PDA of an SPL / Token-2022 token vault owned by [`pool5_asset_vault_pda`]:
/// `[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint]`.
pub fn pool5_token_vault_pda(
    program_id: &Address,
    pool_id: &[u8; 32],
    asset_mint: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL5_TOKEN_VAULT, pool_id, asset_mint], program_id)
}

/// PDA of a spent `DRGPOOL5` nullifier (`DRGPNUL1`): `[SEED_POOL_NULLIFIER, pool_id, nullifier]`.
pub fn pool5_nullifier_pda(
    program_id: &Address,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_POOL_NULLIFIER, pool_id, nullifier], program_id)
}

/// PDA of an ephemeral `FlashFillLock` (`DRGFLSH1`, 0 permanent rent):
/// `[SEED_CORECEIPT_FLASH, pool_id, nullifier]`.
pub fn coreceipt_flash_lock_pda(
    program_id: &Address,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(&[SEED_CORECEIPT_FLASH, pool_id, nullifier], program_id)
}

/// Canonical `PQMMRA02` `StatementMmrAccumulator` PDA in `zk_verifier_program`:
/// `[b"pq-zk-mmr", authority, namespace, pinned_vk_digest]`.
pub fn zk_mmr_pda(
    zk_verifier_program: &Address,
    authority: &Address,
    namespace: &[u8; 32],
    pinned_vk_digest: &[u8; 32],
) -> (Address, u8) {
    Address::find_program_address(
        &[ZK_MMR_SEED, authority.as_ref(), namespace, pinned_vk_digest],
        zk_verifier_program,
    )
}

/// Build `INIT_POOL5` (opcode `96`).
pub fn ix_init_pool5(
    program_id: &Address,
    authority: &Address,
    args: &InitPool5Args,
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, &args.pool_id);
    Instruction {
        program_id: *program_id,
        accounts: vec![
            AccountMeta::new(*authority, true),
            AccountMeta::new_readonly(config_pda(program_id).0, false),
            AccountMeta::new(pool5, false),
            AccountMeta::new_readonly(system_program::ID, false),
        ],
        data: args.encode_bytes().to_vec(),
    }
}

/// Build `DEPOSIT_POOL5_NOTE` (opcode `97`) for native SOL or SPL/Token-2022.
pub fn ix_deposit_pool5_note(
    program_id: &Address,
    depositor: &Address,
    pool_id: &[u8; 32],
    args: &DepositPool5NoteArgs,
    spl: Option<(&Address, &Address)>, // (depositor_token_account, token_program)
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (vault, _) = pool5_asset_vault_pda(program_id, pool_id, &args.note.asset_id);
    let mut accounts = vec![
        AccountMeta::new(*depositor, true),
        AccountMeta::new(pool5, false),
        AccountMeta::new(vault, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((depositor_tok, token_prog)) = spl {
        let (vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, &args.note.asset_id);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(args.note.asset_id),
            false,
        ));
        accounts.push(AccountMeta::new(*depositor_tok, false));
        accounts.push(AccountMeta::new(vault_tok, false));
        accounts.push(AccountMeta::new_readonly(*token_prog, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    }
}

/// Build `SPEND_POOL5_PRIVATE` (opcode `98`) for `2-in / 3-out` multi-asset shielded spend.
#[allow(clippy::too_many_arguments)]
pub fn ix_spend_pool5_private(
    program_id: &Address,
    fee_payer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipient: &Address,
    args: &SpendPool5PrivateArgs,
    spl: Option<(&Address, &Address)>, // (recipient_token_account, token_program)
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (vault, _) = pool5_asset_vault_pda(program_id, pool_id, &args.pub_asset);
    let (nf0, _) = pool5_nullifier_pda(program_id, pool_id, &args.nf0);
    let (nf1, _) = pool5_nullifier_pda(program_id, pool_id, &args.nf1);
    let mut accounts = vec![
        AccountMeta::new(*fee_payer, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new(pool5, false),
        AccountMeta::new(vault, false),
        AccountMeta::new(nf0, false),
        AccountMeta::new(nf1, false),
        AccountMeta::new(*recipient, false),
        AccountMeta::new_readonly(*zk_verifier_program, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((recipient_tok, token_prog)) = spl {
        let (vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, &args.pub_asset);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(args.pub_asset),
            false,
        ));
        accounts.push(AccountMeta::new(vault_tok, false));
        accounts.push(AccountMeta::new(*recipient_tok, false));
        accounts.push(AccountMeta::new_readonly(*token_prog, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    }
}

/// Build `FLASH_BEGIN_CORECEIPT_FILL` (opcode `99`) with optional `PQMMRA02` linked theorem/oracle
/// account and SPL sell token accounts.
#[allow(clippy::too_many_arguments)]
pub fn ix_flash_begin_coreceipt_fill(
    program_id: &Address,
    solver: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    args: &FlashBeginCoReceiptFillArgs,
    linked_mmr_pda: Option<&Address>,
    sell_spl: Option<(&Address, &Address)>, // (solver_sell_tok, sell_token_prog)
) -> Option<Instruction> {
    if args.mmr_link.is_some() != linked_mmr_pda.is_some() {
        return None;
    }
    if (args.terms.sell_mint != NATIVE_SOL_MINT) != sell_spl.is_some() {
        return None;
    }
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (sell_vault, _) = pool5_asset_vault_pda(program_id, pool_id, &args.terms.sell_mint);
    let (nf_pda, _) = pool5_nullifier_pda(program_id, pool_id, &args.nullifier);
    let (lock_pda, _) = coreceipt_flash_lock_pda(program_id, pool_id, &args.nullifier);

    let mut accounts = vec![
        AccountMeta::new(*solver, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new_readonly(pool5, false),
        AccountMeta::new(sell_vault, false),
        AccountMeta::new(nf_pda, false),
        AccountMeta::new(lock_pda, false),
        AccountMeta::new_readonly(*zk_verifier_program, false),
        AccountMeta::new_readonly(instructions_sysvar_address(), false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some(mmr) = linked_mmr_pda {
        accounts.push(AccountMeta::new_readonly(*mmr, false));
    }
    if let Some((solver_sell_tok, sell_token_prog)) = sell_spl {
        let (sell_vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, &args.terms.sell_mint);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(args.terms.sell_mint),
            false,
        ));
        accounts.push(AccountMeta::new(sell_vault_tok, false));
        accounts.push(AccountMeta::new(*solver_sell_tok, false));
        accounts.push(AccountMeta::new_readonly(*sell_token_prog, false));
    }
    Some(Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_vec()?,
    })
}

/// Build `FLASH_SETTLE_CORECEIPT_FILL` (opcode `100`) completing the atomic flash-fill.
#[allow(clippy::too_many_arguments)]
pub fn ix_flash_settle_coreceipt_fill(
    program_id: &Address,
    solver: &Address,
    pool_id: &[u8; 32],
    nullifier: &[u8; 32],
    buy_mint: &[u8; 32],
    args: &FlashSettleCoReceiptFillArgs,
    buy_spl: Option<(&Address, &Address)>, // (solver_buy_tok, buy_token_prog)
) -> Option<Instruction> {
    if (*buy_mint != NATIVE_SOL_MINT) != buy_spl.is_some() {
        return None;
    }
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (buy_vault, _) = pool5_asset_vault_pda(program_id, pool_id, buy_mint);
    let (lock_pda, _) = coreceipt_flash_lock_pda(program_id, pool_id, nullifier);
    let mut accounts = vec![
        AccountMeta::new(*solver, true),
        AccountMeta::new(pool5, false),
        AccountMeta::new(buy_vault, false),
        AccountMeta::new(lock_pda, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((solver_buy_tok, buy_token_prog)) = buy_spl {
        let (buy_vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, buy_mint);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(*buy_mint),
            false,
        ));
        accounts.push(AccountMeta::new(*solver_buy_tok, false));
        accounts.push(AccountMeta::new(buy_vault_tok, false));
        accounts.push(AccountMeta::new_readonly(*buy_token_prog, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Some(Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    })
}

/// Build `CANCEL_OR_RECLAIM_CORECEIPT` (opcode `101`) for instant private owner cancel or
/// post-expiry owner reclaim.
#[allow(clippy::too_many_arguments)]
pub fn ix_cancel_or_reclaim_coreceipt(
    program_id: &Address,
    fee_payer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipient: &Address,
    args: &CancelOrReclaimCoReceiptArgs,
    spl: Option<(&Address, &Address)>, // (recipient_tok, token_prog)
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (vault, _) = pool5_asset_vault_pda(program_id, pool_id, &args.terms.sell_mint);
    let (nf_pda, _) = pool5_nullifier_pda(program_id, pool_id, &args.nullifier);
    let mut accounts = vec![
        AccountMeta::new(*fee_payer, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new(pool5, false),
        AccountMeta::new(vault, false),
        AccountMeta::new(nf_pda, false),
        AccountMeta::new(*recipient, false),
        AccountMeta::new_readonly(*zk_verifier_program, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((recipient_tok, token_prog)) = spl {
        let (vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, &args.terms.sell_mint);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(args.terms.sell_mint),
            false,
        ));
        accounts.push(AccountMeta::new(vault_tok, false));
        accounts.push(AccountMeta::new(*recipient_tok, false));
        accounts.push(AccountMeta::new_readonly(*token_prog, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    }
}

/// Build `SETTLE_OR_REFUND_POOL5_PAYWORD` (opcode `102`) for payee tick settlement (`settle_mode = 0`)
/// or post-expiry payer refund (`settle_mode = 1`, `now_slot >= expiry_slot`), binding
/// `(recipient, recipient_tok, memo_hash)` deterministically on-chain.
#[allow(clippy::too_many_arguments)]
pub fn ix_settle_or_refund_pool5_payword(
    program_id: &Address,
    fee_payer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipient: &Address,
    args: &SettleOrRefundPool5PayWordArgs,
    recipient_tok: Option<&Address>,
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (nf_pda, _) = pool5_nullifier_pda(program_id, pool_id, &args.nullifier);
    let mut accounts = vec![
        AccountMeta::new(*fee_payer, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new(pool5, false),
        AccountMeta::new(nf_pda, false),
        AccountMeta::new(*recipient, false),
        AccountMeta::new_readonly(*zk_verifier_program, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some(tok) = recipient_tok {
        accounts.push(AccountMeta::new_readonly(*tok, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    }
}

/// SPL token accounts of an `EXECUTE_POOL5_JOINSPLIT` public flow.
#[derive(Clone, Copy, Debug)]
pub struct JoinSplitSplAccounts<'a> {
    /// Token account owned by the proof-bound recipient.
    pub recipient_tok: &'a Address,
    /// Token account owned by the relayer (receives `relayer_fee`).
    pub relayer_tok: &'a Address,
    pub token_program: &'a Address,
}

/// Build `EXECUTE_POOL5_JOINSPLIT` (opcode `103`): gasless `2-in / 2-out` `Pool5JoinSplit`.
///
/// `relayer` signs, pays gas and nullifier rent, and earns the in-circuit `relayer_fee`; the proof
/// binds `relayer` and `recipient`, so neither can be substituted. Pass `spl` when the public flow
/// (`public_withdraw_amount + relayer_fee > 0`) is in an SPL / Token-2022 asset.
#[allow(clippy::too_many_arguments)]
pub fn ix_execute_pool5_joinsplit(
    program_id: &Address,
    relayer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipient: &Address,
    args: &ExecutePool5JoinSplitArgs,
    spl: Option<JoinSplitSplAccounts<'_>>,
) -> Instruction {
    let (pool5, _) = pool5_pda(program_id, pool_id);
    let (vault, _) = pool5_asset_vault_pda(program_id, pool_id, &args.pub_asset);
    let (nf0, _) = pool5_nullifier_pda(program_id, pool_id, &args.nf0);
    let (nf1, _) = pool5_nullifier_pda(program_id, pool_id, &args.nf1);
    let mut accounts = vec![
        AccountMeta::new(*relayer, true),
        AccountMeta::new(*zk_stage, false),
        AccountMeta::new(pool5, false),
        AccountMeta::new(vault, false),
        AccountMeta::new(nf0, false),
        AccountMeta::new(nf1, false),
        AccountMeta::new(*recipient, false),
        AccountMeta::new_readonly(*zk_verifier_program, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some(s) = spl {
        let (vault_tok, _) = pool5_token_vault_pda(program_id, pool_id, &args.pub_asset);
        accounts.push(AccountMeta::new_readonly(
            Address::new_from_array(args.pub_asset),
            false,
        ));
        accounts.push(AccountMeta::new(vault_tok, false));
        accounts.push(AccountMeta::new(*s.recipient_tok, false));
        accounts.push(AccountMeta::new(*s.relayer_tok, false));
        accounts.push(AccountMeta::new_readonly(*s.token_program, false));
    }
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Instruction {
        program_id: *program_id,
        accounts,
        data: args.encode_bytes().to_vec(),
    }
}

/// Two ordered public payouts share a mint, vault, fee destination and token program.
#[derive(Clone, Copy, Debug)]
pub struct JoinSplitPairSplAccounts<'a> {
    pub recipient_toks: [&'a Address; 2],
    pub relayer_tok: &'a Address,
    pub token_program: &'a Address,
}

/// Settle exactly two statements in the same order used for
/// [`crate::pool_tab::zk_batch_packets_v1`]. A failed leg rolls back the
/// entire transaction, including stage consumption and all four nullifiers.
pub fn ix_execute_pool5_joinsplit_pair(
    program_id: &Address,
    relayer: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    recipients: [&Address; 2],
    args: [&ExecutePool5JoinSplitArgs; 2],
    spl: Option<JoinSplitPairSplAccounts<'_>>,
) -> Option<Instruction> {
    let [a, b] = args;
    let nullifiers = [a.nf0, a.nf1, b.nf0, b.nf1];
    if a.pub_asset != b.pub_asset
        || a.pool_root != b.pool_root
        || a.decimals != b.decimals
        || nullifiers
            .iter()
            .enumerate()
            .any(|(i, nf)| nullifiers[..i].contains(nf))
        || (a.pub_asset == NATIVE_SOL_MINT) != spl.is_none()
    {
        return None;
    }
    a.public_outflow()?.checked_add(b.public_outflow()?)?;
    let mut ix = ix_execute_pool5_joinsplit(
        program_id,
        relayer,
        zk_verifier_program,
        zk_stage,
        pool_id,
        recipients[0],
        a,
        spl.map(|s| JoinSplitSplAccounts {
            recipient_tok: s.recipient_toks[0],
            relayer_tok: s.relayer_tok,
            token_program: s.token_program,
        }),
    );
    ix.data.extend_from_slice(&b.encode_bytes()[1..]);
    // The pair's accounts go before the ledger account, which stays last.
    let ledger = ix.accounts.pop()?;
    for nf in [&b.nf0, &b.nf1] {
        ix.accounts.push(AccountMeta::new(
            pool5_nullifier_pda(program_id, pool_id, nf).0,
            false,
        ));
    }
    ix.accounts.push(AccountMeta::new(*recipients[1], false));
    if let Some(s) = spl {
        ix.accounts
            .push(AccountMeta::new(*s.recipient_toks[1], false));
    }
    ix.accounts.push(ledger);
    Some(ix)
}

/// Consume two independent, privately negotiated, zero-outflow proofs
/// atomically. Both stages belong to the signing writer. Each wallet
/// must check its expected incoming commitment before releasing its leg.
pub fn ix_execute_pool5_rfq(
    program_id: &Address,
    writer: &Address,
    verifier: &Address,
    stages: [Address; 2],
    pool_id: &[u8; 32],
    expiry: u64,
    legs: &[ExecutePool5JoinSplitArgs; 2],
) -> Option<Instruction> {
    use dreggference_wire::{coreceipt_flash::ix, pool5_joinsplit::rfq};
    let [a, b] = legs;
    rfq::capsule(a)?;
    rfq::capsule(b)?;
    if expiry == 0 || a.cm_out0 == b.cm_out0 || stages[0] == stages[1] || a.nf0 == b.nf0 || a.nf0 == b.nf1
        || a.nf1 == b.nf0 || a.nf1 == b.nf1
    {
        return None;
    }
    let mut data = Vec::with_capacity(9 + 2 * ExecutePool5JoinSplitArgs::BODY_LEN);
    data.push(ix::EXECUTE_POOL5_RFQ);
    data.extend_from_slice(&expiry.to_le_bytes());
    data.extend_from_slice(&a.encode_bytes()[1..]);
    data.extend_from_slice(&b.encode_bytes()[1..]);
    let mut accounts = vec![
        AccountMeta::new(*writer, true),
        AccountMeta::new(stages[0], false),
        AccountMeta::new(stages[1], false),
        AccountMeta::new(pool5_pda(program_id, pool_id).0, false),
    ];
    for nf in [&a.nf0, &a.nf1, &b.nf0, &b.nf1] {
        accounts.push(AccountMeta::new(pool5_nullifier_pda(program_id, pool_id, nf).0, false));
    }
    accounts.push(AccountMeta::new_readonly(*verifier, false));
    accounts.push(AccountMeta::new_readonly(system_program::ID, false));
    accounts.push(pool5_ledger_meta(program_id, pool_id));
    Some(Instruction { program_id: *program_id, accounts, data })
}

/// Build standalone `dsig-solana-sbf` `OP_VERIFY_MMR_INCLUSION` instruction bound to
/// `bus_port_commit` (`C_bus`).
pub fn ix_verify_mmr_bus_link(
    zk_verifier_program: &Address,
    mmr_pda: &Address,
    link: &LinkedMmrLinkArgs,
    bus_port_commit: &[u8; 32],
) -> Option<Instruction> {
    let mut buf = [0u8; 1 + 76 + MAX_MMR_SIBLINGS * 32];
    let len = link.encode_mmr_verify_ix(bus_port_commit, &mut buf)?;
    Some(Instruction {
        program_id: *zk_verifier_program,
        accounts: vec![AccountMeta::new_readonly(*mmr_pda, false)],
        data: buf[..len].to_vec(),
    })
}

/// Assemble an atomic rolling partial-fill Solana v1 transaction instruction sequence:
/// `[FLASH_BEGIN_CORECEIPT_FILL, ...solver_swap_ixs..., FLASH_SETTLE_CORECEIPT_FILL]`.
#[allow(clippy::too_many_arguments)]
pub fn build_atomic_flash_fill_instructions(
    program_id: &Address,
    solver: &Address,
    zk_verifier_program: &Address,
    zk_stage: &Address,
    pool_id: &[u8; 32],
    begin_args: &FlashBeginCoReceiptFillArgs,
    linked_mmr_pda: Option<&Address>,
    sell_spl: Option<(&Address, &Address)>,
    solver_swap_ixs: Vec<Instruction>,
    settle_args: &FlashSettleCoReceiptFillArgs,
    buy_spl: Option<(&Address, &Address)>,
) -> Option<Vec<Instruction>> {
    let begin = ix_flash_begin_coreceipt_fill(
        program_id,
        solver,
        zk_verifier_program,
        zk_stage,
        pool_id,
        begin_args,
        linked_mmr_pda,
        sell_spl,
    )?;
    let settle = ix_flash_settle_coreceipt_fill(
        program_id,
        solver,
        pool_id,
        &begin_args.nullifier,
        &begin_args.terms.buy_mint,
        settle_args,
        buy_spl,
    )?;
    let mut ixs = Vec::with_capacity(2 + solver_swap_ixs.len());
    ixs.push(begin);
    ixs.extend(solver_swap_ixs);
    ixs.push(settle);
    Some(ixs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
    use dreggference_wire::coreceipt_flash::{
        bus_port_commitment, coreceipt_fill_bus_words_80b, ShieldedCoReceiptTerms,
        SCHEMA_CORECEIPT_FILL_V1,
    };

    #[test]
    fn atomic_flash_fill_bundle_fits_4096b_solana_v1_tx_budget() {
        let prog = Address::new_from_array([0x11; 32]);
        let verifier = Address::new_from_array([0x22; 32]);
        let solver = Address::new_from_array([0x33; 32]);
        let stage = Address::new_from_array([0x44; 32]);
        let mmr = zk_mmr_pda(&verifier, &solver, &[0x55; 32], &[0x66; 32]).0;
        let pool_id = [0x77; 32];
        let buy_mint = [0x88; 32];
        let solver_buy_tok = Address::new_from_array([0x99; 32]);
        let tok_prog = crate::token_2022_program_address();

        let terms = ShieldedCoReceiptTerms {
            sell_mint: NATIVE_SOL_MINT,
            buy_mint,
            total_sell: 1_000_000,
            start_min_buy: 2_000_000,
            end_min_buy: 1_900_000,
            auction_start_slot: 10,
            auction_end_slot: 50,
            expiry_slot: 100,
            min_lot: 100_000,
            receive_precommit: [0xA1; 32],
            owner_root: [0xA2; 32],
            predicate_vk_digest: [0x66; 32],
            linked_context_digest: [0xA3; 32],
            nonce: [0xA4; 32],
        };
        let fill_secret = [0xD1; 32];
        let bus_payload = coreceipt_fill_bus_words_80b(&NATIVE_SOL_MINT, &buy_mint, 500_000, 1_000_000);
        let c_bus = bus_port_commitment(SCHEMA_CORECEIPT_FILL_V1, &bus_payload, &[0xBB; 32]).unwrap();
        let buy_proceeds_cm = terms.buy_proceeds_note(1_005_000, &fill_secret, &[0xC2; 32]).commitment();
        let remainder_cm = terms.remainder_note(&fill_secret, 500_000, &[0xC2; 32]).commitment();
        let begin_args = FlashBeginCoReceiptFillArgs {
            pool_root: [0xC1; 32],
            nullifier: [0xC2; 32],
            terms,
            rem_sell_before: 1_000_000,
            sold_amount: 500_000,
            buy_delivered: 1_005_000,
            buy_proceeds_cm,
            remainder_cm,
            bus_port_commit: c_bus,
            sell_decimals: 0,
            mmr_link: Some(LinkedMmrLinkArgs {
                leaf_index: 4,
                vk_digest: [0x66; 32],
                linked_context_digest: [0xA3; 32],
                batch_count: 1,
                security_tier: ZK_RECEIPT_TIER,
                num_siblings: 0, // < 1,000 CU recent_ring fast path
                siblings: [[0u8; 32]; MAX_MMR_SIBLINGS],
            }),
        };
        let settle_args = FlashSettleCoReceiptFillArgs {
            buy_delivered: 1_005_000,
            buy_decimals: 6,
        };
        let ixs = build_atomic_flash_fill_instructions(
            &prog,
            &solver,
            &verifier,
            &stage,
            &pool_id,
            &begin_args,
            Some(&mmr),
            None,
            vec![],
            &settle_args,
            Some((&solver_buy_tok, &tok_prog)),
        )
        .unwrap();
        assert_eq!(ixs.len(), 2);
        let raw_ix_bytes: usize = ixs.iter().map(|ix| ix.data.len()).sum();
        assert!(
            raw_ix_bytes < 700,
            "flash begin+settle ix data ({raw_ix_bytes} B) leaves > 3.3 KiB of a 4,096 B v1 tx for DEX swap CPIs!"
        );
        let v1_msg = solana_message::v1::Message::try_compile_with_config(
            &solver,
            &ixs,
            solana_message::Hash::default(),
            solana_message::v1::TransactionConfig::empty()
                .with_compute_unit_limit(1_400_000)
                .with_loaded_accounts_data_size_limit(64 * 1024 * 1024),
        )
        .expect("flash fill bundle compiles as Solana SIMD-0385 v1 message");
        let serialized_tx_bytes = 64 + solana_message::VersionedMessage::V1(v1_msg).serialize().len();
        assert!(
            serialized_tx_bytes <= solana_message::v1::MAX_TRANSACTION_SIZE,
            "serialized v1 tx ({serialized_tx_bytes} B) exceeds 4,096 B v1 ceiling"
        );
        assert!(
            solana_message::v1::MAX_TRANSACTION_SIZE - serialized_tx_bytes >= 2_800,
            "expected >= 2.8 KiB headroom for DEX swap CPIs, got {} B",
            solana_message::v1::MAX_TRANSACTION_SIZE - serialized_tx_bytes
        );
    }

    #[test]
    fn settle_or_refund_pool5_payword_ix_roundtrip_and_binding() {
        use dreggference_wire::coreceipt_flash::{accounts as acc, OP_SETTLE_OR_REFUND_POOL5_PAYWORD};
        use dreggference_wire::pool5_payword::{
            pool5_payword_binding, PAYWORD_SETTLE_MODE_REFUND, PAYWORD_SETTLE_MODE_TICKS,
        };

        let prog = Address::new_from_array([0x11; 32]);
        let relayer = Address::new_from_array([0x22; 32]);
        let verifier = Address::new_from_array([0x33; 32]);
        let stage = Address::new_from_array([0x44; 32]);
        let recipient = Address::new_from_array([0x55; 32]);
        let recipient_tok = Address::new_from_array([0x66; 32]);
        let pool_id = [0x77; 32];
        let scope = [0x88; 32];

        let args = SettleOrRefundPool5PayWordArgs {
            pool_root: [0xA1; 32],
            nullifier: [0xA2; 32],
            payee_proceeds_cm: [0xA3; 32],
            payer_refund_cm: [0xA4; 32],
            expiry_slot: 1_000,
            settle_mode: PAYWORD_SETTLE_MODE_TICKS,
            memo_hash: [0xA5; 32],
        };
        let ix_sol = ix_settle_or_refund_pool5_payword(
            &prog,
            &relayer,
            &verifier,
            &stage,
            &pool_id,
            &recipient,
            &args,
            None,
        );
        assert_eq!(ix_sol.data[0], OP_SETTLE_OR_REFUND_POOL5_PAYWORD);
        assert_eq!(ix_sol.accounts.len(), acc::PAYWORD_SOL_LEN);
        assert_eq!(
            SettleOrRefundPool5PayWordArgs::decode(&ix_sol.data[1..]).unwrap(),
            args
        );

        let ix_spl = ix_settle_or_refund_pool5_payword(
            &prog,
            &relayer,
            &verifier,
            &stage,
            &pool_id,
            &recipient,
            &args,
            Some(&recipient_tok),
        );
        assert_eq!(ix_spl.accounts.len(), acc::PAYWORD_SPL_LEN);
        assert_eq!(ix_spl.accounts[acc::PAYWORD_RECIPIENT_TOK].pubkey, recipient_tok);

        // Recipient / token-account substitution changes deterministic binding & statements_root:
        let b_honest = pool5_payword_binding(
            prog.as_array(),
            &pool_id,
            &scope,
            args.expiry_slot,
            args.settle_mode,
            recipient.as_array(),
            recipient_tok.as_array(),
            &args.memo_hash,
        );
        let b_hijack = pool5_payword_binding(
            prog.as_array(),
            &pool_id,
            &scope,
            args.expiry_slot,
            args.settle_mode,
            relayer.as_array(),
            recipient_tok.as_array(),
            &args.memo_hash,
        );
        assert_ne!(b_honest, b_hijack);
        assert_ne!(
            args.to_public(scope, b_honest).statements_root(),
            args.to_public(scope, b_hijack).statements_root()
        );

        // Refund slot gate enforced before expiry:
        let refund_args = SettleOrRefundPool5PayWordArgs {
            payee_proceeds_cm: [0u8; 32],
            settle_mode: PAYWORD_SETTLE_MODE_REFUND,
            ..args
        };
        let refund_pub = refund_args.to_public(scope, b_honest);
        assert!(refund_pub.check_onchain_invariants(999).is_err());
        assert!(refund_pub.check_onchain_invariants(1_000).is_ok());
    }
}
