// SPDX-License-Identifier: AGPL-3.0-or-later
//! Client & Solver SDK for `DRGPOOL5` multi-asset shielded notes, cancel and
//! reclaim of `CoReceipt` orders (`CANCEL_OR_RECLAIM_CORECEIPT`),
//! `PQMMRA02` multi-ZKP `DRGLINK/BUS/v1` bus-port linking, and gasless `Pool5JoinSplit`
//! relayer execution (`EXECUTE_POOL5_JOINSPLIT`).

use dreggference_wire::anon_pool::SEED_POOL_NULLIFIER;
use dreggference_wire::coreceipt_flash::{
    CancelOrReclaimCoReceiptArgs, DepositPool5NoteArgs, InitPool5Args, LinkedMmrLinkArgs,
    SettleOrRefundPool5PayWordArgs, SpendPool5PrivateArgs, MAX_MMR_SIBLINGS,
};
use dreggference_wire::pool5::{SEED_POOL5, SEED_POOL5_TOKEN_VAULT, SEED_POOL5_VAULT};
use dreggference_wire::pool5_joinsplit::ExecutePool5JoinSplitArgs;
use dreggference_wire::protocol::NATIVE_SOL_MINT;
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::config_pda;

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

#[cfg(test)]
mod tests {
    use super::*;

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
        // Every append also carries the pool's ledger, last.
        let ledger = pool5_ledger_meta(&prog, &pool_id);
        assert_eq!(ix_sol.accounts.len(), acc::PAYWORD_SOL_LEN + 1);
        assert_eq!(ix_sol.accounts.last(), Some(&ledger));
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
        assert_eq!(ix_spl.accounts.len(), acc::PAYWORD_SPL_LEN + 1);
        assert_eq!(ix_spl.accounts.last(), Some(&ledger));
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
