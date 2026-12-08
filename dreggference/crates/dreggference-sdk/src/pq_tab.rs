// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Instruction builders for `DRGTAB01` post-quantum `Tab` escrows (`OPEN_PQ_TAB`,
//! `CLAIM_PQ_TAB_TICKS`, `INITIATE_TAB_EXPIRY`, `FINALIZE_TAB_EXPIRY`) in SOL lamports,
//! Token-2022 `$DREGG`, or any SPL mint.

use dreggference_wire::receipt::sha256;
use dreggference_wire::tab_escrow::{
    ix, tab_chain_id, ClaimPqTabArgs, OpenPqTabArgs, TabEscrow, MAX_CLAIM_STEP_TICKS, SEED_PQ_TAB,
    SEED_PQ_TAB_VAULT,
};
use dreggference_wire::tab_voucher::{keccak256_single_block, payword_input, TabTickVoucher};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_system_interface::program as system_program;

use crate::ed448_slash::node_id_pda;
use crate::{config_pda, model_pda, operator_bond_pda, operator_vault_pda, registry_pda};

/// The mint an SPL / Token-2022 escrow is funded in, and the token program that owns it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabToken {
    pub mint: Address,
    pub token_program: Address,
}

/// Where a claim pays. For a SOL escrow these are the wallets of the committed worker, the
/// protocol treasury, and the model creator. For a token escrow they are those parties' token
/// accounts, except that `worker` is the operator's bond vault ([`operator_vault_pda`]) when the
/// escrow pays `$DREGG` to an operator with auto-compounding enabled.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabPayees {
    pub worker: Address,
    pub treasury: Address,
    pub royalty: Address,
}

/// `[SEED_PQ_TAB, payer, nonce]`; the address is also the `PayWord` `tab_id`.
pub fn pq_tab_pda(program: &Address, payer: &Address, nonce: &[u8; 32]) -> (Address, u8) {
    Address::find_program_address(&[SEED_PQ_TAB, payer.as_ref(), nonce], program)
}

/// `[SEED_PQ_TAB_VAULT, tab]`: the escrow-owned token vault of an SPL / Token-2022 escrow.
pub fn pq_tab_vault_pda(program: &Address, tab: &Address) -> (Address, u8) {
    Address::find_program_address(&[SEED_PQ_TAB_VAULT, tab.as_ref()], program)
}

/// The mint and token program of a token escrow account, `None` for a SOL escrow. The token
/// program is not stored on chain: pass the owner of the mint account.
pub fn tab_token(escrow: &TabEscrow, mint_owner: &Address) -> Option<TabToken> {
    (!escrow.is_native_sol()).then(|| TabToken {
        mint: Address::new_from_array(escrow.payment_mint),
        token_program: *mint_owner,
    })
}

/// The `PayWord` `chain_id` the program derives at open; the payer needs it before computing
/// `pay_root`, and the worker pins its `TabTickVerifier` to it. `tab` is the escrow's
/// `payword_id`: its address, or [`dreggference_wire::tab_escrow::pool_payword_id`] for an escrow
/// funded from an anonymous pool.
pub fn pq_tab_chain_id(
    tab: &Address,
    allowance_id: &[u8; 32],
    payer_pq_root: &[u8; 32],
    worker: &Address,
    worker_ed448_id: &[u8; 32],
) -> [u8; 32] {
    tab_chain_id(
        sha256,
        tab.as_array(),
        allowance_id,
        payer_pq_root,
        worker.as_array(),
        worker_ed448_id,
    )
}

/// `OPEN_PQ_TAB`: the payer funds `max_ticks * unit_price` atomic units into the escrow. `token`
/// is `(mint and token program, payer's token account)` for a Token-2022 `$DREGG` / SPL escrow and
/// `None` for SOL lamports.
pub fn ix_open_pq_tab(
    program: &Address,
    payer: &Address,
    worker: &Address,
    args: &OpenPqTabArgs,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let tab = pq_tab_pda(program, payer, &args.nonce).0;
    let mut data = Vec::with_capacity(1 + OpenPqTabArgs::LEN);
    data.push(ix::OPEN_PQ_TAB);
    data.extend_from_slice(&args.encode());
    let mut accounts = vec![
        AccountMeta::new(*payer, true),
        AccountMeta::new(tab, false),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new_readonly(model_pda(program, args.model_id).0, false),
        AccountMeta::new_readonly(operator_bond_pda(program, worker).0, false),
        AccountMeta::new_readonly(node_id_pda(program, worker).0, false),
        AccountMeta::new_readonly(system_program::ID, false),
    ];
    if let Some((token, payer_token)) = token {
        accounts.extend([
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new(payer_token, false),
            AccountMeta::new(pq_tab_vault_pda(program, &tab).0, false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    Instruction {
        program_id: *program,
        accounts,
        data,
    }
}

/// `CLAIM_PQ_TAB_TICKS` for one checkpoint `(tick, preimage)`; needs no signature from anyone.
/// `worker` is the escrow's committed worker (its `OperatorBond` owner), `model_id` the escrow's
/// model, and `token` is `Some` exactly for a token escrow.
pub fn ix_claim_pq_tab_ticks(
    program: &Address,
    tab: &Address,
    worker: &Address,
    model_id: u64,
    payees: &TabPayees,
    token: Option<TabToken>,
    args: &ClaimPqTabArgs,
) -> Instruction {
    let mut data = Vec::with_capacity(1 + ClaimPqTabArgs::LEN);
    data.push(ix::CLAIM_PQ_TAB_TICKS);
    data.extend_from_slice(&args.encode());
    let mut accounts = vec![
        AccountMeta::new(*tab, false),
        AccountMeta::new_readonly(config_pda(program).0, false),
        AccountMeta::new_readonly(model_pda(program, model_id).0, false),
        AccountMeta::new(payees.worker, false),
        AccountMeta::new(payees.treasury, false),
        AccountMeta::new(payees.royalty, false),
    ];
    if let Some(token) = token {
        accounts.extend([
            AccountMeta::new(operator_bond_pda(program, worker).0, false),
            AccountMeta::new(registry_pda(program).0, false),
            AccountMeta::new(pq_tab_vault_pda(program, tab).0, false),
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    Instruction {
        program_id: *program,
        accounts,
        data,
    }
}

/// The worker payee of a `$DREGG` escrow whose operator auto-compounds: its bond vault.
pub fn compounding_worker_payee(program: &Address, worker: &Address) -> Address {
    operator_vault_pda(program, worker).0
}

/// Split a worker's highest verified voucher into the checkpoint claims the program accepts
/// (each `<= MAX_CLAIM_STEP_TICKS` steps past the previous one), ascending from `settled_tick`.
/// Earlier checkpoint preimages are derived forward from the voucher preimage, so the worker
/// needs to hold only its highest tick.
pub fn pq_tab_claim_checkpoints(
    chain_id: &[u8; 32],
    settled_tick: u32,
    voucher: &TabTickVoucher,
) -> Vec<ClaimPqTabArgs> {
    if voucher.tick <= settled_tick {
        return Vec::new();
    }
    let mut ticks = Vec::new();
    let mut t = voucher.tick;
    loop {
        ticks.push(t);
        if t - settled_tick <= MAX_CLAIM_STEP_TICKS {
            break;
        }
        t -= MAX_CLAIM_STEP_TICKS;
    }
    let mut out = Vec::with_capacity(ticks.len());
    let mut cur = voucher.preimage;
    let mut at = voucher.tick;
    for &tick in &ticks {
        while at > tick {
            cur = keccak256_single_block(&payword_input(&voucher.tab_id, chain_id, &cur))
                .expect("104 B fits one block");
            at -= 1;
        }
        out.push(ClaimPqTabArgs { tick, preimage: cur });
    }
    out.reverse();
    out
}

/// `INITIATE_TAB_EXPIRY` (permissionless).
pub fn ix_initiate_tab_expiry(program: &Address, tab: &Address) -> Instruction {
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*tab, false)],
        data: vec![ix::INITIATE_TAB_EXPIRY],
    }
}

/// `FINALIZE_TAB_EXPIRY` (permissionless): refunds the committed payer and closes the escrow.
/// `token` is `(mint and token program, payer's token account)` for a token escrow.
pub fn ix_finalize_tab_expiry(
    program: &Address,
    tab: &Address,
    payer: &Address,
    token: Option<(TabToken, Address)>,
) -> Instruction {
    let mut accounts = vec![AccountMeta::new(*tab, false), AccountMeta::new(*payer, false)];
    if let Some((token, payer_token)) = token {
        accounts.extend([
            AccountMeta::new(pq_tab_vault_pda(program, tab).0, false),
            AccountMeta::new_readonly(token.mint, false),
            AccountMeta::new(payer_token, false),
            AccountMeta::new_readonly(token.token_program, false),
        ]);
    }
    Instruction {
        program_id: *program,
        accounts,
        data: vec![ix::FINALIZE_TAB_EXPIRY],
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::protocol::NATIVE_SOL_MINT;
    use dreggference_wire::tab_escrow::accounts as acc;
    use dreggference_wire::tab_voucher::CheckpointedTabPayer;

    #[test]
    fn checkpoints_replay_through_the_escrow_state_machine() {
        let program = Address::new_from_array([9; 32]);
        let payer = Address::new_from_array([1; 32]);
        let worker = Address::new_from_array([2; 32]);
        let mut args = OpenPqTabArgs {
            nonce: [4; 32],
            allowance_id: [5; 32],
            pay_root: [0; 32],
            max_ticks: 3 * MAX_CLAIM_STEP_TICKS,
            unit_price: 3,
            expiry_slot: 10_000,
            claim_grace_slots: 500,
            payer_pq_root: [6; 32],
            worker_ed448_id: [7; 32],
            model_id: 11,
            payment_decimals: 9,
        };
        let (tab, bump) = pq_tab_pda(&program, &payer, &args.nonce);
        let chain = pq_tab_chain_id(&tab, &args.allowance_id, &args.payer_pq_root, &worker, &args.worker_ed448_id);
        let (mut stream, root) =
            CheckpointedTabPayer::new(*tab.as_array(), args.allowance_id, chain, args.max_ticks, [8; 32]).unwrap();
        args.pay_root = root;
        let mut escrow = TabEscrow::opened(
            sha256,
            tab.as_array(),
            *payer.as_array(),
            *worker.as_array(),
            &args,
            NATIVE_SOL_MINT,
            bump,
            0,
        );
        assert_eq!(escrow.chain_id, chain);

        let top = stream.issue_tick(2 * MAX_CLAIM_STEP_TICKS + 7).unwrap();
        let voucher = TabTickVoucher {
            tab_id: top.tab_id,
            allowance_id: top.allowance_id,
            tick: top.tick,
            preimage: top.preimage,
        };
        let claims = pq_tab_claim_checkpoints(&chain, 0, &voucher);
        assert_eq!(claims.len(), 3);
        let host = |i: &[u8; 104]| keccak256_single_block(i).unwrap();
        let mut paid = 0u64;
        for c in &claims {
            paid += escrow.claim(c, host).unwrap();
        }
        assert_eq!(escrow.settled_tick, voucher.tick);
        assert_eq!(paid, u64::from(voucher.tick) * 3);
        assert!(pq_tab_claim_checkpoints(&chain, voucher.tick, &voucher).is_empty());

        // Builders emit exactly the account layouts the program indexes, in both forms.
        let ix = ix_open_pq_tab(&program, &payer, &worker, &args, None);
        assert_eq!(ix.accounts.len(), acc::OPEN_SOL_LEN);
        assert_eq!(ix.accounts[acc::OPEN_TAB].pubkey, tab);
        assert_eq!(ix.accounts[acc::OPEN_MODEL].pubkey, model_pda(&program, 11).0);
        assert_eq!(ix.accounts[acc::OPEN_SYSTEM].pubkey, system_program::ID);
        assert_eq!(ix.data.len(), 1 + OpenPqTabArgs::LEN);
        assert_eq!(tab_token(&escrow, &system_program::ID), None);

        let token = TabToken {
            mint: Address::new_from_array([0xD0; 32]),
            token_program: Address::new_from_array([0xD1; 32]),
        };
        let payer_token = Address::new_from_array([0xD2; 32]);
        let vault = pq_tab_vault_pda(&program, &tab).0;
        let ix = ix_open_pq_tab(&program, &payer, &worker, &args, Some((token, payer_token)));
        assert_eq!(ix.accounts.len(), acc::OPEN_SPL_LEN);
        assert_eq!(ix.accounts[acc::OPEN_MINT].pubkey, token.mint);
        assert_eq!(ix.accounts[acc::OPEN_PAYER_TOKEN].pubkey, payer_token);
        assert_eq!(ix.accounts[acc::OPEN_VAULT].pubkey, vault);
        assert_eq!(ix.accounts[acc::OPEN_TOKEN_PROGRAM].pubkey, token.token_program);

        let payees = TabPayees {
            worker: compounding_worker_payee(&program, &worker),
            treasury: Address::new_from_array([0xE1; 32]),
            royalty: Address::new_from_array([0xE2; 32]),
        };
        let ix = ix_claim_pq_tab_ticks(&program, &tab, &worker, 11, &payees, None, &claims[0]);
        assert_eq!(ix.accounts.len(), acc::CLAIM_SOL_LEN);
        assert_eq!(ix.accounts[acc::CLAIM_ROYALTY_PAY].pubkey, payees.royalty);
        let ix = ix_claim_pq_tab_ticks(&program, &tab, &worker, 11, &payees, Some(token), &claims[0]);
        assert_eq!(ix.accounts.len(), acc::CLAIM_SPL_LEN);
        assert_eq!(ix.accounts[acc::CLAIM_WORKER_PAY].pubkey, operator_vault_pda(&program, &worker).0);
        assert_eq!(ix.accounts[acc::CLAIM_WORKER_BOND].pubkey, operator_bond_pda(&program, &worker).0);
        assert_eq!(ix.accounts[acc::CLAIM_REGISTRY].pubkey, registry_pda(&program).0);
        assert_eq!(ix.accounts[acc::CLAIM_VAULT].pubkey, vault);
        assert_eq!(ix.accounts[acc::CLAIM_MINT].pubkey, token.mint);
        assert_eq!(ix.accounts[acc::CLAIM_TOKEN_PROGRAM].pubkey, token.token_program);

        assert_eq!(ix_finalize_tab_expiry(&program, &tab, &payer, None).accounts.len(), acc::FINALIZE_SOL_LEN);
        let ix = ix_finalize_tab_expiry(&program, &tab, &payer, Some((token, payer_token)));
        assert_eq!(ix.accounts.len(), acc::FINALIZE_SPL_LEN);
        assert_eq!(ix.accounts[acc::FINALIZE_VAULT].pubkey, vault);
        assert_eq!(ix.accounts[acc::FINALIZE_PAYER_TOKEN].pubkey, payer_token);
    }
}
