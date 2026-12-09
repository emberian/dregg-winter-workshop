// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pool spend binding across the two real programs (review 2026-12-08, section 3, "Pool spend
//! binding"): the compiled `qsag_solana_sbf.so` treasury's `SPEND_ATOMIC_1TX_POOL` and the compiled
//! `dreggference_program.so` pool's `DEPOSIT_ANON_POOL_LEAF` (mode `1`, `QsagAtomic1Tx`) each
//! require the other in the same transaction.

use dreggference_node::chain::ChainClient;
use dreggference_sdk::{
    anon_pool_vault_pda, ix_compute_unit_limit, ix_deposit_anon_pool_leaf_qsag_1tx, ix_init_anon_pool,
    ix_qsag_spend_atomic_1tx,
};
use dreggference_wire::anon_pool::{
    qsag_pool_spend_digest_1tx, InitAnonPoolArgs, PoolSpendGate, PoolVaultState, QSAG_PROFILE_EV80_1TX,
    QSAG_VAULT_PROFILE_OFFSET,
};
use dreggference_wire::pool_spend::POOL_QUAD_DEPTH;
use dreggference_wire::protocol::{DreggError, NATIVE_SOL_MINT};
use qsag_core::jorts_keccak::{JortsKeccakProfile, JortsKeccakShamirQuorum};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::cluster::Deployment;

/// `qsag-solana-sbf/src/wire.rs`: `INIT_PQ_TREASURY`, the vault PDA seed, and the custom error
/// a `SPEND_ATOMIC_1TX_POOL` without its exact trailing pool deposit fails with.
const QSAG_INIT_PQ_TREASURY: u8 = 0;
const QSAG_VAULT_SEED: &[u8] = b"pq-treasury";
const QSAG_ERR_POOL_DEPOSIT: u32 = 6;
/// The `32 B` spend domain follows the vault's magic and profile byte.
const QSAG_VAULT_DOMAIN: usize = QSAG_VAULT_PROFILE_OFFSET + 1;
const DENOMINATION: u64 = 2_000_000;

fn instruction_error(index: usize, code: u32) -> String {
    format!("InstructionError({index}, Custom({code}))")
}

/// Section 3 #7. Deleting the treasury's `require_matching_pool_deposit` makes the standalone and
/// wrong-program spends succeed; deleting the pool's `verify_qsag_spend_atomic_1tx_ix` makes the
/// unfunded deposit succeed. The paired transaction is the control: it moves exactly one
/// denomination and inserts one leaf.
#[test]
fn qsag_pool_spend_and_pool_deposit_land_only_together() {
    let d = Deployment::boot();
    let qsag = d.foreign_id;
    let mut quorum =
        JortsKeccakShamirQuorum::stage(JortsKeccakProfile::Ev80_1TX, [44; 32], 2, 3, 2).unwrap();
    let pk = quorum.public_key();
    let (pk_bytes, pk_seed, pk_root) = (pk.to_bytes(), pk.pk_seed.clone(), pk.pk_root.clone());

    let owner = Keypair::new();
    let genesis = [18u8; 32];
    let (qsag_vault, _) =
        Address::find_program_address(&[QSAG_VAULT_SEED, owner.pubkey().as_ref(), &genesis], &qsag);
    let pool_id = [0x3Au8; 32];
    let id_leaf = [0x4Bu8; 32];
    let pool_vault = anon_pool_vault_pda(&d.program_id, &pool_id).0;
    let domain: [u8; 32] = {
        let mut ledger = d.rpc.lock();
        let chain = &mut ledger.chain;
        chain.request_airdrop(&owner.pubkey(), 2_000_000_000).unwrap();
        let mut init = vec![QSAG_INIT_PQ_TREASURY];
        init.extend_from_slice(&genesis);
        init.push(QSAG_PROFILE_EV80_1TX);
        init.extend_from_slice(&pk_bytes);
        let init = Instruction {
            program_id: qsag,
            accounts: vec![
                AccountMeta::new(owner.pubkey(), true),
                AccountMeta::new(qsag_vault, false),
                AccountMeta::new_readonly(Address::default(), false),
            ],
            data: init,
        };
        chain.send_and_confirm(&[init], &owner, &[&owner]).unwrap();
        chain.request_airdrop(&qsag_vault, 100_000_000).unwrap();
        let pool = ix_init_anon_pool(
            &d.program_id,
            &d.authority.pubkey(),
            &InitAnonPoolArgs {
                pool_id,
                payment_mint: NATIVE_SOL_MINT,
                denomination: DENOMINATION,
                qsag_vault: qsag_vault.to_bytes(),
                qsag_program: qsag.to_bytes(),
                depth: POOL_QUAD_DEPTH as u8,
                gate: PoolSpendGate { verifier_program: [0xE7; 32], spend_vk_digest: [0x5C; 32] },
            },
        );
        chain.send_and_confirm(&[pool], &d.authority, &[&d.authority]).unwrap();
        let vault = chain.get_account_data(&qsag_vault).unwrap().unwrap();
        vault[QSAG_VAULT_DOMAIN..QSAG_VAULT_DOMAIN + 32].try_into().unwrap()
    };

    let digest = qsag_pool_spend_digest_1tx(
        &domain,
        qsag_vault.as_array(),
        QSAG_PROFILE_EV80_1TX,
        &pk_seed,
        &pk_root,
        &pool_id,
        &id_leaf,
        pool_vault.as_array(),
        DENOMINATION,
        0,
    )
    .unwrap();
    let (leaf, sig) = quorum.sign_quorum(&[0, 1], &[0, 1, 2], &digest).unwrap();
    assert_eq!(leaf, 0);
    let spend = ix_qsag_spend_atomic_1tx(
        &qsag,
        &qsag_vault,
        &pool_vault,
        QSAG_PROFILE_EV80_1TX,
        &pool_id,
        &id_leaf,
        DENOMINATION,
        &sig.to_bytes(),
    )
    .unwrap();
    let deposit = ix_deposit_anon_pool_leaf_qsag_1tx(&d.program_id, &pool_id, &qsag, &qsag_vault, id_leaf);
    // The same deposit addressed to another deployed program, which owns no pool vault.
    let mut to_court = deposit.clone();
    to_court.program_id = d.court_id;

    let mut ledger = d.rpc.lock();
    let chain = &mut ledger.chain;
    let balances = |chain: &dreggference_node::chain::LiteSvmChainClient| {
        (chain.get_lamports(&qsag_vault).unwrap(), chain.get_lamports(&pool_vault).unwrap())
    };
    let deposits = |chain: &dreggference_node::chain::LiteSvmChainClient| {
        let data = chain.get_account_data(&pool_vault).unwrap().unwrap();
        let v = PoolVaultState::load(&data[..]).unwrap();
        (v.total_deposits(), v.liability_lamports())
    };
    let before = balances(chain);
    let mut fails = |ixs: &[Instruction]| -> String {
        let mut tx = vec![ix_compute_unit_limit(1_400_000)];
        tx.extend_from_slice(ixs);
        match chain.send_and_confirm(&tx, &owner, &[&owner]) {
            Ok(_) => panic!("transaction {ixs:?} landed"),
            Err(e) => e.to_string(),
        }
    };

    // A standalone authentic spend (the mempool-copy attack) is refused by the treasury.
    let err = fails(&[spend.clone()]);
    assert!(err.contains(&instruction_error(1, QSAG_ERR_POOL_DEPOSIT)), "{err}");
    // So is the spend followed by the right deposit bytes for another program.
    let err = fails(&[spend.clone(), to_court]);
    assert!(err.contains(&instruction_error(1, QSAG_ERR_POOL_DEPOSIT)), "{err}");
    // A deposit claiming qsag funding with no spend before it is refused by the pool.
    let err = fails(&[deposit.clone()]);
    assert!(
        err.contains(&instruction_error(1, DreggError::AnonPoolInvalidFunding as u32)),
        "{err}"
    );
    assert_eq!(balances(chain), before, "a refused transaction moves nothing");

    // Paired in one transaction, both programs accept.
    chain
        .send_and_confirm(&[ix_compute_unit_limit(1_400_000), spend, deposit], &owner, &[&owner])
        .unwrap();
    let after = balances(chain);
    assert_eq!(after, (before.0 - DENOMINATION, before.1 + DENOMINATION));
    assert_eq!(deposits(chain), (1, DENOMINATION));
}
