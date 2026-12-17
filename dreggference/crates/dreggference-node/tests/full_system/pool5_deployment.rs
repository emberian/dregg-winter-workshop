// SPDX-License-Identifier: Apache-2.0 OR MIT
//! A depth-12 Pool5 deployment in an in-process VM running the compiled core program
//! (`DREGG_PROGRAM_SO`) and verifier (`DSIG_SOLANA_SBF_SO`), served over JSON-RPC by
//! [`super::rpc_bridge`]: the protocol config, one bonded operator whose `OperatorNodeIdentity`
//! pins the receipt key of its `Ed448` seed, both depth-12 verification keys frozen under the
//! verifier, and a pool pinned to their Solana digests.

use std::path::PathBuf;

use dregg_id::ed448::Ed448SigningKey;
use dreggference_node::chain::{ChainClient, LiteSvmChainClient};
use dreggference_node::operator_enrolment::{register_identity, EnrolmentReport};
use dreggference_node::receipt_pq::ReceiptPqKey;
use dreggference_sdk::coreceipt_flash::ix_init_pool5;
use dreggference_sdk::ed448_slash::register_node_id_args;
use dreggference_sdk::pool5_ledger::spend_sbf_key_digest;
use dreggference_sdk::pool_tab::payword::sbf_key_digest;
use dreggference_sdk::pool_tab::{build_zk_tx_v1, ix_zk_freeze_vk, zk_vk_frozen, zk_vk_packets_v1, zk_vk_pda};
use dreggference_sdk::{dregg_mint_address, ix_bond_operator, ix_init_config, token_2022_program_address};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{coreceipt_fill_d12_vk, InitPool5Args};
use dreggference_wire::pool5::{pool5_scope, pool5_spend_d12_vk, POOL5_QUAD_DEPTH};
use dreggference_wire::pool5_joinsplit::{pool5_joinsplit_sbf_vk, Pool5JoinSplitForm};
use dreggference_wire::pool5_payword::pool5_payword_d12_vk;
use dreggference_wire::protocol::{InitConfigArgs, ProtocolConfig, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS};
use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256};
use solana_address::Address;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

use super::rpc_bridge::{LiteSvmRpc, GENESIS};

pub const SOL: u64 = 1_000_000_000;

fn deploy_so(env: &str, fallback: &str) -> PathBuf {
    std::env::var_os(env)
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(fallback))
}

/// One `v1` transaction of `ixs` straight into the VM (setup no role performs).
pub fn send_v1(rpc: &LiteSvmRpc, payer: &Keypair, ixs: &[Instruction]) {
    let mut ledger = rpc.lock();
    ledger.chain.svm.expire_blockhash();
    let hash = ledger.chain.svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), &[payer], hash, Some(1_400_000)).unwrap();
    if let Err(e) = ledger.chain.svm.send_transaction(tx) {
        panic!("setup transaction failed: {:?}\n{}", e.err, e.meta.logs.join("\n"));
    }
}

fn upload_vk(rpc: &LiteSvmRpc, verifier: &Address, writer: &Keypair, salt: [u8; 32], payload: &[u8]) -> Address {
    let pda = zk_vk_pda(verifier, &writer.pubkey(), &salt);
    for ixs in zk_vk_packets_v1(verifier, &writer.pubkey(), &salt, payload).unwrap() {
        send_v1(rpc, writer, &ixs);
    }
    for _ in 0..32 {
        if zk_vk_frozen(&rpc.lock().chain.svm.get_account(&pda).unwrap().data) {
            return pda;
        }
        send_v1(rpc, writer, &[ix_zk_freeze_vk(verifier, &writer.pubkey(), &salt)]);
    }
    panic!("verification key did not freeze");
}

#[allow(dead_code)] // each test reads the parts it drives
pub struct Deployed {
    pub rpc: LiteSvmRpc,
    pub program: Address,
    pub verifier: Address,
    pub authority: Keypair,
    /// The bonded operator's Solana account, which its identity names.
    pub operator: Keypair,
    pub operator_key: ReceiptPqKey,
    pub pool_id: [u8; 32],
    pub scope: [u8; 32],
    pub payword_vk: Address,
    pub spend_vk: Address,
}

/// Deploy, bond and enrol the operator of `Ed448` seed `operator_seed`, then run `before`
/// on the VM (mints, token accounts, airdrops) before it is served.
pub fn deploy(
    operator_seed: [u8; 57],
    pool_id: [u8; 32],
    before: impl FnOnce(&mut LiteSvmChainClient, &Keypair),
) -> Deployed {
    let mut chain = LiteSvmChainClient::new();
    let program = Address::new_unique();
    let verifier = Address::new_unique();
    chain
        .load_program_from_file(program, &deploy_so("DREGG_PROGRAM_SO", "../../target/deploy/dreggference_program.so"))
        .unwrap();
    chain
        .load_program_from_file(
            verifier,
            &deploy_so("DSIG_SOLANA_SBF_SO", "../../../dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so"),
        )
        .unwrap();
    chain.warp_to_slot(100);

    let authority = Keypair::new();
    let operator = Keypair::new();
    for kp in [&authority, &operator] {
        chain.request_airdrop(&kp.pubkey(), 500 * SOL).unwrap();
    }
    chain.set_program_authority(&program, &authority.pubkey()).unwrap();
    let tok22 = token_2022_program_address();
    let dregg_mint = dregg_mint_address();
    chain.create_mint(dregg_mint, tok22, authority.pubkey(), 6).unwrap();
    let treasury = Address::new_unique();
    chain.request_airdrop(&treasury, SOL).unwrap();
    let init = ix_init_config(
        &program,
        &authority.pubkey(),
        &InitConfigArgs {
            col_dispute_program_id: verifier.to_bytes(),
            dregg_mint: dregg_mint.to_bytes(),
            builder_treasury: treasury.to_bytes(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: ProtocolConfig::min_required_unbond_slots(16).unwrap(),
            challenge_window_slots: 16,
            max_bond_cap: 100 * SOL,
            min_operator_bond: SOL,
            dregg_decimals: 6,
        },
    );
    chain.send_and_confirm(&[init], &authority, &[&authority]).unwrap();
    let operator_dregg = chain.create_token_account(tok22, dregg_mint, operator.pubkey(), 100 * SOL).unwrap();
    let bond = ix_bond_operator(&program, &operator.pubkey(), &operator_dregg, &dregg_mint, 50 * SOL, true);
    chain.send_and_confirm(&[bond], &operator, &[&operator]).unwrap();
    let ed448 = Ed448SigningKey::from_seed(operator_seed);
    let operator_key = ReceiptPqKey::from_ed448(&ed448);
    let args = register_node_id_args(&operator.pubkey(), &ed448, [0x62; 56], [0x63; 32], operator_key.pk_hash());
    register_identity(&mut chain, &program, &operator, &args, &mut EnrolmentReport::default(), &mut |_| {})
        .unwrap();
    before(&mut chain, &authority);

    let rpc = LiteSvmRpc::serve(chain);
    let payword_vk = upload_vk(&rpc, &verifier, &authority, [0xB2; 32], &pool5_payword_d12_vk().0);
    let spend_vk = upload_vk(&rpc, &verifier, &authority, [0xB1; 32], &pool5_spend_d12_vk().0);
    send_v1(
        &rpc,
        &authority,
        &[ix_init_pool5(
            &program,
            &authority.pubkey(),
            &InitPool5Args {
                pool_id,
                cluster_genesis: GENESIS,
                verifier_program: verifier.to_bytes(),
                spend_vk_digest: spend_sbf_key_digest(),
                coreceipt_fill_vk_digest: sbf_vk_digest(&HostKeccak256, &coreceipt_fill_d12_vk().0),
                payword_vk_digest: sbf_key_digest(),
                joinsplit_vk_digest: pool5_joinsplit_sbf_vk(POOL5_QUAD_DEPTH, Pool5JoinSplitForm::Flat).unwrap().1,
                association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(6).unwrap().1,
                depth: POOL5_QUAD_DEPTH as u8,
                min_security_tier: ZK_RECEIPT_TIER,
            },
        )],
    );
    Deployed {
        rpc,
        program,
        verifier,
        authority,
        operator,
        operator_key,
        pool_id,
        scope: pool5_scope(program.as_array(), &GENESIS, &pool_id),
        payword_vk,
        spend_vk,
    }
}
