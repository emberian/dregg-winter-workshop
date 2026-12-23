// SPDX-License-Identifier: AGPL-3.0-or-later
//! The on-chain ledger arms of `DRGPOOL5` in the in-process VM, against the program image named
//! by `DREGG_PROGRAM_SO` and the verifier named by `DSIG_SOLANA_SBF_SO`, on a depth-2 pool
//! (16 positions) so the tickets' reservation is reached:
//!
//! 1. A worker's PayWord collection is kept with a retained exit ticket (`118`): the operator's
//!    `ML-DSA-44` approval is verified on chain through a `Ledger` job (`117`), the ticket and the
//!    pool's ledger account are created, and the same collection cannot be retained twice.
//! 2. With one ticket outstanding a second retained collection must leave three positions per
//!    ticket: a collection with a refund is refused as a full tree, the same channel collected in
//!    full (one output) is admitted.
//! 3. The retained proceeds are withdrawn with `119`, which releases the ticket. The staged proof
//!    of that spend does not run through `SPEND_POOL5_PRIVATE` (`98`), and `119` waits for the
//!    operator's approval of the exact spend.

use std::path::PathBuf;

use dreggference_sdk::coreceipt_flash::{
    ix_deposit_pool5_note, ix_init_pool5, ix_spend_pool5_private, pool5_asset_vault_pda,
    pool5_nullifier_pda, pool5_pda,
};
use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_sdk::pool5_ledger::{
    ix_retain_pool5_payword, ix_spend_pool5_ticket, outstanding_tickets, pool5_ledger_pda,
    pool5_ticket_pda, read_ticket, retain_binding, retain_job_digest, ticket_binding,
    ticket_spend_job_digest, with_job,
};
use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, ix_zk_freeze_vk, ix_zk_verify_crank_auto, zk_stage_packets_v1, zk_stage_pda,
    zk_stage_verified, zk_vk_frozen, zk_vk_packets_v1, zk_vk_pda,
};
use dreggference_sdk::pq_receipt::{
    ix_open_mldsa_ledger_job_in, ix_step_mldsa_receipt_job, ixs_write_mldsa_receipt_job,
    DEFAULT_STEP_ROWS,
};
use dreggference_sdk::{
    dregg_mint_address, ix_init_config, loader_program_address, program_data_address,
    token_2022_program_address,
};
use dreggference_wire::anon_pool::ZK_RECEIPT_TIER;
use dreggference_wire::coreceipt_flash::{
    coreceipt_fill_d2_vk, DepositPool5NoteArgs, InitPool5Args, SettleOrRefundPool5PayWordArgs,
    SpendPool5PrivateArgs,
};
use dreggference_wire::ed448_slash::{host_sha256, OperatorNodeIdentity};
use dreggference_wire::pool5::{
    pool5_nullifier, pool5_scope, DrgPool5Note, Pool5AssetVault, Pool5InputWitness, Pool5SpendWitness,
    SparsePool5Tree, POOL5_SPEND_PUB_WORDS,
};
use dreggference_wire::pool5_joinsplit::Pool5JoinSplitForm;
use dreggference_wire::pool5_payword::{
    pool5_payword_d2_vk, prove_pool5_payword_settle_os, Pool5PayWordChannelTerms,
    Pool5PayWordSettleWitness,
    ShieldedPayWordPayer, ShieldedPayWordVerifier, PAYWORD_SETTLE_MODE_TICKS,
    POOL5_PAYWORD_DEFAULT_MAX_STEPS,
};
use dreggference_wire::pq_receipt::{job as mldsa_job, job_state, MldsaJobKind, PqAttestation};
use dreggference_wire::protocol::{
    DreggError, InitConfigArgs, DEFAULT_SLASH_BPS, DEFAULT_TREASURY_BPS, MIN_UNBOND_SLOTS,
};
use dreggference_wire::receipt::DeploymentDomain;
use dsig_solana_wire::pcs::SolanaSecurityTier;
use litesvm::types::{FailedTransactionMetadata, TransactionMetadata};
use litesvm::LiteSVM;
use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
use panzk_zkvm::layerless_bridge::FaceIdPrfShieldedIdentity;
use solana_account::Account;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "support/mint22.rs"]
mod mint22;
use mint22::{create_token22_account, set_token22_mint, token22_balance};

const SOL: u64 = 1_000_000_000;

/// A funded PayWord channel and the payee's tick preimages, `preimages[t - 1]` for tick `t`.
struct Channel {
    terms: Pool5PayWordChannelTerms,
    preimages: Vec<[u8; 32]>,
    secret: [u8; 32],
    salt: [u8; 24],
    idx: u32,
    amount: u64,
    nf: [u8; 32],
}

fn deploy_so(env_key: &str, dirs: &[&str], name: &str) -> PathBuf {
    if let Some(p) = std::env::var_os(env_key) {
        return PathBuf::from(p);
    }
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    dirs.iter()
        .map(|d| manifest.join(d).join(name))
        .find(|p| p.exists())
        .unwrap_or_else(|| panic!("missing {name}; set {env_key}"))
}

fn tx(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair) -> Result<TransactionMetadata, FailedTransactionMetadata> {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), &[payer], bh, Some(1_400_000)).unwrap();
    assert!(tx.message.serialize().len() + 64 * tx.signatures.len() <= 4096);
    svm.send_transaction(tx)
}

fn send(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair) -> TransactionMetadata {
    tx(svm, ixs, payer).unwrap_or_else(|e| panic!("tx failed: {:?}\n{}", e.err, e.meta.logs.join("\n")))
}

fn refused(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, code: u32, label: &str) {
    let failed = tx(svm, ixs, payer).expect_err(label);
    let shown = format!("{:?}", failed.err);
    assert!(
        shown.contains(&format!("Custom({code})")),
        "[{label}] expected Custom({code}), got {shown}\n{}",
        failed.meta.logs.join("\n")
    );
}

fn warp_slot(svm: &mut LiteSVM, slot: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.slot = slot;
    svm.set_sysvar::<Clock>(&c);
}

fn upload_vk(svm: &mut LiteSVM, verifier: &Address, writer: &Keypair, salt: &[u8; 32], vk: &[u8]) -> Address {
    let pda = zk_vk_pda(verifier, &writer.pubkey(), salt);
    for ixs in zk_vk_packets_v1(verifier, &writer.pubkey(), salt, vk).unwrap() {
        send(svm, &ixs, writer);
    }
    while !zk_vk_frozen(&svm.get_account(&pda).unwrap().data) {
        send(svm, &[ix_zk_freeze_vk(verifier, &writer.pubkey(), salt)], writer);
    }
    pda
}

/// Upload `proof` for `statements_root` and crank it to a verified receipt.
#[allow(clippy::too_many_arguments)]
fn stage(
    svm: &mut LiteSVM,
    verifier: &Address,
    writer: &Keypair,
    vk_pda: &Address,
    salt: &[u8; 32],
    statements_root: &[u8; 32],
    proof: &[u8],
    tail: usize,
) -> Address {
    let pda = zk_stage_pda(verifier, &writer.pubkey(), salt);
    for ixs in zk_stage_packets_v1(verifier, &writer.pubkey(), vk_pda, salt, statements_root, ZK_RECEIPT_TIER, proof, tail, 1).unwrap() {
        send(svm, &ixs, writer);
    }
    for _ in 0..256 {
        let acc = svm.get_account(&pda).unwrap();
        if zk_stage_verified(&acc.data) {
            return pda;
        }
        send(svm, &[ix_zk_verify_crank_auto(verifier, vk_pda, &pda)], writer);
    }
    panic!("proof did not verify");
}

/// The operator's `ML-DSA-44` key, from a fixed seed.
fn operator_key() -> (Vec<u8>, dsig_mldsa::MlDsaSigningKey) {
    dsig_mldsa::ml_dsa_keygen_from_seed(dsig_mldsa::MlDsaLevel::MlDsa44, &[0x5E; 32])
}

/// An `OperatorNodeIdentity` for `operator` pinning [`operator_key`]. Registration and its proof
/// of possession are exercised in svm_e2e; the ledger arms read only the pin.
fn seed_identity(svm: &mut LiteSVM, program: &Address, operator: &Address) {
    let (pda, bump) = node_id_pda(program, operator);
    let id = OperatorNodeIdentity {
        operator: operator.to_bytes(),
        operator_id: [0x5A; 32],
        ed448_pk: [0x5B; 57],
        x448_pk: [0x5C; 56],
        pq_root: [0x5D; 32],
        verified: 1,
        bump,
        mldsa44_pk_hash: host_sha256(&[&operator_key().0]),
        prev_operator_id: [0; 32],
        prev_ed448_pk: [0; 57],
        prev_pq_root: [0; 32],
        prev_mldsa44_pk_hash: [0; 32],
        rotated_at_slot: 0,
        prev_valid_until_slot: 0,
        generation: 0,
    };
    let mut data = vec![0u8; OperatorNodeIdentity::LEN];
    id.pack(&mut data).unwrap();
    svm.set_account(pda, Account { lamports: 10 * SOL, data, owner: *program, executable: false, rent_epoch: 0 })
        .unwrap();
}

/// Stage and verify the operator's approval of `digest` in a `Ledger` job owned by `owner`.
fn approve(svm: &mut LiteSVM, program: &Address, genesis: &[u8; 32], owner: &Keypair, operator: &Address, digest: &[u8; 32]) {
    let kind = MldsaJobKind::Ledger;
    let msg = kind.attest_message_in(&DeploymentDomain::new(program.to_bytes(), *genesis), digest);
    let (pk, sk) = operator_key();
    let att = PqAttestation {
        pk: pk.try_into().unwrap(),
        signature: dsig_mldsa::ml_dsa_sign_deterministic(&sk, &msg, kind.ctx()).unwrap().try_into().unwrap(),
    };
    let open = ix_open_mldsa_ledger_job_in(program, genesis, &owner.pubkey(), operator, digest).unwrap();
    send(svm, &[open], owner);
    for ix in ixs_write_mldsa_receipt_job(program, &owner.pubkey(), digest, &att) {
        send(svm, &[ix], owner);
    }
    send(svm, &[ix_step_mldsa_receipt_job(program, &owner.pubkey(), operator, digest, DEFAULT_STEP_ROWS)], owner);
    let job = dreggference_sdk::pq_receipt::mldsa_job_pda(program, digest, &owner.pubkey());
    assert_eq!(svm.get_account(&job).unwrap().data[mldsa_job::STATE], job_state::ACCEPTED);
}

#[test]
fn retained_ticket_reserves_room_and_releases_with_its_spend() {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    let verifier = Address::new_from_array([0xE8; 32]);
    svm.add_program_from_file(program, deploy_so("DREGG_PROGRAM_SO", &["../dreggference-program/target/deploy"], "dreggference_program.so"))
        .unwrap();
    svm.add_program_from_file(verifier, deploy_so("DSIG_SOLANA_SBF_SO", &["../../../dsig-v2/crates/dsig-solana-sbf/target/deploy"], "dsig_solana_sbf.so"))
        .unwrap();
    warp_slot(&mut svm, 100);

    let authority = Keypair::new();
    let depositor = Keypair::new();
    let relayer = Keypair::new();
    let operator = Keypair::new();
    for kp in [&authority, &depositor, &relayer] {
        svm.airdrop(&kp.pubkey(), 200 * SOL).unwrap();
    }
    let pdata = program_data_address(&program);
    let mut pdata_bytes = vec![0u8; 45];
    pdata_bytes[..4].copy_from_slice(&3u32.to_le_bytes());
    pdata_bytes[12] = 1;
    pdata_bytes[13..45].copy_from_slice(authority.pubkey().as_ref());
    svm.set_account(pdata, Account { lamports: 10_000_000, data: pdata_bytes, owner: loader_program_address(), executable: false, rent_epoch: 0 })
        .unwrap();
    let dregg_mint = dregg_mint_address();
    set_token22_mint(&mut svm, dregg_mint, 6);
    let treasury = Address::new_unique();
    svm.airdrop(&treasury, SOL).unwrap();
    send(
        &mut svm,
        &[ix_init_config(&program, &authority.pubkey(), &InitConfigArgs {
            col_dispute_program_id: verifier.to_bytes(),
            dregg_mint: dregg_mint.to_bytes(),
            builder_treasury: treasury.to_bytes(),
            treasury_bps: DEFAULT_TREASURY_BPS,
            slash_bps: DEFAULT_SLASH_BPS,
            unbond_slots: MIN_UNBOND_SLOTS,
            challenge_window_slots: 16,
            max_bond_cap: 100 * SOL,
            min_operator_bond: SOL,
            dregg_decimals: 6,
        })],
        &authority,
    );
    seed_identity(&mut svm, &program, &operator.pubkey());

    let mint = Address::new_unique();
    set_token22_mint(&mut svm, mint, 6);
    let asset = mint.to_bytes();
    let depositor_tok = create_token22_account(&mut svm, mint, depositor.pubkey(), 1_000_000);
    let payee_wallet = Address::new_unique();
    let payee_tok = create_token22_account(&mut svm, mint, payee_wallet, 0);
    let tok_prog = token_2022_program_address();

    use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256};
    let mode = Pool5DepthMode::FastD2;
    let depth = mode.depth();
    let (spend_vk, _) = pool5_spend_vk(mode);
    let (fill_vk, _) = coreceipt_fill_d2_vk();
    let (payword_vk, payword_digest) = pool5_payword_d2_vk();
    let (_, joinsplit_digest) =
        dreggference_wire::pool5_joinsplit::pool5_joinsplit_sbf_vk(depth, Pool5JoinSplitForm::Flat).unwrap();
    let spend_vk_pda = upload_vk(&mut svm, &verifier, &authority, &[0xB1; 32], spend_vk);
    let payword_vk_pda = upload_vk(&mut svm, &verifier, &authority, &[0xB2; 32], payword_vk);
    use dsig_solana_wire::wprg::VkView;
    let tail = |vk: &[u8]| VkView::parse(vk).unwrap().wprg.scratch_tail_bytes_for_tier(ZK_RECEIPT_TIER);

    let pool_id = [0x61; 32];
    let genesis = [0x62; 32];
    let scope = pool5_scope(program.as_array(), &genesis, &pool_id);
    send(
        &mut svm,
        &[ix_init_pool5(&program, &authority.pubkey(), &InitPool5Args {
            pool_id,
            cluster_genesis: genesis,
            verifier_program: verifier.to_bytes(),
            spend_vk_digest: sbf_vk_digest(&HostKeccak256, spend_vk),
            coreceipt_fill_vk_digest: sbf_vk_digest(&HostKeccak256, fill_vk),
            payword_vk_digest: *payword_digest,
            joinsplit_vk_digest: joinsplit_digest,
            association_vk_digest: panzk_zkvm::pool5_joinsplit_poi::pool5_association_sbf_vk(2).unwrap().1,
            depth: depth as u8,
            min_security_tier: ZK_RECEIPT_TIER,
        })],
        &authority,
    );
    let mut tree = SparsePool5Tree::new(depth).unwrap();
    let deposit = |svm: &mut LiteSVM, tree: &mut SparsePool5Tree, note: DrgPool5Note| {
        send(
            svm,
            &[ix_deposit_pool5_note(&program, &depositor.pubkey(), &pool_id, &DepositPool5NoteArgs { note, decimals: 6 }, Some((&depositor_tok, &tok_prog)))],
            &depositor,
        );
        tree.insert(note.commitment()).unwrap()
    };

    let derive_sk = |s_prf: [u8; 32]| {
        let mut pre = [0u8; 17 + 32];
        pre[..17].copy_from_slice(b"DRGPOOL5/SPEND/v1");
        pre[17..].copy_from_slice(&s_prf);
        let mut sk = [0u8; 32];
        dsig_field::keccak::turboshake256(&pre, 0x1F, &mut sk);
        sk
    };
    let payer_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x41; 32], [0x31; 32]);
    let payee_guard = [0x32; 32];
    let payee_id = FaceIdPrfShieldedIdentity::from_webauthn_prf([0x42; 32], payee_guard);
    let payee_sk = derive_sk([0x42; 32]);
    let effect = [0xEF; 32];
    let ledger = pool5_ledger_pda(&program, &pool_id);
    let tickets = |svm: &LiteSVM| outstanding_tickets(svm.get_account(&ledger).as_ref().map(|a| a.data.as_slice())).unwrap();

    // A funded channel and its paid ticks.
    let channel = |svm: &mut LiteSVM, tree: &mut SparsePool5Tree, seed: u8, max_ticks: u32, ticks: u32| {
        let mut payer = ShieldedPayWordPayer::new([seed; 32], scope, max_ticks.into(), 1_000, 500, payee_id.owner_root(), payer_id.owner_root()).unwrap();
        let terms = *payer.terms();
        let mut seen = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
        let mut preimages = Vec::new();
        for t in 1..=ticks {
            seen.verify_wire_tick(&payer.issue_tick(t).unwrap().to_wire_bytes()).unwrap();
            preimages.push(seen.current_voucher().preimage);
        }
        let secret = [seed ^ 0xFF; 32];
        let salt = [seed; 24];
        let amount = u64::from(max_ticks) * 1_000;
        let note = terms.channel_note(asset, amount, &secret, salt);
        let (idx, _) = deposit(svm, tree, note);
        let nf = pool5_nullifier(&terms.channel_key(&secret), &note.commitment(), idx.into(), &scope);
        Channel { terms, preimages, secret, salt, idx, amount, nf }
    };
    // The retained collection of `k` ticks of a channel: its arguments and the staged proof.
    let collect = |svm: &mut LiteSVM, tree: &SparsePool5Tree, ch: &Channel, k: u64, stage_salt: u8| {
        let memo = [stage_salt; 32];
        let blank = SettleOrRefundPool5PayWordArgs {
            pool_root: [0; 32],
            nullifier: ch.nf,
            payee_proceeds_cm: [0; 32],
            payer_refund_cm: [0; 32],
            expiry_slot: 500,
            settle_mode: PAYWORD_SETTLE_MODE_TICKS,
            memo_hash: memo,
        };
        let binding = retain_binding(&program, &pool_id, &scope, &blank);
        let (path, root) = tree.opening(ch.idx).unwrap();
        let witness = Pool5PayWordSettleWitness {
            depth,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: root,
            pool_scope: scope,
            asset_id: asset,
            deposit_amt: ch.amount,
            salt_in: ch.salt,
            leaf_idx: u64::from(ch.idx),
            chan_secret: ch.secret,
            terms: ch.terms,
            path,
            k,
            // A collection of `k` ticks opens the chain at tick `k`.
            tick_preimage: ch.preimages[k as usize - 1],
            payee_salt: [stage_salt; 24],
            auth_sk: payee_sk,
            auth_guardian_policy_root: payee_guard,
            binding,
        };
        let (stmt, proof) = prove_pool5_payword_settle_os(&witness, SolanaSecurityTier::Everyday80).unwrap();
        assert_eq!(stmt.nf, ch.nf);
        let stage_pda = stage(svm, &verifier, &relayer, &payword_vk_pda, &[stage_salt; 32], &proof.statements_root, &proof.proof_bytes, tail(payword_vk));
        let args = SettleOrRefundPool5PayWordArgs {
            pool_root: stmt.pool_root,
            payee_proceeds_cm: stmt.payee_proceeds_cm,
            payer_refund_cm: stmt.payer_refund_cm,
            ..blank
        };
        (args, stage_pda, stmt.statements_root())
    };
    let retain_ix = |stage_pda: &Address, args: &SettleOrRefundPool5PayWordArgs, root: &[u8; 32]| {
        let digest = retain_job_digest(&program, &pool_id, &args.nullifier, &effect, root);
        let ix = ix_retain_pool5_payword(&program, &relayer.pubkey(), &verifier, stage_pda, &pool_id, &operator.pubkey(), args, &[], &effect);
        (with_job(ix, &program, &relayer.pubkey(), &digest), digest)
    };

    // 1. Channel 1: 12 ticks funded, 5 paid. Retain the 5,000 of proceeds with a ticket.
    let ch1 = channel(&mut svm, &mut tree, 0x71, 12, 5);
    let (args1, stage1, root1) = collect(&mut svm, &tree, &ch1, 5, 0xC1);
    let (retain1, digest1) = retain_ix(&stage1, &args1, &root1);
    // Without the operator's approval nothing happens.
    let failed = tx(&mut svm, &[retain1.clone()], &relayer).expect_err("retained without approval");
    assert!(format!("{:?}", failed.err).contains("IncorrectProgramId"), "{:?}", failed.err);
    approve(&mut svm, &program, &genesis, &relayer, &operator.pubkey(), &digest1);
    send(&mut svm, &[retain1.clone()], &relayer);
    let (proceeds_idx, _) = tree.insert(args1.payee_proceeds_cm).unwrap();
    tree.insert(args1.payer_refund_cm).unwrap();
    let ticket1 = pool5_ticket_pda(&program, &pool_id, &args1.nullifier);
    let t1 = read_ticket(&svm.get_account(&ticket1).unwrap().data).unwrap();
    assert_eq!((t1.channel, t1.operator, t1.effect, t1.first_output), (args1.nullifier, operator.pubkey().to_bytes(), effect, proceeds_idx));
    assert_eq!(tickets(&svm), 1);
    assert!(svm.get_account(&pool5_nullifier_pda(&program, &pool_id, &args1.nullifier).0).is_some());
    refused(&mut svm, &[retain1], &relayer, DreggError::Pool5TicketInvalid as u32, "retained twice");

    // 2. Fill the tree to 9 of 16 positions. With a second ticket two are outstanding, so a
    // collection may fill at most 16 - 2 * 3 = 10.
    let ch2_full = channel(&mut svm, &mut tree, 0x72, 4, 4);
    while tree.len() < 9 {
        let mut salt = [0x90; 24];
        salt[0] = tree.len() as u8;
        deposit(&mut svm, &mut tree, DrgPool5Note::standard(asset, 1, payer_id.owner_root(), salt));
    }
    let (args2, stage2, root2) = collect(&mut svm, &tree, &ch2_full, 3, 0xC2);
    assert_ne!(args2.payer_refund_cm, [0; 32]);
    let (retain2, digest2) = retain_ix(&stage2, &args2, &root2);
    approve(&mut svm, &program, &genesis, &relayer, &operator.pubkey(), &digest2);
    refused(&mut svm, &[retain2], &relayer, DreggError::AnonPoolFull as u32, "second ticket past its room");
    let (args3, stage3, root3) = collect(&mut svm, &tree, &ch2_full, 4, 0xC3);
    assert_eq!(args3.payer_refund_cm, [0; 32]);
    let (retain3, digest3) = retain_ix(&stage3, &args3, &root3);
    approve(&mut svm, &program, &genesis, &relayer, &operator.pubkey(), &digest3);
    send(&mut svm, &[retain3], &relayer);
    tree.insert(args3.payee_proceeds_cm).unwrap();
    assert_eq!((tree.len(), tickets(&svm)), (10, 2));

    // 3. Withdraw 3,500 of channel 1's proceeds to the payee's token account and keep 1,500 as
    // change, releasing ticket 1. Afterwards one ticket is outstanding: 10 + 3 <= 16 - 3.
    let proceeds = ch1.terms.payee_proceeds_note(asset, 5_000, [0xC1; 24]);
    assert_eq!(proceeds.commitment(), args1.payee_proceeds_cm);
    let memo = [0xD1; 32];
    let binding = ticket_binding(&program, &pool_id, &args1.nullifier, &payee_wallet, Some(&payee_tok), 6, &memo);
    let (p0, root) = tree.opening(proceeds_idx).unwrap();
    let (p_dummy, _) = tree.opening(0).unwrap();
    let witness = Pool5SpendWitness {
        depth,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        in_notes: [
            Pool5InputWitness { note: proceeds, is_dummy: false, leaf_idx: u64::from(proceeds_idx), sk_spend: payee_sk, guardian_policy_root: payee_guard, path: p0 },
            Pool5InputWitness {
                note: DrgPool5Note::standard(asset, 0, payee_id.owner_root(), [0x5A; 24]),
                is_dummy: true,
                leaf_idx: 0,
                sk_spend: payee_sk,
                guardian_policy_root: payee_guard,
                path: p_dummy,
            },
        ],
        out_notes: [
            DrgPool5Note::standard(asset, 1_500, payee_id.owner_root(), [0xD2; 24]),
            DrgPool5Note::standard(asset, 0, payee_id.owner_root(), [0xD3; 24]),
            DrgPool5Note::standard(asset, 0, payee_id.owner_root(), [0xD4; 24]),
        ],
        pub_out: 3_500,
        reveal_pub_asset_when_zero: false,
        binding,
    };
    let (stmt, trace) = witness.build_statement_and_trace().unwrap();
    let words: [(u16, u64); POOL5_SPEND_PUB_WORDS] = core::array::from_fn(|i| (i as u16, trace[i]));
    let proved = dreggference_wire::pool5_banked::prove_banked_sbf(
        dreggference_wire::pool5_banked::BankedCircuit::Spend, depth, &[&trace], &[&words],
        SolanaSecurityTier::Everyday80, &[0xA7; 32],
    )
    .expect("banked spend proof");
    let spend_stage = stage(&mut svm, &verifier, &relayer, &spend_vk_pda, &[0xC4; 32], &proved.statements_root, &proved.proof_bytes, tail(spend_vk));
    let args = SpendPool5PrivateArgs {
        pool_root: stmt.pool_root,
        nf0: stmt.nf0,
        nf1: stmt.nf1,
        cm_out: stmt.cm_out,
        pub_asset: stmt.pub_asset,
        pub_out: stmt.pub_out,
        memo_hash: memo,
        decimals: 6,
    };
    let spl = Some((&payee_tok, &tok_prog));
    // The ordinary spend may not use the room the tickets hold. With no ticket outstanding there is
    // room, and it still cannot run the ticket's statement.
    let ordinary = [ix_spend_pool5_private(&program, &relayer.pubkey(), &verifier, &spend_stage, &pool_id, &payee_wallet, &args, spl)];
    refused(&mut svm, &ordinary, &relayer, DreggError::AnonPoolFull as u32, "ordinary spend into reserved room");
    let mut no_tickets = svm.clone();
    no_tickets.set_account(ledger, Account::default()).unwrap();
    assert_eq!(tickets(&no_tickets), 0);
    refused(&mut no_tickets, &ordinary, &relayer, DreggError::AnonPoolUnprovenOpen as u32, "ticket spend through 98");
    let digest = ticket_spend_job_digest(&program, &pool_id, &args1.nullifier, &effect, &stmt.statements_root());
    let release = with_job(
        ix_spend_pool5_ticket(&program, &relayer.pubkey(), &verifier, &spend_stage, &pool_id, &payee_wallet, &args, &[], spl, &args1.nullifier, &operator.pubkey()),
        &program,
        &relayer.pubkey(),
        &digest,
    );
    let failed = tx(&mut svm, &[release.clone()], &relayer).expect_err("release without approval");
    assert!(format!("{:?}", failed.err).contains("IncorrectProgramId"), "{:?}", failed.err);
    approve(&mut svm, &program, &genesis, &relayer, &operator.pubkey(), &digest);
    send(&mut svm, &[release], &relayer);
    assert!(svm.get_account(&ticket1).is_none());
    assert_eq!(tickets(&svm), 1);
    assert_eq!(token22_balance(&svm, &payee_tok), 3_500);
    let vault = Pool5AssetVault::unpack(&svm.get_account(&pool5_asset_vault_pda(&program, &pool_id, &asset).0).unwrap().data).unwrap();
    assert_eq!(vault.liability, 12_000 + 4_000 + 5 - 3_500);
    let pool = svm.get_account(&pool5_pda(&program, &pool_id).0).unwrap();
    let state = dreggference_wire::pool5::Pool5State::load(pool.data.as_slice()).unwrap();
    assert_eq!(state.next_leaf_index(), 13);
}
