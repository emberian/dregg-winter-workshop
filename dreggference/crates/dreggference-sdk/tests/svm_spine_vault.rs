// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Compiled-SBF LiteSVM suite for the keyless `ZkSpineVault` and its respond-or-slash `SpineTip`
//! bridge, against the real `dsig_solana_sbf.so` verifier and the Lean-emitted pool-spend
//! circuit pinned as the vault's outbox circuit:
//!
//! 1. funding by plain transfers, a tip asserted and finalized after its window, a proven outbox
//!    payout claimed with no owner signature, and the same payout refused a second time;
//! 2. an honest tip answering all three fault classes (a staged-evidence header fold, a
//!    sorted-gap insertion step, an object-lane proof consumed from the verifier, and a filler
//!    lane), each answer taking the challenger's bond;
//! 3. a tip that inflates its payouts, unable to answer the header-fold fault, slashed after the
//!    deadline (`10%` to the challenger, `90%` into the vault), its other challenge refunded, and
//!    an honest tip finalized at the same height afterwards;
//! 4. answers on the last slot of a window reopening a full challenge window, with concurrent
//!    challenges of other faults staying open and holding finalization until each is answered.

use std::path::PathBuf;

use dreggference_sdk::ix_compute_unit_limit;
use dreggference_sdk::pool_tab::{
    ix_zk_freeze_stage, ix_zk_freeze_vk, ix_zk_grow_stage, ix_zk_init_stage, ix_zk_init_vk,
    ix_zk_verify_crank, ixs_zk_write_stage, ixs_zk_write_vk, pool_spend_stage_len, zk_stage_pda,
    zk_stage_verified, zk_vk_frozen, zk_vk_pda,
};
use dreggference_sdk::spine_vault::{
    ix_assert_spine_tip, ix_challenge_spine_tip, ix_claim_zk_spine_outbox,
    ix_close_spine_challenge, ix_finalize_spine_tip, ix_fund_zk_spine_vault,
    ix_init_zk_spine_vault, ix_respond_spine_evidence, ix_respond_spine_object_zk,
    ix_slash_unanswered_spine_tip, ixs_stage_spine_evidence, spine_challenge_pda,
    spine_evidence_account_len, spine_payout_nf_pda, spine_tip_pda, zk_spine_vault_pda,
    OutboxPayout, SpineBlock, SpineDispute, SpineNftTree, SpineObject, SpineOutbox,
};
use dreggference_wire::anon_pool::{ZK_MAX_CHUNK, ZK_STAGE_PAYLOAD_OFF};
use dreggference_wire::pool_spend::{pool_spend_vk_payload, POOL_SPEND_VK_DIGEST};
use dreggference_wire::protocol::DreggError;
use dreggference_wire::spine_vault::{
    spine_slash_split, spine_tip_root, tip_status, FaultKind, InitSpineVaultArgs,
    OutboxPayoutClaim, SpinePayoutRecord, SpineTipAssertion, SpineTipFields, SpineVaultRules,
    ZkSpineVault, MIN_SPINE_WINDOW_SLOTS,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer;
use solana_transaction::Transaction;

const POOL_SPEND_WPRG: &[u8] = include_bytes!("../../dreggference-wire/artifacts/pool_spend_q10.wprg");
const SOL: u64 = 1_000_000_000;
const FEE: u64 = 5_000;
const WINDOW: u64 = MIN_SPINE_WINDOW_SLOTS;
const ASSERTER_BOND: u64 = SOL;
const CHALLENGER_BOND: u64 = SOL / 10;

fn deploy_so(name: &str) -> PathBuf {
    let env_key = match name {
        "dreggference_program.so" => "DREGG_PROGRAM_SO",
        _ => "DSIG_SOLANA_SBF_SO",
    };
    if let Some(p) = std::env::var_os(env_key) {
        return PathBuf::from(p);
    }
    let dir = if name == "dsig_solana_sbf.so" {
        "../../../dsig-v2/crates/dsig-solana-sbf/target/deploy"
    } else {
        "../../target/deploy"
    };
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(dir).join(name);
    assert!(p.exists(), "missing compiled SBF binary {}; build with cargo-build-sbf first", p.display());
    p
}

fn send(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = Transaction::new(signers, Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh), bh);
    svm.send_transaction(tx)
        .unwrap_or_else(|e| panic!("tx failed: {:?}\nlogs:\n{}", e.err, e.meta.logs.join("\n")))
        .compute_units_consumed
}

fn send_err(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> String {
    svm.expire_blockhash();
    let bh = svm.latest_blockhash();
    let tx = Transaction::new(signers, Message::new_with_blockhash(ixs, Some(&payer.pubkey()), &bh), bh);
    let failed = svm.send_transaction(tx).expect_err("expected the transaction to fail");
    format!("{:?}\n{}", failed.err, failed.meta.logs.join("\n"))
}

fn expect(shown: &str, e: DreggError) {
    assert!(shown.contains(&format!("Custom({})", e as u32)), "expected {e:?}, got {shown}");
}

fn warp(svm: &mut LiteSVM, slot: u64) {
    let mut c = svm.get_sysvar::<Clock>();
    c.slot = slot;
    svm.set_sysvar::<Clock>(&c);
}

fn slot(svm: &LiteSVM) -> u64 {
    svm.get_sysvar::<Clock>().slot
}

fn lamports(svm: &LiteSVM, a: &Address) -> u64 {
    svm.get_account(a).map_or(0, |a| a.lamports)
}

fn closed(svm: &LiteSVM, a: &Address) -> bool {
    svm.get_account(a).is_none_or(|a| a.lamports == 0 && a.data.is_empty())
}

fn funded(svm: &mut LiteSVM, sol: u64) -> Keypair {
    let k = Keypair::new();
    svm.airdrop(&k.pubkey(), sol * SOL).unwrap();
    k
}

struct Env {
    svm: LiteSVM,
    program: Address,
    verifier: Address,
    vk: Address,
    vk_payload: Vec<u8>,
}

/// Both programs, and the frozen pool-spend verifying key in the verifier.
fn setup() -> Env {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, deploy_so("dreggference_program.so")).unwrap();
    let verifier = Address::new_from_array([0xE7; 32]);
    svm.add_program_from_file(verifier, deploy_so("dsig_solana_sbf.so")).unwrap();
    warp(&mut svm, 100);

    let writer = funded(&mut svm, 20);
    let vk_payload = pool_spend_vk_payload(POOL_SPEND_WPRG);
    let salt = [0x5A; 32];
    let vk = zk_vk_pda(&verifier, &writer.pubkey(), &salt);
    send(&mut svm, &[ix_zk_init_vk(&verifier, &writer.pubkey(), &salt, vk_payload.len() as u32)], &writer, &[&writer]);
    for ix in ixs_zk_write_vk(&verifier, &writer.pubkey(), &salt, &vk_payload) {
        send(&mut svm, &[ix], &writer, &[&writer]);
    }
    for _ in 0..8 {
        if zk_vk_frozen(&svm.get_account(&vk).unwrap().data) {
            break;
        }
        let ixs = [ix_compute_unit_limit(1_400_000), ix_zk_freeze_vk(&verifier, &writer.pubkey(), &salt)];
        send(&mut svm, &ixs, &writer, &[&writer]);
    }
    assert!(zk_vk_frozen(&svm.get_account(&vk).unwrap().data));
    Env { svm, program, verifier, vk, vk_payload }
}

impl Env {
    /// Prove `(witness, public_words)` under the pool-spend circuit, stage the proof as `writer`
    /// and crank it to verified. The stage's statements root must be `statements_root`.
    fn prove_and_stage(
        &mut self,
        writer: &Keypair,
        salt: [u8; 32],
        witness: &[u64],
        public_words: &[(u16, u64)],
        statements_root: [u8; 32],
    ) -> Address {
        let proved = dsig_solana_sbf::prover::prove_solana_slab(&self.vk_payload, witness, public_words, 0x5917_E5EED);
        assert_eq!(proved.vk_digest, POOL_SPEND_VK_DIGEST);
        assert_eq!(proved.statements_root, statements_root);
        let proof = proved.proof_bytes;
        let (v, w) = (self.verifier, writer.pubkey());
        let stage = zk_stage_pda(&v, &w, &salt);
        let len = |svm: &LiteSVM| svm.get_account(&stage).map_or(0, |a| a.data.len());
        send(&mut self.svm, &[ix_zk_init_stage(&v, &w, &self.vk, &salt, &statements_root, proof.len() as u32)], writer, &[writer]);
        while len(&self.svm) < ZK_STAGE_PAYLOAD_OFF + ZK_MAX_CHUNK {
            send(&mut self.svm, &[ix_zk_grow_stage(&v, &w, &stage)], writer, &[writer]);
        }
        for ix in ixs_zk_write_stage(&v, &w, &stage, &proof) {
            send(&mut self.svm, &[ix], writer, &[writer]);
        }
        while len(&self.svm) < pool_spend_stage_len(proof.len()) {
            send(&mut self.svm, &[ix_zk_grow_stage(&v, &w, &stage)], writer, &[writer]);
        }
        send(&mut self.svm, &[ix_zk_freeze_stage(&v, &w, &self.vk, &stage)], writer, &[writer]);
        for _ in 0..200 {
            if zk_stage_verified(&self.svm.get_account(&stage).unwrap().data) {
                return stage;
            }
            let ixs = [ix_compute_unit_limit(1_400_000), ix_zk_verify_crank(&v, &self.vk, &stage, 1, None)];
            send(&mut self.svm, &ixs, writer, &[writer]);
        }
        panic!("the proof did not verify within 200 cranks");
    }

    fn vault(&self, vault: &Address) -> ZkSpineVault {
        ZkSpineVault::unpack(&self.svm.get_account(vault).unwrap().data).unwrap()
    }

    fn tip(&self, tip: &Address) -> SpineTipAssertion {
        SpineTipAssertion::unpack(&self.svm.get_account(tip).unwrap().data).unwrap()
    }

    /// A vault whose outbox circuit is the pool-spend circuit, created by a throwaway key that
    /// keeps no rights, with `deposit_sol` in it.
    fn open_vault(&mut self, spine_byte: u8, deposit_sol: u64) -> (Address, SpineVaultRules) {
        let rules = SpineVaultRules {
            spine_id: [spine_byte; 32],
            agent_bushel_id: 0xC0FF_EE00 + spine_byte as u64,
            agent_instance_id: 1,
            verifier_program: self.verifier.to_bytes(),
            outbox_vk_digest: POOL_SPEND_VK_DIGEST,
            challenge_window_slots: WINDOW,
            asserter_bond_lamports: ASSERTER_BOND,
            challenger_bond_lamports: CHALLENGER_BOND,
            genesis_tip_root: [0x60 ^ spine_byte; 32],
        };
        let creator = funded(&mut self.svm, deposit_sol + 1);
        let init = ix_init_zk_spine_vault(
            &self.program,
            &creator.pubkey(),
            &InitSpineVaultArgs { rules, initial_deposit: deposit_sol * SOL },
        );
        send(&mut self.svm, &[ix_compute_unit_limit(400_000), init], &creator, &[&creator]);
        (zk_spine_vault_pda(&self.program, &rules).0, rules)
    }

    /// Stage `payload` in a fresh evidence account owned by `owner`.
    fn stage_evidence(&mut self, owner: &Keypair, payload: &[u8]) -> Address {
        let evidence = Keypair::new();
        let rent = self.svm.minimum_balance_for_rent_exemption(spine_evidence_account_len(payload));
        let txs = ixs_stage_spine_evidence(&self.program, &owner.pubkey(), &evidence.pubkey(), payload, rent);
        for (i, ixs) in txs.iter().enumerate() {
            if i == 0 {
                send(&mut self.svm, ixs, owner, &[owner, &evidence]);
            } else {
                send(&mut self.svm, ixs, owner, &[owner]);
            }
        }
        evidence.pubkey()
    }
}

/// An honest block at the vault's next height whose first lane carries `object` and whose seal
/// names `outbox_root`.
fn honest_block(vault: &ZkSpineVault, nft: &mut SpineNftTree, objects: &[SpineObject], outbox_root: &[u8; 32]) -> SpineBlock {
    let seal_nf = [0xEE - vault.finalized_height as u8; 32];
    SpineBlock::build(vault.finalized_height + 1, &vault.finalized_tip_root, objects, &seal_nf, outbox_root, nft)
        .expect("a well-formed block")
}

fn filler_with_nullifier(nf: u8) -> SpineObject {
    SpineObject { nullifier: [nf; 32], ..SpineObject::default() }
}

#[test]
fn keyless_vault_funds_finalizes_a_tip_and_pays_a_proven_outbox_payout_once() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x51, 3);
    let funder = funded(&mut env.svm, 5);
    send(&mut env.svm, &[ix_fund_zk_spine_vault(&funder.pubkey(), &vault, 2 * SOL)], &funder, &[&funder]);
    let vault_rent = env.svm.minimum_balance_for_rent_exemption(ZkSpineVault::LEN);
    assert_eq!(lamports(&env.svm, &vault), vault_rent + 5 * SOL);
    let v0 = env.vault(&vault);
    assert_eq!((v0.finalized_height, v0.pending_tip_seq, v0.outbox_liability), (0, 0, 0));
    assert_eq!(env.svm.get_account(&vault).unwrap().owner, program, "the program alone holds it");

    // The spine's block: one object lane paying out two outbox entries.
    let alice = Address::new_unique();
    let bob = Address::new_unique();
    let mut outbox = SpineOutbox::new(&vault);
    let pay_alice = OutboxPayout { recipient: alice.to_bytes(), amount_lamports: 1_250_000_000, payout_nonce: [0xA1; 32] };
    let pay_bob = OutboxPayout { recipient: bob.to_bytes(), amount_lamports: 500_000_000, payout_nonce: [0xB0; 32] };
    outbox.push(pay_alice).unwrap();
    outbox.push(pay_bob).unwrap();
    let mut nft = SpineNftTree::new();
    let object = SpineObject {
        vk_digest: [0x0B; 32],
        statements_root: [0x5B; 32],
        nullifier: [0x31; 32],
        payout_lamports: 1_750_000_000,
    };
    let block = honest_block(&v0, &mut nft, &[object, filler_with_nullifier(0x32)], &outbox.root());

    // A tip whose payouts the vault cannot cover is refused.
    let asserter = funded(&mut env.svm, 3);
    let greedy = SpineTipFields { payouts_total: 6 * SOL, ..block.fields };
    let greedy = SpineTipFields {
        tip_root: spine_tip_root(
            &greedy.prev_tip_root,
            1,
            &greedy.receipts_commitment,
            &greedy.lane_vk_commitment,
            &greedy.outbox_root,
            &greedy.nft_root,
            greedy.payouts_total,
        ),
        ..greedy
    };
    let e = send_err(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &greedy)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineTipInvalid);
    // So is a tip root that is not its fields' hash.
    let forged = SpineTipFields { tip_root: [0x77; 32], ..block.fields };
    let e = send_err(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &forged)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineTipInvalid);

    let tip = spine_tip_pda(&program, &vault, 1).0;
    let assert_cu = send(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &block.fields)], &asserter, &[&asserter]);
    println!("CU[assert_spine_tip]: {assert_cu}");
    let asserted_at = slot(&env.svm);
    assert_eq!(env.tip(&tip).bond_lamports, ASSERTER_BOND);
    assert_eq!(env.vault(&vault).pending_tip_seq, 1);
    // One pending tip at a time.
    let e = send_err(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 2, &block.fields)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineTipInvalid);

    // Not before the window has passed.
    let keeper = funded(&mut env.svm, 30);
    let fin = ix_finalize_spine_tip(&program, &vault, &tip, &asserter.pubkey());
    warp(&mut env.svm, asserted_at + WINDOW);
    expect(&send_err(&mut env.svm, &[fin.clone()], &keeper, &[&keeper]), DreggError::SpineWindow);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    let asserter_before = lamports(&env.svm, &asserter.pubkey());
    let tip_lamports = lamports(&env.svm, &tip);
    send(&mut env.svm, &[fin], &keeper, &[&keeper]);
    assert!(closed(&env.svm, &tip));
    assert_eq!(lamports(&env.svm, &asserter.pubkey()), asserter_before + tip_lamports, "bond and rent back");
    let v1 = env.vault(&vault);
    assert_eq!((v1.finalized_height, v1.finalized_tip_root), (1, block.fields.tip_root));
    assert_eq!((v1.finalized_outbox_root, v1.finalized_nft_root), (outbox.root(), block.fields.nft_root));
    assert_eq!((v1.pending_tip_seq, v1.outbox_liability), (0, 1_750_000_000));

    // Alice's payout, proven by a keeper who is neither Alice nor anyone with a key to the vault.
    let input = outbox.payout_witness(&program, 0, outbox.len()).unwrap();
    let claim = input.claim;
    let stage = env.prove_and_stage(&keeper, [0x11; 32], &input.witness, &input.public_words, claim.statements_root(&program.to_bytes()));
    let verifier = env.verifier;
    let keeper_key = keeper.pubkey();
    let claim_ix = |c: &OutboxPayoutClaim, stage: &Address| {
        [ix_compute_unit_limit(400_000), ix_claim_zk_spine_outbox(&program, &keeper_key, stage, &verifier, c)]
    };
    // The proof is for this payout only: another amount or recipient is refused, stage intact.
    for other in [
        OutboxPayoutClaim { amount_lamports: claim.amount_lamports + 1, ..claim },
        OutboxPayoutClaim { recipient: bob.to_bytes(), ..claim },
    ] {
        expect(&send_err(&mut env.svm, &claim_ix(&other, &stage), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    }
    // An outbox root the vault never finalized is refused before the verifier is touched.
    let unknown = OutboxPayoutClaim { outbox_root: [0x99; 32], ..claim };
    expect(&send_err(&mut env.svm, &claim_ix(&unknown, &stage), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    assert!(zk_stage_verified(&env.svm.get_account(&stage).unwrap().data));

    let vault_before = lamports(&env.svm, &vault);
    let claim_cu = send(&mut env.svm, &claim_ix(&claim, &stage), &keeper, &[&keeper]);
    println!("CU[claim_zk_spine_outbox, receipt by CPI]: {claim_cu}");
    assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
    assert_eq!(lamports(&env.svm, &vault), vault_before - 1_250_000_000);
    assert!(closed(&env.svm, &stage), "the claim consumes the proof stage");
    let nf = spine_payout_nf_pda(&program, &vault, &[0xA1; 32]).0;
    let rec = SpinePayoutRecord::unpack(&env.svm.get_account(&nf).unwrap().data).unwrap();
    assert_eq!((rec.recipient, rec.amount_lamports), (alice.to_bytes(), 1_250_000_000));
    let v2 = env.vault(&vault);
    assert_eq!((v2.outbox_liability, v2.total_paid_out), (500_000_000, 1_250_000_000));

    // A second, freshly verified proof of the same payout pays nothing.
    let stage2 = env.prove_and_stage(&keeper, [0x12; 32], &input.witness, &input.public_words, claim.statements_root(&program.to_bytes()));
    send_err(&mut env.svm, &claim_ix(&claim, &stage2), &keeper, &[&keeper]);
    assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
    assert_eq!(env.vault(&vault).outbox_liability, 500_000_000);
}

#[test]
fn an_honest_tip_answers_header_fold_gap_and_object_faults_and_takes_the_bonds() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x52, 4);
    let v0 = env.vault(&vault);

    // The object lane's proof: a pool-spend statement (here, a payout of an unrelated outbox).
    let side = Address::new_unique();
    let mut side_outbox = SpineOutbox::new(&side);
    side_outbox.push(OutboxPayout { recipient: [7; 32], amount_lamports: 1, payout_nonce: [8; 32] }).unwrap();
    let object_input = side_outbox.payout_witness(&program, 0, 1).unwrap();
    let object_stmt = object_input.claim.statements_root(&program.to_bytes());

    let mut outbox = SpineOutbox::new(&vault);
    outbox.push(OutboxPayout { recipient: [9; 32], amount_lamports: SOL, payout_nonce: [1; 32] }).unwrap();
    let object = SpineObject {
        vk_digest: POOL_SPEND_VK_DIGEST,
        statements_root: object_stmt,
        nullifier: [0x41; 32],
        payout_lamports: SOL,
    };
    let mut nft = SpineNftTree::new();
    let block = honest_block(&v0, &mut nft, &[object, filler_with_nullifier(0x40)], &outbox.root());
    let asserter = funded(&mut env.svm, 5);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &block.fields)], &asserter, &[&asserter]);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    let asserted_at = slot(&env.svm);

    // Four challengers, four faults: the fold, step 1 of the nullifier chain, lane 0's proof and
    // filler lane 1.
    let faults = [
        FaultKind::ReceiptHeaderFold,
        FaultKind::NullifierGapInsertion { step_idx: 1 },
        FaultKind::ObjectLaneProof { lane_idx: 0 },
        FaultKind::ObjectLaneProof { lane_idx: 1 },
    ];
    let challengers: Vec<Keypair> = faults.iter().map(|_| funded(&mut env.svm, 2)).collect();
    let mut before = Vec::new();
    for (c, f) in challengers.iter().zip(faults) {
        before.push(lamports(&env.svm, &c.pubkey()));
        send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c.pubkey(), &vault, &tip, f)], c, &[c]);
    }
    assert_eq!(env.tip(&tip).open_challenges, 4);
    // The same fault cannot be opened twice.
    let late = funded(&mut env.svm, 2);
    send_err(&mut env.svm, &[ix_challenge_spine_tip(&program, &late.pubkey(), &vault, &tip, faults[0])], &late, &[&late]);
    // An out-of-range fault is refused (lane 63 is the seal).
    let mut bad = ix_challenge_spine_tip(&program, &late.pubkey(), &vault, &tip, faults[2]);
    bad.data[2] = 63;
    send_err(&mut env.svm, &[bad], &late, &[&late]);

    let dispute = |i: usize| SpineDispute {
        vault,
        tip,
        fault: faults[i],
        asserter: asserter.pubkey(),
        challenger: challengers[i].pubkey(),
    };
    let a_key = asserter.pubkey();
    // Send an answer as the asserter and return what it gained by it.
    let answer = |env: &mut Env, ixs: &[Instruction]| -> (u64, i128) {
        let before = lamports(&env.svm, &a_key) as i128;
        let cu = send(&mut env.svm, ixs, &asserter, &[&asserter]);
        (cu, lamports(&env.svm, &a_key) as i128 - before)
    };
    let bond_gain = CHALLENGER_BOND as i128 - FEE as i128;

    // Fault 1: the 64 lanes, staged as evidence. A tampered copy does not answer it, nor does an
    // answer of another kind.
    let mut tampered = block.header_fold_evidence();
    tampered[128] ^= 1;
    let bad_ev = env.stage_evidence(&asserter, &tampered);
    let e = send_err(&mut env.svm, &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &asserter.pubkey(), &dispute(0), &bad_ev)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineResponseInvalid);
    let fold_ev = env.stage_evidence(&asserter, &block.header_fold_evidence());
    let e = send_err(&mut env.svm, &[ix_respond_spine_evidence(&program, &asserter.pubkey(), &dispute(2), &fold_ev)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineFaultInvalid);
    let (fold_cu, gain) = answer(&mut env, &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &a_key, &dispute(0), &fold_ev)]);
    assert_eq!(gain, bond_gain);
    println!("CU[respond_spine_header_fold, 64 lanes]: {fold_cu}");

    // Fault 2: step 1's lane openings and gap witness.
    let gap_ev = env.stage_evidence(&asserter, &block.nft_gap_evidence(1));
    let (gap_cu, gain) = answer(&mut env, &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &a_key, &dispute(1), &gap_ev)]);
    assert_eq!(gain, bond_gain);
    println!("CU[respond_spine_nft_gap, depth 32]: {gap_cu}");

    // Fault 3: lane 0's proof, staged by the asserter and consumed by the answer.
    let stage = env.prove_and_stage(&asserter, [0x21; 32], &object_input.witness, &object_input.public_words, object_stmt);
    let stage_rent = lamports(&env.svm, &stage) as i128;
    let verifier = env.verifier;
    let (obj_cu, gain) = answer(
        &mut env,
        &[ix_compute_unit_limit(400_000), ix_respond_spine_object_zk(&program, &a_key, &dispute(2), &stage, &verifier, &block.opening(0))],
    );
    assert_eq!(gain, bond_gain + stage_rent, "the bond, and the consumed stage's rent back");
    println!("CU[respond_spine_object_zk, receipt by CPI]: {obj_cu}");
    assert!(closed(&env.svm, &stage));
    // Filler lane 1 answers with its opening alone.
    let (_, gain) = answer(&mut env, &[ix_respond_spine_object_zk(&program, &a_key, &dispute(3), &stage, &verifier, &block.opening(1))]);
    assert_eq!(gain, bond_gain);

    for (i, c) in challengers.iter().enumerate() {
        assert!(closed(&env.svm, &spine_challenge_pda(&program, &tip, faults[i]).0));
        assert_eq!(lamports(&env.svm, &c.pubkey()), before[i] - FEE - CHALLENGER_BOND, "challenger {i} lost its bond, nothing else");
    }
    assert_eq!(env.tip(&tip).open_challenges, 0);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    send(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip, &asserter.pubkey())], &asserter, &[&asserter]);
    assert_eq!(env.vault(&vault).finalized_tip_root, block.fields.tip_root);
}

#[test]
fn a_tip_inflating_its_payouts_cannot_answer_and_is_slashed_ten_ninety() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x53, 6);
    let v0 = env.vault(&vault);
    let mut outbox = SpineOutbox::new(&vault);
    outbox.push(OutboxPayout { recipient: [3; 32], amount_lamports: SOL / 2, payout_nonce: [3; 32] }).unwrap();
    let object = SpineObject { vk_digest: [0x0C; 32], statements_root: [0x5C; 32], nullifier: [0x51; 32], payout_lamports: SOL / 2 };
    let honest = honest_block(&v0, &mut SpineNftTree::new(), &[object], &outbox.root());

    // The fraud: the same lanes, but five SOL of payouts declared on top. The tip root is the
    // hash of the inflated fields, so the tip is admitted.
    let mut f = honest.fields;
    f.payouts_total += 5 * SOL;
    f.tip_root = spine_tip_root(&f.prev_tip_root, 1, &f.receipts_commitment, &f.lane_vk_commitment, &f.outbox_root, &f.nft_root, f.payouts_total);
    let asserter = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &f)], &asserter, &[&asserter]);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    let asserted_at = slot(&env.svm);

    // A watcher challenges the fold; the asserter itself also opens a gap fault (which it could
    // answer, but a self-challenge buys it nothing).
    let watcher = funded(&mut env.svm, 2);
    let fold = FaultKind::ReceiptHeaderFold;
    let gap = FaultKind::NullifierGapInsertion { step_idx: 0 };
    let watcher_start = lamports(&env.svm, &watcher.pubkey());
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &watcher.pubkey(), &vault, &tip, fold)], &watcher, &[&watcher]);
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &asserter.pubkey(), &vault, &tip, gap)], &asserter, &[&asserter]);
    let fold_d = SpineDispute { vault, tip, fault: fold, asserter: asserter.pubkey(), challenger: watcher.pubkey() };
    let gap_d = SpineDispute { vault, tip, fault: gap, asserter: asserter.pubkey(), challenger: asserter.pubkey() };

    // The honest lanes do not add up to the inflated total: no answer exists.
    let ev = env.stage_evidence(&asserter, &honest.header_fold_evidence());
    let e = send_err(&mut env.svm, &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &asserter.pubkey(), &fold_d, &ev)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineResponseInvalid);

    // Neither finalize nor slash while the answer is still due.
    let keeper = funded(&mut env.svm, 2);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    expect(&send_err(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip, &asserter.pubkey())], &keeper, &[&keeper]), DreggError::SpineWindow);
    let deadline = asserted_at + WINDOW;
    warp(&mut env.svm, deadline);
    expect(&send_err(&mut env.svm, &[ix_slash_unanswered_spine_tip(&program, &fold_d)], &keeper, &[&keeper]), DreggError::SpineWindow);
    // Once the tip is not cancelled, a challenge cannot be closed for a refund.
    expect(&send_err(&mut env.svm, &[ix_close_spine_challenge(&program, &gap_d)], &keeper, &[&keeper]), DreggError::SpineTipInvalid);

    // After the deadline anyone slashes.
    warp(&mut env.svm, deadline + 1);
    let vault_before = lamports(&env.svm, &vault);
    let watcher_before = lamports(&env.svm, &watcher.pubkey());
    let challenge_lamports = lamports(&env.svm, &spine_challenge_pda(&program, &tip, fold).0);
    send(&mut env.svm, &[ix_slash_unanswered_spine_tip(&program, &fold_d)], &keeper, &[&keeper]);
    let (finder, to_vault) = spine_slash_split(ASSERTER_BOND);
    assert_eq!((finder, to_vault), (ASSERTER_BOND / 10, ASSERTER_BOND - ASSERTER_BOND / 10));
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault, "90% into the vault");
    assert_eq!(lamports(&env.svm, &watcher.pubkey()), watcher_before + finder + challenge_lamports, "10% + bond + rent");
    assert_eq!(lamports(&env.svm, &watcher.pubkey()), watcher_start - FEE + finder, "a watcher nets the finder share");
    let t = env.tip(&tip);
    assert_eq!((t.status, t.bond_lamports, t.open_challenges), (tip_status::CANCELLED, 0, 1));
    let v1 = env.vault(&vault);
    assert_eq!((v1.finalized_height, v1.pending_tip_seq, v1.outbox_liability), (0, 0, 0), "the bad tip never lands");
    assert_eq!(v1.total_slashed_in, to_vault);
    // A cancelled tip cannot be finalized, answered or slashed again.
    send_err(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip, &asserter.pubkey())], &keeper, &[&keeper]);
    send_err(&mut env.svm, &[ix_slash_unanswered_spine_tip(&program, &gap_d)], &keeper, &[&keeper]);

    // The self-challenge is refunded; the last refund closes the tip.
    send(&mut env.svm, &[ix_close_spine_challenge(&program, &gap_d)], &keeper, &[&keeper]);
    assert!(closed(&env.svm, &tip));

    // The honest block lands at the same height as tip number 2.
    let honest_asserter = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &honest_asserter.pubkey(), &vault, 2, &honest.fields)], &honest_asserter, &[&honest_asserter]);
    let tip2 = spine_tip_pda(&program, &vault, 2).0;
    let asserted2 = slot(&env.svm);
    warp(&mut env.svm, asserted2 + WINDOW + 1);
    send(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip2, &honest_asserter.pubkey())], &keeper, &[&keeper]);
    let v2 = env.vault(&vault);
    assert_eq!((v2.finalized_height, v2.finalized_tip_root, v2.outbox_liability), (1, honest.fields.tip_root, SOL / 2));
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault, "the vault is intact plus the slash");
}

#[test]
fn an_answer_at_the_deadline_reopens_the_window_and_other_challenges_stay_open() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x54, 4);
    let v0 = env.vault(&vault);
    let mut outbox = SpineOutbox::new(&vault);
    outbox.push(OutboxPayout { recipient: [5; 32], amount_lamports: SOL, payout_nonce: [5; 32] }).unwrap();
    let object = SpineObject { vk_digest: [0x0D; 32], statements_root: [0x5D; 32], nullifier: [0x61; 32], payout_lamports: SOL };
    let block = honest_block(&v0, &mut SpineNftTree::new(), &[object, filler_with_nullifier(0x60)], &outbox.root());
    let asserter = funded(&mut env.svm, 5);
    let a_key = asserter.pubkey();
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &a_key, &vault, 1, &block.fields)], &asserter, &[&asserter]);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    let t0 = slot(&env.svm);
    assert_eq!(env.tip(&tip).challenge_deadline_slot, t0 + WINDOW);

    let fold = FaultKind::ReceiptHeaderFold;
    let gap = FaultKind::NullifierGapInsertion { step_idx: 1 };
    let filler = FaultKind::ObjectLaneProof { lane_idx: 1 };
    let (c_fold, c_gap, c_filler) = (funded(&mut env.svm, 2), funded(&mut env.svm, 2), funded(&mut env.svm, 2));
    let dispute = |fault: FaultKind, c: &Keypair| SpineDispute { vault, tip, fault, asserter: a_key, challenger: c.pubkey() };
    let fold_ev = env.stage_evidence(&asserter, &block.header_fold_evidence());
    let gap_ev = env.stage_evidence(&asserter, &block.nft_gap_evidence(1));
    let keeper = funded(&mut env.svm, 2);
    let finalize = ix_finalize_spine_tip(&program, &vault, &tip, &a_key);

    // The fold is challenged at once; the gap step on the last slot of the window.
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c_fold.pubkey(), &vault, &tip, fold)], &c_fold, &[&c_fold]);
    warp(&mut env.svm, t0 + WINDOW);
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c_gap.pubkey(), &vault, &tip, gap)], &c_gap, &[&c_gap]);
    assert_eq!(env.tip(&tip).open_challenges, 2);

    // The fold is answered on its deadline, the window's last slot. The tip's challenge deadline
    // moves a full window past the answer; the gap challenge is still open.
    send(
        &mut env.svm,
        &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &a_key, &dispute(fold, &c_fold), &fold_ev)],
        &asserter,
        &[&asserter],
    );
    let t = env.tip(&tip);
    assert_eq!((t.open_challenges, t.challenge_deadline_slot), (1, t0 + 2 * WINDOW));
    assert!(!closed(&env.svm, &spine_challenge_pda(&program, &tip, gap).0), "answering one fault leaves the other open");

    // Past the original window: a new fault can still be opened against the answered tip, and
    // nothing finalizes while a challenge is open.
    warp(&mut env.svm, t0 + WINDOW + 1);
    expect(&send_err(&mut env.svm, &[finalize.clone()], &keeper, &[&keeper]), DreggError::SpineWindow);
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c_filler.pubkey(), &vault, &tip, filler)], &c_filler, &[&c_filler]);
    assert_eq!(env.tip(&tip).open_challenges, 2);
    let no_stage = Address::new_unique();
    let verifier = env.verifier;
    send(
        &mut env.svm,
        &[ix_respond_spine_object_zk(&program, &a_key, &dispute(filler, &c_filler), &no_stage, &verifier, &block.opening(1))],
        &asserter,
        &[&asserter],
    );
    let t = env.tip(&tip);
    assert_eq!((t.open_challenges, t.challenge_deadline_slot), (1, t0 + 2 * WINDOW + 1));

    // The gap challenge alone still holds the tip, after every deadline but its own answer's.
    warp(&mut env.svm, t0 + 2 * WINDOW);
    expect(&send_err(&mut env.svm, &[finalize.clone()], &keeper, &[&keeper]), DreggError::SpineWindow);
    send(
        &mut env.svm,
        &[ix_compute_unit_limit(400_000), ix_respond_spine_evidence(&program, &a_key, &dispute(gap, &c_gap), &gap_ev)],
        &asserter,
        &[&asserter],
    );
    let t = env.tip(&tip);
    assert_eq!((t.open_challenges, t.challenge_deadline_slot), (0, t0 + 3 * WINDOW));
    warp(&mut env.svm, t0 + 3 * WINDOW);
    expect(&send_err(&mut env.svm, &[finalize.clone()], &keeper, &[&keeper]), DreggError::SpineWindow);
    warp(&mut env.svm, t0 + 3 * WINDOW + 1);
    send(&mut env.svm, &[finalize], &keeper, &[&keeper]);
    assert_eq!(env.vault(&vault).finalized_tip_root, block.fields.tip_root);
}
