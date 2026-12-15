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
//!    challenges of other faults staying open and holding finalization until each is answered;
//! 5. the review's section 1.1 drain (one lane under a key the asserter froze itself, with a
//!    verified proof of exactly the lane's statement, an outbox paying the asserter the vault's
//!    whole balance): the object fault has no answer, the tip is slashed for its full value, and
//!    nothing leaves the vault.

use std::path::PathBuf;

use dreggference_sdk::pool_tab::{
    build_zk_tx_v1, ix_zk_freeze_vk, ix_zk_verify_crank_auto, zk_stage_packets_v1,
    zk_stage_pda, zk_stage_verified, zk_vk_frozen, zk_vk_packets_v1, zk_vk_pda,
    SOLANA_V1_TX_MAX_BYTES, zk_finish_stage, zk_stage_can_finish, ix_zk_close_stage,
};
use dreggference_sdk::spine_vault::{
    ix_assert_spine_tip, ix_challenge_spine_tip, ix_claim_zk_spine_outbox,
    ix_close_spine_challenge, ix_deposit_domain_inflow, ix_finalize_spine_tip,
    ix_finalize_spine_tip_with_domain_cap, ix_fund_zk_spine_vault, ix_init_zk_spine_vault,
    ix_respond_spine_evidence, ix_respond_spine_object_zk, ix_slash_unanswered_spine_tip,
    ixs_stage_spine_evidence, spine_challenge_pda, spine_evidence_account_len,
    spine_payout_nf_pda, spine_tip_pda, zk_spine_vault_pda, AdmittedLaneVks, OutboxPayout,
    SpineBlock, SpineDispute, SpineNftTree, SpineObject, SpineOutbox,
};
use dreggference_wire::anon_pool::zk_public_words;
use dreggference_wire::pool_spend::{
    pool_note, pool_spend_vk_payload, pool_spend_witness, QuadStep, SparseQuadPoolTree, POOL_QUAD_DEPTH,
    POOL_SPEND_VK_DIGEST,
};
use dreggference_wire::protocol::DreggError;
use dreggference_wire::spine_vault::{
    deterministic_seal_nullifier, lane_binding, outbox_rail, spine_slash_split, spine_tip_root,
    tip_status, FaultKind, InitSpineVaultArgs, OutboxPayoutClaim, SpineOutboxAppend,
    SpinePayoutRecord, SpineTipAssertion, SpineTipFields, SpineVaultRules, ZkSpineVault,
    MIN_SPINE_WINDOW_SLOTS,
};
use litesvm::LiteSVM;
use solana_address::Address;
use solana_clock::Clock;
use solana_instruction::Instruction;
use solana_keypair::Keypair;
use solana_signer::Signer;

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
        "../dreggference-program/target/deploy"
    };
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join(dir).join(name);
    assert!(p.exists(), "missing compiled SBF binary {}; build with cargo-build-sbf first", p.display());
    p
}

#[derive(Default, Debug)]
struct StageCost {
    packets: usize,
    signed_bytes: usize,
    max_packet: usize,
    cu: u64,
    peak_cu: u64,
}

fn signed(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> (solana_transaction::versioned::VersionedTransaction, usize) {
    svm.expire_blockhash();
    let tx = build_zk_tx_v1(ixs, &payer.pubkey(), signers, svm.latest_blockhash(), Some(1_400_000)).unwrap();
    let bytes = tx.message.serialize().len() + 64 * tx.signatures.len();
    assert!(bytes <= SOLANA_V1_TX_MAX_BYTES);
    (tx, bytes)
}

impl StageCost {
    fn send(&mut self, svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) {
        let (tx, bytes) = signed(svm, ixs, payer, signers);
        let meta = svm.send_transaction(tx)
            .unwrap_or_else(|e| panic!("packet {} failed: {:?}\n{}", self.packets, e.err, e.meta.logs.join("\n")));
        self.signed_bytes += bytes;
        self.max_packet = self.max_packet.max(bytes);
        self.packets += 1;
        self.cu += meta.compute_units_consumed;
        self.peak_cu = self.peak_cu.max(meta.compute_units_consumed);
    }
}

fn send(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> u64 {
    let mut cost = StageCost::default();
    cost.send(svm, ixs, payer, signers);
    cost.cu
}

fn send_err(svm: &mut LiteSVM, ixs: &[Instruction], payer: &Keypair, signers: &[&Keypair]) -> String {
    let (tx, _) = signed(svm, ixs, payer, signers);
    let failed = svm.send_transaction(tx).expect_err("expected the transaction to fail");
    format!("{:?}\n{}", failed.err, failed.meta.logs.join("\n"))
}

fn freeze_vk(svm: &mut LiteSVM, verifier: &Address, writer: &Keypair, salt: [u8;32], payload: &[u8]) -> Address {
    let mut cost = StageCost::default();
    let vk = zk_vk_pda(verifier, &writer.pubkey(), &salt);
    for packet in zk_vk_packets_v1(verifier, &writer.pubkey(), &salt, payload).unwrap() {
        cost.send(svm, &packet, writer, &[writer]);
    }
    let uploads = cost.packets;
    while !zk_vk_frozen(&svm.get_account(&vk).unwrap().data) {
        assert!(cost.packets - uploads < 64);
        cost.send(svm, &[ix_zk_freeze_vk(verifier, &writer.pubkey(), &salt)], writer, &[writer]);
    }
    println!("VK={} B through_first_freeze={uploads} {cost:?}", payload.len());
    vk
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
    vk: Option<Address>,
}

/// Register the pool-spend key only for tests that use it.
fn setup() -> Env {
    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program_from_file(program, deploy_so("dreggference_program.so")).unwrap();
    let verifier = Address::new_from_array([0xE7; 32]);
    svm.add_program_from_file(verifier, deploy_so("dsig_solana_sbf.so")).unwrap();
    warp(&mut svm, 100);
    Env { svm, program, verifier, vk: None }
}

impl Env {
    /// Prove `(witness, public_words)` under the pool-spend circuit, stage the proof as `writer`
    /// and crank to the final check. The stage's statements root must be `statements_root`.
    fn prove_and_stage(
        &mut self,
        writer: &Keypair,
        salt: [u8; 32],
        witness: &[u64],
        public_words: &[(u16, u64)],
        statements_root: [u8; 32],
    ) -> Address {
        let payload = pool_spend_vk_payload(POOL_SPEND_WPRG);
        let vk = *self.vk.get_or_insert_with(|| {
            let registrar = funded(&mut self.svm, 20);
            freeze_vk(&mut self.svm, &self.verifier, &registrar, [0x5A; 32], &payload)
        });
        let proved = dsig_solana_sbf::prover::prove_solana_slab(&payload, witness, public_words, &salt);
        assert_eq!(proved.vk_digest, POOL_SPEND_VK_DIGEST);
        assert_eq!(proved.statements_root, statements_root);
        self.stage_proved(writer, salt, &vk, &payload, &proved)
    }

    fn verify_separately(&mut self, stage: &Address) {
        let data = self.svm.get_account(stage).unwrap().data;
        if !zk_stage_verified(&data) {
            use dsig_solana_wire::wire::{STAGE_VK_DIGEST, STAGE_VK_KEY};
            let vk = Address::new_from_array(data[STAGE_VK_KEY..STAGE_VK_DIGEST].try_into().unwrap());
            let crank = ix_zk_verify_crank_auto(&self.verifier, &vk, stage, &data);
            let keeper = funded(&mut self.svm, 1);
            send(&mut self.svm, &[crank], &keeper, &[&keeper]);
        }
        assert!(zk_stage_verified(&self.svm.get_account(stage).unwrap().data));
    }

    fn replay_and_reclaim(&mut self, writer: &Keypair, stage: &Address, claim: Instruction) {
        self.verify_separately(stage);
        let data = self.svm.get_account(stage).unwrap().data;
        let packet = zk_finish_stage(&self.verifier, stage, &data, claim).unwrap();
        assert_eq!(packet.len(), 1, "already verified");
        send_err(&mut self.svm, &packet, writer, &[writer]);
        // Rejection after the verifier CPI rolls the close back. The
        // original writer can still reclaim the full temporary rent.
        assert_eq!(self.svm.get_account(stage).unwrap().data, data);
        let rent = lamports(&self.svm, stage);
        let before = lamports(&self.svm, &writer.pubkey());
        let close = ix_zk_close_stage(&self.verifier, &writer.pubkey(), stage);
        send(&mut self.svm, &[close], writer, &[writer]);
        assert!(closed(&self.svm, stage));
        assert_eq!(lamports(&self.svm, &writer.pubkey()), before + rent - FEE);
    }

    fn vault(&self, vault: &Address) -> ZkSpineVault {
        ZkSpineVault::unpack(&self.svm.get_account(vault).unwrap().data).unwrap()
    }

    fn tip(&self, tip: &Address) -> SpineTipAssertion {
        SpineTipAssertion::unpack(&self.svm.get_account(tip).unwrap().data).unwrap()
    }

    /// A vault whose outbox circuit is the pool-spend circuit, created by a throwaway key that
    /// keeps no rights, with `deposit_sol` in it, admitting [`admitted`]'s lane keys.
    fn open_vault(&mut self, spine_byte: u8, deposit_sol: u64) -> (Address, SpineVaultRules) {
        self.open_vault_with(spine_byte, deposit_sol, [0x62 ^ spine_byte; 32], &admitted())
    }

    /// [`Self::open_vault`] from agent state `genesis_agent` admitting `lane_keys`.
    fn open_vault_with(
        &mut self,
        spine_byte: u8,
        deposit_sol: u64,
        genesis_agent: [u8; 32],
        lane_keys: &AdmittedLaneVks,
    ) -> (Address, SpineVaultRules) {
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
            admitted_lane_vk_root: lane_keys.root(),
            genesis_agent_state_root: genesis_agent,
            outbox_rail: outbox_rail::POOL_QUAD,
        };
        let creator = funded(&mut self.svm, deposit_sol + 1);
        let init = ix_init_zk_spine_vault(
            &self.program,
            &creator.pubkey(),
            &InitSpineVaultArgs { rules, initial_deposit: deposit_sol * SOL },
        );
        send(&mut self.svm, &[init], &creator, &[&creator]);
        (zk_spine_vault_pda(&self.program, &rules).0, rules)
    }

    /// Stage `payload` in a fresh evidence account owned by `owner`.
    fn stage_evidence(&mut self, owner: &Keypair, payload: &[u8]) -> Address {
        let evidence = Keypair::new();
        let rent = self.svm.minimum_balance_for_rent_exemption(spine_evidence_account_len(payload));
        let txs = ixs_stage_spine_evidence(&self.program, &owner.pubkey(), &evidence.pubkey(), payload, rent);
        let mut cost = StageCost::default();
        for (i, ixs) in txs.iter().enumerate() {
            if i == 0 {
                cost.send(&mut self.svm, ixs, owner, &[owner, &evidence]);
            } else {
                cost.send(&mut self.svm, ixs, owner, &[owner]);
            }
        }
        println!("evidence={} B {cost:?}", payload.len());
        evidence.pubkey()
    }
}

/// The lane keys the suite's vaults admit: the pool-spend circuit (standing in for an agent's
/// lane circuit: its statement layout is the lane statement's) and three keys no proof is ever
/// made under.
fn admitted() -> AdmittedLaneVks {
    AdmittedLaneVks::new(&[POOL_SPEND_VK_DIGEST, [0x0B; 32], [0x0C; 32], [0x0D; 32]]).unwrap()
}

/// An honest block at the next height of the vault at `addr` (state `vault`) from `objects`,
/// appending their payouts to `outbox`.
fn honest_block(
    addr: &Address,
    vault: &ZkSpineVault,
    nft: &mut SpineNftTree,
    objects: &[SpineObject],
    outbox: &mut dyn SpineOutboxAppend,
) -> SpineBlock {
    let seal_nf = deterministic_seal_nullifier(&vault.finalized_tip_root, vault.finalized_height + 1);
    SpineBlock::build(&addr.to_bytes(), vault, objects, &seal_nf, nft, outbox).expect("a well-formed block")
}

/// A lane with no key: no payout, no nullifier, no agent step.
fn filler() -> SpineObject {
    SpineObject::default()
}

/// A keyed lane paying `amount` to `recipient` under nonce `[nonce; 32]`.
fn paying(vk: [u8; 32], nf: u8, recipient: &Address, amount: u64, nonce: u8) -> SpineObject {
    SpineObject {
        vk_digest: vk,
        nullifier: [nf; 32],
        post_agent_state: [nf ^ 0x80; 32],
        payout: Some(OutboxPayout { recipient: recipient.to_bytes(), amount_lamports: amount, payout_nonce: [nonce; 32] }),
    }
}

/// A one-note side tree whose root and note nullifier a pool-spend proof publishes as its first
/// two statement values: a lane under the pool-spend key whose agent step is `root -> nullifier`
/// is proved by it, with the lane's binding as the third value.
struct LaneProofTree {
    seed: [u8; 32],
    path: [QuadStep; POOL_QUAD_DEPTH],
    root: [u8; 32],
    nullifier: [u8; 32],
}

impl LaneProofTree {
    fn new(seed: [u8; 32]) -> Self {
        let mut t = SparseQuadPoolTree::new(POOL_QUAD_DEPTH).unwrap();
        let note = pool_note(&seed, &[0u8; 32]);
        t.insert(note.leaf).unwrap();
        let (path, root) = t.opening(0).unwrap();
        Self { seed, path: path.try_into().unwrap(), root, nullifier: note.nullifier }
    }

    /// The pool-spend witness and public words proving lane `i` of `block` under `rules`.
    fn lane_witness(&self, block: &SpineBlock, rules: &SpineVaultRules, i: usize) -> (Vec<u64>, Vec<(u16, u64)>) {
        let lane = &block.lanes[i];
        assert_eq!((lane.prev_agent_state, lane.post_agent_state), (self.root, self.nullifier));
        let binding = lane_binding(&block.vault, rules, lane);
        let witness = pool_spend_witness(&self.seed, &[0u8; 32], &self.path, &binding);
        let words = zk_public_words(&self.root, &self.nullifier, &binding).iter().enumerate().map(|(i, w)| (i as u16, *w)).collect();
        (witness, words)
    }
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

    // The spine's block: two object lanes, each paying one outbox entry.
    let alice = Address::new_unique();
    let bob = Address::new_unique();
    let mut outbox = SpineOutbox::new(&vault);
    let mut nft = SpineNftTree::new();
    let objects = [
        paying([0x0B; 32], 0x31, &alice, 1_250_000_000, 0xA1),
        paying([0x0B; 32], 0x33, &bob, 500_000_000, 0xB0),
        filler(),
    ];
    let block = honest_block(&vault, &v0, &mut nft, &objects, &mut outbox);
    assert_eq!((block.fields.payouts_total, block.fields.outbox_count), (1_750_000_000, 2));

    // A tip whose payouts the vault cannot cover is refused.
    let asserter = funded(&mut env.svm, 8);
    let mut greedy = SpineTipFields { payouts_total: 6 * SOL, ..block.fields };
    greedy.tip_root = spine_tip_root(&greedy);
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
    assert_eq!(env.tip(&tip).bond_lamports, 1_750_000_000, "the bond is the value the tip moves");
    assert_eq!(env.vault(&vault).pending_tip_seq, 1);
    // One pending tip at a time.
    let e = send_err(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 2, &block.fields)], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineTipInvalid);

    // Credit domain 1's pessimistic inflow cap (`H3` domain containment on optimistic tips)
    let dom1_funder = funded(&mut env.svm, 4);
    send(&mut env.svm, &[ix_deposit_domain_inflow(&program, &dom1_funder.pubkey(), &vault, 1, 2 * SOL)], &dom1_funder, &[&dom1_funder]);
    // Not before the window has passed.
    let keeper = funded(&mut env.svm, 30);
    let fin = ix_finalize_spine_tip_with_domain_cap(&program, &vault, &tip, &asserter.pubkey(), 1);
    warp(&mut env.svm, asserted_at + WINDOW);
    expect(&send_err(&mut env.svm, &[fin.clone()], &keeper, &[&keeper]), DreggError::SpineWindow);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    // Finalizing a paying optimistic tip WITHOUT domain_cap MUST be rejected (`H3`)!
    expect(
        &send_err(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip, &asserter.pubkey())], &keeper, &[&keeper]),
        DreggError::SpineDomainCapExceeded,
    );
    let asserter_before = lamports(&env.svm, &asserter.pubkey());
    let tip_lamports = lamports(&env.svm, &tip);
    send(&mut env.svm, &[fin], &keeper, &[&keeper]);
    assert!(closed(&env.svm, &tip));
    assert_eq!(lamports(&env.svm, &asserter.pubkey()), asserter_before + tip_lamports, "bond and rent back");
    let v1 = env.vault(&vault);
    assert_eq!((v1.finalized_height, v1.finalized_tip_root), (1, block.fields.tip_root));
    assert_eq!((v1.finalized_outbox_root, v1.finalized_nft_root), (outbox.root(), block.fields.nft_root));
    assert_eq!((v1.pending_tip_seq, v1.outbox_liability), (0, 1_750_000_000));
    assert_eq!((v1.finalized_agent_state_root, v1.finalized_outbox_count), (block.fields.agent_state_root, 2));

    // Alice's payout, proven by a keeper who is neither Alice nor anyone with a key to the vault.
    let input = outbox.payout_witness(&program, 0, outbox.len()).unwrap();
    let claim = input.claim;
    let stage = env.prove_and_stage(&keeper, [0x11; 32], &input.witness, &input.public_words, claim.statements_root(&program.to_bytes()));
    let verifier = env.verifier;
    let keeper_key = keeper.pubkey();
    let before_final = env.svm.get_account(&stage).unwrap().data;
    let claim_ix = |c: &OutboxPayoutClaim| {
        let consumer = ix_claim_zk_spine_outbox(&program, &keeper_key, &stage, &verifier, c);
        zk_finish_stage(&verifier, &stage, &before_final, consumer).unwrap()
    };
    // The proof is for this payout only: another amount or recipient is refused, stage intact.
    for other in [
        OutboxPayoutClaim { amount_lamports: claim.amount_lamports + 1, ..claim },
        OutboxPayoutClaim { recipient: bob.to_bytes(), ..claim },
    ] {
        expect(&send_err(&mut env.svm, &claim_ix(&other), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    }
    // An outbox root the vault never finalized is refused before the verifier is touched.
    let unknown = OutboxPayoutClaim { outbox_root: [0x99; 32], ..claim };
    expect(&send_err(&mut env.svm, &claim_ix(&unknown), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    assert_eq!(env.svm.get_account(&stage).unwrap().data, before_final);
    let vault_before = lamports(&env.svm, &vault);
    let packet = claim_ix(&claim);
    assert_eq!(packet.len(), 2, "final verification and CPI share a packet");
    let mut claim_cost = StageCost::default();
    claim_cost.send(&mut env.svm, &packet, &keeper, &[&keeper]);
    let claim_cu = claim_cost.cu;
    println!("final crank + claim: {claim_cost:?}");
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
    let replay = ix_claim_zk_spine_outbox(&program, &keeper_key, &stage2, &verifier, &claim);
    env.replay_and_reclaim(&keeper, &stage2, replay);
    assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
    assert_eq!(env.vault(&vault).outbox_liability, 500_000_000);

    let second = outbox.payout_witness(&program, 1, outbox.len()).unwrap();
    claim_sibling_and_replay(&mut env, &keeper, vault, vault_before, alice, bob, |env, replay| {
        let salt = if replay { 0x14 } else { 0x13 };
        let stage = env.prove_and_stage(
            &keeper, [salt; 32], &second.witness, &second.public_words,
            second.claim.statements_root(&program.to_bytes()),
        );
        (stage, ix_claim_zk_spine_outbox(&program, &keeper_key, &stage, &verifier, &second.claim))
    });
}

/// Both rails must settle the sibling independently and preserve the first payout's marker.
fn claim_sibling_and_replay(
    env: &mut Env,
    keeper: &Keypair,
    vault: Address,
    vault_before: u64,
    alice: Address,
    bob: Address,
    mut prepare: impl FnMut(&mut Env, bool) -> (Address, Instruction),
) {
    let nf = spine_payout_nf_pda(&env.program, &vault, &[0xA1; 32]).0;
    let alice_record = env.svm.get_account(&nf).unwrap().data;
    let bob_nf = spine_payout_nf_pda(&env.program, &vault, &[0xB0; 32]).0;
    assert_ne!(nf, bob_nf);
    assert!(env.svm.get_account(&bob_nf).is_none());
    for replay in [false, true] {
        let (stage, ix) = prepare(env, replay);
        if replay {
            env.replay_and_reclaim(keeper, &stage, ix);
        } else {
            let data = env.svm.get_account(&stage).unwrap().data;
            let packet = zk_finish_stage(&env.verifier, &stage, &data, ix).unwrap();
            StageCost::default().send(&mut env.svm, &packet, keeper, &[keeper]);
        }
        assert!(closed(&env.svm, &stage));
        assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
        assert_eq!(lamports(&env.svm, &bob), 500_000_000);
        assert_eq!(lamports(&env.svm, &vault), vault_before - 1_750_000_000);
        assert_eq!(env.svm.get_account(&nf).unwrap().data, alice_record);
        let rec = SpinePayoutRecord::unpack(&env.svm.get_account(&bob_nf).unwrap().data).unwrap();
        assert_eq!((rec.recipient, rec.amount_lamports), (bob.to_bytes(), 500_000_000));
        let v = env.vault(&vault);
        assert_eq!((v.outbox_liability, v.total_paid_out), (0, 1_750_000_000));
    }
}

#[test]
fn an_honest_tip_answers_header_fold_gap_and_object_faults_and_takes_the_bonds() {
    let mut env = setup();
    let program = env.program;
    // Lane 0's agent step is the side tree's `root -> nullifier`, so a real pool-spend proof
    // under the admitted pool-spend key carries exactly the lane's statement.
    let lp = LaneProofTree::new([0x5D; 32]);
    let (vault, rules) = env.open_vault_with(0x52, 4, lp.root, &admitted());
    let v0 = env.vault(&vault);
    let mut outbox = SpineOutbox::new(&vault);
    let object = SpineObject {
        vk_digest: POOL_SPEND_VK_DIGEST,
        nullifier: [0x41; 32],
        post_agent_state: lp.nullifier,
        payout: Some(OutboxPayout { recipient: [9; 32], amount_lamports: SOL, payout_nonce: [1; 32] }),
    };
    let mut nft = SpineNftTree::new();
    let block = honest_block(&vault, &v0, &mut nft, &[object, filler()], &mut outbox);
    let (object_witness, object_words) = lp.lane_witness(&block, &rules, 0);
    let object_stmt = block.lane_statement(&rules, 0);
    let asserter = funded(&mut env.svm, 5);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &block.fields)], &asserter, &[&asserter]);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    let asserted_at = slot(&env.svm);

    // Six challengers, six faults: the fold, step 1 of the nullifier chain, lane 0's proof,
    // filler lane 1, lane 0's outbox append and the seal's outbox step.
    let faults = [
        FaultKind::ReceiptHeaderFold,
        FaultKind::NullifierGapInsertion { step_idx: 1 },
        FaultKind::ObjectLaneProof { lane_idx: 0 },
        FaultKind::ObjectLaneProof { lane_idx: 1 },
        FaultKind::OutboxAppend { step_idx: 0 },
        FaultKind::OutboxAppend { step_idx: 63 },
    ];
    let challengers: Vec<Keypair> = faults.iter().map(|_| funded(&mut env.svm, 2)).collect();
    let mut before = Vec::new();
    for (c, f) in challengers.iter().zip(faults) {
        before.push(lamports(&env.svm, &c.pubkey()));
        send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c.pubkey(), &vault, &tip, f)], c, &[c]);
    }
    assert_eq!(env.tip(&tip).open_challenges, 6);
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
    tampered[224] ^= 1;
    let bad_ev = env.stage_evidence(&asserter, &tampered);
    let e = send_err(&mut env.svm, &[ix_respond_spine_evidence(&program, &asserter.pubkey(), &dispute(0), &bad_ev).unwrap()], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineResponseInvalid);
    let fold_ev = env.stage_evidence(&asserter, &block.header_fold_evidence());
    assert!(ix_respond_spine_evidence(&program, &a_key, &dispute(2), &fold_ev).is_none());
    // Bypass the SDK to retain the program's wrong-fault rejection control.
    let mut wrong = ix_respond_spine_evidence(&program, &a_key, &dispute(1), &fold_ev).unwrap();
    wrong.accounts[3].pubkey = spine_challenge_pda(&program, &tip, faults[2]).0;
    wrong.accounts[5].pubkey = challengers[2].pubkey();
    let e = send_err(&mut env.svm, &[wrong], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineFaultInvalid);
    let (fold_cu, gain) = answer(&mut env, &[ix_respond_spine_evidence(&program, &a_key, &dispute(0), &fold_ev).unwrap()]);
    assert_eq!(gain, bond_gain);
    println!("CU[respond_spine_header_fold, 64 lanes]: {fold_cu}");

    // Fault 2: step 1's lane openings and gap witness.
    let gap_ev = env.stage_evidence(&asserter, &block.nft_gap_evidence(1));
    let (gap_cu, gain) = answer(&mut env, &[ix_respond_spine_evidence(&program, &a_key, &dispute(1), &gap_ev).unwrap()]);
    assert_eq!(gain, bond_gain);
    println!("CU[respond_spine_nft_gap, depth 32]: {gap_cu}");

    // Fault 3: lane 0's proof, staged by the asserter and consumed by the answer. Without the
    // key's admission path the same answer is refused and the stage stays.
    let stage = env.prove_and_stage(&asserter, [0x21; 32], &object_witness, &object_words, object_stmt);
    env.verify_separately(&stage);
    let stage_rent = lamports(&env.svm, &stage) as i128;
    let verifier = env.verifier;
    let mut unadmitted = block.object_answer(0, &admitted());
    unadmitted.admit_path[0][0] ^= 1;
    let e = send_err(
        &mut env.svm,
        &[ix_respond_spine_object_zk(&program, &a_key, &dispute(2), &stage, &verifier, &unadmitted)],
        &asserter,
        &[&asserter],
    );
    expect(&e, DreggError::SpineResponseInvalid);
    assert!(zk_stage_verified(&env.svm.get_account(&stage).unwrap().data));
    let (obj_cu, gain) = answer(
        &mut env,
        &[ix_respond_spine_object_zk(&program, &a_key, &dispute(2), &stage, &verifier, &block.object_answer(0, &admitted()))],
    );
    assert_eq!(gain, bond_gain + stage_rent, "the bond, and the consumed stage's rent back");
    println!("CU[respond_spine_object_zk, receipt by CPI]: {obj_cu}");
    assert!(closed(&env.svm, &stage));
    // Filler lane 1 answers with its opening alone.
    let (_, gain) = answer(&mut env, &[ix_respond_spine_object_zk(&program, &a_key, &dispute(3), &stage, &verifier, &block.object_answer(1, &admitted()))]);
    assert_eq!(gain, bond_gain);

    // Fault 4: lane 0 appends exactly its payout to the empty outbox; the seal ends on the tip's.
    // The seal's no-op evidence does not answer the paying step.
    let seal_ev = env.stage_evidence(&asserter, &block.outbox_append_evidence(63));
    let e = send_err(&mut env.svm, &[ix_respond_spine_evidence(&program, &a_key, &dispute(4), &seal_ev).unwrap()], &asserter, &[&asserter]);
    expect(&e, DreggError::SpineResponseInvalid);
    let append_ev = env.stage_evidence(&asserter, &block.outbox_append_evidence(0));
    let (append_cu, gain) = answer(&mut env, &[ix_respond_spine_evidence(&program, &a_key, &dispute(4), &append_ev).unwrap()]);
    assert_eq!(gain, bond_gain);
    println!("CU[respond_spine_outbox_append, pool rail depth 10]: {append_cu}");
    let (_, gain) = answer(&mut env, &[ix_respond_spine_evidence(&program, &a_key, &dispute(5), &seal_ev).unwrap()]);
    assert_eq!(gain, bond_gain);

    for (i, c) in challengers.iter().enumerate() {
        assert!(closed(&env.svm, &spine_challenge_pda(&program, &tip, faults[i]).0));
        assert_eq!(lamports(&env.svm, &c.pubkey()), before[i] - FEE - CHALLENGER_BOND, "challenger {i} lost its bond, nothing else");
    }
    assert_eq!(env.tip(&tip).open_challenges, 0);
    let dom1_funder = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_deposit_domain_inflow(&program, &dom1_funder.pubkey(), &vault, 1, 2 * SOL)], &dom1_funder, &[&dom1_funder]);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    send(&mut env.svm, &[ix_finalize_spine_tip_with_domain_cap(&program, &vault, &tip, &asserter.pubkey(), 1)], &asserter, &[&asserter]);
    assert_eq!(env.vault(&vault).finalized_tip_root, block.fields.tip_root);
}

#[test]
fn a_tip_inflating_its_payouts_cannot_answer_and_is_slashed_ten_ninety() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x53, 6);
    let v0 = env.vault(&vault);
    let object = paying([0x0C; 32], 0x51, &Address::new_from_array([3; 32]), SOL / 2, 3);
    let honest = honest_block(&vault, &v0, &mut SpineNftTree::new(), &[object], &mut SpineOutbox::new(&vault));

    // The fraud: the same lanes, but five SOL of payouts declared on top. The tip root is the
    // hash of the inflated fields, so the tip is admitted, escrowing a bond of its full value.
    let mut f = honest.fields;
    f.payouts_total += 5 * SOL;
    f.tip_root = spine_tip_root(&f);
    let fraud_bond = f.payouts_total;
    let asserter = funded(&mut env.svm, 8);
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
    let e = send_err(&mut env.svm, &[ix_respond_spine_evidence(&program, &asserter.pubkey(), &fold_d, &ev).unwrap()], &asserter, &[&asserter]);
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
    let (finder, to_vault) = spine_slash_split(fraud_bond);
    assert_eq!((finder, to_vault), (fraud_bond / 10, fraud_bond - fraud_bond / 10));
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

    // The self-challenge left open on the cancelled tip forfeits its bond to the vault (only the
    // account's rent goes back); closing the last challenge closes the tip.
    let bond = env.vault(&vault).rules.challenger_bond_lamports;
    send(&mut env.svm, &[ix_close_spine_challenge(&program, &gap_d)], &keeper, &[&keeper]);
    assert!(closed(&env.svm, &tip));
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault + bond, "the open bond is forfeited");
    assert_eq!(env.vault(&vault).total_slashed_in, to_vault + bond);

    // The honest block lands at the same height as tip number 2.
    let dom1_funder = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_deposit_domain_inflow(&program, &dom1_funder.pubkey(), &vault, 1, SOL)], &dom1_funder, &[&dom1_funder]);
    let honest_asserter = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &honest_asserter.pubkey(), &vault, 2, &honest.fields)], &honest_asserter, &[&honest_asserter]);
    let tip2 = spine_tip_pda(&program, &vault, 2).0;
    let asserted2 = slot(&env.svm);
    warp(&mut env.svm, asserted2 + WINDOW + 1);
    send(&mut env.svm, &[ix_finalize_spine_tip_with_domain_cap(&program, &vault, &tip2, &honest_asserter.pubkey(), 1)], &keeper, &[&keeper]);
    let v2 = env.vault(&vault);
    assert_eq!((v2.finalized_height, v2.finalized_tip_root, v2.outbox_liability), (1, honest.fields.tip_root, SOL / 2));
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault + bond + SOL, "the vault is intact plus the slash and domain inflow");
}

#[test]
fn an_answer_at_the_deadline_reopens_the_window_and_other_challenges_stay_open() {
    let mut env = setup();
    let program = env.program;
    let (vault, _) = env.open_vault(0x54, 4);
    let v0 = env.vault(&vault);
    let object = paying([0x0D; 32], 0x61, &Address::new_from_array([5; 32]), SOL, 5);
    let block = honest_block(&vault, &v0, &mut SpineNftTree::new(), &[object, filler()], &mut SpineOutbox::new(&vault));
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
    let dom1_funder = funded(&mut env.svm, 3);
    send(&mut env.svm, &[ix_deposit_domain_inflow(&program, &dom1_funder.pubkey(), &vault, 1, 2 * SOL)], &dom1_funder, &[&dom1_funder]);
    let keeper = funded(&mut env.svm, 2);
    let finalize = ix_finalize_spine_tip_with_domain_cap(&program, &vault, &tip, &a_key, 1);

    // The fold is challenged at once; the gap step on the last slot of the window.
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c_fold.pubkey(), &vault, &tip, fold)], &c_fold, &[&c_fold]);
    warp(&mut env.svm, t0 + WINDOW);
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &c_gap.pubkey(), &vault, &tip, gap)], &c_gap, &[&c_gap]);
    assert_eq!(env.tip(&tip).open_challenges, 2);

    // The fold is answered on its deadline, the window's last slot. The tip's challenge deadline
    // moves a full window past the answer; the gap challenge is still open.
    send(
        &mut env.svm,
        &[ix_respond_spine_evidence(&program, &a_key, &dispute(fold, &c_fold), &fold_ev).unwrap()],
        &asserter,
        &[&asserter],
    );
    let t = env.tip(&tip);
    assert_eq!((t.open_challenges, t.challenge_deadline_slot), (1, t0 + 2 * WINDOW));
    assert!(!closed(&env.svm, &spine_challenge_pda(&program, &tip, gap).0), "answering one fault leaves the other open");
    // The answered fault can never be challenged again (GLM V-2).
    let again = funded(&mut env.svm, 2);
    let e = send_err(&mut env.svm, &[ix_challenge_spine_tip(&program, &again.pubkey(), &vault, &tip, fold)], &again, &[&again]);
    expect(&e, DreggError::SpineFaultInvalid);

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
        &[ix_respond_spine_object_zk(&program, &a_key, &dispute(filler, &c_filler), &no_stage, &verifier, &block.object_answer(1, &admitted()))],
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
        &[ix_respond_spine_evidence(&program, &a_key, &dispute(gap, &c_gap), &gap_ev).unwrap()],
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

// -------------------------------------------------------------------------------------------------
// The prefix-spine `SLBC` outbox rail
// -------------------------------------------------------------------------------------------------

impl Env {
    /// Stage `proved` (a proof under the frozen key `vk` with payload `vk_payload`) as `writer`
    /// and crank to the final check.
    fn stage_proved(
        &mut self,
        writer: &Keypair,
        salt: [u8; 32],
        vk: &Address,
        vk_payload: &[u8],
        proved: &dsig_solana_sbf::prover::ProvedSlab,
    ) -> Address {
        let tier = proved.security_tier;
        let tail = dsig_solana_sbf::wprg::VkView::parse(vk_payload).unwrap().wprg.scratch_tail_bytes_for_tier(tier);
        let (v, w) = (self.verifier, writer.pubkey());
        let stage = zk_stage_pda(&v, &w, &salt);
        let mut cost = StageCost::default();
        let packets = zk_stage_packets_v1(&v, &w, vk, &salt, &proved.statements_root, tier, &proved.proof_bytes, tail, 1).unwrap();
        for packet in &packets {
            cost.send(&mut self.svm, packet, writer, &[writer]);
        }
        let first = cost.packets;
        // A different fee payer can continue the writer's frozen proof.
        let keeper = funded(&mut self.svm, 1);
        loop {
            let account = self.svm.get_account(&stage).unwrap();
            if zk_stage_can_finish(&account.data) {
                println!("tier={tier} proof={} B stage={} B rent={} through_first={first} remaining={} {cost:?}",
                    proved.proof_bytes.len(), account.data.len(), account.lamports, cost.packets - first);
                return stage;
            }
            assert!(cost.packets - first < 400);
            let crank = ix_zk_verify_crank_auto(&v, vk, &stage, &account.data);
            cost.send(&mut self.svm, &[crank], &keeper, &[&keeper]);
        }
    }
}

/// A vault that pins the frozen key of the Lean prefix-spine circuit pays an outbox payout
/// proven under it, once, and takes neither another payout's statement nor a pool-rail claim.
#[test]
fn a_vault_on_the_prefix_spine_rail_pays_a_payout_proven_under_the_lean_slbc_circuit() {
    use dreggference_sdk::spine_vault::{ix_claim_zk_spine_outbox_slbc, SpineOutboxSlbc, OUTBOX_SPINE_SLBC};
    use dreggference_wire::spine_outbox::SpineOutboxClaim;
    use dsig_solana_sbf::prover::{encode_slbc_vk_payload_for_sbf, prove_slbc_for_sbf};

    let mut env = setup();
    let program = env.program;
    let (vk_payload, vk_digest) = encode_slbc_vk_payload_for_sbf(OUTBOX_SPINE_SLBC).expect("the circuit fits the SBF verifier");
    assert_eq!(vk_digest, dreggference_wire::spine_outbox::SPINE_OUTBOX_SLBC_VK_DIGEST);
    let registrar = funded(&mut env.svm, 40);
    let spine_vk = freeze_vk(&mut env.svm, &env.verifier, &registrar, [0x5B; 32], &vk_payload);

    let rules = SpineVaultRules {
        spine_id: [0x61; 32],
        agent_bushel_id: 0xC0FF_EE61,
        agent_instance_id: 1,
        verifier_program: env.verifier.to_bytes(),
        outbox_vk_digest: vk_digest,
        challenge_window_slots: WINDOW,
        asserter_bond_lamports: ASSERTER_BOND,
        challenger_bond_lamports: CHALLENGER_BOND,
        genesis_tip_root: [0x01; 32],
        admitted_lane_vk_root: admitted().root(),
        genesis_agent_state_root: [0x02; 32],
        outbox_rail: outbox_rail::PREFIX_SPINE_SLBC,
    };
    let creator = funded(&mut env.svm, 6);
    let init = ix_init_zk_spine_vault(&program, &creator.pubkey(), &InitSpineVaultArgs { rules, initial_deposit: 5 * SOL });
    send(&mut env.svm, &[init], &creator, &[&creator]);
    let vault = zk_spine_vault_pda(&program, &rules).0;
    let v0 = env.vault(&vault);

    let alice = Address::new_unique();
    let bob = Address::new_unique();
    let mut outbox = SpineOutboxSlbc::new(&vault);
    let mut nft = SpineNftTree::new();
    let objects = [
        paying([0x0B; 32], 0x31, &alice, 1_250_000_000, 0xA1),
        paying([0x0B; 32], 0x33, &bob, 500_000_000, 0xB0),
        filler(),
    ];
    let block = honest_block(&vault, &v0, &mut nft, &objects, &mut outbox);
    assert_eq!(outbox.len(), 2);

    let asserter = funded(&mut env.svm, 3);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &asserter.pubkey(), &vault, 1, &block.fields)], &asserter, &[&asserter]);
    let asserted_at = slot(&env.svm);
    let dom1_funder = funded(&mut env.svm, 4);
    send(&mut env.svm, &[ix_deposit_domain_inflow(&program, &dom1_funder.pubkey(), &vault, 1, 2 * SOL)], &dom1_funder, &[&dom1_funder]);
    let keeper = funded(&mut env.svm, 40);
    warp(&mut env.svm, asserted_at + WINDOW + 1);
    send(&mut env.svm, &[ix_finalize_spine_tip_with_domain_cap(&program, &vault, &tip, &asserter.pubkey(), 1)], &keeper, &[&keeper]);
    assert_eq!(env.vault(&vault).finalized_outbox_root, outbox.root());

    // Alice's payout under the Lean circuit.
    let input = outbox.payout_witness(&program, 0).unwrap();
    let claim = input.claim;
    let out = prove_slbc_for_sbf(OUTBOX_SPINE_SLBC, &[&input.witness], &[0x0B; 32]).expect("an honest payout proves");
    assert_eq!(out.proved.vk_digest, vk_digest);
    assert_eq!(out.proved.statements_root, claim.statements_root(&program.to_bytes()));
    let stage = env.stage_proved(&keeper, [0x31; 32], &spine_vk, &vk_payload, &out.proved);
    let verifier = env.verifier;
    let keeper_key = keeper.pubkey();
    let before_final = env.svm.get_account(&stage).unwrap().data;
    let claim_ix = |c: &SpineOutboxClaim| {
        let consumer = ix_claim_zk_spine_outbox_slbc(&program, &keeper_key, &stage, &verifier, c);
        zk_finish_stage(&verifier, &stage, &before_final, consumer).unwrap()
    };
    // The proof is for this payout: another amount, recipient or nonce is another statement.
    for other in [
        SpineOutboxClaim { amount_lamports: claim.amount_lamports + 1, ..claim },
        SpineOutboxClaim { recipient: bob.to_bytes(), ..claim },
        SpineOutboxClaim { payout_nonce: [0xB0; 32], ..claim },
    ] {
        expect(&send_err(&mut env.svm, &claim_ix(&other), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    }
    // A tree root the vault never finalized.
    let unknown = SpineOutboxClaim { outbox_root: [0x99; 50], ..claim };
    expect(&send_err(&mut env.svm, &claim_ix(&unknown), &keeper, &[&keeper]), DreggError::SpineUnprovenPayout);
    // The same payout claimed with the pool rail's body: the vault's rail fixes the body.
    let pool_rail = OutboxPayoutClaim {
        vault: claim.vault,
        outbox_root: outbox.root(),
        recipient: claim.recipient,
        amount_lamports: claim.amount_lamports,
        payout_nonce: claim.payout_nonce,
    };
    let pool_ix = [ix_claim_zk_spine_outbox(&program, &keeper_key, &stage, &verifier, &pool_rail)];
    expect(&send_err(&mut env.svm, &pool_ix, &keeper, &[&keeper]), DreggError::InvalidInstruction);
    assert_eq!(env.svm.get_account(&stage).unwrap().data, before_final);
    let vault_before = lamports(&env.svm, &vault);
    let packet = claim_ix(&claim);
    assert_eq!(packet.len(), 2, "final verification and CPI share a packet");
    let mut claim_cost = StageCost::default();
    claim_cost.send(&mut env.svm, &packet, &keeper, &[&keeper]);
    let claim_cu = claim_cost.cu;
    println!("final crank + claim: {claim_cost:?}");
    println!("CU[claim_zk_spine_outbox, prefix-spine SLBC rail]: {claim_cu}");
    assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
    assert_eq!(lamports(&env.svm, &vault), vault_before - 1_250_000_000);
    assert!(closed(&env.svm, &stage));
    let v2 = env.vault(&vault);
    assert_eq!((v2.outbox_liability, v2.total_paid_out), (500_000_000, 1_250_000_000));

    // A second, freshly verified proof of the same payout pays nothing.
    let again = prove_slbc_for_sbf(OUTBOX_SPINE_SLBC, &[&input.witness], &[0x0C; 32]).unwrap();
    let stage2 = env.stage_proved(&keeper, [0x32; 32], &spine_vk, &vk_payload, &again.proved);
    let replay = ix_claim_zk_spine_outbox_slbc(&program, &keeper_key, &stage2, &verifier, &claim);
    env.replay_and_reclaim(&keeper, &stage2, replay);
    assert_eq!(lamports(&env.svm, &alice), 1_250_000_000);
    assert_eq!(env.vault(&vault).outbox_liability, 500_000_000);

    let second = outbox.payout_witness(&program, 1).unwrap();
    claim_sibling_and_replay(&mut env, &keeper, vault, vault_before, alice, bob, |env, replay| {
        let (seed, salt) = if replay { (0x0E, 0x34) } else { (0x0D, 0x33) };
        let proof = prove_slbc_for_sbf(OUTBOX_SPINE_SLBC, &[&second.witness], &[seed; 32]).unwrap();
        assert_eq!(proof.proved.statements_root, second.claim.statements_root(&program.to_bytes()));
        let stage = env.stage_proved(&keeper, [salt; 32], &spine_vk, &vk_payload, &proof.proved);
        (stage, ix_claim_zk_spine_outbox_slbc(&program, &keeper_key, &stage, &verifier, &second.claim))
    });
}

// -------------------------------------------------------------------------------------------------
// Review 2026-12-08 section 1.1: the fabricated-tip drain
// -------------------------------------------------------------------------------------------------

/// The attack of section 1.1, run against the compiled program: the attacker freezes a verifying
/// key of its own in the permissionless verifier, asserts tip `1` with the correct
/// `prev_tip_root` and agent state, one lane under that key, `payouts_total` the vault's whole
/// spendable balance, and an outbox holding one note paying it all to the attacker. The block is
/// internally consistent (it answers the fold and outbox faults) and the attacker even holds a
/// verified proof of exactly the lane's statement under its key. The key is not in the vault's
/// admitted-key root, so the object fault has no answer: the tip is slashed for its full value
/// (the bond escrowed with it), it never finalizes, and no payout can name its outbox.
#[test]
fn a_self_keyed_self_paying_tip_cannot_answer_and_is_slashed_for_its_full_value() {
    let mut env = setup();
    let program = env.program;
    // The vault admits three keys; the pool-spend circuit is not one of them, so a copy of it the
    // attacker freezes under its own writer and salt is "a key the asserter made up".
    let lp = LaneProofTree::new([0xBA; 32]);
    let lane_keys = AdmittedLaneVks::new(&[[0x0B; 32], [0x0C; 32], [0x0D; 32]]).unwrap();
    let (vault, rules) = env.open_vault_with(0x55, 6, lp.root, &lane_keys);
    let v0 = env.vault(&vault);
    let attacker = funded(&mut env.svm, 20);
    let a_key = attacker.pubkey();
    let own_salt = [0xAA; 32];
    env.vk = Some(freeze_vk(&mut env.svm, &env.verifier, &attacker, own_salt, &pool_spend_vk_payload(POOL_SPEND_WPRG)));

    // The drain: everything spendable, to the attacker.
    let vault_rent = env.svm.minimum_balance_for_rent_exemption(ZkSpineVault::LEN);
    let spendable = lamports(&env.svm, &vault) - vault_rent;
    let mut outbox = SpineOutbox::new(&vault);
    let drain = SpineObject {
        vk_digest: POOL_SPEND_VK_DIGEST,
        nullifier: [0x71; 32],
        post_agent_state: lp.nullifier,
        payout: Some(OutboxPayout { recipient: a_key.to_bytes(), amount_lamports: spendable, payout_nonce: [0x7E; 32] }),
    };
    let block = honest_block(&vault, &v0, &mut SpineNftTree::new(), &[drain], &mut outbox);
    assert_eq!(block.fields.payouts_total, spendable);
    send(&mut env.svm, &[ix_assert_spine_tip(&program, &a_key, &vault, 1, &block.fields)], &attacker, &[&attacker]);
    let tip = spine_tip_pda(&program, &vault, 1).0;
    let asserted_at = slot(&env.svm);
    assert_eq!(env.tip(&tip).bond_lamports, spendable, "the bond is the value the tip moves");

    // A watcher names the lane's object proof.
    let watcher = funded(&mut env.svm, 2);
    let fault = FaultKind::ObjectLaneProof { lane_idx: 0 };
    send(&mut env.svm, &[ix_challenge_spine_tip(&program, &watcher.pubkey(), &vault, &tip, fault)], &watcher, &[&watcher]);
    let d = SpineDispute { vault, tip, fault, asserter: a_key, challenger: watcher.pubkey() };

    // The attacker's verified proof of exactly the lane's statement, under its own key.
    let (witness, words) = lp.lane_witness(&block, &rules, 0);
    let stmt = block.lane_statement(&rules, 0);
    let stage = env.prove_and_stage(&attacker, [0x7A; 32], &witness, &words, stmt);
    env.verify_separately(&stage);
    let verifier = env.verifier;
    // No admission path opens the key under the vault's root: not an empty one, not any admitted
    // key's slot.
    let mut answer = block.object_answer(0, &lane_keys);
    for (index, path) in std::iter::once((0u8, answer.admit_path)).chain(
        [[0x0B; 32], [0x0C; 32], [0x0D; 32]].iter().map(|k| lane_keys.path(k).unwrap()),
    ) {
        answer.admit_index = index;
        answer.admit_path = path;
        let e = send_err(
            &mut env.svm,
            &[ix_respond_spine_object_zk(&program, &a_key, &d, &stage, &verifier, &answer)],
            &attacker,
            &[&attacker],
        );
        expect(&e, DreggError::SpineResponseInvalid);
    }
    assert!(zk_stage_verified(&env.svm.get_account(&stage).unwrap().data), "the proof was never consumed");

    // The window ends unanswered; finalization is refused and anyone slashes.
    let keeper = funded(&mut env.svm, 2);
    warp(&mut env.svm, asserted_at + 2 * WINDOW + 2);
    expect(&send_err(&mut env.svm, &[ix_finalize_spine_tip(&program, &vault, &tip, &a_key)], &keeper, &[&keeper]), DreggError::SpineWindow);
    let vault_before = lamports(&env.svm, &vault);
    send(&mut env.svm, &[ix_slash_unanswered_spine_tip(&program, &d)], &keeper, &[&keeper]);
    let (_, to_vault) = spine_slash_split(spendable);
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault, "90% of the full-value bond into the vault");
    let v1 = env.vault(&vault);
    assert_eq!((v1.finalized_height, v1.outbox_liability, v1.pending_tip_seq), (0, 0, 0));
    assert!(!v1.knows_outbox_root(&block.fields.outbox_root), "no payout can name the attacker's outbox");

    // A claim of the attacker's note names a root the vault never finalized: refused before any
    // proof stage is read.
    let input = outbox.payout_witness(&program, 0, 1).unwrap();
    let e = send_err(
        &mut env.svm,
        &[ix_claim_zk_spine_outbox(&program, &a_key, &Address::new_unique(), &verifier, &input.claim)],
        &attacker,
        &[&attacker],
    );
    expect(&e, DreggError::SpineUnprovenPayout);
    assert_eq!(lamports(&env.svm, &vault), vault_before + to_vault);
}
