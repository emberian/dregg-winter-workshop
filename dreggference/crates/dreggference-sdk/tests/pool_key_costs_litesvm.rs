// SPDX-License-Identifier: AGPL-3.0-or-later
//! What it costs to verify one proof under each of the five keys a Solana pool registers
//! (`dreggference-node` `pool_deployment::Registration::key`: Fill, JoinSplit, Spend and PayWord
//! at pool depth 12, Association at POI depth 6), at each tier a pool may ask for.
//!
//! Each test deploys only the verifier program (`dsig_solana_sbf.so`, `DSIG_SOLANA_SBF_SO`),
//! uploads and freezes the key, stages the proof in signed v1 packets ([`zk_stage_packets_v1`], or
//! [`zk_batch_packets_v1`] for a batch; the last packet carries one fixed crank) and sends the SDK's
//! counted crank ([`ix_zk_verify_crank_auto`]) until the stage is verified; with
//! `POOL_KEY_CRANK=fixed` it sends the fixed schedule instead (two sub-steps at the constant and
//! inner-final steps, one elsewhere). It prints the staged costs (`KEYSTAGE`), one line per crank
//! (`crank step=.. cu=..`) and one summary line per key:
//!
//! `KEYCOST name=.. form=.. tier=.. crank=.. key_bytes=.. key_lamports=.. key_txs=.. key_cu=.. proof=..
//! stage_txs=.. stage_cu=.. cranks=.. crank_cu=.. verify_txs=.. verify_cu=.. peak_crank_cu=..`
//!
//! `verify_*` counts the stage packets and the cranks (key upload excluded: it is `key_*`).
//! With `DREGG_STAGE_DUMP=<dir>` every staged proof is also written to
//! `<dir>/<name>-<form>-<first 8 bytes of the statements root>/` (vk.bin, proof.bin, stage.txt) so a local
//! validator can stage and crank the same bytes.
//!
//! [`measure`] takes one key form: its payload, the digest the pool pins for it and one proof
//! under it. The summary names the form from the payload (`flat`: every Keccak call inline, WPRG;
//! `banked`: Keccak calls in a `UniformRowBlock` bank, SLBC).

use std::path::PathBuf;

use dreggference_sdk::pool_tab::{
    ix_zk_freeze_vk, ix_zk_verify_crank, ix_zk_verify_crank_auto, zk_batch_packets_v1, zk_stage_packets_v1, zk_stage_pda,
    zk_stage_verified, zk_vk_frozen, zk_vk_packets_v1, zk_vk_pda,
};
use dreggference_wire::pool5::{
    pool5_owner_root, pool5_pk_prf, pool5_scope, DrgPool5Note, SparsePool5Tree, POOL5_QUAD_DEPTH,
};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::prover::ProvedSlab;
use dsig_solana_wire::slab::{STEP_INNER_FINAL, STEP_OUTER_CONST};
use dsig_solana_wire::wire::{STAGE_CRANK_STEP, VK_DIGEST, VK_PHASE};
use dsig_solana_wire::wprg::VkView;
use litesvm::LiteSVM;
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;

#[path = "support/v1.rs"]
mod v1;
use v1::Cost;

const SOL: u64 = 1_000_000_000;
/// `Registration::key` depths: the pool tree and the association tree.
const POOL_DEPTH: usize = POOL5_QUAD_DEPTH;
const POI_DEPTH: usize = 6;
const TIERS: [SolanaSecurityTier; 2] = [SolanaSecurityTier::Everyday80, SolanaSecurityTier::Standard128];
/// More cranks than any key needs; a stage that has not verified by then is a failure.
const CRANK_CAP: usize = 400;

fn verifier_so() -> PathBuf {
    if let Some(p) = std::env::var_os("DSIG_SOLANA_SBF_SO") {
        return PathBuf::from(p);
    }
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../dsig-v2/crates/dsig-solana-sbf/target/deploy/dsig_solana_sbf.so");
    assert!(p.exists(), "missing dsig_solana_sbf.so; build it with cargo-build-sbf or set DSIG_SOLANA_SBF_SO");
    p
}

fn entropy() -> [u8; 32] {
    let mut e = [0u8; 32];
    dsig_field::rng::XofRng::from_os().unwrap().fill(&mut e);
    e
}

/// The layout of `dump_stage` in `pool5_payword102_and_relayer_litesvm.rs`, in `<dir>/<label>-<root>/`
/// and with the batch count.
fn dump_stage(label: &str, vk_payload: &[u8], statements_root: &[u8; 32], tier: u8, proof: &[u8], count: usize) {
    let Some(dir) = std::env::var_os("DREGG_STAGE_DUMP") else { return };
    let hex: String = statements_root.iter().map(|b| format!("{b:02x}")).collect();
    let dir = PathBuf::from(dir).join(format!("{label}-{}", &hex[..16]));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("vk.bin"), vk_payload).unwrap();
    std::fs::write(dir.join("proof.bin"), proof).unwrap();
    std::fs::write(dir.join("stage.txt"), format!("{hex} {tier} {count}\n")).unwrap();
    eprintln!("stage dump {}", dir.display());
}

/// Upload, freeze, stage and crank one proof under one key form; print and return its costs.
/// `batch` holds each statement's public words when the proof is a batch of several (staged with
/// [`zk_batch_packets_v1`]); it is empty for a single statement.
fn measure(name: &str, payload: &[u8], pin: [u8; 32], proved: &ProvedSlab, batch: &[Vec<(u16, u64)>]) -> Cost {
    let tier = proved.security_tier;
    let view = VkView::parse(payload).unwrap();
    let tail = view.wprg.scratch_tail_bytes_for_tier(tier);
    let form = if view.slbc.is_some() { "banked" } else { "flat" };
    let mut svm = LiteSVM::new();
    let verifier = Address::new_from_array([0xE9; 32]);
    svm.add_program_from_file(verifier, verifier_so()).unwrap();
    let writer = Keypair::new();
    svm.airdrop(&writer.pubkey(), 1_000 * SOL).unwrap();

    // The key, reported apart from the verification.
    let vk_salt = [0xD1; 32];
    let vk = zk_vk_pda(&verifier, &writer.pubkey(), &vk_salt);
    let mut key = Cost::default();
    for ixs in zk_vk_packets_v1(&verifier, &writer.pubkey(), &vk_salt, payload).expect("key packet plan") {
        key.send(&mut svm, &writer, &ixs);
    }
    for _ in 0..64 {
        if zk_vk_frozen(&svm.get_account(&vk).unwrap().data) {
            break;
        }
        key.send(&mut svm, &writer, &[ix_zk_freeze_vk(&verifier, &writer.pubkey(), &vk_salt)]);
    }
    let account = svm.get_account(&vk).unwrap();
    assert!(zk_vk_frozen(&account.data), "{name} {form}: key frozen");
    let frozen: [u8; 32] = account.data[VK_DIGEST..VK_PHASE].try_into().unwrap();
    assert_eq!(frozen, proved.vk_digest, "{name} {form}: the proof is under the frozen key");
    eprintln!(
        "KEYPIN name={name} form={form} frozen_digest_is_pool_pin={}",
        frozen == pin
    );

    // Stage and crank.
    let salt = [0xE1; 32];
    let stage = zk_stage_pda(&verifier, &writer.pubkey(), &salt);
    let packets = if batch.is_empty() {
        zk_stage_packets_v1(
            &verifier, &writer.pubkey(), &vk, &salt, &proved.statements_root, tier,
            &proved.proof_bytes, tail, 1,
        )
    } else {
        let expected: Vec<&[(u16, u64)]> = batch.iter().map(Vec::as_slice).collect();
        zk_batch_packets_v1(&verifier, &writer.pubkey(), &vk, &salt, &expected, tier, &proved.proof_bytes, tail, 1)
    }
    .expect("stage packet plan");
    dump_stage(&format!("{name}-{form}"), payload, &proved.statements_root, tier, &proved.proof_bytes, batch.len().max(1));
    let mut staged = Cost::default();
    for ixs in &packets {
        staged.send(&mut svm, &writer, ixs);
    }
    let fixed = std::env::var("POOL_KEY_CRANK").is_ok_and(|v| v == "fixed");
    let crank = if fixed { "fixed" } else { "counted" };
    println!(
        "KEYSTAGE name={name} form={form} tier={tier} key_bytes={} key_lamports={} key_txs={} key_cu={} proof={} stage_txs={} stage_cu={}",
        payload.len(), account.lamports, key.packets, key.cu, proved.proof_bytes.len(), staged.packets, staged.cu,
    );
    let mut cranks = Cost::default();
    while !zk_stage_verified(&svm.get_account(&stage).unwrap().data) {
        assert!(cranks.packets < CRANK_CAP, "{name} {form}: not verified after {CRANK_CAP} cranks");
        let step = svm.get_account(&stage).unwrap().data[STAGE_CRANK_STEP];
        let ix = if fixed {
            let steps = if matches!(step, STEP_OUTER_CONST | STEP_INNER_FINAL) { 2 } else { 1 };
            ix_zk_verify_crank(&verifier, &vk, &stage, steps, None)
        } else {
            ix_zk_verify_crank_auto(&verifier, &vk, &stage)
        };
        let cu = cranks.send(&mut svm, &writer, &[ix]);
        eprintln!("crank step={step} cu={cu}");
    }
    let mut verify = staged;
    verify += cranks;
    println!(
        "KEYCOST name={name} form={form} tier={tier} crank={crank} key_bytes={} key_lamports={} key_txs={} key_cu={} proof={} \
         stage_txs={} stage_cu={} cranks={} crank_cu={} verify_txs={} verify_cu={} peak_crank_cu={}",
        payload.len(), account.lamports, key.packets, key.cu, proved.proof_bytes.len(),
        staged.packets, staged.cu, cranks.packets, cranks.cu, verify.packets, verify.cu, cranks.peak,
    );
    verify
}

// -------------------------------------------------------------------------------------------------
// Fill (`coreceipt_fill_d12_vk`)
// -------------------------------------------------------------------------------------------------

fn fill_witness() -> dreggference_wire::coreceipt_flash::CoReceiptFillWitness {
    use dreggference_wire::coreceipt_flash::*;
    let (sk, guard) = ([0x11; 32], [0x22; 32]);
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let terms = ShieldedCoReceiptTerms {
        sell_mint: [0x01; 32],
        buy_mint: [0x02; 32],
        total_sell: 1_000,
        start_min_buy: 2_000,
        end_min_buy: 1_500,
        auction_start_slot: 100,
        auction_end_slot: 200,
        expiry_slot: 300,
        min_lot: 100,
        receive_precommit: owner,
        owner_root: owner,
        predicate_vk_digest: [0x0C; 32],
        linked_context_digest: [0x0D; 32],
        nonce: [0x0E; 32],
    };
    let fill_secret = [0x77; 32];
    let note_in = terms.initial_note(&fill_secret, [0x42; 24]);
    let mut tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
    tree.insert([0x11; 32]).unwrap();
    let (idx, root) = tree.insert(note_in.commitment()).unwrap();
    CoReceiptFillWitness {
        depth: POOL_DEPTH,
        pool_root: root,
        pool_scope: pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0xCC; 32]),
        action_mode: CORECEIPT_ACTION_FILL,
        note_in,
        leaf_idx: u64::from(idx),
        maker_owner_root: owner,
        sk_spend: [0; 32],
        guardian_policy_root: [0; 32],
        fill_secret,
        path: tree.opening(idx).unwrap().0,
        out_amount: 400,
        refund_salt: [0; 24],
        buy_mint: terms.buy_mint,
        min_buy_required: 700,
        buy_delivered: 720,
        receive_precommit: terms.receive_precommit,
        bus_link: Some(CoReceiptBusLinkWitness { schema_id: SCHEMA_CORECEIPT_FILL_V1, bus_salt: [0x9A; 32] }),
        binding: [0xEE; 32],
    }
}

/// The registered Fill key (`coreceipt_fill_d12_vk`) and one proof under it. A banked key is
/// proved by `prove_coreceipt_fill`, which moves the flat trace with the bank map; the flat key
/// (above the single-hash limit, so its frozen digest is the SBF one) by the SBF batch prover on
/// the flat trace.
fn fill_key(tier: SolanaSecurityTier) -> (&'static [u8], [u8; 32], ProvedSlab) {
    use dreggference_wire::coreceipt_flash::*;
    let (payload, pin) = coreceipt_fill_d12_vk();
    let wit = fill_witness();
    if VkView::parse(payload).unwrap().slbc.is_some() {
        let (_, proved) = prove_coreceipt_fill(&wit, tier, &entropy()).unwrap();
        return (payload, *pin, proved);
    }
    let (stmt, trace) = synthesize_coreceipt_fill_witness(&wit).unwrap();
    let words: Vec<(u16, u64)> =
        stmt.public_words().into_iter().enumerate().map(|(i, w)| (i as u16, w)).collect();
    let proved = dsig_solana_wire::prover::prove_solana_slab_batch_for_sbf(
        payload, &[&trace], &[&words], tier, &entropy(),
    );
    assert_eq!(proved.statements_root, stmt.statements_root());
    (payload, *pin, proved)
}

#[test]
fn fill_d12_cost() {
    for tier in TIERS {
        let (payload, pin, proved) = fill_key(tier);
        measure("fill", payload, pin, &proved, &[]);
    }
}

// -------------------------------------------------------------------------------------------------
// JoinSplit (`pool5_joinsplit_sbf_vk(depth, form)`)
// -------------------------------------------------------------------------------------------------

fn joinsplit(form: dreggference_wire::pool5_joinsplit::Pool5JoinSplitForm, tier: SolanaSecurityTier) -> (&'static [u8], [u8; 32], ProvedSlab) {
    use dreggference_wire::pool5_joinsplit::*;
    let (payload, pin) = pool5_joinsplit_sbf_vk(POOL_DEPTH, form).unwrap();
    let (sk, guard, asset) = ([0x41u8; 32], [0x52u8; 32], [0x07; 32]);
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let scope = pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0x71; 32]);
    let mut tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
    let notes = [
        DrgPool5Note::standard(asset, 700, owner, [0x11; 24]),
        DrgPool5Note::standard(asset, 500, owner, [0x22; 24]),
    ];
    let idx0 = tree.insert(notes[0].commitment()).unwrap().0;
    let (idx1, root) = tree.insert(notes[1].commitment()).unwrap();
    let input = |i: usize, idx: u32| Pool5JoinSplitInput {
        is_dummy: false,
        sk_spend: sk,
        guardian_policy_root: guard,
        note: notes[i],
        leaf_idx: u64::from(idx),
        path: tree.opening(idx).unwrap().0,
        bus_salt: [0xB1 + i as u8; 32],
    };
    let wit = Pool5JoinSplitWitness {
        depth: POOL_DEPTH,
        pool_root: root,
        pool_scope: scope,
        tx_asset_id: asset,
        inputs: [input(0, idx0), input(1, idx1)],
        out_note0: DrgPool5Note::standard(asset, 600, owner, [0x33; 24]),
        out_note1: DrgPool5Note::standard(asset, 500, owner, [0x44; 24]),
        relayer_terms: Pool5JoinSplitRelayerTerms {
            recipient: [0x30; 32],
            relayer: [0x31; 32],
            relayer_fee: 20,
            public_withdraw_amount: 80,
            target_chain_scope: scope,
            memo_hash: [0x40; 32],
        },
    };
    let (_, _, proved) = prove_pool5_joinsplit_sbf(&wit, form, tier, &entropy()).unwrap();
    (payload, pin, proved)
}

/// The registered JoinSplit form (`POOL5_JOINSPLIT_SOLANA_FORM`).
#[test]
fn joinsplit_d12_cost() {
    use dreggference_wire::pool5_joinsplit::POOL5_JOINSPLIT_SOLANA_FORM as FORM;
    for tier in TIERS {
        let (payload, pin, proved) = joinsplit(FORM, tier);
        measure("joinsplit", payload, pin, &proved, &[]);
    }
}

/// The flat JoinSplit, for comparison with the registered banked form.
#[test]
fn joinsplit_d12_flat_cost() {
    use dreggference_wire::pool5_joinsplit::Pool5JoinSplitForm::Flat;
    for tier in TIERS {
        let (payload, pin, proved) = joinsplit(Flat, tier);
        measure("joinsplit", payload, pin, &proved, &[]);
    }
}

// -------------------------------------------------------------------------------------------------
// Spend (`pool5_spend_d12_vk`)
// -------------------------------------------------------------------------------------------------

fn spend_witness() -> dreggference_wire::pool5::Pool5SpendWitness {
    use dreggference_wire::pool5::{Pool5InputWitness, Pool5SpendWitness};
    let (sk, guard, asset) = ([0x61u8; 32], [0x62u8; 32], [0x07; 32]);
    let owner = pool5_owner_root(&pool5_pk_prf(&sk), &guard);
    let note = DrgPool5Note::standard(asset, 1_000, owner, [0x63; 24]);
    let mut tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
    tree.insert([0x11; 32]).unwrap();
    let (idx, root) = tree.insert(note.commitment()).unwrap();
    let input = |note, is_dummy, idx: u32| Pool5InputWitness {
        note,
        is_dummy,
        leaf_idx: u64::from(idx),
        sk_spend: sk,
        guardian_policy_root: guard,
        path: tree.opening(idx).unwrap().0,
    };
    Pool5SpendWitness {
        depth: POOL_DEPTH,
        pool_root: root,
        pool_scope: pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0x61; 32]),
        tx_asset_id: asset,
        in_notes: [
            input(note, false, idx),
            input(DrgPool5Note::standard(asset, 0, owner, [0x5A; 24]), true, 0),
        ],
        out_notes: [
            DrgPool5Note::standard(asset, 600, owner, [0xD2; 24]),
            DrgPool5Note::standard(asset, 0, owner, [0xD3; 24]),
            DrgPool5Note::standard(asset, 0, owner, [0xD4; 24]),
        ],
        pub_out: 400,
        reveal_pub_asset_when_zero: false,
        binding: [0x5B; 32],
    }
}

/// The registered Spend key (`pool5_spend_vk(ProductionD12)`) and one proof under it.
fn spend_key(tier: SolanaSecurityTier) -> (&'static [u8], [u8; 32], ProvedSlab) {
    use panzk_passkey_wasm::pool5::{pool5_spend_vk, Pool5DepthMode};
    let (payload, pin) = pool5_spend_vk(Pool5DepthMode::ProductionD12);
    assert_eq!(payload, &dreggference_wire::pool5::pool5_spend_d12_vk().0, "registered key = prover key");
    let (_, proved) = dreggference_sdk::pool5_ledger::prove_spend_sbf(&spend_witness(), tier).unwrap();
    (payload, *pin, proved)
}

#[test]
fn spend_d12_cost() {
    for tier in TIERS {
        let (payload, pin, proved) = spend_key(tier);
        measure("spend", payload, pin, &proved, &[]);
    }
}

// -------------------------------------------------------------------------------------------------
// PayWord (`pool5_payword_d12_vk`)
// -------------------------------------------------------------------------------------------------

fn payword_witness() -> dreggference_wire::pool5_payword::Pool5PayWordSettleWitness {
    use dreggference_wire::pool5_payword::*;
    let (payer_sk, payer_guard) = ([0x41u8; 32], [0x31u8; 32]);
    let (payee_sk, payee_guard) = ([0x42u8; 32], [0x32u8; 32]);
    let payer_owner = pool5_owner_root(&pool5_pk_prf(&payer_sk), &payer_guard);
    let payee_owner = pool5_owner_root(&pool5_pk_prf(&payee_sk), &payee_guard);
    let scope = pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0x81; 32]);
    let mut payer = ShieldedPayWordPayer::new([0x71; 32], scope, 12, 1_000, 500, payee_owner, payer_owner).unwrap();
    let terms = *payer.terms();
    let mut verifier = ShieldedPayWordVerifier::new(terms, scope, 16).unwrap();
    for t in 1..=5 {
        verifier.verify_wire_tick(&payer.issue_tick(t).unwrap().to_wire_bytes()).unwrap();
    }
    let chan_secret = [0x72; 32];
    let chan_note = terms.channel_note([0x07; 32], 12_000, &chan_secret, [0x73; 24]);
    let mut tree = SparsePool5Tree::new(POOL_DEPTH).unwrap();
    tree.insert([0x11; 32]).unwrap();
    let (idx, root) = tree.insert(chan_note.commitment()).unwrap();
    Pool5PayWordSettleWitness {
        depth: POOL_DEPTH,
        max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        pool_root: root,
        pool_scope: scope,
        asset_id: [0x07; 32],
        deposit_amt: 12_000,
        salt_in: [0x73; 24],
        leaf_idx: u64::from(idx),
        chan_secret,
        terms,
        path: tree.opening(idx).unwrap().0,
        k: 5,
        tick_preimage: verifier.current_voucher().preimage,
        payee_salt: [0x74; 24],
        auth_sk: payee_sk,
        auth_guardian_policy_root: payee_guard,
        binding: [0x91; 32],
    }
}

/// The registered PayWord key (`pool5_payword_d12_vk`, pinned by `sbf_key_digest`) and one proof under it.
fn payword_key(tier: SolanaSecurityTier) -> (&'static [u8], [u8; 32], ProvedSlab) {
    use dreggference_sdk::pool_tab::payword::{prove_sbf, sbf_key_digest};
    let payload = &dreggference_wire::pool5_payword::pool5_payword_d12_vk().0;
    let (_, proved) = prove_sbf(&payword_witness(), tier).unwrap();
    (payload, sbf_key_digest(), proved)
}

#[test]
fn payword_d12_cost() {
    for tier in TIERS {
        let (payload, pin, proved) = payword_key(tier);
        measure("payword", payload, pin, &proved, &[]);
    }
}

// -------------------------------------------------------------------------------------------------
// Association (`pool5_association_sbf_vk(POI_DEPTH)`, a batch of two in mode Both)
// -------------------------------------------------------------------------------------------------

fn association_witnesses() -> [panzk_zkvm::pool5_joinsplit_poi::Pool5PoiWitness; 2] {
    use dreggference_wire::pool5_joinsplit::POOL5_POI_BUS_SCHEMA_V1;
    use panzk_zkvm::pool5_joinsplit_poi::*;
    let scope = pool5_scope(&[0xAA; 32], &[0xBB; 32], &[0xA1; 32]);
    let deposits: [(u64, [u8; 32]); 2] = [(3, [0xC3; 32]), (9, [0xC9; 32])];
    let mut clean = CleanAssociationTree::new(POI_DEPTH).unwrap();
    for (idx, cm) in deposits {
        clean.insert_clean(idx, cm).unwrap();
    }
    let bad = BadDepositGapTree::new(POI_DEPTH).unwrap();
    let (clean_root, bad_root) = (clean.root(), bad.root());
    [0, 1].map(|i| {
        let (idx, cm) = deposits[i];
        let (assoc_leaf_idx, clean_path) = clean.inclusion_proof(idx, cm).unwrap();
        let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = bad.exclusion_proof(idx).unwrap();
        Pool5PoiWitness {
            depth: POI_DEPTH, pool_scope: scope, bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: clean_root, bad_gap_root: bad_root, mode: PoiMode::Both, is_dummy: false,
            note_cm: cm, deposit_leaf_idx: idx, bus_salt: [0xB1 + i as u8; 32], assoc_leaf_idx, clean_path,
            bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path,
        }
    })
}

/// The registered Association key, one proof of a pair under it and the pair's public words.
fn association_key(tier: SolanaSecurityTier) -> (&'static [u8], [u8; 32], ProvedSlab, Vec<Vec<(u16, u64)>>) {
    use panzk_zkvm::pool5_joinsplit_poi::{pool5_association_sbf_vk, prove_pool5_association_sbf};
    let (payload, pin) = pool5_association_sbf_vk(POI_DEPTH).unwrap();
    let [w0, w1] = association_witnesses();
    let proved = prove_pool5_association_sbf([&w0, &w1], tier, &entropy()).unwrap();
    let words = [&w0, &w1].map(|w| {
        let (stmt, _) = w.build_statement_and_trace().unwrap();
        stmt.public_words().iter().enumerate().map(|(i, &v)| (i as u16, v)).collect()
    });
    (payload, pin, proved, words.to_vec())
}

#[test]
fn association_d6_cost() {
    for tier in TIERS {
        let (payload, pin, proved, words) = association_key(tier);
        measure("association", payload, pin, &proved, &words);
    }
}
