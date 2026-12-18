// SPDX-License-Identifier: AGPL-3.0-or-later
//! A publisher puts a pair of association roots on chain (`120`), the wallet proves both inputs'
//! association statements as one batch for the SBF verifier, and the relay stages that proof and
//! returns the `VERIFY_POOL5_ASSOCIATION` (`121`) instruction that goes in the JoinSplit's
//! transaction. Sent without a JoinSplit carrying its links, the instruction is refused.
use super::*;
use dreggference_sdk::pool5_association::{
    ix_publish_pool5_association_roots, ix_verify_pool5_association, pool5_association_pda,
};
use dreggference_wire::pool5_association::{VerifyAssociationArgs, ASSOCIATION_EVENT_TAG};

/// Base64 of [`ASSOCIATION_EVENT_TAG`], the first field `sol_log_data` prints.
const EVENT_TAG_B64: &str = "RFJHUDVBUzEvVkVSSUZJRUQ=";
use dreggference_wire::pool5_joinsplit::POOL5_POI_BUS_SCHEMA_V1;
use panzk_zkvm::pool5_joinsplit_poi::{
    pool5_association_sbf_vk, prove_pool5_association_sbf, BadDepositGapTree, CleanAssociationTree,
    PoiMode, Pool5PoiWitness,
};

/// The association set of the FastD2 pool: depth 2, both deposits clean, nothing sanctioned.
const DEPTH: usize = 2;

pub(super) struct Fixture<'a> {
    pub program: Address,
    pub verifier: Address,
    pub writer: &'a Keypair,
    pub pool_id: [u8; 32],
    pub pool5: Address,
    pub scope: [u8; 32],
    /// `(leaf index, note commitment)` of the two inputs.
    pub deposits: [(u64, [u8; 32]); 2],
    /// The JoinSplit inputs' bus salts, which their links commit to.
    pub bus_salts: [[u8; 32]; 2],
    /// The JoinSplit statement's `poi_link_commit0`, `poi_link_commit1`.
    pub links: [[u8; 32]; 2],
}

pub(super) fn verify_ix(svm: &mut LiteSVM, f: Fixture<'_>) -> Instruction {
    let mut clean = CleanAssociationTree::new(DEPTH).unwrap();
    for (idx, cm) in f.deposits {
        clean.insert_clean(idx, cm).unwrap();
    }
    let bad = BadDepositGapTree::new(DEPTH).unwrap();
    let (clean_root, bad_root) = (clean.root(), bad.root());
    let witnesses = [0, 1].map(|i| {
        let (idx, cm) = f.deposits[i];
        let (assoc_leaf_idx, clean_path) = clean.inclusion_proof(idx, cm).unwrap();
        let (bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path) = bad.exclusion_proof(idx).unwrap();
        Pool5PoiWitness {
            depth: DEPTH, pool_scope: f.scope, bus_schema: POOL5_POI_BUS_SCHEMA_V1,
            clean_assoc_root: clean_root, bad_gap_root: bad_root, mode: PoiMode::Both, is_dummy: false,
            note_cm: cm, deposit_leaf_idx: idx, bus_salt: f.bus_salts[i], assoc_leaf_idx, clean_path,
            bad_gap_lo, bad_gap_hi, gap_slot_idx, gap_path,
        }
    });
    for (w, link) in witnesses.iter().zip(f.links) {
        assert_eq!(w.build_statement_and_trace().unwrap().0.poi_link_commit, link);
    }

    let publisher = Keypair::new();
    svm.airdrop(&publisher.pubkey(), 2 * SOL).unwrap();
    send_meta(
        svm,
        &[ix_publish_pool5_association_roots(&f.program, &publisher.pubkey(), &f.pool5, &f.pool_id, &clean_root, &bad_root, false)],
        &publisher,
        &[&publisher],
    );
    let roots = pool5_association_pda(&f.program, &f.pool_id, &publisher.pubkey()).0;

    // The pool pinned this key at initialisation; the verifier account holds its payload.
    let (payload, vk_digest) = pool5_association_sbf_vk(DEPTH).unwrap();
    let vk = upload_and_freeze_vk(svm, &f.verifier, f.writer, &[0xA5; 32], payload);
    let proved = prove_pool5_association_sbf(
        [&witnesses[0], &witnesses[1]], SolanaSecurityTier::Everyday80, &[0x5A; 32],
    ).unwrap();
    assert_eq!(proved.vk_digest, vk_digest);
    // The receipt is a batch of two statements: the stage names both (count 2), as the relay's.
    let words: Vec<Vec<(u16, u64)>> = witnesses
        .iter()
        .map(|w| {
            let (stmt, _) = w.build_statement_and_trace().unwrap();
            stmt.public_words().iter().enumerate().map(|(i, &v)| (i as u16, v)).collect()
        })
        .collect();
    let expected: Vec<&[(u16, u64)]> = words.iter().map(Vec::as_slice).collect();
    let salt = [0xA6; 32];
    let tail = VkView::parse(payload).unwrap().wprg.scratch_tail_bytes_for_tier(ZK_RECEIPT_TIER);
    let packets = dreggference_sdk::pool_tab::zk_batch_packets_v1(
        &f.verifier, &f.writer.pubkey(), &vk, &salt, &expected, ZK_RECEIPT_TIER,
        &proved.proof_bytes, tail, 1,
    )
    .expect("batch stage plan");
    let stage = run_packets(
        svm, &f.verifier, f.writer, &vk, zk_stage_pda(&f.verifier, &f.writer.pubkey(), &salt),
        packets, ZK_RECEIPT_TIER, proved.proof_bytes.len(), tail, 60,
    );
    let ix = ix_verify_pool5_association(
        &f.program, &f.writer.pubkey(), &stage, &f.pool5, &roots, &f.verifier,
        &VerifyAssociationArgs { clean_root, bad_gap_root: bad_root, links: f.links },
    );
    // Alone, with no JoinSplit carrying these links in its transaction, the receipt answers for
    // nothing and the instruction is refused; the stage is left for the real transaction.
    let alone = send_err(svm, std::slice::from_ref(&ix), f.writer, &[f.writer]);
    expect_custom(&alone, DreggError::Unauthorized as u32, "opcode121_without_its_joinsplit");
    assert!(svm.get_account(&stage).is_some());
    ix
}

/// The confirmed transaction logged the association event of the publisher's roots and links.
pub(super) fn assert_event(logs: &[String]) {
    assert_eq!(ASSOCIATION_EVENT_TAG, b"DRGP5AS1/VERIFIED");
    let tag = EVENT_TAG_B64;
    assert!(
        logs.iter().any(|l| l.strip_prefix("Program data: ").is_some_and(|d| d.starts_with(tag))),
        "expected the DRGP5AS1/VERIFIED event: {logs:?}"
    );
}
