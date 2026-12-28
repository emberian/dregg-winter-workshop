// SPDX-License-Identifier: AGPL-3.0-or-later
//! Guard tests for `core::custody::job` (M82):
//! - Clause 1 (`joined(&shares, &c.env.inst, &parts)? != s`): rejects a committee-signed
//!   `(Settlement, Approval)` whose `data` root or `l1_ref_slot` differs from the vault prefix
//!   and assembled span, even though `approval.check`, `Custody::new`, `Custody::approved`, and
//!   `custody.statement() == s.statement` would all accept it.
//! - Clause 2 (`s.nonce != approval.nonce`): rejects an `Approval` signed by the real committee
//!   over the exact `s.word` using a different one-time key index `approval.nonce != s.nonce`,
//!   even though `joined(...) == s`, `approval.check`, `Custody::new`, `Custody::approved`, and
//!   `custody.statement() == s.statement` would all accept it.

use std::collections::BTreeMap;

use dsig_solana_wire::bridge_vault::{self as vault, INBOX_KIND_DEPOSIT};
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::samasika::Tip;
use panzk_zkvm::solana_squared::step::approval::{Approval, settlement_word};
use panzk_zkvm::solana_squared::step::closed::custody::Custody;
use panzk_zkvm::solana_squared::step::{Keys, Root};

use super::job;
use crate::book::{PublicPart, assemble};
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::{L1ExecutionKind, RoleConfig, load_secret_32};
use crate::core::NodeCore;
use crate::holder::seed_of;
use crate::l1::clean::{Kind, Record};
use crate::l1::{BridgeHandoffWire, L1VaultSnapshot};
use crate::quorum_seat::{Quorum, Settlement, settlement};
use crate::wire::ProverJob;

#[test]
fn custody_job_refuses_mismatched_settlement_and_mismatched_approval_nonce() {
    let dir = tempfile::tempdir().unwrap();
    let circuit = [0x11; 32];
    let mut made = generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        execution: L1ExecutionKind::in_room(format!("custody:{}", hex::encode(circuit))),
        max_rounds: 2,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = (circuit, [0x22; 32]);

    let mut node = NodeCore::open(&RoleConfig::load(&made.sequencer).unwrap(), &made.manifest).unwrap();
    let c = &mut node.common;

    // Build a single pending L1 deposit with valid V3 inbox chain link.
    let refund = [0x51; 32];
    let recipient = [0x71; 32];
    let amount = 1_500_000u64;
    let posted_slot = 10u64;
    let payload_hash = vault::inbox_payload_hash_v3(&HostKeccak256, &[]);
    let dep_chain = vault::inbox_chain_link_v3(
        &HostKeccak256,
        &[0; 32],
        0,
        posted_slot,
        &[0; 32],
        amount,
        &refund,
        &recipient,
        INBOX_KIND_DEPOSIT,
        0,
        &payload_hash,
    );
    let dep_wire = Record {
        seq: 0,
        posted_slot,
        mint: [0; 32],
        amount,
        refund,
        recipient,
        kind: Kind::Deposit,
        decimals: 0,
        chain: dep_chain,
        payload: vec![],
    }
    .wire();

    let handoff = made.manifest.handoff().unwrap();
    let l1_snap = L1VaultSnapshot {
        slot: 50,
        vault_lamports: 50_000_000,
        rent_exempt_minimum: 2_000_000,
        roster: BridgeHandoffWire::from_handoff(&handoff),
        state: c.genesis.ledger.commitment().to_vec(),
        trail: [0; 32],
        seq: 0,
        settled: vec![],
        deposits_total_count: 1,
        final_slot: 50,
        final_total: 1,
        vault_epoch: 0,
        inbox: 0,
        inbox_chain: dep_chain,
        lease_slots: made.manifest.lease_slots,
        log_seq: 0,
        genesis: 0,
        slot_len: made.manifest.slot_len,
        tip_hex: hex::encode(Tip::GENESIS.to_bytes()),
        density: 0,
        min_bond: made.manifest.min_bond,
        staked: 0,
        stakers: vec![],
        tables: vec![],
        stood: vec![],
        voters: vec![],
        certified: None,
        staker: [0; 32],
        table_root: [0; 32],
        bonded: 0,
        unbonding: 0,
        release_slot: 0,
        convicted: false,
        wind_slots: made.manifest.wind_slots,
        window: 0,
        last_settled_slot: 0,
        last_inbox_progress_slot: 0,
        last_ref: 0,
        force_slots: 50,
        allow_forced_public_tx: false,
        frozen: false,
        reclaimed: 0,
        escaped: 0,
        execution: c.execution,
        dregg_supply: 0,
        finder_dregg: 0,
        pending_deposits: vec![dep_wire.clone()],
    };
    c.l1 = Some(l1_snap.clone());

    let public = PublicPart {
        slot: 1,
        inbox: 0,
        deposits: vec![dep_wire.to_entry().unwrap().to_bytes().into()],
        prices: [1, 1, 1_000],
        ..PublicPart::default()
    };
    let genesis = c.genesis.clone();
    let assembled = assemble(&mut c.env, &genesis, &public, &[], false).unwrap();

    let quorum = c.quorum_at(0).unwrap().expect("custody quorum at seq 0");
    let shares = c.manifest.vault_shares();
    let inst = c.env.inst;
    let real_s = settlement(&quorum, &shares, &inst, &assembled, &l1_snap)
        .unwrap()
        .expect("unsettled batch 0");

    // Reconstruct each committee seat's generation-0 one-time key tree in memory so we can craft
    // valid committee approvals for distinct (word, nonce) test cases without mutating `.signed`.
    let seat_keys: Vec<Keys> = made
        .committee
        .iter()
        .map(|cfg_path| {
            let step_file = RoleConfig::load(cfg_path).unwrap().step_key_file.unwrap();
            let secret = load_secret_32(&step_file).unwrap();
            Keys::of_generation(seed_of(&secret, &inst), 0, 0)
        })
        .collect();
    let sign_approval = |q: &Quorum, nonce: u64, word: &Root| -> Approval {
        let mut by = BTreeMap::new();
        for (i, k) in seat_keys.iter().enumerate().take(q.threshold as usize) {
            by.insert(i as u32, k.sign(nonce, word).unwrap());
        }
        q.approval(&by, nonce).unwrap()
    };

    // 1a. Clause 1 (`joined(...) != s`) via tampered DA `data` root:
    //     `fake_s.nonce == fake_approval.nonce`, `fake_approval.check` passes, `Custody::new` /
    //     `Custody::approved` / `custody.statement() == fake_s.statement` ALL pass if Clause 1 is dropped!
    let mut bad_data = real_s.data;
    bad_data[0] ^= 1;
    let bad_data_s = Settlement {
        statement: real_s.statement,
        data: bad_data,
        nonce: real_s.nonce,
        word: settlement_word(&real_s.statement, &bad_data, real_s.nonce, &inst),
    };
    let bad_data_approval = sign_approval(&quorum, bad_data_s.nonce, &bad_data_s.word);
    bad_data_approval
        .check(&bad_data_s.statement.proved_committee_root, &bad_data_s.word)
        .unwrap();
    let err_data = job(c, 1, &[&assembled], (bad_data_s, bad_data_approval), (0, [0; 32])).unwrap_err();
    assert!(
        err_data.contains("the approval is not for this vault prefix and span"),
        "mismatched settlement data root must be refused at custody::job guard: {err_data}"
    );

    // 1b. Clause 1 (`joined(...) != s`) via tampered `l1_ref_slot`:
    //     `l1_ref_slot + 1` still satisfies `posted_slot <= l1_ref_slot`, so `Custody::new` and
    //     `custody.statement() == fake_s.statement` ALL pass if Clause 1 is dropped!
    let mut bad_slot_stmt = real_s.statement;
    bad_slot_stmt.l1_ref_slot += 1;
    let bad_slot_s = Settlement {
        statement: bad_slot_stmt,
        data: real_s.data,
        nonce: real_s.nonce,
        word: settlement_word(&bad_slot_stmt, &real_s.data, real_s.nonce, &inst),
    };
    let bad_slot_approval = sign_approval(&quorum, bad_slot_s.nonce, &bad_slot_s.word);
    bad_slot_approval
        .check(&bad_slot_s.statement.proved_committee_root, &bad_slot_s.word)
        .unwrap();
    let err_slot = job(c, 2, &[&assembled], (bad_slot_s, bad_slot_approval), (0, [0; 32])).unwrap_err();
    assert!(
        err_slot.contains("the approval is not for this vault prefix and span"),
        "mismatched settlement l1_ref_slot must be refused at custody::job guard: {err_slot}"
    );

    // 2. Clause 2 (`s.nonce != approval.nonce`) alone:
    //    `joined(...) == real_s` holds, AND the committee genuinely signs `real_s.word` under a
    //    different one-time key index `other_nonce != real_s.nonce` so `approval.check` passes
    //    and `Custody::new` / `Custody::approved` / `custody.statement() == real_s.statement` ALL pass
    //    if Clause 2 is dropped!
    let other_nonce = real_s.nonce + 1;
    let wrong_nonce_approval = sign_approval(&quorum, other_nonce, &real_s.word);
    assert_ne!(wrong_nonce_approval.nonce, real_s.nonce);
    wrong_nonce_approval
        .check(&real_s.statement.proved_committee_root, &real_s.word)
        .unwrap();
    let err_nonce =
        job(c, 3, &[&assembled], (real_s, wrong_nonce_approval), (0, [0; 32])).unwrap_err();
    assert!(
        err_nonce.contains("the approval is not for this vault prefix and span"),
        "mismatched approval.nonce must be refused at custody::job guard: {err_nonce}"
    );

    // 3. Positive control: exact `real_s` with matching committee approval at `real_s.nonce`
    //    produces a valid executable custody prover job.
    let real_approval = sign_approval(&quorum, real_s.nonce, &real_s.word);
    let built = job(c, 4, &[&assembled], (real_s, real_approval), (0, [0; 32])).unwrap();
    let ProverJob::Custody { arena, .. } = built else { panic!("expected ProverJob::Custody") };
    Custody::run_input(&real_s.statement, arena).unwrap();
}
