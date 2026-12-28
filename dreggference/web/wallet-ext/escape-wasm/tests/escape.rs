// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests for `solana2-escape` (`escape-wasm`):
//! - Legacy packet limits (<= 1,232 bytes) for OTK + bridged token + unmade AND Ed25519 inline openings;
//! - Fresh blockhash replacement (`replace_blockhash`, W8);
//! - Wire-offset VK inspection & half-written VK resumption (`inspect_vk`, W6);
//! - Z1 tracked temp cleanup (consent runs, receipts, buffers) + incomplete note run reset + certified `pay_only`;
//! - W9 real tx count & simultaneous peak SOL cost accounting.

use dsig_solana_wire::wire;
use solana2_escape::{notes, tx};

#[test]
fn legacy_tx_planning_fits_under_1232_bytes_for_sol_and_bridged_token() {
    let mut unmade_bytes = vec![0xbbu8; 105];
    unmade_bytes[0] = 0;
    let inp = tx::PlanAccountInput {
        direct: false,
        instance_hex: hex::encode([0x10u8; 32]),
        vault_hex: hex::encode([0x11u8; 32]),
        bridge_hex: hex::encode([0x22u8; 32]),
        escape_verifier_hex: hex::encode([0x33u8; 32]),
        exit_verifier_hex: Some(hex::encode([0x34u8; 32])),
        exit_tier: Some(1),
        state_root_hex: hex::encode([0x44u8; 32]),
        inbox: 7,
        payer_hex: hex::encode([0x55u8; 32]),
        to_hex: hex::encode([0x66u8; 32]),
        blockhash_hex: hex::encode([0x77u8; 32]),
        salt: 42,
        item: tx::SignedAccountEscape {
            address_hex: hex::encode([0x88u8; 32]),
            opening_hex: Some(hex::encode(vec![0xaau8; 1_320])),
            unmade_hex: Some(hex::encode(unmade_bytes)),
            bridged: Some(tx::BundledToken {
                mint_hex: hex::encode([0x99u8; 32]),
                decimals: 6,
                bridge_opening_hex: hex::encode(vec![0xccu8; 1_320]),
            }),
            auth: tx::SignedAuth::OneTime {
                vk_hex: hex::encode([0xddu8; 32]),
                generation: 0,
                salt: 12345,
                shown_hex: vec![hex::encode([0xeeu8; 32]); 64],
                path_hex: vec![hex::encode([0xffu8; 32]); 12],
            },
        },
        token_program_hex: Some(hex::encode(tx::TOKEN_2022_PROGRAM)),
        needs_ata: true,
        skip_sol: false,
        skip_token: false,
    };
    let planned = tx::plan_account_txs(&inp).expect("account + bridged token txs compile");
    let txs = &planned.txs;
    assert!(txs.len() >= 15, "expected ATA + consent + SOL + bridged token + closes");
    assert_eq!(planned.consent_runs.len(), 1);
    assert_eq!(planned.receipt_runs.len(), 2);
    assert_eq!(planned.buffers.len(), 2);
    for t in txs {
        assert!(
            t.bytes <= tx::MAX_LEGACY_PACKET,
            "tx '{}' is {} bytes > {}",
            t.label,
            t.bytes,
            tx::MAX_LEGACY_PACKET
        );
    }
    // Exactly ONE consent run opened and closed across both SOL and bridged tokens!
    assert_eq!(txs.iter().filter(|t| t.label == "Open one-time consent run").count(), 1);
    assert_eq!(txs.iter().filter(|t| t.label == "Reclaim one-time consent rent").count(), 1);
    // Z1: cleanup plans close txs for every tracked consent run, receipt run, and buffer!
    let cleanup = tx::plan_cleanup(&tx::PlanCleanupInput {
        direct: false,
        escape_verifier_hex: inp.escape_verifier_hex.clone(),
        exit_verifier_hex: inp.exit_verifier_hex.clone(),
        payer_hex: inp.payer_hex.clone(),
        blockhash_hex: inp.blockhash_hex.clone(),
        close_runs: planned.receipt_runs.clone(),
        close_stages: vec![],
        close_consent_runs: planned.consent_runs.clone(),
        close_buffers: planned.buffers.clone(),
    })
    .expect("cleanup txs compile");
    assert_eq!(cleanup.len(), 5);
    for t in &cleanup {
        assert!(t.bytes <= tx::MAX_LEGACY_PACKET);
    }
}

#[test]
fn base58_roundtrips_known_solana_programs() {
    assert_eq!(tx::base58_encode(&tx::TOKEN_PROGRAM), "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA");
    assert_eq!(tx::base58_encode(&tx::TOKEN_2022_PROGRAM), "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb");
    assert_eq!(tx::base58_encode(&tx::ATA_PROGRAM), "ATokenGPvbdGVxr1b2hvZbsiqW5xWH25efTNsLJA8knL");
    assert_eq!(tx::base58_decode_32("TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").unwrap(), tx::TOKEN_PROGRAM);
}

#[test]
fn ed25519_inline_opening_near_limit_fits_under_1232_bytes_and_replaces_blockhash() {
    // Test Ed25519 signing with an opening right below the inline threshold (701 B data + 162 B Ed25519 ix <= 1232 B).
    let inp = tx::PlanAccountInput {
        direct: false,
        instance_hex: hex::encode([0x10u8; 32]),
        vault_hex: hex::encode([0x11u8; 32]),
        bridge_hex: hex::encode([0x22u8; 32]),
        escape_verifier_hex: hex::encode([0x33u8; 32]),
        exit_verifier_hex: None,
        exit_tier: None,
        state_root_hex: hex::encode([0x44u8; 32]),
        inbox: 3,
        payer_hex: hex::encode([0x55u8; 32]),
        to_hex: hex::encode([0x66u8; 32]),
        blockhash_hex: hex::encode([0x77u8; 32]),
        salt: 99,
        item: tx::SignedAccountEscape {
            address_hex: hex::encode([0x88u8; 32]),
            opening_hex: Some(hex::encode(vec![0xaau8; 550])),
            unmade_hex: None,
            bridged: Some(tx::BundledToken {
                mint_hex: hex::encode([0x99u8; 32]),
                decimals: 6,
                bridge_opening_hex: hex::encode(vec![0xccu8; 180]),
            }),
            auth: tx::SignedAuth::Ed25519 {
                public_key_hex: hex::encode([0xddu8; 32]),
                signature_hex: hex::encode([0xeeu8; 64]),
            },
        },
        token_program_hex: Some(hex::encode(tx::TOKEN_PROGRAM)),
        needs_ata: false,
        skip_sol: false,
        skip_token: false,
    };
    let planned = tx::plan_account_txs(&inp).expect("Ed25519 inline SOL + bridged token txs compile");
    let txs = &planned.txs;
    for t in txs {
        assert!(
            t.bytes <= tx::MAX_LEGACY_PACKET,
            "Ed25519 tx '{}' is {} bytes > {}",
            t.label,
            t.bytes,
            tx::MAX_LEGACY_PACKET
        );
    }
    let new_bh = hex::encode([0xABu8; 32]);
    let (re_wire, re_msg) = tx::replace_blockhash(&txs[0].wire_hex, &new_bh).unwrap();
    assert_eq!(re_wire.len(), txs[0].wire_hex.len());
    assert!(re_msg.contains(&new_bh));
    assert_ne!(re_wire, txs[0].wire_hex);
}

#[test]
fn incomplete_note_run_resets_and_certified_receipt_skips_to_pay() {
    let base = |run_data: Vec<u8>| tx::PlanNoteStepInput {
        vault_hex: hex::encode([0x11u8; 32]),
        bridge_hex: hex::encode([0x22u8; 32]),
        escape_verifier_hex: hex::encode([0x33u8; 32]),
        exit_verifier_hex: hex::encode([0x34u8; 32]),
        payer_hex: hex::encode([0x55u8; 32]),
        to_hex: hex::encode([0x66u8; 32]),
        blockhash_hex: hex::encode([0x77u8; 32]),
        salt: 7,
        note: tx::ProvedNoteEscape {
            root_hex: hex::encode([0x12u8; 32]),
            nullifier_hex: hex::encode([0x13u8; 32]),
            mint_hex: None,
            decimals: 0,
            amount: 1_000_000,
            proof: tx::ProvedSlabWire {
                vk_digest_hex: hex::encode(notes::note_key().1),
                statements_root_hex: hex::encode([0u8; 32]),
                batch_count: 1,
                security_tier: 1,
                proof_bytes_hex: hex::encode([0u8; 32]),
            },
            head_hex: hex::encode([0u8; 64]),
            body_hex: hex::encode([0u8; 64]),
            items_hex: vec![hex::encode([0u8; 32])],
        },
        token_program_hex: None,
        needs_ata: false,
        sealed_vk_hex: Some(hex::encode([0x99u8; 32])),
        vk_data_hex: String::new(),
        stage_data_hex: String::new(),
        run_data_hex: hex::encode(run_data),
        run_exists: false,
        paid: false,
        crank_nonce: 0,
    };
    // Z1(a): run stopped between OPEN and ITEMS (`nw 7 == 1`, not `pWhole == 3`) -> reset_run!
    let mut half = vec![0u8; 616];
    half[..8].copy_from_slice(b"SSQESRUN");
    half[504..512].copy_from_slice(&1u64.to_le_bytes());
    let step_half = tx::plan_note_step(&base(half)).unwrap();
    assert_eq!(step_half.phase, "reset_run");
    assert_eq!(step_half.txs.len(), 1);

    // Z1(b): run already completed all ITEMS (`nw 7 == 3`) -> moves to stage_init!
    let mut whole = vec![0u8; 616];
    whole[..8].copy_from_slice(b"SSQESRUN");
    whole[504..512].copy_from_slice(&3u64.to_le_bytes());
    let step_whole = tx::plan_note_step(&base(whole)).unwrap();
    assert_eq!(step_whole.phase, "stage_init");

    // Z1(c): run already certified into a receipt (`u64 == 2`) -> jumps directly to pay_only!
    let mut cert = vec![0u8; 448];
    cert[..8].copy_from_slice(&2u64.to_le_bytes());
    let step_cert = tx::plan_note_step(&base(cert)).unwrap();
    assert_eq!(step_cert.phase, "pay_only");
    assert_eq!(step_cert.txs.len(), 1);
}

#[test]
fn inspect_vk_reads_wire_offsets_and_half_written_vk_resumes() {
    let (vk_payload, vk_digest) = notes::note_key();
    let mut raw = vec![0u8; wire::VK_HEADER_BYTES + vk_payload.len()];
    raw[..8].copy_from_slice(wire::VK_MAGIC);
    // The program leaves the digest blank until it seals the key.
    raw[wire::VK_PHASE] = wire::PHASE_WRITING;
    raw[wire::VK_TOTAL_LEN..wire::VK_TOTAL_LEN + 4].copy_from_slice(&(vk_payload.len() as u32).to_le_bytes());
    let first_len = 900.min(vk_payload.len());
    raw[wire::VK_WRITTEN..wire::VK_WRITTEN + 4].copy_from_slice(&(first_len as u32).to_le_bytes());
    raw[wire::VK_HEADER_BYTES..wire::VK_HEADER_BYTES + first_len].copy_from_slice(&vk_payload[..first_len]);
    let st = tx::inspect_vk(&raw);
    assert!(st.exists && st.valid && !st.frozen);
    assert_eq!(st.written as usize, first_len);

    raw[wire::VK_PHASE] = wire::PHASE_FROZEN;
    assert!(!tx::inspect_vk(&raw).frozen, "a key that is sealed under another digest is no key of ours");
    raw[wire::VK_DIGEST..wire::VK_PHASE].copy_from_slice(vk_digest);
    let st_frozen = tx::inspect_vk(&raw);
    assert!(st_frozen.exists && st_frozen.valid && st_frozen.frozen);
}

#[test]
fn cost_estimate_reflects_notes_and_atas() {
    let est = tx::estimate_cost(&tx::CostInput {
        direct: false,
        direct_note: None,
        accounts_sol: 1,
        accounts_token: 1,
        one_time_runs: 1,
        notes_sol: 1,
        notes_token: 1,
        missing_atas: 1,
        needs_note_vk_seal: true,
        grown: false,
        rent_per_byte: 0,
        note_proof_bytes: vec![],
    });
    assert!(est.tx_count > 500, "real note proof + VK upload needs > 500 txs, got {}", est.tx_count);
    assert_eq!(est.fee_lamports, est.tx_count * tx::SIGNATURE_FEE_LAMPORTS);
    assert!(est.ata_rent_lamports > 2_000_000);
    assert!(est.vk_rent_lamports > 1_000_000_000, "VK rent must be accounted separately");
    assert!(est.refundable_rent_lamports > 1_000_000_000);
    assert_eq!(
        est.peak_sol_required_lamports,
        est.fee_lamports + est.ata_rent_lamports + est.vk_rent_lamports + est.refundable_rent_lamports
    );
}

// Same one-time key implementation as wallet.wasm.
use dsig_solana_wire::ledger_run::{Dg as Root, KEY_DEPTH};
fn h(a: Root, b: Root) -> Root {
    dsig_solana_wire::ledger_run::compress(&a, &b)
}
#[allow(dead_code)]
#[path = "../../../../../panzk/crates/panzk-orders/src/solana_squared/step/keys.rs"]
mod one_time;

#[test]
fn direct_bridge_reads_frozen_vault_and_distinguishes_paid_marks() {
    use dsig_solana_wire::{bridge_vault as v, note_out};
    use serde_json::json;
    let mut data = vec![0u8; v::VAULT_SPACE];
    data[..8].copy_from_slice(v::VAULT_SEED);
    data[v::V_STATE..v::V_STATE + 32].fill(7);
    for (at, n) in [(v::V_SETTLED, 2u64), (v::V_LEASE_SLOTS, 3), (v::V_WIND_SLOTS, 4),
                    (v::V_SEQ, 5), (v::V_INBOX, 6), (v::V_TAKEN, 43), (v::V_EXITED, 1), (v::V_ESCAPED, 7)] {
        data[at..at+8].copy_from_slice(&n.to_le_bytes());
    }
    let read = |data: &[u8], slot| solana2_escape::Desk.call(&serde_json::to_vec(&json!({"directVault":{"currentSlot":slot}})).unwrap(), data);
    let v = read(&data, 9).unwrap().0;
    assert_eq!(v["stateRootHex"], hex::encode([7; 32]));
    assert_eq!((&v["seq"], &v["inbox"], &v["solReserve"]), (&json!(5), &json!(6), &json!("35")));
    assert_eq!(v["canWindOut"], false);
    assert_eq!(read(&data, 10).unwrap().0["canWindOut"], true);
    data[v::V_FROZEN] = 1;
    assert_eq!(read(&data, 0).unwrap().0["frozen"], true);
    assert!(read(&data[..v::VAULT_SPACE - 1], 0).is_err());
    data[v::V_LAST_BATCH - 1] = 1;
    assert!(read(&data, 0).is_err());

    let (vault, bridge, account, link, notes, nf) = ([1; 32], [2; 32], [3; 32], [4; 32], [5; 32], [6; 32]);
    let req = json!({"directPdas": {
        "bridgeHex": hex::encode(bridge), "vaultHex": hex::encode(vault),
        "accounts": [hex::encode(account), hex::encode(link)], "unmade": [hex::encode(link)],
        "notesAccountHex": hex::encode(notes), "noteNullifiers": [hex::encode(nf)],
    }});
    let pdas = solana2_escape::Desk.call(&serde_json::to_vec(&req).unwrap(), &[]).unwrap().0;
    let expected = |seeds: &[&[u8]]| hex::encode(tx::find_program_address(seeds, &bridge).0);
    assert_eq!(pdas["accounts"][0]["pdaHex"], expected(&[v::WENT_SEED, &vault, &account]));
    assert_eq!(pdas["accounts"][1]["pdaHex"], expected(&[v::ESCAPE_SEED, &vault, &link]));
    assert_eq!(pdas["notes"][0]["pdaHex"], expected(&[note_out::MARK_SEED, &vault, &notes, &nf]));
}

#[test]
fn direct_bridge_plan_binds_opening_and_onetime_consent_before_spending_rent() {
    use dsig_solana_wire::{bridge_vault as v, ledger_run::{EMPTY_DATA, ZERO, bytes, chain_from}, places::{EMPTY, digit, lone, place}, wind_out};
    let (vault, to) = ([17; 32], [18; 32]);
    for waiting in [false, true] {
        let keys = one_time::Keys::new([19 + u8::from(waiting); 32]);
        let home = wind_out::Unmade { vk: keys.vk(), floor: None, commitment: [1, 0, 0, 0], number: 0 };
        let key = home.address();
        let signature = keys.sign_last(&wind_out::consent(&vault, &key, &to));
        let rec = if waiting {
            [key, EMPTY_DATA, [1, 10_000_000, 0, 0], ZERO, ZERO, ZERO]
        } else {
            [key, keys.vk(), [5, 4, 0, 0], ZERO, home.commitment, [1, 10_000_000, 0, 0]]
        };
        let accounts = lone(digit(&place(&key), 0), chain_from(ZERO, &rec));
        let a = chain_from(ZERO, &[accounts, ZERO, [0, 1, 0, 0]]);
        let root = chain_from(ZERO, &[a, ZERO, [10_000_000, 2, 0, 0]]);
        let blocks = [[&[ZERO, ZERO, [10_000_000, 0, 2, 0]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
        let opening: Vec<u8> = blocks.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert!(opening.len() > tx::MAX_LEGACY_PACKET);
        let word = |r: &Root| hex::encode(bytes(r));
        let mut input = tx::PlanAccountInput {
            direct: true, instance_hex: String::new(), bridge_hex: hex::encode([11; 32]),
            escape_verifier_hex: String::new(), exit_verifier_hex: None, exit_tier: None,
            vault_hex: hex::encode(vault), payer_hex: hex::encode([12; 32]), to_hex: hex::encode(to),
            blockhash_hex: hex::encode([13; 32]), salt: 42, inbox: 1, state_root_hex: word(&root),
            token_program_hex: None, needs_ata: false, skip_sol: false, skip_token: true,
            item: tx::SignedAccountEscape {
                address_hex: word(&key), opening_hex: Some(hex::encode(&opening)),
                unmade_hex: waiting.then(|| hex::encode(home.bytes())), bridged: None,
                auth: tx::SignedAuth::OneTime {
                    vk_hex: word(&keys.vk()), generation: keys.generation(), salt: signature.salt,
                    shown_hex: signature.shown.iter().map(word).collect(), path_hex: signature.path.iter().map(word).collect(),
                },
            },
        };
        let planned = tx::plan_account_txs(&input).unwrap();
        assert_eq!((planned.consent_runs.len(), planned.buffers.len()), (1, 1));
        assert!(planned.receipt_runs.is_empty());
        let mut reference = vec![if waiting { v::ESCAPE_UNMADE } else { v::ESCAPE }];
        reference.extend(tx::direct_buffer::brought_from(0, 1 + opening.len() + if waiting { wind_out::UNMADE } else { 0 }));
        assert!(planned.txs.iter().all(|t| t.bytes <= tx::MAX_LEGACY_PACKET));
        assert_eq!(planned.txs.iter().filter(|t| t.message_hex.contains(&hex::encode(&reference))).count(), 1);
        input.to_hex = hex::encode([25; 32]);
        assert!(tx::plan_account_txs(&input).is_err());
        input.to_hex = hex::encode(to);
        input.inbox += 1;
        assert!(tx::plan_account_txs(&input).is_err());
    }
}

#[test]
fn direct_bridge_estimate_counts_buffered_note_openings_and_stage_rent() {
    let mut input: tx::CostInput = serde_json::from_value(serde_json::json!({
        "direct": true, "accountsSol": 0, "accountsToken": 0, "oneTimeRuns": 0,
        "notesSol": 1, "notesToken": 0, "missingAtas": 0,
    })).unwrap();
    // The spend in direct_note.rs. 1,923 bytes of OPEN, then 150 and
    // 1,816 bytes of ITEMS. Init allocates the first 10 KiB of the stage.
    let estimate = tx::estimate_cost(&input);
    assert_eq!(estimate.tx_count, 5 + 1 + 4 + 1 + 7 + 199 + 1 + 28 + 1 + 1);
    assert_eq!(estimate.fee_lamports, 248 * tx::SIGNATURE_FEE_LAMPORTS);
    assert!(estimate.peak_temp_rent_lamports >= tx::rent_exempt_minimum(581_728, 0));
    // A full ring of anchors replaces one inline item by 10 writes,
    // init and consume. A depth-17 pair of unspent paths needs one extra write.
    input.direct_note = Some(tx::DirectNoteSize {
        anchor_count: dsig_solana_wire::note_out::ANCHORS, spent_count: 1 << 16, ..Default::default()
    });
    assert_eq!(tx::estimate_cost(&input).tx_count, estimate.tx_count + 11 + 1);
}
