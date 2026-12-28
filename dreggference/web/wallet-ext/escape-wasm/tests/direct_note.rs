// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the binary wallet job against the two independent readers on Solana.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_nullifier};
use dreggference_wire::pool5_banked::{BankedCircuit, verify_banked_sbf};
use dsig_field::keccak::digest50_framed as digest50;
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{ZERO, chain_from, wide};
use dsig_solana_wire::note_out::{self, NoteOut};
use dsig_solana_wire::pcs::SolanaSecurityTier;
use dsig_solana_wire::places::{EMPTY, digit, lone, place};
use dsig_solana_wire::wire;
use solana2_escape::global_nullifiers::GlobalVerifier;
use solana2_escape::notes;
use solana2_escape::shielded_note::{CIRCUITS, ShieldedKey, WayOut, bytes, owner_of, scope};
use solana2_escape::tx::{self, DirectNoteStepInput, ProvedNoteEscape};

#[test]
fn direct_note_proof_opens_both_nullifiers_and_pays_only_the_named_recipient() {
    let (vault, to, verifier) = ([8u8; 32], [7u8; 32], [5u8; 32]);
    let parts = [&[0x42; 48][..], &[1, 0, 0]].concat();
    let inst = dsig_solana_wire::ledger_name::Parts::read(&mut dsig_solana_wire::claim_run::Reader(&parts)).unwrap().instance(&vault);
    let account = [9, 1, 1, 1];
    let scope = scope(&inst, &account);
    let (sk, guard) = ([0x51; 32], [0x52; 32]);
    let note = DrgPool5Note::standard([0; 32], 900, owner_of(&sk, &guard), [9; 24]);
    let cm = note.commitment();
    let nf = pool5_nullifier(&sk, &cm, 0, &scope);
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (_, root) = tree.insert(cm).unwrap();
    let key = ShieldedKey {
        asset: 7, pool: [4; 50], slack: [4096; 2], floor: 1_000, epoch_slots: 2,
        out: Some(WayOut::by(verifier, 1).for_legs()),
    };

    // One leaf, no spent notes, one ledger account. Three entries have been consumed.
    let growing = digest50(b"solana-squared.shielded-notes/v1", &[&1u32.to_le_bytes(), &cm]);
    let commitment = digest50(b"solana-squared.shielded/v3", &[&growing, &root, &GlobalVerifier::new().commitment()]);
    let rec = [account, dg(&key.digest()[..32]), [5, 3, 0, 0], ZERO, dg(&commitment[..32]), [1, note.amount, 0, 0]];
    let accounts = lone(digit(&place(&account), 0), chain_from(ZERO, &rec));
    let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
    let state = wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]));
    let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
    let opening = blocks.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
    let history = serde_json::json!({"epoch":0, "leaves":[hex::encode(cm)], "anchors":[hex::encode(root)], "spent":[]});
    let mut job = [
        &b"SSQESCD1"[..], &bytes(&inst), &vault, &state[..32], &3u64.to_le_bytes(), &to, &verifier, &[1],
        &bytes(&account), &scope, &root, &[17; 32],
    ].concat();
    for item in [key.parts(CIRCUITS.each_ref()).concat(), opening, history.to_string().into_bytes()] {
        job.extend_from_slice(&(item.len() as u32).to_le_bytes());
        job.extend(item);
    }
    job.extend_from_slice(&1u32.to_le_bytes());
    job.extend([&sk[..], &guard, &note.owner_root, &note.asset_id, &note.amount.to_le_bytes(), &note.salt, &0u64.to_le_bytes()].concat());
    let approved = job.len();
    job.extend([&nf[..], &[0; 32], &[0], &0u32.to_le_bytes(), &[POOL5_QUAD_DEPTH as u8]].concat());
    for step in tree.opening(0).unwrap().0 {
        job.push(step.position);
        job.extend_from_slice(step.siblings.as_flattened());
    }
    let mut wrong_root = job.clone();
    wrong_root[8 + 32 + 32] ^= 1;
    assert!(solana2_escape::prove(&wrong_root).unwrap_err().contains("does not verify"));
    let mut wrong_note = job.clone();
    wrong_note[approved] ^= 1;
    assert!(solana2_escape::prove(&wrong_note).unwrap_err().contains("nullifier differs from approved job"));
    let result = solana2_escape::prove(&job).unwrap();
    let [withdrawal]: [ProvedNoteEscape; 1] = serde_json::from_slice(&result).unwrap();
    let proof = withdrawal.proof.to_slab().unwrap();
    assert!(verify_banked_sbf(BankedCircuit::Spend, POOL5_QUAD_DEPTH, SolanaSecurityTier::Everyday80, &proof));
    let mut data = hex::decode(withdrawal.head_hex.clone() + &withdrawal.body_hex).unwrap();
    let read = |data: &[u8]| NoteOut::open(&HostKeccak256, &[1; 32], &vault, &state, 3, &inst, data).unwrap();
    let mut run = read(&data);
    assert_eq!((run.out, run.to, run.nfs[0]), (note.amount, to, nf));
    assert_eq!((run.statement, run.vk), (proof.statements_root, proof.vk_digest));
    let items = withdrawal.items_hex.iter().map(|part| hex::decode(part).unwrap()).collect::<Vec<_>>();
    run.items(&items[0]).unwrap();
    assert!(!run.whole());
    run.items(&items[1]).unwrap();
    assert!(run.whole());
    // The direct vault reads the entire opening. The planner must get it and both
    // gap proofs to Solana even when neither fits in a single transaction.
    let bridge = [3u8; 32];
    let request = serde_json::json!({
        "bridgeHex": hex::encode(bridge), "vaultHex": hex::encode(vault), "escapeVerifierHex": hex::encode(bridge),
        "notesAccountHex": hex::encode(bytes(&account)), "exitVerifierHex": hex::encode(verifier),
        "namedHex": hex::encode([&[1][..], &[4; 32], &parts].concat()), "instanceHex": hex::encode(bytes(&inst)),
        "stateRootHex": hex::encode(&state[..32]), "inbox": 3, "note": withdrawal, "salt": 7,
        "payerHex": hex::encode([1; 32]), "toHex": hex::encode(to), "blockhashHex": hex::encode([2; 32]),
        "sealedVkHex": hex::encode([6; 32]),
    });
    let pdas = tx::direct_note_pdas(&serde_json::from_value(request.clone()).unwrap()).unwrap();
    assert_eq!(pdas.nullifier_pda_hex, hex::encode(tx::find_program_address(&[note_out::MARK_SEED, &vault, &bytes(&account), &nf], &bridge).0));
    let mut input: DirectNoteStepInput = serde_json::from_value(request).unwrap();
    let plan = |input: &DirectNoteStepInput| tx::plan_direct_note_step(input).unwrap();
    let opening = plan(&input);
    assert_eq!(opening.phase, "open_run");
    assert_eq!(opening.run_pda_hex, pdas.run_pda_hex);
    assert!(opening.txs.iter().all(|t| t.bytes <= tx::MAX_LEGACY_PACKET));
    assert!(opening.txs.iter().filter(|t| t.initialize_buffer.is_some()).count() >= 2);
    let mut raw = [0u8; note_out::RUN_LEN];
    run.write(&mut raw);
    input.common.run_data_hex = hex::encode(raw);
    assert_eq!(plan(&input).phase, "stage_init");
    input.common.to_hex = hex::encode([0xAA; 32]);
    assert!(tx::plan_direct_note_step(&input).is_err());
    // The fee preview uses this tier's actual packet and verification counts.
    let cranks = dsig_solana_wire::prover::counted_cranks(notes::direct_key().0, &proof, 1_250_000).unwrap();
    assert_eq!((proof.proof_bytes.len(), opening.txs.len(), cranks.len() - 1), (178_600, 10, 28));
    // Pass the verifier's own final header to the planner and check that the
    // payment marks both nullifiers, including the dummy input's.
    let header = [
        &wire::STAGE_MAGIC[..], &[1; 32], &[6; 32], &proof.vk_digest, &proof.statements_root, cranks.last().unwrap(),
    ].concat();
    assert_eq!(header[wire::STAGE_PHASE], wire::PHASE_VERIFIED);
    input.common.to_hex = hex::encode(to);
    input.common.stage_data_hex = hex::encode(header);
    let pay = plan(&input);
    assert_eq!(pay.phase, "pay");
    assert_eq!(pay.txs.len(), 1);
    for n in run.nfs {
        let mark = tx::find_program_address(&[note_out::MARK_SEED, &vault, &bytes(&account), &n], &bridge).0;
        assert!(pay.txs[0].message_hex.contains(&hex::encode(mark)));
    }

    data[0] ^= 1;
    assert_ne!(read(&data).statement, proof.statements_root);

    // The same witness sent through the older receipt protocol must still
    // produce the one-nullifier escape proof under the receipt verifier's key.
    job[..8].copy_from_slice(b"SSQESCN1");
    let [receipt]: [ProvedNoteEscape; 1] = serde_json::from_slice(&solana2_escape::prove(&job).unwrap()).unwrap();
    let receipt_proof = receipt.proof.to_slab().unwrap();
    assert_eq!(receipt_proof.vk_digest, notes::note_key().1);
    assert_ne!(receipt_proof.vk_digest, proof.vk_digest);
    dsig_solana_wire::prover::verify_solana_slab_host(&notes::note_key().0, &receipt_proof).unwrap();
    let pins = notes::pins_bytes(&bytes(&inst), &verifier, 1);
    let head = [&[1][..], &vault, &state[..32], &3u64.to_le_bytes(), &pins, &to, &note.amount.to_le_bytes(), &nf, &root, &[0]].concat();
    assert_eq!(receipt.head_hex, hex::encode(head));
}

/// A note of an account whose tree grew to depth 20 leaves by the same job with a longer path, and its proof is under the key for that depth. The planner takes the key from the proof, and what it
/// uploads for a wide proof is the wide key. A path of a length that no circuit reads makes no proof.
#[test]
fn a_note_of_a_grown_tree_is_proved_under_the_wide_key() {
    use dreggference_wire::pool5::{POOL5_QUAD_MAX_DEPTH, POOL5_QUAD_ZERO_HASHES};
    use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
    let (vault, to, verifier) = ([8u8; 32], [7u8; 32], [5u8; 32]);
    let (inst, account) = ([1, 2, 3, 4], [9, 1, 1, 1]);
    let scope = scope(&inst, &account);
    let (sk, guard) = ([0x51; 32], [0x52; 32]);
    let note = DrgPool5Note::standard([0; 32], 900, owner_of(&sk, &guard), [9; 24]);
    let cm = note.commitment();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    tree.insert(cm).unwrap();
    let mut path = tree.opening(0).unwrap().0;
    path.extend((POOL5_QUAD_DEPTH..POOL5_QUAD_MAX_DEPTH).map(|l| QuadStep { position: 0, siblings: [POOL5_QUAD_ZERO_HASHES[l]; 3] }));
    let key = ShieldedKey { asset: 7, pool: [4; 50], slack: [4096; 2], floor: 1_000, epoch_slots: 2, out: Some(WayOut::by(verifier, 1)) };
    let growing = digest50(b"solana-squared.shielded-notes/v1", &[&1u32.to_le_bytes(), &cm]);
    let job = |depth: usize, magic: &[u8; 8]| {
        let root = quad_path_root(&cm, &path[..depth]);
        let commitment = digest50(b"solana-squared.shielded/v3", &[&growing, &root, &GlobalVerifier::new().commitment()]);
        let rec = [account, dg(&key.digest()[..32]), [5, 3, 0, 0], ZERO, dg(&commitment[..32]), [1, note.amount, 0, 0]];
        let accounts = lone(digit(&place(&account), 0), chain_from(ZERO, &rec));
        let a = chain_from(ZERO, &[accounts, [7; 4], [2, 3, 0, 0]]);
        let state = wide(&chain_from(ZERO, &[a, [8; 4], [1, 4, 5, 0]]));
        let blocks = [[&[[7; 4], [8; 4], [1, 2, 4, 5]][..], &rec].concat().as_flattened(), &[1], EMPTY.as_flattened()].concat();
        let opening = blocks.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>();
        let history = serde_json::json!({"epoch":0, "leaves":[hex::encode(cm)], "anchors":[hex::encode(root)], "spent":[]});
        let mut b = [&magic[..], &bytes(&inst), &vault, &state[..32], &3u64.to_le_bytes(), &to, &verifier, &[1], &bytes(&account), &scope, &root, &[17; 32]].concat();
        for item in [key.parts(CIRCUITS.each_ref()).concat(), opening, history.to_string().into_bytes()] {
            b.extend_from_slice(&(item.len() as u32).to_le_bytes());
            b.extend(item);
        }
        b.extend_from_slice(&1u32.to_le_bytes());
        b.extend([&sk[..], &guard, &note.owner_root, &note.asset_id, &note.amount.to_le_bytes(), &note.salt, &0u64.to_le_bytes()].concat());
        b.extend([&pool5_nullifier(&sk, &cm, 0, &scope)[..], &[0; 32], &[0], &0u32.to_le_bytes(), &[depth as u8]].concat());
        for step in &path[..depth] {
            b.push(step.position);
            b.extend_from_slice(step.siblings.as_flattened());
        }
        b
    };
    let expected = notes::wide_note_key().1;
    assert_ne!(expected, notes::note_key().1);
    // A vault that checks spends itself is of a network whose accounts stay at depth 12.
    assert!(solana2_escape::prove(&job(POOL5_QUAD_MAX_DEPTH, b"SSQESCD1")).is_err());
    {
        let magic = b"SSQESCN1";
        let [w]: [ProvedNoteEscape; 1] = serde_json::from_slice(&solana2_escape::prove(&job(POOL5_QUAD_MAX_DEPTH, magic)).unwrap()).unwrap();
        assert_eq!(w.proof.to_slab().unwrap().vk_digest, expected);
        for depth in [POOL5_QUAD_DEPTH - 1, POOL5_QUAD_DEPTH + 1, POOL5_QUAD_MAX_DEPTH - 1] {
            assert!(solana2_escape::prove(&job(depth, magic)).is_err(), "a path of {depth}");
        }
        // The address of the key that this payer would seal is of the proof's own digest.
        let request = serde_json::json!({
            "bridgeHex": hex::encode([3; 32]), "vaultHex": hex::encode(vault), "escapeVerifierHex": hex::encode([3; 32]), "exitVerifierHex": hex::encode(verifier),
            "notesAccountHex": hex::encode(bytes(&account)), "payerHex": hex::encode([1; 32]), "note": w, "salt": 7,
        });
        let own = tx::note_pdas(&serde_json::from_value(request).unwrap()).unwrap().own_vk_pda_hex;
        assert_eq!(own, hex::encode(tx::find_program_address(&[wire::VK_SEED, &[1; 32], &expected], &verifier).0));
    }
}
