// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exercise the actual proof buffer, verifier and clean custody programs.
use super::*;
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use clean::{ExitLeaf, Kind};
use panzk_zkvm::solana_squared::slot_encrypt::{L1EpochPublicKey, seal_l1_epoch_envelope};
use ssqbdec1::Circuit;

const SOL: u64 = 1_500_000;
const CALL: u64 = 4_000_000;
const ESCAPE: u64 = 1_000_000;

// These test circuits cover the transport. Two gates constrain
// public words 20 and 21 (count/decimals and amount). Two more check the
// witness against both halves of the public frame in the binary tower.
fn circuit(count_or_decimals: u64, amount: u64) -> Circuit {
    let mut m = [[Ext3::ZERO; 256]; 4];
    for (g, value) in [count_or_decimals, amount].into_iter().enumerate() {
        m[2][4 * (2 * (20 + g) + 1) + g] = Ext3::ONE;
        m[3][g] = Ext3([value, 0, 0]);
    }
    for j in 0..32 {
        m[j / 16][4 * (2 * j + 1) + 2] = weight(j);
    }
    m[2][2] = Ext3::ONE;
    m[0][3] = Ext3::ONE;
    m[1][3 + 4] = Ext3::ONE;
    m[2][3 + 8] = Ext3::ONE;
    m[3][3] = Ext3::ONE;
    Circuit(m)
}

fn weight(j: usize) -> Ext3 {
    Ext3([1 + j as u64, 3, 5])
}

fn witness(frame: &[u8; 256]) -> [Ext3; 32] {
    let word = |j| Ext3([u64_at(frame, 8 * j).unwrap(), 0, 0]);
    let mut half = [Ext3::ZERO; 2];
    for j in 0..32 {
        half[j / 16] += weight(j) * word(j);
    }
    let mut w = [Ext3::ZERO; 32];
    w[0] = half[0] * half[1];
    w[1] = w[0] * word(0) + Ext3::ONE;
    w
}

// A rejected transaction also pays a fee. Compare the payer's balance net
// of all fees so a stranded account of any size fails the assertion.
fn funds(l: &InMemoryLiteSvmL1) -> u64 {
    let payer = l.payer().unwrap().pubkey();
    l.balance(payer.as_array()).unwrap() + l.rpc.fees_paid(&payer)
}

fn account(l: &InMemoryLiteSvmL1, key: Address) -> L1Account {
    l.account(&key.into()).unwrap().unwrap()
}

fn receipt(l: &InMemoryLiteSvmL1, at: Address, proof: &[u8], key: Address) {
    let a = account(l, at);
    let payer = l.payer().unwrap().pubkey();
    let seed = hex::encode(&sha256(proof)[..16]);
    let buffer = Pubkey::create_with_seed(&payer, &seed, &LOADER).unwrap();
    assert!(l.account(&buffer).unwrap().is_none());
    assert_eq!(a.owner, l.settings().unwrap().programs.decider);
    assert_eq!(a.data.len(), 448);
    assert_eq!(u64_at(&a.data, 0).unwrap(), CHECKED);
    assert_eq!(a.data[8..40], key);
    assert_eq!(a.data[40..72], buffer.to_bytes());
    assert_eq!(a.data[72..104], sha256(&proof[..ssqbdec1::HEADER]));
    assert_eq!(a.data[104..136], payer.to_bytes());
    assert_eq!(a.data[136..392], proof[..256]);
    assert_eq!(a.data[392..], [0; 56]);
}

// Bypass the client's receipt preflight, so the rejection comes from
// vault_node.so. Stm.refusal encodes check n as Custom(n + 1).
fn refused_settle(l: &InMemoryLiteSvmL1, at: Address, check: u32) {
    let payer = l.payer().unwrap();
    let v = l.vault_address;
    let out = l.record(vault::OUTBOX_V3_SEED, 0);
    let accounts = vault::settle_v3_accounts(
        payer.pubkey().to_bytes(),
        v,
        at,
        out.to_bytes(),
        [0; 32],
        v,
        v,
    )
    .map(|m| AccountMeta {
        pubkey: m.pubkey.into(),
        is_signer: m.is_signer,
        is_writable: m.is_writable,
    });
    let ix = l.ix(accounts.into(), vault::encode_settle_v3(None));
    let before = l.vault_data().unwrap();
    let err = l.send(&[ix], &[payer], HEAVY_UNITS).unwrap_err();
    assert!(err.contains(&format!("Custom({})", check + 1)), "{err}");
    assert_eq!(l.vault_data().unwrap(), before);
    assert!(l.account(&out).unwrap().is_none());
}

fn reject_bad_proofs(
    l: &InMemoryLiteSvmL1,
    m: &NetworkManifest,
    frame: &clean::Frame,
    proof: &[u8],
) {
    let before = funds(l);
    // Descriptor and first outer sumcheck word. Both must fail in call 1.
    for offset in [256, 400] {
        let mut bad = proof.to_vec();
        bad[offset] ^= 1;
        let err = l.verify_external(&bad, DECIDER_STATE, false).unwrap_err();
        assert!(err.contains("verifier phase 0:"), "{err}");
        assert_eq!(funds(l), before);
    }

    // Corrupt the last structure sibling and refresh its batch hash. This
    // reaches the fourth crank's Merkle checks with a consistent header.
    let mut bad = proof.to_vec();
    *bad.last_mut().unwrap() ^= 1;
    let batch = (bad.len() - ssqbdec1::HEADER) / ssqbdec1::CRANKS;
    let hash = sha256(&bad[bad.len() - batch..]);
    bad[ssqbdec1::HEADER - 32..ssqbdec1::HEADER].copy_from_slice(&hash);
    let err = l.verify_external(&bad, DECIDER_STATE, false).unwrap_err();
    assert!(err.contains("verifier phase 5:"), "{err}");
    assert_eq!(funds(l), before);

    // A different registration can prove this same frame. Even a checked
    // receipt from the right program cannot substitute for the pinned key.
    let mut other = circuit(3, SOL + CALL);
    other.0[3][3] = Ext3::ZERO;
    let mut w = witness(&frame.bytes());
    w[1] += Ext3::ONE;
    let id = other.key_id(sha256);
    let wrong = other.prove(sha256, id, &frame.bytes(), &w).unwrap();
    assert!(l.prove_decider_settlement(frame, &other, &w).is_err());
    let err = l.verify_external(&wrong, DECIDER_STATE, false).unwrap_err();
    assert!(err.contains("another proof or circuit"), "{err}");
    assert_eq!(funds(l), before);
    let mut alternative = m.clone();
    alternative.custody.as_mut().unwrap().batch_circuit = id;
    let prover = VaultClient::new(l.rpc.clone(), &alternative, l.payer.clone(), None).unwrap();
    let at = prover
        .verify_external(&wrong, DECIDER_STATE, false)
        .unwrap();
    receipt(l, at, &wrong, id);
    refused_settle(l, at, 309);
    prover.close_receipt(at).unwrap();
    assert_eq!(funds(l), before);
}

fn calls(l: &InMemoryLiteSvmL1, id: &Address) -> Vec<u8> {
    l.rpc
        .spent(id)
        .into_iter()
        .flat_map(|tx| tx.ops.into_iter().map(|(op, _)| op))
        .collect()
}

fn four_cranks_and_close(l: &InMemoryLiteSvmL1, id: &Address, start: usize) {
    let calls: Vec<_> = l
        .rpc
        .spent(id)
        .into_iter()
        .flat_map(|tx| tx.ops)
        .skip(start)
        .collect();
    assert_eq!(calls.iter().map(|c| c.0).collect::<Vec<_>>(), [1, 3, 3, 3, 2]);
    eprintln!("SSQBDEC1 opcodes and compute units {calls:?}");
}

#[test]
fn ssqbdec1_clean_vault_settles_claims_and_escapes() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        execution: L1ExecutionKind::in_room(format!("small:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 1,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    let (epoch, _) = L1EpochPublicKey::deal(0, 5, &[1; 7], &[0x55; 32]).unwrap();
    let batch = circuit(3, SOL + CALL);
    let escape = circuit(0, ESCAPE);
    let p = m.custody.as_mut().unwrap();
    p.epoch_key_hash = epoch.key_hash();
    p.batch_circuit = batch.key_id(sha256);
    p.escape_circuit = escape.key_id(sha256);
    let p = p.clone();
    let verifier = vault_program::decider_of(None)
        .unwrap()
        .expect("emit solift/decider");
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(&verifier))
        .unwrap();
    let v = l.vault_address;
    let payer = l.payer().unwrap().pubkey().to_bytes();
    let initial = vault::VaultV3::from_bytes(&l.vault_data().unwrap()).unwrap();
    assert_eq!(initial.decider_program, p.decider);
    assert_eq!(
        initial.vk_hash,
        vault::settle_vk_hash_v3(&HostKeccak256, &p.decider, &p.batch_circuit, &v)
    );
    assert_eq!(
        initial.escape_vk_hash,
        vault::escape_vk_hash_v3(&HostKeccak256, &p.decider, &p.escape_circuit, &v)
    );
    assert!(!calls(&l, &p.stake).is_empty());

    let mint = m.dregg_mint().unwrap();
    let source = associated_token_address(&payer, &mint);
    let recipient = m.finder_pubkey().unwrap();
    let dest = m.finder_tokens().unwrap();
    let tokens = |at| u64_at(&account(&l, at).data, 64).unwrap();
    l.rpc.give_dregg(m, &payer, 5_000).unwrap();
    // Seal before either deposit, without knowing a final queue position.
    let env = seal_l1_epoch_envelope(&epoch, &v, b"order", &[0xdd; 32]).unwrap();
    l.enqueue(Kind::Deposit, recipient, 12_000_000, None, &[], None)
        .unwrap();
    l.enqueue(
        Kind::Deposit,
        recipient,
        2_000,
        None,
        &[],
        Some((mint, source)),
    )
    .unwrap();
    l.seal_envelope(0, &env.envelope_hash(), &env.to_bytes(), None)
        .unwrap();
    let last = l.inbox_record(2).unwrap();
    assert_eq!(
        (last.kind, last.payload),
        (Kind::EpochEnvelope, env.to_bytes())
    );
    assert_eq!(tokens(source), 3_000);
    assert_eq!(l.head().unwrap().reserve, 12_000_000);

    let from = [0x33; 32];
    let tramp = m.trampoline_program_id().unwrap().unwrap();
    let caller = Pubkey::find_program_address(&[vault::CALLER_SEED, &v, &from], &tramp.into()).0;
    let payee = [0x52; 32];
    l.airdrop(caller.as_array(), 2_000_000).unwrap();
    l.airdrop(&payee, 2_000_000).unwrap();
    let call = [
        SYSTEM.as_ref(),
        &[0, 2],
        caller.as_ref(),
        &[1],
        &payee,
        &[1],
        &2u32.to_le_bytes(),
        &3_000_000u64.to_le_bytes(),
    ]
    .concat();
    let sol = ExitLeaf {
        mint: [0; 32],
        amount: SOL,
        decimals: 0,
        recipient,
        call_hash: [0; 32],
    };
    let exits = [
        sol,
        ExitLeaf {
            mint,
            amount: 400,
            decimals: 6,
            ..sol
        },
        ExitLeaf {
            recipient: caller.to_bytes(),
            amount: CALL,
            call_hash: ledger_run::bytes(&vault::call_digest(&from, &call)),
            ..sol
        },
    ];
    let frame = l.settlement_frame([0x71; 32], &exits, 3, None).unwrap();
    assert_eq!(frame.statement.consumed_inbox_chain, last.chain);
    let proof = l
        .prove_decider_settlement(&frame, &batch, &witness(&frame.bytes()))
        .unwrap();
    ssqbdec1::verify(sha256, p.batch_circuit, &frame.bytes(), &proof).unwrap();
    assert_eq!(proof.len(), 392_152);
    reject_bad_proofs(&l, m, &frame, &proof);

    let before = funds(&l);
    let (partial, checked) = l.crank_decider(&proof, false).unwrap();
    assert!(!checked);
    refused_settle(&l, partial, 307);
    l.cancel_decider(&proof).unwrap();
    assert_eq!(funds(&l), before);
    let start = calls(&l, &p.decider).len();
    let (at, checked) = l.crank_decider(&proof, false).unwrap();
    assert!(!checked);
    assert_eq!(u64_at(&account(&l, at).data, 0).unwrap(), 3);
    assert_eq!(l.verify_external(&proof, DECIDER_STATE, false).unwrap(), at);
    receipt(&l, at, &proof, p.batch_circuit);
    assert_eq!(funds(&l) + account(&l, at).lamports, before);
    l.verify_and_settle(&frame, &proof, DECIDER_STATE).unwrap();
    four_cranks_and_close(&l, &p.decider, start);
    assert!(l.account(&at.into()).unwrap().is_none());
    let out = l
        .account(&l.record(vault::OUTBOX_V3_SEED, 0))
        .unwrap()
        .unwrap();
    assert_eq!(funds(&l) + out.lamports, before);
    let head = l.head().unwrap();
    assert_eq!(
        (head.batch, head.consumed, head.state),
        (1, 3, frame.statement.post_root)
    );
    assert_eq!(calls(&l, &l.program_id), [1, 2, 2, 2, 3]);

    let balance = l.balance(&recipient).unwrap();
    let previous = tokens(dest);
    l.claim_exit(0, &exits, 0, None).unwrap();
    assert_eq!(l.balance(&recipient).unwrap(), balance + SOL);
    l.claim_exit(0, &exits, 1, Some(dest)).unwrap();
    assert_eq!(tokens(dest), previous + 400);
    l.invoke_exit(0, &exits, 2, &from, &call, [0; 32], vec![])
        .unwrap();
    assert_eq!(l.balance(&payee).unwrap(), 5_000_000);
    assert_eq!(l.balance(caller.as_array()).unwrap(), 3_000_000);
    assert!(l.unclaimed(0, 3).unwrap().is_empty());
    assert_eq!(calls(&l, &tramp).len(), 1);

    l.warp_slots(head.wind + 1).unwrap();
    let item = vault::EscapeStatementV3 {
        instance_id: v,
        frozen_state_root: head.state,
        escape_item_id: [0xab; 32],
        mint: [0; 32],
        recipient,
        decimals: 0,
        amount: ESCAPE,
    };
    let proof = l
        .prove_decider_escape(&item, &escape, &witness(&item.to_bytes()))
        .unwrap();
    ssqbdec1::verify(sha256, p.escape_circuit, &item.to_bytes(), &proof).unwrap();
    let start = calls(&l, &p.decider).len();
    let before = funds(&l);
    let at = l.verify_external(&proof, DECIDER_STATE, true).unwrap();
    receipt(&l, at, &proof, p.escape_circuit);
    let balance = l.balance(&recipient).unwrap();
    l.escape_frozen(at, None).unwrap();
    assert!(l.escape_frozen(at, None).is_err());
    assert_eq!(l.balance(&recipient).unwrap(), balance + ESCAPE);
    l.close_receipt(at).unwrap();
    four_cranks_and_close(&l, &p.decider, start);
    assert!(l.account(&at.into()).unwrap().is_none());
    let nullifier = l.pda(&[b"SSQESCAP", &v, &item.escape_item_id]);
    let rent = l.account(&nullifier).unwrap().unwrap().lamports;
    assert_eq!(funds(&l) + rent, before);
    assert_eq!(l.head().unwrap().reserve, 12_000_000 - SOL - CALL - ESCAPE);
}
