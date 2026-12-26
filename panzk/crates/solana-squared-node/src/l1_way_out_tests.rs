// SPDX-License-Identifier: AGPL-3.0-or-later
//! A Solana key, an Ed25519 key and a tree of one-time keys each have their lamports out of a frozen vault that settled by proofs, by the programs that Lean writes: `vault_node.so` and `escape_item.so`. What the
//! verifier leaves of the one batch is laid here, so the statement is the batch's and no proof is made.

use super::*;
use crate::book::{DeskState, Env, PLAIN, PublicPart, assemble};
use crate::cli::{KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::vault_program;
use dsig_solana_wire::claim_run::{bytes, dg};
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::step::claims::vk_of;

#[test]
fn each_owner_has_theirs_out_of_a_frozen_proof_vault() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = generate_cluster_configs(&KeygenOptions {
        pool: false,
        custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let m = &mut made.manifest;
    // What keygen does for a network that names its batches' circuit alone. One that names both has one program for both.
    assert_eq!(pinned(m, [1; 32], [2; 32], || unreachable!()).unwrap(), ([2; 32], None));
    let (name, program) = pinned(m, [1; 32], [0; 32], || Ok([0x5E; 32])).unwrap();
    assert_eq!((name, program), (escape_pins(m).unwrap().circuit_id(), Some([0x5E; 32])));
    let p = m.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit, p.escape_verifier) = ([1; 32], name, program);
    let p = p.clone();
    let l = bootstrap_l1_with_verifier(m, vault_program::LEAN, &made.keys_dir, Some(vault_program::LEAN)).unwrap();

    // A Solana key's own address, and the addresses of the accounts that two other keys would make.
    let (ann, signs, tree) = (Keypair::new_from_array([11; 32]), Keypair::new_from_array([12; 32]), Keys::new([13; 32]));
    let of = |vk, number| Unmade { vk, floor: None, commitment: PLAIN, number };
    let (hers, his) = (of(vk_of(&VkDesc::Signer(signs.pubkey().to_bytes())), 0), of(tree.vk(), 3));
    let all: [(Address, u64); 3] = [(ann.pubkey().to_bytes(), 12_000_000), (*bytes(&hers.address()), 5_000_000), (*bytes(&his.address()), 7_000_000)];
    for (to, n) in all {
        l.enqueue(clean::Kind::Deposit, to, n, None, &[], None).unwrap();
    }
    let mut env = Env::new(m, None, &made.keys_dir).unwrap();
    let genesis = DeskState::genesis(&env, m).unwrap();
    let s = l.observe_vault().unwrap();
    let entries = s.pending_deposits.iter().map(|d| hex::encode(d.to_entry().unwrap().to_bytes())).collect();
    let public = PublicPart { slot: 1, inbox: s.inbox, deposits: entries, prices: [1, 1, 1_000], ..PublicPart::default() };
    let a = assemble(&mut env, &genesis, &public, &[], false).unwrap();
    let frame = a.root_public_frame(&l, None).unwrap();
    let payer = l.payer().unwrap().pubkey().to_bytes();
    l.rpc.put(&[0x81; 32], &p.decider, frame.statement.to_verified_receipt(&p.batch_circuit, &[1; 32], &[2; 32], &payer).to_vec()).unwrap();
    l.settle_receipt([0x81; 32], &frame).unwrap();
    // One more comes, and no batch.
    l.enqueue(clean::Kind::Deposit, [0xA1; 32], 900_000, None, &[], None).unwrap();

    let ledger = &a.after.ledger;
    let to = [0xB0; 32];
    let opened = all.map(|(k, _)| ledger.escape(&dg(&k), SELF).unwrap().split_off(1));
    let signature = |k: &Keypair, key: &Root, to: &Address| <[u8; 64]>::from(k.sign_message(&wide(&wind_out::consent(&l.vault_address, key, to))));
    let out = |i: usize, to: Address, unmade: Option<&Unmade>, holder: Holder<'_>| l.way_out(m, &WayOut { key: dg(&all[i].0), to, opening: &opened[i], unmade, holder });
    assert!(out(0, to, None, Holder::Itself(&ann)).unwrap_err().contains("still settles"));
    l.warp_slots(m.wind_slots + 1).unwrap();

    let (reserve, had) = (l.head().unwrap().reserve, l.balance(&to).unwrap());
    // Another's key, and one that signed for somebody else.
    assert!(out(0, to, None, Holder::Itself(&signs)).is_err());
    assert!(out(1, to, Some(&hers), Holder::Signer(signature(&ann, &hers.address(), &to), ann.pubkey().to_bytes())).is_err());
    assert!(out(1, to, Some(&hers), Holder::Signer(signature(&signs, &hers.address(), &[0xE0; 32]), signs.pubkey().to_bytes())).is_err());
    assert_eq!((l.head().unwrap().frozen, l.head().unwrap().reserve), (false, reserve));

    let mut paid = 0;
    let by = |i: usize| match i {
        0 => Holder::Itself(&ann),
        1 => Holder::Signer(signature(&signs, &hers.address(), &to), signs.pubkey().to_bytes()),
        _ => Holder::OneTime(&tree),
    };
    for (i, unmade) in [None, Some(&hers), Some(&his)].into_iter().enumerate() {
        println!("{i}: {} units", out(i, to, unmade, by(i)).unwrap());
        paid += all[i].1;
        assert_eq!((l.balance(&to).unwrap(), l.head().unwrap().reserve, l.head().unwrap().frozen), (had + paid, reserve - paid, true));
        l.warp_slots(1).unwrap();
        assert!(out(i, to, unmade, by(i)).is_err(), "once");
    }
    // What is left is the entry that no batch took, and it goes back.
    assert_eq!(l.head().unwrap().reserve, 900_000);
    l.reclaim(3, None).unwrap();
    assert_eq!(l.head().unwrap().reserve, 0);
}
