// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registration and exit use CLI processes against stake.so. Handoff
//! messages and the Flow ceremony run between the actors in this test.
#![cfg(feature = "litesvm-backend")]

use std::path::Path;
use std::process::Command;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::{
    flow_curve::FlowSeatSecret,
    flow_handover::ceremony::{Member, Operator, Plan, Public},
    operator::{Certificate, certified, follow},
};
use solana_signer::Signer as _;
use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, load_ed25519_signing_key, load_solana_keypair, write_secret_0600};
use solana_squared_node::l1::{InMemoryLiteSvmL1, L1Adapter as _, LiteSvmRpcServer, clean::stake_epoch::Reply};
use solana_squared_node::vault_program;

fn finish(plan: &Plan<'_>, messages: &[Vec<u8>], recipients: &[&Operator]) -> (Public, Vec<FlowSeatSecret>) {
    let transcript = plan.collect(messages).unwrap();
    let pending: Vec<_> = recipients.iter().enumerate().map(|(i, op)| transcript.receive(i as u16, op).unwrap()).collect();
    let receipts: Vec<_> = pending.iter().map(|p| p.receipt().to_vec()).collect();
    let key = transcript.finish(&receipts).unwrap();
    let shares = pending.into_iter().map(|p| p.activate(&key).unwrap()).collect();
    (key, shares)
}

#[test]
fn a_bond_a_reply_a_share_and_a_vote() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        drawn: Some([0x47; 32]), producers: vec![1; 4], seats: 8, pool: false, tickets: 0,
        max_seqs: 4, provers: 1, relays: Some(0), custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([0x77; 32]))),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let mut m = made.manifest;
    let programs = m.custody.as_mut().unwrap();
    programs.batch_circuit = [0x61; 32];
    programs.escape_circuit = [0x62; 32];
    programs.epoch_key_hash = [0x63; 32];
    let load = |name: &str| load_solana_keypair(made.keys_dir.join(name)).unwrap();
    let verifier = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so")).unwrap();
    let l1 = InMemoryLiteSvmL1::open_with_verifier(
        &m, vault_program::LEAN, load("authority.key"), load("payer.key"), load("operator.key"), Some(&verifier),
    ).unwrap();
    let founders: Vec<_> = (1..4).map(|i| load(&format!("producer-{i}.key"))).collect();
    for key in &founders {
        l1.airdrop(key.pubkey().as_array(), 1_000_000_000).unwrap();
    }
    l1.stake_producers(&m, founders).unwrap();
    let rpc = LiteSvmRpcServer::spawn(&l1, "127.0.0.1:0").unwrap();
    m.l1_rpc_url = rpc.url.clone();
    let manifest = dir.path().join("network.toml");
    m.save(&manifest).unwrap();
    let run = |cmd: &str, args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .arg(cmd).arg("--manifest").arg(&manifest).args(args).output().unwrap();
        assert!(out.status.success(), "{cmd}: {}", String::from_utf8_lossy(&out.stderr));
    };
    let old = m.handoff().unwrap();
    let members = m.member_pubkeys().unwrap();
    let stake = m.min_bond;
    assert_eq!(m.stakes(), vec![stake; 4]);
    let owner = load("operator.key").pubkey();
    let available = || l1.dregg(owner.as_array()).unwrap().unwrap();
    let before = available();
    let base = l1.observe_vault().unwrap();
    let cold = made.keys_dir.join("operator.key");
    let cold = cold.to_str().unwrap();
    let hot = dir.path().join("hot.key");
    write_secret_0600(&hot, &[0x59; 32]).unwrap();
    let guest = load_solana_keypair(&hot).unwrap().pubkey();
    let approval = dir.path().join("vote.bin");
    let amount = stake.to_string();
    run("stake-approve", &["--signer-key", hot.to_str().unwrap(), "--funder", &owner.to_string(),
        "--amount", &amount, "--out", approval.to_str().unwrap()]);
    run("stake-submit", &["--funder-key", cold, "--staker", &guest.to_string(),
        "--amount", &amount, "--approval", approval.to_str().unwrap()]);
    assert_eq!(available(), before - stake);
    assert_eq!(l1.observe_vault().unwrap().tables, base.tables);

    let mut signers: Vec<SigningKey> = (0..4).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    signers.push(load_ed25519_signing_key(&hot).unwrap());
    let actor = |key: &[u8; 32]| signers.iter().position(|k| k.verifying_key().as_bytes() == key).unwrap();
    let ops: Vec<_> = signers.iter().enumerate().map(|(i, s)| Operator::new(s.clone(), [0x30 + i as u8; 32])).collect();
    let replies: Vec<_> = (0..5).map(|i| Reply::sign(&signers[i], &ops[i], &old, &[7; 32], stake)).collect();
    let propose = |rs: &[Reply]| l1.stake_proposal(&old, [7; 32], rs);
    assert_eq!(propose(&replies[..4]).unwrap().weights(), &[stake; 4]);
    assert!(propose(&[replies[0].clone(), replies[0].clone()]).is_err());
    assert!(l1.stake_proposal(&old, [8; 32], &replies).is_err());
    let stale = Reply::sign(&signers[4], &ops[4], &old, &[7; 32], stake - 1);
    assert!(propose(&[stale]).is_err());
    let mut forged = replies.clone();
    forged[4].signature[0] ^= 1;
    assert!(propose(&forged).is_err());
    let next = propose(&replies).unwrap();
    assert_eq!(next.weights(), &[stake; 5]);
    let mut reversed = replies.clone();
    reversed.reverse();
    assert_eq!(next.entry().to_bytes(), propose(&reversed).unwrap().entry().to_bytes());
    let votes = |n: usize| (0..n).map(|i| (i as u32, signers[i].sign(&next.entry().to_bytes()).to_bytes())).collect::<Vec<_>>();
    assert!(next.certify(&members, &m.stakes(), votes(2)).is_err());
    let mut premature = votes(2);
    premature.push((2, signers[4].sign(&next.entry().to_bytes()).to_bytes()));
    assert!(next.certify(&members, &m.stakes(), premature).is_err());

    // Hand the four old shares over to five recipients without recreating
    // the secret. Each operator opens and acknowledges only its own packet.
    let old_ops: Vec<_> = ops[..4].iter().collect();
    let registered = old_ops.iter().zip(&members).map(|(op, key)| Member::verify(*key, &op.registration()).unwrap()).collect();
    let start = Plan::new(old.instance, [3; 32], 0, 1, 3, registered, None).unwrap();
    let messages: Vec<_> = (0..4).map(|i| start.deal(i as u16, &ops[i]).unwrap()).collect();
    let (public, shares) = finish(&start, &messages, &old_ops);
    let (plan, owners) = next.deal(1, 1, Some((&public, vec![0, 1, 2]))).unwrap();
    let recipients: Vec<_> = owners.iter().map(|i| &ops[actor(&next.voters()[*i])]).collect();
    let messages: Vec<_> = (0..3).map(|i| plan.reshare(&shares[i], [0x80 + i as u8; 32]).unwrap()).collect();
    let (current, held) = finish(&plan, &messages, &recipients);
    let at = next.voters().iter().position(|k| k == guest.as_array()).unwrap();
    assert!(held[owners.iter().position(|i| *i == at).unwrap()].is_of(current.key()));
    let joined = next.certify(&members, &m.stakes(), votes(3)).unwrap();
    assert_eq!(follow(&old, std::slice::from_ref(&joined)).unwrap().to_bytes(), next.entry().to_bytes());

    // The guest supplies the deciding vote in the new epoch.
    let vote = |i: usize| (i as u32, signers[actor(&next.voters()[i])].sign(b"batch 1").to_bytes());
    let mut cert = Certificate { members: next.voters().to_vec(), stakes: next.weights().to_vec(),
        signatures: (0..5).filter(|i| *i != at).take(3).map(vote).collect() };
    assert!(!certified(next.entry(), b"batch 1", &cert));
    cert.signatures.push(vote(at));
    assert!(certified(next.entry(), b"batch 1", &cert));

    // Silence expires at the next certified change. Even a replay with the
    // same closing bytes cannot count for a different predecessor.
    assert!(l1.stake_proposal(next.entry(), [7; 32], &replies).is_err());
    let answers: Vec<_> = (0..4).map(|i| Reply::sign(&signers[i], &ops[i], next.entry(), &[9; 32], stake)).collect();
    let back = l1.stake_proposal(next.entry(), [9; 32], &answers).unwrap();
    let remaining = (0..5).filter(|i| *i != at).map(|i| (i as u32, signers[actor(&next.voters()[i])].sign(&back.entry().to_bytes()).to_bytes()));
    let left = back.certify(next.voters(), next.weights(), remaining).unwrap();
    assert_eq!(follow(&old, &[joined, left]).unwrap().committee_size, 4);
    assert!(!back.voters().contains(guest.as_array()));
    run("unstake", &["--funder-key", cold, "--staker", &guest.to_string()]);
    assert!(propose(&replies).is_err(), "an unbonding guest no longer has an active bond");
    let release = l1.staker(guest.as_array()).unwrap().unwrap().release;
    l1.warp_slots(release + 1).unwrap();
    run("release", &["--funder-key", cold, "--staker", &guest.to_string()]);
    assert_eq!(available(), before);
    assert!(l1.staker(guest.as_array()).unwrap().is_none());
}
