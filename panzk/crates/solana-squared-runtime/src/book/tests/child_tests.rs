// SPDX-License-Identifier: AGPL-3.0-or-later
//! A counter that came down from Solana goes on into a child of the ledger, is counted there, and comes back up; and it does when whoever collected the child's
//! messages has gone.

use super::*;
use crate::child::prove;
use dsig_solana_wire::crossing::BELOW;
use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Instruction, deposit_data, down_data, message, release_data, up_data};

fn signed(m: Vec<u8>, by: &SigningKey) -> SignedMessage {
    SignedMessage { signatures_hex: vec![hex::encode(by.sign(&m).to_bytes())], message_hex: hex::encode(m) }
}

fn between(data: Vec<u8>, child: [u8; 32]) -> Instruction {
    Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true), (child, false, true)], data }
}

/// The action that settles the child 0 by `above`, made from nothing but the state `kept`.
fn settles(t: &Two, kept: &Kept, above: SignedMessage, arrivals: Vec<Brought>, calls: Vec<SignedMessage>) -> Result<(MempoolAction, Kept), String> {
    let c = t.member.child(0).unwrap();
    let next = kept.next(&c, &above.read()?.0, &arrivals, &calls, |k| t.state.svm.get(k).map(|h| h.mark))?;
    let begun = std::time::Instant::now();
    let (z, after) = prove(&c, next, [7; 32])?;
    let batch_hex = child::batch_hex(&z);
    println!("a batch of the child: {} messages, proved in {:.2?}, {} bytes", calls.len(), begun.elapsed(), batch_hex.len() / 2);
    let arrivals = arrivals.iter().map(|(o, d)| [hex::encode(o), hex::encode(d)]).collect();
    Ok((MempoolAction::SettleChild { child: 0, above, arrivals, calls, batch_hex }, after))
}

#[test]
fn an_account_goes_into_a_child_and_comes_home_without_its_operator() {
    let dir = tempfile::tempdir().unwrap();
    let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let elf = std::fs::read(built).expect("scripts/emit-all panzk/crossing-counter-sbf");
    let programs = vec![crate::config::ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
    let options = KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    // The generated tree can run this guest. Keep the same tree but remove
    // its registered root for the refusal, then exercise both ledgers locally.
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let chain = |execution: &L1ExecutionKind| crate::config::chain_of([0; 50], execution, m.bin_profile(), &programs);
    assert!(chain(&m.execution).unwrap().is_some());
    let mut unregistered = m.execution.clone();
    let L1ExecutionKind::L1ZkProof { root, .. } = &mut unregistered;
    assert!(root.take().is_some());
    assert_eq!(chain(&unregistered).err().as_deref(), Some("the proof vault needs its registered sBPF evidence key"));
    let env = |n: u8| {
        let mut e = Env::local_steps(&m, &dir.path().join(n.to_string()));
        let chain = crate::config::deployed_chain(e.of.id, e.profile(), &programs).unwrap().unwrap();
        e.of.solana = Some(chain.digest());
        e.inst = e.of.instance();
        e.world.add(chain.clone());
        e.world.add_step(e.of);
        e.solana = Some(chain);
        e
    };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let chain = member.solana.clone().unwrap();
    let c = member.child(0).unwrap();
    let there = address_of(&c.key);
    let mut t = Two::new(sequencer, member, state);
    let (alice, bob) = (SigningKey::from_bytes(&[0x61; 32]), SigningKey::from_bytes(&[0x62; 32]));
    let (hers, his) = (alice.verifying_key().to_bytes(), bob.verifying_key().to_bytes());
    let counted = |n: u64| [&hers[..], &n.to_le_bytes()].concat();
    let mark = |n: u64| marked(2, &COUNTERS, &counted(n));
    let count = |n: u8| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (hers, true, false)], data: vec![n] };
    let (signs, bump) = solana_address::Address::find_program_address(&[dsig_solana_wire::crossing::SIGNER_SEED], &solana_address::Address::new_from_array(COUNTERS));
    let leave = |to: [u8; 32]| {
        let (none, bridge) = ((SYSTEM_PROGRAM_ID, false, false), (BRIDGE_PROGRAM, false, false));
        let accounts = vec![(COUNTER, false, true), (signs.to_bytes(), false, false), (hers, true, true), none, (to, false, false), none, none, none, bridge, (hers, true, true)];
        Instruction { program: COUNTERS, accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() }
    };

    // The counter comes down from Solana at 3, with lamports for alice and for bob. The child is opened by anybody.
    let purse = |to: [u8; 32]| Entry { of: Deposit::value(1_000_000, solana_key(&to)), brings: vec![] };
    let what = mark(3);
    let counter = Entry { of: Deposit { asset: NATIVE, amount: HELD, to: solana_key(&COUNTER), kind: ACCOUNT, back: [0x5e; 32], what }, brings: [&COUNTERS[..], &counted(3)].concat() };
    let a = t.take(vec![purse(hers), purse(his), counter], vec![MempoolAction::CreateAccount { vk: c.vk, commitment: Kept::new().ledger.root(), number: 0, signer_pubkey_hex: None }], &[]);
    assert_eq!(a.results, [Ok(json!({ "address_hex": hex::encode(there) }))]);

    // One signature of alice's: she counts to 5 here, and the counter and some lamports go down. The child's first batch, in the same transaction, counts it to 9.
    let into = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(hers, true, true), (there, false, true)], data: deposit_data(300_000, &solana_key(&hers)) };
    let down = signed(message(&chain, 0, &hers, &[count(2), leave(there), into, between(down_data(HELD, &mark(5)), there)]), &alice);
    let four = signed(message(&c.chain, 0, &hers, &[count(4)]), &alice);
    let kept = Kept::new();
    let sent = |n: u64| vec![(COUNTERS, counted(n))];
    assert!(settles(&t, &kept, down.clone(), sent(6), vec![]).is_err(), "other data than what goes down");
    assert!(settles(&t, &kept, down.clone(), sent(5), vec![signed(message(&chain, 0, &hers, &[count(4)]), &alice)]).is_err(), "a message for the ledger above");
    assert!(settles(&t, &kept, down.clone(), sent(5), vec![SignedMessage { signatures_hex: down.signatures_hex.clone(), ..four.clone() }]).is_err(), "a signature of another message");
    let (action, kept) = settles(&t, &kept, down.clone(), sent(5), vec![four.clone()]).unwrap();
    // A batch whose messages are not the proof's.
    let MempoolAction::SettleChild { child, above, arrivals, batch_hex, .. } = action.clone() else { unreachable!() };
    let other = MempoolAction::SettleChild { child, above, arrivals, batch_hex, calls: vec![] };
    let a = t.batch(&[], vec![other, action.clone(), action], &[]);
    assert_eq!(a.results.iter().map(Result::is_ok).collect::<Vec<_>>(), [false, true, false], "{:?}", a.results);

    // What is left here is a shell with the number that the counter came down from Solana under, and everybody has the child.
    let shell = &t.state.svm[&COUNTER];
    assert_eq!((shell.owner, shell.mark, &shell.data[..32]), (BELOW, 2, &there[..]));
    assert_eq!(net(&t.state.ledger.get(&c.key).unwrap().holds(), NATIVE), i128::from(HELD) + 300_000);
    assert_eq!(t.state.children[&0].svm[&COUNTER], Held { owner: COUNTERS, data: counted(9), mark: 2 });
    let a = t.batch(&[], vec![
        MempoolAction::Message { message_hex: four.message_hex.clone(), signatures_hex: four.signatures_hex },
        { let s = signed(message(&chain, 1, &hers, &[count(1)]), &alice); MempoolAction::Message { message_hex: s.message_hex, signatures_hex: s.signatures_hex } },
    ], &[]);
    assert!(a.results.iter().all(Result::is_err), "nobody counts it here: {:?}", a.results);

    // Whoever collected the child's messages is gone, with what it had. Bob reads the child from a node here, and brings the counter up on alice's signature below.
    drop(kept);
    let told = t.state.children[&0].told(&c, 0);
    let read = Kept::of_told(&told).unwrap();
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(COUNTER, false, true)], data: release_data(HELD, &mark(9)) };
    let home = signed(message(&c.chain, 1, &hers, &[leave(BRIDGE_PROGRAM), release]), &alice);
    let up = |n: u64| signed(message(&chain, 2, &his, &[between(up_data(HELD, &mark(n)), there)]), &bob);
    assert!(settles(&t, &read, up(5), vec![], vec![home.clone()]).is_err(), "as it left, and not as what it is");
    assert!(settles(&t, &read, up(9), vec![], vec![]).is_err(), "without her word");
    let (action, _) = settles(&t, &read, up(9), vec![], vec![home]).unwrap();
    let a = t.batch(&[], vec![action], &[]);
    assert!(a.results[0].is_ok(), "{:?}", a.results);
    assert_eq!(t.state.svm[&COUNTER], Held { owner: COUNTERS, data: counted(9), mark: 2 });
    assert_eq!((t.state.children[&0].batches, t.state.children[&0].svm.len()), (2, 0));
    assert_eq!(net(&t.state.ledger.get(&c.key).unwrap().holds(), NATIVE), 300_000);

    // Counted on here. A state without the child's does not read.
    let ten = signed(message(&chain, 3, &hers, &[count(1)]), &alice);
    t.batch(&[], vec![MempoolAction::Message { message_hex: ten.message_hex, signatures_hex: ten.signatures_hex }], &[]);
    assert_eq!(t.state.svm[&COUNTER].data, counted(10));
    let mut without = t.state.clone();
    without.children.clear();
    assert!(DeskState::from_bytes(&t.member, &without.to_bytes()).is_err());
}
