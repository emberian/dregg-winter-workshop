// SPDX-License-Identifier: AGPL-3.0-or-later
//! A producer that breaks the rules puts a batch into its block that no node can open or prove. All others keep it off their chains, and another block takes its number.
use super::*;
use solana_squared_node::book::PublicPart;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};

/// The batches that were bent, by the clock of the network.
static BENT: [AtomicU64; 2] = [AtomicU64::new(0), AtomicU64::new(0)];

fn network(two_gear: bool, breaks: u32, how: fn(&mut PublicPart)) -> Sim {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear, ..options(&[30, 25, 20, 15, 10], 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.bends = Some((PeerId::Producer(breaks), how));
    s.nodes.get_mut(&PeerId::Producer(breaks)).unwrap().as_mut().unwrap().bends_its_batches(how);
    s
}

/// The producer with the most stake says prices with which no fee adds up. A payment in such a batch makes it one that nobody can run.
fn a_batch_that_nobody_can_run_stops_nothing(two_gear: bool) {
    fn bend(p: &mut PublicPart, clock: usize) {
        if p.items.iter().any(|i| matches!(i.action, MempoolAction::TransferOrExit { .. })) {
            p.prices = [u64::MAX; 3];
            BENT[clock].fetch_add(1, Relaxed);
        }
    }
    let mut s = network(two_gear, 0, if two_gear { |p| bend(p, 1) } else { |p| bend(p, 0) });
    let bent = || BENT[usize::from(two_gear)].load(Relaxed);
    s.until("a batch", 100_000, |s| s.settled() >= 1);
    let kept_off = |s: &Sim| s.alerts.iter().filter(|a| a.1 == "block_not_taken").count();
    let mut n = 0;
    while bent() == 0 || n < 6 {
        assert!(n < 60, "the producer that breaks the rules made no batch with a payment");
        let from = s.producer(1);
        let slot = from.head().unwrap().ledger.slot + 1;
        let pay = s.pay_by(from, slot, &user(n % 4), [0x70; 32], 1_000, 0);
        s.ask(PeerId::Producer((n % 5) as u32), RpcRequest::SubmitAction { action: pay });
        s.run(4_000);
        n += 1;
    }
    let at = s.producer(1).chain().unwrap().locked();
    println!("{n} payments, {} bent batches, {} words of blocks kept off, {at} blocks locked, {} on L1", bent(), kept_off(&s), s.settled());
    s.l1.deposit(SOL, &solana_key(&address(&user(3))), None).unwrap();
    s.until("three more batches on L1", 600_000, |s| {
        if s.now % 20_000 == 0 && two_gear { s.l1.deposit(1_000, &solana_key(&address(&user(3))), None).unwrap(); }
        s.settled() >= at + 3
    });
    assert!(kept_off(&s) > 0);
    check_chain(&s);
}

#[test]
fn a_batch_that_nobody_can_run_is_on_no_chain() {
    a_batch_that_nobody_can_run_stops_nothing(false);
}

#[test]
fn a_batch_that_nobody_can_run_is_never_locked_on_two_gears() {
    a_batch_that_nobody_can_run_stops_nothing(true);
}

/// What a stranger can seal, and no maker sees before the lock: nothing at all, noise, payments that cannot be, what no envelope may hold, and what this ledger has no use for. Each is opened, its sender hears
/// that it did nothing, and the network goes on.
fn junk_in_envelopes_stops_nothing(two_gear: bool) {
    use panzk_zkvm::solana_squared::slot_encrypt::SealedPayload;
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions { two_gear, ..options(&[30, 25, 20, 15, 10], 160, 16, dir.path()) };
    let mut s = Sim::configured(dir, o, None);
    s.until("a batch", 100_000, |s| s.settled() >= 1 && s.agree());
    let slot = |s: &Sim| s.producer(1).head().unwrap().ledger.slot;
    let pay = |s: &Sim, u: usize, lamports: u64, slot: u64| s.pay_by(s.producer(1), slot, &user(u), [0x71; 32], lamports, 0);
    let json = |a: &MempoolAction| serde_json::to_vec(a).unwrap();
    let raw = |v: Value| serde_json::to_vec(&v).unwrap();
    let h = |b: u8, n: usize| hex::encode(vec![b; n]);
    let now = slot(&s);
    let mut free = pay(&s, 1, 5, now + 3);
    if let MempoolAction::TransferOrExit { fee, .. } = &mut free {
        *fee = u64::MAX;
    }
    let faucet = json(&MempoolAction::ShieldedFaucet { payment_address_hex: h(7, 1216) });
    let all: Vec<(&str, Vec<u8>)> = vec![
        ("nothing", vec![]), ("noise", (0..900u32).map(|i| (i * 7919 >> 3) as u8).collect()), ("an empty object", b"{}".to_vec()),
        ("more than there is", json(&pay(&s, 0, u64::MAX / 2, now + 2))), ("a slot to come", json(&pay(&s, 1, 7, now + 100_000))), ("a slot that is over", json(&pay(&s, 1, 7, 1))), ("a fee of everything", json(&free)),
        ("the faucet", faucet),
        ("a treasury's payment", raw(serde_json::json!({ "kind": "treasury_pay", "address_hex": h(3, 32), "payouts": [[h(4, 32), u64::MAX], [h(5, 32), u64::MAX]], "vault_proof_wire_hex": h(6, 300), "wires": [u64::MAX, 1, 2] }))),
        ("a ticket's reservation", raw(serde_json::json!({ "kind": "reserve_blind_ticket", "payer_hex": h(3, 32), "signature_hex": h(3, 64) }))),
        ("a claim of a name", SealedPayload::ObliviousHandleClaim { handle_commitment: [1; 32], owner_root: [2; 32], lease_epochs: u32::MAX, claim_witness: vec![9; 700] }.to_bytes()),
        ("a turn of no agent", SealedPayload::SovereignAgentTurn { agent_key: [1; 32], episode_nonce: u64::MAX, reply_encrypt_pk: [3; 32], message_bytes: vec![255; 700] }.to_bytes()),
        ("a bounty of nobody", SealedPayload::ZoleanSupercompilerBounty { bounty_account: [1; 32], submitter_owner: [2; 32], claimed_wcet_cycles: 0, slbc_bytes: vec![1; 300], slrn_bytes: vec![2; 300], ratchet_cert_bytes: vec![3; 300] }.to_bytes()),
        ("an intent", SealedPayload::CombinatorialIntent { escrow_note_cm: [8; 32], max_total_debit: u64::MAX, min_fill_bps: u16::MAX, expiry_log_seq: u64::MAX, legs: vec![] }.to_bytes()),
        ("a payment as it should be", json(&pay(&s, 2, 11, now + 2))),
    ];
    let asked: Vec<u64> = (0..all.len()).map(|i| s.ask(PeerId::Producer(i as u32 % 5), trader::asks_ticket())).collect();
    s.until("the tickets", 240_000, |s| asked.iter().all(|a| s.replies.contains_key(a)));
    s.until("one chain", 120_000, Sim::agree);
    let mut sent = vec![];
    for (id, (what, plain)) in asked.iter().zip(&all) {
        let told = s.replies[id].clone().unwrap_or_else(|e| panic!("no ticket for {what}: {e}"));
        let (_, sealed) = trader::envelope(&s.manifest, &told, plain);
        sent.push((*what, s.ask(PeerId::Producer(sent.len() as u32 * 2 % 5), RpcRequest::SubmitAction { action: sealed })));
    }
    s.until("an answer to each", 240_000, |s| sent.iter().all(|x| s.replies.contains_key(&x.1)));
    for (what, id) in &sent {
        println!("{what}: {:?}", s.replies[id]);
    }
    let bad: Vec<_> = s.live().filter(|n| matches!(n.0, PeerId::Producer(_)) && n.1.status().to_string().contains("nobody can prove")).map(|n| n.0).collect();
    assert!(bad.is_empty(), "{bad:?} stand still");
    let at = s.producer(1).chain().unwrap().locked();
    s.l1.deposit(SOL, &solana_key(&address(&user(3))), None).unwrap();
    s.until("one more batch on L1", 400_000, |s| s.settled() > at);
    s.until("one state", 60_000, Sim::agree);
    check_chain(&s);
}

#[test]
fn junk_in_envelopes_does_nothing() {
    junk_in_envelopes_stops_nothing(false);
}

#[test]
fn junk_in_envelopes_on_two_gears() {
    junk_in_envelopes_stops_nothing(true);
}
