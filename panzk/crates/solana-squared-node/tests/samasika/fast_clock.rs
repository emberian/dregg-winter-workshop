// SPDX-License-Identifier: AGPL-3.0-or-later
//! Five real producer and committee state machines, their WALs, batch
//! provers and a proof-checking LiteSVM vault. The clock and links are
//! simulated. Latency ends at the first precommit certificate, not L1.
use super::*;
use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use solana_squared_node::{book::PublicPart, config::L1ExecutionKind, note_history::Told};
use trader::Trader;

const FIVE: [u64; 5] = [30, 25, 20, 15, 10];

fn network(proof: bool) -> Sim {
    let dir = tempfile::tempdir().unwrap();
    let mut o = KeygenOptions {
        two_gear: true, lease_slots: 3_000, drawn: Some([43; 32]),
        ..options(&FIVE, 32, 16, dir.path())
    };
    if proof {
        o.execution = L1ExecutionKind::in_room("open");
        o.wind_slots = KeygenOptions::new(dir.path()).wind_slots;
    }
    let mut s = Sim::with_prover(dir, o, None, proof);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    s
}

fn pause_primary(s: &mut Sim) {
    // The first view of height zero belongs to producer zero. Disable
    // its voting seat too, leaving only 70/100 of the raw stake.
    for p in [PeerId::Producer(0), PeerId::Committee(0)] {
        s.falls(p, false, 3_000);
    }
    s.until("a backup locks the deposits", 2_500, |s| s.locks.contains_key(&0));
    let (_, _, voters, elapsed) = &s.locks[&0];
    let signed: u64 = voters.iter().map(|i| FIVE[*i as usize]).sum();
    assert_eq!(signed, 70);
    assert!((1_200..2_500).contains(elapsed), "{elapsed} ms");
    println!("paused 30/100, backup locked at {elapsed} ms with {signed}/100");
    s.until("recovered stake sees the lock", 30_000, |s| s.now >= 3_000 && s.agree() && !s.blocks().is_empty());
    let b = &s.blocks()[0];
    assert_eq!(b.fast_view, Some(1));
    assert_eq!(b.producer, s.manifest.producers.as_ref().unwrap().keys().unwrap()[1]);
}

fn rest(s: &mut Sim) {
    s.until("settled all work", 240_000, |s| s.agree() && s.settled() == s.blocks().len() as u64);
    let before = (s.proposed.len(), s.locks.len(), s.settled(), s.slot_proofs.len());
    let at = s.acts.len();
    s.run(60_000);
    assert_eq!((s.proposed.len(), s.locks.len(), s.settled(), s.slot_proofs.len()), before);
    assert!(!s.acts[at..].iter().any(|a| a.1.starts_with("Settle")), "{:?}", &s.acts[at..]);
    println!("60 s idle, no proposals, proofs, locks or settlements at height {}", before.2);
}

#[test]
fn paused_primary_and_idle() {
    let mut s = network(false);
    pause_primary(&mut s);
    rest(&mut s);
}

#[test]
fn trade_to_lock_with_proof_settlement() {
    let mut s = network(true);
    assert_eq!(s.producer(0).status()["settled_by"], "proof");
    pause_primary(&mut s);
    s.until("first settlement", 240_000, |s| s.settled() > 0);
    let mut traders = [1, 2, 3, 4].map(Trader::new);
    for t in &mut traders {
        let action = MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(t.address().0) };
        let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action });
        s.until("a funded trader", 30_000, |s| s.replies.contains_key(&id));
        s.replies[&id].as_ref().unwrap();
    }
    s.until("one state before trading", 30_000, Sim::agree);
    let history = s.ask(PeerId::Producer(0), RpcRequest::GetNoteHistory { had: [0; 3] });
    let records: Told = serde_json::from_value(s.replies[&history].clone().unwrap()).unwrap();
    let mut latency = vec![];
    for (i, trader) in traders.iter_mut().enumerate() {
        trader.look(s.producer(0), &records.records);
        let (side, amount, limit) = if i % 2 == 0 { (FlowSide::Buy, SOL, 62) } else { (FlowSide::Sell, 100_000_000, 32) };
        let (action, _) = trader.offer(s.producer(0), side, amount, limit);
        let (start, seq) = (s.now, s.blocks().len() as u64);
        let id = s.ask(PeerId::Producer(3), RpcRequest::SubmitAction { action });
        s.until("order lock or refusal", 10_000, |s| s.locks.contains_key(&seq) || s.replies.contains_key(&id));
        if let Some(Err(e)) = s.replies.get(&id) { panic!("order {i}: {e}"); }
        let ms = s.locks[&seq].3 - start;
        s.until("the order is opened", 60_000, |s| s.replies.contains_key(&id) && s.agree());
        s.replies[&id].as_ref().unwrap();
        let body = PublicPart::from_bytes(&s.body(seq).public).unwrap();
        assert!(body.items.iter().any(|a| matches!(a.action, MempoolAction::FlowCurveOrder { .. })));
        let b = &s.blocks()[seq as usize];
        assert_eq!(b.fast_view, Some(0));
        assert_eq!(u64::from(b.fast_view.unwrap()) + 1, s.locks[&seq].1);
        assert!(s.locks[&seq].2.iter().map(|m| FIVE[*m as usize]).sum::<u64>() * 3 > 200);
        println!("trade {i} locked at seq {seq} after {ms} ms");
        latency.push(ms);
    }
    latency.sort_unstable();
    let median = (latency[1] + latency[2]) / 2;
    println!("Flow order to lock at 50 ms per link and 400 ms per slot: {latency:?}, median {median} ms");
    assert!(median < 1_500);
    assert!(s.slot_proofs.is_empty());
    rest(&mut s);
    assert!(s.acts.iter().any(|a| a.1 == "SettleTrustlessProof" && a.2.is_ok()));
}
