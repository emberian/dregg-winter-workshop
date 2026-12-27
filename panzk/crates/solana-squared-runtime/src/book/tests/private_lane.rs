// SPDX-License-Identifier: AGPL-3.0-or-later
//! How much of a batch may be private: whoever settles lends Solana the rent of the account that shows it the batch's claims, which grows with all that anybody spends in private. What would make it longer
//! than every settler has the rent of ([`crate::l1_shown::MOST_OF_CLAIMS`]) waits, and nothing else does.

use panzk_zkvm::solana_squared::flow_curve::FlowSide;

use super::*;
use crate::l1_shown::{KEPT_FOR_EXITS, MOST_OF_CLAIMS, Shown};

#[test]
fn what_solana_cannot_be_shown_waits_and_exits_go_on() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 16, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1() && t.member.most_claims == MOST_OF_CLAIMS);
    let worth = |side, tick| pool.ladder.collateral(side, tick).unwrap();
    let paid = |r: &Result<Value, String>| r.as_ref().is_ok_and(|r| r["money"].is_string());

    let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    t.batch(&begins, vec![], &[]);
    let mut who: Vec<Trader> = (0..10).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    let sizes = |t: &Two| t.state.notes.as_ref().unwrap().l1_clearing_bytes(t.state.tip.slot + 1).unwrap();
    // Under the global dynamic-depth nullifier tree, advancing by an epoch — or by 10 years (400,000 epochs) —
    // adds zero openings and zero catchup bytes.
    let later = |t: &Two| t.state.notes.as_ref().unwrap().l1_clearing_bytes(t.state.tip.slot + 1 + pool.shielded.epoch_slots).unwrap();
    let ten_years = |t: &Two| t.state.notes.as_ref().unwrap().l1_clearing_bytes(t.state.tip.slot + 1 + 400_000 * pool.shielded.epoch_slots).unwrap();
    let allow = |t: &mut Two, bytes: usize| (t.sequencer.most_claims, t.member.most_claims) = (bytes, bytes);
    let fit = |t: &Two| t.member.orders_to_open(t.state.notes.as_ref().unwrap(), t.state.tip.slot + 1).unwrap();
    println!("global nullifier tree clears {} orders in a batch: {:?} bytes with none and for each", fit(&t), sizes(&t));
    assert_eq!(fit(&t), dsig_solana_wire::claim_run::shielded::MAX_FLOW_ORDERS);

    // There is room for three: the first three of five that wait are summed and paid, and the others go on waiting.
    let ((none, each), (none_next, then), (none_10y, each_10y)) = (sizes(&t), later(&t), ten_years(&t));
    assert_eq!((none_next, then), (none, each));
    assert_eq!((none_10y, each_10y), (none, each));
    allow(&mut t, KEPT_FOR_EXITS + SPARE_CLAIMS + none + 3 * each);
    let until = t.state.tip.slot + 3;
    let (buys, sells) = (worth(FlowSide::Buy, 75), worth(FlowSide::Sell, 50));
    let offers = [(false, buys, 75), (true, sells, 50), (false, 2 * buys, 75), (false, buys, 75), (true, sells, 50)];
    let orders: Vec<_> = offers.into_iter().zip(&mut who).map(|((sell, n, tick), w)| w.offer(&t, sell, n, tick, until).0).collect();
    let before = t.state.clone();
    let a = t.batch(&[], orders, &[]);
    assert_eq!(a.results.iter().map(|r| (r.is_ok(), paid(r))).collect::<Vec<_>>(), [(true, true), (true, true), (true, true), (true, false), (true, false)], "{:?}", a.results);
    let space = Shown::of(&t.member, &a.tape.claims, &a.proofs).unwrap().unwrap().space;
    assert!(space <= t.member.most_claims - KEPT_FOR_EXITS && space > none + 2 * each, "{space} bytes");

    // A sum of more than there is room for clears at nobody's: a maker that opened one all the same gets no other to sign it.
    allow(&mut t, KEPT_FOR_EXITS + none + 2 * each);
    assert!(again(&mut t.member, &before, &a.script, &a.header).map_or(true, |s| s.made != a.after.made));

    // Renewals have filled what they may, and there is room for four orders: those that wait and two more are paid, and another renewal is not taken.
    let ((none, _), (_, then)) = (sizes(&t), later(&t));
    allow(&mut t, KEPT_FOR_EXITS + SPARE_CLAIMS + none + 4 * then);
    let until = t.state.tip.slot + 3;
    let mut acts: Vec<_> = [(false, buys, 75), (true, sells, 50)].into_iter().zip(&mut who[8..]).map(|((sell, n, tick), w)| w.offer_with(&t, sell, n, tick, until, FlowOrderCrowd::TradeNow).0).collect();
    let note = who[6].notes(&t, NATIVE)[0];
    acts.push(who[6].renew(&t, &note));
    let a = t.batch(&[], acts, &[]);
    assert!(paid(&a.results[0]) && paid(&a.results[1]), "{:?}", a.results);
    assert!(a.results[2].as_ref().unwrap_err().starts_with(LANE_FULL));
    // Others have filled what trades may take. An order and a renewal are told so and for how long, and an exit goes on.
    let (none, each) = sizes(&t);
    allow(&mut t, KEPT_FOR_EXITS + none + each / 2);
    let until = t.state.tip.slot + 3;
    let order = who[5].offer(&t, false, buys, 75, until).0;
    let note = who[6].notes(&t, NATIVE)[0];
    let renewal = who[6].renew(&t, &note);
    let (mine, to) = (who[7].notes(&t, NATIVE)[0], [0x77; 32]);
    let lamports = 1_000_000;
    let exit = t.state.notes.as_ref().unwrap().exit(&mine, key_of(&to), lamports, 9, [0; 4], [5; 24], t.state.tip.slot + 1, t.member.profile(), [6; 32]).unwrap();
    let amm::Op::Exit { spend, .. } = exit.leg.op else { panic!("an exit") };
    let exit = MempoolAction::ShieldedExit { to_hex: hex::encode(to), lamports, fee: 9, spend_wire_hex: hex::encode(spend.to_bytes()), change: Some(a_record(&spend.made[0])), admission_hex: None };
    let a = t.batch(&[], vec![order, renewal, exit], &[]);
    for r in &a.results[..2] {
        let e = r.as_ref().unwrap_err();
        assert!(e.starts_with(LANE_FULL) && !e.contains("minutes at the latest") && e.contains("claims account budget"), "{e}");
    }
    assert!(a.results[2].is_ok(), "{:?}", a.results[2]);
    assert_eq!(a.exits, [Exit::pay(to, lamports)]);
}

/// A block of 35 days later: the private notes are as they were. Their epochs are of the ledger's slots, which are its batches, so time alone ends none and leaves a visitor nothing to end.
#[test]
fn quiet_weeks_end_no_epoch_of_the_notes() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 16, max_rounds: 1, ticket_bits: 0, slot_len: 1, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let m = made.manifest;
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    t.batch(&begins, vec![], &[]);
    let mut who: Vec<Trader> = (0..2).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    assert!(t.batch(&[], pays, &[]).results.iter().all(Result::is_ok));

    // At Devnet's 240 ms a slot.
    let quiet = 35 * 86_400_000 / 240;
    assert!(quiet > 6_000 * pool.shielded.epoch_slots);
    t.state.tip.slot += quiet;
    let until = t.state.ledger.slot + 3;
    let worth = |side, tick| pool.ladder.collateral(side, tick).unwrap();
    let orders = vec![who[0].offer_with(&t, false, worth(FlowSide::Buy, 75), 75, until, FlowOrderCrowd::TradeNow).0, who[1].offer_with(&t, true, worth(FlowSide::Sell, 50), 50, until, FlowOrderCrowd::TradeNow).0];
    let a = t.batch(&[], orders, &[]);
    assert!(a.results.iter().all(|r| r.as_ref().is_ok_and(|r| r["money"].is_string())), "{:?}", a.results);
    assert!(a.after.tip.slot > quiet && (a.after.ledger.slot, a.after.notes.as_ref().unwrap().epoch()) == (3, 0));
    assert!(Shown::of(&t.member, &a.tape.claims, &a.proofs).unwrap().unwrap().space < MOST_OF_CLAIMS);
}
