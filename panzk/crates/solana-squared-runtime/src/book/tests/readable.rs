// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node saved, it can read, and what the batches published is enough for whoever has no node to ask.

use super::*;
use crate::da::recovery::Recovered;

/// A ledger inside that many batches settled, and one inside that, come back from what those batches published and from nothing else: whoever leaves a frozen vault has no node to ask. And what a batch
/// publishes of them is as long as what it did, however large they have become: nobody asks how long it is before the batch is locked.
#[test]
fn ledgers_inside_come_back_from_what_many_batches_published() {
    use crate::below::{Act, Kept, Next};
    use panzk_zkvm::solana_squared::step::child;
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let code = *env.code_below().unwrap();
    let mut recovered = Recovered::default();
    recovered.ledger = state.ledger.clone();
    // A batch of the network that does `does`, and leaves the ledgers `below`: how much it published.
    let mut batch = |state: &mut DeskState, below: BTreeMap<Root, Arc<Kept>>, does: &dyn Fn(&mut Batch)| {
        let mut b = Batch::new(env.inst, &state.ledger);
        b.tick();
        does(&mut b);
        let after = DeskState { seq: state.seq + 1, ledger: b.ledger().clone(), below, ..state.clone() };
        let mut tape = b.proving_tape();
        tape.far.extend(crate::da::recovery::beside(state, &after).unwrap());
        let data = tape.published();
        recovered.take(state.seq, &data).unwrap();
        recovered.whole(Some(&code)).unwrap();
        assert!(recovered.ledger.root() == after.ledger.root() && recovered.below == after.below, "batch {} came back otherwise", state.seq);
        *state = after;
        data.len()
    };
    let settles = |n: u64, at: Root, post: Root| Transaction { salt: [n, 1, 0, 0], legs: vec![leg(at, post, 0, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() };
    let begin = |b: &mut Batch| { let _ = b.register(code.vk()); b.create(code.vk(), None, Ledger::default().root(), 0).unwrap(); };
    let at = home_of(&code.vk(), None, &Ledger::default().root(), 0);
    batch(&mut state, BTreeMap::new(), &begin);
    let (outer, inner) = (child::below(&env.of, &at), child::below(&child::below(&env.of, &at), &at));
    let mut lens = vec![];
    for n in 0..60u64 {
        let mut kept = state.below.get(&at).map_or_else(Kept::default, |k| Kept::clone(k));
        let mut b = Batch::new(outer.instance(), &kept.ledger);
        if n == 0 {
            begin(&mut b);
        }
        for i in 0..8 {
            b.register([100 * n + i + 1, 1, 0, 0]).unwrap();
            b.create([100 * n + i + 1, 1, 0, 0], None, PLAIN, 0).unwrap();
        }
        // Every third batch settles the ledger that is inside this one.
        if n % 3 == 2 {
            let had = kept.below.get(&at).map_or_else(Kept::default, |k| Kept::clone(k));
            let acts: Vec<_> = (0..4).map(|i| Act::Open { vk: [100 * n + i + 1, 2, 0, 0], commitment: PLAIN, number: 0 }).collect();
            let next = Next::of(&inner, &code, &had, &[], &acts).unwrap().after;
            b.transaction(&settles(n, at, next.ledger.root())).unwrap();
            kept.below.insert(at, Arc::new(next));
        }
        (kept.ledger, kept.batches) = (b.ledger().clone(), n + 1);
        let root = kept.ledger.root();
        lens.push(batch(&mut state, [(at, Arc::new(kept))].into(), &|b| b.transaction(&settles(n, at, root)).unwrap()));
    }
    let kept = &state.below[&at];
    assert_eq!((kept.ledger.accounts().count(), kept.below[&at].ledger.accounts().count(), kept.below[&at].batches), (481, 80, 20));
    println!("published by batch: {lens:?}");
    // The third batch and the last did as much.
    assert!(lens[59] < lens[2] + 1_000, "the last batch published {} bytes, and the third {}", lens[59], lens[2]);
}

/// A ledger inside that is longer than 64 MiB reads as every other: a reader with a limit there would refuse a state that all nodes make.
#[test]
#[ignore = "it makes 320,000 accounts (1 min)"]
fn a_large_ledger_inside_reads() {
    use crate::below::Kept;
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let code = *env.code_below().unwrap();
    let n = 320_000;
    let accounts = (0..n).map(|i| ([i + 1, 9, 9, 9], panzk_zkvm::solana_squared::step::account(&[i + 1, 0, 0, 0], &PLAIN))).collect();
    let ledger = Ledger::genesis(accounts, &(0..n).map(|i| [i + 1, 0, 0, 0]).collect::<Vec<_>>()).unwrap();
    assert!(ledger.to_snapshot_bytes().len() > 64 << 20);
    let mut b = Batch::new(env.inst, &state.ledger);
    b.register(code.vk()).unwrap();
    let at = b.create(code.vk(), None, Ledger::default().root(), 0).unwrap();
    b.transaction(&Transaction { salt: PLAIN, legs: vec![leg(at, ledger.root(), 0, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() }).unwrap();
    state.ledger = b.ledger().clone();
    state.below = [(at, Arc::new(Kept { batches: 1, ledger, below: BTreeMap::new() }))].into();
    let bytes = state.to_bytes();
    assert!(DeskState::from_bytes(&env, &bytes).unwrap().to_bytes() == bytes);
}

/// A change of key can have another action in it, and that one another. JSON is read to a depth of 128, and an action in a batch, in a proposal and in a script is some levels deeper than by itself: what
/// goes into a batch has to be read out of each of them.
#[test]
fn an_action_in_an_action_reads_wherever_it_is() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let genesis = DeskState::genesis(&env, &m).unwrap();
    let begins: Vec<Entry> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().into_iter().map(|(k, n)| Entry { of: Deposit::value(n, k), brings: vec![] }).collect();
    let mut state = genesis;
    let mut go = |state: &mut DeskState, entries: &[Entry], actions: Vec<MempoolAction>| {
        let public = PublicPart {
            slot: state.tip.slot + 1, inbox: state.ledger.inbox, deposits: entries.iter().map(|e| hex::encode(e.to_bytes())).collect(), prices: [1, 1, 1_000],
            items: actions.into_iter().map(PublicItem::from).collect(), ..PublicPart::default()
        };
        let a = assemble(&mut env, state, &public, &[], true).unwrap();
        let reads = [PublicPart::from_bytes(&public.to_bytes()).is_ok(), again(&mut env, state, &Script::from_bytes(&a.script.to_bytes()).unwrap(), &a.header).is_ok()];
        (a, reads)
    };
    state = go(&mut state, &begins, vec![]).0.after;
    let keys: Vec<Keys> = (1..=126u8).map(|n| Keys::new([n; 32])).collect();
    let at: Vec<Root> = keys.iter().map(|k| home_of(&k.vk(), None, &PLAIN, 0)).collect();
    for some in keys.chunks(4) {
        let a = go(&mut state, &[], some.iter().map(|k| MempoolAction::CreateAccount { vk: k.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }).collect()).0;
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        state = a.after;
    }
    let inst = m.step_chain().unwrap().instance();
    // Each goes over to a key that is registered, which is the least that a change does.
    let nested = |n: usize| {
        (0..n).fold(None, |then: Option<Box<MempoolAction>>, i| {
            let next = keys[(i + 1) % keys.len()].vk();
            Some(Box::new(MempoolAction::ChangeKey { account: at[i], next, auth_hex: hex::encode(keys[i].changes(&at[i], &next, 0, &inst).unwrap().to_bytes()), then }))
        }).map(|a| *a).unwrap()
    };
    let mut most = 0;
    for n in [1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 120, 126] {
        let action = nested(n);
        let sent = serde_json::to_vec(&action).unwrap();
        let alone = serde_json::from_slice::<MempoolAction>(&sent).is_ok();
        let (a, reads) = go(&mut state, &[], vec![action]);
        println!("{n} changes in one another, {} bytes: read alone {alone}, ran {}, read in a batch and made again {reads:?} {}", sent.len(), a.results[0].is_ok(), a.results[0].as_ref().err().cloned().unwrap_or_default());
        assert!(a.results[0].is_err() || reads == [true; 2], "a batch takes an action that nobody reads out of it");
        if a.results[0].is_ok() { most = n }
    }
    assert!(most > 0);
}
