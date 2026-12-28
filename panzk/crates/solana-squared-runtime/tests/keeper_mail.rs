// SPDX-License-Identifier: AGPL-3.0-or-later
//! The keyless keeper reads the same agents as a wallet. Exercise its
//! actual unsigned submission through a proof network's in-memory book.

use std::collections::BTreeMap;

use clap::Parser;
use panzk_zkvm::solana_squared::{
    Deposit, solana_key,
    agent::{Agent, Amount, Ask, Beacon, BeaconTree, Does, Due, Letter, Mind, Move, Opening, Rule, Terms, Way, Whom},
    evidence::Proof,
    step::{Keys, Root, closing::Place, home_of, wide},
};
use serde_json::{Value, json};
use solana_squared_runtime::{
    agent::{AgentCmd, LetterKeeper, home, shown, word},
    book::{AgentKept, Assembled, DeskState, Entry, Env, PLAIN, PublicPart, address_of, assemble},
    cli::{Cli, Commands, KeygenOptions, generate_cluster_configs},
    wire::{AgentAct, AgentParty, MempoolAction},
};

fn address(key: Root) -> String {
    hex::encode(address_of(&key))
}

fn tree() -> BeaconTree {
    BeaconTree::new([17; 4], 6, 0)
}

fn terms() -> Terms {
    Terms {
        least: 5_000, reserve: 0, epoch_cap: 500_000, epoch_slots: 100, bounty: 5_000, room: 8, words: 8,
        lapse: 50, delay: 20, asset_caps: vec![], soon_vks: vec![], asks: None,
        beacon: Beacon { depth: 6, roots: vec![tree().root()] },
    }
}

fn reflex(does: Vec<Does>) -> Mind {
    Mind::Reflex(vec![Rule { tag: Some(1), odds: 256, times: 10, does }])
}

fn snapshot(batch: u64, agents: &BTreeMap<Root, AgentKept>) -> Value {
    let rows: Vec<_> = agents.iter().map(|(k, a)| shown(k, a, batch + 1, &Default::default())).collect();
    let proofs: Vec<_> = agents.keys().map(|k| json!({
        "venue": "agent", "address": address(*k), "proofMode": "l1_proof", "l1Proved": true,
    })).collect();
    json!({ "batches": batch.to_string(), "slot": batch.to_string(), "l1Proved": true, "agents": rows, "venueProofs": proofs })
}

fn batch(env: &mut Env, state: &mut DeskState, entries: &[Entry], actions: Vec<MempoolAction>) -> Assembled {
    let items = actions.into_iter().map(Into::into).collect::<Vec<_>>();
    let public = PublicPart {
        slot: state.tip.slot + 1, inbox: state.ledger.inbox, deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
        prices: [1, 1, 1_000], tables: env.tables_in(&items), items, ..Default::default()
    };
    let b = assemble(env, state, &public, &[], true).unwrap();
    assert!(b.results.iter().all(Result::is_ok), "{:?}", b.results);
    *state = b.after.clone();
    b
}

#[test]
fn keeper_delivers_both_writes_of_one_episode_even_after_a_lost_reply() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        max_seqs: 16, max_rounds: 1, ticket_bits: 0, pool: false, beacon_depth: 6,
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &made.manifest;
    assert!(m.takes_agents().unwrap());
    let mut env = Env::new(m, None, &dir.path().join("desk")).unwrap();
    assert!(env.proved);
    let mut state = DeskState::genesis(&env, m).unwrap();
    let terms = terms();
    let make = |mind: Mind, number| (
        home(&terms, &mind, number, m.agent_shape().unwrap()),
        MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number, brain: None }
    );
    let (target, create_target) = make(reflex(vec![Does::Pay { to: Whom::Sender, lamports: Amount::Lit(1) }]), 1);
    let words = vec![1, u64::MAX];
    let write = Does::Write { to: Whom::Lit(wide(&target)), words: words.clone(), fee: Amount::Lit(6_000) };
    let (source, create_source) = make(reflex(vec![write.clone(), write]), 2);
    // Only the fixture account funds, requests and cranks. The letter
    // keeper below gets no key and never advances this account's nonce.
    let user = Keys::new([71; 32]);
    let account = home_of(&user.vk(), None, &PLAIN, 0);
    let deposit = Entry { of: Deposit::value(1_000_000, solana_key(&address_of(&account))), brings: vec![] };
    let create = MempoolAction::CreateAccount { vk: user.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None };
    batch(&mut env, &mut state, &[deposit], vec![create, create_target, create_source]);
    let inst = env.inst;
    let signed = |s: &DeskState, number, what, action, gain| {
        let nonce = s.ledger.get(&account).unwrap().as_vk().unwrap().nonce;
        let msg = word(&inst, &source, &s.agents[&source].agent, &action, number, &account, gain, (PLAIN, nonce, s.ledger.slot + 1), user.vk()).unwrap();
        let auth_hex = hex::encode(user.sign(nonce, &msg).unwrap().to_bytes());
        let party = AgentParty { account, auth_hex, new_commitment: PLAIN, signer_pubkey_hex: None };
        MempoolAction::AgentMove { address_hex: address(source), what, number, with: Some(party) }
    };
    let fund = signed(&state, 1, AgentAct::Fund { lamports: 20_000 }, Move::Fund { from: wide(&account), lamports: 20_000 }, -20_000);
    batch(&mut env, &mut state, &[], vec![fund]);
    let mail = signed(&state, 2, AgentAct::Mail { words: vec![1], fee: 5_000 }, Move::Mail(Letter { sender: wide(&account), words: vec![1], fee: 5_000 }), -5_000);
    batch(&mut env, &mut state, &[], vec![mail]);
    let cut = MempoolAction::AgentMove { address_hex: address(source), what: AgentAct::Cut, number: 3, with: None };
    batch(&mut env, &mut state, &[], vec![cut]);
    batch(&mut env, &mut state, &[], vec![]);
    let draw = state.agents[&source].agent.awaits().unwrap();
    let opening = Opening(vec![tree().open(draw).unwrap()]);
    let crank = signed(&state, 4, AgentAct::Crank { opening_hex: Some(hex::encode(opening.to_bytes())), shown_hex: None },
        Move::Crank { keeper: wide(&account), opening, shown: None }, 5_000);
    batch(&mut env, &mut state, &[], vec![crank]);
    let from = &state.agents[&source].agent;
    assert_eq!((from.episode, from.dues.len()), (1, 2));
    assert_eq!(from.dues[0], from.dues[1]);
    let nonce = state.ledger.get(&account).unwrap().as_vk().unwrap().nonce;
    let mut keeper = LetterKeeper::default();
    for delivered in 1..=2 {
        let view = snapshot(state.seq, &state.agents);
        let result = keeper.round(None, || Ok(view.clone()), |action| {
            expect_collect(action, source, 0);
            let seq = state.seq;
            let b = batch(&mut env, &mut state, &[], vec![action.clone()]);
            assert!(b.exits.is_empty());
            assert_eq!((b.proofs.len(), b.batch.claims().len()), (2, 2));
            let mut tx = None;
            for (proof, claim) in b.proofs.iter().zip(b.batch.claims()) {
                let Proof::ProvedAgent(leg) = proof else { panic!("both legs need agent proofs") };
                let p = Place::of(&inst, claim).unwrap();
                assert_eq!(leg.run_in_room(&p).unwrap().statement.settled_root, state.agents[&p.key].agent.root());
                assert_eq!(*tx.get_or_insert(p.tx), p.tx);
            }
            if delivered == 1 { Err("lost response".into()) } else { Ok(json!({ "seq": seq })) }
        });
        if delivered == 1 { assert!(result.unwrap_err().contains("lost response")); } else { assert!(result.unwrap().is_some()); }
        // Even a successful receipt can precede the light client's state.
        idle(&mut keeper, &view);
        assert_eq!(state.agents[&source].agent.dues.len(), 2 - delivered);
        let letter = Letter { sender: wide(&source), words: words.clone(), fee: 6_000 };
        assert_eq!(state.agents[&target].agent.inbox, vec![letter; delivered]);
        assert_eq!(state.ledger.get(&account).unwrap().as_vk().unwrap().nonce, nonce);
    }
    idle(&mut keeper, &snapshot(state.seq, &state.agents));
}

fn expect_collect(a: &MempoolAction, from: Root, index: u64) {
    assert!(matches!(a, MempoolAction::AgentMove { address_hex, what: AgentAct::Collect { place }, with: None, .. }
        if *address_hex == address(from) && *place == index), "{a:?}");
}

fn idle(keeper: &mut LetterKeeper, view: &Value) {
    assert!(keeper.round(None, || Ok(view.clone()), |_| panic!("unexpected submit")).unwrap().is_none());
}

const A: Root = [1; 4];
const B: Root = [2; 4];
const C: Root = [3; 4];

fn letter(to: Root) -> Due {
    Due { to: wide(&to), lamports: 6_000, way: Way::Letter(vec![1, u64::MAX]), last: 56 }
}

fn agents(dues: Vec<Due>) -> BTreeMap<Root, AgentKept> {
    let mut rows = [A, B, C].map(|k| (k, AgentKept { terms: terms(), agent: Agent::default(), last: None }));
    rows[0].1.agent.dues = dues;
    BTreeMap::from(rows)
}

#[test]
fn keeper_skips_blocked_letters_and_never_takes_payments_or_calls() {
    let here = Due { way: Way::Here, ..letter(B) };
    let call = Due { way: Way::Call(Ask { episode: 1, place: 1 }), ..letter(B) };
    let short = Due { lamports: 4_999, ..letter(C) };
    let long = Due { way: Way::Letter(vec![1; 9]), ..letter(C) };
    let mut rows = agents(vec![here, call, short, long, letter(B), letter(A), letter([9; 4]), letter(C)]);
    let b = rows.get_mut(&B).unwrap();
    b.terms.room = 1;
    b.agent.inbox.push(Letter { sender: wide(&A), fee: 6_000, words: vec![1] });
    let mut keeper = LetterKeeper::default();
    let view = snapshot(5, &rows);
    assert!(keeper.round(Some(B), || Ok(view.clone()), |_| panic!("sender filter")).unwrap().is_none());
    let sent = keeper.round(None, || Ok(view.clone()), |act| {
        expect_collect(act, A, 7);
        Ok(json!({ "seq": 6 }))
    }).unwrap();
    assert!(sent.is_some());
    rows.get_mut(&A).unwrap().agent.dues.pop();
    rows.get_mut(&B).unwrap().agent.inbox.clear();
    idle(&mut keeper, &snapshot(6, &rows)); // batch 6 is not yet visible
    assert!(keeper.round(None, || Ok(snapshot(7, &rows)), |a| {
        expect_collect(a, A, 4);
        Ok(json!({ "seq": 7 }))
    }).unwrap().is_some());
    idle(&mut LetterKeeper::default(), &snapshot(62, &rows)); // no beacon draws left
}

#[test]
fn keeper_requires_both_proof_rows_and_excludes_sources_with_solana_exits() {
    let mut rows = agents(vec![letter(B)]);
    let view = snapshot(5, &rows);
    for i in 0..=1 {
        let mut bad = view.clone();
        bad["venueProofs"][i]["proofMode"] = json!("unproved");
        idle(&mut LetterKeeper::default(), &bad);
        let mut duplicate = view.clone();
        duplicate["venueProofs"].as_array_mut().unwrap().push(view["venueProofs"][i].clone());
        idle(&mut LetterKeeper::default(), &duplicate);
    }
    let mut bad = view.clone();
    bad["l1Proved"] = json!(false);
    assert!(LetterKeeper::default().round(None, || Ok(bad.clone()), |_| panic!("unproved")).is_err());
    rows.get_mut(&A).unwrap().agent.dues.push(Due { way: Way::Above, ..letter(C) });
    idle(&mut LetterKeeper::default(), &snapshot(6, &rows));
    rows.get_mut(&A).unwrap().agent.dues.pop();
    rows.get_mut(&A).unwrap().agent.mind = reflex(vec![Does::Send { to: Whom::Sender, lamports: Amount::Lit(1) }]);
    idle(&mut LetterKeeper::default(), &snapshot(7, &rows));
}

#[test]
fn keeper_rechecks_positions_payload_and_target_before_each_submit() {
    let rows = agents(vec![letter(B), letter(C)]);
    let mut shifted = rows.clone();
    shifted.get_mut(&A).unwrap().agent.dues.remove(0);
    let mut changed = rows.clone();
    changed.get_mut(&A).unwrap().agent.dues[0].way = Way::Letter(vec![1, u64::MAX - 1]);
    let mut full = rows.clone();
    full.get_mut(&B).unwrap().terms.room = 0;
    for after in [shifted, changed, full] {
        let mut reads = [snapshot(4, &rows), snapshot(5, &after)].into_iter();
        let sent = LetterKeeper::default().round(None, || Ok(reads.next().unwrap()), |_| panic!("stale position")).unwrap();
        assert!(sent.is_none() && reads.next().is_none());
    }
}

#[test]
fn keeper_rotates_through_cycles_and_unconfirmed_senders() {
    let mut rows = agents(vec![letter(B)]);
    rows.get_mut(&B).unwrap().agent.dues.push(letter(A));
    rows.get_mut(&C).unwrap().agent.dues.push(letter(B));
    let mut keeper = LetterKeeper::default();
    // A reply is lost, then an unrelated removal shifts a letter. A still
    // has one copy so even later snapshots must not prompt another submit.
    rows.get_mut(&A).unwrap().agent.dues.insert(0, Due { way: Way::Here, ..letter(C) });
    let lost = keeper.round(None, || Ok(snapshot(5, &rows)), |a| {
        expect_collect(a, A, 1);
        Err("timeout".into())
    });
    assert!(lost.unwrap_err().contains("unconfirmed"));
    rows.get_mut(&A).unwrap().agent.dues.remove(0);
    for (n, source) in [(6, B), (7, C), (8, B), (9, C)] {
        // B and C can always write again. Give each new letter its own
        // deadline so the previous one has observably left the queue.
        for k in [B, C] {
            rows.get_mut(&k).unwrap().agent.dues[0].last += 1;
        }
        let mut calls = 0;
        let sent = keeper.round(None, || Ok(snapshot(n, &rows)), |a| {
            calls += 1;
            expect_collect(a, source, 0);
            Ok(json!({ "seq": n }))
        }).unwrap();
        assert!(sent.is_some());
        assert_eq!(calls, 1);
    }
    assert!(keeper.round(None, || Ok(snapshot(7, &rows)), |_| panic!("regressed state")).is_err());
}

#[test]
fn keeper_delivery_cli_is_bounded_and_keyless() {
    let parse = |tail: &[&str]| Cli::try_parse_from(["solana-squared", "agent"].into_iter().chain(tail.iter().copied()));
    let deliver = |opts: &[&str]| parse(&[&["deliver", "--network", "network.toml"][..], opts].concat());
    assert!(matches!(deliver(&[]).unwrap().command, Commands::Agent { what: AgentCmd::Deliver { rounds: 1, .. } }));
    assert!(deliver(&["--rounds", "2", "--agent", &address(A)]).is_ok());
    for args in [["--rounds", "0"], ["--rounds", "3601"], ["--key", "user.seed"]] {
        assert!(deliver(&args).is_err());
    }
    assert!(parse(&["keep", "--network", "n", "--key", "k", "--once"]).is_ok());
    assert!(parse(&["collect", "--network", "n", "--agent", &address(A), "--key", "k"]).is_ok());
}
