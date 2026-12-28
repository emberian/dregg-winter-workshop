// SPDX-License-Identifier: AGPL-3.0-or-later
//! Each statement broken on purpose, and the watcher that names it; and an honest history, in which a node is away, that breaks none.

use super::*;

pub(super) const LEASE: u64 = 100;
const PATIENCE: u64 = 10_000;

pub(super) fn plan() -> Plan {
    let names = ["sequencer", "committee-0", "committee-1", "committee-2", "committee-3", "light-client", "watchtower", "prover-0", "prover-1"];
    Plan { nodes: names.iter().map(|n| (n.to_string(), String::new())).collect(), quorum: 3, members: 4, stakes: vec![], execution: L1ExecutionKind::single(crate::cli::ROOM, [7; 32]), only_nodes: false, has_pool: false }
}

pub(super) fn digest(seq: u64) -> [u8; 32] {
    [seq as u8 + 1; 32]
}

pub(super) fn after(seq: u64) -> Vec<u8> {
    vec![seq as u8 + 0x80; 50]
}

/// A vault that has settled the honest batches before `seq`, the last of them at `last`.
pub(super) fn vault(slot: u64, seq: u64, last: u64) -> Vault {
    Vault {
        slot, seq, last_settled_slot: last, state: seq.checked_sub(1).map_or(vec![0; 50], after), settled: (0..seq).map(digest).collect(), inbox: 0, waiting: vec![], window: LEASE, lease: LEASE,
        bonded: 1_000, convicted: false, supply: 9_000, frozen: false, freezes_after: None,
    }
}

pub(super) fn says(role: &str, ready: bool, l1: u64, certified: Option<u64>) -> Answer {
    let why = if ready { String::new() } else { format!("{LACKS} the state after batch {}, the last that L1 settled", l1.saturating_sub(1)) };
    Answer::Says { ready: Some(ready), why, status: json!({ "role": role, "certified_seq": certified, "vault": { "seq": l1, "solvent": true }, "l1": { "patience_ms": PATIENCE } }) }
}

/// The one thing that is broken.
#[track_caller]
fn one(w: &Watch, what: Statement, says: &[&str]) {
    let [b] = w.broken() else { panic!("not one: {:#?}", w.broken()) };
    assert!(b.what == what && says.iter().all(|s| b.said.contains(s)), "{b}");
}

#[track_caller]
fn none(w: &Watch) {
    assert!(w.broken().is_empty(), "{:#?}", w.broken());
}

#[test]
fn two_histories_of_one_batch_are_seen() {
    let bent = { let mut d = digest(3); d[7] ^= 1; d };
    // Two headers for a number, whichever is first and however long after.
    for (a, b) in [(digest(3), bent), (bent, digest(3))] {
        let mut w = Watch::new(plan());
        w.header(5, "committee-0", 3, 3, &a, &after(3));
        w.header(6, "committee-1", 3, 3, &a, &after(3));
        none(&w);
        w.header(900_000, "light-client", 3, 3, &b, &after(3));
        one(&w, Statement::OneHistory, &["batch 3", "light-client", "committee-0", &hex::encode(a), &hex::encode(b)]);
    }
    // One node that changes its own mind.
    let mut w = Watch::new(plan());
    w.header(5, "light-client", 3, 3, &digest(3), &after(3));
    w.header(9, "light-client", 3, 3, &bent, &after(3));
    one(&w, Statement::OneHistory, &["batch 3"]);
    // Another state in a node's event than L1 went on from.
    let mut w = Watch::new(plan());
    w.vault(1, vault(10, 4, 10));
    w.state(2, "sequencer", 3, &after(4));
    one(&w, Statement::OneHistory, &["state", "L1", "sequencer"]);
    // L1 settles another batch than the receipt names.
    let mut w = Watch::new(plan());
    w.receipt(1, "sequencer", 3, &bent);
    w.vault(2, vault(10, 4, 10));
    one(&w, Statement::OneHistory, &["batch 3", "sequencer", "L1"]);
    // A batch under another's number, and an L1 that goes back.
    let mut w = Watch::new(plan());
    w.header(1, "committee-2", 5, 4, &digest(4), &after(4));
    one(&w, Statement::OneHistory, &["shows batch 4 as batch 5"]);
    let mut w = Watch::new(plan());
    w.vault(1, vault(10, 4, 10));
    w.vault(2, vault(9, 3, 8));
    none(&w);
    w.vault(3, vault(11, 3, 8));
    one(&w, Statement::OneHistory, &["settled 3 batches at slot 11", "4 at slot 10"]);
}

/// A custody vault counts settlements. Where one is of several batches L1 stands at the last of them, whether the nodes had shown it by then or not, and nothing is owed or broken. A state that no batch
/// left is another history.
#[test]
fn a_custody_vault_stands_where_its_state_says() {
    let custody = || Plan { execution: L1ExecutionKind::single("custody", [7; 32]), ..plan() };
    let at = |slot: u64, count: u64, last: u64| Vault { state: after(last), settled: vec![], ..vault(slot, count, slot) };
    let show = |w: &mut Watch, seq: u64| w.header(seq, "light-client", seq, seq, &digest(seq), &after(seq));
    let mut w = Watch::new(custody());
    w.vault(1, Vault { settled: vec![], ..vault(10, 0, 10) });
    (0..4).for_each(|n| show(&mut w, n));
    // Batches 0 and 1 at once, then batch 2 alone.
    w.vault(5, at(20, 1, 1));
    assert_eq!(w.settled(), Some(2));
    w.vault(6, at(30, 2, 2));
    assert_eq!(w.settled(), Some(3));
    none(&w);
    // Batches 3 to 6 at once, of which nobody has shown the last yet.
    (4..6).for_each(|n| show(&mut w, n));
    w.vault(7, at(40, 3, 6));
    assert_eq!(w.settled(), Some(4));
    show(&mut w, 6);
    w.vault(8, at(41, 3, 6));
    assert_eq!(w.settled(), Some(7));
    // It rests there for longer than a lease, and owes nothing.
    w.vault(9, Vault { slot: 42 + 2 * LEASE, ..at(41, 3, 6) });
    none(&w);
    assert_eq!(w.settled(), Some(7));
    // It goes on to a state that none of the batches left.
    show(&mut w, 7);
    let astray = |slot| Vault { state: vec![9; 50], ..at(slot, 4, 7) };
    w.vault(10, astray(400));
    w.vault(11, astray(400 + LEASE));
    none(&w);
    w.vault(12, astray(401 + LEASE));
    one(&w, Statement::OneHistory, &["no batch", "since slot 400"]);
    // And it does not go back.
    let mut w = Watch::new(custody());
    (0..4).for_each(|n| show(&mut w, n));
    w.vault(5, at(20, 2, 3));
    w.vault(6, at(21, 1, 1));
    one(&w, Statement::OneHistory, &["settled 1 batches at slot 21"]);
}

#[test]
fn a_network_that_stands_is_seen() {
    // A certified batch that L1 does not take. The lease is counted from the look after it was seen.
    let mut w = Watch::new(plan());
    w.vault(1, vault(1_000, 4, 1_000));
    w.vault(2, vault(5_000, 4, 1_000));
    none(&w);
    w.header(3, "committee-0", 4, 4, &digest(4), &after(4));
    w.vault(4, vault(5_010, 4, 1_000));
    w.vault(5, vault(5_010 + LEASE, 4, 1_000));
    none(&w);
    w.vault(6, vault(5_011 + LEASE, 4, 1_000));
    one(&w, Statement::GoesOn, &["batch 4", "committee-0", "slot 5010", "lease of 100"]);
    w.vault(7, vault(5_012 + LEASE, 4, 1_000));
    assert_eq!(w.broken().len(), 1, "it is said once");

    // With too few up it owes nothing, and has a lease from when they are back. The certified batch is still a prover's to settle.
    let mut w = Watch::new(plan());
    w.vault(1, vault(1_000, 4, 1_000));
    w.receipt(2, "sequencer", 4, &digest(4));
    ["committee-0", "committee-1"].iter().for_each(|n| w.word(3, &Word::Down(n.to_string())));
    w.vault(4, vault(9_000, 4, 1_000));
    w.word(5, &Word::Up("committee-0".into()));
    w.vault(6, vault(9_010, 4, 1_000));
    w.vault(7, vault(9_010 + LEASE, 4, 1_000));
    none(&w);
    w.vault(8, vault(9_011 + LEASE, 4, 1_000));
    assert_eq!(w.broken().iter().map(|b| b.what).collect::<Vec<_>>(), [Statement::Promises, Statement::GoesOn]);

    let mut w = Watch::new(plan());
    w.vault(1, vault(1_000, 4, 1_000));
    w.state(2, "light-client", 4, &after(4));
    w.word(3, &Word::Down("sequencer".into()));
    w.vault(4, vault(1_001, 4, 1_000));
    w.vault(5, vault(1_002 + LEASE, 4, 1_000));
    one(&w, Statement::GoesOn, &["batch 4", "sequencer is down"]);
}

#[test]
fn a_promise_that_is_not_kept_is_seen() {
    // Batches go on, so L1 does not stand; the one with the receipt is the third from there and has three leases.
    let mut w = Watch::new(plan());
    w.vault(1, vault(1_000, 4, 1_000));
    w.receipt(2, "sequencer", 6, &digest(6));
    w.vault(3, vault(1_001, 4, 1_000));
    w.vault(4, vault(1_100, 5, 1_100));
    w.vault(5, vault(1_200, 5, 1_100));
    w.vault(6, vault(1_250, 6, 1_250));
    w.vault(7, vault(1_301, 6, 1_250));
    none(&w);
    w.vault(8, vault(1_302, 6, 1_250));
    one(&w, Statement::Promises, &["sequencer gave a receipt for batch 6 by slot 1001", "by slot 1301", "before 6"]);

    // An entry that is left behind while others' batches settle: by the vault's own window, from the slot that it is counted from.
    let mut w = Watch::new(plan());
    let entry = |slot: u64, seq: u64, waits: bool| Vault { waiting: if waits { vec![(7, 1_020)] } else { vec![] }, inbox: 7 + u64::from(!waits), ..vault(slot, seq, slot - 1) };
    w.vault(1, entry(1_000, 4, true));
    w.vault(2, entry(1_020 + LEASE, 5, true));
    none(&w);
    let mut kept = Watch::new(plan());
    kept.vault(1, entry(1_000, 4, true));
    kept.vault(2, entry(1_020 + LEASE, 5, false));
    kept.vault(3, entry(9_000, 6, false));
    none(&kept);
    w.vault(3, entry(1_021 + LEASE, 6, true));
    one(&w, Statement::Promises, &["entry 7", "slot 1020", "by slot 1120"]);

    // Whoever watches may ask for more than the vault does, and never for less.
    for (within, broken) in [(20, 1), (500, 0)] {
        let mut w = Watch { within: Some(within), ..Watch::new(plan()) };
        w.vault(1, entry(1_000, 4, true));
        w.vault(2, entry(1_041, 5, true));
        assert_eq!(w.broken().len(), broken, "{:#?}", w.broken());
    }

    // L1 has settled it, and a member that says it is ready lacks it a lease later. One that says it is not, and one that is only just back, owe nothing.
    let lacks = |ready: bool, back: bool| {
        let mut w = Watch::new(plan());
        w.vault(1, vault(1_000, 4, 1_000));
        w.vault(2, vault(1_010, 5, 1_010));
        if back {
            w.word(3, &Word::Down("committee-2".into()));
            w.word(4, &Word::Up("committee-2".into()));
        }
        w.vault(5, vault(1_009 + LEASE, 5, 1_010));
        w.node(6, 7, "committee-2", says("committee", ready, 5, Some(3)));
        none(&w);
        w.vault(8, vault(1_010 + LEASE, 5, 1_010));
        w.node(9, 10, "committee-2", says("committee", ready, 5, Some(3)));
        w
    };
    one(&lacks(true, false), Statement::Promises, &["committee-2", "batch 3 as its last", "before 5"]);
    none(&lacks(false, false));
    none(&lacks(true, true));
}

#[test]
fn whoever_pays_unannounced_is_seen() {
    let after = |words: &[Word], change: &dyn Fn(&mut Vault)| {
        let mut w = Watch::new(plan());
        w.vault(1, vault(1_000, 4, 1_000));
        words.iter().for_each(|x| w.word(2, x));
        let mut v = vault(1_001, 4, 1_000);
        change(&mut v);
        w.vault(3, v);
        w
    };
    let conviction = |v: &mut Vault| (v.convicted, v.bonded, v.supply) = (true, 0, 8_100);
    assert_eq!(after(&[], &conviction).broken().len(), 3);
    none(&after(&[Word::Conviction], &conviction));
    one(&after(&[], &|v| v.bonded -= 1), Statement::NobodyPays, &["999", "1000"]);
    none(&after(&[Word::Unstake], &|v| v.bonded -= 1));
    one(&after(&[Word::Unstake], &|v| v.supply -= 1), Statement::NobodyPays, &["burnt"]);
    one(&after(&[], &|v| v.frozen = true), Statement::NobodyPays, &["frozen", "enough of the network was up"]);
    none(&after(&[Word::Freeze], &|v| v.frozen = true));
    none(&after(&[Word::Ended], &|v| v.frozen = true));
    // The vault's own rule for a network that is gone.
    none(&after(&[Word::Down("sequencer".into())], &|v| v.frozen = true));

    let mut w = Watch::new(plan());
    w.node(1, 2, "committee-1", Answer::Says { ready: Some(false), why: "the vault holds 5 lamports and owes 6".into(), status: json!({ "role": "committee", "vault": { "seq": 4, "solvent": false, "held_lamports": "5", "owed_lamports": "6" } }) });
    one(&w, Statement::NobodyPays, &["committee-1", "\"5\"", "\"6\""]);
}

#[test]
fn a_node_that_is_not_what_it_says_is_seen() {
    let look = LOOK.as_millis() as u64;
    let silence = || Answer::Silence("connection refused".into());
    // One that nobody stopped does not answer.
    let mut w = Watch::new(plan());
    w.node(1_000, 1_001, "light-client", silence());
    w.node(1_500, 1_000 + look - 1, "light-client", silence());
    none(&w);
    w.node(2_000, 1_000 + look, "light-client", silence());
    one(&w, Statement::Ready, &["light-client", "connection refused"]);
    // An answer between two silences, and one that is said to be down: also where the question was on its way when it went.
    let mut w = Watch::new(plan());
    w.node(1_000, 1_001, "light-client", silence());
    w.node(1_500, 1_501, "light-client", says("light-client", true, 0, None));
    w.node(2_000, 1_001 + look, "light-client", silence());
    none(&w);
    w.word(3_000, &Word::Down("light-client".into()));
    w.node(2_900, 900_000, "light-client", silence());
    w.word(1_000_000, &Word::Up("light-client".into()));
    w.node(999_999, 2_000_000, "light-client", silence());
    none(&w);

    // Ready, and it has not heard what L1 settled longer ago than L1 may be silent for it.
    let mut w = Watch::new(plan());
    w.vault(1_000, vault(1_000, 4, 1_000));
    w.vault(2_000, vault(1_002, 5, 1_002));
    w.node(2_000 + PATIENCE - 1, 12_100, "watchtower", says("watchtower", true, 4, None));
    w.node(2_000 + PATIENCE, 12_200, "prover-0", says("prover", false, 4, None));
    none(&w);
    w.node(2_000 + PATIENCE, 12_200, "watchtower", says("watchtower", true, 4, None));
    one(&w, Statement::Ready, &["watchtower", "before 4", "before 5"]);
}

/// Thirty batches, with deposits and receipts. A member is away for ten of them, both provers for a while in which nothing can settle, and the light client is behind now and then and says so.
#[test]
fn an_honest_history_breaks_nothing() {
    let mut w = Watch::new(plan());
    let (mut ms, mut slot) = (0, 500);
    let all: Vec<String> = plan().nodes.into_iter().map(|n| n.0).collect();
    w.vault(ms, vault(slot, 0, slot));
    for seq in 0..30u64 {
        ms += 1_000;
        slot += 2;
        let from = slot;
        w.receipt(ms, "sequencer", seq, &digest(seq));
        w.vault(ms, Vault { waiting: vec![(seq, from)], inbox: seq, ..vault(slot, seq, slot - 2) });
        match seq {
            5 => w.word(ms, &Word::Down("committee-3".into())),
            15 => w.word(ms, &Word::Up("committee-3".into())),
            20 => {
                ["prover-0", "prover-1"].iter().for_each(|p| w.word(ms, &Word::Down(p.to_string())));
                (ms, slot) = (ms + 600_000, slot + 5 * LEASE);
                w.vault(ms, Vault { waiting: vec![(seq, from)], inbox: seq, ..vault(slot, seq, from - 2) });
                w.word(ms, &Word::Up("prover-1".into()));
            }
            _ => {}
        }
        slot += LEASE / 2;
        ms += 20_000;
        w.state(ms, "sequencer", seq, &after(seq));
        for n in all.iter().filter(|n| w.nodes.contains_key(*n)).cloned().collect::<Vec<_>>() {
            if n.starts_with("committee") || n == "light-client" {
                if w.is_up(&n) {
                    w.header(ms, &n, seq, seq, &digest(seq), &after(seq));
                }
            }
        }
        w.vault(ms, Vault { inbox: seq + 1, ..vault(slot, seq + 1, slot) });
        for n in &all {
            let role = n.trim_end_matches(|c: char| c.is_ascii_digit() || c == '-');
            let behind = n == "light-client" && seq % 7 == 3;
            let shows = matches!(role, "sequencer" | "committee" | "light-client");
            w.node(ms, ms + 5, n, says(role, !behind, seq + 1, shows.then(|| seq.saturating_sub(u64::from(behind)))));
        }
    }
    none(&w);
    let r = w.report(ms);
    assert_eq!((&r.seen["batches"], &r.seen["receipts"], &r.seen["entries"]), (&json!(30), &json!(30), &json!(30)));
    assert!(r.seen["slowest_receipt_slots"].as_u64().unwrap() > LEASE && r.seen["nodes"]["light-client"]["not_ready_ms"].as_u64().unwrap() > 0, "{}", r.seen);
    // Prover 0 never came back, and was asked before.
    r.result().unwrap();
}

/// A light client that is up, not ready and no nearer after a lease is seen; one that comes nearer, that says what is the matter, or that nobody could help, is not.
#[test]
fn a_node_that_never_gets_there_is_seen() {
    // L1 settles a batch in half a lease; `has` is the light client's last batch after so many of those.
    let run = |has: &dyn Fn(u64) -> u64, why: &str, down: bool| {
        let mut w = Watch::new(plan());
        if down {
            w.word(0, &Word::Down("sequencer".into()));
        }
        for i in 0..12 {
            let (ms, seq) = (1_000 * (i + 1), 20 + i);
            w.vault(ms, vault(100 + i * LEASE / 2, seq, 100 + i * LEASE / 2));
            let Answer::Says { ready, why: lacks, status } = says("light-client", false, seq, Some(has(i))) else { unreachable!() };
            w.node(ms + 1, ms + 2, "light-client", Answer::Says { ready, why: [&lacks, why].concat(), status });
        }
        w
    };
    // It stands, or L1 goes on as fast as it does.
    for has in [&(|_| 3u64) as &dyn Fn(u64) -> u64, &|i| 3 + i] {
        one(&run(has, "", false), Statement::GetsThere, &["light-client", "lacked 16 batches", "after batch"]);
    }
    none(&run(&|i| 3 + 2 * i, "", false));
    none(&run(&|_| 3, "; L1 has not answered for 40 s: connection refused", false));
    none(&run(&|_| 3, "", true));
    // It has all of the state, and never the notes.
    one(&run(&|i| 19 + i, "", false), Statement::GetsThere, &["lacked 0 batches"]);
}

#[test]
fn whoever_saw_nothing_says_so() {
    let mut w = Watch::new(plan());
    let e = w.report(0).result().unwrap_err();
    assert!(e.contains("L1 never answered") && e.contains("light-client never answered"), "{e}");
    w.vault(1, vault(10, 1, 10));
    for (n, _) in plan().nodes {
        w.node(2, 3, &n, says("watchtower", true, 1, None));
    }
    assert_eq!(w.report(4).blind, ["no node showed a batch"]);
    w.header(5, "light-client", 0, 0, &digest(0), &after(0));
    w.report(6).result().unwrap();
}

#[test]
fn a_settled_batch_still_needs_a_ready_prover() {
    let mut w = Watch::new(plan());
    let sampled = |w: &Watch| w.sampled("prover-0", RoleKind::Prover, 1);
    w.vault(1, vault(10, 1, 10));
    w.header(2, "light-client", 0, 0, &digest(0), &after(0));
    for (name, _) in plan().nodes {
        if name != "prover-0" {
            w.node(3, 4, &name, says("watchtower", true, 1, None));
        }
    }
    assert_eq!(w.report(5).blind, ["prover-0 never answered"]);
    assert!(!sampled(&w));
    w.node(6, 7, "prover-0", says("prover", false, 1, None));
    assert!(!sampled(&w));
    w.node(8, 9, "prover-0", says("committee", true, 1, None));
    assert!(!sampled(&w));
    w.node(10, 11, "prover-0", says("prover", true, 1, None));
    assert!(sampled(&w));
    assert!(!w.sampled("prover-0", RoleKind::Prover, 2));
    w.report(12).result().unwrap();
    w.node(13, 14, "prover-0", Answer::Silence("connection refused".into()));
    assert!(!sampled(&w));
    w.node(15, 16, "prover-0", Answer::Says { ready: Some(true), why: String::new(), status: Value::Null });
    assert!(!sampled(&w));
    w.node(17, 18, "prover-0", says("prover", true, 1, None));
    assert!(sampled(&w));
    w.word(19, &Word::Down("prover-0".into()));
    w.word(20, &Word::Up("prover-0".into()));
    assert!(!sampled(&w));
}

#[test]
fn enough_is_what_the_network_needs() {
    let works = |p: &Plan, down: &[&str]| p.works(&down.iter().map(|n| n.to_string()).collect());
    let p = plan();
    assert_eq!((works(&p, &[]), works(&p, &["committee-1", "prover-0", "light-client"])), ((true, true), (true, true)));
    assert_eq!((works(&p, &["committee-1", "committee-3"]), works(&p, &["sequencer"])), ((false, true), (false, true)));
    assert_eq!((works(&p, &["prover-0", "prover-1"]), works(&p, &["sequencer", "prover-0"])), ((false, false), (false, true)));
    // Of 40, 30, 20 and 10 more than two thirds have to be there.
    let many = Plan { stakes: vec![40, 30, 20, 10], members: 0, ..plan() };
    assert_eq!((works(&many, &["producer-2", "producer-3"]), works(&many, &["producer-1", "producer-3"]), works(&many, &["sequencer"])), ((true, true), (false, true), (false, true)));
}

#[test]
fn the_control_file_is_read_by_whole_lines() {
    let dir = tempfile::tempdir().unwrap();
    let (f, mut had) = (dir.path().join("told"), 0);
    assert!(new_lines(&f, &mut had).unwrap().is_empty());
    std::fs::write(&f, "down committee-1\n# a word\n\n12345 up comm").unwrap();
    assert_eq!(new_lines(&f, &mut had).unwrap(), ["down committee-1"]);
    std::fs::write(&f, "down committee-1\n# a word\n\n12345 up committee-1\nended\n").unwrap();
    assert_eq!(new_lines(&f, &mut had).unwrap(), ["12345 up committee-1", "ended"]);
    assert!(new_lines(&f, &mut had).unwrap().is_empty());
    std::fs::write(&f, "stop\n").unwrap();
    assert!(new_lines(&f, &mut had).unwrap_err().contains("shorter"));
    assert_eq!("up producer-3".parse(), Ok(Word::Up("producer-3".into())));
    for bad in ["down", "down comittee-1", "up", "expect rain", "over", "down committee-1 now"] {
        assert!(bad.parse::<Word>().is_err(), "{bad}");
    }
}
