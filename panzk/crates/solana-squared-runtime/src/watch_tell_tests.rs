// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a person hears of a network that breaks, and what the command of `--tell` is given. Every command here writes to a file.

use std::sync::Mutex;

use super::super::tests::{LEASE, after, digest, plan, says, vault};
use super::super::{Answer, Statement, Word, run as watch_command};
use super::*;

/// When the watches here begin: 2026-12-26 14:02 UTC.
const BEGUN: u64 = 1_798_293_720_000;
const MINUTE: u64 = 60_000;

fn teller(command: &str, file: Option<&Path>) -> Teller {
    Teller::new("Test net", command, file)
}

fn silence() -> Answer {
    Answer::Silence("connection refused".into())
}

fn names() -> Vec<String> {
    plan().nodes.into_iter().map(|n| n.0).collect()
}

/// Every node answers at `ms`, and is as it has to be: L1 has settled the four batches before the next.
fn all_answer(w: &mut Watch, ms: u64, but: &[&str]) {
    for n in names().iter().filter(|n| !but.contains(&n.as_str())) {
        let role = n.trim_end_matches(|c: char| c.is_ascii_digit() || c == '-');
        w.node(ms, ms, n, says(role, true, 4, matches!(role, "sequencer" | "committee" | "light-client").then_some(3)));
    }
}

fn a_watch() -> Watch {
    let mut w = Watch::new(plan());
    w.vault(0, vault(1_000, 4, 1_000));
    w.header(0, "light-client", 3, 3, &digest(3), &after(3));
    all_answer(&mut w, 0, &[]);
    assert!(w.well());
    w
}

/// What is told at `ms`, which reaches somebody.
fn hears(t: &mut Teller, w: &mut Watch, ms: u64) -> Option<String> {
    let m = t.next(BEGUN + ms, BEGUN, w, false)?;
    t.was_told(BEGUN + ms, &m);
    if m.kinds.contains(&Kind::Whole) {
        w.troubles.retain(|x| !m.troubles.contains(&x.id));
    }
    Some(m.text)
}

#[track_caller]
fn has(text: &str, all: &[&str]) {
    all.iter().for_each(|s| assert!(text.contains(s), "no {s:?} in:\n{text}"));
}

#[test]
fn dates_are_right() {
    let days = [(0, "1970-01-01 00:00 UTC"), (951_782_400, "2000-02-29 00:00 UTC"), (951_868_800, "2000-03-01 00:00 UTC"), (1_798_293_720, "2026-12-26 14:02 UTC"), (1_798_761_599, "2026-12-31 23:59 UTC")];
    days.iter().for_each(|(s, d)| assert_eq!(date(s * 1_000), *d));
}

/// Seven nodes go at once, an eighth two minutes later, and they come back: a message, one ten minutes after it, and one that all is whole.
#[test]
fn a_flood_is_one_message() {
    let (mut w, mut t) = (a_watch(), teller("true", None));
    assert_eq!(hears(&mut t, &mut w, 9_000), None);
    let gone: Vec<String> = names().into_iter().take(7).collect();
    for (i, n) in gone.iter().enumerate() {
        w.node(10_000, 10_001, n, silence());
        w.node(22_000, 22_000 + i as u64 * 300, n, silence());
    }
    assert_eq!(hears(&mut t, &mut w, 24_000), None, "what comes together is told together");
    let text = hears(&mut t, &mut w, 27_000).unwrap();
    has(&text, &["Test net is in trouble. sequencer does not answer. And 6 more.", "2026-12-26 14:02 UTC, 17 seconds ago", "batch 4 was the next", "connection refused", "2 more are in"]);
    for ms in (28_000..10 * MINUTE).step_by(1_000) {
        if ms == 2 * MINUTE {
            w.node(ms, ms, "prover-0", silence());
            w.node(ms + 12_000, ms + 12_000, "prover-0", silence());
        }
        assert_eq!(hears(&mut t, &mut w, ms), None, "at {ms}");
    }
    let text = hears(&mut t, &mut w, 11 * MINUTE).unwrap();
    has(&text, &["Test net is in trouble. prover-0 does not answer.\n"]);
    // Whole is when everybody answers, and stays so for a moment.
    all_answer(&mut w, 12 * MINUTE, &["prover-0"]);
    assert_eq!(hears(&mut t, &mut w, 13 * MINUTE), None);
    all_answer(&mut w, 14 * MINUTE, &[]);
    assert_eq!(hears(&mut t, &mut w, 14 * MINUTE + 4_000), None);
    has(&hears(&mut t, &mut w, 14 * MINUTE + 5_000).unwrap(), &["Test net is whole again, at 2026-12-26 14:16 UTC. Solana has settled 4 batches.", "Over: sequencer does not answer."]);
    assert_eq!(hears(&mut t, &mut w, 60 * MINUTE), None);
}

/// A network that settles nothing is told of with what waits, and is whole when Solana has another batch of it.
#[test]
fn a_network_that_stands_is_told_and_that_it_goes_on() {
    let (mut w, mut t) = (a_watch(), teller("true", None));
    w.receipt(1_000, "sequencer", 4, &digest(4));
    w.vault(2_000, vault(1_001, 4, 1_000));
    w.vault(8 * MINUTE, vault(1_002 + LEASE, 4, 1_000));
    let text = hears(&mut t, &mut w, 9 * MINUTE).unwrap();
    has(&text, &["Batch 4 is late: somebody has a receipt", "The network stands: something waits, and Solana settles nothing.", "Since 2026-12-26 14:02 UTC, 9 minutes ago"]);
    w.vault(20 * MINUTE, vault(2_000, 5, 1_999));
    has(&hears(&mut t, &mut w, 21 * MINUTE).unwrap(), &["whole again", "Solana has settled 5 batches"]);
}

/// What breaks no statement and stops a network all the same: a node that says for five minutes that it cannot work, and a Solana that nobody hears.
#[test]
fn a_node_that_says_it_cannot_and_a_silent_solana_are_told() {
    let empty = || Answer::Says { ready: Some(false), why: "the payer has 12 lamports".into(), status: serde_json::json!({ "role": "sequencer", "certified_seq": 3, "vault": { "seq": 4, "solvent": true } }) };
    let (mut w, mut t) = (a_watch(), teller("true", None));
    w.node(1_000, 1_000, "sequencer", empty());
    w.vault(1_000, vault(1_001, 4, 1_000));
    w.node(5 * MINUTE, 5 * MINUTE, "sequencer", empty());
    w.no_slot(5 * MINUTE, "429 Too Many Requests");
    assert_eq!(hears(&mut t, &mut w, 5 * MINUTE + 6_000), None);
    w.node(5 * MINUTE + 1_000, 5 * MINUTE + 1_000, "sequencer", empty());
    w.vault(5 * MINUTE + 1_000, vault(1_001, 4, 1_000));
    has(&hears(&mut t, &mut w, 5 * MINUTE + 6_000).unwrap(), &["sequencer says that it cannot do its work.", "the payer has 12 lamports", "Solana does not answer the watch", "the last slot that was heard of is 1001"]);
    assert!(w.broken().is_empty(), "a watch without --tell is as it was: {:#?}", w.broken());
    w.vault(6 * MINUTE, vault(1_002, 4, 1_000));
    assert_eq!(hears(&mut t, &mut w, 7 * MINUTE), None);
    all_answer(&mut w, 7 * MINUTE, &[]);
    has(&hears(&mut t, &mut w, 8 * MINUTE).unwrap(), &["whole again"]);
}

/// A disk that fills is told of days before it is full, once for all the nodes that are on it, and again when it nearly is; and that there is room again. It breaks nothing: whoever watches a rehearsal does
/// not fail by the machine.
#[test]
fn a_disk_that_fills_is_told_in_time() {
    const GB: u64 = 1 << 30;
    let (mut w, mut t) = (a_watch(), teller("true", None));
    let says = |w: &mut Watch, ms: u64, free: u64| {
        for name in ["sequencer", "committee-0"] {
            let status = serde_json::json!({ "role": "watchtower", "vault": { "seq": 4, "solvent": true }, "disk": { "free_bytes": free, "total_bytes": 900 * GB, "device": 7 } });
            w.node(ms, ms, name, Answer::Says { ready: Some(true), why: String::new(), status });
        }
    };
    // It loses 10 GB an hour: 240 a day.
    let hour = 60 * MINUTE;
    says(&mut w, 0, 890 * GB);
    for (h, free) in [(1, 100), (5, 60), (9, 700)] {
        says(&mut w, h * hour, free * GB);
        assert_eq!(hears(&mut t, &mut w, h * hour + 6_000), None, "what a build takes and gives back says nothing of a day");
    }
    let (mut w, mut told) = (a_watch(), vec![]);
    for h in 0..90 {
        let ms = h * hour;
        says(&mut w, ms, (890 - 10 * h.min(88)) * GB);
        if let Some(text) = hears(&mut t, &mut w, ms + 6_000) {
            told.push((h, text));
        }
    }
    // Four days of 240 GB are more than there is, so as soon as a day is known; and the second time a day before the end.
    assert_eq!(told.iter().map(|x| x.0).collect::<Vec<_>>(), [23, 66], "{told:?}");
    has(&told[0].1, &["The disk of sequencer will be full in a few days.", "660.0 GB of 900 GB are left", "loses 240.0 GB a day", "full in 2.8 days"]);
    has(&told[1].1, &["The disk of sequencer is nearly full."]);
    assert!(w.broken().is_empty());
    says(&mut w, 200 * hour, 800 * GB);
    says(&mut w, 201 * hour, 800 * GB);
    all_answer(&mut w, 201 * hour, &["sequencer", "committee-0"]);
    has(&hears(&mut t, &mut w, 202 * hour).unwrap(), &["whole again", "Over: The disk of sequencer"]);

    // One that fills by nothing is short by its least.
    let mut w = a_watch();
    says(&mut w, 0, 19 * GB);
    has(&hears(&mut teller("true", None), &mut w, 6_000).unwrap(), &["will be full in a few days", "How fast it fills is not known yet"]);
}

/// What a person says is done on purpose is no trouble any more, and what nothing mends is named beside what is whole.
#[test]
fn what_cannot_mend_is_said_and_does_not_hide_the_rest() {
    let (mut w, mut t) = (a_watch(), teller("true", None));
    w.header(1_000, "committee-1", 3, 3, &digest(9), &after(3));
    w.node(1_000, 1_000, "prover-1", silence());
    w.node(13_000, 13_000, "prover-1", silence());
    has(&hears(&mut t, &mut w, 20_000).unwrap(), &["Two answers about the same batch differ. Keep every log", "prover-1 does not answer"]);
    w.word(30_000, &Word::Down("prover-1".into()));
    has(&hears(&mut t, &mut w, 40_000).unwrap(), &["whole again", "Over: prover-1 does not answer.", "does not mend by itself", "Two answers"]);
    assert_eq!(hears(&mut t, &mut w, 60 * MINUTE), None);
}

/// A message that nobody got is owed: what was wrong and is over before the command works again is told as that.
#[test]
fn what_nobody_was_told_is_told_later() {
    let dir = tempfile::tempdir().unwrap();
    let (ok, out) = (dir.path().join("ok"), dir.path().join("out"));
    let mut t = teller(&format!("test -e {} && cat >> {}", ok.display(), out.display()), None);
    let mut w = Watch::new(plan());
    let begun = unix_ms() - MINUTE;
    w.vault(0, vault(1_000, 4, 1_000));
    w.header(0, "light-client", 3, 3, &digest(3), &after(3));
    all_answer(&mut w, 0, &["prover-0"]);
    w.node(1, 1, "prover-0", silence());
    w.node(13_000, 13_000, "prover-0", silence());
    let w = Mutex::new(w);
    t.look(&w, begun, false);
    assert!(t.told.is_empty() && t.record.told.is_empty() && !out.exists() && t.again > unix_ms());
    std::fs::write(&ok, "").unwrap();
    t.look(&w, begun, false);
    assert!(!out.exists(), "it is not run again at once");
    all_answer(&mut w.lock().unwrap(), 20_000, &[]);
    t.again = 0;
    t.look(&w, begun, false);
    let text = std::fs::read_to_string(&out).unwrap();
    has(&text, &["Test net is whole again", "Over: prover-0 does not answer."]);
    assert!(w.lock().unwrap().troubles.is_empty());
}

/// A command that hangs is stopped with what it started, and one that reads nothing is none that failed.
#[test]
fn a_command_that_hangs_is_stopped() {
    let dir = tempfile::tempdir().unwrap();
    let late = dir.path().join("late");
    let t = Teller { patience: Duration::from_millis(300), ..teller(&format!("(sleep 2; touch {}) & wait", late.display()), None) };
    let begun = Instant::now();
    has(&told_by(&t.command, "x", t.patience).unwrap_err(), &["was stopped"]);
    assert!(begun.elapsed() < Duration::from_millis(1_500));
    std::thread::sleep(Duration::from_millis(2_500));
    assert!(!late.exists(), "what the command started went on");
    told_by("exit 0", &"x".repeat(1 << 20), PATIENCE).unwrap();
    has(&told_by("exit 3", "x", PATIENCE).unwrap_err(), &["3"]);
}

/// A watch that is started again tells nothing twice, and does not take a network for whole before it has looked for a lease.
#[test]
fn a_new_watch_knows_what_an_old_one_told() {
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("told.json");
    let mut old = teller("true", Some(&file));
    let mut w = a_watch();
    w.node(1_000, 1_000, "prover-1", silence());
    w.node(13_000, 13_000, "prover-1", silence());
    assert!(hears(&mut old, &mut w, 20_000).is_some());

    let (mut w, mut t) = (a_watch(), teller("true", Some(&file)));
    w.node(1_000, 1_000, "prover-1", silence());
    w.node(13_000, 13_000, "prover-1", silence());
    assert_eq!(hears(&mut t, &mut w, 30_000), None, "told by the old one");
    all_answer(&mut w, 40_000, &[]);
    w.vault(MINUTE, vault(1_000 + LEASE, 4, 1_000));
    assert_eq!(hears(&mut t, &mut w, 2 * MINUTE), None, "it cannot know yet");
    w.vault(3 * MINUTE, vault(1_001 + LEASE, 4, 1_000));
    has(&hears(&mut t, &mut w, 3 * MINUTE).unwrap(), &["whole again", "an earlier watch"]);
    assert_eq!(teller("true", Some(&file)).record.told.keys().collect::<Vec<_>>(), [&Kind::Broken(Statement::Ready).to_string(), &Kind::Whole.to_string()]);
}

/// The command itself: a watch that cannot begin tells so, and whoever sees its process end does not tell it again; of one that was killed only they can.
#[test]
fn a_watch_that_ends_untold_says_so_once() {
    #[derive(clap::Parser)]
    struct Line {
        #[command(flatten)]
        o: super::super::Options,
    }
    let dir = tempfile::tempdir().unwrap();
    let at = |f: &str| dir.path().join(f).to_string_lossy().into_owned();
    let watch = |more: &[&str]| {
        let (tell, manifest, told) = (format!("cat >> {}", at("out")), at("none.toml"), at("told.json"));
        let args = [&["watch", "--manifest", &manifest, "--go-on", "--tell", &tell, "--told", &told][..], more].concat();
        watch_command(&<Line as clap::Parser>::parse_from(args).o)
    };
    let said = || std::fs::read_to_string(at("out")).unwrap_or_default();
    watch(&[]).unwrap_err();
    has(&said(), &["Nobody watches", "none.toml", "was not told to"]);
    let first = said();
    watch(&[]).unwrap_err();
    watch(&["--died"]).unwrap();
    assert_eq!(said(), first, "once in ten minutes");
    let looked = unix_ms() - 3 * MINUTE;
    std::fs::write(at("told.json"), format!("{{\"looked\":{looked},\"batch\":41}}")).unwrap();
    watch(&["--died"]).unwrap();
    has(&said()[first.len()..], &["its process died or was killed", "3 minutes ago", "Batch 41 was the next"]);
}

#[test]
fn idle_purse_warns_before_empty_and_clears_after_funding() {
    let (mut w, mut t) = (a_watch(), teller("true", None));
    let update = |w: &mut Watch, ms, hours| {
        let mut a = says("sequencer", true, 4, Some(3));
        if let Answer::Says { status, .. } = &mut a {
            status["l1"]["payer_hours_left"] = serde_json::json!(hours);
        }
        w.node(ms, ms, "sequencer", a);
    };
    update(&mut w, 100, 25);
    assert!(hears(&mut t, &mut w, 200).is_none());
    update(&mut w, 300, 24);
    has(&hears(&mut t, &mut w, 6_300).unwrap(), &["sequencer", "24 hours left"]);
    update(&mut w, 7_000, 6);
    has(&hears(&mut t, &mut w, 13_000).unwrap(), &["sequencer", "6 hours left"]);
    update(&mut w, 14_000, 0);
    assert!(w.troubles.iter().any(|x| x.said.contains("0 hours left") && x.over_ms.is_none()));
    update(&mut w, 15_000, 36);
    assert!(w.troubles.iter().all(|x| x.over_ms.is_some()));
    assert!(w.well());

    // A purse that is filled for 18 hours is not short when it is full.
    let (mut w, mut t) = (Watch { purse_hours: 9, ..a_watch() }, teller("true", None));
    for (ms, hours) in [(100, 18), (200, 10)] {
        update(&mut w, ms, hours);
    }
    assert!(hears(&mut t, &mut w, 6_300).is_none() && w.well());
    update(&mut w, 7_000, 9);
    has(&hears(&mut t, &mut w, 13_000).unwrap(), &["9 hours left"]);

    // Nor is one for nine hours in need at once when a third of it is spent.
    let (mut w, mut t) = (Watch { purse_hours: 4, ..a_watch() }, teller("true", None));
    update(&mut w, 100, 5);
    assert!(hears(&mut t, &mut w, 6_300).is_none() && w.well());
    update(&mut w, 7_000, 3);
    hears(&mut t, &mut w, 13_000).unwrap();
    assert!(w.troubles.iter().any(|x| x.over_ms.is_none() && x.kind == Kind::Purse));
    update(&mut w, 14_000, 2);
    assert!(w.troubles.iter().any(|x| x.over_ms.is_none() && x.kind == Kind::PurseUrgent));
}

/// A settler that Solana refuses for want of lamports is told of at once, however many hours its purse is said to last, and that it was paid.
#[test]
fn a_settler_without_the_rent_is_told_at_once() {
    let (mut w, mut t) = (a_watch(), teller("true", None));
    let update = |w: &mut Watch, ms, short: Option<&str>| {
        let mut a = says("prover-0", true, 4, Some(3));
        if let Answer::Says { status, .. } = &mut a {
            status["l1"] = serde_json::json!({ "payer_hours_left": 30, "short_of_lamports": short });
        }
        w.node(ms, ms, "prover-0", a);
    };
    update(&mut w, 100, None);
    assert!(hears(&mut t, &mut w, 6_000).is_none());
    update(&mut w, 7_000, Some("K has 5 lamports. Send it 9"));
    has(&hears(&mut t, &mut w, 13_000).unwrap(), &["Top up the settlement payer of prover-0.", "Solana refused prover-0 a settlement", "Send it 9"]);
    update(&mut w, 14_000, None);
    assert!(w.troubles.iter().all(|x| x.over_ms.is_some()) && w.well());
}

/// A quiet network makes a batch within half of the lease (`seed-demo --keep`). When there was none for all of it a person is told, once, also where the watch asks for less than the lease; and nothing of it
/// breaks a statement.
#[test]
fn a_lease_without_a_batch_is_told() {
    let (mut w, mut t) = (Watch { within: Some(10), ..a_watch() }, teller("true", None));
    let at = |slot, seq, last| super::super::Vault { freezes_after: Some(last + 900), ..vault(slot, seq, last) };
    w.vault(100, at(1_000 + LEASE, 4, 1_000));
    assert!(hears(&mut t, &mut w, 6_300).is_none());
    w.vault(6_400, at(1_001 + LEASE, 4, 1_000));
    has(&hears(&mut t, &mut w, 12_600).unwrap(), &["Look at the maker", "since slot 1000", "After slot 1900"]);
    w.vault(13_000, at(1_002 + LEASE, 4, 1_000));
    assert!(w.troubles.iter().filter(|x| x.kind == Kind::Idle).count() == 1 && w.broken().is_empty());
    w.vault(14_000, at(1_010 + LEASE, 5, 1_005 + LEASE));
    assert!(w.troubles.iter().all(|x| x.over_ms.is_some()));
    // One that nobody can ever freeze has no such end.
    let mut w = a_watch();
    w.vault(100, vault(9_000, 4, 1_000));
    assert!(w.troubles.is_empty());
}

/// A standalone follower watch (`--only-nodes --behind-s 60`) tells `--tell` when the follower falls more than a minute behind Solana, stays quiet while it keeps up under continuous batches, and tells when
/// Solana's frozen state does not match what the follower holds (wrong state, wrong batch, or missing private notes).
#[test]
fn a_follower_watch_tells_when_a_minute_behind_or_frozen_state_differs() {
    let follower_plan = |has_pool: bool| super::super::Plan {
        nodes: vec![("follower-0".into(), "http://127.0.0.1:18820".into())],
        quorum: 3, members: 4, stakes: vec![30, 25, 20, 15, 10], execution: crate::config::L1ExecutionKind::single(crate::cli::ROOM, [7; 32]),
        only_nodes: true, has_pool,
    };
    let status = |ready: bool, seq: u64, agreed: u64, state: &[u8], frozen: bool, notes_seq: Option<u64>, notes_ready: bool| Answer::Says {
        ready: Some(ready),
        why: if ready { String::new() } else { "it does not have the latest batch".into() },
        status: serde_json::json!({
            "role": "follower",
            "certified_seq": seq.checked_sub(1),
            "agreed_seq": agreed,
            "state_hex": hex::encode(state),
            "notes_seq": notes_seq,
            "notes_needed": true,
            "notes_ready": notes_ready,
            "vault": { "seq": agreed, "frozen": frozen, "solvent": true },
            "l1": { "patience_ms": 180_000 },
        }),
    };

    // 1. Healthy follower under continuous batches (catching up in 1s, agreeing within 15s) raises zero alerts.
    let (mut w, mut t) = (Watch { patient_ms: MINUTE, ..Watch::new(follower_plan(true)) }, teller("true", None));
    for i in 1..=12u64 {
        let ms = i * 10_000;
        w.vault(ms, vault(1_000 + i, i, 1_000 + i));
        w.header(ms, "follower-0", i - 1, i - 1, &digest(i - 1), &after(i - 1));
        // Follower has batch i-1 already, and agreed with Solana on i-1 (10s ago <= 60s).
        w.node(ms, ms, "follower-0", status(true, i, i - 1, &after(i - 1), false, Some(i), true));
        assert_eq!(hears(&mut t, &mut w, ms + 6_000), None, "healthy follower at step {i}");
    }

    // 2. Follower stops at batch 12 while Solana settles batch 13 at 130s: quiet before 190s, alerts at 190s (60s behind).
    w.vault(130_000, vault(1_013, 13, 1_013));
    w.node(189_000, 189_000, "follower-0", status(true, 12, 12, &after(11), false, Some(12), true));
    assert_eq!(hears(&mut t, &mut w, 195_000), None, "not yet a full minute behind");
    w.node(190_000, 190_000, "follower-0", status(true, 12, 12, &after(11), false, Some(12), true));
    has(&hears(&mut t, &mut w, 196_000).unwrap(), &["follower-0 is behind Solana.", "Solana had settled 13 batches 60 s ago", "follower-0 has 12"]);

    // When follower catches up to batch 13, whole again fires.
    w.header(200_000, "follower-0", 12, 12, &digest(12), &after(12));
    w.node(200_000, 200_000, "follower-0", status(true, 13, 13, &after(12), false, Some(13), true));
    has(&hears(&mut t, &mut w, 206_000).unwrap(), &["whole again", "Over: follower-0 is behind Solana."]);

    // 3. Vault freezes at batch 13 (state after(12)):
    //    (a) Follower has wrong state -> alerts immediately (after 5s grace).
    let frozen13 = super::super::Vault { frozen: true, ..vault(2_000, 13, 1_013) };
    w.vault(300_000, frozen13.clone());
    w.node(300_000, 300_000, "follower-0", status(true, 13, 13, &after(11), true, Some(13), true));
    assert_eq!(hears(&mut t, &mut w, 304_000), None);
    w.node(305_000, 305_000, "follower-0", status(true, 13, 13, &after(11), true, Some(13), true));
    has(&hears(&mut t, &mut w, 311_000).unwrap(), &["Solana's vault is frozen, and follower-0 does not have its frozen state."]);

    //    (b) Follower has right state but missing notes_ready -> stays in trouble, NOT whole again!
    w.node(320_000, 320_000, "follower-0", status(true, 13, 13, &after(12), true, Some(12), false));
    assert_eq!(hears(&mut t, &mut w, 330_000), None);

    //    (c) Follower has exact frozen state AND notes_ready (even with notes_seq 14 from a rolled-back batch!) -> whole again!
    w.node(340_000, 340_000, "follower-0", status(true, 13, 13, &after(12), true, Some(14), true));
    has(&hears(&mut t, &mut w, 950_000).unwrap(), &["whole again", "Solana's vault is frozen, and follower-0 does not have its frozen state."]);
    assert!(w.broken().is_empty(), "a follower-only watch does not falsely mark freeze as a protocol breach: {:?}", w.broken());

    // 4. Healthy follower that ALREADY holds Solana's frozen state when the freeze arrives raises ZERO alerts.
    let (mut w2, mut t2) = (Watch { patient_ms: MINUTE, ..Watch::new(follower_plan(true)) }, teller("true", None));
    w2.vault(1_000, vault(1_000, 4, 1_000));
    w2.header(1_000, "follower-0", 3, 3, &digest(3), &after(3));
    w2.node(1_000, 1_000, "follower-0", status(true, 4, 4, &after(3), false, Some(4), true));
    w2.vault(2_000, super::super::Vault { frozen: true, ..vault(2_000, 4, 1_000) });
    w2.node(2_000, 2_000, "follower-0", status(true, 4, 4, &after(3), true, Some(4), true));
    assert_eq!(hears(&mut t2, &mut w2, 120_000), None);
    assert!(w2.broken().is_empty());
}
