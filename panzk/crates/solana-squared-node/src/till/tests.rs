// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::{durable::Records, prover_journal::{LEAST, FRAMES, LOGGED, MADE, SPARE, read_frame, UNREAD}};
use crate::prover_market::Attribution;
use crate::l1::{L1Adapter as _, PendingTestPayment as _};
use crate::core::Task;
use crate::durable::HEAD;
use crate::l1::tests::{net, opened};
use crate::prover_market;

/// `who` settles the batch `n` alone, at `price`.
fn earns(t: &mut Till, n: u64, who: Address, price: u64) {
    t.hears(Event::Proved { by: Some(who), task: Task::Alone(n) }, price).unwrap();
    t.hears(Event::Settled { next: n + 1 }, price).unwrap();
}

#[test]
fn acceptance_is_readable_on_disk_before_any_payment_tick() {
    let dir = tempfile::tempdir().unwrap();
    let who = Asker { id: crate::prove::STRANGE, key: [7; 32], body: [0; 32] };
    let t = Till::open(dir.path()).unwrap();
    let (writer, _wake) = t.recorder(17);
    let task = Task::Alone(0);
    writer.record(Event::Proved { task, by: who.id }, Some(who)).unwrap();
    // No worker is running. Read the file through the framing check,
    // independently of the in-memory attribution.
    assert_eq!(on_disk(dir.path()), [(Event::Proved { task, by: Some(who.key) }, vec![])]);
    let standing = t.standing();
    let says = |waiting: u64, frames: u64, owed: &str| assert_eq!(standing.to_json(), serde_json::json!({ "unsettled_proofs": waiting, "log_frames": frames, "owed_lamports": owed }));
    says(1, 1, "0");
    writer.record(Event::Settled { next: 1 }, None).unwrap();
    says(0, 2, "17");
    assert_eq!(on_disk(dir.path())[1], (Event::Settled { next: 1 }, vec![(who.key, 17)]));
    drop((writer, t));
    assert_eq!(Till::open(dir.path()).unwrap().owes(&who.key), 17);
}

#[test]
fn competing_settlements_follow_confirmed_boundaries() {
    for together in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        let root = Task::Root { first: 0, last: 1 };
        let tree = [Task::Child(0), Task::Child(1), Task::Fold { first: 0, mid: 1, last: 1 }, root];
        for task in tree {
            t.hears(Event::Proved { task, by: Some([1; 32]) }, 7).unwrap();
        }
        for task in [Task::Alone(0), Task::Alone(1)] {
            t.hears(Event::Proved { task, by: Some([2; 32]) }, 7).unwrap();
        }
        let (mut writer, _wake) = t.recorder(7);
        writer.roots = true;
        writer.record(Event::Selected { task: root }, None).unwrap();
        if together {
            writer.record(Event::GivenUp { first: 0, last: 1 }, None).unwrap();
            writer.record(Event::Selected { task: Task::Alone(0) }, None).unwrap();
        }
        writer.record(Event::Settled { next: 2 }, None).unwrap();
        assert!(t.resolve(|_| Err("history unavailable".into())).is_err());
        assert_eq!((t.owes(&[1; 32]), t.owes(&[2; 32])), (0, 0));
        t.journal.lock().unwrap().anew().unwrap();
        drop((writer, t));
        let mut t = Till::open(dir.path()).unwrap();
        t.resolve(|first| {
            assert_eq!(first, 0);
            Ok(if together { 2 } else { 1 })
        }).unwrap();
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        t.resolve(|_| panic!("already credited")).unwrap();
        let amounts = if together { (7 * prover_market::pool(2), 0) } else { (0, 14) };
        assert_eq!((t.owes(&[1; 32]), t.owes(&[2; 32])), amounts);
    }
}

fn log_of(dir: &Path) -> std::path::PathBuf {
    dir.join("made.log")
}

/// What the log in `dir` says, by its bytes alone. All of them are frames.
fn on_disk(dir: &Path) -> Vec<(Event<Option<Address>>, Vec<(Address, u64)>)> {
    let bytes = std::fs::read(log_of(dir)).unwrap();
    let (frames, end) = FRAMES.scan(&bytes, |_, p| Ok::<_, std::io::Error>(read_frame(p).unwrap())).unwrap();
    assert_eq!(end, bytes.len());
    frames
}

fn made(t: &Till) -> Attribution {
    t.journal.lock().unwrap().made.clone()
}

/// A thousand proofs that wait cost the disk a thousand frames, where a snapshot at each had cost it half a million entries. Whoever brings one of them again
/// costs it nothing and gets nothing.
#[test]
fn a_proof_costs_the_disk_one_frame_however_many_wait() {
    const PROOFS: u64 = 1024;
    let dir = tempfile::tempdir().unwrap();
    let mut t = Till::open(dir.path()).unwrap();
    let (first, late) = ([0xA7; 32], [0xB7; 32]);
    for n in 0..PROOFS {
        t.hears(Event::Proved { by: Some(first), task: Task::Alone(n) }, 3).unwrap();
        assert_eq!(t.journal.lock().unwrap().log.written(), HEAD as u64 + 67 * (n + 1), "each is 67 bytes: a frame's 24, and 43 of the proof; and the file's key once");
    }
    for n in 0..PROOFS {
        t.hears(Event::Proved { by: Some(late), task: Task::Alone(n) }, 3).unwrap();
    }
    let written = t.journal.lock().unwrap().log.written();
    assert_eq!((written, std::fs::metadata(log_of(dir.path())).unwrap().len()), (HEAD as u64 + 67 * PROOFS, HEAD as u64 + 67 * PROOFS));
    // What the snapshots of that many insertions came to: 9 bytes and 59 for each proof that waits, at every one.
    let snapshots: u64 = (1..=PROOFS).map(|m| 9 + 59 * m).sum();
    assert!(written < 120_000 && snapshots > 30_000_000 && snapshots / written > 450, "{written} and not {snapshots}");
    let all = made(&t);
    drop(t);
    let mut t = Till::open(dir.path()).unwrap();
    assert_eq!((made(&t), all.len() as u64), (all, PROOFS));
    t.hears(Event::Settled { next: PROOFS }, 3).unwrap();
    assert_eq!((t.owes(&first), t.owes(&late)), (3 * PROOFS, 0));
    // They are settled, and the log says so in one frame.
    assert_eq!(on_disk(dir.path()), [(Event::Settled { next: PROOFS }, vec![])]);
    drop(t);
    assert_eq!(Till::open(dir.path()).unwrap().owes(&first), 3 * PROOFS);
}

/// Whatever a stop left of the last frame, with or without zeros where the rest was to be, the proofs before it are their first makers' and that one is whoever's brings
/// it then. Damage before the end is not cut off.
#[test]
fn a_torn_frame_is_cut_off_and_the_proofs_before_it_keep_their_makers() {
    let dir = tempfile::tempdir().unwrap();
    let (ann, ben, cat) = ([0xA7; 32], [0xB7; 32], [0xC7; 32]);
    let proved = |by, n| Event::Proved { by: Some(by), task: Task::Alone(n) };
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(proved(ann, 0), 1).unwrap();
    let before = made(&t);
    let whole = std::fs::metadata(log_of(dir.path())).unwrap().len() as usize;
    t.hears(proved(ben, 1), 1).unwrap();
    t.hears(proved(ben, 0), 1).unwrap();
    drop(t);
    let full = std::fs::read(log_of(dir.path())).unwrap();
    assert_eq!(full.len(), 2 * whole - HEAD, "the second proof of batch 0 is not written");
    for cut in whole..full.len() {
        for zeros in [false, true] {
            let mut left = full[..cut].to_vec();
            left.resize(if zeros { full.len() } else { cut }, 0);
            std::fs::write(log_of(dir.path()), &left).unwrap();
            let t = Till::open(dir.path()).unwrap();
            assert_eq!(made(&t), before, "cut at {cut}, zeros after it: {zeros}");
            assert_eq!(std::fs::read(log_of(dir.path())).unwrap(), full[..whole]);
        }
    }
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(proved(cat, 1), 1).unwrap();
    t.hears(proved(ben, 0), 1).unwrap();
    t.hears(Event::Settled { next: 2 }, 5).unwrap();
    assert_eq!([ann, ben, cat].map(|k| t.owes(&k)), [5, 0, 5]);
    drop(t);
    // A frame that arrived whole and is not what was written, with others after it.
    let full = std::fs::read(log_of(dir.path())).unwrap();
    for at in [0, 5, 9, 17, 30, HEAD, HEAD + 5, HEAD + 9, HEAD + 17, HEAD + 30, whole - 1, whole + 3] {
        let mut damaged = full.clone();
        damaged[at] ^= 1;
        std::fs::write(log_of(dir.path()), &damaged).unwrap();
        assert!(Till::open(dir.path()).is_err(), "damage at {at}");
        assert_eq!(std::fs::read(log_of(dir.path())).unwrap(), damaged);
    }
    std::fs::write(log_of(dir.path()), &full).unwrap();
    assert_eq!([ann, ben, cat].map(|k| Till::open(dir.path()).unwrap().owes(&k)), [5, 0, 5]);
}

#[test]
fn an_interrupted_write_never_acknowledges_a_retry_from_memory() {
    let who = Asker { id: crate::prove::OUTSIDE, key: [8; 32], body: [0; 32] };
    let event = |n| Event::Proved { task: Task::Alone(n), by: who.id };
    // The frame of a proof is in the file and the machine stops before it is durable: then it arrived, or a part of it, or nothing.
    for left in [67, 66, 24, 1, 0] {
        let dir = tempfile::tempdir().unwrap();
        let t = Till::open(dir.path()).unwrap();
        let (writer, _wake) = t.recorder(1);
        writer.record(event(0), Some(who)).unwrap();
        t.journal.lock().unwrap().log.stop_after(crate::durable::LogStep::Appended);
        assert!(writer.record(event(1), Some(who)).is_err());
        assert!(writer.record(event(1), Some(who)).is_err());
        assert!(writer.record(Event::Settled { next: 2 }, None).is_err());
        drop((writer, t));
        std::fs::OpenOptions::new().write(true).open(log_of(dir.path())).unwrap().set_len(HEAD as u64 + 67 + left).unwrap();
        let t = Till::open(dir.path()).unwrap();
        assert_eq!(made(&t).len(), 1 + usize::from(left == 67));
        let (writer, _wake) = t.recorder(1);
        writer.record(event(1), Some(who)).unwrap();
        writer.record(Event::Settled { next: 2 }, None).unwrap();
        assert_eq!(t.owes(&who.key), 2);
    }
    // The settlement is in the log, and the machine stops while it writes what one of its provers has earned.
    for step in crate::durable::Step::ALL {
        let dir = tempfile::tempdir().unwrap();
        let t = Till::open(dir.path()).unwrap();
        let (writer, _wake) = t.recorder(1);
        writer.record(event(0), Some(who)).unwrap();
        t.journal.lock().unwrap().records.stop_after(step);
        assert!(writer.record(Event::Settled { next: 1 }, None).is_err(), "{step:?}");
        assert!(writer.record(Event::Settled { next: 1 }, None).is_err(), "{step:?}");
        assert!(writer.record(event(1), Some(who)).is_err(), "{step:?}");
        drop((writer, t));
        let t = Till::open(dir.path()).unwrap();
        assert_eq!(t.owes(&who.key), 1, "{step:?}");
        let (writer, _wake) = t.recorder(1);
        writer.record(Event::Settled { next: 1 }, None).unwrap();
        writer.record(event(0), Some(who)).unwrap();
        writer.record(event(1), Some(who)).unwrap();
        writer.record(Event::Settled { next: 2 }, None).unwrap();
        assert_eq!(t.owes(&who.key), 2, "{step:?}");
    }
}

/// A log that is mostly about settled proofs is written anew with those that wait, and wherever that stops the node goes on from the old log or the new one.
#[test]
fn a_log_of_settled_proofs_is_written_anew_wherever_the_machine_stops() {
    use crate::durable::LogStep;
    let (who, far) = ([0xA7; 32], Task::Alone(1 << 40));
    for stop in [None, Some(LogStep::Beside), Some(LogStep::Renamed)] {
        let dir = tempfile::tempdir().unwrap();
        let mut t = Till::open(dir.path()).unwrap();
        let frames = |t: &Till| t.journal.lock().unwrap().log.frames();
        t.hears(Event::Proved { by: Some(who), task: far }, 7).unwrap();
        // The network's own provers settle one batch after another, and each proof that is settled is still in the log.
        let mut n = 0;
        loop {
            t.hears(Event::Proved { by: None, task: Task::Alone(n) }, 7).unwrap();
            if frames(&t) == SPARE + 2 {
                break;
            }
            t.hears(Event::Settled { next: n + 1 }, 7).unwrap();
            n += 1;
        }
        assert_eq!(std::fs::metadata(log_of(dir.path())).unwrap().len(), t.journal.lock().unwrap().log.written());
        // With the next settlement the proofs that wait, one, are less than half of what is not [`SPARE`].
        let settled = Event::Settled { next: n + 1 };
        let kept = [(settled, vec![]), (Event::Proved { by: Some(who), task: far }, vec![])];
        match stop {
            None => {
                t.hears(settled, 7).unwrap();
                assert_eq!((frames(&t), on_disk(dir.path())), (2, kept.to_vec()));
            }
            Some(step) => {
                t.journal.lock().unwrap().log.stop_after(step);
                assert!(t.hears(settled, 7).is_err() && t.hears(settled, 7).is_err(), "{step:?}");
                assert_eq!(on_disk(dir.path()).len() as u64, if step == LogStep::Beside { SPARE + 3 } else { 2 });
            }
        }
        let all = made(&t);
        drop(t);
        let mut t = Till::open(dir.path()).unwrap();
        assert_eq!(made(&t), all, "{stop:?}");
        assert!(!dir.path().join("made.log.new").exists(), "{stop:?}");
        t.hears(settled, 7).unwrap();
        t.hears(Event::Settled { next: (1 << 40) + 1 }, 7).unwrap();
        assert_eq!(t.owes(&who), 7, "{stop:?}");
        assert!(frames(&t) <= 3 && on_disk(dir.path()).last().map(|f| f.0) == Some(Event::Settled { next: (1 << 40) + 1 }), "{stop:?}");
        drop(t);
        assert_eq!(Till::open(dir.path()).unwrap().owes(&who), 7, "{stop:?}");
    }
}

/// A record that says something else than that there is a log stops the node, and stays as it was.
#[test]
fn a_disk_with_another_record_of_the_provers_is_refused() {
    let dir = tempfile::tempdir().unwrap();
    let put = |b: &[u8]| Records::open(dir.path()).unwrap().put(MADE, b).unwrap();
    for other in [&[][..], &[0, 0, 0, 0], &[0, 0, 0, 0, 5], &[0; 4 + 66]] {
        put(other);
        assert_eq!(Till::open(dir.path()).err().as_deref(), Some(UNREAD), "{other:?}");
        assert_eq!(Records::open(dir.path()).unwrap().get(MADE).unwrap().unwrap(), other);
        assert!(!dir.path().join("made.log").exists());
    }
    put(LOGGED);
    assert!(Till::open(dir.path()).is_ok());
}

#[test]
fn overflow_leaves_the_proof_recoverable() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = Till::open(dir.path()).unwrap();
    let who = [7; 32];
    t.hears(Event::Proved { task: Task::Committee(0), by: Some(who) }, u64::MAX).unwrap();
    assert!(t.hears(Event::Settled { next: 1 }, u64::MAX).is_err());
    drop(t);
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(Event::Settled { next: 1 }, 5).unwrap();
    assert_eq!(t.owes(&who), 10);
}

/// Proofs come one after another without a pause, and whoever makes them is paid meanwhile.
#[test]
fn a_busy_network_pays_its_provers() {
    let n = net();
    let l = opened(&n);
    let dir = tempfile::tempdir().unwrap();
    let (tell, earned) = std::sync::mpsc::channel();
    let paid = std::sync::atomic::AtomicBool::new(false);
    let all = std::thread::scope(|s| {
        // Longer than any wait for a quiet moment.
        let proofs = s.spawn(|| {
            let tell = tell;
            (0..200).take_while(|n| {
                tell.send(Event::Proved { by: Some([0xC7; 32]), task: Task::Alone(*n) }).unwrap();
                tell.send(Event::Settled { next: n + 1 }).unwrap();
                std::thread::sleep(Duration::from_millis(50));
                !paid.load(std::sync::atomic::Ordering::Relaxed)
            }).count()
        });
        Till::open(dir.path()).unwrap().run(&earned, LEAST, "test", |t| t.pay(&l).inspect(|n| if *n > 0 { paid.store(true, std::sync::atomic::Ordering::Relaxed) }));
        proofs.join().unwrap()
    });
    assert!(all < 200, "paid when no more proofs came, and not before");
    assert!(l.balance(&[0xC7; 32]).unwrap() >= LEAST);
}

#[test]
fn only_the_sealing_stake_is_paid_after_settlement() {
    use panzk_zkvm::solana_squared::blind_seq::Weights;
    let w = Weights { total: 6, of: vec![3, 2, 1], before: vec![] };
    assert!(prover_market::lock_stakes(&w, [0, 0, 2]).is_err());
    assert!(prover_market::lock_stakes(&w, [0, 1, 3]).is_err());
    let weights = prover_market::lock_stakes(&w, [1, 0, 1]).unwrap();
    assert_eq!(weights, [3, 2, 0]);
    let later = Weights { total: 3, of: vec![0, 2, 1], before: vec![(6, w.of)] };
    assert_eq!(prover_market::lock_stakes(&later, [0, 1]).unwrap(), weights);

    let both = Weights { total: 4, of: vec![0, 3, 1], before: vec![(7, vec![3, 3, 1])] };
    assert_eq!(prover_market::lock_stakes(&both, [0, 1]).unwrap(), [3, 3, 0]);
    let passive = Weights { total: 4, of: vec![0, 3, 1], before: vec![] };
    assert_eq!(prover_market::lock_stakes(&passive, [0, 1]).unwrap(), [0, 3, 0]);

    let n = net();
    let l = opened(&n);
    let dir = tempfile::tempdir().unwrap();
    let members = [[0xA7; 32], [0xB7; 32], [0xC7; 32]];
    let balances = || members.map(|k| l.balance(&k).unwrap());
    let (carrier, events) = prover_market::allocate(0, 5 * LEAST + 1, &Default::default(), 0, 0,
        [0xD7; 32], &members, Some(&weights)).unwrap();
    assert_eq!(carrier, 0);
    for pass in 0..3 {
        let mut t = Till::open(dir.path()).unwrap();
        for &e in &events {
            t.hears(e, 0).unwrap();
        }
        if pass == 0 {
            assert_eq!(t.pay(&l).unwrap(), 0);
            assert_eq!(balances(), [0; 3]);
            continue;
        }
        t.hears(Event::Settled { next: 1 }, 0).unwrap();
        assert_eq!(t.pay(&l).unwrap(), if pass == 1 { 5 * LEAST + 1 } else { 0 });
        assert_eq!(balances(), [3 * LEAST, 2 * LEAST + 1, 0]);
    }
}

/// Each is paid once, when it has earned enough, whatever stops the process: with the payment written and not sent, or sent and not known to be.
#[test]
fn a_prover_is_paid_once() {
    let n = net();
    let l = opened(&n);
    let dir = tempfile::tempdir().unwrap();
    let (ann, ben) = ([0xA7; 32], [0xB7; 32]);
    let has = |k: &Address| l.balance(k).unwrap();
    let mut t = Till::open(dir.path()).unwrap();
    earns(&mut t, 0, ann, LEAST - 1);
    assert_eq!((t.pay(&l).unwrap(), has(&ann)), (0, 0), "it is less than anybody is paid at once");
    earns(&mut t, 1, ann, 1);
    earns(&mut t, 2, ben, 3 * LEAST);
    assert_eq!(t.pay(&l).unwrap(), 4 * LEAST);
    assert_eq!((has(&ann), has(&ben), t.owes(&ann), t.owes(&ben)), (LEAST, 3 * LEAST, 0, 0));

    // The payment is written down, and then the machine stops: before it is sent, and after.
    for sent in [false, true] {
        let before = has(&ann);
        earns(&mut t, 3 + u64::from(sent), ann, 2 * LEAST);
        let a = t.account(&ann);
        let p = Sent { tx: l.payment(&[(ann, a.owed())]).unwrap(), of: vec![(ann, a.earned)] };
        t.journal.lock().unwrap().records.put(SENT, &p.to_bytes().unwrap()).unwrap();
        if sent {
            l.rpc.submit(&p.tx).unwrap();
        }
        drop(t);
        t = Till::open(dir.path()).unwrap();
        assert_eq!((t.pay(&l).unwrap(), has(&ann) - before, t.owes(&ann)), (2 * LEAST, 2 * LEAST, 0), "sent before the stop: {sent}");
        // It looked just now, and nothing is due.
        assert_eq!(t.pay(&l).unwrap(), 0);
    }
    drop(t);
    assert_eq!(Till::open(dir.path()).unwrap().account(&ann), Account { earned: 5 * LEAST, paid: 5 * LEAST });
}

/// Seven provers have ten megabytes each at their addresses, more together than one transaction may load, so no payment to all of them lands. The others are paid, and so are they.
#[test]
fn no_account_of_a_prover_keeps_the_others_from_their_pay() {
    let n = net();
    let l = opened(&n);
    let dir = tempfile::tempdir().unwrap();
    let mut t = Till::open(dir.path()).unwrap();
    let (large, honest): (Vec<Address>, Address) = ((1..=7).map(|i| [i; 32]).collect(), [0xC7; 32]);
    for (i, k) in large.iter().enumerate() {
        l.rpc.put(k, &[9; 32], vec![0; 10 << 20]).unwrap();
        earns(&mut t, i as u64, *k, LEAST);
    }
    earns(&mut t, 7, honest, LEAST);
    let has: Vec<u64> = large.iter().map(|k| l.balance(k).unwrap()).collect();
    let mut looks = 0;
    while t.owes(&honest) > 0 || large.iter().any(|k| t.owes(k) > 0) {
        assert!(looks < 40, "after {looks} looks {} lamports are owed to the honest one", t.owes(&honest));
        // Half a minute passes. What was refused is too old to land.
        t.looked = None;
        let _ = t.pay(&l);
        (0..400).for_each(|_| drop(l.rpc.latest_blockhash().unwrap()));
        looks += 1;
    }
    assert_eq!(l.balance(&honest).unwrap(), LEAST);
    assert!(large.iter().zip(has).all(|(k, had)| l.balance(k).unwrap() == had + LEAST), "each is paid once");
}

#[test]
fn a_settlement_cannot_silently_clip_credits() {
    let dir = tempfile::tempdir().unwrap();
    let mut till = Till::open(dir.path()).unwrap();
    let who = [19; 32];
    for (seq, lamports) in [(0, u64::MAX), (1, 1)] {
        till.hears(Event::Credit { seq, who, lamports }, 0).unwrap();
    }
    assert!(till.hears(Event::Settled { next: 2 }, 0).is_err());
    assert_eq!(till.owes(&who), 0);
    assert_eq!(on_disk(dir.path()).len(), 2);
    till.hears(Event::Settled { next: 1 }, 0).unwrap();
    assert_eq!(till.owes(&who), u64::MAX);
}

#[test]
fn four_way_fees_and_void_refunds_mature_once_with_the_dyadic_tree() {
    let dir = tempfile::tempdir().unwrap();
    let [ann, ben, cat, check, producer, member, payer] = [1, 2, 3, 4, 5, 6, 7].map(|b| [b; 32]);
    let meter = crate::book::FeeMeter {
        data: 50, proving: 120, void_cost: 11, refunds: [(payer, 11)].into(), ..Default::default()
    };
    // With proof sharing off only the overpayment is due, still once.
    {
        let refunds = tempfile::tempdir().unwrap();
        let mut till = Till::open(refunds.path()).unwrap();
        for e in prover_market::credits(0, &meter.refunds) {
            till.hears(e, 0).unwrap();
            till.hears(e, 0).unwrap();
        }
        till.hears(Event::Settled { next: 1 }, 0).unwrap();
        assert_eq!((till.owes(&payer), till.owes(&producer)), (11, 0));
    }
    // 50 data + 120 proving + 41 margin/tip + two reserves of 11.
    // The producer also holds one of the four units of committee stake.
    let mut carrier = 0;
    let mut events = vec![];
    for seq in 0..4 {
        let (kept, due) = prover_market::allocate(seq, 233, &meter, 0, 5000,
            producer, &[producer, member], Some(&[1, 3])).unwrap();
        assert_eq!(kept, 61);
        carrier += kept;
        events.extend(due);
        events.push(Event::Proved { by: Some(check), task: Task::Committee(seq) });
    }
    for (first, who) in [(0, ann), (2, ben)] {
        for task in [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }] {
            events.push(Event::Proved { by: Some(who), task });
        }
    }
    for task in [Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }] {
        events.push(Event::Proved { by: Some(cat), task });
    }
    for _ in 0..2 {
        let mut till = Till::open(dir.path()).unwrap();
        for &event in &events {
            till.hears(event, 0).unwrap();
        }
        assert_eq!(till.owes(&member), 0);
    }
    for _ in 0..2 {
        let mut till = Till::open(dir.path()).unwrap();
        till.hears(Event::Settled { next: 4 }, 0).unwrap();
        for &event in &events {
            till.hears(event, 0).unwrap();
        }
        let due = [ann, ben, cat, check, producer, member, payer].map(|k| till.owes(&k));
        assert_eq!(due, [120, 120, 160, 80, 100, 64, 44]);
        assert_eq!(carrier + due.iter().sum::<u64>(), 4 * 233);
    }
}

/// What the fees of a span have for its provers is in the log before its proofs are, and is paid beside the price, once, wherever the machine stops.
#[test]
fn the_fees_of_a_span_reach_its_provers_across_restarts() {
    let dir = tempfile::tempdir().unwrap();
    let (ann, ben, cat, price) = ([0xA7; 32], [0xB7; 32], [0xC7; 32], 10_000);
    let by = |first: u64, who| [Task::Child(first), Task::Child(first + 1), Task::Fold { first, mid: first + 1, last: first + 1 }].map(|task| Event::Proved { by: Some(who), task });
    let mut l: Vec<Event<Option<Address>>> = (0..4).map(|seq| Event::Collected { seq, lamports: 200_000 }).collect();
    l.extend(by(2, ben).into_iter().chain(by(0, ann)));
    l.extend([Task::Fold { first: 0, mid: 2, last: 3 }, Task::Root { first: 0, last: 3 }].map(|task| Event::Proved { by: Some(cat), task }));
    for e in l {
        for _ in 0..2 {
            let mut t = Till::open(dir.path()).unwrap();
            t.hears(e, price).unwrap();
        }
    }
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(Event::Settled { next: 4 }, price).unwrap();
    // 40 units of proofs and 8 of what the committee checked, which was the network's own work.
    let unit = 800_000 / 48;
    let owed = [ann, ben, cat].map(|k| t.owes(&k));
    assert_eq!(owed, [12, 12, 16].map(|w| w * (price + unit)));
    assert!(owed.iter().sum::<u64>() - 40 * price <= 800_000);
    drop(t);
    assert_eq!([ann, ben, cat].map(|k| Till::open(dir.path()).unwrap().owes(&k)), owed);
}

/// Who made the proofs of a span is known after a restart, and they are paid for it once and in full, whenever the machine stops.
#[test]
fn a_span_is_paid_for_once_whenever_the_machine_stops() {
    let dir = tempfile::tempdir().unwrap();
    let (ann, ben, price) = ([0xA7; 32], [0xB7; 32], 7);
    let mut t = Till::open(dir.path()).unwrap();
    let all = (3..=9).map(Task::Child).chain(prover_market::folds(3, 9)).chain([Task::Root { first: 3, last: 9 }]);
    for (i, task) in all.enumerate() {
        t.hears(Event::Proved { by: Some(if i % 3 == 0 { ann } else { ben }), task }, price).unwrap();
        assert_eq!([ann, ben].map(|k| t.owes(&k)), [0, 0], "nothing is settled");
    }
    drop(t);
    let mut t = Till::open(dir.path()).unwrap();
    t.hears(Event::Settled { next: 10 }, price).unwrap();
    let owed = [ann, ben].map(|k| t.owes(&k));
    assert_eq!(owed.iter().sum::<u64>(), price * prover_market::pool(7));
    // The record is there and one of the accounts is not.
    t.journal.lock().unwrap().has(ben, Account::default()).unwrap();
    drop(t);
    let mut t = Till::open(dir.path()).unwrap();
    assert_eq!([ann, ben].map(|k| t.owes(&k)), owed);
    t.hears(Event::Settled { next: 10 }, price).unwrap();
    t.hears(Event::Settled { next: 11 }, price).unwrap();
    assert_eq!([ann, ben].map(|k| t.owes(&k)), owed);
}
