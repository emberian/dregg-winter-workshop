//! Two `dragon_dead_drop` replica processes, a submitter process that exits, and fresh pickup processes.

mod common;

use std::net::SocketAddr;
use std::process::Command;

use common::{chi2_top_nibble, Daemon, Scratch};
use dragons_breath_condenser::dead_drop::{
    dpf_eval_all, os_rng, quantize_embeddings, BiometricSearch, DeadDropError, DpfKey, Match, Receipt,
};
use dragons_breath_condenser::dead_drop_net::{
    epoch_meta, pickup_dpf_tcp, pickup_rlwe_tcp, pickup_xor_tcp, post, unseal, DropError, Ticket,
};
use dragons_breath_condenser::program::{ClearOutsourcer, ONE};
use dragons_breath_core::field::Xof;

const BIN: &str = env!("CARGO_BIN_EXE_dragon_dead_drop");
const SLOTS: usize = 64;
/// Per-replica `(admin, sync)` tokens: each replica's operator secret differs from the other's.
const TOKENS_A: (&str, &str) = (
    "a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7a7",
    "5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a5a",
);
const TOKENS_B: (&str, &str) = (
    "b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7b7",
    "5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b5b",
);

fn replica(scratch: &Scratch, tag: &str, (admin, sync): (&str, &str)) -> Daemon {
    Daemon::spawn(Command::new(BIN).args([
        "serve",
        "--epoch",
        "21",
        "--slots",
        "64",
        "--slot-bytes",
        "128",
        "--query-log",
        scratch.path(&format!("{tag}.queries")).to_str().unwrap(),
        "--pid-file",
        scratch.path(&format!("{tag}.pid")).to_str().unwrap(),
        "--admin-token",
        admin,
        "--sync-token",
        sync,
    ]))
}

/// A condenser batch: private embeddings matched against a gallery.
fn batch_results() -> Vec<Match> {
    let (dim, gallery, batch) = (32, 80, 6);
    let mut x = Xof::new(&[b"drop-batch"]);
    let gal: Vec<Vec<f64>> = (0..gallery).map(|_| (0..dim).map(|_| x.unit_f64() * 2.0 - 1.0).collect()).collect();
    let queries: Vec<Vec<f64>> = (0..batch).map(|i| gal[i * 11 + 2].clone()).collect();
    let search = BiometricSearch::new(batch, dim, gallery).unwrap();
    let mut out = ClearOutsourcer::new();
    out.insert(search.gallery, quantize_embeddings(&gal).t().to_field());
    search.search(&mut out, &quantize_embeddings(&queries), 500, (0.8 * ONE as f64) as i64).unwrap()
}

/// `(kind, query bytes)` in arrival order.
fn query_log(bytes: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let mut out = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        let n = u32::from_le_bytes(bytes[i + 1..i + 5].try_into().unwrap()) as usize;
        out.push((bytes[i], bytes[i + 5..i + 5 + n].to_vec()));
        i += 5 + n;
    }
    out
}

#[test]
fn results_posted_by_a_departed_submitter_are_picked_up_privately() {
    let scratch = Scratch::new("drop");
    let a = replica(&scratch, "a", TOKENS_A);
    let b = replica(&scratch, "b", TOKENS_B);
    let addrs: [SocketAddr; 2] = [a.addr, b.addr];
    let (sa, sb) = (a.addr.to_string(), b.addr.to_string());

    let matches = batch_results();
    let mut submit = Command::new(BIN);
    submit.args(["submit", "--replica", &sa, "--replica", &sb, "--out-dir", scratch.0.to_str().unwrap()]);
    for (i, m) in matches.iter().enumerate() {
        let p = scratch.path(&format!("result-{i}"));
        std::fs::write(&p, m.to_payload()).unwrap();
        submit.arg("--result").arg(p);
    }
    // `status` returns only once the submitter has exited
    assert!(submit.status().unwrap().success());

    // A write that reached replica A only, before the epoch closes. Slots are content-derived
    // and the operator rollover reconciles both replicas, so it shifts and breaks nothing.
    post(a.addr, b"only on a").unwrap();
    let mut roll = Command::new(BIN);
    roll.args(["rollover", "--replica", &sa, "--replica", &sb]);
    roll.args(["--admin-token", TOKENS_A.0, "--admin-token", TOKENS_B.0, "--sync-token", TOKENS_A.1, "--sync-token", TOKENS_B.1]);
    assert!(roll.status().unwrap().success());

    let meta = epoch_meta(a.addr).unwrap();
    assert_eq!(meta.epoch, 22);
    assert_eq!(meta.frozen_epochs.iter().map(|f| f.epoch).collect::<Vec<_>>(), vec![21]);
    assert_eq!(meta, epoch_meta(b.addr).unwrap());

    // a fresh process per pickup, across DPF-XOR, StreamReinsPIRe-PIR, and raw XOR
    for (i, mode) in [(1usize, "dpf"), (2, "xor"), (4, "rlwe")] {
        let out = scratch.path(&format!("picked-{mode}"));
        let mut c = Command::new(BIN);
        c.args(["pickup", "--mode", mode, "--replica", &sa]);
        if mode == "dpf" || mode == "xor" {
            c.args(["--replica", &sb]);
        }
        c.arg("--ticket").arg(scratch.path(&format!("ticket-{i}"))).arg("--out").arg(&out);
        assert!(c.status().unwrap().success(), "{mode}");
        assert_eq!(Match::from_payload(&std::fs::read(out).unwrap()), Some(matches[i]));
    }

    let tickets: Vec<Ticket> =
        (0..matches.len()).map(|i| Ticket::from_bytes(&std::fs::read(scratch.path(&format!("ticket-{i}"))).unwrap()).unwrap()).collect();
    let mut rng = os_rng();
    for (t, m) in tickets.iter().zip(&matches) {
        for sealed in [
            pickup_dpf_tcp(addrs, &t.receipt, &mut rng).unwrap(),
            pickup_rlwe_tcp(a.addr, &t.receipt, &mut rng).unwrap(),
            pickup_xor_tcp(addrs, &t.receipt, &mut rng).unwrap(),
        ] {
            // the board holds ciphertext only
            assert!(!sealed.windows(m.to_payload().len()).any(|w| w == m.to_payload()));
            assert_eq!(Match::from_payload(&unseal(&t.key, t.receipt.epoch, &sealed).unwrap()), Some(*m));
        }
    }

    // a receipt with another address never opens
    let wrong = Receipt { address: [7; 32], ..tickets[0].receipt };
    assert!(matches!(pickup_dpf_tcp(addrs, &wrong, &mut rng), Err(DropError::Board(DeadDropError::Integrity))));
    assert!(matches!(pickup_rlwe_tcp(b.addr, &wrong, &mut rng), Err(DropError::Board(DeadDropError::Integrity))));
    assert!(matches!(pickup_xor_tcp(addrs, &wrong, &mut rng), Err(DropError::Board(DeadDropError::Integrity))));

    // what the servers see while one slot is fetched over and over
    let logged = |tag: &str| query_log(&std::fs::read(scratch.path(&format!("{tag}.queries"))).unwrap());
    let (before_a, before_b) = (logged("a").len(), logged("b").len());
    let target = &tickets[3].receipt;
    let (xor_trials, dpf_trials, rlwe_trials) = (400, 128, 4);
    for _ in 0..xor_trials {
        pickup_xor_tcp(addrs, target, &mut rng).unwrap();
    }
    let seen: [Vec<(u8, Vec<u8>)>; 2] = [logged("a").split_off(before_a), logged("b").split_off(before_b)];
    for (s, log) in seen.iter().enumerate() {
        assert_eq!(log.len(), xor_trials);
        for slot in 0..SLOTS {
            let ones = log.iter().filter(|(k, q)| *k == 1 && q[slot / 8] >> (slot % 8) & 1 == 1).count();
            // six standard deviations of Binomial(400, 1/2)
            assert!((ones as i64 - 200).abs() < 60, "server {s} slot {slot}: {ones}");
        }
    }
    // control: the two servers together would learn the slot
    for ((_, qa), (_, qb)) in seen[0].iter().zip(&seen[1]) {
        let diff: Vec<usize> = (0..SLOTS).filter(|&i| (qa[i / 8] ^ qb[i / 8]) >> (i % 8) & 1 == 1).collect();
        assert_eq!(diff, vec![target.slot]);
    }

    // DPF-XOR query logs: uniform random root seeds per replica, fixed wire size, combined keys select target.slot.
    let (before_dpf_a, before_dpf_b) = (logged("a").len(), logged("b").len());
    for _ in 0..dpf_trials {
        pickup_dpf_tcp(addrs, target, &mut rng).unwrap();
    }
    let dpf_a = logged("a").split_off(before_dpf_a);
    let dpf_b = logged("b").split_off(before_dpf_b);
    assert_eq!((dpf_a.len(), dpf_b.len()), (dpf_trials, dpf_trials));
    let mut seed_words_a = Vec::with_capacity(4 * dpf_trials);
    for ((ka_kind, qa), (kb_kind, qb)) in dpf_a.iter().zip(&dpf_b) {
        assert_eq!((*ka_kind, *kb_kind), (3, 3));
        assert_eq!(qa.len(), qb.len());
        let key_a = DpfKey::from_bytes(&qa[8..]).unwrap();
        let key_b = DpfKey::from_bytes(&qb[8..]).unwrap();
        for chunk in key_a.root_seed.chunks_exact(4) {
            seed_words_a.push(u32::from_le_bytes(chunk.try_into().unwrap()));
        }
        let bits_a = dpf_eval_all(&key_a);
        let bits_b = dpf_eval_all(&key_b);
        let diff: Vec<usize> = (0..SLOTS).filter(|&i| ((bits_a[i / 8] ^ bits_b[i / 8]) >> (i % 8)) & 1 == 1).collect();
        assert_eq!(diff, vec![target.slot]);
    }
    assert!(chi2_top_nibble(&seed_words_a, 28) < 60.0);

    // Single-server StreamReinsPIRe-PIR query logs: kind == 4, fixed wire length, freshly randomized per pickup.
    let before_rlwe = logged("a").len();
    for _ in 0..rlwe_trials {
        pickup_rlwe_tcp(a.addr, target, &mut rng).unwrap();
    }
    let rlwe = logged("a").split_off(before_rlwe);
    assert_eq!(rlwe.len(), rlwe_trials);
    assert!(rlwe.iter().all(|(k, q)| *k == 4 && q.len() == rlwe[0].1.len()));
    assert_ne!(rlwe[0].1, rlwe[1].1);

    // writes to one replica's open epoch never disturb pickups from the frozen epoch
    post(a.addr, b"only on a, epoch 22").unwrap();
    for t in &tickets {
        assert!(pickup_dpf_tcp(addrs, &t.receipt, &mut rng).is_ok());
        assert!(pickup_xor_tcp(addrs, &t.receipt, &mut rng).is_ok());
    }
}
