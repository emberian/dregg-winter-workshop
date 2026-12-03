//! Two `dragon_dead_drop` replica processes, a submitter process that exits, and fresh pickup processes.

mod common;

use std::net::SocketAddr;
use std::process::Command;

use common::{chi2_top_nibble, Daemon, Scratch};
use dragons_breath_condenser::dead_drop::{os_rng, quantize_embeddings, BiometricSearch, DeadDropError, Match, Receipt};
use dragons_breath_condenser::dead_drop_net::{
    epoch_meta, pickup_lwe_tcp, pickup_xor_tcp, post, unseal, DropError, Ticket,
};
use dragons_breath_condenser::program::{ClearOutsourcer, ONE};
use dragons_breath_core::field::Xof;

const BIN: &str = env!("CARGO_BIN_EXE_dragon_dead_drop");
const SLOTS: usize = 64;

fn replica(scratch: &Scratch, tag: &str) -> Daemon {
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
    let a = replica(&scratch, "a");
    let b = replica(&scratch, "b");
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

    let meta = epoch_meta(a.addr).unwrap();
    assert_eq!((meta.epoch, meta.filled), (21, matches.len()));
    assert_eq!(meta, epoch_meta(b.addr).unwrap());

    // a fresh process per pickup, both schemes
    for (i, mode) in [(1usize, "xor"), (4, "lwe")] {
        let out = scratch.path(&format!("picked-{mode}"));
        let mut c = Command::new(BIN);
        c.args(["pickup", "--mode", mode, "--replica", &sa]);
        if mode == "xor" {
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
        for sealed in [pickup_xor_tcp(addrs, &t.receipt, &mut rng).unwrap(), pickup_lwe_tcp(a.addr, &t.receipt, &mut rng).unwrap()] {
            // the board holds ciphertext only
            assert!(!sealed.windows(m.to_payload().len()).any(|w| w == m.to_payload()));
            assert_eq!(Match::from_payload(&unseal(&t.key, t.receipt.epoch, &sealed).unwrap()), Some(*m));
        }
    }

    // a receipt with another address never opens
    let wrong = Receipt { address: [7; 32], ..tickets[0].receipt };
    assert!(matches!(pickup_xor_tcp(addrs, &wrong, &mut rng), Err(DropError::Board(DeadDropError::Integrity))));
    assert!(matches!(pickup_lwe_tcp(b.addr, &wrong, &mut rng), Err(DropError::Board(DeadDropError::Integrity))));

    // what the servers see while one slot is fetched over and over
    let logged = |tag: &str| query_log(&std::fs::read(scratch.path(&format!("{tag}.queries"))).unwrap());
    let (before_a, before_b) = (logged("a").len(), logged("b").len());
    let target = &tickets[3].receipt;
    let (xor_trials, lwe_trials) = (400, 48);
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

    let before = logged("a").len();
    for _ in 0..lwe_trials {
        pickup_lwe_tcp(a.addr, target, &mut rng).unwrap();
    }
    let lwe = logged("a").split_off(before);
    let word = |q: &[u8], i: usize| u32::from_le_bytes(q[4 * i..4 * i + 4].try_into().unwrap());
    let wanted: Vec<u32> = lwe.iter().map(|(_, q)| word(q, target.slot)).collect();
    let all: Vec<u32> = lwe.iter().flat_map(|(_, q)| (0..SLOTS).map(|i| word(q, i))).collect();
    assert!(lwe.iter().all(|(k, q)| *k == 2 && q.len() == 4 * SLOTS));
    assert!(chi2_top_nibble(&all, 28) < 60.0);
    assert!(chi2_top_nibble(&wanted, 28) < 60.0);

    // replicas that diverge are reported, not silently mixed
    post(a.addr, b"only on a").unwrap();
    assert!(matches!(pickup_xor_tcp(addrs, target, &mut rng), Err(DropError::ReplicaMismatch)));
}
