// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network that settles by roots: more batches come than L1 takes one by one, so provers whom nobody knows fold their proofs, and one proof settles many. L1 is as slow here as a cluster far away.

use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::AtomicU64;

use super::follow::{Follower, account_at, key_file};
use super::*;

/// What stands between the nodes and L1: every request takes so many milliseconds longer.
struct Far {
    url: String,
    ms: Arc<AtomicU64>,
}

impl Far {
    fn from(l1: &str, ms: u64) -> Far {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let f = Far { url: format!("http://{}", listener.local_addr().unwrap()), ms: Arc::new(AtomicU64::new(ms)) };
        let (to, ms) = (l1.trim_start_matches("http://").trim_end_matches('/').to_string(), f.ms.clone());
        std::thread::spawn(move || {
            for near in listener.incoming().flatten() {
                let (to, ms) = (to.clone(), ms.clone());
                std::thread::spawn(move || drop(Self::pass(near, &to, &ms)));
            }
        });
        f
    }

    /// One connection. The first bytes after an answer are a new request, and those wait.
    fn pass(mut near: TcpStream, to: &str, ms: &Arc<AtomicU64>) -> std::io::Result<()> {
        // The network is still being made when the first node asks.
        let mut far = (0..200).find_map(|_| TcpStream::connect(to).ok().or_else(|| { std::thread::sleep(Duration::from_millis(50)); None })).ok_or(std::io::ErrorKind::TimedOut)?;
        let answered = Arc::new(std::sync::atomic::AtomicBool::new(true));
        let (mut back, mut out, told) = (far.try_clone()?, near.try_clone()?, answered.clone());
        std::thread::spawn(move || {
            let mut b = [0; 1 << 16];
            while let Ok(n @ 1..) = back.read(&mut b) {
                told.store(true, Ordering::Relaxed);
                if out.write_all(&b[..n]).is_err() {
                    break;
                }
            }
            let _ = out.shutdown(std::net::Shutdown::Both);
        });
        let mut b = [0; 1 << 16];
        loop {
            let n = near.read(&mut b)?;
            if n == 0 {
                return far.shutdown(std::net::Shutdown::Both);
            }
            if answered.swap(false, Ordering::Relaxed) {
                std::thread::sleep(Duration::from_millis(ms.load(Ordering::Relaxed)));
            }
            far.write_all(&b[..n])?;
        }
    }
}

/// `solana-squared prove`: somebody with a key, whom the sequencer pays at that address.
struct Prover {
    process: Child,
    address: [u8; 32],
}

impl Drop for Prover {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
    }
}

impl Prover {
    fn start(n: &Net, key: &Path, threads: usize) -> Prover {
        let address = addr(&load_ed25519_signing_key(key).unwrap());
        let args = ["prove", "--sequencer", &n.sequencer, "--vault", &n.m().vault_address_hex, "--key-file", &key.to_string_lossy(), "--threads", &threads.to_string()].map(str::to_owned);
        Prover { process: Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).stdout(Stdio::null()).spawn().unwrap(), address }
    }
}

/// What L1 settled so far: of each settlement its first batch and its last, and its compute units.
pub(super) fn settlements(e: &Events) -> Vec<(u64, u64, u64)> {
    e.seen.lock().unwrap().iter().filter_map(|e| if let WsEvent::BatchSettledOnL1 { first_seq, seq, units, .. } = e { Some((*first_seq, *seq, *units)) } else { None }).collect()
}

/// Three provers outside do all the work, one that the operator named and two whom nobody knows. Under a light load each batch settles by itself. Then the queue of L1 fills, L1 is so far away that it takes as long for a settlement as a prover for a fold and a root, and batches wait: their proofs are folded, the one with a name is killed while
/// it has a fold or a root in hand, somebody pays in and somebody takes out meanwhile, and everything settles, many batches at once. Each exit is claimed, by the settlement that has it. The explorer says
/// of each batch with which others it settled, and every prover is paid, the one that is gone too. A stranger's follower has it all, and when every machine of the operator's is gone it takes both users out of the frozen
/// vault, whose last state a root has left.
#[test]
fn many_batches_settle_as_one_while_a_prover_dies() {
    let keys = tempfile::tempdir().unwrap();
    let file = |i: u8| keys.path().join(format!("{i}.key"));
    (0..3).for_each(|i| std::fs::write(file(i), [0xE0 + i; 32]).unwrap());
    let known = vec![hex::encode(addr(&SigningKey::from_bytes(&[0xE0; 32])))];
    // Before anything runs its L1 is not there, so what stands before it is made first.
    let port = free_ports();
    let far = Far::from(&format!("http://127.0.0.1:{port}"), 0);
    // SAFETY: the tests of this file run one after another, and no thread of this process reads its environment now.
    unsafe { std::env::set_var(solana_squared_node::l1::RPC_URL, &far.url) };
    let n = Net::made(
        |o| {
            o.execution = L1ExecutionKind::in_room("open");
            o.lease_slots = solana_squared_node::cli::own_lease(&o.execution, &o.producers, o.slot_len);
            (o.pool, o.provers, o.max_seqs, o.base_port) = (false, 1, 512, port);
        },
        |made| {
            let c = RoleConfig::load(&made.sequencer).unwrap();
            RoleConfig { prover_keys: known, prover_lamports: 1_500_000, ..c }.save(&made.sequencer).unwrap();
        },
    );
    unsafe { std::env::remove_var(solana_squared_node::l1::RPC_URL) };
    n.of.kill("prover-0").unwrap();
    assert!(n.m().execution.takes_roots(), "a new network takes roots");
    let threads = (std::thread::available_parallelism().unwrap().get() / 3).max(1);
    let mut provers: Vec<Option<Prover>> = (0..3).map(|i| Some(Prover::start(&n, &file(i), threads))).collect();
    let addresses: Vec<[u8; 32]> = provers.iter().flatten().map(|p| p.address).collect();

    let events = Events::of(&n.sequencer);
    let (alice, bob) = (user(60), user(61));
    [&alice, &bob].into_iter().for_each(|k| n.open_account(k));
    n.deposit(&address_of(&account_of(&alice)), 50_000_000);
    let dir = tempfile::tempdir().unwrap();
    let f = Follower::of(&[&n.gateway], dir.path());
    let light = settlements(&events);
    assert!(!light.is_empty() && light.iter().all(|s| s.0 == s.1), "each batch by itself: {light:?}");
    let begun = n.see().seq;

    // As far as a cluster: a settlement asks a dozen times, one after another.
    far.ms.store(400, Ordering::Relaxed);
    let t = Instant::now();
    const PAID: u64 = 240;
    for i in 0..PAID {
        n.l1.deposit(1_000 + i, &wide(&account_of(&bob)), None).unwrap();
    }
    println!("{PAID} entries in L1's queue after {:.1?}", t.elapsed());
    // Two provers are left soon. While L1 takes one settlement they make four such proofs, which is what four batches cost. Nearer, two at a time are as fast, and that is what the sequencer does.
    let takes = &n.status()["together"]["takes_ms"];
    let ms = 400 * (num(&takes["fold"]) + num(&takes["root"])) / num(&takes["settlement"]).max(1);
    far.ms.store(ms.max(400), Ordering::Relaxed);
    println!("a request to L1 takes {ms} ms longer from here on: {takes}");
    let (mut killed, mut left, mut paid_in, mut most, mut why) = (false, None, false, 0, String::new());
    let end = Instant::now() + Duration::from_secs(1_500);
    loop {
        let (s, l1) = (n.status(), n.see());
        let (next, together) = (num(&s["next_seq"]), &s["together"]);
        most = most.max(next - l1.seq);
        let folding = num(&together["proofs"]) > 1 || !together["root"].is_null();
        // While its proof is one of many, somebody pays in, and Alice leaves for Solana.
        if folding && !paid_in {
            n.l1.deposit(7_000_000, &wide(&account_of(&bob)), None).unwrap();
            paid_in = true;
        }
        if folding && left.is_none() {
            let made = n.transfer([1, 0xe2f, 0, 0], &alice, To::Above([0x77; 32]), 9_000_000, None, num(&s["next_slot"]));
            match n.post("/submit", &serde_json::to_value(made).unwrap()) {
                Ok(r) => left = Some(num(&r["seq"])),
                Err(e) => why = e,
            }
        }
        if folding && !killed {
            drop(provers[0].take());
            killed = true;
            println!("a prover is gone after {:.1?}: {together}", t.elapsed());
        }
        if left.is_some() && l1.seq == next && l1.inbox == l1.deposits_total_count {
            break;
        }
        assert!(Instant::now() < end, "batch {} of {next}, {} entries wait; Alice, who leaves: {left:?} {why}: {s}", l1.seq, l1.deposits_total_count - l1.inbox);
        std::thread::sleep(Duration::from_millis(200));
    }
    let took = t.elapsed();
    far.ms.store(0, Ordering::Relaxed);
    let (seq, _) = n.still();
    let all = settlements(&events);
    let heavy: Vec<_> = all.iter().filter(|s| s.0 >= begun).collect();
    println!("{} batches in {} settlements in {took:.1?}, {most} waited at most: {heavy:?}", seq - begun, heavy.len());
    // Each batch settled once.
    assert_eq!(all.windows(2).filter(|w| w[0].1 + 1 != w[1].0).count(), 0, "{all:?}");
    assert!(killed && heavy.iter().any(|s| s.1 > s.0 + 1), "three batches or more by one proof: {heavy:?}");

    // What came in is there, and what left is paid by the settlement that has it.
    let paid: u64 = (0..PAID).map(|i| 1_000 + i).sum();
    assert_eq!(n.shown(&account_of(&bob)).lamports, paid + 7_000_000);
    assert_eq!(n.shown(&account_of(&alice)).lamports, 41_000_000);
    let left = left.unwrap();
    n.paid_out(left, &[([0x77; 32], 9_000_000)], &[0]);
    let of = |s: u64| {
        let b = n.served(2, s);
        Ok((b.header, flows_of(&b.data).unwrap().1))
    };
    assert_eq!(n.l1.settled_with(left, of).unwrap(), None, "nothing is left of it");

    // The explorer has each batch with those that it settled with.
    let (first, last, _) = **heavy.iter().max_by_key(|s| s.1 - s.0).unwrap();
    let v = until("the explorer", || {
        let v = ask("GET", &format!("{}/explore/batch/{}", n.gateway, first + 1), None).ok()?;
        (!v["settled"].is_null()).then_some(v)
    });
    assert_eq!((num(&v["settled"]["first"]), num(&v["settled"]["seq"])), (first, last), "{v}");
    println!("the batches {first} to {last}: {} transactions, {} units, {} lamports of fees, a proof of {} bytes", v["settled"]["transactions"], v["settled"]["units"], v["settled"]["fees"], v["settled"]["proof_bytes"]);

    for a in &addresses {
        let has = until("a prover to be paid", || n.l1.balance(a).ok().filter(|b| *b >= 1_500_000));
        println!("a prover has {has} lamports");
    }

    // Whoever follows from outside has every batch, those between the first and the last of a settlement too.
    let (seq, _) = n.still();
    f.has(seq);
    for path in [&alice, &bob].map(|k| account_at(&account_of(k))) {
        assert_eq!(f.get(&path).unwrap(), n.node_says(&path), "{path}");
    }
    drop(provers);
    for p in ["sequencer", "committee-0", "committee-1", "committee-2", "committee-3", "watchtower", "light-client", "explorer"] {
        n.of.kill(p).unwrap();
    }
    let s = n.see();
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    n.pays("wind-out", &[]);
    let homes = [addr(&user(70)), addr(&user(71))];
    homes.iter().for_each(|k| n.l1.airdrop_rpc(k, RENT).unwrap());
    let was = n.balances(&homes);
    for (k, to) in [&alice, &bob].into_iter().zip(&homes) {
        let (address, to) = (Pubkey::new_from_array(address_of(&account_of(k))).to_string(), Pubkey::new_from_array(*to).to_string());
        n.pays("escape", &["--address", &address, "--to", &to, "--signer-key", &key_file(keys.path(), k), "--from", &f.url]);
    }
    assert_eq!(n.balances(&homes).iter().zip(&was).map(|(a, b)| a - b).collect::<Vec<_>>(), [41_000_000, paid + 7_000_000]);
}
