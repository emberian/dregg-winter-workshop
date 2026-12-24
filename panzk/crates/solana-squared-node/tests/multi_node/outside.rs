// SPDX-License-Identifier: AGPL-3.0-or-later
//! Provers outside the network: processes with a key and the sequencer's address, which may be gone at any moment.

use std::path::Path;
use std::process::{Child, Command, Stdio};

use solana_squared_node::core::execute_prover_job;
use panzk_zkvm::solana_squared::step::step_book;
use solana_squared_node::prove::{LEASE_PATH, Lease, Outside, SUBMIT_PATH, sign_request};
use solana_squared_node::wire::{ProverJob, ProverOutput};

use super::*;

/// `solana-squared prove`, which is killed when this is dropped.
struct Process(Child);

impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn prover(n: &Net, key: &Path) -> Process {
    // The first of the two is not there.
    let args = ["prove", "--sequencer", "http://127.0.0.1:9", "--sequencer", &n.sequencer, "--vault", &n.m().vault_address_hex, "--key-file", &key.to_string_lossy()].map(str::to_owned);
    Process(Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).stdout(Stdio::null()).spawn().unwrap())
}

/// The network's own provers are gone. One outside takes the job and is not heard of again, another sends something else than a proof, a stranger
/// gets nothing; and the batch is settled by a third, when the lease of the first is over. The third is killed, and its key goes on elsewhere.
#[test]
fn provers_outside_come_and_go() {
    let keys = tempfile::tempdir().unwrap();
    let file = |i: u8| keys.path().join(format!("{i}.key"));
    let key = |i: u8| SigningKey::from_bytes(&[0xD0 + i; 32]);
    (0..4).for_each(|i| std::fs::write(file(i), key(i).to_bytes()).unwrap());
    let n = Net::made(
        |o| o.pool = false,
        |made| {
            let c = RoleConfig::load(&made.sequencer).unwrap();
            // Of the fourth nobody knows.
            let prover_keys = (0..3).map(|i| hex::encode(key(i).verifying_key().to_bytes())).collect();
            RoleConfig { prover_keys, ..c }.save(&made.sequencer).unwrap();
        },
    );
    let alice = user(60);
    n.open_account(&alice);
    ["prover-0", "prover-1"].iter().for_each(|p| n.of.kill(p).unwrap());
    let outside = |i: u8| Outside::new(&n.sequencer, n.vault(), &file(i)).unwrap();
    assert!(outside(3).lease(Duration::ZERO).unwrap_err().contains("no prover of this network"));
    // One whose program has another step book gets no job, and is told both.
    let (book, other) = (hex::encode(step_book().book_digest()), "ab".repeat(48));
    for (asks, has) in [(format!("{LEASE_PATH}?wait_ms=0&book={other}"), other.as_str()), (format!("{LEASE_PATH}?wait_ms=0"), "none")] {
        let (status, why) = http("GET", &format!("{}{asks}", n.sequencer), &[("Authorization", &sign_request(&key(0), &n.vault(), "GET", &asks, &[]))], None);
        let why = why.into_string().unwrap();
        assert!(status == 409 && why.contains(&book) && why.contains(has), "{status} {why}");
    }

    let (gone, liar) = (outside(0), outside(1));
    // It waits for a job in one request.
    let waits = std::thread::spawn(move || (gone.lease(Duration::from_secs(20)).unwrap(), gone));
    std::thread::sleep(Duration::from_millis(500));
    n.l1.deposit(9_000_000, &solana_key(&addr(&alice)), None).unwrap();
    let (Lease { job, prover_id, .. }, gone) = waits.join().unwrap();
    let (job, leased) = (job.expect("a job"), Instant::now());
    let ProverJob::OffchainStepBatch { seq, .. } = &job else { panic!("a batch's job") };

    // Another gets nothing meanwhile, and the one that has it gets the same again.
    assert!(liar.lease(Duration::ZERO).unwrap().job.is_none());
    let again = gone.lease(Duration::ZERO).unwrap().job.unwrap();
    assert_eq!(serde_json::to_value(&again).unwrap(), serde_json::to_value(&job).unwrap());

    // Something else than a proof, under a good key; and a good proof under a signature of another body.
    let good = execute_prover_job(&job, n.m().bin_profile(), prover_id, false).unwrap();
    let ProverOutput::OffchainStepBatch { job_id, settled_wire_hex, .. } = &good else { panic!("a batch's proof") };
    let mut bent = settled_wire_hex.clone().into_bytes();
    let at = bent.len() / 2;
    bent[at] = if bent[at] == b'0' { b'1' } else { b'0' };
    let bent = ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id, seq: *seq, settled_wire_hex: String::from_utf8(bent).unwrap() };
    println!("  a bent proof: {}", liar.submit(&bent).unwrap_err());
    let (body, said) = (serde_json::to_vec(&good).unwrap(), sign_request(&key(1), &n.vault(), "POST", SUBMIT_PATH, b"{}"));
    let (status, _) = http("POST", &format!("{}{SUBMIT_PATH}", n.sequencer), &[("Authorization", &said)], Some(&body));
    assert_eq!(status, 401);
    assert_eq!(n.see().seq, *seq, "nothing settled by those");

    // A process that asks all the while has the job when the lease is over.
    let first = prover(&n, &file(2));
    until("the batch on L1", || (n.see().seq > *seq).then_some(()));
    let took = leased.elapsed();
    println!("  settled {:.1} s after a lease of 30 s that nobody used", took.as_secs_f64());
    assert!(took >= Duration::from_secs(29), "before the lease was over: {took:?}");
    drop(first);
    let _second = prover(&n, &file(2));
    n.deposit(&addr(&alice), 1_000_000);
    assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, 10_000_000);
}
