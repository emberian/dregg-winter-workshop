// SPDX-License-Identifier: AGPL-3.0-or-later
//! People outside the network: provers, processes with a key and an address, which may be gone at any moment; and somebody who has the public address, a machine and some SOL, and nobody's leave.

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
            let m = NetworkManifest::load(&made.network).unwrap();
            NetworkManifest { any_prover: false, ..m }.save(&made.network).unwrap();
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

    // A batch is proved twice, for the committee and for L1. Another gets no more than the other of the two, which it leaves lying as well; and the one that has this one gets the same again.
    if let Some(other) = liar.lease(Duration::ZERO).unwrap().job {
        assert!(matches!(&other, ProverJob::L1TransparentSpan { first_seq, last_seq, .. } if [first_seq, last_seq] == [seq; 2]), "one job given to two");
    }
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

/// The faucet and the front of a network, as its operator starts them for strangers.
fn opened(n: &Net, dir: &Path) -> ([Process; 2], String) {
    let start = |args: &[&str]| Process(Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).stdout(Stdio::null()).spawn().unwrap());
    let port = free_ports();
    let (faucet, front) = (format!("127.0.0.1:{port}"), format!("127.0.0.1:{}", port + 1));
    let at = |name: &str| dir.join(name).to_string_lossy().into_owned();
    let (web, config, paid) = (dir.join("web"), at("front.toml"), at("paid.txt"));
    std::fs::create_dir(&web).unwrap();
    std::fs::write(web.join("index.html"), "<!doctype html>").unwrap();
    let says = format!("bind_addr = {front:?}\nweb_root = {web:?}\nnode = {:?}\nfaucet = \"http://{faucet}\"\nsequencer = {:?}\n", n.gateway, n.sequencer);
    std::fs::write(&config, says).unwrap();
    let (network, key) = (n.of.dir.join("network.toml"), n.of.dir.join("keys/faucet.key"));
    let all = [
        start(&["faucet", "--network", &network.to_string_lossy(), "--key-file", &key.to_string_lossy(), "--ledger", &paid, "--bind-addr", &faucet]),
        start(&["front", "--config", &config]),
    ];
    let url = format!("http://{front}/node");
    until("the front and the faucet behind it", || ureq::get(&format!("{url}/faucet")).call().ok().map(drop));
    (all, url)
}

/// Somebody has the network's public address, a machine and some SOL, and the operator knows nothing of them: no key of theirs is in any file of the network. The network's own provers are gone, and
/// this one's proofs settle its batches. And they put up a stake, which is refused twice over to whoever asks for a second bond.
#[test]
fn a_stranger_proves_and_stakes_by_the_front_alone() {
    let n = Net::with(|o| o.pool = false);
    let mine = tempfile::tempdir().unwrap();
    let (_run, url) = opened(&n, mine.path());
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).output().unwrap();
        (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
    };
    ["prover-0", "prover-1"].iter().for_each(|p| n.of.kill(p).unwrap());
    let file = |name: &str| mine.path().join(name).to_string_lossy().into_owned();
    let _prover = Process(Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(["prove", "--sequencer", &url, "--key-file", &file("prover.key")]).stdout(Stdio::null()).spawn().unwrap());
    let alice = user(60);
    n.open_account(&alice);
    n.deposit(&addr(&alice), 9_000_000);
    assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, 9_000_000);
    // Nobody is let in without a signature, and by no other path.
    for (method, path) in [("GET", LEASE_PATH), ("POST", SUBMIT_PATH)] {
        assert_eq!(http(method, &format!("{url}{path}"), &[], Some(b"{}")).0, 401, "{path}");
    }
    assert_eq!(http("POST", &format!("{url}/peer"), &[], Some(b"{}")).0, 404);

    let me = Keypair::new();
    std::fs::write(file("staker.json"), serde_json::to_string(&me.to_bytes().to_vec()).unwrap()).unwrap();
    let (ok, said) = run(&["stake", "--manifest", &url, "--staker-key", &file("staker.json")]);
    assert!(!ok && said.contains("has no SOL"), "{said}");
    let (ok, said) = run(&["stake", "--manifest", &format!("{url}/nowhere"), "--staker-key", &file("staker.json")]);
    assert!(!ok && said.contains("shows no manifest"), "{said}");
    n.l1.rpc.call("requestAirdrop", json!([me.pubkey().to_string(), 1_000_000_000])).unwrap();
    // The operator fills the faucet, which pays the fee of what it gives.
    let faucet = Pubkey::new_from_array(hex::decode(&n.m().faucet_pubkey_hex).unwrap().try_into().unwrap());
    n.l1.rpc.call("requestAirdrop", json!([faucet.to_string(), 100_000_000])).unwrap();
    let (vault, bond) = (n.see(), n.see().min_bond);
    let stake = |more: &[&str]| run(&[&["stake", "--manifest", &url, "--staker-key", &file("staker.json")], more].concat());
    let (ok, said) = stake(&[]);
    assert!(ok && said.contains(&format!("has {bond} at stake")), "{said}");
    assert!(said.find("days at 0.4 s a slot") < said.find("at stake") && said.contains("days at"), "whoever stakes is told first how long it takes to leave: {said}");
    assert_eq!((n.see().staked, n.see().bonded), (vault.staked + bond, vault.bonded), "it is in the table, and no part of the operator's");
    let again = ask("POST", &format!("{url}/faucet/stake"), Some(&json!({ "to": hex::encode(me.pubkey().to_bytes()) }))).unwrap_err();
    assert!(again.contains("has given this address its bond"), "{again}");
    let (ok, said) = stake(&["--amount", "1"]);
    assert!(!ok, "there is nothing left to add: {said}");
    let (ok, said) = run(&["unstake", "--manifest", &url, "--staker-key", &file("staker.json")]);
    assert!(ok && said.contains("on its way out"), "{said}");
    assert_eq!(n.see().staked, vault.staked);
    // The network goes on, by the stranger's proofs.
    n.deposit(&addr(&alice), 1_000_000);
    assert_eq!(n.shown(&key_of(&addr(&alice))).lamports, 10_000_000);
}
