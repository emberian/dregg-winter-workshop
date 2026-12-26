// SPDX-License-Identifier: AGPL-3.0-or-later
//! A ledger inside a network whose vault takes nobody's word, and one inside that: each a process that somebody runs with `solana-squared ledger serve`, used by others with the same program and with keys
//! that only they have. The proof of each goes into the proof of the one above it, and L1 checks one for all of them. When whoever runs one is gone, somebody else goes on with it.

use super::*;
use solana_squared_node::below::PROOF_FEE;
use std::process::{Child, Command, Stdio};

/// A process of somebody's, stopped with the test.
struct Runs(Child, PathBuf);

impl Drop for Runs {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
        if std::thread::panicking() {
            eprintln!("--- {}\n{}", self.1.display(), std::fs::read_to_string(&self.1).unwrap_or_default());
        }
    }
}

struct Hands<'a> {
    n: &'a Net,
    dir: PathBuf,
}

impl Hands<'_> {
    fn key(&self, name: &str, n: u8) -> String {
        let path = self.dir.join(format!("{name}.key"));
        std::fs::write(&path, hex::encode([n; 32])).unwrap();
        path.to_str().unwrap().into()
    }

    /// The account of `key` in the network, opened; or in a ledger, by whoever runs that.
    fn opens(&self, key: &str, at: Option<(&str, &str)>) -> Root {
        let mut args = vec!["open", "--key", key];
        args.extend(at.iter().flat_map(|(l, to)| ["--in", l, "--to", to]));
        key_of(&unhex(&json!(self.run(&args))).try_into().unwrap())
    }

    /// `solana-squared ledger <args>`: what it prints, or why it failed.
    fn says(&self, args: &[&str]) -> Result<String, String> {
        let network = self.n.of.dir.join("network.toml");
        let o = Command::new(env!("CARGO_BIN_EXE_solana-squared")).arg("ledger").args(args).args(["--network", network.to_str().unwrap(), "--node", &self.n.gateway]).output().unwrap();
        let text = |b: &[u8]| String::from_utf8_lossy(b).trim().to_owned();
        if o.status.success() { Ok(text(&o.stdout)) } else { Err(text(&o.stderr)) }
    }

    #[track_caller]
    fn run(&self, args: &[&str]) -> String {
        self.says(args).unwrap_or_else(|e| panic!("ledger {args:?}: {e}"))
    }

    fn serve(&self, name: &str, ledger: &str, key: &str, above: Option<&str>) -> (Runs, String) {
        let at = format!("127.0.0.1:{}", TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port());
        let (network, log, dir) = (self.n.of.dir.join("network.toml"), self.dir.join(format!("{name}.log")), self.dir.join(name));
        let out = std::fs::File::create(&log).unwrap();
        let mut c = Command::new(env!("CARGO_BIN_EXE_solana-squared"));
        c.args(["ledger", "serve", "--network", network.to_str().unwrap(), "--node", &self.n.gateway, "--in", ledger, "--key", key, "--bind-addr", &at, "--every", "1", "--dir", dir.to_str().unwrap()]);
        c.args(above.iter().flat_map(|a| ["--above", a])).stdout(Stdio::from(out.try_clone().unwrap())).stderr(Stdio::from(out));
        let p = Runs(c.spawn().unwrap(), log);
        let url = format!("http://{at}");
        until("whoever runs a ledger to listen", || TcpStream::connect(&at).ok());
        (p, url)
    }

    /// What `key` has in the ledger `path`, as a node of the network tells it.
    fn has(&self, path: &str, key: &Root) -> Option<u64> {
        let v = ask("GET", &format!("{}/ledger/{path}", self.n.gateway), None).ok()?;
        let a = v["accounts"].as_array()?.iter().find(|a| a["address"] == hex_of(key) && !a["key"].is_null())?.clone();
        Some(num(&a["lamports"]))
    }
}

use std::net::TcpListener;

#[test]
fn a_ledger_in_a_ledger_settles_by_its_own_proof() {
    let n = Net::with(|o| {
        o.execution = L1ExecutionKind::in_room("open");
        o.lease_slots = solana_squared_node::cli::own_lease(&o.execution, &o.producers, o.slot_len);
        o.pool = false;
    });
    let h = Hands { n: &n, dir: n.of.dir.join("holders") };
    std::fs::create_dir_all(&h.dir).unwrap();
    let [alice_key, bob_key, one_key, two_key] = [("alice", 70), ("bob", 71), ("one", 72), ("two", 73)].map(|(name, k)| h.key(name, k));
    let events = Events::of(&n.sequencer);
    const SOL: u64 = 1_000_000_000;
    let [alice, bob, one] = [&alice_key, &bob_key, &one_key].map(|k| {
        let at = h.opens(k, None);
        n.deposit(&address_of(&at), SOL);
        at
    });
    let l2 = timed("a ledger is made", || h.run(&["new", "--key", &one_key]));
    let (one_runs, at) = h.serve("one", &l2, &one_key, None);
    println!("  {}", h.run(&["show", "--in", &l2]));

    // Lamports go down from her account in the network to hers in the ledger. She signs what the batch is of; whoever runs it pays for its proof.
    timed("a deposit into it", || h.run(&["deposit", "--in", &l2, "--to", &at, "--key", &alice_key, "--lamports", "400000000"]));
    assert_eq!(n.shown(&alice).lamports, SOL - 400_000_000);
    assert_eq!(n.shown(&one).lamports, SOL - PROOF_FEE);
    // One secret has another account in each ledger.
    let [alice2, bob2] = [&alice_key, &bob_key].map(|k| h.opens(k, Some((&l2, &at))));
    assert_eq!((h.has(&l2, &alice2), alice == alice2), (Some(400_000_000), false));
    // She pays him there: each signs with a key of their own.
    let payment = h.run(&["pay", "--in", &l2, "--key", &alice_key, "--payee", &hex_of(&bob2), "--lamports", "50000000"]);
    let file = h.dir.join("payment.json");
    std::fs::write(&file, &payment).unwrap();
    let accept = |key: &str| h.says(&["accept", "--in", &l2, "--to", &at, "--key", key, "--payment", file.to_str().unwrap()]);
    assert!(accept(&one_key).unwrap_err().contains("somebody else"));
    accept(&bob_key).unwrap();
    until("the payment there", || h.has(&l2, &bob2).filter(|n| *n == 50_000_000));

    // A ledger inside that one, which somebody else runs, who has nothing in the network at all.
    let l3 = timed("a ledger inside it", || {
        let l3 = h.run(&["new", "--in", &l2, "--to", &at, "--key", &two_key]);
        until("its account", || ask("GET", &format!("{}/ledger/{l3}", n.gateway), None).ok());
        l3
    });
    let (two_runs, below) = h.serve("two", &l3, &two_key, Some(&at));
    timed("a deposit into that", || h.run(&["deposit", "--in", &l3, "--to", &below, "--key", &alice_key, "--lamports", "100000000"]));
    let alice3 = h.opens(&alice_key, Some((&l3, &below)));
    assert_eq!((h.has(&l3, &alice3), h.has(&l2, &alice2)), (Some(100_000_000), Some(250_000_000)));

    // From there to Solana, through both ledgers above it.
    let sol = [0x5a; 32];
    n.l1.airdrop_rpc(&sol, RENT).unwrap();
    let had = n.balances(&[sol])[0];
    timed("lamports from two ledgers down to Solana", || {
        h.run(&["withdraw", "--in", &l3, "--to", &below, "--key", &alice_key, "--lamports", "30000000", "--solana", &hex::encode(sol)]);
        until("they left the ledger", || h.has(&l3, &alice3).filter(|n| *n == 70_000_000));
    });
    let (next, _) = n.still();
    let seq = (0..next).rev().find(|s| !flows_of(&n.served(2, *s).data).unwrap().1.is_empty()).unwrap();
    n.paid_out(seq, &[(sol, 30_000_000)], &[had]);

    // Both who ran the ledgers are gone. Bob, who holds an account in the first, runs it from what a node of the network has, and takes his lamports out.
    drop((one_runs, two_runs));
    let (_bob_runs, at) = h.serve("bob", &l2, &bob_key, None);
    let before = n.shown(&bob).lamports;
    timed("a holder goes on with it, and is paid above", || h.run(&["withdraw", "--in", &l2, "--to", &at, "--key", &bob_key, "--lamports", "20000000"]));
    assert_eq!(n.shown(&bob).lamports, before + 20_000_000 - PROOF_FEE);
    assert_eq!(h.has(&l2, &bob2), Some(30_000_000));
    // Nobody takes what is not theirs, whoever runs it.
    assert!(h.says(&["withdraw", "--in", &l2, "--to", &at, "--key", &bob_key, "--lamports", "30000001"]).is_err());

    // What the network holds for the ledger is what is in it, and L1 took no word for any of it.
    let told = ask("GET", &format!("{}/ledger/{l2}", n.gateway), None).unwrap();
    let inside: u64 = told["accounts"].as_array().unwrap().iter().map(|a| num(&a["lamports"])).sum();
    assert_eq!(num(&told["lamports"]), inside);
    assert_eq!((n.status()["settled_by"].as_str(), n.see().frozen), (Some("proof"), false));
    println!("  {} batches of the network, {} of the ledger", n.see().seq, told["batches"]);
    // Every batch settled, whatever ledgers were in it, by one proof of its own or of several.
    let all = super::roots::settlements(&events);
    println!("  settlements, by their first batch and last, and their units: {all:?}");
    assert!(all.windows(2).all(|w| w[0].1 + 1 == w[1].0), "{all:?}");

    // Everybody who runs anything is gone, and the vault is frozen. Alice has 70,000,000 two ledgers down, whose operators nobody replaced: she takes them out with her key and with a copy of what a node told of the first.
    let copy = h.dir.join("l2.json");
    std::fs::write(&copy, ask("GET", &format!("{}/ledger/{l2}", n.gateway), None).unwrap().to_string()).unwrap();
    n.still();
    n.of.stop("sequencer").unwrap();
    (0..4).for_each(|i| n.of.stop(&format!("committee-{i}")).unwrap());
    let s = n.see();
    for _ in 0..2 {
        n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots).unwrap();
    }
    until("the watchtower to wind the vault out", || n.see().frozen.then_some(()));
    let payer = h.dir.join("payer.key");
    let fees = SigningKey::from_bytes(&[74; 32]);
    std::fs::write(&payer, hex::encode([74; 32])).unwrap();
    n.l1.airdrop_rpc(&addr(&fees), SOL).unwrap();
    let network = n.of.dir.join("network.toml");
    let out = |below: &str, at: &Root, key: &str, to: &[u8; 32]| {
        let o = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["escape", "--manifest", network.to_str().unwrap(), "--payer-key", payer.to_str().unwrap(), "--address", &hex_of(at), "--below", below, "--below-state", copy.to_str().unwrap()])
            .args(["--one-time-key", key, "--to", &hex::encode(to)])
            .output()
            .unwrap();
        if o.status.success() { Ok(String::from_utf8_lossy(&o.stdout).trim().to_owned()) } else { Err(String::from_utf8_lossy(&o.stderr).trim().to_owned()) }
    };
    let (hers, held) = ([0xa1; 32], n.see().vault_lamports);
    n.l1.airdrop_rpc(&hers, RENT).unwrap();
    let was = n.balances(&[hers])[0];
    assert!(out(&l3, &alice3, &bob_key, &hers).is_err(), "his key is not hers");
    println!("  {}", timed("out of a dead network, from two ledgers down", || out(&l3, &alice3, &alice_key, &hers).unwrap()));
    assert_eq!(n.balances(&[hers])[0], was + 70_000_000);
    assert!(out(&l3, &alice3, &alice_key, &hers).is_err(), "once");
    // And what she has in the outer one: the same secret.
    out(&l2, &alice2, &alice_key, &hers).unwrap();
    assert_eq!((n.balances(&[hers])[0], n.see().vault_lamports), (was + 320_000_000, held - 320_000_000));
}
