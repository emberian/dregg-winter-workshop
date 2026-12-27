// SPDX-License-Identifier: AGPL-3.0-or-later
//! Somebody outside follows a network by its front and Solana, is lied to, goes on after a restart, serves others in the network's place, and what it kept takes everybody's
//! lamports out when all of the operator's machines are gone.

use std::process::{Child, Command, Stdio};

use solana_squared_node::config::write_secret_0600;

use super::*;

// --- A front that is not to be believed ---

/// What the front does with the batch of a number.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Lie {
    /// Another header, by one digit.
    Header,
    /// The data has a digit changed.
    Data,
    /// It is another batch, with that one's own signatures.
    Another,
    /// It says that there is none.
    None,
}

/// A front that passes questions on, but for a batch about which it lies.
pub(super) struct Front {
    pub(super) url: String,
    about: Arc<Mutex<Option<(u64, Lie)>>>,
}

impl Front {
    pub(super) fn of(gateway: &str) -> Front {
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let f = Front { url: format!("http://{}", listener.local_addr().unwrap()), about: Arc::default() };
        let (gateway, about) = (gateway.to_string(), f.about.clone());
        std::thread::spawn(move || {
            for s in listener.incoming().flatten() {
                let (gateway, about) = (gateway.clone(), *about.lock().unwrap());
                std::thread::spawn(move || drop(Self::answer(s, &gateway, about)));
            }
        });
        f
    }

    fn answer(mut s: TcpStream, gateway: &str, about: Option<(u64, Lie)>) -> std::io::Result<()> {
        let mut got = Vec::new();
        let mut some = [0; 1 << 12];
        while !got.windows(4).any(|w| w == b"\r\n\r\n") {
            match s.read(&mut some)? {
                0 => return Ok(()),
                n => got.extend_from_slice(&some[..n]),
            }
        }
        let path = String::from_utf8_lossy(&got).split(' ').nth(1).unwrap_or("/").to_string();
        let lie = about.filter(|a| path == format!("/light/batch/{}", a.0));
        let asked = if let Some((n, Lie::Another)) = lie { format!("/light/batch/{}", n - 1) } else { path };
        let (status, mut v) = match ureq::get(&format!("{gateway}{asked}")).call() {
            Ok(r) | Err(ureq::Error::Status(_, r)) => (r.status(), serde_json::from_reader::<_, Value>(r.into_reader()).unwrap()),
            Err(_) => return Ok(()),
        };
        let mut status = status;
        match lie {
            Some((_, l @ (Lie::Data | Lie::Header))) => {
                let of = if l == Lie::Data { "data_hex" } else { "header_hex" };
                let data = v["ok"][of].as_str().unwrap();
                let (at, was) = (data.len() / 2, data.as_bytes()[data.len() / 2]);
                v["ok"][of] = json!(format!("{}{}{}", &data[..at], if was == b'0' { '1' } else { '0' }, &data[at + 1..]));
            }
            Some((_, Lie::None)) => (status, v) = (400, json!({ "error": "no such batch here" })),
            _ => {}
        }
        let body = v.to_string();
        write!(s, "HTTP/1.1 {status} X\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len())
    }

    pub(super) fn lies(&self, about: Option<(u64, Lie)>) {
        *self.about.lock().unwrap() = about;
    }
}

// --- A follower ---

/// `solana-squared follow`, which is killed when this is dropped. What it keeps stays in its directory.
pub(super) struct Follower {
    process: Child,
    pub(super) url: String,
    log: PathBuf,
}

impl Drop for Follower {
    fn drop(&mut self) {
        let _ = self.process.kill();
        let _ = self.process.wait();
        if std::thread::panicking() {
            eprintln!("--- a follower\n{}", self.said());
        }
    }
}

impl Follower {
    /// It has the manifest from the first of `urls`, the first time.
    pub(super) fn of(urls: &[&str], dir: &Path) -> Follower {
        let at = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().to_string();
        std::fs::create_dir_all(dir).unwrap();
        let log = dir.join("log");
        let file = std::fs::OpenOptions::new().create(true).append(true).open(&log).unwrap();
        let mut c = Command::new(env!("CARGO_BIN_EXE_solana-squared"));
        c.args(["follow", "--dir", &dir.to_string_lossy(), "--bind-addr", &at]);
        urls.iter().for_each(|u| drop(c.args(["--url", u])));
        let process = c.stdout(file.try_clone().unwrap()).stderr(Stdio::from(file)).spawn().unwrap();
        let f = Follower { process, url: format!("http://{at}"), log };
        until("the follower to answer", || ureq::get(&format!("{}/health", f.url)).call().is_ok().then_some(()));
        f
    }

    fn said(&self) -> String {
        std::fs::read_to_string(&self.log).unwrap_or_default()
    }

    pub(super) fn get(&self, path: &str) -> Result<Value, String> {
        ask("GET", &format!("{}{path}", self.url), None)
    }

    /// Wait until it has the `n` batches that Solana has settled.
    #[track_caller]
    pub(super) fn has(&self, n: u64) {
        until("the follower to have what Solana settled", || {
            let s = self.get("/status").unwrap();
            (s["l1_seq"] == n && s["agreed_seq"] == n && s["behind"].is_null()).then_some(())
        });
        self.get("/ready").unwrap();
    }

    #[track_caller]
    fn behind_with(&self, what: &str) {
        let why = until("the follower to say what is wrong", || self.get("/ready").err().filter(|e| e.contains(what)));
        println!("  not ready: {why}");
    }
}

pub(super) fn account_at(k: &Root) -> String {
    format!("/light/account/{}", hex_of(k))
}

pub(super) fn key_file(dir: &Path, k: &SigningKey) -> String {
    let path = dir.join(format!("{}.key", hex::encode(&addr(k)[..4])));
    write_secret_0600(&path, &k.to_bytes()).unwrap();
    path.to_string_lossy().into_owned()
}

/// A follower that has a front's address and nothing else. The front changes the data of a batch, gives another in its place, and says that there is none: the follower takes none of it and
/// says which batch and what is wrong. An honest server beside it, and it has everything. It is killed and goes on from its disk. Another follows it alone. Then every machine of the operator is
/// gone: the vault is frozen by a stranger, and an account that its holder kept in a file, one that a follower shows and one of L1's own leave by them.
#[test]
fn what_a_follower_kept_takes_everybody_out() {
    let n = Net::with(|o| (o.pool, o.first_epoch, o.max_seqs, o.ticket_bits) = (false, Some(3), 4, 0));
    let front = Front::of(&n.gateway);
    let dir = tempfile::tempdir().unwrap();
    let at = |name: &str| dir.path().join(name);
    let (alice, bob, carol) = (user(60), user(61), addr(&user(67)));
    n.open_account(&alice);
    n.open_account(&bob);
    let [a, b] = [&alice, &bob].map(account_of);
    n.deposit(&address_of(&a), 5_000_000);
    n.deposit(&address_of(&b), 3_000_000);
    n.deposit(&carol, 2_000_000);

    // Each lie in turn is about the next batch that the follower lacks.
    front.lies(Some((1, Lie::Data)));
    let f = Follower::of(&[&front.url], &at("one"));
    f.behind_with("what it gave for batch 1 is not the network's");
    assert_eq!(f.get("/status").unwrap()["certified_seq"], 0);
    front.lies(Some((2, Lie::Another)));
    f.behind_with("what it gave for batch 2 is not the network's");
    front.lies(Some((4, Lie::None)));
    f.behind_with("it does not give batch 4, which Solana has settled");
    assert_eq!(f.get("/status").unwrap()["certified_seq"], 3);
    assert!(f.get(&account_at(&key_of(&carol))).unwrap().is_null(), "the batch that made it is not here");
    drop(f);

    // The same directory, and one more server.
    let f = Follower::of(&[&front.url, &n.gateway], &at("one"));
    let (next, _) = n.still();
    f.has(next);
    // What it answers is what the network's own light client answers.
    for path in [&a, &b, &key_of(&carol)].map(account_at) {
        assert_eq!(f.get(&path).unwrap(), n.node_says(&path), "{path}");
    }
    for (path, name) in [("/manifest", "vault_address_hex"), ("/manifest", "genesis_ledger_hex"), ("/network", "anchor"), ("/network", "chain")] {
        assert_eq!(f.get(path).unwrap()[name], n.node_says(path)[name], "{path}");
    }
    for seq in 0..next {
        let (mine, theirs) = (f.get(&format!("/light/batch/{seq}")).unwrap(), n.node_says(&format!("/light/batch/{seq}")));
        mine.as_object().unwrap().iter().for_each(|(k, v)| assert_eq!(*v, theirs[k], "{k} of batch {seq}"));
    }
    let v = &f.get("/status").unwrap()["vault"];
    assert_eq!((&v["solvent"], &v["owed_lamports"]), (&json!(true), &json!("10000000")));

    // Alice keeps her account now, and Bob did before the last payment.
    let kept = |who: &Root, from: &str, name: &str| {
        let address = Pubkey::new_from_array(address_of(who)).to_string();
        let (ok, said) = n.tool(&["account", "--manifest", &at("one").join("network.toml").to_string_lossy(), "--address", &address, "--from", from]);
        assert!(ok, "{said}");
        std::fs::write(at(name), said).unwrap();
        at(name).to_string_lossy().into_owned()
    };
    let old = kept(&b, &f.url, "bob.json");
    n.deposit(&address_of(&b), 1_000_000);
    let (next, _) = n.still();
    f.has(next);
    let new = kept(&a, &f.url, "alice.json");

    // Everybody of the operator's is gone, for good.
    for p in ["sequencer", "committee-0", "committee-1", "committee-2", "committee-3", "prover-0", "prover-1", "watchtower", "light-client", "explorer"] {
        n.of.kill(p).unwrap();
    }
    drop(f);
    let f = Follower::of(&[&n.gateway], &at("one"));
    f.has(next);
    // Another has only this one to ask, for the manifest too.
    let g = Follower::of(&[&f.url], &at("two"));
    g.has(next);
    assert_eq!(g.get(&account_at(&b)).unwrap(), f.get(&account_at(&b)).unwrap());
    drop(f);

    let s = n.see();
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    let homes = [addr(&user(70)), addr(&user(71)), carol];
    homes.iter().for_each(|k| n.l1.airdrop_rpc(k, RENT).unwrap());
    let was = n.balances(&homes);
    let manifest = at("two").join("network.toml").to_string_lossy().into_owned();
    let call = |command: &str, more: &[&str]| n.tool(&[&[command, "--manifest", &manifest, "--payer-key", &n.file("keys/payer.key")], more].concat());
    let good = |(ok, said): (bool, String)| assert!(ok, "{said}");
    good(call("wind-out", &[]));
    until("the follower to see the end", || (g.get("/status").unwrap()["vault"]["frozen"] == true).then_some(()));
    let leave = |who: &Root, to: &[u8; 32], k: &SigningKey, by: [&str; 2]| {
        let (address, to, key) = (Pubkey::new_from_array(address_of(who)).to_string(), Pubkey::new_from_array(*to).to_string(), key_file(dir.path(), k));
        call("escape", &["--address", &address, "--to", &to, "--signer-key", &key, by[0], by[1]])
    };
    // Bob's file is older than the last state, and it says so.
    let (ok, said) = leave(&b, &homes[1], &bob, ["--kept", &old]);
    assert!(!ok && said.contains("--from"), "{said}");
    good(leave(&b, &homes[1], &bob, ["--from", &g.url]));
    // A Solana address of the ledger has its own key sign.
    good(call("escape", &["--address", &Pubkey::new_from_array(carol).to_string(), "--signer-key", &key_file(dir.path(), &user(67)), "--from", &g.url]));
    drop(g);
    // Nobody at all is asked but Solana.
    good(leave(&a, &homes[0], &alice, ["--kept", &new]));
    let now = n.balances(&homes);
    assert_eq!(now.iter().zip(&was).map(|(a, b)| a - b).collect::<Vec<_>>(), [5_000_000, 4_000_000, 2_000_000]);
    let end = n.see();
    assert_eq!(end.vault_lamports, end.rent_exempt_minimum, "nothing of anybody's is left");
}

/// The public kind of network: L1 checks a proof of each batch. The committee hands over after two batches. Then the sequencer is gone for good, with a batch that is certified and not
/// settled. A prover, which has what `bootstrap` gives it and no more, proves that batch and settles it. Nobody makes another, so the vault ends there, and its user leaves with it,
/// on what somebody outside kept, when the rest of the network is gone too.
#[test]
fn a_network_of_proofs_ends_well_without_its_sequencer() {
    let mut wire = None;
    let keys = tempfile::tempdir().unwrap();
    let purse = user(90);
    let n = Net::made(
        |o| {
            o.execution = L1ExecutionKind::in_room("open");
            (o.pool, o.first_epoch, o.max_seqs, o.ticket_bits) = (false, Some(2), 64, 0);
        },
        |made| {
            wire = Some(faults::Wire::before_the_sequencer(made));
            // A key that nobody has paid.
            let c = RoleConfig::load(&made.provers[0]).unwrap();
            RoleConfig { payer_key_file: Some(key_file(keys.path(), &purse).into()), ..c }.save(&made.provers[0]).unwrap();
        },
    );
    let wire = wire.unwrap();
    let has = n.l1.needs_to_settle(&n.m().execution).unwrap();
    n.l1.airdrop_rpc(&addr(&purse), has).unwrap();
    n.of.kill("prover-1").unwrap();
    let alice = user(60);
    let a = account_of(&alice);
    n.open_account(&alice);
    n.deposit(&address_of(&a), 5_000_000);
    until("the hand-over", || (n.see().roster.to_handoff().unwrap().epoch == 1).then_some(()));
    n.deposit(&address_of(&a), 1_000_000);
    let (seq, _) = n.still();
    assert_eq!(n.l1.balance(&addr(&purse)).unwrap(), has, "the sequencer settles while it is there");
    let dir = tempfile::tempdir().unwrap();
    let f = Follower::of(&[&n.gateway], dir.path());
    f.has(seq);

    wire.change(|p| p.dead = true);
    n.l1.deposit(700_000, &wide(&a), None).unwrap();
    until("the batch to be certified", || (n.node_says("/status")["certified_seq"] == seq).then_some(()));
    n.of.kill("sequencer").unwrap();
    assert_eq!(n.see().seq, seq);
    // It is the prover's turn when Solana has waited for half of the lease.
    n.l1.warp_slots_rpc(n.see().lease_slots / 2 + 10).unwrap();
    let t = Instant::now();
    until("the prover to settle it", || (n.see().seq == seq + 1).then_some(()));
    println!("a prover settled batch {seq} in {:.1?}, with {has} lamports and {} left", t.elapsed(), n.l1.balance(&addr(&purse)).unwrap());
    f.has(seq + 1);
    assert_eq!(num(&f.get(&account_at(&a)).unwrap()["lamports"]), 6_700_000);

    for p in ["committee-0", "committee-1", "committee-2", "committee-3", "prover-0", "watchtower", "light-client", "explorer"] {
        n.of.kill(p).unwrap();
    }
    let s = n.see();
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    n.pays("wind-out", &[]);
    let home = addr(&user(70));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let was = n.l1.balance(&home).unwrap();
    let (address, to) = (Pubkey::new_from_array(address_of(&a)).to_string(), Pubkey::new_from_array(home).to_string());
    n.pays("escape", &["--address", &address, "--to", &to, "--signer-key", &key_file(keys.path(), &alice), "--from", &f.url]);
    assert_eq!(n.l1.balance(&home).unwrap() - was, 6_700_000);
    let end = n.see();
    assert_eq!(end.vault_lamports, end.rent_exempt_minimum, "nothing of anybody's is left");
}

/// A network whose L1 checks a proof of each batch has an owner's private note in it. Every machine of the operator's is gone for good, and the vault is frozen. The owner has their recovery code, a stranger's
/// follower and somebody's lamports for fees: the note is paid to the address they name, once, and a second try finds nothing. Another wallet's code finds nothing at all, and a follower that is told
/// another history does not take it.
#[test]
fn a_private_note_leaves_a_dead_network_by_its_recovery_code() {
    use sha2::{Digest as _, Sha512};
    // The recovery code of the seed 1, 2, …, 32, and the same wallet's keys of notes (`wallet-wasm/src/keys.rs`).
    let code = "010203-040506-070809-0a0b0c-0d0e0f-101112-131415-161718-191a1b-1c1d1e-1f20bd-90f9f0";
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8 + 1);
    let secret = |label: &str| -> [u8; 32] { Sha512::new().chain_update(b"solana2-wallet/v1/").chain_update(label).chain_update(seed).finalize()[..32].try_into().unwrap() };
    let sk = secret("drgpool5-spend");
    let owner = Notes { sk, wallet: Wallet::from_seed(&secret("drgpool5-view"), &pool5_pk_prf(&sk)) };

    let n = Net::up(L1ExecutionKind::in_room("open"));
    let dir = tempfile::tempdir().unwrap();
    let f = Follower::of(&[&n.gateway], &dir.path().join("follower"));
    let alice = user(60);
    n.open_account(&alice);
    n.deposit(&address_of(&account_of(&alice)), 20_000_000);
    one_network::pays_into_notes(&n, &alice, &owner);
    let (next, _) = n.still();
    f.has(next);
    until("the follower to have the notes' history", || (f.get("/status").unwrap()["notes_seq"] == next).then_some(()));
    let (mine, theirs) = (f.get("/light/notes").unwrap(), n.node_says("/light/notes"));
    assert_eq!((&mine["leaves"], &mine["anchors"], &mine["spent"], &mine["records"]), (&theirs["leaves"], &theirs["anchors"], &theirs["spent"], &theirs["records"]));

    for p in ["sequencer", "committee-0", "committee-1", "committee-2", "committee-3", "prover-0", "prover-1", "watchtower", "light-client", "explorer"] {
        n.of.kill(p).unwrap();
    }
    let s = n.see();
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots + 1).unwrap();
    let home = addr(&user(70));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let had = n.l1.balance(&home).unwrap();
    let file = |name: &str, what: &str| {
        write_secret_0600(&dir.path().join(name), &[0; 32]).unwrap();
        std::fs::write(dir.path().join(name), what).unwrap();
        dir.path().join(name).to_string_lossy().into_owned()
    };
    let manifest = dir.path().join("follower/network.toml").to_string_lossy().into_owned();
    let to = Pubkey::new_from_array(home).to_string();
    let leaves = |code: &str| {
        let args = ["escape", "--manifest", &manifest, "--payer-key", &n.file("keys/payer.key"), "--notes", "--recovery-code", code, "--to", &to, "--from", &f.url];
        n.tool(&args)
    };
    let mine = file("code", code);
    let (ok, said) = leaves(&mine);
    assert!(!ok && said.contains("not frozen"), "{said}");
    n.pays("wind-out", &[]);
    until("the follower to see the end", || (f.get("/status").unwrap()["vault"]["frozen"] == true).then_some(()));
    // The code of 32 zeros.
    let zeros = {
        use sha2::Sha256;
        let check = Sha256::new().chain_update(b"solana2-backup/v1").chain_update([0; 32]).finalize();
        format!("{}{}", "00".repeat(32), hex::encode(&check[..4]))
    };
    let (ok, said) = leaves(&file("another", &zeros));
    assert!(!ok && said.contains("no unspent note"), "{said}");
    let t = Instant::now();
    let (ok, said) = leaves(&mine);
    println!("{said}  in {:.1?}", t.elapsed());
    assert!(ok, "{said}");
    assert_eq!(n.l1.balance(&home).unwrap() - had, 9_000_000);
    let (ok, said) = leaves(&mine);
    assert!(!ok && said.contains("left the vault already"), "{said}");
    assert_eq!(n.l1.balance(&home).unwrap() - had, 9_000_000, "once");
}

impl Net {
    /// What the network's light client answers.
    #[track_caller]
    pub(super) fn node_says(&self, path: &str) -> Value {
        ask("GET", &format!("{}{path}", self.gateway), None).unwrap()
    }
}
