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
        Self::spawn(urls, dir, &[])
    }

    /// A second-machine follower whose manifest is pinned by its SHA-256 digest and whose disk is bounded.
    pub(super) fn pinned(urls: &[&str], dir: &Path, manifest: &Path, sha256: &str, max_disk: &str) -> Follower {
        let m = manifest.to_string_lossy().into_owned();
        Self::spawn(urls, dir, &["--manifest", &m, "--manifest-sha256", sha256, "--max-disk", max_disk])
    }

    fn spawn(urls: &[&str], dir: &Path, extra: &[&str]) -> Follower {
        let at = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().to_string();
        std::fs::create_dir_all(dir).unwrap();
        let log = dir.join("log");
        let file = std::fs::OpenOptions::new().create(true).append(true).open(&log).unwrap();
        let mut c = Command::new(env!("CARGO_BIN_EXE_solana-squared"));
        c.args(["follow", "--dir", &dir.to_string_lossy(), "--bind-addr", &at]);
        c.args(extra);
        for u in urls {
            c.args(["--url", u]);
        }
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

/// Full second-keeper disaster rehearsal on a five-producer proof network (`[30, 25, 20, 15, 10]`, `pool = true`):
///
/// 1. A separate second-machine directory holds ONLY the pinned stranger manifest (`--manifest-sha256`), bounded disk (`--max-disk`),
///    and ZERO key files, watched by `solana-squared watch --only-nodes --behind-s ... --tell ...`.
/// 2. The follower survives a crash (`SIGKILL`) and restart from its disk while the watch fires a `--tell` alert when behind/down
///    and clears it (`whole again`) on recovery.
/// 3. Under active deposit traffic, EVERY process of the network's machine is `SIGKILL`ed at once and its ENTIRE disk directory is
///    deleted (leaving only the external Solana L1 server).
/// 4. Using ONLY the second machine's pinned manifest, a stranger fee payer freezes the vault (`wind-out`), reclaims any unsettled
///    in-flight deposits (`reclaim`), and ALL accounts (recovery-code wallet account, one-time-key account, Ed25519 accounts, bare
///    Solana address) plus private notes (`DRGPOOL5`) leave through the second machine ALONE.
/// 5. A stale follower whose state does not match Solana's frozen vault triggers the live watch's frozen-state `--tell` alert.
#[test]
fn second_keeper_rehearsal_all_accounts_notes_and_ed25519_leave_after_disk_loss() {
    use sha2::{Digest as _, Sha256, Sha512};
    use std::sync::atomic::AtomicBool;

    struct WatchProc {
        process: Child,
        log: PathBuf,
    }
    impl Drop for WatchProc {
        fn drop(&mut self) {
            let _ = self.process.kill();
            let _ = self.process.wait();
            if std::thread::panicking() {
                eprintln!("--- follower watch\n{}", std::fs::read_to_string(&self.log).unwrap_or_default());
            }
        }
    }
    let spawn_watch = |manifest: &Path, sha: &str, url: &str, behind_s: u64, dir: &Path, name: &str| -> (WatchProc, PathBuf) {
        std::fs::create_dir_all(dir).unwrap();
        let alerts = dir.join(format!("{name}.alerts"));
        let told = dir.join(format!("{name}.told.json"));
        let log = dir.join(format!("{name}.log"));
        let out = std::fs::File::create(&log).unwrap();
        let tell = format!("cat >> '{}'", alerts.display());
        let process = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args([
                "watch",
                "--manifest", &manifest.to_string_lossy(),
                "--manifest-sha256", sha,
                "--only-nodes",
                "--node", &format!("follower-0={url}"),
                "--behind-s", &behind_s.to_string(),
                "--every-ms", "200",
                "--go-on",
                "--tell", &tell,
                "--told", &told.to_string_lossy(),
            ])
            .stdout(out.try_clone().unwrap())
            .stderr(Stdio::from(out))
            .spawn()
            .unwrap();
        (WatchProc { process, log }, alerts)
    };

    let write_hex_key = |dir: &Path, name: &str, bytes: &[u8; 32]| -> String {
        let path = dir.join(format!("{name}.key"));
        write_secret_0600(&path, &[0; 32]).unwrap();
        std::fs::write(&path, hex::encode(bytes)).unwrap();
        path.to_string_lossy().into_owned()
    };

    let run_cli = |args: &[&str]| -> (bool, String) {
        let o = Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(args).output().unwrap();
        (o.status.success(), format!("{}{}", String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr)))
    };

    let n = Net::with(|o| {
        o.two_gear = true;
        o.producers = vec![30, 25, 20, 15, 10];
        o.slot_len = 1;
        o.seats = 16;
        o.provers = 1;
        o.max_seqs = 32;
        o.ticket_bits = 0;
        o.tickets = 0;
        o.relays = Some(0);
        o.execution = L1ExecutionKind::in_room("open");
        o.lease_slots = solana_squared_node::cli::own_lease(&o.execution, &o.producers, o.slot_len);
        o.pool = true;
    });
    let prod_count = n.of.processes.iter().filter(|p| p.name == "sequencer" || p.name.starts_with("producer-")).count();
    assert_eq!(prod_count, 5, "expected 5 producers");

    // Second machine: strictly public manifest pinned by SHA-256, ZERO keys anywhere inside.
    let second_machine = tempfile::Builder::new().prefix("ssq-second-machine-").tempdir().unwrap();
    let pinned_manifest = second_machine.path().join("network.toml");
    n.m().for_strangers().save(&pinned_manifest).unwrap();
    let manifest_bytes = std::fs::read(&pinned_manifest).unwrap();
    let manifest_sha = hex::encode(Sha256::digest(&manifest_bytes));
    let follower_dir = second_machine.path().join("data");
    let watch_dir = second_machine.path().join("watch");

    // Separate stranger directory (visitors + stranger fee payer, completely independent of hbox and second machine).
    let stranger = tempfile::Builder::new().prefix("ssq-stranger-").tempdir().unwrap();
    let stranger_payer = user(95);
    n.l1.airdrop_rpc(&addr(&stranger_payer), 5_000_000_000).unwrap();
    let stranger_payer_file = key_file(stranger.path(), &stranger_payer);
    let stranger_l1 = SolanaRpcL1Client::from_manifest(&n.m().for_strangers(), Some(Path::new(&stranger_payer_file)), None).unwrap();

    // Start pinned follower with disk limit + live watch.
    let f = Follower::pinned(&[&n.gateway], &follower_dir, &pinned_manifest, &manifest_sha, "512M");
    let follower_url = f.url.clone();
    let (live_watch, live_alerts) = spawn_watch(&pinned_manifest, &manifest_sha, &follower_url, 3, &watch_dir, "keeper");
    until("follower watch to begin", || std::fs::read_to_string(&live_watch.log).ok().filter(|s| s.contains("watching")));

    // 1. Web-wallet recovery-code account (one-time key derived from recovery code, as wallet-wasm does).
    let code = "010203-040506-070809-0a0b0c-0d0e0f-101112-131415-161718-191a1b-1c1d1e-1f20bd-90f9f0";
    let seed: [u8; 32] = std::array::from_fn(|i| i as u8 + 1);
    let derive = |label: &str| -> [u8; 32] {
        Sha512::new().chain_update(b"solana2-wallet/v1/").chain_update(label).chain_update(seed).finalize()[..32].try_into().unwrap()
    };
    let vault_addr = n.m().vault_address().unwrap();
    let wallet_ot_seed = step::seed_in("one-time", &vault_addr, &derive("one-time"));
    let wallet_ot_vk = Keys::new(wallet_ot_seed).vk();
    let wallet_ot_acct = home_of(&wallet_ot_vk, None, &COMMITMENT, 0);
    n.act(|_| MempoolAction::CreateAccount { vk: wallet_ot_vk, commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
    n.deposit(&address_of(&wallet_ot_acct), 15_000_000);
    let code_file = stranger.path().join("recovery.code");
    write_secret_0600(&code_file, &[0; 32]).unwrap();
    std::fs::write(&code_file, code).unwrap();

    // 2. Standalone one-time-key account (`solana-squared ledger open --key ...`).
    let ot_key = write_hex_key(stranger.path(), "ot", &[71; 32]);
    let (ok, out) = run_cli(&["ledger", "open", "--network", &pinned_manifest.to_string_lossy(), "--node", &n.gateway, "--key", &ot_key]);
    assert!(ok, "ledger open failed: {out}");
    let ot_acct = key_of(&hex::decode(out.trim()).unwrap().try_into().unwrap());
    n.deposit(&address_of(&ot_acct), 25_000_000);

    // 3. Keyed Ed25519 account (`VkDesc::Signer`).
    let ed_signer = user(61);
    n.open_account(&ed_signer);
    let ed_acct = account_of(&ed_signer);
    n.deposit(&address_of(&ed_acct), 18_000_000);
    let ed_key_file = write_hex_key(stranger.path(), "ed", &ed_signer.to_bytes());

    // 4. Bare Solana address deposit.
    let bare_signer = user(68);
    let bare_addr = addr(&bare_signer);
    n.deposit(&bare_addr, 7_000_000);
    let bare_key_file = key_file(stranger.path(), &bare_signer);

    // 5. Funder Ed25519 account + Private note (`DRGPOOL5`, 9,000,000 lamports, 5,000 fee).
    let sk = derive("drgpool5-spend");
    let note_owner = Notes { sk, wallet: Wallet::from_seed(&derive("drgpool5-view"), &pool5_pk_prf(&sk)) };
    let funder = user(62);
    n.open_account(&funder);
    let funder_acct = account_of(&funder);
    n.deposit(&address_of(&funder_acct), 20_000_000);
    let funder_key_file = write_hex_key(stranger.path(), "funder", &funder.to_bytes());
    one_network::pays_into_notes(&n, &funder, &note_owner);

    let (seq0, _) = n.still();
    f.has(seq0);
    until("follower to have notes history before crash", || (f.get("/status").unwrap()["notes_ready"] == true).then_some(()));

    // Exercise follower crash & restart + live watch `--tell` alert and recovery!
    let bind_addr = follower_url.strip_prefix("http://").unwrap().to_string();
    drop(f);
    // Advance Solana while follower is dead so watch alerts via `--tell`.
    n.deposit(&address_of(&ed_acct), 2_000_000);
    let (seq1, _) = n.still();
    let alert_text = until("watch to tell when follower is down", || {
        std::fs::read_to_string(&live_alerts).ok().filter(|t| t.contains("is in trouble"))
    });
    assert!(alert_text.contains("follower-0"), "alert must name follower-0: {alert_text}");

    // Restart follower on the EXACT same bind address and directory with pinned manifest!
    let f = {
        let log = follower_dir.join("log");
        let file = std::fs::OpenOptions::new().create(true).append(true).open(&log).unwrap();
        let process = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args([
                "follow",
                "--dir", &follower_dir.to_string_lossy(),
                "--bind-addr", &bind_addr,
                "--manifest", &pinned_manifest.to_string_lossy(),
                "--manifest-sha256", &manifest_sha,
                "--max-disk", "512M",
                "--url", &n.gateway,
            ])
            .stdout(file.try_clone().unwrap())
            .stderr(Stdio::from(file))
            .spawn()
            .unwrap();
        let restarted = Follower { process, url: follower_url.clone(), log };
        until("restarted follower to answer", || ureq::get(&format!("{}/health", restarted.url)).call().is_ok().then_some(()));
        restarted
    };
    f.has(seq1);
    let recovered = until("watch to tell whole again after follower restart", || {
        std::fs::read_to_string(&live_alerts).ok().filter(|t| t.contains("whole again"))
    });
    assert!(recovered.contains("whole again"), "{recovered}");

    // Start active background traffic (continuous deposits into ed_acct) so the kill happens UNDER LIVE TRAFFIC!
    let traffic_stop = Arc::new(AtomicBool::new(false));
    let traffic_sent = Arc::new(std::sync::atomic::AtomicU64::new(0));
    let traffic_handle = {
        let stop = traffic_stop.clone();
        let sent = traffic_sent.clone();
        let manifest_for_traffic = n.m().for_strangers();
        let payer_for_traffic = stranger_payer_file.clone();
        let ed_wide = wide(&ed_acct);
        std::thread::spawn(move || {
            let l1 = SolanaRpcL1Client::from_manifest(&manifest_for_traffic, Some(Path::new(&payer_for_traffic)), None).unwrap();
            while !stop.load(Ordering::Relaxed) {
                if l1.deposit(100_000, &ed_wide, None).is_ok() {
                    sent.fetch_add(1, Ordering::Relaxed);
                }
                std::thread::sleep(Duration::from_millis(200));
            }
        })
    };

    // Wait for active traffic to drive at least 2 more batches through settlement and the second machine.
    until("traffic to settle >= 2 more batches and reach second machine", || {
        let s = f.get("/status").ok()?;
        (s["agreed_seq"].as_u64()? >= seq1 + 2 && s["notes_ready"] == true && traffic_sent.load(Ordering::Relaxed) >= 3).then_some(())
    });

    // === CATASTROPHIC LOSS UNDER TRAFFIC: kill EVERY network process AT ONCE and WIPE THE ENTIRE DISK ===
    let net_dir = n.of.dir.clone();
    let pids_dir = net_dir.join("pids");
    let mut kill_args = vec!["-s".to_string(), "KILL".to_string(), "--".to_string()];
    let mut killed_names = vec![];
    let mut killed_pids = vec![];
    for p in &n.of.processes {
        if p.name == "l1-server" || p.name == "l1" {
            continue;
        }
        n.of.is("down", &p.name);
        killed_names.push(p.name.clone());
        let pf = pids_dir.join(format!("{}.pid", p.name));
        if let Ok(raw) = std::fs::read_to_string(&pf)
            && let Ok(pid) = raw.trim().parse::<i32>()
            && pid > 0
        {
            killed_pids.push(pid);
            kill_args.push(format!("-{pid}"));
            kill_args.push(pid.to_string());
        }
    }
    assert!(!killed_pids.is_empty(), "expected network process PIDs to kill");
    let _ = Command::new("kill").args(&kill_args).status();
    // Wipe EVERY file and directory of the network's machine (leaving only pids/l1-server.pid for test L1 cleanup).
    for entry in std::fs::read_dir(&net_dir).unwrap().flatten() {
        let p = entry.path();
        if entry.file_name() == "pids" {
            for pe in std::fs::read_dir(&p).unwrap().flatten() {
                if pe.file_name() != "l1-server.pid" {
                    let _ = std::fs::remove_file(pe.path());
                }
            }
        } else if p.is_dir() {
            std::fs::remove_dir_all(&p).unwrap();
        } else {
            std::fs::remove_file(&p).unwrap();
        }
    }
    assert!(!net_dir.join("network.toml").exists() && !net_dir.join("keys").exists() && !net_dir.join("logs").exists(), "network machine disk must be gone");

    // Stop the background traffic thread now that the network's machine is gone.
    traffic_stop.store(true, Ordering::Relaxed);
    traffic_handle.join().unwrap();
    let total_traffic_deposits = traffic_sent.load(Ordering::Relaxed);
    println!("  killed {} processes at once and wiped network disk after {total_traffic_deposits} live traffic deposits", killed_names.len());

    // Confirm every killed socket is closed and nothing from the old machine answers.
    until("old gateway to stop answering", || {
        ureq::get(&format!("{}/health", n.gateway)).timeout(Duration::from_secs(1)).call().is_err().then_some(())
    });

    // Freeze Solana past lease + wind slots using ONLY the second machine's pinned manifest + stranger payer key.
    let s_pre = stranger_l1.observe_vault().unwrap();
    for _ in 0..2 {
        stranger_l1.warp_slots_rpc(s_pre.lease_slots + s_pre.wind_slots + 1).unwrap();
    }
    let pinned_s = pinned_manifest.to_string_lossy().into_owned();
    let (ok, out) = run_cli(&["wind-out", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file]);
    assert!(ok, "wind-out failed: {out}");

    // Reclaim any in-flight traffic deposits that landed on L1 after the last settled batch.
    let s_frozen = stranger_l1.observe_vault().unwrap();
    assert!(s_frozen.frozen, "vault must be frozen");
    if !s_frozen.pending_deposits.is_empty() {
        let pending_n = s_frozen.pending_deposits.len();
        let (ok, out) = run_cli(&["reclaim", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file]);
        assert!(ok, "reclaim of {pending_n} pending traffic deposits failed: {out}");
        println!("  reclaimed {pending_n} unsettled in-flight deposits");
    }

    let held = stranger_l1.observe_vault().unwrap().vault_lamports;

    // Wait for the second machine to observe the frozen vault, roll back any unsettled certified batch, and be /ready (200)!
    let want_state_hex = hex::encode(&s_frozen.state);
    until("second machine to match Solana's frozen state and be /ready", || {
        let st = f.get("/status").ok()?;
        let ok = st["vault"]["frozen"] == true
            && st["agreed_seq"] == s_frozen.seq
            && st["state_hex"].as_str() == Some(want_state_hex.as_str())
            && st["notes_ready"] == true
            && st["behind"].is_null()
            && f.get("/ready").is_ok();
        ok.then_some(())
    });

    // Measure exact disk footprint of the second machine for monthly capacity math.
    let final_status = f.get("/status").unwrap();
    let disk_used = final_status["disk_used_bytes"].as_u64().unwrap();
    let batches_kept = s_frozen.seq;
    let bytes_per_batch = if batches_kept > 0 { disk_used / batches_kept } else { disk_used };
    println!(
        "  second-machine footprint: seq={batches_kept} disk_used_bytes={disk_used} (~{bytes_per_batch} B/batch), limit={:?}",
        final_status["disk_limit_bytes"]
    );

    // Ensure the live watch did NOT fire a frozen-state mismatch alarm for our healthy second machine.
    std::thread::sleep(Duration::from_millis(800));
    let alerts_after_freeze = std::fs::read_to_string(&live_alerts).unwrap_or_default();
    assert!(!alerts_after_freeze.contains("frozen state"), "healthy second machine must not trigger frozen-state alert: {alerts_after_freeze}");
    drop(live_watch);

    // Verify ZERO key files exist anywhere in second_machine!
    fn assert_no_keys(dir: &Path) {
        for e in std::fs::read_dir(dir).unwrap().flatten() {
            let p = e.path();
            if p.is_dir() {
                assert_no_keys(&p);
            } else {
                let name = e.file_name().to_string_lossy().into_owned();
                assert!(!name.ends_with(".key") && name != "funder.json", "second machine must hold no key: {}", p.display());
            }
        }
    }
    assert_no_keys(second_machine.path());

    // Helper: fresh Solana destination funded with rent-exempt minimum.
    let fresh_dest = |tag: u8| -> ([u8; 32], String, u64) {
        let a = addr(&user(tag));
        stranger_l1.airdrop_rpc(&a, RENT).unwrap();
        let before = stranger_l1.balance(&a).unwrap();
        (a, Pubkey::new_from_array(a).to_string(), before)
    };
    let settled_lamports = |acct: &Root| -> u64 { num(&f.get(&account_at(acct)).unwrap()["lamports"]) };

    // Escape ALL accounts and private notes through the SECOND MACHINE ALONE!
    // (A) Web-wallet recovery-code account (--recovery-code)
    let want_wallet_ot = settled_lamports(&wallet_ot_acct);
    assert_eq!(want_wallet_ot, 15_000_000);
    let (to_a, to_a_s, pre_a) = fresh_dest(80);
    let addr_a = Pubkey::new_from_array(address_of(&wallet_ot_acct)).to_string();
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_a, "--to", &to_a_s, "--recovery-code", code_file.to_str().unwrap(), "--from", &f.url,
    ]);
    assert!(ok, "recovery-code account escape failed: {out}");
    assert_eq!(stranger_l1.balance(&to_a).unwrap() - pre_a, want_wallet_ot);
    let (ok2, _) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_a, "--to", &to_a_s, "--recovery-code", code_file.to_str().unwrap(), "--from", &f.url,
    ]);
    assert!(!ok2, "recovery-code account second try must fail");

    // (B) Standalone one-time-key account (--one-time-key)
    let want_ot = settled_lamports(&ot_acct);
    assert_eq!(want_ot, 25_000_000);
    let (to_b, to_b_s, pre_b) = fresh_dest(81);
    let addr_b = Pubkey::new_from_array(address_of(&ot_acct)).to_string();
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_b, "--to", &to_b_s, "--one-time-key", &ot_key, "--from", &f.url,
    ]);
    assert!(ok, "one-time-key account escape failed: {out}");
    assert_eq!(stranger_l1.balance(&to_b).unwrap() - pre_b, want_ot);

    // (C) Keyed Ed25519 account (received base deposit + post-restart deposit + live traffic deposits!)
    let want_ed = settled_lamports(&ed_acct);
    assert!(want_ed > 20_000_000, "Ed25519 account should include initial + crash + traffic deposits, got {want_ed}");
    let (to_c, to_c_s, pre_c) = fresh_dest(82);
    let addr_c = Pubkey::new_from_array(address_of(&ed_acct)).to_string();
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_c, "--to", &to_c_s, "--signer-key", &ed_key_file, "--from", &f.url,
    ]);
    assert!(ok, "Ed25519 account escape failed: {out}");
    assert_eq!(stranger_l1.balance(&to_c).unwrap() - pre_c, want_ed);
    let (ok2, _) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_c, "--to", &to_c_s, "--signer-key", &ed_key_file, "--from", &f.url,
    ]);
    assert!(!ok2, "Ed25519 account second try must fail");

    // (D) Funder Ed25519 account (remaining balance after paying into notes)
    let want_funder = settled_lamports(&funder_acct);
    assert_eq!(want_funder, 10_995_000);
    let (to_d, to_d_s, pre_d) = fresh_dest(83);
    let addr_d = Pubkey::new_from_array(address_of(&funder_acct)).to_string();
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_d, "--to", &to_d_s, "--signer-key", &funder_key_file, "--from", &f.url,
    ]);
    assert!(ok, "funder Ed25519 account escape failed: {out}");
    assert_eq!(stranger_l1.balance(&to_d).unwrap() - pre_d, want_funder);

    // (E) Bare Solana address deposit (--signer-key, no --to)
    let want_bare = settled_lamports(&key_of(&bare_addr));
    assert_eq!(want_bare, 7_000_000);
    stranger_l1.airdrop_rpc(&bare_addr, RENT).unwrap();
    let pre_bare = stranger_l1.balance(&bare_addr).unwrap();
    let addr_e = Pubkey::new_from_array(bare_addr).to_string();
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--address", &addr_e, "--signer-key", &bare_key_file, "--from", &f.url,
    ]);
    assert!(ok, "bare Solana address escape failed: {out}");
    assert_eq!(stranger_l1.balance(&bare_addr).unwrap() - pre_bare, want_bare);

    // (F) Private note (`DRGPOOL5`, 9,000,000 lamports) via --notes --recovery-code
    let (to_f, to_f_s, pre_f) = fresh_dest(84);
    let (ok, out) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--notes", "--recovery-code", code_file.to_str().unwrap(), "--to", &to_f_s, "--from", &f.url,
    ]);
    assert!(ok, "private note escape failed: {out}");
    assert_eq!(stranger_l1.balance(&to_f).unwrap() - pre_f, 9_000_000);
    let (ok2, _) = run_cli(&[
        "escape", "--manifest", &pinned_s, "--payer-key", &stranger_payer_file,
        "--notes", "--recovery-code", code_file.to_str().unwrap(), "--to", &to_f_s, "--from", &f.url,
    ]);
    assert!(!ok2, "private note second try must fail");

    // The vault paid what these accounts and the note had, and nothing else. The rest is the network's own: its genesis balances and the fees.
    let left = want_wallet_ot + want_ot + want_ed + want_funder + want_bare + 9_000_000;
    assert_eq!(held - stranger_l1.observe_vault().unwrap().vault_lamports, left, "what left the frozen vault");
    println!("  all 5 accounts + private note escaped: {left} lamports (ed={want_ed})");

    // Negative check: a stale follower missing the frozen state MUST trigger the watch's frozen-state `--tell` alert!
    let stale_dir = second_machine.path().join("stale-follower");
    let stale = Follower::pinned(&["http://127.0.0.1:1"], &stale_dir, &pinned_manifest, &manifest_sha, "64M");
    let (_stale_watch, stale_alerts) = spawn_watch(&pinned_manifest, &manifest_sha, &stale.url, 1, &watch_dir, "stale");
    let mismatch = until("watch to alert on frozen-state mismatch", || {
        std::fs::read_to_string(&stale_alerts).ok().filter(|t| t.contains("frozen state") || t.contains("Solana froze"))
    });
    assert!(mismatch.contains("follower-0"), "frozen-state alert must name follower-0: {mismatch}");
    println!("  stale-follower frozen-state alert verified:\n{mismatch}");
}

impl Net {
    /// What the network's light client answers.
    #[track_caller]
    pub(super) fn node_says(&self, path: &str) -> Value {
        ask("GET", &format!("{}{path}", self.gateway), None).unwrap()
    }
}
