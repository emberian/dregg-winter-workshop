// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network of processes that runs a Solana program. Two users call the counter by the command that a user has, each with a message that Solana signs for in the
//! vault's queue. The network's prover makes the proof of each run and the last proof, the vault takes it, and each counter is read back under the settled root.
#![cfg(all(feature = "litesvm-backend", feature = "last-proof"))]

use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID as TOKEN;
use panzk_zkvm::solana_squared::Account;
use panzk_zkvm::solana_squared::step::{claims::key_of, wide};
use serde_json::Value;
use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::cli::{KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{L1ExecutionKind, ProgramAccount, ProgramEntry};
use solana_squared_node::l1::{L1Adapter as _, SolanaRpcL1Client};

const COUNTERS: [u8; 32] = [0xc0; 32];
const PATIENCE: Duration = Duration::from_secs(3_600);
/// What a counter has, and what each user has below for fees.
const HAS: u64 = 5_000_000;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap()
}

/// A base port with room for the network above it.
fn ports() -> u16 {
    let first = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port() % 125;
    (0..125)
        .map(|i| 20_000 + ((first + i) % 125) * 96)
        .find(|&b| (0..96).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()))
        .expect("free ports")
}

fn ask(url: &str) -> Result<Value, String> {
    let v: Value = ureq::get(url).timeout(Duration::from_secs(60)).call().map_err(|e| e.to_string())?.into_json().map_err(|e| e.to_string())?;
    Ok(v["ok"].clone())
}

fn until<T>(what: &str, mut f: impl FnMut() -> Option<T>) -> T {
    let begun = Instant::now();
    loop {
        if let Some(x) = f() {
            return x;
        }
        assert!(begun.elapsed() < PATIENCE, "{what}: not after {PATIENCE:?}");
        std::thread::sleep(Duration::from_millis(250));
    }
}

struct Net(Option<LocalnetHandle>);

impl Drop for Net {
    fn drop(&mut self) {
        let Some(net) = self.0.take() else { return };
        if std::thread::panicking() {
            for p in &net.processes {
                let log = std::fs::read_to_string(net.dir.join("logs").join(format!("{}.log", p.name))).unwrap_or_default();
                let lines: Vec<_> = log.lines().collect();
                eprintln!("--- {}\n{}", p.name, lines[lines.len().saturating_sub(30)..].iter().map(|l| l.chars().take(400).collect::<String>()).collect::<Vec<_>>().join("\n"));
            }
        }
        if let Err(e) = net.down() {
            eprintln!("the network did not stop: {e}");
        }
    }
}

/// Whether the prover whose status this is has a job.
fn busy(v: &Value) -> bool {
    match v {
        Value::Object(m) => m.get("job").is_some_and(|j| !j.is_null()) || m.values().any(busy),
        _ => false,
    }
}

/// One who calls the program, and the counter of theirs.
struct User {
    key: Keypair,
    file: PathBuf,
    counter: [u8; 32],
}

/// `solana-squared message call`: count `by` more on the counter `on`.
fn call(net: &LocalnetHandle, gateway: &str, u: &User, on: &[u8; 32], by: u8, more: &[&str]) -> Result<Value, String> {
    let to = Pubkey::new_from_array(*on).to_string();
    let out = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .args(["message", "call", "--network"])
        .arg(net.dir.join("network.toml"))
        .args(["--node", gateway, "--key-file"])
        .arg(&u.file)
        .args(["--program", &Pubkey::new_from_array(COUNTERS).to_string(), "--account", &format!("{to}:w"), "--account", "me:s", "--data", &hex::encode([by])])
        .args(more)
        .output()
        .unwrap();
    if !out.status.success() {
        return Err(String::from_utf8_lossy(&out.stderr).into_owned());
    }
    serde_json::from_slice(&out.stdout).map_err(|e| format!("{e}: {}", String::from_utf8_lossy(&out.stdout)))
}

/// The count of `counter`, whose bytes are the ones that the settled root has the digest of.
fn counted(gateway: &str, u: &User) -> u64 {
    let v = ask(&format!("{gateway}/light/account/{}", hex::encode(&wide(&key_of(&u.counter))[..32]))).unwrap();
    let bytes = hex::decode(v["account_hex"].as_str().unwrap()).unwrap();
    let mut rest = &bytes[..];
    let Some(Account::Svm { lamports, data: digest, .. }) = Account::read(&mut rest) else { panic!("no Solana account: {v}") };
    let data = hex::decode(v["data_hex"].as_str().unwrap()).unwrap();
    let number = v["number"].as_u64().or_else(|| v["number"].as_str()?.parse().ok()).unwrap();
    assert_eq!(digest, wide(&dsig_solana_wire::crossing::marked(number, &COUNTERS, &data)), "the bytes are the ones that the ledger has");
    assert_eq!((lamports, &data[..32]), (HAS, &u.key.pubkey().to_bytes()[..]));
    u64::from_le_bytes(data[32..40].try_into().unwrap())
}

#[test]
#[ignore = "a network of ten processes that makes real last proofs"]
fn two_users_count_and_the_vault_settles_it() {
    let last = root().join("dsig-v2/crates/dsig-lastproof/artifacts");
    let programs_at = root().join("dsig-v2/crates/crossing-counter-sbf/artifacts");
    let circuit = std::fs::read_to_string(last.join("last_proof_span.name")).expect("scripts/emit-all solift/last-proof-custody-span");
    // SAFETY: nothing else runs in this process yet. The network's programs are named by the environment, as an operator names them.
    unsafe { std::env::set_var("SOLANA_SQUARED_LAST_PROOF_SO", last.join("last_proof_span.so")) };

    let dir = tempfile::tempdir().unwrap();
    let users: Vec<User> = [(0x51u8, 0xc1u8), (0x52, 0xc2)]
        .map(|(secret, counter)| {
            let file = dir.path().join(format!("user-{secret:x}.key"));
            solana_squared_node::config::write_secret_0600(&file, &[secret; 32]).unwrap();
            User { key: Keypair::new_from_array([secret; 32]), file, counter: [counter; 32] }
        })
        .into();
    let elf = |at: PathBuf| hex::encode(std::fs::read(at).unwrap());
    let net_dir = dir.path().join("net");
    let mut made = generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        relays: Some(0),
        provers: 2,
        ticket_bits: 0,
        tickets: 0,
        max_seqs: 16,
        base_port: ports(),
        execution: L1ExecutionKind::custody_span_of(circuit.trim()).unwrap(),
        programs: vec![
            ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: elf(programs_at.join("crossing_counter.so")) },
            ProgramEntry { address_hex: hex::encode(TOKEN), elf_hex: elf(root().join("solana-lift/programs/spl_token.so")) },
        ],
        genesis_accounts: users
            .iter()
            .map(|u| ProgramAccount { address_hex: hex::encode(u.counter), owner_hex: hex::encode(COUNTERS), data_hex: hex::encode([&u.key.pubkey().to_bytes()[..], &[0; 8]].concat()) })
            .collect(),
        ..KeygenOptions::new(&net_dir)
    })
    .unwrap();
    let c = made.manifest.custody.as_mut().unwrap();
    c.batch_circuit = hex::decode(circuit.trim()).unwrap().try_into().unwrap();
    made.manifest.save(&made.network).unwrap();

    let net = Net(Some(
        localnet_up(&LocalnetOptions { program: Some(programs_at.join("vault_node.so")), binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()), ..LocalnetOptions::new(&net_dir) }).unwrap(),
    ));
    let handle = net.0.as_ref().unwrap();
    let m = &handle.manifest;
    let gateway = m.light_client_url.trim_end_matches('/').to_string();
    let l1 = SolanaRpcL1Client::from_manifest(m, Some(&handle.dir.join("keys/payer.key")), None).unwrap();
    for u in &users {
        let me = u.key.pubkey().to_bytes();
        l1.airdrop_rpc(&me, 1_000_000_000).unwrap();
        for to in [me, u.counter] {
            l1.deposit(HAS, &wide(&key_of(&to)), None).unwrap();
        }
    }
    until("the deposits below", || (ask(&format!("{gateway}/messages/3")).ok()?["status"] != "waiting").then_some(()));

    let [alice, bob] = &users[..] else { unreachable!() };
    // What does not run is said before it is sent: nothing to count, and another's counter.
    assert!(call(handle, &gateway, alice, &alice.counter, 0, &["--dry-run"]).is_err());
    assert!(call(handle, &gateway, bob, &alice.counter, 1, &["--dry-run"]).is_err());
    let would = call(handle, &gateway, alice, &alice.counter, 5, &["--dry-run"]).unwrap();
    assert!(would["units"].as_u64().unwrap() > 0);

    let begun = Instant::now();
    let sent: Vec<Value> = [(alice, 5), (bob, 9), (alice, 2)].into_iter().map(|(u, by)| call(handle, &gateway, u, &u.counter, by, &[]).unwrap()).collect();
    assert_eq!(sent.iter().map(|v| v["entry"].as_u64().unwrap()).collect::<Vec<_>>(), [4, 5, 6]);
    // Once the calls are in a certified batch, what is left for a prover is the last proof of it or of the one before. The prover that is at that ends, and the other
    // has to do it from the beginning.
    let at_it = until("a prover at a last proof", || {
        let taken = ask(&format!("{gateway}/messages/6")).ok()?;
        assert_ne!(taken["status"], "settled", "the calls were settled before a prover could be stopped");
        let there = taken["status"] == "in a batch";
        handle.processes.iter().filter(|p| p.name.starts_with("prover-")).find(|p| there && ask(&format!("{}/status", p.url.trim_end_matches('/'))).is_ok_and(|v| busy(&v))).map(|p| p.name.clone())
    });
    handle.kill(&at_it).unwrap();
    println!("{at_it} was stopped amid its proof after {:.0} s", begun.elapsed().as_secs_f64());
    until("the calls to settle", || {
        let v = ask(&format!("{gateway}/messages/6")).ok()?;
        assert_eq!(v["frozen"], false);
        (v["status"] == "settled").then_some(())
    });
    println!("three calls of two users settled in {:.0} s", begun.elapsed().as_secs_f64());

    let v = l1.observe_vault().unwrap();
    assert_eq!((v.inbox, v.deposits_total_count, v.frozen), (7, 7, false));
    until("the light client at the settled state", || (counted(&gateway, alice) == 7).then_some(()));
    assert_eq!(counted(&gateway, bob), 9);
    let state = ask(&format!("{gateway}/state")).unwrap();
    println!("the vault's state {} after {} batches; the node's {}", hex::encode(&v.state[..32]), v.seq, state["batches"]);
}
