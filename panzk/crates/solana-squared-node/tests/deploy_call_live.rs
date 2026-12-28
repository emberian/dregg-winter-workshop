// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deploy on a running custody span. Two other keys post System Assign and then
//! a call through the vault. Each must settle before the next command starts.
//! Set QUEUED_PROGRAM_WEB to an absolute built dreggference/web directory
//! (VITE_SOLANA2_NODE=node) and PLAYWRIGHT to its Playwright module to pay
//! through the embedded wallets in Chromium instead of the two CLI key files.
#![cfg(feature = "litesvm-backend")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant};

use panzk_zkvm::solana_slot::partial_zk::{SPL_TOKEN_PROGRAM_ID as TOKEN, SYSTEM_PROGRAM_ID as SYSTEM};
use panzk_zkvm::solana_squared::{Account, NATIVE, deployed, evidence, net};
use panzk_zkvm::solana_squared::step::{Root, claims::key_of, settle::Opening, wide};
use serde_json::Value;
use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::book::{Held, address_of};
use solana_squared_node::cli::{KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{KeygenRoom, L1ExecutionKind, NetworkManifest, ProgramEntry, write_secret_0600};
use solana_squared_node::l1::{self, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client, clean::Kind};

#[path = "../../panzk-zkvm/tests/sbpf_evidence_book/maker.rs"]
mod maker;
#[path = "custody_live_batch/settled.rs"]
mod settled;
#[path = "deploy_call_live/browser.rs"]
mod browser;

const BIN: &str = env!("CARGO_BIN_EXE_solana-squared");
const BALANCE: u64 = 5_000_000;
const FEE: u64 = 5_000;
type Address = [u8; 32];

fn show(key: Address) -> String {
    Pubkey::new_from_array(key).to_string()
}

/// A base port with room for the network above it.
fn ports() -> u16 {
    let first = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port() % 125;
    (0..125)
        .map(|i| 20_000 + ((first + i) % 125) * 96)
        .find(|&b| (0..96).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()))
        .expect("free ports")
}

struct Network(LocalnetHandle);

impl Drop for Network {
    fn drop(&mut self) {
        if std::thread::panicking() {
            for p in &self.0.processes {
                let log = fs::read_to_string(self.0.dir.join("logs").join(format!("{}.log", p.name))).unwrap_or_default();
                let tail: Vec<_> = log.lines().rev().take(20).map(|l| l.chars().take(400).collect::<String>()).collect();
                eprintln!("--- {}\n{}", p.name, tail.into_iter().rev().collect::<Vec<_>>().join("\n"));
            }
        }
        if let Err(e) = self.0.down() {
            eprintln!("localnet down: {e}");
        }
    }
}

impl Network {
    fn start(dir: &Path, root: &Path, pin: &str) -> Self {
        // The queue needs a named genesis program. Only SPL Token is present.
        let token = fs::read(root.join("solana-lift/programs/spl_token.so")).unwrap();
        generate_cluster_configs(&KeygenOptions {
            custody: true,
            pool: false,
            relays: Some(0),
            provers: 1,
            ticket_bits: 0,
            tickets: 0,
            max_seqs: 16,
            base_port: ports(),
            execution: KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(pin).unwrap()),
            batch_circuit: Some(hex::decode(pin).unwrap().try_into().unwrap()),
            programs: vec![ProgramEntry { address_hex: hex::encode(TOKEN), elf_hex: hex::encode(token) }],
            ..KeygenOptions::new(dir)
        }).unwrap();
        Self(localnet_up(&LocalnetOptions {
            program: Some(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so")),
            binary: Some(BIN.into()),
            ..LocalnetOptions::new(dir)
        }).unwrap())
    }

    fn command(&self, family: &str, action: &str, args: &[&str]) -> String {
        eprintln!("running {family} {action}");
        let out = Command::new(BIN).args([family, action, "--network"]).arg(self.0.dir.join("network.toml")).args(args).output().unwrap();
        assert!(out.status.success(), "{family} {action}: {}", String::from_utf8_lossy(&out.stderr));
        String::from_utf8(out.stdout).unwrap().trim().to_owned()
    }

    fn view(&self, key: &Root) -> Option<Value> {
        let url = format!("{}/light/account/{}", self.0.manifest.light_client_url.trim_end_matches('/'), hex::encode(address_of(key)));
        let response: Value = ureq::get(&url).timeout(Duration::from_secs(30)).call().ok()?.into_json().ok()?;
        let v = &response["ok"];
        if v.is_null() {
            return None;
        }
        assert_eq!(v["key_hex"], hex::encode(address_of(key)));
        Some(v.clone())
    }

    fn wait<T>(&self, what: &str, mut read: impl FnMut() -> Option<T>) -> T {
        let start = Instant::now();
        let mut next_check = 30;
        loop {
            if let Some(value) = read() {
                return value;
            }
            let seconds = start.elapsed().as_secs();
            if seconds >= next_check {
                assert!(seconds < 3600, "still waiting for {what} after {seconds}s");
                for process in self.0.status().unwrap() {
                    assert!(process.alive, "{} ended waiting for {what}", process.name);
                    if let Some(standing) = process.telemetry.as_ref().and_then(|v| v.pointer("/ok/standing")).filter(|s| !s.is_null()) {
                        eprintln!("{} waiting for {what}: {standing}", process.name);
                        assert_ne!(standing["stuck"], true, "cannot prove {what}: {standing}");
                    }
                }
                eprintln!("waiting for {what} after {seconds}s");
                next_check = seconds + 30;
            }
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    // A span can settle several batches. Match the opening to L1's full root
    // and consumed queue prefix, independently of the light client's height.
    fn settled(&self, l1: &SolanaRpcL1Client, before: &L1VaultSnapshot, inbox: u64, key: &Root, what: &str) -> (L1VaultSnapshot, Value) {
        self.wait(what, || {
            let v = l1.observe_vault().ok()?;
            assert!(!v.frozen && v.allow_forced_public_tx);
            assert_eq!(v.execution, before.execution);
            assert_eq!(v.deposits_total_count, inbox);
            if v.seq <= before.seq || v.inbox != inbox {
                return None;
            }
            let view = self.view(key)?;
            let (account, path) = record(&view);
            if wide(&path.root(key, &account)?).as_slice() != v.state {
                return None;
            }
            assert_ne!(before.state, v.state);
            eprintln!("{what} settled at {} inbox {} root {}", v.seq, inbox, hex::encode(&v.state));
            Some((v, view))
        })
    }
}

fn record(view: &Value) -> (Account, Opening) {
    let bytes = |k: &str| hex::decode(view[k].as_str().unwrap()).unwrap();
    let raw = bytes("account_hex");
    let mut input = raw.as_slice();
    let account = Account::read(&mut input).filter(|_| input.is_empty()).unwrap();
    (account, Opening::from_bytes(&bytes("opening_hex")).unwrap())
}

fn opened(network: &Network, key: &Root, vault: &L1VaultSnapshot) -> Account {
    let (account, path) = record(&network.view(key).unwrap());
    assert_eq!(wide(&path.root(key, &account).unwrap()).as_slice(), vault.state);
    account
}

enum Wallet {
    Cli(PathBuf),
    Browser(browser::Page),
}

struct User {
    wallet: Wallet,
    key: Address,
}

impl User {
    fn new(dir: &Path, seed: u8, web: Option<&Path>, m: &NetworkManifest, at: Address) -> Self {
        if let Some(web) = web {
            let (page, key) = browser::Page::open(web, m, at);
            return Self { wallet: Wallet::Browser(page), key };
        }
        let key = Keypair::new_from_array([seed; 32]).pubkey().to_bytes();
        let file = dir.join(format!("{seed}.key"));
        write_secret_0600(&file, &[seed; 32]).unwrap();
        Self { wallet: Wallet::Cli(file), key }
    }

    fn cli(payer: Address, file: &Path, network: &Network, amount: u64, ix: &evidence::Instruction) -> Value {
        let mut accounts = Vec::new();
        for &(key, signer, writable) in &ix.accounts {
            let flags = match (signer, writable) {
                (true, true) => "ws",
                (true, false) => "s",
                (false, true) => "w",
                (false, false) => unreachable!(),
            };
            let who = if key == payer { "me".to_owned() } else { show(key) };
            accounts.push(format!("{who}:{flags}"));
        }
        let (program, data, lamports) = (show(ix.program), hex::encode(&ix.data), amount.to_string());
        let mut args = vec!["--key-file", file.to_str().unwrap(), "--program", &program, "--data", &data, "--lamports", &lamports];
        args.extend(accounts.iter().flat_map(|a| ["--account", a.as_str()]));
        serde_json::from_str(&network.command("message", "call", &args)).unwrap()
    }

    // Check the actual vault record before its account can be closed.
    fn post(&mut self, network: &Network, l1: &SolanaRpcL1Client, before: &L1VaultSnapshot, amount: u64, ix: evidence::Instruction) -> Address {
        let sent = match &mut self.wallet {
            Wallet::Cli(file) => Self::cli(self.key, file, network, amount, &ix),
            Wallet::Browser(page) => page.post(before.inbox, amount, ix.accounts[0].0),
        };
        assert_eq!(sent["entry"], before.inbox);
        assert!(sent["units"].as_u64().unwrap() > 0);
        let r = l1.inbox_record(before.inbox).unwrap();
        assert_eq!((r.kind, r.mint, r.amount, r.recipient, r.refund), (Kind::Public, SYSTEM, amount, self.key, self.key));
        assert_eq!(sent["message_hex"], hex::encode(&r.payload));
        if matches!(self.wallet, Wallet::Browser(_)) {
            browser::check_transaction(l1, &sent, &r);
        }
        let program = show(ix.program);
        // Reconstruct the entire legacy message with only its random nonce
        // taken from the queue (last eight bytes of the recent blockhash).
        let keys = evidence::message_accounts(&r.payload).unwrap();
        let end = 4 + 32 * (keys.len() + 1);
        let nonce = u64::from_le_bytes(r.payload[end - 8..end].try_into().unwrap());
        let chain = network.0.manifest.programs_chain().unwrap();
        assert_eq!(r.payload, evidence::message(&chain, nonce, &self.key, &[ix]));
        eprintln!("entry {} from {} to {program}, {amount} lamports, {} units", r.seq, show(self.key), sent["units"]);
        l1::clean::ConsumedInboxRecord::from_record(&r).verify_link(&before.inbox_chain).unwrap()
    }
}

#[test]
#[ignore = "local custody span with real prover and last proofs"]
fn deployed_program_takes_an_account_and_writes_it() {
    let web = std::env::var_os("QUEUED_PROGRAM_WEB").map(PathBuf::from);
    if let Some(path) = &web {
        assert!(path.is_absolute() && path.join("dist/index.html").is_file());
        assert!(path.join("scripts/queued-program-live.mjs").is_file());
        eprintln!("Using Chromium with {}", path.display());
    }
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap();
    let last = root.join("dsig-v2/crates/dsig-lastproof/artifacts");
    let circuit = fs::read_to_string(last.join("last_proof_span.name")).unwrap();
    let pin = circuit.trim();
    // SAFETY: this target runs just this test. Set the local verifier before spawning the network.
    unsafe { std::env::set_var("SOLANA_SQUARED_LAST_PROOF_SO", last.join("last_proof_span.so")) };

    let dir = tempfile::tempdir().unwrap();
    eprintln!("starting local custody span {pin}");
    let network = Network::start(&dir.path().join("net"), &root, pin);
    let m = &network.0.manifest;
    assert!(l1::is_local(&m.l1_rpc_url));
    assert_eq!(m.profile, "everyday80");
    assert_eq!(m.execution, L1ExecutionKind::custody_span_of(pin).unwrap());
    let custody = m.custody.as_ref().unwrap();
    assert_eq!(hex::encode(custody.batch_circuit), pin);
    assert!(custody.allow_forced_public_tx);
    assert!(custody.batch_verifiers.is_empty());
    assert_eq!(custody.forced_fee, 0);
    assert_eq!(m.programs.len(), 1);
    assert_eq!(m.programs[0].address_hex, hex::encode(TOKEN));
    let chain = m.step_chain().unwrap();
    assert_eq!(chain.solana, Some(m.programs_chain().unwrap().digest()));
    let l1 = SolanaRpcL1Client::from_manifest(m, Some(&network.0.dir.join("keys/payer.key")), None).unwrap();
    let initial = l1.observe_vault().unwrap();
    l1::is_opened_for(&l1::execution_name(m).unwrap(), &initial).unwrap();
    assert!(initial.allow_forced_public_tx && !initial.frozen);
    assert_eq!((initial.inbox, initial.deposits_total_count), (0, 0));

    let elf = maker::elf();
    let file = dir.path().join("maker.so");
    fs::write(&file, &elf).unwrap();
    let so = file.to_str().unwrap();
    let name = deployed::check(&elf).unwrap().name;
    let home = deployed::home(&name, 0);
    let at = address_of(&home);
    let program = show(at);
    assert!(!m.programs_chain().unwrap().is_deployed_here(&at));
    let genesis = m.genesis_ledger().unwrap();
    assert_ne!(at, TOKEN);
    assert_ne!(elf, m.programs[0].elf().unwrap());
    assert!(genesis.get(&home).is_none());

    // The deployer uses a separate one-time-key account. Wait until the
    // light client sees its creation before sending money to that address.
    let secret = dir.path().join("deployer.key");
    let secret = secret.to_str().unwrap();
    let reserved = network.command("solana-program", "reserve", &["--secret", secret]);
    let deployer = key_of(&reserved.parse::<Pubkey>().unwrap().to_bytes());
    assert_ne!(deployer, home);
    network.wait("deployer account", || network.view(&deployer));
    let price = deployed::price(elf.len());
    let paid = 2 * price;
    l1.deposit(paid, &wide(&deployer), None).unwrap();
    let (funded, funds) = network.settled(&l1, &initial, 1, &deployer, "funding");
    assert_eq!(net(&record(&funds).0.holds(), NATIVE) as u64, paid);

    let said = network.command("solana-program", "deploy", &["--key-file", secret, "--pay", &price.to_string(), so]);
    assert_eq!(said.lines().last(), Some(program.as_str()));
    let (installed, _) = network.settled(&l1, &funded, 1, &home, "deployment");
    assert_eq!(net(&opened(&network, &deployer, &installed).holds(), NATIVE) as u64, paid - price);
    let verify = |v: &L1VaultSnapshot| {
        let info: Value = serde_json::from_str(&network.command("solana-program", "verify", &[&program, so])).unwrap();
        assert_eq!(info["address"], program);
        assert_eq!(info["name_hex"], hex::encode(address_of(&name)));
        assert_eq!(info["vault"], show(m.vault_address().unwrap()));
        assert_eq!(info["ledger_root_hex"], hex::encode(&v.state));
        assert_eq!(info["settlements"], v.seq.to_string());
    };
    verify(&installed);

    let open = |seed| {
        let user = User::new(dir.path(), seed, web.as_deref(), m, at);
        let key = key_of(&user.key);
        assert_ne!(key, deployer);
        assert!(genesis.get(&key).is_none());
        l1.airdrop_rpc(&user.key, 1_000_000_000).unwrap();
        user
    };

    // Entry 1 funds a fresh System wallet. Only its own key signs Assign.
    let mut new = open(0x62);
    let key = key_of(&new.key);
    let assign = evidence::Instruction { program: SYSTEM, accounts: vec![(new.key, true, true)], data: [&1u32.to_le_bytes()[..], &at].concat() };
    let link = new.post(&network, &l1, &installed, BALANCE + FEE, assign);
    let (assigned, empty) = network.settled(&l1, &installed, 2, &key, "System Assign");
    assert_eq!(assigned.inbox_chain, link);
    let held = |data| Some((BALANCE, Held { owner: at, data, mark: Held::BORN }));
    assert_eq!(settled::program_account(&empty, &key, &assigned.state), held(vec![]));
    if let Wallet::Browser(page) = new.wallet {
        page.read(&key, &assigned, &empty);
    }

    // Entry 2 has a different payer. The assigned account is writable and
    // does not sign. The program grows it from zero to sixteen bytes.
    let mut payer = open(0x61);
    assert_ne!(new.key, payer.key);
    let make = evidence::Instruction { program: at, accounts: vec![(new.key, false, true), (payer.key, true, false)], data: vec![9] };
    let link = payer.post(&network, &l1, &assigned, BALANCE, make);
    let (written, result) = network.settled(&l1, &assigned, 3, &key, "maker");
    assert_eq!(written.inbox_chain, link);
    let mut expected = vec![0; 16];
    expected[0] = 9;
    assert_eq!(settled::program_account(&result, &key, &written.state), held(expected));
    assert!(settled::program_account(&empty, &key, &written.state).is_none());
    assert_eq!(opened(&network, &key_of(&payer.key), &written), Account::Svm {
        lamports: BALANCE - FEE, token: None, data: wide(&dsig_solana_wire::ledger_run::EMPTY_DATA),
    });
    if let Wallet::Browser(page) = payer.wallet {
        page.read(&key, &written, &result);
    }
    verify(&written);
    let end = NetworkManifest::load(network.0.dir.join("network.toml")).unwrap();
    assert_eq!(end.step_chain().unwrap().digest(), chain.digest());
    assert_eq!(end, *m);
    l1::is_opened_for(&l1::execution_name(&end).unwrap(), &written).unwrap();
}
