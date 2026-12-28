// SPDX-License-Identifier: AGPL-3.0-or-later
//! A stranger deploys a Solana program on a network that runs, by the command that anybody has, and another person tries to call it. Nobody of the network is asked, nothing of it is set for this, and Solana
//! takes the batch of the deployment by its proof.

use std::process::Command;

use ed25519_dalek::SigningKey;
use panzk_zkvm::sbpf_zk_exec::cpi::derive_address;
use panzk_zkvm::solana_squared::deployed;
use solana_squared_node::config::write_secret_0600;
use solana_squared_node::holder::Holder;

use super::*;

const SOL: u64 = 1_000_000_000;

/// `solana-squared solana-program <args>`: what it says, or why not.
fn command(args: &[&str]) -> Result<String, String> {
    let r = Command::new(env!("CARGO_BIN_EXE_solana-squared")).arg("solana-program").args(args).output().unwrap();
    let text = |b: &[u8]| String::from_utf8_lossy(b).trim().to_string();
    if r.status.success() { Ok(text(&r.stdout)) } else { Err(text(&r.stderr)) }
}

fn key_file(dir: &Path, seed: u8) -> String {
    let path = dir.join(format!("{seed}.key"));
    write_secret_0600(&path, &[seed; 32]).unwrap();
    path.to_string_lossy().into_owned()
}

/// The first 32 bytes of an account's key, by which Solana has it.
fn above(k: &Root) -> [u8; 32] {
    wide(k)[..32].try_into().unwrap()
}

/// A running network, as whoever uses it sees it.
struct Live {
    net: LiveGuard,
    l1: SolanaRpcL1Client,
    gateway: String,
    sequencer: String,
    bearer: String,
}

impl Live {
    fn up(dir: &Path) -> Self {
        let built = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates");
        let circuit = fs::read_to_string(built.join("dsig-lastproof/artifacts/last_proof.name")).expect("emit solift/last-proof-custody first").trim().to_string();
        let net = dir.join("net");
        let made = generate_cluster_configs(&KeygenOptions {
            custody: true,
            batch_circuit: Some(hex::decode(&circuit).unwrap().try_into().unwrap()),
            pool: false,
            explorer: false,
            relays: Some(0),
            committee_size: 4,
            fault_bound: 1,
            provers: 1,
            ticket_bits: 0,
            tickets: 0,
            max_seqs: 32,
            base_port: free_ports(),
            execution: L1ExecutionKind::in_room(format!("custody:{circuit}")),
            ..KeygenOptions::new(&net)
        })
        .unwrap();
        for path in made.committee.iter().chain([&made.sequencer, &made.watchtower, &made.light_client]) {
            let c = RoleConfig::load(path).unwrap();
            RoleConfig { poll_interval_ms: 50, threads: Some(2), ..c }.save(path).unwrap();
        }
        let up = localnet_up(&LocalnetOptions {
            program: Some(built.join("crossing-counter-sbf/artifacts/vault_node.so")),
            binary: Some(PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"))),
            ..LocalnetOptions::new(&net)
        })
        .unwrap();
        let url = |s: &str| s.trim_end_matches('/').to_string();
        Live {
            l1: SolanaRpcL1Client::from_manifest(&up.manifest, Some(&up.dir.join("keys/payer.key")), None).unwrap(),
            gateway: url(&up.manifest.light_client_url),
            sequencer: url(&up.manifest.sequencer_url),
            bearer: format!("Bearer {}", RoleConfig::load(up.dir.join("sequencer.toml")).unwrap().auth_token.unwrap()),
            net: LiveGuard { net: Some(up) },
        }
    }

    fn handle(&self) -> &LocalnetHandle {
        self.net.net.as_ref().unwrap()
    }

    fn get(&self, path: &str) -> Value {
        ask("GET", &format!("{}{path}", self.gateway), None).unwrap_or_else(|e| panic!("{path}: {e}"))
    }

    /// Wait until Solana has settled all that there is, and give how many batches.
    fn still(&self) -> u64 {
        until("the network to settle what it has", || {
            if let Some(dead) = self.handle().status().ok()?.iter().find(|p| !p.alive) {
                panic!("{} has ended", dead.name);
            }
            let next = num(&ask("GET", &format!("{}/status", self.sequencer), None).ok()?["next_seq"]);
            let v = self.l1.observe_vault().ok()?;
            let state = ask("GET", &format!("{}/state", self.gateway), None).ok()?;
            (num(&state["batches"]) == next && unhex(&state["commitment"]) == v.state && v.inbox == v.deposits_total_count).then_some(next)
        })
    }

    fn shown(&self, k: &Root, vault: &L1VaultSnapshot) -> (Account, u64, u64) {
        shown_account(&self.handle().manifest, &self.bearer, &self.gateway, k, vault)
    }

    fn deposit(&self, to: &Root, lamports: u64) {
        self.l1.deposit(lamports, &wide(to), None).unwrap();
        self.still();
    }
}

#[test]
fn a_program_account_opens_only_at_its_settled_root() {
    use solana_squared_node::book::Held;

    let key = key_of(&[7; 32]);
    let image = |mark, count: u64| {
        let held = Held { owner: [9; 32], data: count.to_le_bytes().to_vec(), mark };
        let account = Account::Svm { lamports: 0, token: None, data: wide(&held.digest()) };
        let ledger = Ledger::genesis(vec![(key, account.clone())], &[]).unwrap();
        let v = json!({
            "account_hex": hex::encode(account.to_bytes()), "opening_hex": hex::encode(ledger.open(&key).to_bytes()),
            "number": mark.to_string(), "owner_hex": hex::encode(held.owner), "data_hex": hex::encode(&held.data),
        });
        (v, ledger.commitment(), held)
    };
    for mark in [Held::BORN, 1] {
        let (v, root, held) = image(mark, 7);
        let (old, old_root, _) = image(mark, 6);
        assert_eq!(settled::program_account(&v, &key, &root), Some((0, held)));
        assert!(settled::program_account(&old, &key, &old_root).is_some());
        assert!(settled::program_account(&old, &key, &root).is_none());
        assert!(settled::program_account(&v, &key_of(&[8; 32]), &root).is_none());
        for (field, value) in [("data_hex", old["data_hex"].clone()), ("owner_hex", json!(hex::encode([8; 32]))), ("number", json!("2"))] {
            let mut changed = v.clone();
            changed[field] = value;
            assert!(settled::program_account(&changed, &key, &root).is_none(), "{field}");
        }
    }
}

#[test]
#[ignore = "boots a 9-process custody network whose batches are settled by real k=18 last proofs (~26 GB RAM)"]
fn a_stranger_deploys_a_program_on_a_running_network() {
    let dir = tempfile::Builder::new().prefix("solana-squared-programs-").tempdir().unwrap();
    // A thread of its own: the cores that key generation keeps to are not the prover's.
    let at = dir.path().to_path_buf();
    let n = std::thread::spawn(move || Live::up(&at)).join().unwrap();
    let m = &n.handle().manifest;
    assert!(m.programs.is_empty());
    let digest = m.step_chain().unwrap().solana.expect("the ledger of a custody vault has the configuration to run programs");
    let network = n.handle().dir.join("network.toml");
    let network = network.to_str().unwrap();
    let so = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so");
    let elf = fs::read(so).unwrap();
    let price = deployed::price(elf.len());
    let programs = || n.get("/solana/programs");
    assert_eq!((&programs()["runs"], programs()["programs"].as_array().unwrap().len()), (&json!(true), 0));

    // Alice opens an account under one-time keys, while the network runs.
    let key = key_file(dir.path(), 70);
    let alice = Holder::load(Path::new(&key), &m.step_chain().unwrap().instance()).unwrap();
    alice.opened().unwrap();
    let opens = MempoolAction::CreateAccount { vk: alice.first, commitment: solana_squared_node::book::PLAIN, number: 0, signer_pubkey_hex: None };
    ask("POST", &format!("{}/submit", n.gateway), Some(&serde_json::to_value(opens).unwrap())).unwrap();
    n.still();
    n.deposit(&alice.account, 2 * SOL);

    // The command says the price and stops, and the account is as it was.
    let funded = n.l1.observe_vault().unwrap();
    let (_, nonce, had) = n.shown(&alice.account, &funded);
    let e = command(&["deploy", "--network", network, "--key-file", &key, so]).unwrap_err();
    assert!(e.contains(&format!("--pay {price}")), "{e}");
    assert_eq!(n.shown(&alice.account, &funded).1, nonce);

    let before = n.still();
    let said = command(&["deploy", "--network", network, "--key-file", &key, "--pay", &price.to_string(), so]).unwrap();
    let after = n.still();
    assert!(after > before, "Solana has settled the batch of the deployment");
    let checked = deployed::check(&elf).unwrap();
    let home = deployed::home(&checked.name, 0);
    let program = above(&home);
    assert_eq!(said.lines().last(), Some(Pubkey::new_from_array(program).to_string().as_str()));
    // The program and the price paid for it must open under the same settled root.
    let deployed = n.l1.observe_vault().unwrap();
    assert!(deployed.seq > funded.seq);
    let (there, ..) = n.shown(&home, &deployed);
    let v = there.as_vk().unwrap();
    assert_eq!((v.vk, v.commitment), (wide(&deployed::vk()), wide(&checked.name)));
    assert_eq!(n.shown(&alice.account, &deployed).2, had - price);
    assert_eq!(unhex(&n.get(&format!("/solana/programs/{}", hex::encode(program)))["elf_hex"]), elf);

    // A stranger with a local build needs neither a signing key nor a committee connection.
    let address = Pubkey::new_from_array(program).to_string();
    let verify = |file: &str| command(&["verify", "--network", network, &address, file]);
    let seen: Value = serde_json::from_str(&verify(so).unwrap()).unwrap();
    assert_eq!(seen["address"], address);
    assert_eq!(seen["name_hex"], hex::encode(above(&checked.name)));
    assert_eq!(seen["ledger_root_hex"], hex::encode(&deployed.state));
    assert_eq!(seen["settlements"], deployed.seq.to_string());
    let other = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so");
    let mismatch = verify(other).unwrap_err();
    assert!(mismatch.contains("different name"), "{mismatch}");

    // The file is in the published data of its batch, which a member serves, and in no other's.
    let held = (0..after).filter_map(|s| solana_squared_node::book::programs_of(&served_batch(m, &n.bearer, s).3)).flatten().collect::<Vec<_>>();
    assert_eq!(held, [(program, elf.clone())]);

    // The same again is refused, and a file of another version is no program.
    let e = command(&["deploy", "--network", network, "--key-file", &key, "--pay", &price.to_string(), so]).unwrap_err();
    assert!(e.contains("deployed already"), "{e}");
    let broken = dir.path().join("broken.so");
    fs::write(&broken, [&elf[..48], &[4], &elf[49..]].concat()).unwrap();
    assert!(command(&["check", broken.to_str().unwrap()]).unwrap_err().contains("sBPF"));

    // A member that was away comes back with the program.
    n.handle().stop("committee-2").unwrap();
    n.handle().start("committee-2").unwrap();

    // Bob, who has nothing to do with Alice, calls it with a Solana key. Where the proof of a batch does not take in the run yet, he is told so, and nothing of his is gone.
    let bob_key = key_file(dir.path(), 71);
    let hers = SigningKey::from_bytes(&[71; 32]).verifying_key().to_bytes();
    n.deposit(&key_of(&hers), SOL);
    let counter = (0..=255u8).rev().find_map(|b| derive_address(&[b"counter".to_vec(), hers.to_vec(), vec![b]], &program)).unwrap();
    let show = |k: &[u8; 32]| Pubkey::new_from_array(*k).to_string();
    let account = format!("{}:w", show(&counter));
    let called = command(&["call", "--network", network, "--payer", &bob_key, "--account", &account, "--account", "payer:ws", "--account", "system", "--data", "0405", &show(&program)]);
    if programs()["calls"] == true {
        called.unwrap();
        n.still();
        let vault = n.l1.observe_vault().unwrap();
        let key = key_of(&counter);
        let a = n.get(&format!("/light/account/{}", hex_of(&key)));
        let (_, held) = settled::program_account(&a, &key, &vault.state).expect("counter under the settled root");
        assert_eq!((held.owner, held.data), (program, [&hers[..], &5u64.to_le_bytes()].concat()));
        n.shown(&key, &vault);
    } else {
        let e = called.unwrap_err();
        println!("a call is refused: {e}");
        assert!(e.contains("no closed witness"), "{e}");
        n.still();
        assert_eq!(n.shown(&key_of(&hers), &n.l1.observe_vault().unwrap()).2, SOL);
    }
    // The ledger is the one that it was: a program is in its state and not in its name.
    assert_eq!(NetworkManifest::load(network).unwrap().step_chain().unwrap().solana, Some(digest));
}
