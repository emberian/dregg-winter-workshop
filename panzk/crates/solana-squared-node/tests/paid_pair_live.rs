// SPDX-License-Identifier: AGPL-3.0-or-later
//! One paid legacy message, two invocations, one committee-certified batch.
//! Use the private pair installation (SSQ_PAIR_ROOT, SSQ_L1_DIR, LAST_PROOF_ROOM,
//! SOLANA_SQUARED_LAST_PROOF_SO). Only the localnet's worker makes proofs.
#![cfg(feature = "litesvm-backend")]

use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dsig_solana_wire::{bridge_vault as vault, keccak::HostKeccak256, ledger_run::EMPTY_DATA};
use panzk_zkvm::solana_squared::step::{Batch, claims::key_of, closed::custody_span::span_crossing_of, fold::Keys, settle::Opening, wide};
use panzk_zkvm::solana_squared::{Account, evidence, operator::certified};
use serde_json::{Value, json};
use solana_signer::Signer as _;
use solana_squared_node::book::{Held, accounts_of, flows_of};
use solana_squared_node::cli::{KeygenOptions, LocalnetHandle, LocalnetOptions, fresh_secret, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{KeygenRoom, L1ExecutionKind, ProgramAccount, ProgramEntry, load_solana_keypair, write_secret_0600};
use solana_squared_node::l1::{
    self, L1Adapter as _, L1Rpc, L1VaultSnapshot, SolanaRpcL1Client,
    clean::{ConsumedInboxRecord, Kind},
};
use solana_squared_node::wire::{BinReader, decode_availability, read_header, read_op_cert};

type Address = [u8; 32];
const PROGRAM: Address = [0xc0; 32];
const COUNTER: Address = [0xc1; 32];
const FUND: u64 = 5_000_000;
const CREDIT: u64 = 10_000;
const FEE: u64 = 5_000;

struct Network(LocalnetHandle);

impl Drop for Network {
    fn drop(&mut self) {
        if std::thread::panicking() {
            for p in &self.0.processes {
                let log = fs::read_to_string(self.0.dir.join("logs").join(format!("{}.log", p.name))).unwrap_or_default();
                let tail: Vec<_> = log.lines().rev().take(15).map(|l| l.chars().take(400).collect::<String>()).collect();
                eprintln!("--- {}\n{}", p.name, tail.into_iter().rev().collect::<Vec<_>>().join("\n"));
            }
        }
        if let Err(e) = self.0.down() {
            eprintln!("localnet down: {e}");
        }
    }
}

fn get(base: &str, path: &str) -> Option<Value> {
    let url = format!("{}{path}", base.trim_end_matches('/'));
    let mut reply: Value = ureq::get(&url).timeout(Duration::from_secs(30)).call().ok()?.into_json().ok()?;
    reply.get_mut("ok").map(Value::take)
}

fn bytes(v: &Value, field: &str) -> Vec<u8> {
    hex::decode(v[field].as_str().unwrap()).unwrap()
}

impl Network {
    fn start(dir: &Path, pair: &Path) -> Self {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
        let programs = root.join("dsig-v2/crates/crossing-counter-sbf/artifacts");
        let last = pair.join("last_proof");
        let env = |k: &str| PathBuf::from(std::env::var_os(k).unwrap_or_else(|| panic!("set {k}")));
        // The rooms directory may itself be a symlink. Its parent selects the key registry.
        assert_eq!(env("SSQ_L1_DIR").parent().unwrap().canonicalize().unwrap(), pair.join("sem_vm").canonicalize().unwrap());
        assert_eq!(env("LAST_PROOF_ROOM").canonicalize().unwrap(), last.canonicalize().unwrap());
        assert_eq!(env("SOLANA_SQUARED_LAST_PROOF_SO").canonicalize().unwrap(), last.join("last_proof_span.so").canonicalize().unwrap());
        let name = fs::read_to_string(last.join("last_proof_span.name")).unwrap();
        let pin = name.trim();
        let execution = L1ExecutionKind::custody_span_of(pin).unwrap();
        let installed = Keys::read(&root.join("panzk/crates/panzk-zkvm/artifacts/sem_vm/verifier")).unwrap();
        assert_ne!(execution.tree().unwrap(), Some(installed.digest()));

        let first = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port() % 125;
        let base_port = (0..125)
            .map(|i| 20_000 + ((first + i) % 125) * 96)
            .find(|&b| (0..96).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()))
            .expect("free ports");
        let elf = fs::read(programs.join("crossing_counter.so")).unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            custody: true,
            pool: false,
            relays: Some(0),
            provers: 1,
            ticket_bits: 0,
            tickets: 0,
            max_seqs: 16,
            base_port,
            execution: KeygenRoom::Pinned(execution.clone()),
            batch_circuit: Some(hex::decode(pin).unwrap().try_into().unwrap()),
            programs: vec![ProgramEntry { address_hex: hex::encode(PROGRAM), elf_hex: hex::encode(elf) }],
            genesis_accounts: vec![ProgramAccount { address_hex: hex::encode(COUNTER), owner_hex: hex::encode(PROGRAM), data_hex: hex::encode([0; 40]) }],
            ..KeygenOptions::new(dir)
        })
        .unwrap();
        let m = &made.manifest;
        assert!(l1::is_local(&m.l1_rpc_url) && l1::is_local(&m.light_client_url));
        assert_eq!(l1::rpc_url(m), m.l1_rpc_url);
        assert_eq!(m.execution, execution);
        let custody = m.custody.as_ref().unwrap();
        assert_eq!(hex::encode(custody.batch_circuit), pin);
        assert!(custody.batch_verifiers.is_empty() && custody.allow_forced_public_tx);
        assert_eq!(custody.forced_fee, 0);
        eprintln!("starting local custody span {pin}");
        Self(
            localnet_up(&LocalnetOptions {
                program: Some(programs.join("vault_node.so")),
                binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()),
                ..LocalnetOptions::new(dir)
            })
            .unwrap(),
        )
    }

    fn light(&self, path: &str) -> Option<Value> {
        get(&self.0.manifest.light_client_url, path)
    }

    fn wait<T>(&self, what: &str, mut read: impl FnMut() -> Option<T>) -> T {
        let start = Instant::now();
        let mut next = 30;
        loop {
            if let Some(value) = read() {
                return value;
            }
            let seconds = start.elapsed().as_secs();
            if seconds >= next {
                assert!(seconds < 3600, "still waiting for {what}");
                for p in self.0.status().unwrap() {
                    assert!(p.alive, "{} ended waiting for {what}", p.name);
                    if let Some(s) = p.telemetry.as_ref().and_then(|v| v.pointer("/ok/standing")) {
                        assert_ne!(s["stuck"], true, "cannot prove {what}: {s}");
                    }
                }
                eprintln!("waiting for {what} after {seconds}s");
                next = seconds + 30;
            }
            std::thread::sleep(Duration::from_secs(1));
        }
    }

    fn settled(&self, l1: &SolanaRpcL1Client, before: &L1VaultSnapshot, end: u64) -> L1VaultSnapshot {
        self.wait(&format!("settlement through inbox {end}"), || {
            let v = l1.observe_vault().ok()?;
            assert!(!v.frozen && v.allow_forced_public_tx);
            assert_eq!(v.execution, before.execution);
            assert_eq!(v.deposits_total_count, end);
            if v.inbox != end || v.seq <= before.seq {
                return None;
            }
            let status = self.light(&format!("/messages/{}", end - 1))?;
            if status["status"] != "settled" {
                return None;
            }
            assert_eq!(status["frozen"], false);
            assert_eq!(status["settled_through"], end);
            assert_ne!(v.state, before.state);
            eprintln!("settled inbox {end} at proof {} root {}", v.seq, hex::encode(&v.state));
            Some(v)
        })
    }

    // An L1 span can cover multiple batches. Use the authenticated account's
    // slot and the light client's batch number, not the L1 proof count.
    fn account(&self, vault: &L1VaultSnapshot, who: Address, lamports: u64, held: Option<&Held>) -> (u64, u64) {
        self.wait("account under the settled root", || {
            let view = self.light(&format!("/light/account/{}", hex::encode(who)))?;
            if view.is_null() {
                return None;
            }
            assert_eq!(view["key_hex"], hex::encode(who));
            let raw = bytes(&view, "account_hex");
            let mut rest = raw.as_slice();
            let account = Account::read(&mut rest).filter(|_| rest.is_empty()).unwrap();
            let path = Opening::from_bytes(&bytes(&view, "opening_hex")).unwrap();
            if wide(&path.root(&key_of(&who), &account).unwrap()).as_slice() != vault.state {
                return None;
            }
            let data = held.map_or(EMPTY_DATA, Held::digest);
            assert_eq!(account, Account::Svm { lamports, token: None, data: wide(&data) });
            if let Some(h) = held {
                assert_eq!(bytes(&view, "owner_hex"), h.owner);
                assert_eq!(bytes(&view, "data_hex"), h.data);
                assert_eq!(view["number"], h.mark.to_string());
            }
            Some((view["seq"].as_str().unwrap().parse().unwrap(), path.slot()))
        })
    }

    fn preview(&self, message: &[u8], lamports: u64) -> Result<Value, String> {
        let url = format!("{}/messages/check", self.0.manifest.light_client_url.trim_end_matches('/'));
        let request = json!({ "message_hex": hex::encode(message), "lamports": lamports });
        match ureq::post(&url).timeout(Duration::from_secs(60)).send_json(request) {
            Ok(r) => Ok(r.into_json::<Value>().unwrap()["ok"].take()),
            Err(ureq::Error::Status(400, r)) => Err(r.into_json::<Value>().unwrap()["error"].as_str().unwrap().to_owned()),
            Err(e) => panic!("preflight: {e}"),
        }
    }

    // Bind the publication to the signed header while the prover is working.
    fn certified_pair(&self, seq: u64, funded: &L1VaultSnapshot) -> (vault::Header, Vec<u8>) {
        let worker = self.0.processes.iter().find(|p| p.name == "prover-0").unwrap();
        let shown = self.wait("the certified pair and its prover", || {
            let status = self.light(&format!("/messages/{}", funded.inbox))?;
            assert_ne!(status["status"], "settled", "missed the prover job");
            if status["status"] != "in a batch" {
                return None;
            }
            assert_eq!(status["taken_through"], funded.inbox + 1);
            let batch = self.light(&format!("/light/batch/{seq}"))?;
            let proving = get(&worker.url, "/status")?;
            let job = proving["job"].as_str()?;
            assert_eq!(proving["prover"], 0);
            eprintln!("{} proving job {job} for batch {seq}", worker.name);
            Some(batch)
        });
        let header = read_header(&bytes(&shown, "header_hex")).unwrap();
        let anchor = self.0.manifest.handoff().unwrap();
        assert_eq!((header.instance, header.epoch, header.seq), (anchor.instance, anchor.epoch, seq));
        assert_eq!(header.prev_state.as_slice(), funded.state);
        assert_eq!((header.inbox, header.exits_total), (funded.inbox + 1, 0));
        let raw = bytes(&shown, "cert_hex");
        let mut reader = BinReader::new(&raw);
        let cert = read_op_cert(&mut reader).filter(|_| reader.is_empty()).unwrap();
        assert!(certified(&anchor, &vault::cert_message(&header.digest(&HostKeccak256)), &cert));
        let data = bytes(&shown, "data_hex");
        assert!(decode_availability(&bytes(&shown, "availability_hex")).unwrap().binds(&header, &data));
        eprintln!("batch {seq} certified by {} members", cert.signatures.len());
        (header, data)
    }
}

// The public record is closed at settlement. Check the successful transactions
// themselves, including the signers, after the record has gone.
fn check_bank(l1: &SolanaRpcL1Client, payer: Address, worker: Address, message: &[u8], proofs: u64, verifier: Address) {
    let expected = vault::encode_enqueue_v3(&[0; 32], CREDIT, &payer, &payer, vault::INBOX_KIND_FORCED_PUBLIC_TX, 0, message);
    let mut enqueues = 0;
    let mut settlements = 0;
    let mut receipt = None;
    let landed = l1.rpc.finalized_naming(&l1.program_id.into(), 32).unwrap();
    for tx in landed.into_iter().rev().map(|t| t.tx) {
        let keys = tx.message.static_account_keys();
        for ix in tx.message.instructions() {
            if keys[usize::from(ix.program_id_index)].to_bytes() != l1.program_id {
                continue;
            }
            match ix.data[0] {
                vault::OP_ENQUEUE => {
                    enqueues += 1;
                    if enqueues == 3 {
                        assert_eq!(ix.data, expected);
                        assert_eq!(keys[0].to_bytes(), payer);
                        assert_eq!(tx.verify_with_results(), [true]);
                    }
                }
                vault::OP_SETTLE => {
                    settlements += 1;
                    if settlements == proofs {
                        assert_eq!(enqueues, 3);
                        receipt = Some(keys[usize::from(ix.accounts[2])]);
                        assert_eq!(keys[0].to_bytes(), worker);
                        assert_eq!(tx.verify_with_results(), [true]);
                    }
                }
                _ => {}
            }
        }
    }
    assert_eq!((enqueues, settlements), (3, proofs));

    // Follow precisely the receipt consumed by this OP_SETTLE. Its rent
    // refund can race this read, so stop at the settlement itself.
    let mut phases = vec![];
    let history = l1.rpc.finalized_naming(&receipt.unwrap(), 16).unwrap();
    for tx in history.into_iter().rev().map(|t| t.tx) {
        let keys = tx.message.static_account_keys();
        for ix in tx.message.instructions() {
            let program = keys[usize::from(ix.program_id_index)].to_bytes();
            if program == l1.program_id && ix.data[0] == vault::OP_SETTLE {
                assert_eq!(phases, [0, 1, 3]);
                return;
            }
            if program == verifier {
                assert_eq!(keys[0].to_bytes(), worker);
                assert_eq!(tx.verify_with_results(), [true]);
                phases.push(ix.data[0]);
            }
        }
    }
    panic!("settlement missing from verifier receipt history");
}

#[test]
#[ignore = "private paid-pair installation, multiprocess localnet and real custody span last proofs"]
fn paid_pair_through_node() {
    let pair = PathBuf::from(std::env::var_os("SSQ_PAIR_ROOT").expect("private pair installation"));
    assert!(pair.is_absolute());
    let dir = tempfile::tempdir_in(pair.parent().unwrap()).unwrap();
    let net = Network::start(&dir.path().join("net"), &pair);
    let m = &net.0.manifest;
    let chain = m.programs_chain().unwrap();
    let step = m.step_chain().unwrap();
    assert_eq!(step.solana, Some(chain.digest()));
    let keys = net.0.dir.join("keys");
    let worker = load_solana_keypair(keys.join("prover-0.key")).unwrap().pubkey().to_bytes();
    let funder = keys.join("payer.key");
    let file = dir.path().join("sender.key");
    write_secret_0600(&file, &fresh_secret().unwrap()).unwrap();
    let payer = load_solana_keypair(&file).unwrap().pubkey().to_bytes();
    assert_ne!(payer, worker);
    assert_ne!(payer, load_solana_keypair(&funder).unwrap().pubkey().to_bytes());
    let l1 = SolanaRpcL1Client::from_manifest(m, Some(&funder), None).unwrap();
    let sender = SolanaRpcL1Client::from_manifest(m, Some(&file), None).unwrap();
    let initial = l1.observe_vault().unwrap();
    l1::is_opened_for(&l1::execution_name(m).unwrap(), &initial).unwrap();
    assert_eq!((initial.inbox, initial.deposits_total_count), (0, 0));

    // Only the marked counter exists at genesis. The second deposit creates
    // the ordinary System wallet, which will sign the one public entry.
    let empty = Held { owner: PROGRAM, mark: 1, data: vec![0; 40] };
    let genesis = m.genesis_ledger().unwrap();
    assert_eq!(genesis.commitment().as_slice(), initial.state);
    assert_eq!(genesis.get(&key_of(&COUNTER)), Some(&Account::Svm { lamports: 0, token: None, data: wide(&empty.digest()) }));
    assert!(genesis.get(&key_of(&payer)).is_none());
    l1.airdrop_rpc(&payer, 1_000_000_000).unwrap();
    let mut deposits = Batch::new(step.instance(), &genesis);
    for (who, amount) in [(COUNTER, FUND), (payer, FUND - CREDIT)] {
        l1.deposit(amount, &wide(&key_of(&who)), None).unwrap();
        deposits.deposit(key_of(&who), amount).unwrap();
    }
    let funded = net.settled(&l1, &initial, 2);
    let (previous, slot) = net.account(&funded, payer, FUND - CREDIT, None);
    assert_eq!(net.account(&funded, COUNTER, FUND, Some(&empty)), (previous, slot));
    let mut ledger = deposits.ledger().clone();
    ledger.slot = slot;
    assert_eq!(ledger.commitment().as_slice(), funded.state);
    assert_eq!((ledger.inbox, ledger.fees, ledger.vault), (2, 0, 2 * FUND - CREDIT));

    // The second call sees the initialized counter twice, with the writable
    // privilege inherited from the first. Reinitializing it must fail.
    let message = |by| {
        let init = evidence::Instruction { program: PROGRAM, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![0] };
        let add = evidence::Instruction {
            program: PROGRAM,
            accounts: vec![(COUNTER, false, false), (payer, true, false), (COUNTER, false, false)],
            data: vec![by],
        };
        evidence::message(&chain, 101, &payer, &[init, add])
    };
    let good = message(7);
    let written = Held { data: [&payer[..], &7u64.to_le_bytes()].concat(), ..empty };
    let balance = sender.balance(&payer).unwrap();
    let would = net.preview(&good, CREDIT).unwrap();
    assert_eq!(would["units"], 458);
    assert_eq!(would["fee"], FEE);
    assert_eq!(
        would["accounts"],
        json!([
            { "address": hex::encode(payer), "owner": hex::encode([0; 32]), "lamports": FUND - FEE, "data_hex": "" },
            { "address": hex::encode(COUNTER), "owner": hex::encode(PROGRAM), "lamports": FUND, "data_hex": hex::encode(&written.data) }
        ])
    );
    let failed = net.preview(&message(0), CREDIT).unwrap_err();
    assert!(failed.contains("a run that fails"), "{failed}");
    let unpaid = net.preview(&good, 0).unwrap_err();
    assert!(unpaid.contains("a paid pair needs a positive credit"), "{unpaid}");
    // Use the ordinary CLI process for both the preview and the signed
    // transaction. The independently constructed bytes must match throughout.
    let invoke = |by: u8, dry: bool, installation: bool| {
        let address = |key| solana_address::Address::new_from_array(key).to_string();
        let counter = address(COUNTER);
        let mut cmd = std::process::Command::new(env!("CARGO_BIN_EXE_solana-squared"));
        cmd.args(["message", "pair", "--network"]).arg(net.0.dir.join("network.toml"))
            .arg("--key-file").arg(&file)
            .args(["--program", &address(PROGRAM), "--nonce", "101", "--lamports", &CREDIT.to_string()])
            .args(["--account", &format!("{counter}:w"), "--account", "me:s", "--data", "00"])
            .args(["--then-account", &counter, "--then-account", "me:s", "--then-account", &counter])
            .args(["--then-data", &format!("{by:02x}")]);
        if dry { cmd.arg("--dry-run"); }
        if !installation { cmd.env_remove("SSQ_PAIR_ROOT"); }
        let result = cmd.output().unwrap();
        if !result.status.success() {
            return Err(String::from_utf8_lossy(&result.stderr).into_owned());
        }
        Ok(serde_json::from_slice::<Value>(&result.stdout).unwrap())
    };
    let disabled = invoke(7, false, false).unwrap_err();
    assert!(disabled.contains("separate local paired installation"), "{disabled}");
    let refused = invoke(0, false, true).unwrap_err();
    assert!(refused.contains("a run that fails"), "{refused}");
    let reviewed = invoke(7, true, true).unwrap();
    assert!(reviewed.get("entry").is_none());
    assert_eq!(reviewed["nonce"], "101");
    assert_eq!(reviewed["lamports"], CREDIT);
    assert_eq!(bytes(&reviewed, "message_hex"), good);
    for k in ["fee", "units", "accounts"] {
        assert_eq!(reviewed[k], would[k]);
    }
    let before = l1.head().unwrap();
    assert_eq!((before.total, before.consumed, before.tip, before.reserve), (2, 2, funded.inbox_chain, ledger.vault));
    assert_eq!(before.state.as_slice(), &funded.state[..32]);
    assert_eq!(sender.balance(&payer).unwrap(), balance);
    eprintln!("preview {} units, fee {}, refused reinitialization and zero credit", would["units"], would["fee"]);

    let sent = invoke(7, false, true).unwrap();
    assert_eq!(sent["entry"], funded.inbox);
    for k in ["message_hex", "nonce", "lamports", "fee", "units"] {
        assert_eq!(sent[k], reviewed[k]);
    }
    eprintln!("CLI posted reviewed pair at entry {} after refusing missing installation and failed suffix", sent["entry"]);
    let r = l1.inbox_record(funded.inbox).unwrap();
    assert_eq!((r.seq, r.kind, r.amount, r.recipient, r.refund), (2, Kind::Public, CREDIT, payer, payer));
    assert_eq!((r.mint, r.decimals), ([0; 32], 0));
    assert_eq!(r.payload, good);
    let tip = ConsumedInboxRecord::from_record(&r).computed_chain(&funded.inbox_chain);
    assert_eq!(r.chain, tip);
    let pending = l1.head().unwrap();
    assert_eq!((pending.total, pending.consumed, pending.tip, pending.reserve), (3, 2, tip, 2 * FUND));
    let paid = r.wire_in(pending.allow_forced_public_tx).custody_record().unwrap();

    let seq = previous + 1;
    let (header, data) = net.certified_pair(seq, &funded);
    let (crossings, exits) = flows_of(&data).unwrap();
    assert_eq!(crossings, [span_crossing_of(&paid)]);
    assert!(exits.is_empty());
    assert_eq!(accounts_of(&data).unwrap(), [(COUNTER, written.clone())]);
    ledger.replay(&data).unwrap();
    assert_eq!((ledger.inbox, ledger.fees, ledger.vault, ledger.slot), (3, FEE, 2 * FUND, slot + 1));
    assert_eq!(ledger.commitment(), header.post_state);

    let settled = net.settled(&l1, &funded, 3);
    assert_eq!(settled.seq, funded.seq + 1);
    assert_eq!(settled.inbox_chain, tip);
    assert_eq!(header.post_state.as_slice(), settled.state);
    assert_eq!(l1.head().unwrap().reserve, ledger.vault);
    assert_eq!(net.account(&settled, payer, FUND - FEE, None), (seq, ledger.slot));
    assert_eq!(net.account(&settled, COUNTER, FUND, Some(&written)), (seq, ledger.slot));
    // A reader with no signing key can verify both accounts at that one
    // settlement through the same CLI that a participant would use.
    let address = |key| solana_address::Address::new_from_array(key).to_string();
    let result = std::process::Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .args(["solana-program", "account", "--network"]).arg(net.0.dir.join("network.toml"))
        .args(["--settled", &address(COUNTER), "--also", &hex::encode(payer)])
        .output().unwrap();
    assert!(result.status.success(), "{}", String::from_utf8_lossy(&result.stderr));
    let receipt: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(receipt["vault"], address(m.vault_address().unwrap()));
    assert_eq!(receipt["settlements"], settled.seq.to_string());
    assert_eq!(bytes(&receipt, "ledger_root_hex"), settled.state);
    assert_eq!(receipt["accounts"], json!([
        {"address": address(COUNTER), "owner": address(PROGRAM), "lamports": FUND.to_string(),
         "number":"1", "data_hex": hex::encode(&written.data)},
        {"address": address(payer), "owner": null, "lamports": (FUND - FEE).to_string(),
         "number":null, "data_hex":null}
    ]));
    eprintln!("CLI verified the counter and payer at {}", receipt["ledger_root_hex"]);
    check_bank(&l1, payer, worker, &good, settled.seq, m.custody.as_ref().unwrap().decider);
    eprintln!(
        "paid pair settled by {}: inbox 3 tip {}, fee {}, payer {} holds {}, owner {}, counter 7",
        hex::encode(worker),
        hex::encode(tip),
        ledger.fees,
        hex::encode(payer),
        FUND - FEE,
        hex::encode(PROGRAM)
    );
}
