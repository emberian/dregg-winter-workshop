// SPDX-License-Identifier: AGPL-3.0-or-later
//! Sender preflight refuses the call. Once a signer has paid for it in the
//! vault, the proof network must settle its checked exit and let the next entry through.
#![cfg(feature = "litesvm-backend")]

use std::fs;
use std::path::Path;
use std::process::Command;
use std::time::{Duration, Instant};

use dsig_solana_wire::bridge_vault::inbox_payload_hash_v3;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run::{BACK, CALL, Crossing, EMPTY_DATA, carried};
use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};
use panzk_zkvm::solana_squared::{Account, evidence};
use panzk_zkvm::solana_squared::step::{Batch, claims::key_of, sbpf_evidence_book::PostedRun, settle::Opening, wide};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::book::flows_of;
use solana_squared_node::cli::{KeygenOptions, LocalnetHandle, LocalnetOptions, fresh_secret, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{KeygenRoom, L1ExecutionKind, ProgramEntry, write_secret_0600};
use solana_squared_node::l1::{self, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client, clean::{ConsumedInboxRecord, ExitLeaf, Kind}};
use solana_squared_node::wire::read_header;

#[allow(dead_code)]
#[path = "../../panzk-zkvm/tests/sbpf_evidence_book/maker.rs"]
mod maker;

type Address = [u8; 32];
const BIN: &str = env!("CARGO_BIN_EXE_solana-squared");
const PROGRAM: Address = [0x33; 32];
const BALANCE: u64 = 1_000_000;
const OTHER: u64 = 2_000_000;
const FEE: u64 = 5_000;
const PAID: u64 = FEE + 7;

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

impl Network {
    fn start(dir: &Path) -> Self {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..").canonicalize().unwrap();
        let last = root.join("dsig-v2/crates/dsig-lastproof/artifacts");
        let circuit = fs::read_to_string(last.join("last_proof_span.name")).unwrap();
        let pin = circuit.trim();
        // SAFETY: one test in this process. Pin the verifier before starting any workers.
        unsafe { std::env::set_var("SOLANA_SQUARED_LAST_PROOF_SO", last.join("last_proof_span.so")) };
        let first = std::net::TcpListener::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port() % 125;
        let base_port = (0..125)
            .map(|i| 20_000 + ((first + i) % 125) * 96)
            .find(|&b| (0..96).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()))
            .expect("free ports");

        // Same balance-dependent program as closed_nonzero_exit_refunds_the_posted_amount.
        // Only read the first account's lamports after credit and signature fee.
        let elf = maker::v0_elf(&[
            insn::ldxdw(SbpfVersion::V0, 0, 1, 80),
            insn::add64_imm(0, -(BALANCE as i32)),
            insn::exit(),
        ]);
        let execution = L1ExecutionKind::custody_span_of(pin).unwrap();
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
            ..KeygenOptions::new(dir)
        }).unwrap();
        let m = &made.manifest;
        assert!(l1::is_local(&m.l1_rpc_url) && l1::is_local(&m.light_client_url));
        assert_eq!(l1::rpc_url(m), m.l1_rpc_url);
        assert_eq!(m.execution, execution);
        let custody = m.custody.as_ref().unwrap();
        assert!(custody.batch_verifiers.is_empty() && custody.allow_forced_public_tx);
        assert_eq!(hex::encode(custody.batch_circuit), pin);
        eprintln!("starting local proof custody span {pin}");
        Self(localnet_up(&LocalnetOptions {
            program: Some(root.join("dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so")),
            binary: Some(BIN.into()),
            ..LocalnetOptions::new(dir)
        }).unwrap())
    }

    fn get(&self, path: &str) -> Option<Value> {
        let url = format!("{}{path}", self.0.manifest.light_client_url.trim_end_matches('/'));
        let mut v: Value = ureq::get(&url).timeout(Duration::from_secs(30)).call().ok()?.into_json().ok()?;
        v.get_mut("ok").map(Value::take)
    }

    fn wait<T>(&self, what: &str, mut read: impl FnMut() -> Option<T>) -> T {
        let start = Instant::now();
        let mut next = 30;
        loop {
            if let Some(x) = read() {
                return x;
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
        self.wait(&format!("inbox through {end}"), || {
            let v = l1.observe_vault().ok()?;
            assert!(!v.frozen && v.allow_forced_public_tx);
            assert_eq!(v.execution, before.execution);
            assert_eq!(v.deposits_total_count, end);
            if v.inbox != end || v.seq <= before.seq {
                return None;
            }
            let status = self.get(&format!("/messages/{}", end - 1))?;
            if status["status"] != "settled" {
                return None;
            }
            assert_eq!(status["frozen"], false);
            assert_ne!(v.state, before.state);
            eprintln!("vault settled inbox {end} at proof {} root {}", v.seq, hex::encode(&v.state));
            Some(v)
        })
    }

    // A proof can settle several batches. Read the batch number and slot
    // from a light-client opening at the independently observed L1 root.
    fn wallet(&self, v: &L1VaultSnapshot, who: Address, lamports: u64) -> (u64, u64) {
        self.wait("settled System wallet", || {
            let view = self.get(&format!("/light/account/{}", hex::encode(who)))?;
            let raw = hex::decode(view["account_hex"].as_str()?).unwrap();
            let mut bytes = raw.as_slice();
            let a = Account::read(&mut bytes).filter(|_| bytes.is_empty()).unwrap();
            let path = Opening::from_bytes(&hex::decode(view["opening_hex"].as_str()?).unwrap()).unwrap();
            if wide(&path.root(&key_of(&who), &a).unwrap()).as_slice() != v.state {
                return None;
            }
            assert_eq!(a, Account::Svm { lamports, token: None, data: wide(&EMPTY_DATA) });
            Some((view["seq"].as_str().unwrap().parse().unwrap(), path.slot()))
        })
    }
}

#[test]
#[ignore = "local proof custody network, joined execution and last proofs"]
fn paid_nonzero_call_refunds_once_and_the_queue_continues() {
    let dir = tempfile::tempdir().unwrap();
    let net = Network::start(&dir.path().join("net"));
    let m = &net.0.manifest;
    let chain = m.programs_chain().unwrap();
    let step = m.step_chain().unwrap();
    assert_eq!(step.solana, Some(chain.digest()));
    assert_eq!(chain.programs.deployed[0].0, PROGRAM);

    let seed = fresh_secret().unwrap();
    let file = dir.path().join("sender.key");
    write_secret_0600(&file, &seed).unwrap();
    let payer = Keypair::new_from_array(seed).pubkey().to_bytes();
    let refund = Keypair::new().pubkey().to_bytes();
    let other = Keypair::new().pubkey().to_bytes();
    assert!(payer != refund && refund != other && payer != other);
    let l1 = SolanaRpcL1Client::from_manifest(m, Some(&net.0.dir.join("keys/payer.key")), None).unwrap();
    let sender = SolanaRpcL1Client::from_manifest(m, Some(&file), None).unwrap();
    for address in [payer, refund, other] {
        l1.airdrop_rpc(&address, 1_000_000_000).unwrap();
    }
    let initial = l1.observe_vault().unwrap();
    l1::is_opened_for(&l1::execution_name(m).unwrap(), &initial).unwrap();
    assert_eq!((initial.inbox, initial.deposits_total_count), (0, 0));
    let mut funding = Batch::new(step.instance(), &m.genesis_ledger().unwrap());
    for (who, amount) in [(payer, BALANCE), (other, OTHER)] {
        l1.deposit(amount, &wide(&key_of(&who)), None).unwrap();
        funding.deposit(key_of(&who), amount).unwrap();
    }
    let funded = net.settled(&l1, &initial, 2);
    let (previous, slot) = net.wallet(&funded, payer, BALANCE);
    assert_eq!(net.wallet(&funded, other, OTHER), (previous, slot));
    let mut expected = funding.ledger().clone();
    expected.slot = slot;
    assert_eq!(expected.commitment().as_slice(), funded.state);
    let untouched = l1.balance(&other).unwrap();

    // The sender asks the node before signing. A 5000 credit just covers
    // the fee and succeeds. With 5007 the same invocation returns seven.
    let ix = evidence::Instruction { program: PROGRAM, accounts: vec![(payer, true, true)], data: vec![7] };
    let msg = evidence::message(&chain, 9, &payer, &[ix]);
    let check = |amount: u64| {
        let url = format!("{}/messages/check", m.light_client_url.trim_end_matches('/'));
        let request = json!({ "message_hex": hex::encode(&msg), "lamports": amount });
        let response = match ureq::post(&url).timeout(Duration::from_secs(60)).send_json(request) {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r,
            Err(e) => panic!("preflight: {e}"),
        };
        response.into_json::<Value>().unwrap()
    };
    let ok = check(FEE);
    assert_eq!(ok["ok"]["fee"], FEE, "{ok}");
    assert_eq!(check(PAID)["error"], "a run that fails");
    let before = sender.balance(&payer).unwrap();
    let refused = Command::new(BIN).args(["message", "call", "--network"]).arg(net.0.dir.join("network.toml"))
        .arg("--key-file").arg(&file)
        .args(["--program", &Pubkey::new_from_array(PROGRAM).to_string(), "--account", "me:ws", "--data", "07", "--lamports", &PAID.to_string()])
        .output().unwrap();
    assert!(!refused.status.success());
    let error = String::from_utf8_lossy(&refused.stderr);
    assert!(error.contains("a run that fails"), "{error}");
    assert_eq!(l1.head().unwrap().total, funded.inbox);
    assert_eq!(sender.balance(&payer).unwrap(), before);

    // A user can also sign OP_ENQUEUE directly on Solana. The vault
    // checks that signer, takes the money and fixes the payload and refund.
    let reserve = l1.head().unwrap().reserve;
    sender.enqueue(Kind::Public, payer, PAID, Some(refund), &msg, None).unwrap();
    let entry = funded.inbox;
    let r = l1.inbox_record(entry).unwrap();
    assert_eq!((r.seq, r.kind, r.recipient, r.refund, r.amount), (entry, Kind::Public, payer, refund, PAID));
    assert_eq!((r.mint, r.decimals), ([0; 32], 0));
    assert_eq!(r.payload, msg);
    let tip = ConsumedInboxRecord::from_record(&r).computed_chain(&funded.inbox_chain);
    assert_eq!(r.chain, tip);
    let pending = l1.head().unwrap();
    assert_eq!((pending.consumed, pending.total, pending.tip, pending.reserve), (entry, entry + 1, tip, reserve + PAID));
    assert!(sender.balance(&payer).unwrap() <= before - PAID);

    // Replay from the exact funded root, after the new batch's tick.
    let payload_hash = inbox_payload_hash_v3(&HostKeccak256, &msg);
    let record = r.wire_in(pending.allow_forced_public_tx).custody_record().unwrap();
    assert_eq!(record.payload_hash, payload_hash);
    expected.slot += 1;
    let run = PostedRun::failed(&chain, &expected, &record, &msg).unwrap();
    assert_eq!(run.io().unwrap().exit_code, 7);
    assert!(run.transaction().writes.is_empty());
    eprintln!("confirmed paid entry {entry}, exit 7, no writes");

    let returned = net.settled(&l1, &funded, entry + 1);
    assert_eq!(returned.seq, funded.seq + 1);
    assert_eq!(returned.inbox_chain, tip);
    assert_eq!(l1.head().unwrap().reserve, reserve);
    // Only the inbox cursor and the batch clock advanced. In particular
    // there is no fee, done mark, or change to either wallet.
    expected.inbox += 1;
    assert_eq!(expected.commitment().as_slice(), returned.state);
    let seq = previous + 1;
    for (who, amount) in [(payer, BALANCE), (other, OTHER)] {
        assert_eq!(net.wallet(&returned, who, amount), (seq, expected.slot));
    }
    let shown = net.get(&format!("/light/batch/{seq}")).unwrap();
    let header = read_header(&hex::decode(shown["header_hex"].as_str().unwrap()).unwrap()).unwrap();
    assert_eq!((header.instance, header.seq, header.inbox), (m.vault_address().unwrap(), seq, entry + 1));
    assert_eq!(header.prev_state.as_slice(), funded.state);
    assert_eq!(header.post_state.as_slice(), returned.state);
    assert_eq!(header.exits_total, PAID);
    let (deposits, exits) = flows_of(&hex::decode(shown["data_hex"].as_str().unwrap()).unwrap()).unwrap();
    assert_eq!(deposits, [Crossing { to: key_of(&payer), n: PAID, kind: CALL, data: carried(&key_of(&refund), &key_of(&payload_hash)) }]);
    assert_eq!(exits, [evidence::Exit { recipient: refund, amount: PAID, kind: BACK, data: [entry, 0, 0, 0] }]);

    // BACK carries the inbox index. The custody outbox separately binds
    // the exact native payment at leaf zero. Read balances after inbox
    // rent has come back so that closing its record cannot pass as payment.
    let outbox = funded.seq;
    assert_eq!(l1.unclaimed(outbox, 2).unwrap(), [0]);
    let leaf = ExitLeaf { mint: [0; 32], decimals: 0, amount: PAID, recipient: refund, call_hash: [0; 32] };
    let prior = l1.balance(&refund).unwrap();
    // A caller has the confirmed inbox number, not the batch or outbox.
    // Find the unpaid exit without a key, then use the ordinary claim CLI.
    let manifest = net.0.dir.join("network.toml");
    let lookup = |n: u64| {
        let status = Command::new(BIN).args(["message", "status", "--network"]).arg(&manifest)
            .args(["--entry", &n.to_string(), "--refund"]).output().unwrap();
        assert!(status.status.success(), "{}", String::from_utf8_lossy(&status.stderr));
        let mut v: Value = serde_json::from_slice(&status.stdout).unwrap();
        assert_eq!(v["status"], "settled");
        v.get_mut("open_refund").unwrap().take()
    };
    assert_eq!(lookup(entry - 1), Value::Null);
    let found = lookup(entry);
    assert_eq!(found, json!({
        "batch": seq, "outbox": outbox, "index": 0, "lamports": PAID,
        "recipient": Pubkey::new_from_array(refund).to_string(),
    }));
    let claim = Command::new(BIN).args(["claim", "--manifest"]).arg(&manifest)
        .arg("--payer-key").arg(net.0.dir.join("keys/payer.key"))
        .args(["--seq", &found["batch"].to_string()]).output().unwrap();
    assert!(claim.status.success(), "{}", String::from_utf8_lossy(&claim.stderr));
    assert_eq!(lookup(entry), Value::Null);
    assert_eq!(l1.balance(&refund).unwrap(), prior + PAID);
    assert_eq!(l1.balance(&other).unwrap(), untouched);
    assert!(l1.unclaimed(outbox, 1).unwrap().is_empty());
    assert!(l1.claim_exit(outbox, &[leaf], 0, None).is_err());
    assert_eq!(l1.balance(&refund).unwrap(), prior + PAID);
    eprintln!("claimed BACK for entry {entry}, {PAID} lamports exactly once at outbox {outbox}/0");

    let more = 123_456;
    l1.deposit(more, &wide(&key_of(&other)), None).unwrap();
    let later = net.settled(&l1, &returned, entry + 2);
    net.wallet(&later, other, OTHER + more);
    net.wallet(&later, payer, BALANCE);
    assert_eq!(l1.balance(&other).unwrap(), untouched);
    assert_eq!(l1.balance(&refund).unwrap(), prior + PAID);
    assert_eq!(l1.head().unwrap().reserve, reserve + more);
}
