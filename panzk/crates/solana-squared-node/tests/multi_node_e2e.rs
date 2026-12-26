// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network of nine processes and its L1, over sockets: the vault program `solana_squared_sbf.so` in an L1 server, four committee
//! members, a sequencer, two provers, a watchtower and a light client's gateway. This process is their users: it holds the users'
//! keys, speaks HTTP and WebSocket to the nodes and Solana's JSON-RPC to L1, and calls no node's code.
//!
//! `SOLANA_SQUARED_SBF_SO` names the L1 program (default: where `cargo build-sbf` leaves it), and `SSQ_ADMISSIONS` the directory of
//! `.zolean` certificates kept from before; without them the certificates are made, which takes minutes.
#![cfg(feature = "litesvm-backend")]

use dsig_solana_wire::ledger_run::Crossing;
use std::cell::Cell;
use std::io::{Read as _, Write as _};
use std::net::TcpStream;
use std::path::{Path, PathBuf};
use std::sync::atomic::Ordering;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address as Payee, Wallet};
use dsig_solana_wire::samasika::Preconf;
use dsig_solana_wire::bridge_vault::{self as bridge, HEADER_BYTES, Header, cert_message};
use dsig_solana_wire::crossing::{MOVER_SEED, SHELL_SEED, SIGNER_SEED, marked};
use dsig_solana_wire::keccak::HostKeccak256;
use ed25519_dalek::{Signer as _, SigningKey};
use futures_util::StreamExt as _;
use panzk_zkvm::solana_squared::batch::Place;
use panzk_zkvm::solana_squared::blind_seq::{self, Ballot, BlindBatch, Certificate, Committee, Phase, Reservation, SealedOrder, Vote};
use panzk_zkvm::solana_squared::evidence::{BRIDGE_PROGRAM, Chain, Instruction, Proof, StepChain, VkDesc, World, message, release_data};
use panzk_zkvm::solana_squared::fission::{Ask, Order};
use panzk_zkvm::solana_squared::operator::signed_by;
use panzk_zkvm::solana_squared::private_l3::{self, Pays};
use panzk_zkvm::solana_squared::routed_nullifiers::ObliviousSync;
use panzk_zkvm::solana_squared::self_upgrade::{Candidates, Treasury, interface};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, Buy, NoteRecord, Opening, Owned, Spending};
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_note::{exit_binding, exit_notes, flow_order_binding};
use panzk_zkvm::solana_squared::slot_encrypt::{Setup, SingleUseTicketColumn, TicketSlab, seal_single_use_ticket, verify_all_ticket_columns};
use panzk_zkvm::solana_squared::step::claims::{Claim, ClaimBundle, consent_digest, key_of, vk_of};
use panzk_zkvm::solana_squared::step::l1_claims::escape_message;
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening as AccountOpening, Settled, light_verify};
use panzk_zkvm::solana_squared::step::{self, Auth, Batch, Keys, Ledger, Moves, Root, StepLeg, Transaction, home_of, tx_of, wide};
use panzk_zkvm::solana_squared::vault::{self, VaultProof};
use panzk_zkvm::solana_squared::{Account, NATIVE, net, solana_key};
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_instruction::{AccountMeta, Instruction as L1Instruction};
use solana_keypair::Keypair;
use solana_signer::Signer as _;
use solana_squared_node::again::{After, Script};
use solana_squared_node::book::{
    DeskState, Env, PoolEnv, PublicPart, address_of, again, assemble, blind_fee, blind_fee_message, blind_payload, flows_of, transfer_bits, accounts_of,
};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{L1ExecutionKind, NetworkManifest, ProgramEntry, RoleConfig, load_ed25519_signing_key, load_secret_32};
use solana_squared_node::l1::{L1Action, L1Adapter as _, L1Rpc as _, L1VaultSnapshot, SolanaRpcL1Client};
use solana_squared_node::watch::{Watcher, Word};
use solana_squared_node::wire::{
    BinReader, BinWriter, MempoolAction, PeerId, Sequencing, WireMsg, WsEvent, decode_availability, decode_ticket_key, decode_vote, encode_availability,
    encode_blind_batch, encode_blind_cert, encode_settled_step_batch, read_op_cert, write_claim_proof, write_sealed_order,
    write_vk_desc,
};

/// The wallet's own light client, which checks what the gateway shows it.
#[macro_use]
#[allow(dead_code, unused_macros)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;
#[allow(dead_code)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/light.rs"]
mod light;
#[path = "../../panzk-zkvm/tests/private_kit/mod.rs"]
mod private_kit;
#[path = "multi_node/agile.rs"]
mod agile;
#[path = "multi_node/bounty.rs"]
mod bounty;
#[path = "multi_node/credentials.rs"]
mod credentials;
#[path = "multi_node/faults.rs"]
mod faults;
#[path = "multi_node/follow.rs"]
mod follow;
#[path = "multi_node/names.rs"]
mod names;
#[path = "multi_node/outside.rs"]
mod outside;
#[path = "multi_node/producers.rs"]
mod producers;
#[path = "multi_node/rehearsal.rs"]
mod rehearsal;
#[path = "multi_node/roots.rs"]
mod roots;
#[path = "multi_node/studio.rs"]
mod studio;
#[path = "multi_node/seats.rs"]
mod seats;
#[path = "multi_node/terms.rs"]
mod terms;
#[path = "multi_node/watched.rs"]
mod watched;
#[path = "multi_node/ledgers.rs"]
mod ledgers;
#[path = "multi_node/one_network.rs"]
mod one_network;
mod engine {
    pub use panzk_zkvm::solana_squared::operator;
}

/// Long for a proof on a busy machine. Nothing waits for a fixed time.
const PATIENCE: Duration = Duration::from_secs(180);
/// What an empty account has to have on L1, and some.
const RENT: u64 = 1_000_000;

fn artifacts() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts")
}

/// Proof networks use the same seven-instruction image as the embedded client.
fn custody_program() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/vault_node.so")
}

fn vault_program() -> PathBuf {
    let built = "../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so";
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join(built), PathBuf::from);
    assert!(so.is_file(), "{}: build the L1 program, or name it in SOLANA_SQUARED_SBF_SO", so.display());
    so
}

fn addr(k: &SigningKey) -> [u8; 32] {
    k.verifying_key().to_bytes()
}

fn user(n: u8) -> SigningKey {
    SigningKey::from_bytes(&[n; 32])
}

fn hex_of(k: &Root) -> String {
    hex::encode(&wide(k)[..32])
}

/// A number, as a wallet's JSON or a node's status writes it.
fn num(v: &Value) -> u64 {
    v.as_u64().or_else(|| v.as_str()?.parse().ok()).unwrap_or_else(|| panic!("not a number: {v}"))
}

#[track_caller]
fn text(v: &Value) -> &str {
    v.as_str().unwrap_or_else(|| panic!("not a text: {v}"))
}

#[track_caller]
fn unhex(v: &Value) -> Vec<u8> {
    hex::decode(text(v)).unwrap()
}

#[track_caller]
fn until<T>(what: &str, mut f: impl FnMut() -> Option<T>) -> T {
    let begun = Instant::now();
    loop {
        if let Some(x) = f() {
            return x;
        }
        assert!(begun.elapsed() < PATIENCE, "{what}: not in {PATIENCE:?}");
        std::thread::sleep(Duration::from_millis(40));
    }
}

/// A request, and the answer with its status.
fn http(method: &str, url: &str, headers: &[(&str, &str)], body: Option<&[u8]>) -> (u16, ureq::Response) {
    let mut r = ureq::request(method, url).timeout(PATIENCE);
    for (k, v) in headers {
        r = r.set(k, v);
    }
    match body.map_or_else(|| r.clone().call(), |b| r.clone().send_bytes(b)) {
        Ok(a) | Err(ureq::Error::Status(_, a)) => (a.status(), a),
        Err(e) => panic!("{method} {url}: {e}"),
    }
}

/// `{"ok": …}` or `{"error": …}`, as the wallet and the web desk read them.
fn ask(method: &str, url: &str, body: Option<&Value>) -> Result<Value, String> {
    let bytes = body.map(|b| b.to_string().into_bytes());
    let (status, r) = http(method, url, &[], bytes.as_deref());
    let mut v: Value = serde_json::from_reader(r.into_reader()).unwrap_or_else(|e| panic!("{url}: {e}"));
    match (status, v.get_mut("ok").map(Value::take)) {
        (200, Some(v)) => Ok(v),
        (200, None) => panic!("{url}: {v}"),
        _ => Err(v["error"].as_str().unwrap_or_else(|| panic!("{url}: {status}, {v}")).to_string()),
    }
}

// --- The network ---

/// The processes of a network, and who watches it from its start to its end ([`solana_squared_node::watch`]). It is told what a test does to a node.
struct Held {
    of: LocalnetHandle,
    watcher: Option<Watcher>,
}

impl std::ops::Deref for Held {
    type Target = LocalnetHandle;

    fn deref(&self) -> &LocalnetHandle {
        &self.of
    }
}

impl Held {
    fn new(of: LocalnetHandle) -> Held {
        let nodes: Vec<_> = of.processes.iter().filter(|p| p.args[0] == "node").map(|p| (p.name.clone(), p.url.clone())).collect();
        let watcher = Watcher::start(&of.manifest, &nodes, Duration::from_millis(200), None).unwrap();
        Held { of, watcher: Some(watcher) }
    }

    fn say(&self, w: Word) {
        self.watcher.iter().for_each(|x| x.say(&w));
    }

    /// What is no node of the ledger is not watched: a relay, the explorer, a faucet.
    fn is(&self, word: &str, name: &str) {
        if let Ok(w) = format!("{word} {name}").parse() {
            self.say(w);
        }
    }

    fn kill(&self, name: &str) -> Result<(), String> {
        self.is("down", name);
        self.of.kill(name)
    }

    fn stop(&self, name: &str) -> Result<(), String> {
        self.is("down", name);
        self.of.stop(name)
    }

    fn start(&self, name: &str) -> Result<(), String> {
        self.of.start(name)?;
        self.is("up", name);
        Ok(())
    }
}

/// Its processes stop when this is dropped, by the numbers in their pid files. A test fails then when something was not as it has to be at every moment, whatever it asked itself.
struct Net {
    of: Held,
    l1: SolanaRpcL1Client,
    gateway: String,
    sequencer: String,
    tower: String,
    chain: StepChain,
    inst: Root,
    /// What its nodes send with a message to each other: the token that their files have.
    bearer: String,
    /// Transactions are told apart by it.
    salts: Cell<u64>,
    _dir: tempfile::TempDir,
}

impl Drop for Net {
    fn drop(&mut self) {
        let broken = self.of.watcher.take().map(Watcher::end).and_then(|r| {
            println!("  watched: {}", r.seen);
            r.result().err()
        });
        if std::thread::panicking() || broken.is_some() {
            for p in &self.of.processes {
                let log = std::fs::read(self.of.dir.join("logs").join(format!("{}.log", p.name))).unwrap_or_default();
                let log = String::from_utf8_lossy(&log);
                let lines: Vec<&str> = log.lines().collect();
                eprintln!("--- {}\n{}", p.name, lines[lines.len().saturating_sub(25)..].join("\n"));
            }
        }
        if let Err(e) = self.of.down() {
            eprintln!("the network did not stop: {e}");
        }
        match broken {
            Some(b) if std::thread::panicking() => eprintln!("and while the network ran:\n{b}"),
            Some(b) => panic!("while the network ran:\n{b}"),
            None => {}
        }
    }
}

/// An account as its light proof shows it.
struct Shown {
    account: Account,
    nonce: u64,
    lamports: u64,
}

impl Shown {
    fn holds(&self, asset: u64) -> i128 {
        net(&self.account.holds(), asset)
    }
}

impl Net {
    fn up(execution: L1ExecutionKind) -> Net {
        Self::with(|o| o.execution = execution)
    }

    /// A network on ports that nobody has.
    fn with(change: impl FnOnce(&mut KeygenOptions)) -> Net {
        Self::made(change, |_| ())
    }

    /// And with its files changed by `after` before anything starts.
    fn made(change: impl FnOnce(&mut KeygenOptions), after: impl FnOnce(&GeneratedCluster)) -> Net {
        let dir = tempfile::Builder::new().prefix("solana-squared-net-").tempdir().unwrap();
        let mut options = KeygenOptions { base_port: free_ports(), explorer: true, ..KeygenOptions::new(dir.path()) };
        change(&mut options);
        // As `keygen` has it: the vault's window is no longer than its lease, and a proof takes a while.
        options.lease_slots = options.lease_slots.max(solana_squared_node::cli::own_lease(&options.execution));
        let made = generate_cluster_configs(&options).unwrap();
        for path in made.committee.iter().chain(&made.provers).chain([&made.sequencer, &made.watchtower, &made.light_client]) {
            let c = RoleConfig::load(path).unwrap();
            RoleConfig { poll_interval_ms: 50, ..c }.save(path).unwrap();
        }
        after(&made);
        let program = if made.manifest.custody.is_some() { custody_program() } else { vault_program() };
        let options = LocalnetOptions { program: Some(program), binary: Some(env!("CARGO_BIN_EXE_solana-squared").into()), ..LocalnetOptions::new(dir.path()) };
        Self::of(localnet_up(&options).unwrap(), dir)
    }

    /// The network that runs in `dir`.
    fn of(of: LocalnetHandle, dir: tempfile::TempDir) -> Net {
        let m = &of.manifest;
        let l1 = SolanaRpcL1Client::from_manifest(m, Some(&of.dir.join("keys/payer.key")), None).unwrap();
        let chain = m.step_chain().unwrap();
        let url = |s: &str| s.trim_end_matches('/').to_string();
        let (gateway, sequencer, tower) = (url(&m.light_client_url), url(&m.sequencer_url), url(&m.watchtower_urls[0]));
        let bearer = format!("Bearer {}", RoleConfig::load(of.dir.join("sequencer.toml")).unwrap().auth_token.expect("the nodes have a token"));
        Net { gateway, sequencer, tower, l1, inst: chain.instance(), chain, bearer, salts: Cell::new(0), of: Held::new(of), _dir: dir }
    }

    fn m(&self) -> &NetworkManifest {
        &self.of.manifest
    }

    fn vault(&self) -> [u8; 32] {
        self.m().vault_address().unwrap()
    }

    fn see(&self) -> L1VaultSnapshot {
        self.l1.observe_vault().unwrap()
    }

    fn key(&self, name: &str) -> SigningKey {
        load_ed25519_signing_key(self.of.dir.join("keys").join(name)).unwrap()
    }

    fn salt(&self) -> Root {
        self.salts.set(self.salts.get() + 1);
        [self.salts.get(), 0xe2e, 0, 0]
    }

    fn status(&self) -> Value {
        ask("GET", &format!("{}/status", self.sequencer), None).unwrap()
    }

    fn post(&self, path: &str, body: &Value) -> Result<Value, String> {
        ask("POST", &format!("{}{path}", self.gateway), Some(body))
    }

    /// Wait until every batch there is settled on L1 and known at the gateway, and no deposit waits: the number of the next batch and
    /// its slot.
    fn still(&self) -> (u64, u64) {
        let begun = Instant::now();
        loop {
            let (s, l1) = (self.status(), self.see());
            let next = num(&s["next_seq"]);
            // L1 can settle before the gateway applies the newly certified batch.
            let seen = match ask("GET", &format!("{}/state", self.gateway), None) {
                Ok(v) => Some(num(&v["batches"])),
                Err(e) if e == "it does not have the state of this ledger yet: ask again" => None,
                Err(e) => panic!("gateway state: {e}"),
            };
            if l1.seq == next && l1.inbox == l1.deposits_total_count && seen == Some(next) {
                return (next, num(&s["next_slot"]));
            }
            // What it waits for is said by the sequencer, and what each proof took is in the provers' logs.
            let waits = || format!("batch {next} is next, L1 has {} and the gateway {seen:?}; {} of {} entries are taken in; it waits for {}, proves {} and joins {}", l1.seq, l1.inbox, l1.deposits_total_count, s["standing"], s["proving"], s["together"]);
            assert!(begun.elapsed() < PATIENCE, "the network to come to rest: not in {PATIENCE:?}: {}", waits());
            std::thread::sleep(Duration::from_millis(40));
        }
    }

    /// Submit what `make` makes for the slot of the next batch, again if the batch went without it, and wait until it is settled.
    #[track_caller]
    fn act(&self, make: impl Fn(u64) -> MempoolAction) -> u64 {
        let mut last = String::new();
        for _ in 0..8 {
            let (_, slot) = self.still();
            match self.post("/submit", &serde_json::to_value(make(slot)).unwrap()) {
                Ok(r) => {
                    let seq = num(&r["seq"]);
                    until("the action's batch to settle", || (self.see().seq > seq).then_some(()));
                    self.still();
                    return seq;
                }
                Err(e) => last = e,
            }
        }
        panic!("the action is refused: {last}");
    }

    /// An action that has to be refused: why. The ledger is as it was.
    #[track_caller]
    fn refused(&self, what: &str, make: impl Fn(u64) -> MempoolAction) -> String {
        let (seq, slot) = self.still();
        let state = self.see().state;
        let Err(why) = self.post("/submit", &serde_json::to_value(make(slot)).unwrap()) else { panic!("accepted: {what}") };
        assert_eq!(self.still().0, seq, "{what}: no batch was made of it");
        assert_eq!(self.see().state, state);
        println!("  refused: {what}: {why}");
        why
    }

    /// The account at `key` as the gateway shows it, checked here as a light client that has only the manifest's first roster.
    #[track_caller]
    fn shown(&self, key: &Root) -> Shown {
        let v = ask("GET", &format!("{}/light/account/{}", self.gateway, hex_of(key)), None).unwrap_or_else(|e| panic!("{}: {e}", hex_of(key)));
        let (bytes, handoff) = (unhex(&v["account_hex"]), self.m().handoff().unwrap());
        let mut rest = &bytes[..];
        let account = Account::read(&mut rest).filter(|_| rest.is_empty()).expect("an account");
        // The header with its certificate and sample, by the wallet's code.
        let package = unhex(&v["package_hex"]);
        let checked = light::verify(&handoff.to_bytes(), &package).unwrap();
        assert_eq!(checked.seq.0, num(&v["seq"]));
        let mut bent = package.clone();
        bent[1 + 60] ^= 1;
        assert!(light::verify(&handoff.to_bytes(), &bent).is_err(), "another header under the same signatures");
        // The account under it, by the engine's, from what a committee member serves.
        let s = self.served(1, num(&v["seq"]));
        assert_eq!(s.header.post_state, checked.post_state.0);
        let opening = AccountOpening::from_bytes(&unhex(&v["opening_hex"])).expect("an opening");
        let p = LightProof { walk: solana_squared_node::terms::read_steps(&unhex(&v["walk_hex"])).expect("hand-overs"), header: s.header, cert: s.cert, availability: s.availability, opening };
        light_verify(&handoff, &p, key, &account).unwrap();
        if let Account::Vk(a) = &account {
            let mut lie = a.clone();
            lie.nonce += 1;
            assert!(light_verify(&handoff, &p, key, &Account::Vk(lie)).is_err(), "another account under the same root");
        }
        Shown { nonce: account.as_vk().map_or(0, |a| a.nonce), lamports: net(&account.holds(), NATIVE) as u64, account }
    }

    /// A published batch, from member `i` itself.
    fn served(&self, i: usize, seq: u64) -> Served {
        let msg = json!({ "from": PeerId::Client(1), "msg": WireMsg::SampleDa { seq, include_full_data: true } });
        let url = format!("{}/peer", self.m().members[i].endpoint.trim_end_matches('/'));
        let answers = until("a member to serve a batch", || {
            let headers = [("Content-Type", "application/json"), ("Authorization", &self.bearer[..])];
            let (status, r) = http("POST", &url, &headers, Some(msg.to_string().as_bytes()));
            let v: Value = serde_json::from_reader(r.into_reader()).unwrap();
            assert_eq!(status, 200, "member {i} refuses to serve batch {seq}: {v}");
            Some(serde_json::from_value::<Vec<WireMsg>>(v["ok"].clone()).unwrap()).filter(|l| !l.is_empty())
        });
        let [WireMsg::PublishDaStrip { header_bytes_hex, cert_wire_hex, availability_wire_hex, data_hex: data, .. }] = &answers[..] else {
            panic!("not one batch: {answers:?}")
        };
        let header: [u8; HEADER_BYTES] = hex::decode(header_bytes_hex).unwrap().try_into().unwrap();
        let cert = hex::decode(cert_wire_hex).unwrap();
        Served {
            header: Header::from_bytes(&header),
            cert: read_op_cert(&mut BinReader::new(&cert)).unwrap(),
            availability: decode_availability(&hex::decode(availability_wire_hex).unwrap()).unwrap(),
            data: hex::decode(data).unwrap(),
        }
    }

    /// Pay an L1 deposit in for `to`, and wait until a batch has it.
    #[track_caller]
    fn deposit(&self, to: &[u8; 32], lamports: u64) {
        self.l1.deposit(lamports, &solana_key(to), None).unwrap();
        self.still();
    }

    /// Everybody whom batch `seq` pays has it on L1, claimed here where nobody has.
    #[track_caller]
    fn paid_out(&self, seq: u64, want: &[([u8; 32], u64)], before: &[u64]) {
        let s = self.served(2, seq);
        let (_, exits) = flows_of(&s.data).unwrap();
        let got: Vec<_> = exits.iter().map(|e| (e.recipient, e.amount)).collect();
        assert_eq!(got, want, "the exits of batch {seq}");
        for (i, (to, n)) in want.iter().enumerate() {
            let has = |l1: &SolanaRpcL1Client| l1.balance(to).unwrap();
            if has(&self.l1) == before[i] {
                let of = |n: u64| {
                    let s = self.served(2, n);
                    Ok((s.header, flows_of(&s.data).unwrap().1))
                };
                let Some(all) = self.l1.settled_with(seq, of).unwrap() else { continue };
                let units = self.l1.execute_action(&L1Action::ClaimExit { first: all.first, index: all.own.start + i, exits: all.exits });
                println!("  L1 pays {n} lamports: {units:?} units");
            }
            assert_eq!(has(&self.l1), before[i] + n);
        }
    }

    fn balances(&self, of: &[[u8; 32]]) -> Vec<u64> {
        of.iter().map(|k| self.l1.balance(k).unwrap()).collect()
    }

    /// What the owner of an account signs of a leg.
    fn leg(&self, tx: &Root, key: &Root, of: &Shown, vk: &Root, after: &Root, moves: Moves, nonce: u64, slot: u64) -> Root {
        let before = step::narrow(&of.account.as_vk().unwrap().commitment).unwrap();
        Claim::Leg { tx: *tx, key: *key, commitment: *after, moves, before, vk: *vk, nonce, slot }.digest(&self.inst).unwrap()
    }

    /// `from` moves lamports to another account here, whose key signs too, or to an address on L1.
    fn transfer(&self, salt: Root, from: &SigningKey, to: To<'_>, lamports: u64, nonce: Option<u64>, slot: u64) -> MempoolAction {
        let sign = |k: &SigningKey, tx: &Root, n: i64, nonce: Option<u64>| {
            let (key, s) = (account_of(k), self.shown(&account_of(k)));
            let m = self.leg(tx, &key, &s, &vk_of(&VkDesc::Signer(addr(k))), &COMMITMENT, Moves::lamports(n), nonce.unwrap_or(s.nonce), slot);
            hex::encode(k.sign(&wide(&m)).to_bytes())
        };
        let (a, n) = (account_of(from), lamports as i64);
        let (tx, second) = match to {
            To::Account(b) => (tx_of(&salt, &[], [a, account_of(b)].into_iter()), Some(b)),
            To::Above(r) => (tx_of(&salt, &[Crossing::value(key_of(&r), lamports)], std::iter::once(a)), None),
        };
        let join = |x: String, y: Option<String>| y.map_or(x.clone(), |y| format!("{x},{y}"));
        MempoolAction::TransferOrExit {
            salt,
            from: a,
            from_new_commitment: COMMITMENT,
            to: second.map(account_of),
            to_new_commitment: second.map(|_| COMMITMENT),
            to_new_vk: None,
            exit_recipient_hex: if let To::Above(r) = to { Some(hex::encode(r)) } else { None },
            lamports,
            asset: NATIVE,
            token_amount: 0,
            fee: 0,
            auth_hex: join(sign(from, &tx, -n, nonce), second.map(|b| sign(b, &tx, n, None))),
            signer_pubkey_hex: Some(join(hex::encode(addr(from)), second.map(|b| hex::encode(addr(b))))),
        }
    }

    fn open_account(&self, k: &SigningKey) {
        self.act(|_| MempoolAction::CreateAccount {
            vk: vk_of(&VkDesc::Signer(addr(k))),
            commitment: COMMITMENT,
            number: 0,
            signer_pubkey_hex: Some(hex::encode(addr(k))),
        });
    }
}

/// The commitment of every account of an Ed25519 key here.
const COMMITMENT: Root = [1, 0, 0, 0];

/// Where the account of an Ed25519 key is.
fn account_of(k: &SigningKey) -> Root {
    home_of(&vk_of(&VkDesc::Signer(addr(k))), None, &COMMITMENT, 0)
}

#[derive(Clone, Copy)]
enum To<'a> {
    Account(&'a SigningKey),
    Above([u8; 32]),
}

struct Served {
    header: Header,
    cert: panzk_zkvm::solana_squared::operator::Certificate,
    availability: panzk_zkvm::solana_squared::batch::Availability,
    data: Vec<u8>,
}

#[path = "multi_node/ports.rs"]
mod ports;
use ports::{block, free_ports};

/// Many that look for ports at once each get their own, and the ports are free.
#[test]
fn the_ports_of_a_network_are_its_own() {
    let mut all = std::thread::scope(|s| {
        let looks: Vec<_> = (0..8).map(|_| s.spawn(|| block(8_000, 20, 96, &["127.0.0.1"]))).collect();
        looks.into_iter().map(|t| t.join().unwrap()).collect::<Vec<_>>()
    });
    assert!(all.iter().all(|b| (0..95).all(|i| std::net::TcpListener::bind(("127.0.0.1", b + i)).is_ok()) && std::net::TcpListener::bind(("127.0.0.1", b + 95)).is_err()));
    all.sort();
    all.dedup();
    assert_eq!(all.len(), 8);
}

// --- The events ---

/// A WebSocket to a node, read on a thread of its own.
struct Events {
    seen: Arc<Mutex<Vec<WsEvent>>>,
}

impl Events {
    fn of(url: &str) -> Events {
        let (seen, host) = (Arc::new(Mutex::new(Vec::new())), url.trim_start_matches("http://").to_string());
        let (ready, open) = std::sync::mpsc::channel();
        let sink = seen.clone();
        std::thread::spawn(move || {
            tokio::runtime::Builder::new_current_thread().enable_all().build().unwrap().block_on(async move {
                let tcp = tokio::net::TcpStream::connect(&host).await.unwrap();
                let (mut ws, answer) = tokio_tungstenite::client_async(format!("ws://{host}/ws"), tcp).await.unwrap();
                ready.send(answer.status().as_u16()).unwrap();
                while let Some(Ok(m)) = ws.next().await {
                    if let Ok(t) = m.to_text()
                        && let Ok(e) = serde_json::from_str(t)
                    {
                        sink.lock().unwrap().push(e);
                    }
                }
            });
        });
        assert_eq!(open.recv_timeout(Duration::from_secs(20)).unwrap(), 101);
        Events { seen }
    }

    #[track_caller]
    fn find<T>(&self, what: &str, f: impl Fn(&WsEvent) -> Option<T>) -> T {
        until(what, || self.seen.lock().unwrap().iter().find_map(&f))
    }
}

// --- Behind relays ---

/// By the relays that the network's manifest names, a wallet has the vault as Solana has it, in an answer that is everybody's, and what it is checked by; and it asks Solana for the rest.
fn solana_is_seen_by_the_relays(n: &Net, alice: &SigningKey) {
    use solana_squared_node::onion::{OnionClient, OnionRequest, OnionRoute};
    let of = NetworkManifest::load(&n.gateway).unwrap();
    let wallet = OnionClient::new(OnionRoute::of(&of).unwrap()).unwrap();
    let through = |post: bool, target: &str, body: Value| -> Value {
        let (status, b) = wallet.call(&OnionRequest { post, target: target.into(), body: if post { body.to_string().into_bytes() } else { vec![] } }).unwrap();
        let v = serde_json::from_slice(&b).unwrap();
        assert_eq!(status, 200, "{target}: {v}");
        v
    };
    let next = n.still().0;
    assert!(next > 0);
    let v = until("the answer to be of the last batch", || Some(through(false, "/v1/oblivious/l1-snapshot", Value::Null)["ok"].take()).filter(|v| num(&v["settled"]) == next));
    let (vault, package) = (unhex(&v["vault_hex"]), unhex(&v["light_hex"]));
    assert_eq!(vault, n.l1.rpc.accounts(&[Pubkey::new_from_array(n.vault())]).unwrap()[0].as_ref().unwrap().data);
    let anchor = of.handoff().unwrap().to_bytes();
    let seen = light::settled(&anchor, &package, &vault).unwrap();
    assert_eq!((seen.settled.0, seen.deposits.0), (next, n.see().deposits_total_count));
    // One batch more, or another state, is not what the committee certified.
    for at in [bridge::V_SEQ, bridge::V_STATE] {
        let mut other = vault.clone();
        other[at] ^= 1;
        assert!(light::settled(&anchor, &package, &other).is_err());
    }
    // It is the same for whoever asks, with relays or without.
    assert_eq!(ask("GET", &format!("{}/v1/oblivious/l1-snapshot", n.gateway), None).unwrap(), v);
    let me = Pubkey::new_from_array(addr(alice));
    let has = through(true, "/solana", json!({ "method": "getBalance", "params": [me.to_string(), { "commitment": "confirmed" }] }));
    assert_eq!(has["result"]["value"].as_u64().unwrap(), n.l1.balance(&addr(alice)).unwrap());
}

// --- What the server refuses ---

fn the_transport_keeps_its_limits(n: &Net) {
    let member = n.m().members[2].endpoint.trim_end_matches('/').to_string();
    let error = |r: ureq::Response| serde_json::from_reader::<_, Value>(r.into_reader()).unwrap()["error"].as_str().map(str::to_owned);
    // Strangers, and web pages, do not speak for peers.
    let poll = json!({ "from": PeerId::Prover(0), "msg": WireMsg::PollProverJob { prover_id: 0, within: None } }).to_string();
    let (typed, wrong) = (("Content-Type", "application/json"), ("Authorization", "Bearer something else"));
    for (headers, status) in [(vec![typed], 401), (vec![typed, wrong], 401), (vec![("Authorization", &n.bearer[..])], 415)] {
        assert_eq!(http("POST", &format!("{}/peer", n.sequencer), &headers, Some(poll.as_bytes())).0, status);
    }
    let tunnel = json!({ "method": "peer_message", "from": PeerId::Prover(0), "msg": WireMsg::PollProverJob { prover_id: 0, within: None } }).to_string();
    let (status, r) = http("POST", &format!("{}/rpc", n.sequencer), &[], Some(tunnel.as_bytes()));
    assert_eq!((status, r.header("Access-Control-Allow-Origin")), (400, Some("*")));
    let (status, r) = http("OPTIONS", &format!("{}/swap", n.gateway), &[("Origin", "https://desk.example")], None);
    assert_eq!((status, r.header("Access-Control-Allow-Methods")), (204, Some("GET, POST, OPTIONS")));
    assert_eq!(http("OPTIONS", &format!("{member}/peer"), &[], None).1.header("Access-Control-Allow-Origin"), None);
    let (status, r) = http("GET", &format!("{}/nothing", n.gateway), &[], None);
    assert_eq!((status, error(r)), (404, Some("no such thing here".into())));
    // A body over the limit is refused by its length, before it is sent; and by its bytes, where it does not say.
    let host = member.trim_start_matches("http://");
    let answer = |head: &str, chunk: Option<&[u8]>| {
        let mut s = TcpStream::connect(host).unwrap();
        s.set_read_timeout(Some(Duration::from_secs(30))).unwrap();
        s.write_all(head.as_bytes()).unwrap();
        if let Some(c) = chunk {
            // It may close before it has read them all.
            for _ in 0..20 {
                if s.write_all(format!("{:x}\r\n", c.len()).as_bytes()).and_then(|()| s.write_all(c)).and_then(|()| s.write_all(b"\r\n")).is_err() {
                    break;
                }
            }
        }
        let mut got = [0; 12];
        s.read_exact(&mut got).map(|()| String::from_utf8_lossy(&got).into_owned())
    };
    let head = |more: &str| format!("POST /submit HTTP/1.1\r\nHost: {host}\r\n{more}\r\n\r\n");
    assert_eq!(answer(&head("Content-Length: 16777217"), None).unwrap(), "HTTP/1.1 413");
    // The refusal may be lost with the connection, when more was on its way.
    if let Ok(a) = answer(&head("Transfer-Encoding: chunked"), Some(&vec![b' '; 1 << 20])) {
        assert_eq!(a, "HTTP/1.1 413");
    }
    let (_, r) = http("GET", &format!("{member}/health"), &[], None);
    let v: Value = serde_json::from_reader(r.into_reader()).unwrap();
    assert_eq!(v, json!({ "ok": { "status": "ready", "role": "committee" } }));
}

// --- 1. Deposits, transfers, sealed orders, exits ---

fn a_sealed_order_is_opened_and_paid(n: &Net, events: &Events, alice: &SigningKey, bob: &SigningKey) {
    let (a, b) = (account_of(alice), account_of(bob));
    n.open_account(alice);
    n.open_account(bob);
    n.deposit(&address_of(&a), 50_000_000);
    n.deposit(&address_of(&b), 7_000_000);
    assert_eq!((n.shown(&a).lamports, n.shown(&b).lamports), (50_000_000, 7_000_000));

    let salt = n.salt();
    let seq = n.act(|slot| n.transfer(salt, alice, To::Account(bob), 1_500_000, None, slot));
    assert_eq!((n.shown(&a).lamports, n.shown(&b).lamports), (48_500_000, 8_500_000));
    events.find("the promise of the transfer", |e| matches!(e, WsEvent::PreconfIssued(r) if r.seq == seq && r.promised).then_some(()));
    let units = events.find("the transfer's batch on L1", |e| if let WsEvent::BatchSettledOnL1 { first_seq, seq: s, units, .. } = e { (*first_seq..=*s).contains(&seq).then_some(*units) } else { None });
    println!("a transfer: batch {seq}, settled for {units} units");
    let salt = n.salt();
    let e = n.refused("a transfer that Bob signs for Alice", |slot| {
        let MempoolAction::TransferOrExit { salt, from, from_new_commitment, to, to_new_commitment, to_new_vk, exit_recipient_hex, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex } =
            n.transfer(salt, alice, To::Account(bob), 1_000, None, slot)
        else {
            unreachable!()
        };
        let auth_hex = auth_hex.split(',').rev().collect::<Vec<_>>().join(",");
        MempoolAction::TransferOrExit { salt, from, from_new_commitment, to, to_new_commitment, to_new_vk, exit_recipient_hex, lamports, asset, token_amount, fee, auth_hex, signer_pubkey_hex }
    });
    assert!(!e.is_empty());

    // A ticket in the next batch, and an order for the one after, sealed to two of the four members.
    n.still();
    let of = num(&n.status()["reservation_seq"]);
    let r = Reservation { payer: addr(alice), signature: alice.sign(&Reservation::message(&n.vault(), of, &addr(alice))).to_bytes() };
    let got = n.post("/submit", &serde_json::to_value(MempoolAction::ReserveBlindTicket { payer_hex: hex::encode(r.payer), signature_hex: hex::encode(r.signature) }).unwrap()).unwrap();
    let (seq, ticket) = (num(&got["seq"]), num(&got["ticket"]) as u32);
    let open = until("the batch the order is for", || {
        let s = n.status();
        (num(&s["next_seq"]) == seq).then(|| num(&s["next_slot"]))
    });
    let m = n.m();
    let com = Committee::new(m.handoff().unwrap(), &m.member_pubkeys().unwrap(), m.ticket_bits, &m.member_registrations().unwrap()).unwrap();
    let keys = ask("GET", &format!("{}/ticket-keys?seq={seq}&round=0&ticket={ticket}", n.gateway), None).unwrap();
    let lane = com.lane(seq, 0);
    assert_eq!(text(&keys["lane_hex"]), hex::encode(lane.bytes()));
    let keys: Vec<_> = keys["keys"].as_array().unwrap().iter().map(|k| decode_ticket_key(&unhex(k)).unwrap()).collect();
    assert_eq!(keys.len(), 4);
    // The keys are checked against the members' registered roots here.
    let access = com.access(&lane, ticket, &keys).unwrap();
    let home = addr(&user(70));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let was = n.balances(&[home]);
    until("Alice's account at rest", || (n.shown(&a).lamports == 48_500_000).then_some(()));
    let me = n.shown(&a);
    let hidden = n.transfer(n.salt(), alice, To::Above(home), 2_000_000, Some(me.nonce + 1), open);
    let ciphertext = blind_seq::seal(&access, &lane, &addr(alice), &blind_payload(&hidden)).unwrap();
    let bits = transfer_bits(1, 1);
    let prices = RoleConfig::load(n.of.dir.join("sequencer.toml")).unwrap().prices.as_prices();
    let pays = blind_fee(&prices, ciphertext.len(), bits, 0).unwrap();
    let fee = blind_fee_message(&n.inst, a, &addr(alice), &COMMITMENT, me.nonce, open, &ciphertext, pays);
    let fee_signature = alice.sign(&fee).to_bytes();
    let mut o = SealedOrder { ticket, payer: addr(alice), ciphertext, bits, tip: 0, fee, fee_signature, void: None, signature: [0; 64] };
    o.signature = alice.sign(&o.digest(&lane)).to_bytes();
    let wire = |o: &SealedOrder| {
        let mut w = BinWriter::new();
        write_sealed_order(&mut w, o);
        serde_json::to_value(MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) }).unwrap()
    };
    // A copy of the ciphertext under Bob's name is refused unread.
    let mut copy = SealedOrder { payer: addr(bob), ..o.clone() };
    copy.fee_signature = bob.sign(&copy.fee).to_bytes();
    copy.signature = bob.sign(&copy.digest(&lane)).to_bytes();
    println!("  refused: a copied order: {}", n.post("/submit", &wire(&copy)).unwrap_err());
    n.post("/submit", &wire(&o)).unwrap();
    let (round, root) = events.find("the lock of the sealed order's batch", |e| match e {
        WsEvent::BlindBatchLocked { seq: s, round, blind_root_hex, tickets } if *s == seq => {
            assert_eq!(tickets, &[ticket]);
            Some((*round, blind_root_hex.clone()))
        }
        _ => None,
    });
    println!("a sealed order: batch {seq} locked in round {round} as {}…, for {pays} lamports", &root[..16]);
    until("the sealed order's batch to settle", || (n.see().seq > seq).then_some(()));
    n.still();
    assert_eq!(n.shown(&a).lamports, 48_500_000 - pays - 2_000_000);
    n.paid_out(seq, &[(home, 2_000_000)], &was);
}

// --- 2. The public pool and the shielded account ---

struct Notes {
    sk: [u8; 32],
    wallet: Wallet,
}

impl Notes {
    fn payee(&self, n: u8) -> Payee {
        self.wallet.address(&self.wallet.index(&[n; 8]))
    }

    /// The notes of a ledger's state that are this wallet's, and the tree they are in.
    fn find(&self, state: &Value) -> (Vec<(u32, Owned)>, SparsePool5Tree) {
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for l in state["of"]["leaves"].as_array().unwrap() {
            tree.insert(unhex(l).try_into().unwrap()).unwrap();
        }
        let mine = state["of"]["records"].as_array().unwrap().iter().flat_map(|r| {
            let fields: std::collections::BTreeSet<&str> = r.as_object().unwrap().keys().map(String::as_str).collect();
            assert_eq!(fields.into_iter().collect::<Vec<_>>(), ["body", "ciphertext", "commitment", "leafIndex", "sealed"], "the wallet reads no other fields");
            let of = NoteRecord {
                kem: Box::new(unhex(&r["ciphertext"]).try_into().unwrap()),
                body: unhex(&r["body"]).try_into().unwrap(),
                cm: unhex(&r["commitment"]).try_into().unwrap(),
            };
            let at = num(&r["leafIndex"]) as u32;
            match r["sealed"].as_str() {
                None => of.open(&self.wallet, &self.sk).into_iter().collect::<Vec<_>>(),
                Some(s) => of.open_payout(&self.wallet, &self.sk, &hex::decode(s).unwrap(), [NATIVE, num(&state["of"]["asset"])]),
            }.into_iter().map(move |o| (at, o)).collect::<Vec<_>>()
        });
        (mine.collect(), tree)
    }
}

fn record(r: &NoteRecord) -> Value {
    json!({ "commitment": hex::encode(r.cm), "leafIndex": "0", "ciphertext": hex::encode(&r.kem[..]), "body": hex::encode(r.body), "sealed": null })
}

fn trades_in_the_open(n: &Net, alice: &SigningKey) {
    let env = PoolEnv::of(n.m()).unwrap().expect("a pool");
    let (a, usd) = (account_of(alice), env.amm.asset);
    let had = n.shown(&a);
    // An order in the open, signed before anybody knows what it is paid.
    let pool = n.shown(&env.pool);
    let ask_ = Ask { sell: false, amount: 4_000_000, least: 1 };
    let order = |slot: u64, least: u64| Order { pool: wide(&env.pool), asset: usd, ask: Ask { least, ..ask_ }, fee: 5_000, until: slot + 5 };
    let act = |slot: u64, least: u64| {
        let o = order(slot, least);
        MempoolAction::FissionOrder {
            owner_key: a,
            signer_pubkey_hex: hex::encode(addr(alice)),
            sell: false,
            amount: o.ask.amount,
            least,
            fee: o.fee,
            until: o.until,
            signature_hex: hex::encode(alice.sign(&o.signed_digest(&n.inst, &a, n.shown(&a).nonce)).to_bytes()),
        }
    };
    n.act(|slot| act(slot, 1));
    let has = n.shown(&a);
    let got = has.holds(usd) - had.holds(usd);
    assert_eq!(has.lamports, had.lamports - 4_000_000 - 5_000);
    assert_eq!(n.shown(&env.pool).holds(usd), pool.holds(usd) - got);
    assert!(got > 0);
    println!("an order in the open: 4,000,000 lamports for {got} units");
    n.refused("an order whose signature is of another limit", |slot| {
        let MempoolAction::FissionOrder { owner_key, signer_pubkey_hex, sell, amount, fee, until, signature_hex, .. } = act(slot, 1) else { unreachable!() };
        MempoolAction::FissionOrder { owner_key, signer_pubkey_hex, sell, amount, least: 2, fee, until, signature_hex }
    });

}

/// An order of the flow curve as a wallet makes it, by what `/network` says: the body of `/swap`, and what comes back of the note.
#[allow(clippy::too_many_arguments)]
fn order(n: &Net, network: &Value, w: &Notes, state: &Value, (at, note): &(u32, Owned), tree: &SparsePool5Tree, side: FlowSide, give: u64, limit_tick: u8, payees: [u8; 2]) -> (Value, DrgPool5Note) {
    let env = PoolEnv::of(n.m()).unwrap().expect("a pool");
    let (flow, scope, venue) = (&network["flow"], amm::scope(&n.inst, &env.notes), amm::flow_venue(&env.shielded));
    let ladder = FlowLadder { base: num(&flow["base"]), step: num(&flow["step"]), size: num(&flow["size"]) };
    let key = FlowEpochKey::from_bytes(&unhex(&flow["epochKey"])).unwrap();
    let gives = if side == FlowSide::Sell { env.amm.asset } else { NATIVE };
    let [to, back] = payees.map(|i| w.payee(i));
    let collateral_per_lot = ladder.collateral(side, limit_tick).unwrap();
    let spec = FlowOrderSpec { side, lot_qty: give / collateral_per_lot, limit_tick };
    let (paid, mut payout) = amm::pay_to(&to, gives, give, &[payees[0]; 32]).unwrap();
    let payee = FlowPayee { money_owner: paid.owner_root, goods_owner: paid.owner_root, salt: paid.salt };
    let cap = KeeperFillCap { venue_id: venue, spec, collateral_per_lot, amount: give, owner: paid.owner_root, salt: [payees[0] ^ 0x33; 24], to: payee };
    let escrow = cap.escrow(&amm::note_asset(NATIVE), &amm::note_asset(env.amm.asset));
    payout.cm = escrow.commitment();
    let (left, change) = amm::pay_to(&back, gives, note.note.amount - give, &[payees[1]; 32]).unwrap();
    let mut salt = left.salt;
    salt[0] ^= 1;
    let none = DrgPool5Note::standard(left.asset_id, 0, left.owner_root, salt);
    let (ct, admission) = solana_squared_node::demo_seed::admitted_order(&env, &key, &cap, n.m().bin_profile()).unwrap();
    let last = num(&state["slot"]) + 40;
    let spend = Spending::new(scope, flow_order_binding(&scope, &venue, last, &ct), note, *at, tree, [escrow, left, none], 0).unwrap().prove_for(n.m().bin_profile(), [payees[0]; 32], env.shielded.on_l1()).unwrap();
    let body = json!({
        "venueId": hex::encode(venue), "until": last.to_string(), "spend": hex::encode(spend.to_bytes()), "flowCiphertext": hex::encode(ct), "flowAdmit": admission,
        "payout": record(&payout), "change": record(&change), "keeperCap": hex::encode(cap.to_bytes()),
    });
    (body, left)
}

/// Two wallets cross at the gateway: the first order waits, for nobody opens the sum of one, and the second clears both.
fn orders_cross_by_their_sum(n: &Net, network: &Value, w: &Notes, state: &impl Fn() -> Value) {
    let usd = PoolEnv::of(n.m()).unwrap().expect("a pool").amm.asset;
    let sk = [0x43; 32];
    let other = Notes { sk, wallet: Wallet::from_seed(&[0x94; 32], &pool5_pk_prf(&sk)) };
    n.post("/faucet", &json!({ "address": hex::encode(other.payee(1).0) })).unwrap();
    let s = state();
    let of = |w: &Notes, asset: u64| {
        let (mine, tree) = w.find(&s);
        (mine.into_iter().find(|m| m.1.note.asset_id == amm::note_asset(asset)).expect("the faucet's note"), tree)
    };
    let ((buys, tree), (sells, _)) = (of(w, NATIVE), of(&other, usd));
    let t = Instant::now();
    let (buy, left) = order(n, network, w, &s, &buys, &tree, FlowSide::Buy, 1_000_000_000, 80, [2, 3]);
    println!("an order of the flow curve: the owner makes and proves it in {:.2?}, {} bytes", t.elapsed(), buy.to_string().len());
    let (sell, _) = order(n, network, &other, &s, &sells, &tree, FlowSide::Sell, 200_000_000, 50, [2, 3]);
    let mut bent = buy.clone();
    bent["until"] = json!((num(&buy["until"]) + 1).to_string());
    println!("  refused: an order that is good for longer than was proved: {}", n.post("/swap", &bent).unwrap_err());
    assert_eq!(n.post("/swap", &buy).unwrap()["waits"], true);
    let t = Instant::now();
    let sold = n.post("/swap", &sell).unwrap();
    println!("  two orders cleared, proved and certified in {:.2?}; the members sealed and opened their batch's inputs in {} ms, by a clock that ticks every 50", t.elapsed(), n.status()["inputs"]["last_ms"]);
    // Where the members did not seal the batch's inputs in their round, both orders wait for the next one, and the second is told so as the first was.
    until("both orders to be met", || (state()["cleared"]["filled"].as_u64() == Some(2)).then_some(()));
    println!("  refused: the same note again: {}", n.post("/swap", &buy).unwrap_err());
    let has_in = |s: &Value, w: &Notes, asset: u64| w.find(s).0.into_iter().filter(|m| m.1.note.asset_id == amm::note_asset(asset) && m.1.note.amount > 0).map(|m| m.1.note.commitment()).collect::<Vec<_>>();
    let (had, now) = (has_in(&s, &other, NATIVE), state());
    let has = |w: &Notes, asset: u64| has_in(&now, w, asset);
    assert!(has(w, NATIVE).contains(&left.commitment()), "the change is found");
    // One buys and the other sells, and each finds its payment by scanning.
    let paid: Vec<String> = has(&other, NATIVE).iter().filter(|c| !had.contains(c)).map(hex::encode).collect();
    assert!(has(w, usd).len() > 1 && !paid.is_empty() && (sold["waits"] == true || paid.iter().any(|c| c == text(&sold["money"]))), "{sold} {paid:?}");
}

/// A ticket and an envelope under it, by HTTP: the slab is the one that `/network` names, and what holds nothing is opened and says so.
fn an_envelope_is_opened(n: &Net, network: &Value) {
    let v = ask("GET", &format!("{}/ggm/ticket", n.gateway), None).unwrap();
    let (s, at) = (&v["slab"], |x: &Value| x.as_u64().unwrap() as u32);
    let roots: Vec<[u8; 32]> = s["roots"].as_array().unwrap().iter().map(|r| unhex(r).try_into().unwrap()).collect();
    let slab = TicketSlab { seed: unhex(&s["seed"]).try_into().unwrap(), epoch: num(&s["epoch"]), slab_id: at(&s["slab"]), tickets: at(&s["tickets"]), threshold: at(&s["threshold"]), roots };
    assert_eq!(hex::encode(slab.digest()), text(&network["tickets"]));
    let (setup, ticket) = (Setup::new_single_use(slab.seed, slab.roots.len()).unwrap(), at(&v["ticket"]));
    let column = |c: &Value| SingleUseTicketColumn { member: at(&c["member"]) as usize, slab_id: slab.slab_id, ticket_j: ticket, u_bytes: unhex(&c["key"]), path: unhex(&c["path"]).as_chunks::<32>().0.to_vec() };
    let columns: Vec<_> = v["columns"].as_array().unwrap().iter().map(column).collect();
    let keys = verify_all_ticket_columns(&setup, slab.epoch, slab.slab_id, ticket, slab.tickets, &slab.roots, &columns).unwrap();
    let (e, _) = seal_single_use_ticket(&setup, slab.epoch, slab.slab_id, ticket, slab.threshold as usize, &keys, None, b"", &[0x71; 32]).unwrap();
    let act = json!({ "kind": "sealed_gg_envelope", "envelope_wire_hex": hex::encode(e.to_bytes()) });
    assert!(n.post("/submit", &act).unwrap_err().contains("holds nothing"));
    assert!(n.post("/submit", &act).unwrap_err().contains("was used"));
}

/// The wallet's way, at the gateway: two notes from the faucet, an order that crosses another's where the network takes such orders, and an exit.
fn notes_trade_and_leave(n: &Net) {
    let env = PoolEnv::of(n.m()).unwrap().expect("a pool");
    let (usd, l1) = (env.amm.asset, env.shielded.on_l1());
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!((text(&network["vault"]), text(&network["instance"])), (&*hex::encode(n.vault()), &*hex_of(&n.inst)));
    light::anchor(&unhex(&network["anchor"]).try_into().unwrap()).unwrap();
    let sk = [0x41; 32];
    let w = Notes { sk, wallet: Wallet::from_seed(&[0x92; 32], &pool5_pk_prf(&sk)) };
    let state = || ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let paid = n.post("/faucet", &json!({ "address": hex::encode(w.payee(1).0) })).unwrap();
    // The gateway knows the batch when it answers.
    let s = state();
    let (mine, tree) = w.find(&s);
    assert_eq!(mine.iter().map(|m| m.1.note.amount).collect::<Vec<_>>(), [num(&paid["lamports"]), num(&paid["tokens"])]);
    light::verify(&n.m().handoff().unwrap().to_bytes(), &unhex(&s["light"])).unwrap();

    let (inst_scope, profile) = (amm::scope(&n.inst, &env.notes), n.m().bin_profile());
    let give = 1_000_000_000u64;
    let pays = num(&n.post("/quote", &json!({ "sell": false, "amount": give.to_string() })).unwrap()["pays"]);
    assert_eq!(num(&n.post("/quote", &json!({ "sell": false, "amount": give })).unwrap()["pays"]), pays, "a number is as good as a string");
    assert!(!network["flow"].is_null());
    orders_cross_by_their_sum(n, &network, &w, &state);
    if !network["tickets"].is_null() {
        an_envelope_is_opened(n, &network);
    }

    // The largest note that it has not spent leaves for an address on L1: the change of its order, or the faucet's.
    let s = state();
    // A wallet that has read some of the lists asks for the rest, and what it has with it is the whole.
    let rest = ask("GET", &format!("{}/state?leaves=1&spent=2&records=1", n.gateway), None).unwrap();
    for (list, had) in [("leaves", 1), ("spent", 2), ("records", 1)] {
        assert_eq!(rest["of"][list].as_array().unwrap()[..], s["of"][list].as_array().unwrap()[had..], "{list}");
    }
    let (mine, tree) = w.find(&s);
    let (at, note) = *mine.iter().rfind(|m| m.1.note.asset_id == amm::note_asset(NATIVE) && m.1.note.amount > 40_000_000).expect("a note to spend");
    let (home, lamports, fee) = (addr(&user(71)), 30_000_000u64, 5_000u64);
    let left = note.note.amount - lamports - fee;
    let (rest, change) = amm::pay_to(&w.payee(4), NATIVE, left, &[0xa3; 32]).unwrap();
    let made = exit_notes(&note, lamports + fee, (w.payee(4).owner_root(), rest.salt)).unwrap();
    let binding = exit_binding(&inst_scope, &key_of(&home), lamports, fee);
    let spend = Spending::new(inst_scope, binding, &note, at, &tree, made, lamports + fee).unwrap().prove_for(profile, [0x32; 32], l1).unwrap();
    let request = |to: [u8; 32]| {
        json!({ "to": hex::encode(to), "lamports": lamports.to_string(), "fee": fee.to_string(), "spend": hex::encode(spend.to_bytes()), "change": record(&change) })
    };
    println!("  refused: the exit to another address: {}", n.post("/exit", &request([9; 32])).unwrap_err());
    // Before and after, the wallet learns by whole epochs whether its note is spent: it takes the account from its proof, and names no note.
    let spent = || {
        let all = ask("GET", &format!("{}/pool/buckets?from=0&to={}", n.gateway, u64::MAX), None).unwrap();
        let commitment = unhex(&all["account"]["commitment_hex"]);
        let state = amm::View::nullifiers_of(&unhex(&all["notes_hex"]), &key_of(&commitment.try_into().unwrap())).unwrap();
        let epochs: Vec<Vec<[u8; 32]>> = all["buckets"].as_array().unwrap().iter().map(|b| b.as_array().unwrap().iter().map(|x| unhex(x).try_into().unwrap()).collect()).collect();
        let mut w = ObliviousSync::starting(amm::LADDER, num(&all["first_epoch"]));
        w.absorb(&epochs, &state).unwrap();
        w.history(&spend.nullifiers[0]).is_none()
    };
    assert!(!spent());
    let was = n.balances(&[home]);
    let done = n.post("/exit", &request(home)).unwrap();
    assert_eq!(num(&done["lamports"]), lamports);
    assert!(spent());
    let (next, _) = n.still();
    n.paid_out(next - 1, &[(home, lamports)], &was);
}

// --- 3. A private child ---

fn a_private_child_settles(n: &Net, alice: &SigningKey) {
    let env = PoolEnv::of(n.m()).unwrap().expect("a pool");
    let a = account_of(alice);
    let mut kit = private_kit::Kit::new(512);
    let who = kit.user;
    let l3 = Ledger::genesis(kit.genesis(), &[]).unwrap();
    // Its key is of its code, its account's address of the key, and its name of the address.
    let child_at = |id| StepChain { id, profile: n.chain.profile, solana: None, floors: None };
    let child_vk = vk_of(&VkDesc::PrivateStep(child_at([0; 50]).code(&World::default()).unwrap()));
    let child_key = home_of(&child_vk, None, &l3.root(), 0);
    let child = child_at(n.chain.child_id(&wide(&child_key)));
    let inner = child.instance();
    n.act(|_| MempoolAction::CreateAccount { vk: child_vk, commitment: l3.root(), number: 0, signer_pubkey_hex: None });

    let wire = |l: private_l3::PrivateLeg| {
        let mut w = BinWriter::new();
        write_claim_proof(&mut w, &Proof::PrivateStep(Box::new(l))).unwrap();
        hex::encode(w.finish())
    };
    // Alice pays into the child, for its user.
    let paid_in = vec![panzk_zkvm::solana_squared::Deposit::value(2_000_000, wide(&who)).crossing().unwrap()];
    let mut c = Batch::new(inner, &l3);
    c.deposit(who, 2_000_000).unwrap();
    let (salt, order) = (private_l3::settle_salt(&paid_in, 1), vec![a, child_key]);
    let tx = tx_of(&salt, &[], order.iter().copied());
    let (leg, l3) = private_l3::prove(&child, 0, c, 0, &[], paid_in, vec![], 1, Opening { exits: vec![], keys: order }, [21; 32]).unwrap();
    let leg = wire(leg);
    let had = n.shown(&a).lamports;
    n.act(|slot| {
        let s = n.shown(&a);
        let m = n.leg(&tx, &a, &s, &vk_of(&VkDesc::Signer(addr(alice))), &COMMITMENT, Moves::lamports(-2_000_000), s.nonce, slot);
        MempoolAction::PrivateL3Settle {
            child_account: child_key,
            funder_account: Some(a),
            funder_auth_hex: Some(hex::encode(alice.sign(&wide(&m)).to_bytes())),
            funder_signer_pubkey_hex: Some(hex::encode(addr(alice))),
            private_leg_wire_hex: leg.clone(),
        }
    });
    assert_eq!((n.shown(&a).lamports, n.shown(&child_key).lamports), (had - 2_000_000, 2_000_000));

    // Inside, the user buys shares of a vault, whose program invokes that of the shares, and buys from the public pool for a shielded note.
    let buyer = [0x43; 32];
    let buy = Buy {
        pool: env.shielded.pool, asset: env.amm.asset, lamports: 600_000, least: 1, fee: 5_000, until: n.still().1 + 50,
        owner: amm::owner_of(&buyer, &[0; 32]), salt: [0x33; 24], shielded: env.notes,
    };
    let mut c = Batch::new(inner, &l3);
    let out = Pays::Order(buy).exit().unwrap();
    let slot = c.ledger().slot;
    let m = kit.message(0, 234_567, 40, &[out]);
    let performed = kit.perform(m.clone(), kit.cost(234_567, &[out])).unwrap();
    kit.enter(&mut c, &m, &performed);
    let t = Instant::now();
    let opening = Opening { exits: vec![], keys: vec![child_key, env.notes, env.pool] };
    let (leg, after) = private_l3::prove(&child, 0, c, slot, &[performed], vec![], vec![Pays::Order(buy)], 2, opening, [22; 32]).unwrap();
    println!("a private child: two sBPF programs, one invoking the other, proved in {:.2?}, {:?} bytes of batch, runs, runtime and host", t.elapsed(), leg.proof_bytes());
    // Nothing of its accounts, program or amounts is in what the parent gets.
    let (words, hidden) = (leg.public_words(), kit.secrets());
    assert!(hidden.iter().all(|w| !words.contains(w)));
    let mut bent = leg.clone();
    bent.runs.swap(0, 1);
    let settle = |leg: String| MempoolAction::PrivateL3Settle {
        child_account: child_key, funder_account: None, funder_auth_hex: None, funder_signer_pubkey_hex: None, private_leg_wire_hex: leg,
    };
    let (good, bent) = (wire(leg), wire(bent));
    n.refused("a child's batch with its runs exchanged", |_| settle(bent.clone()));
    let pool = n.shown(&env.pool).holds(env.amm.asset);
    n.act(|_| settle(good.clone()));
    let c = n.shown(&child_key);
    assert_eq!((c.lamports, step::narrow(&c.account.as_vk().unwrap().commitment)), (2_000_000 - 605_000, Some(after.root())));
    assert!(n.shown(&env.pool).holds(env.amm.asset) < pool, "the pool sold to the child");
}

// --- 4. A treasury that replaces its key ---

fn a_treasury_upgrades_itself(n: &Net) -> (Treasury, Candidates) {
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../target/solana-squared-certs"), PathBuf::from);
    let t = Instant::now();
    let c = Candidates::load(&artifacts(), Some(&kept)).unwrap();
    println!("a treasury: certificates at hand in {:.2?}", t.elapsed());
    let face = interface(&artifacts()).unwrap();
    let floor = face.floor_digest(&c.v1.floor);
    let mut t = Treasury { address: Treasury::home(&floor, &c.v1.circuit, &user(10)), floor, owner: user(10), circuit: c.v1.circuit.clone(), released: 0 };
    let (key, address_hex) = (key_of(&t.address), hex::encode(t.address));
    let owner_pubkey_hex = hex::encode(addr(&t.owner));
    // One member loses its power before the treasury is made, and does not see its circuit admitted.
    n.of.kill("committee-3").unwrap();
    n.act(|_| MempoolAction::TreasuryCreate {
        owner_pubkey_hex: owner_pubkey_hex.clone(),
        floor_hex: hex::encode(floor),
        circuit_code_hex: hex::encode(c.v1.circuit.code()),
        statement_words: c.v1.statement.clone(),
        zolean_cert_hex: hex::encode(&c.v1.cert),
    });
    n.deposit(&t.address, 1_000_000);
    // It is back, and another is gone: the quorum of the first payment needs it.
    n.of.start("committee-3").unwrap();
    n.of.kill("committee-0").unwrap();

    // An update that pays `to`, by the circuit and key the treasury has.
    let pay = |t: &Treasury, to: &[([u8; 32], u64)], slot: u64| {
        let (s, total) = (n.shown(&key), to.iter().map(|p| p.1).sum::<u64>());
        let w = t.witness(&to.iter().map(|p| p.1).collect::<Vec<_>>()).expect("the circuit has such an update");
        let exits: Vec<Crossing> = to.iter().map(|(k, n)| Crossing::value(key_of(k), *n)).collect();
        let tx = tx_of(&[s.nonce, 0, 0, 0], &exits, std::iter::once(key));
        let after = t.released + total;
        let m = n.leg(&tx, &key, &s, &vk_of(&t.desc()), &step::short(&vault::commitment(after)), Moves::lamports(-(total as i64)), s.nonce, slot);
        let p = VaultProof::prove(&t.floor, &t.circuit, &t.owner, t.released, after, &w, &wide(&m), [slot as u8; 32]).unwrap();
        let mut out = BinWriter::new();
        write_claim_proof(&mut out, &p).unwrap();
        let payouts = to.iter().map(|(k, n)| (hex::encode(k), *n)).collect();
        MempoolAction::TreasuryPay { address_hex: address_hex.clone(), payouts, vault_proof_wire_hex: hex::encode(out.finish()), wires: vec![] }
    };
    let people: Vec<[u8; 32]> = (0xa1..=0xa5).map(|n| addr(&user(n))).collect();
    people.iter().for_each(|k| n.l1.airdrop_rpc(k, RENT).unwrap());
    let first = [(people[0], 3_000)];
    let was = n.balances(&people[..1]);
    let seq = n.act(|slot| pay(&t, &first, slot));
    t.released += 3_000;
    n.paid_out(seq, &first, &was);
    n.of.start("committee-0").unwrap();
    let mixed = [(people[1], 5_000), (people[2], 1_234), (people[3], 4_321), (people[4], 2_500)];
    assert!(t.witness(&mixed.map(|p| p.1)).is_err(), "v1 pays one amount and no other");

    let upgrade = |t: &Treasury, next: &panzk_zkvm::vk_refine::CircuitDesc, to: &[u8; 50], shown: Option<(&Vec<u64>, &Vec<u8>)>, by: &SigningKey| {
        let desc = VkDesc::Vault { floor: *to, circuit: next.digest(), owner: addr(&t.owner) };
        let mut now = BinWriter::new();
        write_vk_desc(&mut now, &t.desc()).unwrap();
        let consent = by.sign(&consent_digest(&n.inst, &key, &vk_of(&desc), n.shown(&key).nonce)).to_bytes();
        MempoolAction::TreasuryUpgrade {
            address_hex: address_hex.clone(),
            current_desc_wire_hex: hex::encode(now.finish()),
            next_circuit_code_hex: hex::encode(next.code()),
            next_floor_hex: hex::encode(to),
            owner_pubkey_hex: owner_pubkey_hex.clone(),
            consent_signature_hex: hex::encode(consent),
            statement_words: shown.map(|s| s.0.clone()),
            zolean_cert_hex: shown.map(|s| hex::encode(s.1)),
        }
    };
    let (v2, over) = (Some((&c.v2.statement, &c.v2.cert)), Some((&c.over.statement, &c.over.cert)));
    let lax = face.floor_digest(&c.over.floor);
    n.refused("a circuit one lamport over the floor, with its genuine proof for a larger floor", |_| upgrade(&t, &c.over.circuit, &lax, over, &t.owner));
    n.refused("the same circuit named for this floor, with v2's proof", |_| upgrade(&t, &c.over.circuit, &floor, v2, &t.owner));
    n.refused("v2 without its proof", |_| upgrade(&t, &c.v2.circuit, &floor, None, &t.owner));
    n.refused("v2 with its proof and a thief's consent", |_| upgrade(&t, &c.v2.circuit, &floor, v2, &user(0x7f)));
    let before = n.shown(&key);
    n.act(|_| upgrade(&t, &c.v2.circuit, &floor, v2, &t.owner));
    let old = Treasury { address: t.address, floor, owner: t.owner.clone(), circuit: t.circuit.clone(), released: t.released };
    t.circuit = c.v2.circuit.clone();
    let after = n.shown(&key);
    let (x, y) = (before.account.as_vk().unwrap(), after.account.as_vk().unwrap());
    assert_eq!((x.floor, x.commitment, &x.port), (y.floor, y.commitment, &y.port), "floor, count and balance stay");
    assert_ne!(x.vk, y.vk);
    n.refused("a payment under the key it had", |slot| pay(&old, &[(people[0], 3_000)], slot));
    let was = n.balances(&people[1..]);
    let seq = n.act(|slot| pay(&t, &mixed, slot));
    n.paid_out(seq, &mixed, &was);
    assert_eq!(n.shown(&key).lamports, 1_000_000 - 3_000 - 13_055);
    (t, c)
}

// --- 5. Two promises of one number ---

fn two_promises_cost_the_bond(n: &Net) {
    n.still();
    let (operator, before) = (n.key("operator.key"), n.see());
    assert!(before.bonded >= before.min_bond && !before.convicted);
    let said = |digest: [u8; 32], by: &SigningKey| {
        let p = Preconf { instance: n.vault(), slot: 1 << 30, seq: before.seq + 3, digest };
        json!({ "instance_hex": hex::encode(p.instance), "slot": p.slot, "seq": p.seq, "digest_hex": hex::encode(p.digest), "signature_hex": hex::encode(by.sign(&p.to_bytes()).to_bytes()) })
    };
    let tell = |v: Value| ask("POST", &format!("{}/watchtower/preconf", n.tower), Some(&v));
    // One promise, twice, and one that somebody else signed, convict nobody.
    tell(said([1; 32], &operator)).unwrap();
    tell(said([1; 32], &operator)).unwrap();
    let _ = tell(said([2; 32], &user(200)));
    std::thread::sleep(Duration::from_secs(1));
    assert_eq!((n.see().bonded, n.see().dregg_supply), (before.bonded, before.dregg_supply));
    n.of.say(Word::Conviction);
    tell(said([2; 32], &operator)).unwrap();
    let after = until("the operator to be slashed", || Some(n.see()).filter(|s| s.bonded == 0));
    let (all, finders) = (before.bonded + before.unbonding, before.bonded.div_euclid(10));
    println!("two promises: of a bond of {all}, {} burnt and {} to the finder", before.dregg_supply - after.dregg_supply, after.finder_dregg - before.finder_dregg);
    assert_eq!(after.finder_dregg - before.finder_dregg, finders);
    assert_eq!(before.dregg_supply - after.dregg_supply, all - finders);
}

// --- 5b. An operator that goes around its own sequencer ---

/// Whoever has the operator's place gets the members to lock a batch with an upgrade over the floor in it, proves a batch that makes
/// the upgrade, and asks each member for its signature. A member makes the header again from what it locked, where the upgrade is
/// refused, so it signs the batch without it and no other. This uses up the sequencer's next number: it is the last thing here.
fn members_sign_only_what_they_locked(n: &Net, events: &Events, t: &Treasury, c: &Candidates) {
    let (seq, _) = n.still();
    let m = n.m();
    let com = Committee::new(m.handoff().unwrap(), &m.member_pubkeys().unwrap(), m.ticket_bits, &m.member_registrations().unwrap()).unwrap();
    let to_member = |i: usize, msg: &WireMsg| -> Result<Vec<WireMsg>, String> {
        let url = format!("{}/peer", m.members[i].endpoint.trim_end_matches('/'));
        let headers = [("Content-Type", "application/json"), ("Authorization", &n.bearer[..])];
        let body = json!({ "from": PeerId::Sequencer, "msg": msg }).to_string();
        let (status, r) = http("POST", &url, &headers, Some(body.as_bytes()));
        let v: Value = serde_json::from_reader(r.into_reader()).unwrap();
        if status == 200 { Ok(serde_json::from_value(v["ok"].clone()).unwrap()) } else { Err(v["error"].to_string()) }
    };
    // The state after the last batch, made as a light client that was away makes it: by each batch's script, from the genesis on.
    let scratch = tempfile::tempdir().unwrap();
    let mut env = Env::new(m, None, scratch.path()).unwrap();
    let mut pre = DeskState::genesis(&env, m).unwrap();
    for at in 0..seq {
        let answer = to_member(0, &WireMsg::SampleDa { seq: at, include_full_data: true }).unwrap();
        let [WireMsg::PublishDaStrip { header_bytes_hex, script_hex: Some(s), .. }] = &answer[..] else { panic!("not a batch with its script: {answer:?}") };
        let header = Header::from_bytes(&hex::decode(header_bytes_hex).unwrap().try_into().unwrap());
        pre = again(&mut env, &pre, &Script::from_bytes(&hex::decode(s).unwrap()).unwrap(), &header).unwrap();
    }
    assert_eq!((pre.seq, pre.ledger.commitment().to_vec()), (seq, n.see().state));

    // The upgrade: v2's circuit gives way to one that pays a lamport over the floor, with the owner's consent and v2's genuine proof.
    let (key, next) = (key_of(&t.address), VkDesc::Vault { floor: t.floor, circuit: c.over.circuit.digest(), owner: addr(&t.owner) });
    let nonce = pre.ledger.get(&key).and_then(Account::as_vk).unwrap().nonce;
    let consent = t.owner.sign(&consent_digest(&n.inst, &key, &vk_of(&next), nonce)).to_bytes();
    let mut now = BinWriter::new();
    write_vk_desc(&mut now, &t.desc()).unwrap();
    let action = MempoolAction::TreasuryUpgrade {
        address_hex: hex::encode(t.address),
        current_desc_wire_hex: hex::encode(now.finish()),
        next_circuit_code_hex: hex::encode(c.over.circuit.code()),
        next_floor_hex: hex::encode(t.floor),
        owner_pubkey_hex: hex::encode(addr(&t.owner)),
        consent_signature_hex: hex::encode(consent),
        statement_words: Some(c.v2.statement.clone()),
        zolean_cert_hex: Some(hex::encode(&c.v2.cert)),
    };
    // The members take no slot that their sight of L1's clock has not come to. It is behind by less than one of L1's slots.
    until("the slot after the tip's to begin", || {
        let v = n.see();
        (v.slot_at(v.slot - 1)? > pre.tip.slot).then_some(())
    });
    let public = PublicPart { slot: pre.tip.slot + 1, inbox: pre.ledger.inbox, deposits: vec![], items: vec![action.into()], prices: [1, 1, 1_000], ..PublicPart::default() };

    // Four members lock it in two votes.
    let prev = events.find("the lock before", |e| match e {
        WsEvent::BlindBatchLocked { seq: s, blind_root_hex, .. } if s + 1 == seq => Some(hex::decode(blind_root_hex).unwrap().try_into().unwrap()),
        _ => None,
    });
    let lane = com.lane(seq, 0);
    let (blind, opening) = BlindBatch::new(lane, prev, 0, vec![], vec![], PublicPart::digest(&public.to_bytes())).unwrap();
    let votes = |msg: WireMsg| -> Vec<Vote> {
        (0..4)
            .map(|i| match &to_member(i, &msg).unwrap()[..] {
                [WireMsg::CastVote { vote_wire_hex }] => decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap(),
                other => panic!("member {i} did not vote: {other:?}"),
            })
            .collect()
    };
    let batch_wire_hex = hex::encode(encode_blind_batch(&blind));
    let prevotes = votes(WireMsg::ProposeBlind {
        lane_hex: hex::encode(lane.bytes()),
        batch_wire_hex: batch_wire_hex.clone(),
        availability_wire_hex: hex::encode(encode_availability(&opening)),
        valid_polka_hex: None,
    });
    let polka = Certificate::gather(&com, Ballot { lane: lane.into(), phase: Phase::Prevote, batch: blind.root() }, &prevotes).unwrap();
    let precommits = votes(WireMsg::PolkaReached { polka_cert_hex: hex::encode(encode_blind_cert(&polka).unwrap()) });
    let lock = Certificate::gather(&com, Ballot { phase: Phase::Precommit, ..polka.ballot }, &precommits).unwrap();

    // What was locked, as every honest node reads it: the upgrade is refused and the batch is a tick.
    let honest = assemble(&mut env, &pre, &public, &[], true).unwrap();
    println!("  the locked batch leaves the upgrade out: {}", honest.results[0].as_ref().unwrap_err());
    let settled = |batch: Batch, proofs: Vec<Proof>, at: &Place| {
        let data = batch.published();
        let (zk, after) = batch.prove(m.bin_profile(), [0x55; 32]).unwrap();
        (Settled::new(at, pre.ledger.inbox, &pre.ledger.commitment(), zk, ClaimBundle { proofs, pq: None }, vec![], vec![], data).unwrap(), after)
    };
    let mut b = Batch::new(n.inst, &pre.ledger);
    b.tick();
    b.register(vk_of(&next)).unwrap();
    b.upgrade(key, vk_of(&next), Auth::Claimed).unwrap();
    let shown = Some((c.v2.statement.clone(), c.v2.cert.clone()));
    let (bad, after) = settled(b, vec![Proof::Signed { desc: t.desc(), signature: consent }, Proof::Floor { desc: next.clone(), admission: shown }], &honest.place);
    assert_eq!(after.get(&key).and_then(Account::as_vk).unwrap().vk, wide(&vk_of(&next)), "its own proof is good: only the claim is false");
    let ask = |s: &Settled, after: &DeskState| WireMsg::CertifySettledBatch {
        at_instance_hex: hex::encode(honest.place.instance),
        at_epoch: honest.place.epoch,
        at_seq: seq,
        at_inbox_chain_hex: hex::encode(honest.place.inbox_chain),
        inbox: pre.ledger.inbox,
        pre_state_hex: hex::encode(pre.ledger.commitment()),
        settled_wire_hex: hex::encode(encode_settled_step_batch(s).unwrap()).into(),
        sequencing: Sequencing {
            batch_wire_hex: batch_wire_hex.clone(),
            lock_cert_hex: hex::encode(encode_blind_cert(&lock).unwrap()),
            public_hex: hex::encode(public.to_bytes()),
            ticket_keys: vec![],
            releases: vec![],
            slot_part_hex: None,
            seal: None,
            tickets_hex: vec![],
            after_hex: hex::encode(After::of(after, m.whole_every).0.to_bytes()),
        }.into(),
    };
    let msg = ask(&bad, &DeskState { ledger: after, ..honest.after.clone() });
    for i in 0..4 {
        let why = to_member(i, &msg).unwrap_err();
        assert!(why.contains("not of the batch that was locked"), "member {i}: {why}");
        println!("  member {i} does not sign the upgrade: {why}");
    }
    // The same lock with the batch it is of has all four signatures, so it was the upgrade that had none.
    let good = settled(honest.batch.clone(), honest.proofs.clone(), &honest.place).0;
    assert_eq!(good.header, honest.header);
    let msg = ask(&good, &honest.after);
    for i in 0..4 {
        let [WireMsg::HeaderSignatureReply { member, header_bytes_hex, signature_hex, .. }] = &to_member(i, &msg).unwrap()[..] else { panic!("member {i} does not sign") };
        assert_eq!((*member as usize, header_bytes_hex), (i, &hex::encode(good.header.to_bytes())));
        let signature: [u8; 64] = hex::decode(signature_hex).unwrap().try_into().unwrap();
        assert!(signed_by(&m.member_pubkeys().unwrap()[i], &cert_message(&good.header.digest(&HostKeccak256)), &signature));
    }
}

fn timed<R>(what: &str, f: impl FnOnce() -> R) -> R {
    let t = Instant::now();
    let r = f();
    println!("{what}: {:.2?}\n", t.elapsed());
    r
}

/// The light client passes on what the explorer says: every batch that settled with its transaction on L1, and an account by its history.
fn an_explorer_finds_all_of_it(n: &Net, who: &SigningKey) {
    let look = |path: &str| ask("GET", &format!("{}/explore{path}", n.gateway), None);
    let end = Instant::now() + Duration::from_secs(60);
    let home = loop {
        let v = look("").unwrap();
        if v["behind"] == false && num(&v["settled"]) > 0 && v["settled"] == n.see().seq {
            break v;
        }
        assert!(Instant::now() < end, "the explorer is behind: {v}");
        std::thread::sleep(Duration::from_millis(200));
    };
    let newest = home["newest"].as_array().unwrap();
    assert_eq!(home["batches"], json!(num(&newest[0]["seq"]) + 1));
    for b in newest.iter().filter(|b| num(&b["seq"]) < num(&home["settled"])) {
        assert_eq!((&b["settled"]["seq"], &b["settled"]["by"]), (&b["seq"], &json!("word")), "{b}");
    }
    let hers = look(&format!("/account/{}", hex_of(&account_of(who)))).unwrap();
    let last = &hers["history"][0];
    assert!(num(&hers["times"]) > 1 && last["step"]["items"].to_string().contains(&hex_of(&account_of(who))), "{hers}");
    let batch = look(&format!("/batch/{}", last["seq"])).unwrap();
    assert!(batch["solana"].as_array().unwrap().len() == 1 || last["settled"] == false, "{batch}");
    // What went in names the batch that took it, and a search for its transaction finds that batch.
    let moves = look("/moves").unwrap();
    let paid_in = moves["moves"].as_array().unwrap().iter().find(|m| m["is"] == "in" && m["batch"].is_u64()).expect("a deposit").clone();
    let found = look(&format!("/find/{}", paid_in["signature"].as_str().unwrap())).unwrap();
    assert_eq!((&found["found"]["is"], &found["found"]["seq"]), (&json!("solana"), &paid_in["batch"]));
    assert_eq!(look("/vault").unwrap()["next_batch"], n.see().seq);
    assert!(look("/batch/999999").unwrap_err().contains("no batch"));
}

#[test]
fn nine_processes_run_the_whole_ledger() {
    let t = Instant::now();
    let n = Net::up(L1ExecutionKind::CommitteeFastPath);
    println!("thirteen processes answer after {:.2?}", t.elapsed());
    let pids: std::collections::BTreeSet<i32> = n.of.processes.iter().map(|p| n.of.pid(&p.name).unwrap()).collect();
    assert_eq!((n.of.processes.len(), pids.len()), (13, 13));
    // Each member has its own key and log.
    let logs: std::collections::BTreeSet<PathBuf> = (0..4).map(|i| RoleConfig::load(n.of.dir.join(format!("committee-{i}.toml"))).unwrap().wal_dir).collect();
    let secrets: std::collections::BTreeSet<_> = (0..4).map(|i| load_secret_32(n.of.dir.join(format!("keys/committee-{i}.master.key"))).unwrap()).collect();
    assert_eq!((logs.len(), secrets.len()), (4, 4));
    the_transport_keeps_its_limits(&n);
    let events = Events::of(&n.sequencer);
    let (alice, bob) = (user(60), user(61));
    timed("deposits, transfers and a sealed order", || a_sealed_order_is_opened_and_paid(&n, &events, &alice, &bob));
    timed("a wallet behind two relays", || solana_is_seen_by_the_relays(&n, &alice));
    timed("trades in the open", || trades_in_the_open(&n, &alice));
    timed("trades of notes", || notes_trade_and_leave(&n));
    timed("a private child", || a_private_child_settles(&n, &alice));
    let (treasury, candidates) = timed("a treasury", || a_treasury_upgrades_itself(&n));
    timed("an equivocation", || two_promises_cost_the_bond(&n));
    timed("the explorer", || an_explorer_finds_all_of_it(&n, &alice));
    timed("a corrupt operator", || members_sign_only_what_they_locked(&n, &events, &treasury, &candidates));
}

// --- 5c. An account of a Solana program ---

const COUNTERS: Pubkey = Pubkey::new_from_array([0xC0; 32]);
const SYSTEM: [u8; 32] = [0; 32];

fn writes(k: Pubkey) -> AccountMeta {
    AccountMeta::new(k, false)
}

fn reads(k: Pubkey) -> AccountMeta {
    AccountMeta::new_readonly(k, false)
}

impl Net {
    /// A transaction of anybody's on L1, paid by the first of `by`: the units it took.
    fn on_l1(&self, instructions: &[L1Instruction], by: &[&Keypair]) -> Result<u64, String> {
        let mut all = instructions.to_vec();
        all.push(solana_compute_budget_interface::ComputeBudgetInstruction::set_compute_unit_limit(400_000));
        let m = solana_message::Message::new_with_blockhash(&all, Some(&by[0].pubkey()), &self.l1.rpc.latest_blockhash()?);
        let tx = solana_transaction::versioned::VersionedTransaction::try_new(solana_message::VersionedMessage::Legacy(m), by).map_err(|e| e.to_string())?;
        Ok(self.l1.rpc.submit(&tx)?)
    }

    fn pda(&self, seeds: &[&[u8]]) -> Pubkey {
        Pubkey::find_program_address(seeds, &Pubkey::new_from_array(self.m().program_id().unwrap())).0
    }

    /// The next entry's record in the vault's queue.
    fn entry(&self) -> Pubkey {
        self.pda(&[bridge::DEPOSIT_SEED, &self.vault(), &self.see().deposits_total_count.to_le_bytes()])
    }

    /// The data of the Solana account at `k`, and its number, as the gateway has them.
    fn held(&self, k: &[u8; 32]) -> (u64, Vec<u8>, u64) {
        let (s, v) = (self.shown(&key_of(k)), ask("GET", &format!("{}/light/account/{}", self.gateway, hex_of(&key_of(k))), None).unwrap());
        let (data, owner, number) = (unhex(&v["data_hex"]), unhex(&v["owner_hex"]).try_into().unwrap(), num(&v["number"]));
        let Account::Svm { data: digest, .. } = &s.account else { panic!("not a Solana account") };
        assert_eq!(*digest, wide(&marked(number, &owner, &data)), "the bytes are the ones the light proof is of");
        (s.lamports, data, number)
    }
}

/// A network whose ledger runs the counter's program, and alice, who counts.
struct Counting {
    n: Net,
    chain: Chain,
    alice: SigningKey,
    /// Alice on L1.
    holder: Keypair,
    hers: [u8; 32],
}

/// The lamports of a counter.
const HAS: u64 = 5_000_000;

impl Counting {
    fn up(change: impl FnOnce(&mut KeygenOptions)) -> Self {
        Self::made(change, |_| ())
    }

    fn made(change: impl FnOnce(&mut KeygenOptions), after: impl FnOnce(&GeneratedCluster)) -> Self {
        let elf = std::fs::read(Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"));
        let elf = elf.expect("scripts/emit-all panzk/crossing-counter-sbf");
        let n = Net::made(|o| {
            // The program names the bridge on Solana, so the bridge is there.
            o.program_id = Some([97; 32]);
            o.programs = vec![ProgramEntry { address_hex: hex::encode(COUNTERS), elf_hex: hex::encode(elf) }];
            change(o);
        }, after);
        let (alice, holder) = (user(60), Keypair::new_from_array([60; 32]));
        n.l1.airdrop_rpc(&addr(&alice), 1_000_000_000).unwrap();
        Counting { chain: n.m().solana_chain().unwrap().unwrap(), hers: addr(&alice), alice, holder, n }
    }

    fn counted(&self, n: u64) -> Vec<u8> {
        [&self.hers[..], &n.to_le_bytes()].concat()
    }

    /// The counters' program, on L1.
    fn call(&self, accounts: Vec<AccountMeta>, data: Vec<u8>) -> Result<u64, String> {
        self.n.on_l1(&[L1Instruction { program_id: COUNTERS, accounts, data }], &[&self.holder])
    }

    fn count_there(&self, k: Pubkey, by: u8) -> Result<u64, String> {
        self.call(vec![writes(k), AccountMeta::new_readonly(self.holder.pubkey(), true)], vec![by])
    }

    /// Make a counter on L1, and count to 3.
    fn make(&self, counter: &Keypair) {
        let make = solana_system_interface::instruction::create_account(&self.holder.pubkey(), &counter.pubkey(), HAS, 40, &COUNTERS);
        self.n.on_l1(&[make], &[&self.holder, counter]).unwrap();
        for n in [0, 3] {
            self.count_there(counter.pubkey(), n).unwrap();
        }
    }

    /// The program's address for signing with its bump, a counter's shell, and the bridge.
    fn parts(&self, k: Pubkey) -> (Pubkey, u8, Pubkey, Pubkey) {
        let (signs, bump) = Pubkey::find_program_address(&[SIGNER_SEED], &COUNTERS);
        (signs, bump, self.n.pda(&[SHELL_SEED, k.as_ref()]), Pubkey::new_from_array(self.n.m().program_id().unwrap()))
    }

    /// It leaves L1 by its program's own instruction.
    fn leave(&self, k: Pubkey) -> u64 {
        let (n, (signs, bump, shell, bridge)) = (&self.n, self.parts(k));
        let mover = n.pda(&[MOVER_SEED, &n.vault(), COUNTERS.as_ref()]);
        let (vault, none) = (Pubkey::new_from_array(n.vault()), Pubkey::new_from_array(SYSTEM));
        let accounts = vec![
            writes(k), reads(signs), AccountMeta::new(self.holder.pubkey(), true), writes(shell), writes(vault), reads(mover), writes(n.entry()), reads(none), reads(bridge),
            AccountMeta::new_readonly(self.holder.pubkey(), true),
        ];
        let units = self.call(accounts, [&b"SSQcross"[..], &[0, bump]].concat()).unwrap();
        assert!(self.count_there(k, 1).is_err(), "it is not there");
        units
    }

    /// One that landed is fetched by its program.
    fn fetch(&self, k: Pubkey) -> u64 {
        let (signs, bump, shell, bridge) = self.parts(k);
        // Who landed it paid for its growth, if it grew.
        let payer = Pubkey::new_from_array(self.n.key("payer.key").verifying_key().to_bytes());
        let accounts = vec![writes(k), reads(signs), writes(shell), writes(self.holder.pubkey()), writes(payer), reads(bridge)];
        self.call(accounts, [&b"SSQcross"[..], &[1, bump]].concat()).unwrap()
    }

    /// It is on L1, its program's, at the count `n`, and counts on.
    fn is_there(&self, k: Pubkey, n: u64) {
        let there = || self.n.l1.rpc.accounts(&[k]).unwrap().remove(0).unwrap();
        assert_eq!((there().owner, there().lamports, there().data), (COUNTERS.to_bytes(), HAS, self.counted(n)));
        self.count_there(k, 1).unwrap();
        assert_eq!(there().data, self.counted(n + 1));
    }

    /// The instruction that counts, below.
    fn count(&self, k: Pubkey, by: u8) -> Instruction {
        Instruction { program: COUNTERS.to_bytes(), accounts: vec![(k.to_bytes(), false, true), (self.hers, true, false)], data: vec![by] }
    }

    /// A message for the ledger, told apart by `nonce`, and the action that sends it signed by `by`.
    fn message(&self, nonce: u64, instructions: &[Instruction]) -> Vec<u8> {
        message(&self.chain, nonce, &self.hers, instructions)
    }

    fn send(&self, m: &[u8], by: &SigningKey) -> MempoolAction {
        MempoolAction::Message { message_hex: hex::encode(m), signatures_hex: vec![hex::encode(by.sign(m).to_bytes())] }
    }
}

/// A counter lives on Solana, goes down to the network, is counted there by its own program, on messages sent to the network and through L1's
/// queue, and comes home with the count, where the program counts on. One member of the committee at a
/// time is away meanwhile.
#[test]
fn a_counter_crosses_and_comes_home() {
    let c = Counting::up(|_| ());
    let (n, hers, alice) = (&c.n, c.hers, &c.alice);
    let network = ask("GET", &format!("{}/network", n.gateway), None).unwrap();
    assert_eq!(text(&network["solana"]), hex::encode(c.chain.digest()));
    let counter = Keypair::new_from_array([0xC1; 32]);
    let (k, at) = (counter.pubkey(), counter.pubkey().to_bytes());
    c.make(&counter);
    // What she pays with below, which is hers there as here.
    n.deposit(&hers, 100_000);

    let t = Instant::now();
    let left = c.leave(k);
    n.still();
    println!("the counter leaves L1 for {left} units, and is in a settled batch after {:.2?}", t.elapsed());
    let (lamports, data, number) = n.held(&at);
    assert_eq!((lamports, &data), (HAS, &c.counted(3)));

    // Below: messages for this ledger. A member that is away when the counter changes has the change from the others.
    n.of.kill("committee-3").unwrap();
    let five = c.message(0, &[c.count(k, 5)]);
    let t = Instant::now();
    n.act(|_| c.send(&five, alice));
    println!("a message: from the wallet to a settled batch in {:.2?}", t.elapsed());
    assert_eq!(n.held(&at), (HAS, c.counted(8), number));
    n.refused("the same message again", |_| c.send(&five, alice));
    n.refused("a message with another's signature", |_| c.send(&c.message(1, &[c.count(k, 6)]), &user(61)));
    n.refused("a message the program refuses", |_| c.send(&c.message(2, &[c.count(k, 0)]), alice));
    n.of.start("committee-3").unwrap();
    n.of.kill("committee-0").unwrap();

    // One that alice signs on Solana, by a transaction there.
    let (signs, bump, _, bridge_there) = c.parts(k);
    let post = [&[bridge::POST][..], &20_000u64.to_le_bytes(), &hers, &c.message(3, &[c.count(k, 2)])].concat();
    let (vault, none) = (Pubkey::new_from_array(n.vault()), Pubkey::new_from_array(SYSTEM));
    let accounts = vec![AccountMeta::new(c.holder.pubkey(), true), writes(vault), writes(n.entry()), reads(none), AccountMeta::new_readonly(c.holder.pubkey(), true)];
    let t = Instant::now();
    n.on_l1(&[L1Instruction { program_id: bridge_there, accounts, data: post }], &[&c.holder]).unwrap();
    n.still();
    println!("a message through L1's queue: in a settled batch after {:.2?}", t.elapsed());
    assert_eq!(n.held(&at), (HAS, c.counted(10), number));
    n.of.start("committee-0").unwrap();

    // It leaves the network the way it left Solana.
    let (sys, below) = ((SYSTEM, false, false), (BRIDGE_PROGRAM, false, false));
    let accounts = vec![(at, false, true), (signs.to_bytes(), false, false), (hers, true, true), sys, below, sys, sys, sys, below, (hers, true, true)];
    let leave = Instruction { program: COUNTERS.to_bytes(), accounts, data: [&b"SSQcross"[..], &[0, bump]].concat() };
    let home = marked(number, COUNTERS.as_array(), &c.counted(10));
    let release = Instruction { program: BRIDGE_PROGRAM, accounts: vec![(at, false, true)], data: release_data(HAS, &home) };
    let out = c.message(4, &[leave, release]);
    let t = Instant::now();
    let seq = n.act(|_| c.send(&out, alice));
    println!("the counter leaves the network: settled in {:.2?}", t.elapsed());

    // Whoever has the batch's published data can land it.
    let s = n.served(1, seq);
    let (exits, accounts) = (flows_of(&s.data).unwrap().1, accounts_of(&s.data).unwrap());
    let [(key, is)] = &accounts[..] else { panic!("one account: {accounts:?}") };
    assert_eq!((key, &is.data, exits.len()), (&at, &c.counted(10), 1));
    let landed = n.l1.execute_action(&L1Action::LandAccount { first: s.header.seq, exits, index: 0, owner: is.owner, data: is.data.clone() }).unwrap();
    println!("on Solana: landed for {landed} units, fetched by its program for {}", c.fetch(k));
    c.is_there(k, 10);
}

// --- 6. The end of a vault ---

/// The sequencer and the committee stop for good, with deposits that no batch took and accounts in the last settled ledger. The
/// watchtower freezes the vault when the slots are over, and everything in it goes to whose it is, on what the light client serves.
#[test]
fn a_dead_committee_leaves_nothing_in_the_vault() {
    // L1 runs each batch of this ledger itself, so it can open its state. A pool's account has no holder to escape with: there is none.
    let n = Net::up(L1ExecutionKind::StepLedgerRun);
    assert!(n.m().genesis_pool.is_none());
    let rent = n.see().rent_exempt_minimum;
    assert_eq!(n.see().vault_lamports, rent);
    // Two accounts of one-time keys, one of an Ed25519 key, and one of L1's own, which signs there.
    let keys = [Keys::new([31; 32]), Keys::new([32; 32])];
    let at = keys.each_ref().map(|k| home_of(&k.vk(), None, &COMMITMENT, 0));
    let hashes: [[u8; 32]; 2] = at.map(|k| address_of(&k));
    let (holder, carol) = (user(66), addr(&user(67)));
    for k in &keys {
        n.act(|_| MempoolAction::CreateAccount { vk: k.vk(), commitment: COMMITMENT, number: 0, signer_pubkey_hex: None });
    }
    n.open_account(&holder);
    for (to, amount) in [(hashes[0], 5_000_000), (address_of(&account_of(&holder)), 3_000_000), (carol, 2_000_000)] {
        n.deposit(&to, amount);
    }
    // One pays the other, and somebody on L1: transactions that L1 runs, with their one-time signatures.
    let home = addr(&user(72));
    n.l1.airdrop_rpc(&home, RENT).unwrap();
    let pay = |to: Option<Root>, lamports: u64, slot: u64, salt: Root| {
        let exits: Vec<Crossing> = if to.is_none() { vec![Crossing::value(key_of(&home), lamports)] } else { vec![] };
        let tx = tx_of(&salt, &exits, std::iter::once(at[0]).chain(to));
        let sign = |i: usize, amount: i64| {
            let s = n.shown(&at[i]);
            let m = n.leg(&tx, &at[i], &s, &keys[i].vk(), &COMMITMENT, Moves::lamports(amount), s.nonce, slot);
            hex::encode(keys[i].sign(s.nonce, &m).unwrap().to_bytes())
        };
        let mut auth_hex = sign(0, -(lamports as i64));
        if to.is_some() {
            auth_hex = format!("{auth_hex},{}", sign(1, lamports as i64));
        }
        MempoolAction::TransferOrExit {
            salt, from: at[0], from_new_commitment: COMMITMENT, to, to_new_commitment: to.map(|_| COMMITMENT), to_new_vk: None,
            exit_recipient_hex: to.is_none().then(|| hex::encode(home)), lamports, asset: NATIVE, token_amount: 0, fee: 0, auth_hex, signer_pubkey_hex: None,
        }
    };
    let salt = n.salt();
    n.act(|slot| pay(Some(at[1]), 1_000_000, slot, salt));
    let (salt, was) = (n.salt(), n.balances(&[home]));
    let last = n.act(|slot| pay(None, 1_200_000, slot, salt));
    n.paid_out(last, &[(home, 1_200_000)], &was);
    let in_ledger = 5_000_000 + 3_000_000 + 2_000_000 - 1_200_000;
    assert_eq!(n.see().vault_lamports, rent + in_ledger);

    // The end of them. Three more deposits come in, one with an address for its return.
    n.of.stop("sequencer").unwrap();
    (0..4).for_each(|i| n.of.stop(&format!("committee-{i}")).unwrap());
    let alive = |name: &str| n.of.status().unwrap().into_iter().find(|p| p.name == name).unwrap().alive;
    assert!(!alive("sequencer") && (0..4).all(|i| !alive(&format!("committee-{i}"))) && alive("watchtower") && alive("light-client"));
    let first = n.see().inbox;
    let maker = addr(&user(68));
    n.l1.deposit(2_000_000, &solana_key(&carol), None).unwrap();
    n.l1.deposit(3_000_000, &solana_key(&hashes[0]), Some(maker)).unwrap();
    n.l1.deposit(1_500_000, &solana_key(&home), None).unwrap();
    let s = n.see();
    assert_eq!((s.inbox, s.deposits_total_count, s.vault_lamports), (first, first + 3, rent + in_ledger + 6_500_000));
    let refund = |index: u64, recipient: [u8; 32]| n.l1.execute_action(&L1Action::ReclaimDeposit { index, recipient });
    refund(first, carol).unwrap_err();

    // Not a slot early.
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots / 2).unwrap();
    std::thread::sleep(Duration::from_secs(2));
    assert!(!n.see().frozen);
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots).unwrap();
    until("the watchtower to wind the vault out", || n.see().frozen.then_some(()));
    println!("the watchtower froze the vault in slot {}", n.see().slot);

    for (i, to, amount) in [(1, maker, 3_000_000), (0, carol, 2_000_000), (2, home, 1_500_000)] {
        let was = n.l1.balance(&to).unwrap();
        refund(first + i, to).unwrap();
        // With what the deposit's record held.
        assert!(n.l1.balance(&to).unwrap() >= was + amount);
        refund(first + i, to).unwrap_err();
    }
    assert_eq!(n.see().vault_lamports, rent + in_ledger);

    // What L1 has to be shown of an account: the light client has it, and still answers.
    let shows = |key: &Root, how: &str| unhex(&ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(key)), None).unwrap()["escape"][how]);
    let escape = |key: &Root, recipient: [u8; 32], escape_data: Vec<u8>, signed: Option<[u8; 64]>, run: Option<[u8; 32]>| {
        let message = escape_message(&n.vault(), key, &recipient).to_vec();
        n.l1.execute_action(&L1Action::EscapeAccount {
            place: key[0] as u32,
            recipient,
            escape_data,
            ed25519_consent: signed.map(|s| ((addr(&holder), s, message), vec![])),
            onetime_consent_run: run,
        })
    };
    let homes = [[0xe1; 32], [0xe2; 32], [0xe3; 32]];
    let thief = [0x7e; 32];
    homes.iter().for_each(|k| n.l1.airdrop_rpc(k, RENT).unwrap());
    let was = n.balances(&[carol, homes[0], homes[1], homes[2]]);
    let c = key_of(&carol);
    escape(&c, thief, shows(&c, "self"), None, None).unwrap_err();
    escape(&c, carol, shows(&c, "self"), None, None).unwrap();
    escape(&c, carol, shows(&c, "self"), None, None).unwrap_err();
    let h = account_of(&holder);
    let consent = holder.sign(&escape_message(&n.vault(), &h, &homes[0])).to_bytes();
    escape(&h, thief, shows(&h, "signer"), Some(consent), None).unwrap_err();
    escape(&h, homes[0], shows(&h, "signer"), Some(consent), None).unwrap();
    for i in 0..2 {
        let run = n.l1.record_onetime_escape_consent(40 + i as u64, &at[i], &keys[i], homes[1 + i], &[]).unwrap();
        escape(&at[i], thief, shows(&at[i], "one_time"), None, Some(run)).unwrap_err();
        escape(&at[i], homes[1 + i], shows(&at[i], "one_time"), None, Some(run)).unwrap();
    }
    let now = n.balances(&[carol, homes[0], homes[1], homes[2]]);
    assert_eq!(now.iter().zip(&was).map(|(a, b)| a - b).collect::<Vec<_>>(), [2_000_000, 3_000_000, 2_800_000, 1_000_000]);
    let end = n.see();
    assert_eq!(end.vault_lamports, end.rent_exempt_minimum, "nothing of anybody's is left");
    println!("the vault holds its rent, {} lamports, and nothing else", end.vault_lamports);
}

/// The committee and the sequencer of a network that runs programs stop for good. The watchtower winds the vault out, though it names no ledger: who
/// opened it said that it may end. A counter comes home as it last was below, by what the light client has of it, and counts on; one that no batch
/// took in comes home as it left; a wallet has its lamports. What is left in the vault is its rent and the fees that messages paid.
#[test]
fn a_dead_committee_sends_the_accounts_home() {
    let c = Counting::up(|o| o.pool = false);
    let (n, hers) = (&c.n, c.hers);
    let rent = n.see().rent_exempt_minimum;
    let [below, late] = [0xC1, 0xC2].map(|b| Keypair::new_from_array([b; 32]));
    [&below, &late].into_iter().for_each(|k| c.make(k));
    n.deposit(&hers, 100_000);
    c.leave(below.pubkey());
    n.still();
    let five = c.message(0, &[c.count(below.pubkey(), 5)]);
    n.act(|_| c.send(&five, &c.alice));
    n.still();
    assert_eq!(n.held(&below.pubkey().to_bytes()).1, c.counted(8));
    let purse = n.shown(&key_of(&hers)).lamports;
    let fees = 100_000 - purse;
    assert!(fees > 0);

    n.of.stop("sequencer").unwrap();
    (0..4).for_each(|i| n.of.stop(&format!("committee-{i}")).unwrap());
    let index = n.see().deposits_total_count;
    c.leave(late.pubkey());
    let s = n.see();
    assert_eq!((s.execution, s.vault_lamports), ([0; 32], rent + 100_000 + 2 * HAS));
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots / 2).unwrap();
    std::thread::sleep(Duration::from_secs(2));
    assert!(!n.see().frozen, "not early");
    n.l1.warp_slots_rpc(s.lease_slots + s.wind_slots).unwrap();
    until("the watchtower to wind the vault out", || n.see().frozen.then_some(()));

    let shows = |k: &[u8; 32]| ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&key_of(k))), None).unwrap();
    let (account, v) = (below.pubkey().to_bytes(), shows(&below.pubkey().to_bytes()));
    let land = |data: Vec<u8>| {
        let owner = unhex(&v["owner_hex"]).try_into().unwrap();
        n.l1.execute_action(&L1Action::LandEscaped { account, escape_data: unhex(&v["escape"]["self"]), owner, data })
    };
    land(c.counted(9)).unwrap_err();
    let landed = land(unhex(&v["data_hex"])).unwrap();
    c.fetch(below.pubkey());
    c.is_there(below.pubkey(), 8);
    let back = n.l1.execute_action(&L1Action::ReclaimDeposit { index, recipient: late.pubkey().to_bytes() }).unwrap();
    c.fetch(late.pubkey());
    c.is_there(late.pubkey(), 3);
    let (was, escape_data) = (n.l1.balance(&hers).unwrap(), unhex(&shows(&hers)["escape"]["self"]));
    let place = key_of(&hers)[0] as u32;
    let paid = n.l1.execute_action(&L1Action::EscapeAccount { place, recipient: hers, escape_data, ed25519_consent: None, onetime_consent_run: None }).unwrap();
    assert_eq!(n.l1.balance(&hers).unwrap(), was + purse);
    println!("out of a dead network: a counter for {landed} units, one that no batch took in for {back}, a wallet's lamports for {paid}");
    assert_eq!(n.see().vault_lamports, rent + fees, "the fees are nobody's to take");
}

/// Exercise the same gateway and seeder used by a committee Playground.
#[test]
fn seeded_market_http_gauge_and_bounties() {
    use solana_squared_node::demo_seed::{SeedDemoArgs, seed_demo};
    let n = Net::up(L1ExecutionKind::CommitteeFastPath);
    let mut args = SeedDemoArgs::for_localnet(&n.of.dir);
    args.no_agent = true;
    args.seed_flow_maker = false;
    let report = seed_demo(&args).unwrap().markets;
    assert_eq!((report.autopoietic_venues, report.polytope_covers), (1, 1));
    assert!(report.scoring_dealers > 0 && report.dark_ladder_bins > 0);
    let get = |path| ask("GET", &format!("{}{path}", n.gateway), None).unwrap();
    let markets = get("/markets");
    let claims = get("/claims");
    assert!(claims["claims"].as_array().unwrap().iter().any(|m|
        m["dealer"]["nurbsDensity"].as_array().is_some_and(|v| !v.is_empty())));
    assert_eq!(markets["polytopeCovers"], claims["polytopeCovers"]);
    assert_eq!(markets["darkLadder"]["backed"], true);
    let v = &markets["autopoieticVenues"][0];
    let mut q = json!({"venue": "autopoietic_venue", "address": v["address"]});
    let gauge = n.post("/markets/quote", &q).unwrap();
    assert_eq!(&gauge["venue"], v);
    assert!(gauge["opening"].is_null());
    q["position"] = json!({"epoch": num(&gauge["cohorts"][0]["epoch"]), "shares": 32});
    let out = n.post("/markets/quote", &q).unwrap();
    assert!(num(&out["position"]["claimableReward"]) > 0);
    assert!(num(&out["position"]["claimableFees"]) > 0);
    assert!(num(&out["feeds"][0]["claimable"]) > 0);
    q["tip"] = json!({"feed": 0, "block": num(&out["feeds"][0]["finalizedTip"])});
    let specific = n.post("/markets/quote", &q).unwrap();
    assert_eq!(specific["relayer"]["amount"], specific["feeds"][0]["claimable"]);
    assert_eq!(num(&specific["relayer"]["block"]), num(&q["tip"]["block"]));
    // A stale request must never receive a quote for a different block.
    q["tip"] = json!({"feed": 0, "block": 0});
    assert!(n.post("/markets/quote", &q).is_err());
    q["tip"] = Value::Null;
    q["position"]["shares"] = json!(65);
    assert!(n.post("/markets/quote", &q).is_err());
    let house = solana_squared_node::markets::holding(&addr(&n.key("house.key")), 0);
    let house_account = || ask("GET", &format!("{}/light/account/{}", n.gateway, hex_of(&house)), None).unwrap()["account_hex"].clone();
    let paid = house_account();
    assert!(paid.is_string());
    assert_eq!(seed_demo(&args).unwrap().markets, report);
    let again = get("/markets");
    assert_eq!(again["autopoieticVenues"][0], *v);
    assert_eq!(again["polytopeCovers"], markets["polytopeCovers"]);
    assert_eq!(house_account(), paid);
}
