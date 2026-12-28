// SPDX-License-Identifier: AGPL-3.0-or-later
// Shared by the ledger and journey targets. The light reader uses the test crate's json and engine modules.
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

/// Preserve the assertions on the actual batch result. A 202 cannot
/// satisfy any of them, even when a proxy attaches an ok field.
fn await_swap(base: &str, vault: [u8; 32], body: &Value) -> Result<Value, String> {
    use solana_squared_node::net::swap::{Packet, Observation};
    let mut packet = Packet::new(&vault, body);
    let begun = Instant::now();
    loop {
        match packet.advance(base) {
            Observation::Included { result, .. } => return Ok(result),
            Observation::Rejected(e) => return Err(e),
            Observation::Busy | Observation::Received | Observation::Unknown => {}
        }
        assert!(begun.elapsed() < PATIENCE, "no exact swap result");
        std::thread::sleep(Duration::from_millis(300));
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

/// Key generation can start the parallel pool and bind its caller to one core.
/// The test thread spawns the network and the ledger operators, which inherit
/// that thread's CPU set. Keep it out of the pool even when cores are free.
fn on_keygen_thread<T: Send>(generate: impl FnOnce() -> T + Send) -> T {
    std::thread::scope(|scope| scope.spawn(generate).join().unwrap())
}

#[test]
fn keygen_keeps_the_network_launcher_free() {
    let launcher = std::thread::current().id();
    // Check both sides of a dispatch even on a host too busy to reserve cores.
    let current = || std::thread::current().id();
    let (caller, helper) = on_keygen_thread(|| dsig_field::par::join(current, current));
    assert_ne!(launcher, caller);
    assert_ne!(launcher, helper);
}

impl Net {
    fn up(execution: solana_squared_node::config::KeygenRoom) -> Net {
        Self::with(|o| o.execution = execution)
    }

    /// A network on ports that nobody has.
    fn with(change: impl FnOnce(&mut KeygenOptions)) -> Net {
        Self::made(change, |_| ())
    }

    /// And with its files changed by `after` before anything starts.
    fn made(change: impl FnOnce(&mut KeygenOptions), after: impl FnOnce(&GeneratedCluster)) -> Net {
        Self::with_lease(None, change, after)
    }

    fn with_lease(lease: Option<u64>, change: impl FnOnce(&mut KeygenOptions), after: impl FnOnce(&GeneratedCluster)) -> Net {
        let dir = tempfile::Builder::new().prefix("solana-squared-net-").tempdir().unwrap();
        let mut options = KeygenOptions { base_port: free_ports(), explorer: true, ..KeygenOptions::new(dir.path()) };
        change(&mut options);
        // As `keygen` has it: the vault's window is no longer than its lease, and a proof takes a while.
        options.lease_slots = lease.unwrap_or_else(|| options.lease_slots.max(solana_squared_node::cli::own_lease(&options.producers, options.slot_len)));
        let made = on_keygen_thread(|| generate_cluster_configs(&options)).unwrap();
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
        if path == "/swap" { return await_swap(&self.gateway, self.m().vault_address()?, body); }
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
            availability: decode_availability(availability_wire_hex.as_slice()).unwrap(),
            data: data.as_slice().to_vec(),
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

#[path = "ports.rs"]
mod ports;
use ports::free_ports;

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

include!("swap.rs");

/// An order of the flow curve as a wallet makes it, by what `/network` says: the body of `/swap`, and what comes back of the note.
#[allow(clippy::too_many_arguments)]
fn order(n: &Net, network: &Value, w: &Notes, state: &Value, input: &(u32, Owned), tree: &SparsePool5Tree, side: FlowSide, give: u64, limit_tick: u8, payees: [u8; 2]) -> (Value, DrgPool5Note, KeeperFillCap) {
    order_with_crowd(n, network, w, state, input, tree, side, give, limit_tick, payees, panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd::Private)
}

#[allow(clippy::too_many_arguments)]
fn order_with_crowd(n: &Net, network: &Value, w: &Notes, state: &Value, input: &(u32, Owned), tree: &SparsePool5Tree, side: FlowSide, give: u64, limit_tick: u8, payees: [u8; 2], crowd: panzk_zkvm::solana_squared::shielded_note::FlowOrderCrowd) -> (Value, DrgPool5Note, KeeperFillCap) {
    let flow = &network["flow"];
    let ladder = FlowLadder { base: num(&flow["base"]), step: num(&flow["step"]), size: num(&flow["size"]) };
    let key = FlowEpochKey::from_bytes(&unhex(&flow["epochKey"])).unwrap();
    wallet_swap_with_crowd(n.m(), &key, &ladder, &w.wallet, input, tree, side, give, limit_tick, payees, num(&state["slot"]) + 40, crowd)
}
