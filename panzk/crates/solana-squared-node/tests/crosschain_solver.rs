// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real signing RPC, emitted contracts, a LiteSVM network and a separate
//! solver process. This harness supplies final block checkpoints and acts
//! as the gate's anchor authority. It never signs on behalf of the solver.
//! For the way back it is the sync committee that makes Anvil's blocks final,
//! and the network's own relayer brings them to the ledger.
use std::fs;
use std::path::{Path, PathBuf};
use std::io::{BufRead as _, BufReader, Write as _};
use std::net::TcpListener;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::Wallet;
use dsig_solana_wire::keccak::{HostKeccak256 as H, Keccak256Oracle as _};
use dsig_solana_wire::vault_order::{MAGIC, escrow};
use oblivious_naming::NamingScopeMode;
use panzk_zkvm::solana_squared::named_crosschain_invoice::{NamedCrosschainInvoice, Request, Route};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Spending};
use panzk_zkvm::solana_squared::reverse_order::{Stage, Terms};
use panzk_zkvm::solana_squared::shielded_note::{Hash, Owned, exit_binding, exit_notes, pay_binding};
use panzk_zkvm::solana_squared::step::{Root, tx_of, wide};
use panzk_zkvm::solana_squared::step::claims::key_of;
use serde_json::{Value, json};
use solana_address::Address as Pubkey;
use solana_squared_node::book::{PoolEnv, address_of};
use solana_squared_node::config::NetworkManifest;
use solana_squared_node::chain_heads::{COMMITTEE, HEADER, PERIOD, committee_root, leaf, pair, signing_root, tree};
use solana_squared_node::markets::NotePays;
use solana_squared_node::cli::{LocalnetHandle, LocalnetOptions, localnet_up_with_directory_limit};
use solana_squared_node::crosschain_solver::service::{Config, Contract, Intent, Opening};
use solana_squared_node::l1::{L1Adapter, L1Rpc, SolanaRpcL1Client};
use solana_squared_node::wire::{MempoolAction, PaidNote, ShieldedRecordWire};

#[path = "multi_node/ports.rs"]
mod ports;

struct Process(Child);
impl Drop for Process {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}
struct Net(LocalnetHandle);
impl Drop for Net {
    fn drop(&mut self) { let _ = self.0.down(); }
}

fn wait<T>(what: &str, read: impl FnMut() -> Option<T>) -> T {
    wait_observing(what, read, || None)
}

// Only a job that currently covers the first unsettled, certified batch
// can explain a blocked order. A request without a worker is not a job.
fn proving(s: &Value) -> Option<u64> {
    let next = s["l1_seq"].as_u64()?;
    if s["settled_by"] != "proof" || s["certified_seq"].as_u64()? < next { return None }
    s["proving"].as_array()?.iter().any(|job| {
        job["first"].as_u64().is_some_and(|i| i <= next)
            && job["last"].as_u64().is_some_and(|i| i >= next)
            && job["provers"].as_array().is_some_and(|by| by.iter().any(Value::is_u64))
    }).then_some(next)
}

fn wait_solver<T>(what: &str, m: &NetworkManifest, solver: &mut Process, read: impl FnMut() -> Option<T>) -> T {
    let url = format!("{}/status", m.sequencer_url.trim_end_matches('/'));
    wait_observing(what, read, || {
        if let Some(exit) = solver.0.try_wait().unwrap() { panic!("solver ended during {what}: {exit}") }
        let status = ureq::get(&url).timeout(Duration::from_secs(2)).call().ok()?.into_json::<Value>().ok()?;
        proving(&status["ok"])
    })
}

fn order_budget(observed: Duration) -> Duration {
    (Duration::from_secs(180) + observed).min(Duration::from_secs(20 * 60))
}

fn wait_observing<T>(what: &str, mut read: impl FnMut() -> Option<T>, mut probe: impl FnMut() -> Option<u64>) -> T {
    let start = Instant::now();
    let (mut observed, mut last, mut prior) = (Duration::ZERO, None, None);
    loop {
        if let Some(v) = read() {
            if !observed.is_zero() { eprintln!("{what} after {:.1?}, including {observed:.1?} with a proof active", start.elapsed()); }
            return v
        }
        let elapsed = start.elapsed();
        if last.is_none_or(|at| elapsed.saturating_sub(at) >= Duration::from_secs(5)) {
            let current = probe();
            // Credit only consecutive samples of the same batch, never
            // the worker's self-reported age or time before this wait.
            if let Some(at) = last.filter(|_| current.is_some() && prior == current) {
                observed += elapsed.saturating_sub(at).min(Duration::from_secs(6));
            } else if current != prior {
                eprintln!("{what} after {elapsed:.1?}, active proof {current:?}, previous {prior:?}");
            }
            prior = current;
            last = Some(elapsed);
        }
        assert!(elapsed < order_budget(observed),
            "timed out waiting for {what} after {elapsed:.1?}, including {observed:.1?} with a proof active");
        std::thread::sleep(Duration::from_millis(300));
    }
}

#[test]
fn order_wait_requires_a_worker_at_the_certified_frontier() {
    assert_eq!(order_budget(Duration::ZERO), Duration::from_secs(180));
    assert_eq!(order_budget(Duration::from_secs(100)), Duration::from_secs(280));
    assert_eq!(order_budget(Duration::from_secs(1800)), Duration::from_secs(1200));
    let worker = json!({"first": 2, "last": 2, "provers": [0,1], "for_ms": 87209});
    let mut state = json!({"l1_seq": 2, "certified_seq": 2, "settled_by": "proof", "proving": [worker]});
    assert_eq!(proving(&state), Some(2));
    for (key, bad) in [("certified_seq",json!(1)), ("l1_seq",json!(3)), ("settled_by",json!("unknown")), ("proving",json!([]))] {
        let mut x = state.clone();
        x[key] = bad;
        assert_eq!(proving(&x), None);
    }
    state["proving"][0]["provers"] = json!([]);
    assert_eq!(proving(&state), None);
    state["proving"][0]["provers"] = json!([1]);
    state["proving"][0]["first"] = json!(3);
    assert_eq!(proving(&state), None);
}

fn l1_payer(net: &Net) -> [u8; 32] {
    use solana_signer::Signer as _;
    solana_squared_node::config::load_solana_keypair(&net.0.dir.join("keys/payer.key")).unwrap().pubkey().to_bytes()
}

fn hex(b: &[u8]) -> String { format!("0x{}", hex::encode(b)) }
fn bytes<const N: usize>(v: &Value) -> [u8; N] {
    hex::decode(v.as_str().unwrap().trim_start_matches("0x")).unwrap().try_into().unwrap()
}
fn save(path: &Path, v: &impl serde::Serialize) {
    let tmp = path.with_extension("tmp");
    fs::write(&tmp, serde_json::to_vec(v).unwrap()).unwrap();
    fs::rename(tmp, path).unwrap();
}

fn record(r: &NoteRecord) -> ShieldedRecordWire {
    ShieldedRecordWire {
        commitment_hex: hex::encode(r.cm), leaf_index: 0, ciphertext_hex: hex::encode(&r.kem[..]),
        body_hex: hex::encode(r.body), sealed_hex: None,
    }
}

// --- A beacon chain whose committee makes each of Anvil's blocks final ---

const VALIDATORS: [u8; 32] = [0x4b; 32];
const VERSION: [u8; 4] = [7, 0, 0, 1];
/// The slot that the network begins at, in a period of the made-up chain. Block `n` of Anvil's is in the slot `n` later.
const FIRST: u64 = 1_000 * PERIOD + 320;

struct Committee {
    secrets: Vec<blst::min_pk::SecretKey>,
    json: Value,
    root: [u8; 32],
}

impl Committee {
    fn new() -> Self {
        let secrets: Vec<_> = (0..512u16).map(|i| blst::min_pk::SecretKey::key_gen(&[&[0x3c; 30][..], &i.to_le_bytes()].concat(), &[]).unwrap()).collect();
        let keys: Vec<_> = secrets.iter().map(|s| s.sk_to_pk()).collect();
        let all = blst::min_pk::AggregatePublicKey::aggregate(&keys.iter().collect::<Vec<_>>(), false).unwrap().to_public_key().compress();
        let each: Vec<[u8; 48]> = keys.iter().map(|k| k.compress()).collect();
        let raw: [u8; COMMITTEE] = [each.as_flattened(), &all].concat().try_into().unwrap();
        let json = json!({ "pubkeys": each.iter().map(|k| hex(k)).collect::<Vec<_>>(), "aggregate_pubkey": hex(&all) });
        Committee { secrets, json, root: committee_root(&raw) }
    }

    /// The update by which all of it makes `block` final, in the slot `slot`.
    fn update(&self, slot: u64, block: &[u8; 32]) -> Value {
        let (finalized, raw) = beacon_header(slot, block, &[]);
        let root = tree(vec![leaf(&raw[..8]), leaf(&raw[8..16]), leaf(&raw[16..48]), leaf(&raw[48..80]), leaf(&raw[80..])]);
        let state = [(735, root)];
        let (attested, raw) = beacon_header(slot + 64, &[0xaa; 32], &state);
        let message = signing_root(&raw, &VERSION, &VALIDATORS);
        let each: Vec<_> = self.secrets.iter().map(|k| k.sign(&message, dreggference_sync_bls::DST, &[])).collect();
        let all = blst::min_pk::AggregateSignature::aggregate(&each.iter().collect::<Vec<_>>(), false).unwrap().to_signature();
        json!({ "version": "gloas", "data": {
            "attested_header": attested, "finalized_header": finalized, "finality_branch": way(&state, 735),
            "sync_aggregate": { "sync_committee_bits": hex(&[0xff; 64]), "sync_committee_signature": hex(&all.compress()) }, "signature_slot": (slot + 65).to_string(),
        } })
    }
}

/// A tree that has `leaves` at their indices, and zeros elsewhere: the node at `at`.
fn node(leaves: &[(u64, [u8; 32])], at: u64) -> [u8; 32] {
    match leaves.iter().find(|l| l.0 == at) {
        Some(l) => l.1,
        None if leaves.iter().any(|l| l.0 > at && l.0 >> (l.0.ilog2() - at.ilog2()) == at) => pair(&node(leaves, 2 * at), &node(leaves, 2 * at + 1)),
        None => [0; 32],
    }
}

fn way(leaves: &[(u64, [u8; 32])], mut at: u64) -> Value {
    let mut l = vec![];
    while at > 1 {
        l.push(hex(&node(leaves, at ^ 1)));
        at /= 2;
    }
    l.into()
}

fn beacon_header(slot: u64, block: &[u8; 32], state: &[(u64, [u8; 32])]) -> (Value, [u8; HEADER]) {
    let body = [(2_856, *block)];
    let roots = [[9; 32], node(state, 1), node(&body, 1)];
    let raw = [&slot.to_le_bytes()[..], &7u64.to_le_bytes(), roots.as_flattened()].concat().try_into().unwrap();
    let json = json!({
        "beacon": { "slot": slot.to_string(), "proposer_index": "7", "parent_root": hex(&roots[0]), "state_root": hex(&roots[1]), "body_root": hex(&roots[2]) },
        "execution_block_hash": hex(block), "execution_branch": way(&body, 2_856),
    });
    (json, raw)
}

/// A beacon node on a port of its own, which says of the last block of `evm` that it is final. It ends with this process.
fn beacon(evm: String) -> (String, [u8; 32]) {
    let committee = Committee::new();
    let root = committee.root;
    let l = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", l.local_addr().unwrap());
    std::thread::spawn(move || {
        for c in l.incoming().flatten() {
            let mut r = BufReader::new(&c);
            let mut first = String::new();
            let _ = r.read_line(&mut first);
            let mut line = String::new();
            while r.read_line(&mut line).is_ok_and(|n| n > 2) {
                line.clear();
            }
            let newest = || {
                let v: Value = ureq::post(&evm).send_json(json!({"jsonrpc":"2.0","id":1,"method":"eth_getBlockByNumber","params":["latest",false]})).ok()?.into_json().ok()?;
                let n = u64::from_str_radix(v["result"]["number"].as_str()?.trim_start_matches("0x"), 16).ok()?;
                Some(committee.update(FIRST + n, &bytes(&v["result"]["hash"])).to_string())
            };
            let answer = match first.split(' ').nth(1).and_then(|p| p.rsplit('/').next()) {
                Some("finality_update") => newest(),
                // The period before names who signs in this one.
                Some(p) if p.contains(&format!("start_period={}&", FIRST / PERIOD - 1)) => Some(json!([{ "data": { "next_sync_committee": committee.json } }]).to_string()),
                _ => None,
            };
            let (status, body) = answer.map_or(("404 Not Found", String::new()), |b| ("200 OK", b));
            let _ = write!(&c, "HTTP/1.1 {status}\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len());
        }
    });
    (url, root)
}

fn tool(name: &str) -> PathBuf {
    if let Some(path) = std::env::var_os(name.to_uppercase()) { return path.into() }
    for dir in std::env::split_paths(&std::env::var_os("PATH").unwrap()) {
        if dir.join(name).is_file() { return dir.join(name) }
        if let Ok(path) = dir.join("forge").canonicalize() {
            let candidate = path.with_file_name(name);
            if candidate.is_file() { return candidate }
        }
    }
    name.into()
}

fn code(source: &str, name: &str) -> String {
    if let Some(dir) = std::env::var_os("ORDER_BIN_DIR") {
        return fs::read_to_string(PathBuf::from(dir).join(format!("{name}.bin"))).unwrap();
    }
    // `forge inspect` finds no contract under `test/`, so build the one file and read what it made.
    let out = tempfile::tempdir().unwrap();
    let forge = Command::new(tool("forge")).current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dreggference/evm"))
        .args(["build", source, "--out"]).arg(out.path().join("out")).arg("--cache-path").arg(out.path().join("cache")).output().unwrap();
    assert!(forge.status.success(), "{}", String::from_utf8_lossy(&forge.stderr));
    let made = out.path().join("out").join(Path::new(source).file_name().unwrap()).join(format!("{name}.json"));
    let made: Value = serde_json::from_slice(&fs::read(made).unwrap()).unwrap();
    made["bytecode"]["object"].as_str().unwrap().trim_start_matches("0x").to_owned()
}

#[test]
#[ignore = "needs Anvil, the emitted Solana program and evm-crosschain-deploy"]
fn a_named_order_becomes_sol_and_pays_back_on_base() { round_trip(false); }

#[test]
#[ignore = "needs Anvil, the emitted Solana program and evm-crosschain-deploy"]
fn a_named_token_order_becomes_sol_and_pays_back_on_base() { round_trip(true); }

// Both the cashout and the reverse-order funding spend native lamports.
// Their proof form is selected by the installed notes account, just as
// the receiver selects it in book::fresh_of.
fn order_spend(m: &NetworkManifest, pool: &PoolEnv, spending: &Spending, seed: [u8; 32]) -> amm::Spend {
    let l1 = pool.shielded.on_l1();
    let spend = spending.prove_for(m.bin_profile(), seed, l1).unwrap();
    spend.check_for(&spending.scope, spending.out, &spending.binding, m.bin_profile(), l1)
        .expect("the generated spend must verify for the installed notes account before submission");
    spend
}

#[test]
fn solver_spends_match_the_installed_notes_account() {
    use solana_squared_node::cli::{KeygenOptions, generate_cluster_configs};
    let dir = tempfile::tempdir().unwrap();
    let generated = generate_cluster_configs(&KeygenOptions {
        max_seqs: 1, ticket_bits: 0, no_lattice_tibe: true, ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = &generated.manifest;
    let pool = PoolEnv::of(m).unwrap().unwrap();
    assert!(pool.shielded.on_l1());
    let scope = amm::scope(&m.step_chain().unwrap().instance(), &pool.notes);
    let sk = [4; 32];
    let wallet = Wallet::from_seed(&[3; 32], &pool5_pk_prf(&sk));
    let destination = wallet.address(&wallet.index(&[7; 8]));
    let (note, record) = amm::pay_to(&destination, panzk_zkvm::solana_squared::NATIVE, 30_000_000, &[9; 32]).unwrap();
    let owned = record.open(&wallet, &sk).unwrap();
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
    let (at, _) = tree.insert(note.commitment()).unwrap();
    let out = 20_050_000;
    let (change, _) = amm::pay_to(&destination, panzk_zkvm::solana_squared::NATIVE, owned.note.amount - out, &[21; 32]).unwrap();
    let made = exit_notes(&owned, out, (change.owner_root, change.salt)).unwrap();
    let binding = exit_binding(&scope, &key_of(&[0x51; 32]), 20_000_000, 50_000);
    let spending = Spending::new(scope, binding, &owned, at, &tree, made, out).unwrap();
    let spend = order_spend(m, &pool, &spending, [22; 32]);
    assert!(spend.check_for(&scope, out, &binding, m.bin_profile(), false).is_err());
    assert!(spend.check_for(&scope, out - 1, &binding, m.bin_profile(), true).is_err());
}

fn round_trip(token_order: bool) {
    let tmp = tempfile::tempdir().unwrap();
    let dir = tmp.path();
    let base = ports::free_ports();
    let url = format!("http://127.0.0.1:{}", base + 93);
    let _evm = Process(Command::new(tool("anvil")).args(["--port", &(base + 93).to_string(), "--chain-id", "8453",
        "--hardfork", "osaka", "--gas-limit", "60000000", "--silent"]).stdout(Stdio::null()).spawn().unwrap());
    wait("Anvil", || std::net::TcpStream::connect(("127.0.0.1", base + 93)).ok());
    let rpc = |method: &str, params: Value| -> Value {
        let v: Value = ureq::post(&url).send_json(json!({"jsonrpc":"2.0","id":1,"method":method,"params":params})).unwrap().into_json().unwrap();
        assert!(v["error"].is_null(), "{method}: {}", v["error"]);
        v["result"].clone()
    };
    let users = rpc("eth_accounts", json!([]));
    let (maker, authority, payee, recipient) = (&users[0], &users[1], &users[2], &users[3]);
    let send = |tx: Value| {
        let hash = rpc("eth_sendTransaction", json!([tx]));
        let r = wait("mined transaction", || {
            let receipt = rpc("eth_getTransactionReceipt", json!([hash]));
            (!receipt.is_null()).then_some(receipt)
        });
        assert_eq!(r["status"], "0x1", "{r}");
        r
    };

    let delivery = send(json!({"from":maker,"data":format!("0x{}",code("src/CrosschainOrders.sol", "OrderDelivery"))}))["contractAddress"].clone();
    let delivery = Contract { address: bytes(&delivery), code_hash: H.keccak256(&hex::decode(&rpc("eth_getCode", json!([delivery,"latest"])).as_str().unwrap()[2..]).unwrap()) };
    let (beacon_url, committee) = beacon(url.clone());
    // The local proof for directory setup can take longer than the whole
    // ordinary startup allowance. Keep all order and payout waits separate.
    let net = Net(localnet_up_with_directory_limit(&LocalnetOptions {
        base_port: base, binary: Some(PathBuf::from(env!("CARGO_BIN_EXE_solana-squared"))),
        chains: serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"light":{
            "slot":FIRST,"committee_root_hex":hex::encode(committee),"genesis_validators_root_hex":hex::encode(VALIDATORS),
            "forks":[{"slot":0,"version_hex":hex::encode(VERSION),"layout":"gloas"}],
        }}]})).unwrap(),
        relayer: Some(serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"rpc_url":url,"beacon_url":beacon_url}],"poll_interval_ms":750})).unwrap()),
        ..LocalnetOptions::new(dir.join("net"))
    }, Duration::from_secs(20 * 60)).unwrap());
    let m = &net.0.manifest;
    let l1 = SolanaRpcL1Client::from_manifest(m, None, None).unwrap();
    let (program, genesis, vault) = (m.program_id().unwrap(), m.namespace().unwrap(), m.vault_address().unwrap());
    let pool = PoolEnv::of(m).unwrap().unwrap();
    let notes = pool.notes;
    // The certificate is of a slot of Solana's mainnet, by the voters of its epoch. This ledger is a private one, so the bank hash is of another
    // chain than the record: that the two belong together is what the gate leaves to its authority.
    let deploy = std::env::var_os("EVM_CROSSCHAIN_DEPLOY").unwrap();
    assert!(Command::new(&deploy).arg("certificate").arg(concat!(env!("CARGO_MANIFEST_DIR"), "/../../..")).arg(dir).status().unwrap().success());
    let made = |name: &str| -> Value { serde_json::from_slice(&fs::read(dir.join(name)).unwrap()).unwrap() };
    let (voters, finalize) = (made("voters.json"), made("finalize.json"));
    let slot = finalize["slot"].as_u64().unwrap();
    let emit = |leaf: [u8; 32]| -> Value {
        save(&dir.join("setup.json"), &json!({
            "chainId":8453,"program":hex(&program),"genesis":hex(&genesis),"vault":hex(&vault),
            "salt":hex(&[43;32]),"anchorAuthority":authority,"minSlot":1,"gap":60,"voters":voters,
            "batches":[{"seq":slot,"bankHash":finalize["bankHash"],"leaves":[hex(&leaf)]}]
        }));
        assert!(Command::new(&deploy).arg("emit").arg(dir).status().unwrap().success());
        serde_json::from_slice(&fs::read(dir.join("bundle.json")).unwrap()).unwrap()
    };
    let bundle = emit([1; 32]);
    let contract = |i: usize| {
        let c = &bundle["contracts"][i];
        Contract { address: bytes(&c["address"]), code_hash: bytes(&c["codeHash"]) }
    };
    for c in bundle["contracts"].as_array().unwrap() {
        rpc("anvil_setCode", json!([c["address"],c["runtime"]]));
        for pair in c["storage"].as_array().unwrap() {
            rpc("anvil_setStorageAt", json!([c["address"],pair[0],pair[1]]));
        }
    }
    let (verifier, gate, escrow, certificates) = (contract(1), contract(2), contract(3), contract(5));
    let word = |n: u128| format!("{n:064x}");
    let address = |a: &[u8;20]| format!("{:0>64}", hex::encode(a));
    let (token, escrow) = if token_order {
        let mock = code("test/DreggFiTestHelpers.sol", "MockERC20");
        let name = format!("{}{:0<64}", word(4), hex::encode("Test"));
        let args = [word(96), word(160), word(6), name.clone(), name].concat();
        let token = bytes::<20>(&send(json!({"from":maker,"data":format!("0x{mock}{args}")}))["contractAddress"]);
        let init = code("src/CrosschainOrders.sol", "TokenOrderEscrow");
        // The authority-backed gate has no epoch window. Select the explicit one-hour grace.
        let args = [address(&token), address(&gate.address), hex::encode(program), hex::encode(genesis),
            hex::encode(vault), word(3600), word(u128::from(u64::MAX))].concat();
        let at = send(json!({"from":maker,"data":format!("0x{init}{args}")}))["contractAddress"].clone();
        let runtime = rpc("eth_getCode", json!([at,"latest"]));
        let escrow = Contract { address: bytes(&at), code_hash: H.keccak256(&hex::decode(&runtime.as_str().unwrap()[2..]).unwrap()) };
        let call = |sender: &Value, method: &str, to: &[u8;20]| {
            let selector = hex(&H.keccak256(method.as_bytes())[..4]);
            send(json!({"from":sender, "to":hex(&token), "data":format!("{selector}{}{}",address(to),word(500_000_000))}));
        };
        call(maker, "mint(address,uint256)", &bytes(maker));
        call(maker, "approve(address,uint256)", &escrow.address);
        call(payee, "approve(address,uint256)", &delivery.address);
        (token, escrow)
    } else {
        ([0;20], escrow)
    };
    let balance = |who: &Value| {
        let v = if token_order {
            rpc("eth_call", json!([{"to":hex(&token),"data":format!("0x70a08231{}",address(&bytes(who)))},"latest"]))
        } else { rpc("eth_getBalance", json!([who,"latest"])) };
        u128::from_str_radix(&v.as_str().unwrap()[2..], 16).unwrap()
    };
    let route = Route { src_chain_id: 8453, escrow: escrow.address, gate: gate.address, program, genesis, vault, notes };
    let now = u64::from_str_radix(&rpc("eth_getBlockByNumber", json!(["latest",false]))["timestamp"].as_str().unwrap()[2..],16).unwrap();
    let request = Request {
        name_key: NamingScopeMode::GlobalHandle { handle: "alice".into() }.derive_name_key().unwrap(),
        principal_pin: NamedCrosschainInvoice::principal_pin(&[9;32]), min_record_seq: 1,
        route, token, amount: if token_order { 500_000_000 } else { 500_000_000_000_000_000 }, maker: bytes(maker), lamports: 100_000_000,
        fee: 50_000, back: [11;32], expiry: now + 86400, nullifier: [12;32],
    };
    let sk = [4; 32];
    let wallet = Wallet::from_seed(&[3;32], &pool5_pk_prf(&sk));
    let destination = wallet.address(&wallet.index(&[7;8]));
    let issue = if token_order { NamedCrosschainInvoice::issue_token } else { NamedCrosschainInvoice::issue };
    let bill = issue(request, &destination, &[9;32], &[14;32]).unwrap();
    let plan = *bill.compile(&request, now).unwrap().plan();
    let id = plan.id().unwrap();
    let at = Pubkey::find_program_address(&[MAGIC, &id], &Pubkey::from(program)).0;
    send(json!({"from":maker,"to":hex(&escrow.address),"value":format!("{:#x}",if token_order { 0 } else { request.amount }),"data":hex(&plan.fund_call().unwrap())}));
    let orders = dir.join("orders");
    fs::create_dir(&orders).unwrap();
    let state = dir.join("state");
    let config = dir.join("config.json");
    let checkpoint = || {
        let head = rpc("eth_getBlockByNumber", json!(["latest",false]));
        let cfg = Config {
            network: net.0.dir.join("network.toml"), payer_key: net.0.dir.join("keys/payer.key"),
            orders: orders.clone(), state: state.clone(), chain_id: 8453, signer_rpc: url.clone(), payee: bytes(payee),
            genesis, escrow, gate, verifier, delivery, token, records_wprg: dir.join("records.wprg"),
            vk_digest: bytes(&bundle["records"]["vkDigest"]), max_fee_per_gas: 3_000_000_000,
            max_debit_lamports: 500_000_000, max_landing_fee: 100_000, buy_per_sol: if token_order { 100_000_000 } else { 100_000_000_000_000_000 },
            sell_per_sol: if token_order { 90_000_000 } else { 90_000_000_000_000_000 }, min_spread: 1, extra_lamports: 10_000_000, extra_cost: 0,
            chains: serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"final_blocks_hex":[hex::encode(bytes::<32>(&head["hash"]))]}]})).unwrap(),
            relayer: serde_json::from_value(json!({"ethereum":[{"chain_id":8453,"rpc_url":url}],"poll_interval_ms":750})).unwrap(),
        };
        save(&config, &cfg);
    };
    let start = || Process(Command::new(env!("CARGO_BIN_EXE_crosschain-solver")).arg("--config").arg(&config).spawn().unwrap());
    let order = |batch| Intent::Fill {
        order_data_hex: hex::encode(plan.order_data().unwrap()),
        note: PaidNote { asset: panzk_zkvm::solana_squared::NATIVE, amount: bill.note.amount, owner_hex: hex::encode(bill.note.owner_root), salt_hex: hex::encode(bill.note.salt) },
        record: record(&bill.record), batch,
    };
    checkpoint();
    save(&orders.join("fill.json"), &order(None));
    let before = balance(payee);
    let solver = start();
    let a = wait("final vault record", || l1.rpc.finalized_accounts(&[at]).unwrap().remove(0));
    let outcome = plan.record(&program, &a.owner, &a.data).unwrap();
    assert_eq!(outcome.payee, bytes::<20>(payee));
    let settle = escrow::settle(&plan.terms().unwrap(), &program, &genesis, &at.to_bytes(), &outcome);
    let leaf = H.keccak256(&settle[escrow::FUND_CALL..]);
    let block = &emit(leaf)["records"]["batches"][0];
    let opening = Opening {
        seq: slot, bank_hash: bytes(&block["bankHash"]), anchor: bytes(&block["anchor"]), index: 0,
        siblings: std::array::from_fn(|i| bytes(&block["records"][0]["siblings"][i])),
    };
    save(&orders.join("fill.json"), &order(Some(Box::new(opening))));
    let read_state = || -> Value {
        let v: Value = ureq::get(&format!("{}/state", m.light_client_url)).call().unwrap().into_json().unwrap();
        v["ok"]["of"].clone()
    };
    let cm = hex::encode(bill.note.commitment());
    wait("recipient note", || read_state()["leaves"].as_array()?.iter().any(|l| l == &cm).then_some(()));
    drop(solver);
    assert_eq!(balance(payee), before, "a solver must wait for the authority");
    let mut number = [0; 32];
    number[24..].copy_from_slice(&slot.to_be_bytes());
    let register = [&H.keccak256(b"setAnchor(bytes32,uint64,bytes32,bytes32)")[..4], &bytes::<32>(&block["anchor"]), &number, &bytes::<32>(&block["root"]), &bytes::<32>(&block["bankHash"])].concat();
    let register = json!({"from":authority,"to":hex(&gate.address),"data":hex(&register)});
    let refused = |tx: &Value| {
        let v: Value = match ureq::post(&url).send_json(json!({"jsonrpc":"2.0","id":1,"method":"eth_call","params":[tx,"latest"]})) {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().unwrap(),
            Err(e) => panic!("{e}"),
        };
        v["error"]["message"].as_str().is_some_and(|m| m.contains("revert"))
    };
    // Not even the authority registers an anchor of a bank that no certificate finalized. Anybody brings the certificate.
    assert!(refused(&register), "an anchor without a certificate");
    let r = send(json!({"from":maker,"to":hex(&certificates.address),"data":finalize["data"]}));
    println!("finalize: {} gas", u64::from_str_radix(&r["gasUsed"].as_str().unwrap()[2..], 16).unwrap());
    let mut other = register.clone();
    other["from"] = payee.clone();
    assert!(refused(&other), "an anchor from another than the authority");
    send(register);
    checkpoint();
    let mut solver = start();
    let scope = amm::scope(&m.step_chain().unwrap().instance(), &notes);
    let inst = m.step_chain().unwrap().instance();
    let submit = |action: &MempoolAction| -> Value {
        let v: Value = match ureq::post(&format!("{}/submit", m.light_client_url)).send_json(serde_json::to_value(action).unwrap()) {
            Ok(r) | Err(ureq::Error::Status(_, r)) => r.into_json().unwrap(),
            Err(e) => panic!("{e}"),
        };
        assert!(v["error"].is_null(), "{}", v["error"]);
        v["ok"].clone()
    };
    // Spend `out` of a note once it is in the ledger. The change has a record, by which its owner has the next note.
    let spend = |owned: &Owned, binding: Hash, out: u64, seed: u8| -> (Vec<u8>, ShieldedRecordWire, Owned) {
        let cm = hex::encode(owned.note.commitment());
        let leaves = wait("a note to spend", || read_state()["leaves"].as_array().filter(|l| l.iter().any(|x| x == &cm)).cloned());
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        for v in &leaves { tree.insert(bytes(v)).unwrap(); }
        let index = leaves.iter().position(|l| l == &cm).unwrap() as u32;
        let (change, memo) = amm::pay_to(&destination, panzk_zkvm::solana_squared::NATIVE, owned.note.amount - out, &[seed; 32]).unwrap();
        let made = exit_notes(owned, out, (change.owner_root, change.salt)).unwrap();
        let spending = Spending::new(scope, binding, owned, index, &tree, made, out).unwrap();
        let x = order_spend(m, &pool, &spending, [seed + 1; 32]);
        (x.to_bytes(), record(&memo), memo.open(&wallet, &sk).unwrap())
    };
    let owned = bill.record.open(&wallet, &sk).unwrap();

    // --- Out of the ledger to an address of the owner's ---

    let (to, lamports, fee) = ([0x51; 32], 20_000_000, 50_000);
    let (x, change, owned) = spend(&owned, exit_binding(&scope, &key_of(&to), lamports, fee), lamports + fee, 21);
    save(&orders.join("exit.json"), &Intent::Cashout { to, lamports, fee, spend_wire_hex: hex::encode(&x), change: Some(change) });
    wait("solver reimbursement", || (balance(payee) > before + request.amount / 2).then_some(()));
    let exit_path = state.join(format!("{}.exit", hex::encode(H.keccak256(&x))));
    let seq = wait_solver("published exit journal", m, &mut solver, || fs::read(&exit_path).ok());
    wait_solver("exit paid on Solana", m, &mut solver, || (l1.balance(&to).unwrap() == lamports).then_some(()));
    drop(solver);
    // Drop only the receipt, retaining the pre-submit cursor as if the
    // node's reply had been lost in transit.
    fs::remove_file(&exit_path).unwrap();
    checkpoint();
    let solver = start();
    assert_eq!(wait("exit recovered after restart", || fs::read(&exit_path).ok()), seq);

    // --- Lamports for a payment on the other chain ---

    let time = || u64::from_str_radix(&rpc("eth_getBlockByNumber", json!(["latest",false]))["timestamp"].as_str().unwrap()[2..], 16).unwrap();
    let paid_out: u64 = if token_order { 1_000_000 } else { 1_000_000_000_000_000 };
    let stage = |t: &Terms, s: Stage| {
        let v: Value = ureq::get(&format!("{}/light/account/{}", m.light_client_url, hex::encode(address_of(&t.address())))).call().unwrap().into_json().unwrap();
        v["ok"]["commitment_hex"] == hex::encode(&wide(&t.commitment(s))[..32])
    };
    let lock = |owned: &Owned, lamports: u64, last: u64, i: u8| -> (Terms, PaidNote, ShieldedRecordWire, Owned) {
        let (n, r) = amm::pay_to(&destination, panzk_zkvm::solana_squared::NATIVE, lamports - fee, &[i; 32]).unwrap();
        let t = Terms {
            chain_id: 8453, delivery: delivery.address, recipient: bytes(recipient), asset: token, amount: paid_out.into(), expiry: last, lamports, fee, notes,
            refund: n.commitment(), memo: panzk_zkvm::solana_squared::evm_onboarding::memo_digest(&r.kem[..], &r.body), nonce: [i; 32],
        };
        let salt: Root = [i.into(), 0, 0, 0];
        let tx = tx_of(&salt, &[], [notes, t.address()].into_iter());
        let (x, change, next) = spend(owned, pay_binding(&scope, &tx, lamports + fee), lamports + fee, i + 1);
        let pays = NotePays { spend_wire_hex: hex::encode(x), change: Some(change) };
        submit(&MempoolAction::ReverseOrderFund { terms_hex: hex::encode(t.to_bytes()), salt, pays, fee });
        // The answer is a promise of the sequencer. Whoever pays goes by the certified batch.
        wait("lamports locked in a certified batch", || stage(&t, Stage::Funded).then_some(()));
        let note = PaidNote { asset: panzk_zkvm::solana_squared::NATIVE, amount: n.amount, owner_hex: hex::encode(n.owner_root), salt_hex: hex::encode(n.salt) };
        (t, note, record(&r), next)
    };
    let (kept, _, _, owned) = lock(&owned, 40_000_000, time() + 86_400, 31);
    let initial = balance(recipient);
    let purse = l1.balance(&l1_payer(&net)).unwrap();
    save(&orders.join("deliver.json"), &Intent::Deliver { terms_hex: hex::encode(kept.to_bytes()) });
    let id = hex::encode(kept.order(&inst));
    wait("payment on the other chain", || state.join(format!("{id}.paid")).exists().then_some(()));
    assert_eq!(balance(recipient), initial + u128::from(paid_out));
    // It paid, and died before it collected.
    drop(solver);
    let mut solver = start();
    wait_solver("lamports collected by the receipt", m, &mut solver, || state.join(format!("{id}.collected")).exists().then_some(()));
    assert!(stage(&kept, Stage::Closed));
    assert_eq!(balance(recipient), initial + u128::from(paid_out), "one payment");
    let gained = l1.balance(&l1_payer(&net)).unwrap() - purse;
    assert!(gained > kept.pays().unwrap() - 1_000_000, "the solver has the lamports, less what its transactions cost: {gained}");

    // Nobody pays the second in time, and the lamports go back into its owner's note.
    let (broken, note, told, _) = lock(&owned, 30_000_000, time() + 600, 41);
    save(&orders.join("refund.json"), &Intent::Refund { terms_hex: hex::encode(broken.to_bytes()), note: note.clone(), record: Some(told) });
    std::thread::sleep(Duration::from_secs(5));
    assert!(stage(&broken, Stage::Funded), "no refund while a payment is still in time");
    rpc("evm_increaseTime", json!([1_200]));
    rpc("evm_mine", json!([]));
    wait("refund", || stage(&broken, Stage::Closed).then_some(()));
    let back = hex::encode(broken.refund);
    wait("the refund's note", || read_state()["leaves"].as_array()?.iter().any(|l| l == &back).then_some(()));
    // A solver that comes now does not pay for what is gone.
    save(&orders.join("late.json"), &Intent::Deliver { terms_hex: hex::encode(broken.to_bytes()) });
    std::thread::sleep(Duration::from_secs(5));
    assert_eq!(balance(recipient), initial + u128::from(paid_out));
    drop(solver);
    let height = u64::from_str_radix(&rpc("eth_blockNumber", json!([])).as_str().unwrap()[2..], 16).unwrap();
    let mut calls = Vec::new();
    for n in 1..=height {
        let b = rpc("eth_getBlockByNumber", json!([format!("{n:#x}"),true]));
        for tx in b["transactions"].as_array().unwrap() {
            if &tx["from"] != payee || tx["to"] == hex(&token) { continue }
            let raw = rpc("eth_getRawTransactionByHash", json!([tx["hash"]]));
            let size = (raw.as_str().unwrap().len() - 2) / 2;
            let selector = &tx["input"].as_str().unwrap()[..10];
            println!("{selector} {size} signed bytes");
            assert!(size < 131_072);
            calls.push(selector.to_string());
        }
    }
    let expected = ["stageFront(bytes32,bytes32,bytes,bytes32)", "admitBatch(bytes32,uint64,bytes32,bytes)",
        "proveLeaf(bytes32,bytes32,uint256,bytes32[16])", "settle()", "deliver(bytes32,address,address,uint256,uint64,bytes32)"];
    assert_eq!(calls, expected.map(|s| hex(&H.keccak256(s.as_bytes())[..4])));
    assert_eq!(read_state()["leaves"].as_array().unwrap().iter().filter(|v| *v == &cm).count(), 1);
}
