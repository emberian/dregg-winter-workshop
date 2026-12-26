// SPDX-License-Identifier: AGPL-3.0-or-later
//! A relayer with endpoints in this process, over HTTP.
//!
//! Ethereum's block 26,711,054, the proofs of what the contracts of Base and Robinhood Chain hold for final in it, the headers of those two blocks and a pool of Uniswap's on Base are the
//! mainnets' as they were recorded (`panzk-zkvm/tests/data/rollup_anchors.txt`). The committee that signs that block here is made up, for nobody recorded the one that did. Steps that the
//! mainnet's and Sepolia's own committees signed are checked beside it (`consensus/research/eth`), and the slots of Solana are made up as in [`crate::chains`]' tests.

use std::cell::{Cell, RefCell};
use std::io::{BufRead as _, BufReader, Write as _};
use std::net::TcpListener;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use blst::min_pk::{AggregatePublicKey, AggregateSignature, PublicKey, SecretKey};
use panzk_zkvm::solana_squared::canonical_markets::fixtures::{Solana, items, keccak, text as body_of};
use panzk_zkvm::solana_squared::l2_rollup_finality::{BASE, ROBINHOOD};
use panzk_zkvm::solana_squared::market_rule::{Bits, Path, Read, Stat, Window};
use panzk_zkvm::solana_squared::partition_market::Outcome;

use super::*;
use crate::chain_heads::{ForkConfig, Light, LightConfig, signing_root};
use crate::chains::{ChainsConfig, EthereumConfig, SolanaConfig};
use crate::claims::{ClaimsConfig, Shape};
use crate::markets::tests::Net;
use crate::outcomes::{Asks, Reads, Watch};

const MAINNET: u64 = 1;
const L1: u64 = 26_711_054;
const ON_BASE: u64 = 73_104_360;
const ON_HOOD: u64 = 0x0875_e6cf;
const GENESIS: [u8; 32] = [0x53; 32];
const SLOT: u64 = 482_000_000;
/// A period of the made-up beacon chain, the slot in it that the network begins at, and the root that its committees sign under.
const FROM: u64 = 1_000;
const FIRST: u64 = FROM * PERIOD + 320;
const VALIDATORS: Word = [0x4b; 32];
const VERSION: [u8; 4] = [7, 0, 0, 1];

// --- A beacon chain made up ---

struct Committee {
    secrets: Vec<SecretKey>,
    json: Value,
}

impl Committee {
    fn new(seed: u8) -> Self {
        let secrets: Vec<SecretKey> = (0..512u16).map(|i| SecretKey::key_gen(&[&[seed; 30][..], &i.to_le_bytes()].concat(), &[]).unwrap()).collect();
        let keys: Vec<PublicKey> = secrets.iter().map(SecretKey::sk_to_pk).collect();
        let all = AggregatePublicKey::aggregate(&keys.iter().collect::<Vec<_>>(), false).unwrap().to_public_key();
        let json = json!({ "pubkeys": keys.iter().map(|k| hex0(&k.compress())).collect::<Vec<_>>(), "aggregate_pubkey": hex0(&all.compress()) });
        Committee { secrets, json }
    }

    fn root(&self) -> Word {
        committee_root(&*committee(&self.json).unwrap())
    }

    /// The first `n` of them sign `message`.
    fn sign(&self, message: &Word, n: usize) -> Value {
        let each: Vec<_> = self.secrets[..n].iter().map(|k| k.sign(message, dreggference_sync_bls::DST, &[])).collect();
        let all = AggregateSignature::aggregate(&each.iter().collect::<Vec<_>>(), false).unwrap().to_signature();
        let bits: [u8; 64] = std::array::from_fn(|i| (0..8).filter(|b| 8 * i + b < n).map(|b| 1 << b).sum());
        json!({ "sync_committee_bits": hex0(&bits), "sync_committee_signature": hex0(&all.compress()) })
    }
}

/// A tree that has `leaves` at their indices, and zeros elsewhere: the node at `at`.
fn node(leaves: &[(u64, Word)], at: u64) -> Word {
    match leaves.iter().find(|l| l.0 == at) {
        Some(l) => l.1,
        None if leaves.iter().any(|l| l.0 > at && l.0 >> (l.0.ilog2() - at.ilog2()) == at) => pair(&node(leaves, 2 * at), &node(leaves, 2 * at + 1)),
        None => [0; 32],
    }
}

fn way(leaves: &[(u64, Word)], mut at: u64) -> Value {
    let mut l = vec![];
    while at > 1 {
        l.push(hex0(&node(leaves, at ^ 1)));
        at /= 2;
    }
    l.into()
}

/// A header with the block `block` in its body and `state` in its state: as the beacon node gives it, and its bytes.
fn beacon_header(slot: u64, block: &Word, state: &[(u64, Word)]) -> (Value, [u8; HEADER]) {
    let body = [(2_856, *block)];
    let roots = [[9; 32], node(state, 1), node(&body, 1)];
    let raw = [&slot.to_le_bytes()[..], &7u64.to_le_bytes(), roots.as_flattened()].concat().try_into().unwrap();
    let json = json!({
        "beacon": { "slot": slot.to_string(), "proposer_index": "7", "parent_root": hex0(&roots[0]), "state_root": hex0(&roots[1]), "body_root": hex0(&roots[2]) },
        "execution_block_hash": hex0(block), "execution_branch": way(&body, 2_856),
    });
    (json, raw)
}

/// The update by which `n` keys of `by` make `block`, which the beacon block at `slot` has, final. It names `next` where that is given.
fn update(by: &Committee, n: usize, slot: u64, block: &Word, next: Option<&Committee>) -> Value {
    let (finalized, raw) = beacon_header(slot, block, &[]);
    let root = tree(vec![leaf(&raw[..8]), leaf(&raw[8..16]), leaf(&raw[16..48]), leaf(&raw[48..80]), leaf(&raw[80..])]);
    let state: Vec<(u64, Word)> = std::iter::once((735, root)).chain(next.map(|c| (2_946, c.root()))).collect();
    let (attested, raw) = beacon_header(slot + 64, &[0xaa; 32], &state);
    let mut d = json!({
        "attested_header": attested, "finalized_header": finalized, "finality_branch": way(&state, 735),
        "sync_aggregate": by.sign(&signing_root(&raw, &VERSION, &VALIDATORS), n), "signature_slot": (slot + 65).to_string(),
    });
    if let Some(c) = next {
        d["next_sync_committee"] = c.json.clone();
        d["next_sync_committee_branch"] = way(&state, 2_946);
    }
    json!({ "version": "gloas", "data": d })
}

// --- What was recorded ---

struct Recorded(BTreeMap<String, Vec<Vec<u8>>>);

impl Recorded {
    fn load() -> Self {
        let file = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/tests/data/rollup_anchors.txt");
        let line = |l: &str| {
            let mut parts = l.split(' ');
            (parts.next().unwrap().to_string(), parts.map(|x| hex::decode(x).unwrap()).collect())
        };
        Recorded(std::fs::read_to_string(file).unwrap().lines().map(line).collect())
    }

    fn nodes(&self, name: &str) -> Value {
        self.0[name].iter().map(|n| hex0(n)).collect::<Vec<_>>().into()
    }

    fn one(&self, name: &str) -> &[u8] {
        &self.0[name][0]
    }
}

/// A block as JSON-RPC gives it.
fn block_json(raw: &[u8]) -> Value {
    let first = ["parentHash", "sha3Uncles", "miner", "stateRoot", "transactionsRoot", "receiptsRoot", "logsBloom", "difficulty", "number", "gasLimit", "gasUsed", "timestamp", "extraData", "mixHash", "nonce"];
    let numbers = ["difficulty", "number", "gasLimit", "gasUsed", "timestamp", "baseFeePerGas", "blobGasUsed", "excessBlobGas"];
    let mut v = json!({ "hash": hex0(&keccak(raw)), "transactions": ["0x00"] });
    for (name, field) in first.into_iter().chain(LATER.iter().map(|l| l.0)).zip(items(raw)) {
        let b = body_of(field);
        v[name] = match numbers.contains(&name) {
            true => format!("0x{}", Some(hex::encode(b).trim_start_matches('0')).filter(|s| !s.is_empty()).unwrap_or("0")).into(),
            false => hex0(b).into(),
        };
    }
    v
}

/// The block after `raw`, which leaves the state as it was.
fn child(raw: &[u8]) -> Vec<u8> {
    let mut fields: Vec<Vec<u8>> = items(raw).into_iter().map(<[u8]>::to_vec).collect();
    fields[0] = item(&keccak(raw));
    fields[8] = item(&(L1 + 1).to_be_bytes()[4..]);
    framed(0xc0, &fields.concat())
}

// --- Endpoints ---

/// What the endpoints say, which a test changes.
#[derive(Clone, Default)]
struct Says {
    chain_ids: BTreeMap<String, u64>,
    /// Blocks by the endpoint and their hash or number.
    blocks: BTreeMap<(String, String), Value>,
    /// Paths in tries by the endpoint, the account and the slot; without a slot the account's own.
    proofs: BTreeMap<(String, String, Option<String>), Value>,
    code: Value,
    log: Value,
    /// By the path that is asked.
    files: BTreeMap<String, Vec<u8>>,
    /// Said to everything, in the place of what was asked.
    garbage: Option<Vec<u8>>,
}

impl Says {
    fn block(&mut self, of: &str, v: &Value) {
        for k in ["hash", "number"] {
            self.blocks.insert((of.into(), v[k].as_str().unwrap().into()), v.clone());
        }
    }

    fn call(&self, of: &str, q: &Value) -> Value {
        let p = &q["params"];
        let of = of.to_string();
        match q["method"].as_str().unwrap() {
            "eth_chainId" => format!("{:#x}", self.chain_ids[&of]).into(),
            "eth_getBlockByHash" | "eth_getBlockByNumber" => self.blocks.get(&(of, p[0].as_str().unwrap().into())).cloned().unwrap_or_default(),
            "eth_getProof" => {
                let account = p[0].as_str().unwrap().to_string();
                let slot = |s: &Value| json!({ "proof": self.proofs[&(of.clone(), account.clone(), Some(s.as_str().unwrap().into()))] });
                json!({ "accountProof": self.proofs[&(of.clone(), account.clone(), None)], "storageProof": p[1].as_array().unwrap().iter().map(slot).collect::<Vec<_>>() })
            }
            "eth_getCode" => self.code.clone(),
            "eth_call" => "0x1965a00".into(),
            "eth_getLogs" => json!([{ "topics": [], "data": "0x" }, self.log]),
            m => panic!("{m}"),
        }
    }

    fn answer(&self, path: &str, body: &[u8]) -> Option<Vec<u8>> {
        if let Some(g) = &self.garbage {
            return Some(g.clone());
        }
        let Ok(q) = serde_json::from_slice::<Value>(body) else { return self.files.get(path).cloned() };
        let one = |q: &Value| json!({ "jsonrpc": "2.0", "id": q["id"], "result": self.call(&path[1..], q) });
        // Answers to several requests come in any order.
        let v = q.as_array().map_or_else(|| one(&q), |l| l.iter().rev().map(one).collect::<Vec<_>>().into());
        Some(serde_json::to_vec(&v).unwrap())
    }
}

/// The endpoints: their address, what they say, and how often they were asked.
fn endpoints(says: Says) -> (String, Arc<Mutex<Says>>, Arc<AtomicUsize>) {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let (says, asked) = (Arc::new(Mutex::new(says)), Arc::new(AtomicUsize::new(0)));
    let (of, count) = (says.clone(), asked.clone());
    std::thread::spawn(move || {
        for stream in listener.incoming() {
            let mut stream = stream.unwrap();
            let mut r = BufReader::new(stream.try_clone().unwrap());
            let (mut first, mut line, mut len) = (String::new(), String::new(), 0);
            r.read_line(&mut first).unwrap();
            while r.read_line(&mut line).unwrap() > 2 {
                if let Some(n) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                    len = n.trim().parse().unwrap();
                }
                line.clear();
            }
            let mut body = vec![0; len];
            r.read_exact(&mut body).unwrap();
            count.fetch_add(1, Ordering::SeqCst);
            let said = of.lock().unwrap().answer(first.split(' ').nth(1).unwrap(), &body);
            let (status, b) = said.map_or(("404 Not Found", vec![]), |b| ("200 OK", b));
            // A reader that has enough hangs up.
            let _ = write!(stream, "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n", b.len()).and_then(|()| stream.write_all(&b));
        }
    });
    (url, says, asked)
}

fn updates_of(period: u64) -> String {
    format!("/beacon/eth/v1/beacon/light_client/updates?start_period={period}&count=1")
}

const NEWEST: &str = "/beacon/eth/v1/beacon/light_client/finality_update";

/// The four chains, and who signs Ethereum's.
struct World {
    url: String,
    says: Arc<Mutex<Says>>,
    asked: Arc<AtomicUsize>,
    chains: ChainsConfig,
    signers: [Committee; 3],
    l1: Vec<u8>,
    recorded: Recorded,
}

impl World {
    fn new() -> Self {
        let r = Recorded::load();
        let signers = [1, 2, 3].map(Committee::new);
        let mut s = Says::default();
        for (name, id) in [("l1", MAINNET), ("base", BASE.chain), ("hood", ROBINHOOD.chain)] {
            s.chain_ids.insert(name.into(), id);
        }
        let l1 = r.one("l1_header").to_vec();
        for (of, raw) in [("l1", &l1[..]), ("l1", &child(&l1)), ("base", r.one("base_header")), ("hood", r.one("robinhood_header"))] {
            s.block(of, &block_json(raw));
        }
        // The contracts on Ethereum, and the pool on Base.
        let Settlement::OpStack { registry, logic, anchor, config, .. } = BASE.settlement else { unreachable!() };
        let Settlement::Orbit { rollup, logic: nitro, confirmed } = ROBINHOOD.settlement else { unreachable!() };
        let game = storage_word(
            &body_of(items(&l1)[3]).try_into().unwrap(),
            &registry,
            &anchor,
            &r.0["registry"],
            &r.0["registry_anchor"],
        )
        .unwrap();
        let mut put = |of: &str, account: &[u8], slot: Option<&Word>, name: &str| s.proofs.insert((of.into(), hex0(account), slot.map(|w| hex0(w))), r.nodes(name));
        put("l1", &registry, None, "registry");
        put("l1", &registry, Some(&logic[0].0), "registry_logic");
        put("l1", &registry, Some(&anchor), "registry_anchor");
        put("l1", &game[12..], None, "game");
        for (i, slot) in OpStackConfig::registry_slots(game).iter().enumerate() {
            put("l1", &registry, Some(slot), &format!("validity{i}"));
        }
        put("l1", &game[12..], Some(&[0; 32]), "validity3");
        put("l1", &config.system, None, "validity4");
        for (i, slot) in OpStackConfig::system_slots().iter().enumerate() {
            put("l1", &config.system, Some(slot), &format!("validity{}", 5 + i));
        }
        put("l1", &config.superchain, None, "validity9");
        for (i, slot) in config.superchain_slots().iter().enumerate() {
            put("l1", &config.superchain, Some(slot), &format!("validity{}", 10 + i));
        }
        put("l1", &rollup, None, "rollup");
        put("l1", &rollup, Some(&nitro[0].0), "rollup_logic0");
        put("l1", &rollup, Some(&nitro[1].0), "rollup_logic1");
        put("l1", &rollup, Some(&confirmed), "rollup_confirmed");
        put("base", &POOL, None, "pool");
        put("base", &POOL, Some(&[0; 32]), "pool_slot0");
        s.code = hex0(r.one("game_code")).into();
        let words = &r.0["assertion"];
        s.log = json!({ "topics": [hex0(&[1; 32]), hex0(&[2; 32]), hex0(&words[0])], "data": hex0(&[vec![0; 13 * 32], words[1..].concat()].concat()) });
        // The period before names who signs now, and the first update of this one who signs next.
        let hash = keccak(&l1);
        let file = |v: Value| serde_json::to_vec(&v).unwrap();
        s.files.insert(updates_of(FROM - 1), file(json!([update(&signers[2], 512, FIRST - PERIOD, &[1; 32], Some(&signers[0]))])));
        s.files.insert(updates_of(FROM), file(json!([update(&signers[0], 500, FIRST + 32, &hash, Some(&signers[1]))])));
        s.files.insert(NEWEST.into(), file(update(&signers[0], 400, FIRST + 32, &hash, None)));
        let mut solana = Solana::new(0x5a);
        (0..3).for_each(|i| solana.slot(SLOT + i, &[]));
        let anchors: Vec<Vec<u8>> = solana.followed().iter().map(|a| a.to_bytes()).collect();
        for a in &anchors {
            s.files.insert(format!("/slots/{}", hex::encode(anchor_digest(a))), a.clone());
        }
        let light = LightConfig {
            slot: FIRST,
            committee_root_hex: hex::encode(signers[0].root()),
            genesis_validators_root_hex: hex::encode(VALIDATORS),
            window: 2 * PERIOD,
            forks: vec![ForkConfig { slot: 0, version_hex: hex::encode(VERSION), layout: Layout::Gloas }],
        };
        let chains = ChainsConfig {
            ethereum: vec![EthereumConfig { chain_id: MAINNET, final_blocks_hex: vec![], light: Some(light) }],
            solana: vec![SolanaConfig { genesis_hex: hex::encode(GENESIS), slot_anchors_hex: anchors.iter().map(|a| hex::encode(anchor_digest(a))).collect() }],
            rollups: vec![BASE.chain, ROBINHOOD.chain],
        };
        let (url, says, asked) = endpoints(s);
        World { url, says, asked, chains, signers, l1, recorded: r }
    }

    fn pins(&self) -> Pins {
        Pins::of(&self.chains).unwrap()
    }

    fn config(&self) -> RelayerConfig {
        let at = |chain_id, name: &str| EthereumSource { chain_id, rpc_url: format!("{}/{name}", self.url), beacon_url: (name == "l1").then(|| format!("{}/beacon/", self.url)) };
        RelayerConfig {
            node_url: None,
            poll_interval_ms: 1_000,
            most_wait_ms: 60_000,
            most_bytes: 1 << 20,
            // A rollup may be named before the chain that it settles to.
            ethereum: vec![at(BASE.chain, "base"), at(ROBINHOOD.chain, "hood"), at(MAINNET, "l1")],
            solana: vec![SolanaSource { genesis_hex: hex::encode(GENESIS), anchors_url: format!("{}/slots", self.url) }],
        }
    }

    fn change(&self, f: impl FnOnce(&mut Says)) {
        f(&mut self.says.lock().unwrap());
    }

    fn file(&self, name: &str, v: &Value) {
        self.change(|s| drop(s.files.insert(name.into(), serde_json::to_vec(v).unwrap())));
    }

    /// Ethereum goes on into the next period, whose committee makes the next block final.
    fn goes_on(&self) {
        self.file(NEWEST, &update(&self.signers[1], 342, FIRST + PERIOD, &keccak(&child(&self.l1)), None));
    }

    fn relayer(&self) -> ChainRelayer<Alone> {
        ChainRelayer::new(self.config(), self.pins(), Alone { pins: self.pins(), held: RefCell::default(), taken: Cell::new(0) }).unwrap()
    }
}

/// Uniswap's pool of WETH and USDC on Base.
const POOL: [u8; 20] = [0xd0, 0xb5, 0x3d, 0x92, 0x77, 0x64, 0x2d, 0x89, 0x9d, 0xf5, 0xc8, 0x7a, 0x39, 0x66, 0xa3, 0x49, 0xa7, 0x98, 0xf2, 0x24];

/// A ledger that only follows chains.
struct Alone {
    pins: Pins,
    held: RefCell<Followed>,
    taken: Cell<usize>,
}

impl Ledger for Alone {
    fn here(&self) -> Root {
        [7; 4]
    }
    fn followed(&self) -> Result<Followed, String> {
        Ok(self.held.borrow().clone())
    }
    fn open(&self) -> Result<Vec<Open>, String> {
        Ok(vec![])
    }
    fn hand_in(&self, act: Act) -> Result<(), String> {
        let Act::Follow { of } = act else { return Err("no markets here".into()) };
        self.taken.set(self.taken.get() + 1);
        Ok(self.held.borrow_mut().take(&self.pins, &of).map(drop)?)
    }
}

/// A network's ledger, whose sequencer and member make the same batches ([`Net::batch`]).
struct Whole(RefCell<Net>);

impl Ledger for Whole {
    fn here(&self) -> Root {
        self.0.borrow().member.inst
    }
    fn followed(&self) -> Result<Followed, String> {
        Ok(self.0.borrow().m().chains.clone())
    }
    fn open(&self) -> Result<Vec<Open>, String> {
        let n = self.0.borrow();
        let open = n.m().claims.iter().filter(|(_, h)| h.market.state.outcome.is_none());
        Ok(open.map(|(k, h)| Open { market: *k, rule: h.market.key.rule.clone() }).collect())
    }
    fn hand_in(&self, act: Act) -> Result<(), String> {
        self.0.borrow_mut().act(vec![MarketAct::Claims { of: act }]);
        Ok(())
    }
}

fn of_chain(t: &Tick, chain: u64) -> Vec<&RelayerRefusal> {
    t.refused.iter().filter(|r| r.0 == Chain::Ethereum(chain)).map(|r| &r.1).collect()
}

// --- The tests ---

/// Two looks: the ledger follows Ethereum into the next committee's period, both rollups and Solana, and a market on a price in Base's state is settled with no key at all.
#[test]
fn two_looks_bring_four_chains_and_settle_a_market_that_nobody_signs() {
    let w = World::new();
    let mut n = Net::with(|c| c.chains = w.chains.clone());
    // The tick of the pool, in 24 bits of its first word.
    let feed = Feed::Evm { chain: BASE.chain, account: POOL, slot: [0; 32] };
    let rule = Rule::Path(Path { feed, read: Read::Whole(Bits { lo: 160, n: 24 }), window: Window::at(ON_BASE), stat: Stat::Last });
    let mut rule_hex = vec![];
    rule.write(&mut rule_hex);
    let from = n.slot() + 2;
    let of = ClaimsConfig {
        name: "The price on Base".into(),
        reads: Reads::TokensForSol,
        shape: Shape::Ranges { cuts: vec![1] },
        legs: vec!["Under".into(), "Over".into()],
        q: 1_000_000,
        watch: Watch { from, every: 1, count: 1, asks: Asks::Last },
        given: None,
        rule_hex: Some(hex::encode(rule_hex)),
        deadline: from + 60,
        dealer: None,
    };
    n.act(vec![MarketAct::Claims { of: Act::Open { of } }]);
    let mut r = ChainRelayer::new(w.config(), w.pins(), Whole(RefCell::new(n))).unwrap();
    let market = r.ledger.open().unwrap().iter().find(|o| o.rule == rule).unwrap().market;

    let now = Instant::now();
    let t = r.tick(now);
    assert_eq!(t.refused, []);
    let first = [
        Did::Step { chain: 1, slot: FIRST + 32 },
        Did::Blocks { chain: 1, from: L1, to: L1 },
        Did::Blocks { chain: BASE.chain, from: ON_BASE, to: ON_BASE },
        Did::Showed { market, chain: BASE.chain, time: ON_BASE },
        Did::Blocks { chain: ROBINHOOD.chain, from: ON_HOOD, to: ON_HOOD },
        Did::Slot { genesis: GENESIS, slot: SLOT },
        Did::Slot { genesis: GENESIS, slot: SLOT + 1 },
        Did::Slot { genesis: GENESIS, slot: SLOT + 2 },
    ];
    assert_eq!(t.did, first);

    w.goes_on();
    let t = r.tick(now + Duration::from_secs(1));
    assert_eq!(t.refused, []);
    assert_eq!(t.did, [Did::Step { chain: 1, slot: FIRST + PERIOD }, Did::Blocks { chain: 1, from: L1 + 1, to: L1 + 1 }]);

    let held = r.ledger.followed().unwrap();
    assert_eq!(held.highest(1).map(|h| h.0), Some(L1 + 1));
    assert_eq!(held.highest(BASE.chain).map(|h| h.0), Some(ON_BASE));
    assert_eq!(held.highest(ROBINHOOD.chain).map(|h| h.0), Some(ON_HOOD));
    assert_eq!(held.solana[&GENESIS].span(), Some((SLOT, SLOT + 2)));
    assert_eq!(held.light(&w.pins(), 1), Some(&Light { slot: FIRST + PERIOD, committee: w.signers[1].root(), next: None }));

    // The ledger settles the market by itself, at the number that the pool had.
    let word = w.recorded.one("pool_word");
    let tick = u64::from(word[9]) << 16 | u64::from(word[10]) << 8 | u64::from(word[11]);
    let mut n = r.ledger.0.borrow_mut();
    while n.m().claims[&market].market.state.outcome.is_none() {
        assert!(n.slot() < from + 20, "the market was not settled");
        n.batch(&[], vec![]);
    }
    assert_eq!(n.m().claims[&market].market.state.outcome, Some(Outcome::Valid(tick)));
}

/// Nothing is brought twice, by one relayer or by a second one.
#[test]
fn nothing_is_brought_twice() {
    let w = World::new();
    let mut r = w.relayer();
    let now = Instant::now();
    assert_eq!(r.tick(now).refused, []);
    let (held, taken) = (r.ledger.followed().unwrap(), r.ledger.taken.get());
    assert_eq!(taken, 1 + 2 + 3);
    assert_eq!(r.tick(now + Duration::from_secs(1)), Tick::default());
    let mut other = ChainRelayer::new(w.config(), w.pins(), Alone { pins: w.pins(), held: RefCell::new(held.clone()), taken: Cell::new(0) }).unwrap();
    assert_eq!(other.tick(now), Tick::default());
    assert_eq!((other.ledger.taken.get(), r.ledger.taken.get()), (0, taken));

    // A node that loses what it took is not handed the same at each look: once is waited, then again.
    r.ledger.held.replace(Followed::default());
    let t = r.tick(now + Duration::from_secs(2));
    assert_eq!(of_chain(&t, 1), [&RelayerRefusal::Waits]);
    assert_eq!(r.ledger.taken.get(), taken);
    let t = r.tick(now + Duration::from_secs(20));
    assert!(t.did.contains(&Did::Blocks { chain: 1, from: L1, to: L1 }), "{t:?}");
    // The rollups get their own one-tick wait after the parent returns.
    r.tick(now + Duration::from_secs(40));
    assert_eq!(r.ledger.followed().unwrap().ethereum, held.ethereum);
}

/// What an endpoint forges is refused before the ledger hears of it.
#[test]
fn what_endpoints_forge_never_reaches_the_ledger() {
    let w = World::new();
    let good = w.says.lock().unwrap().clone();
    let hash = keccak(&w.l1);
    let now = Instant::now();
    // What is refused of `chain` after `change`, and how many actions the ledger was handed.
    let after = |chain: u64, change: &dyn Fn(&mut Says)| {
        w.change(|s| {
            *s = good.clone();
            change(s);
        });
        let mut r = w.relayer();
        let t = r.tick(now);
        let refused: Vec<RelayerRefusal> = of_chain(&t, chain).into_iter().cloned().collect();
        assert!(!refused.is_empty(), "nothing was refused");
        assert!(!r.ledger.held.borrow().ethereum.get(&chain).is_some_and(|e| !e.blocks.is_empty()), "the ledger follows a block of chain {chain}");
        (refused, r.ledger.taken.get())
    };
    let signed = |s: &mut Says, u: &Value| {
        let mut u = u.clone();
        s.files.insert(updates_of(FROM), serde_json::to_vec(&json!([u])).unwrap());
        // The newest names no committee.
        u["data"].as_object_mut().unwrap().retain(|k, _| !k.starts_with("next"));
        s.files.insert(NEWEST.into(), serde_json::to_vec(&u).unwrap());
    };
    let step = |why| Unproved(Refused::Step(why));
    // The three slots of Solana alone are taken where Ethereum is not followed.
    const REST: usize = 3;

    // One signature short of two thirds. The next one more is enough, in the test above.
    let few = update(&w.signers[0], 341, FIRST + 32, &hash, Some(&w.signers[1]));
    assert_eq!(after(1, &|s| signed(s, &few)), (vec![step(NoStep::QUORUM); 2], REST));
    // Another key is said to have signed than did, another block is said to be final, and another committee signs.
    let whole = update(&w.signers[0], 500, FIRST + 32, &hash, Some(&w.signers[1]));
    let mut bits = whole.clone();
    bits["data"]["sync_aggregate"]["sync_committee_bits"] = hex0(&[&[0xff; 63][..], &[0x0f]].concat()).into();
    assert_eq!(after(1, &|s| signed(s, &bits)), (vec![step(NoStep::FORGED); 2], REST));
    let mut other = whole.clone();
    other["data"]["finalized_header"]["execution_block_hash"] = hex0(&[5; 32]).into();
    assert_eq!(after(1, &|s| signed(s, &other)), (vec![step(NoStep::FORGED); 2], REST));
    let foreign = update(&w.signers[2], 512, FIRST + 32, &hash, Some(&w.signers[1]));
    assert_eq!(after(1, &|s| signed(s, &foreign)), (vec![step(NoStep::FORGED); 2], REST));
    // The keys of another committee than the configuration names.
    let keys = update(&w.signers[2], 512, FIRST - PERIOD, &[1; 32], Some(&w.signers[2]));
    assert_eq!(after(1, &|s| drop(s.files.insert(updates_of(FROM - 1), serde_json::to_vec(&json!([keys])).unwrap()))).1, REST);

    // A header with another field, under the block's hash and under its own.
    let mut bent = block_json(&w.l1);
    bent["gasUsed"] = "0x1".into();
    let at = ("l1".to_string(), hex0(&hash));
    assert_eq!(after(1, &|s| drop(s.blocks.insert(at.clone(), bent.clone()))), (vec![Malformed("a block with its hash")], REST));
    let own = block_json(&child(&w.l1));
    assert_eq!(after(1, &|s| drop(s.blocks.insert(at.clone(), own.clone()))), (vec![Malformed("the block that was asked for")], REST));

    // Base: a block of another state, which is well formed, and is not what the game's root claim is of. Then another game's code.
    let mut fields: Vec<Vec<u8>> = items(w.recorded.one("base_header")).into_iter().map(<[u8]>::to_vec).collect();
    fields[3] = item(&[0x55; 32]);
    let bent = block_json(&framed(0xc0, &fields.concat()));
    let (refused, taken) = after(BASE.chain, &|s| s.block("base", &bent));
    assert!(matches!(&refused[..], [Unproved(Refused::Rollup(why))] if why.contains("root claim is of")), "{refused:?}");
    // Ethereum's step, Robinhood Chain and Solana go on without it.
    assert_eq!(taken, 1 + 1 + REST);
    let mut code = w.recorded.one("game_code").to_vec();
    code[CLONE + 20] ^= 1;
    let (refused, _) = after(BASE.chain, &|s| s.code = hex0(&code).into());
    assert!(matches!(&refused[..], [Unproved(Refused::Rollup(why))] if why.contains("anchor game's code")), "{refused:?}");

    // Robinhood Chain: another send root than was confirmed.
    let mut words = w.recorded.0["assertion"].clone();
    words[2][0] ^= 1;
    let log = json!({ "topics": [hex0(&[1; 32]), hex0(&[2; 32]), hex0(&words[0])], "data": hex0(&[vec![0; 13 * 32], words[1..].concat()].concat()) });
    let (refused, taken) = after(ROBINHOOD.chain, &|s| s.log = log.clone());
    assert!(matches!(&refused[..], [Unproved(Refused::Rollup(why))] if why.contains("confirmed last")), "{refused:?}");
    assert_eq!(taken, 1 + 1 + REST);

    // An endpoint of another chain.
    let (refused, taken) = after(1, &|s| *s.chain_ids.get_mut("l1").unwrap() = 11_155_111);
    assert_eq!((refused, taken), (vec![RelayerRefusal::OtherChain { wanted: 1, said: 11_155_111 }], REST));

    // Another slot of Solana than the configuration names.
    w.change(|s| {
        *s = good.clone();
        s.files.values_mut().filter(|f| serde_json::from_slice::<Value>(f).is_err()).for_each(|f| f[20] ^= 1);
    });
    let mut r = w.relayer();
    let t = r.tick(now);
    assert!(matches!(&t.refused[..], [(Chain::Solana(GENESIS), Unproved(Refused::NotFinal { .. }))]), "{t:?}");
    assert!(r.ledger.held.borrow().solana.is_empty());
}

/// Answers that are too long, and answers that are nothing at all: no panic, nothing handed in, and longer and longer rests.
#[test]
fn an_endpoint_that_fails_is_left_alone_for_longer_each_time() {
    let w = World::new();
    let mut r = ChainRelayer::new(RelayerConfig { most_bytes: 1_000, ..w.config() }, w.pins(), Alone { pins: w.pins(), held: RefCell::default(), taken: Cell::new(0) }).unwrap();
    let now = Instant::now();
    let t = r.tick(now);
    assert_eq!(of_chain(&t, 1), [&RelayerRefusal::TooLarge(1_000)]);
    // The slots' anchors are short enough.
    assert!(r.ledger.held.borrow().ethereum.is_empty());

    for g in ["", "{", "null", "[]", "[null]", "7", "\"0x\"", "{\"result\":{}}", "{\"result\":\"0x1\"}", "{\"result\":\"0x\"}", "{\"data\":[]}", "[{\"id\":1}]", "{\"error\":{\"message\":\"no\"}}", "\u{0}\u{1}"] {
        w.change(|s| s.garbage = Some(g.as_bytes().to_vec()));
        let mut r = w.relayer();
        let t = r.tick(now);
        assert!(!of_chain(&t, 1).is_empty() && t.did.is_empty(), "{g}: {t:?}");
        assert_eq!(r.ledger.taken.get(), 0, "{g}");
    }

    let mut r = w.relayer();
    let asks = |r: &mut ChainRelayer<Alone>, s: u64| {
        let before = w.asked.load(Ordering::SeqCst);
        r.tick(now + Duration::from_secs(s));
        w.asked.load(Ordering::SeqCst) != before
    };
    // Every second is looked: after 2 seconds, 4, 8, 16, 32, and then 60 at most.
    let asked: Vec<u64> = (0..=190).filter(|s| asks(&mut r, *s)).collect();
    assert_eq!(asked, [0, 2, 6, 14, 30, 62, 122, 182]);
    // One good answer, and it is asked at each look again.
    w.change(|s| s.garbage = None);
    assert!(!asks(&mut r, 241) && asks(&mut r, 242) && asks(&mut r, 243));
    assert_eq!(r.ledger.held.borrow().highest(1).map(|h| h.0), Some(L1));
}

/// A ledger that is past a period's best update still learns from it who signs next, and does not go back.
#[test]
fn the_next_committee_is_learned_after_a_later_block() {
    let w = World::new();
    let pins = w.pins();
    let trust = pins.light(1).unwrap();
    let keys = |i: usize| committee(&w.signers[i].json).unwrap();
    let first = trust.first();
    let newer = child(&w.l1);
    let late = step(&update(&w.signers[0], 512, FIRST + 640, &keccak(&newer), None), keys(0), trust).unwrap();
    let (held, block) = late.check(trust, first).unwrap();
    assert_eq!((held.slot, held.next, block), (FIRST + 640, None, keccak(&newer)));
    // Nobody can go on into the next period before it is known who signs there.
    let after = step(&update(&w.signers[1], 512, FIRST + PERIOD, &[4; 32], None), keys(1), trust).unwrap();
    assert_eq!(after.check(trust, &held), Err(NoStep::Period { signed: FROM + 1, held: FROM }));
    let best = step(&update(&w.signers[0], 512, FIRST + 32, &keccak(&w.l1), Some(&w.signers[1])), keys(0), trust).unwrap();
    let (held, returned) = best.check(trust, &held).unwrap();
    assert_eq!(returned, keccak(&w.l1));
    assert_ne!(returned, block);
    // The header walk begins at the update's hash even when the stored slot stays put.
    let anchor = |s: &Step, headers_hex| Anchor::Beacon { chain_id: MAINNET, step_hex: hex::encode(s.to_bytes()), headers_hex };
    let mut f = Followed::default();
    f.take(&pins, &anchor(&late, vec![])).unwrap();
    assert!(matches!(f.take(&pins, &anchor(&best, vec![hex::encode(&newer)])), Err(Refused::Headers(_))));
    assert_eq!(f.light(&pins, MAINNET).unwrap().next, None);
    f.take(&pins, &anchor(&best, vec![hex::encode(&w.l1)])).unwrap();
    assert_eq!(f.light(&pins, MAINNET), Some(&held));
    assert_eq!(f.ethereum[&MAINNET].blocks.block(L1).unwrap().hash, returned);
    assert_eq!((held.slot, held.next), (FIRST + 640, Some(w.signers[1].root())));
    assert_eq!((best.check(trust, &held), late.check(trust, &held)), (Err(NoStep::Stale), Err(NoStep::Stale)));
    // Another next committee, by the same signers, is not taken in its place.
    let other = step(&update(&w.signers[0], 512, FIRST + 960, &[2; 32], Some(&w.signers[2])), keys(0), trust).unwrap();
    assert_eq!(other.check(trust, &held), Err(NoStep::Next));
    let (held, _) = after.check(trust, &held).unwrap();
    assert_eq!(held, Light { slot: FIRST + PERIOD, committee: w.signers[1].root(), next: None });
    // The old committee's word is worth nothing now.
    assert!(matches!(late.check(trust, &held), Err(NoStep::Period { .. })));
    // One step has one form.
    let b = best.to_bytes();
    assert_eq!(Step::from_bytes(&b), Some(best));
    assert_eq!((Step::from_bytes(&b[..b.len() - 1]), Step::from_bytes(&[&b[..], &[0]].concat())), (None, None));
}

fn recorded_step(file: &str) -> Value {
    let p = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../consensus/research/eth").join(file);
    serde_json::from_slice(&std::fs::read(p).unwrap()).unwrap()
}

/// What Ethereum's own committees signed: the mainnet's from one period into the next, down to a block's header, and Sepolia's under its later fork.
#[test]
fn the_steps_that_ethereums_committees_signed() {
    let begin = |v: &Value, chain_id: u64, genesis: &str, slot: u64, version: &str, layout| {
        let keys = committee(&v["bootstrap"]["data"]["current_sync_committee"]).unwrap();
        let light = LightConfig {
            slot: tens(&v["bootstrap"]["data"]["header"]["beacon"]["slot"], "").unwrap(),
            committee_root_hex: hex::encode(committee_root(&keys)),
            genesis_validators_root_hex: genesis.into(),
            window: 2 * PERIOD,
            forks: vec![ForkConfig { slot, version_hex: version.into(), layout }],
        };
        let c = ChainsConfig { ethereum: vec![EthereumConfig { chain_id, final_blocks_hex: vec![], light: Some(light) }], ..ChainsConfig::default() };
        (Pins::of(&c).unwrap(), keys)
    };
    let anchor = |chain_id, s: &Step, headers: &[Value]| Anchor::Beacon { chain_id, step_hex: hex::encode(s.to_bytes()), headers_hex: headers.iter().map(|h| h.as_str().unwrap().trim_start_matches("0x").into()).collect() };

    let v = recorded_step("mainnet.json");
    let (pins, keys) = begin(&v, 1, "4b363db94e286120d76eb905340fdd4e54bfe9f06bf33ff6cf5ad27f511bfe95", 411_392 * 32, "06000000", Layout::Fulu);
    let trust = pins.light(1).unwrap();
    let mut f = Followed::default();
    let one = step(&v["update"], keys, trust).unwrap();
    let next = committee(&v["update"]["data"]["next_sync_committee"]).unwrap();
    let two = step(&v["finality"], next, trust).unwrap();
    let headers = v["headers"].as_array().unwrap();
    let (middle, _) = one.check(trust, trust.first()).unwrap();
    let (_, returned) = two.check(trust, &middle).unwrap();
    assert_eq!(returned, keccak(&hex::decode(headers[0].as_str().unwrap().trim_start_matches("0x")).unwrap()));
    // The second is of a committee that nobody has named yet.
    assert!(matches!(f.take(&pins, &anchor(1, &two, headers)), Err(Refused::Step(NoStep::Period { .. }))));
    f.take(&pins, &anchor(1, &one, &[])).unwrap();
    assert!(f.ethereum[&1].blocks.is_empty());
    // Headers from another block down, and a signature with one bit changed.
    assert!(matches!(f.take(&pins, &anchor(1, &two, &headers[1..])), Err(Refused::Headers(_))));
    let mut forged = two.clone();
    forged.bits[0] ^= 1;
    assert!(matches!(f.take(&pins, &anchor(1, &forged, headers)), Err(Refused::Step(NoStep::Decision(_)))));
    f.take(&pins, &anchor(1, &two, headers)).unwrap();
    assert_eq!(f.ethereum[&1].blocks.iter().map(|b| b.0).collect::<Vec<_>>(), [26_635_691, 26_635_692]);
    assert_eq!(f.light(&pins, 1).unwrap().slot, 15_876_128);
    assert_eq!(f.take(&pins, &anchor(1, &two, headers)), Err(Refused::Step(NoStep::Stale)));
    // Through the ledger's bytes.
    let b = hex::decode(f.view()["followed_hex"].as_str().unwrap()).unwrap();
    assert_eq!(Followed::read(&mut BinReader::new(&b)), Some(f));

    let v = recorded_step("sepolia-2026-12-17.json");
    let (pins, keys) = begin(&v, 11_155_111, "d8ea171f3c94aea21ebc42a1ed61052acf3f9209c00e4efbaaddac09ed9b8078", 353_024 * 32, "90000076", Layout::Gloas);
    let trust = pins.light(11_155_111).unwrap();
    let s = step(&v["finality"], keys, trust).unwrap();
    let (_, returned) = s.check(trust, trust.first()).unwrap();
    assert_eq!(hex0(&returned), v["finality"]["data"]["finalized_header"]["execution_block_hash"]);
    let mut f = Followed::default();
    f.take(&pins, &anchor(11_155_111, &s, &[])).unwrap();
    assert_eq!(f.light(&pins, 11_155_111).unwrap().slot, 11_813_600);
}

/// The finalized body is still Fulu when a Gloas state attests to it across the fork.
#[test]
fn each_header_opens_the_layout_at_its_own_slot() {
    let signer = Committee::new(4);
    let v = recorded_step("mainnet.json");
    let fin = &v["finality"]["data"]["finalized_header"];
    let slot = tens(&fin["beacon"]["slot"], "slot").unwrap();
    let mut config = LightConfig {
        slot: slot - 1,
        committee_root_hex: hex::encode(signer.root()),
        genesis_validators_root_hex: hex::encode(VALIDATORS),
        window: 2 * PERIOD,
        forks: vec![
            ForkConfig { slot: 0, version_hex: "06000000".into(), layout: Layout::Fulu },
            ForkConfig { slot: slot + 32, version_hex: hex::encode(VERSION), layout: Layout::Gloas },
        ],
    };
    let trust = Trust::of(&config).unwrap();
    let raw = beacon(fin, &trust).unwrap().header;
    let root = tree(vec![leaf(&raw[..8]), leaf(&raw[8..16]), leaf(&raw[16..48]), leaf(&raw[48..80]), leaf(&raw[80..])]);
    let state = [(735, root)];
    let (att, signed) = beacon_header(slot + 32, &[0xaa; 32], &state);
    let update = json!({"data": {
        "attested_header": att, "finalized_header": fin, "finality_branch": way(&state, 735),
        "signature_slot": (slot + 33).to_string(),
        "sync_aggregate": signer.sign(&signing_root(&signed, &VERSION, &VALIDATORS), 342),
    }});
    let s = step(&update, committee(&signer.json).unwrap(), &trust).unwrap();
    let (after, block) = s.check(&trust, trust.first()).unwrap();
    assert_eq!(after.slot, slot);
    assert_eq!(hex0(&block), fin["execution"]["block_hash"]);
    // Moving the boundary to the finalized slot forces the wrong body index.
    config.forks[1].slot = slot;
    let wrong = Trust::of(&config).unwrap();
    assert_eq!(s.check(&wrong, wrong.first()), Err(NoStep::FORGED));

    // The recorded Fulu state opens both finality and the next committee. Re-sign
    // that same header at the next epoch boundary and again one slot later.
    let mut prior = v["update"].clone();
    let data = &mut prior["data"];
    let finalized = tens(&data["finalized_header"]["beacon"]["slot"], "slot").unwrap();
    let attested = tens(&data["attested_header"]["beacon"]["slot"], "slot").unwrap();
    let activation = (attested / 32 + 1) * 32;
    config.slot = finalized - 1;
    config.forks[1].slot = activation;
    let transition = Trust::of(&config).unwrap();
    let next = committee_root(&committee(&data["next_sync_committee"]).unwrap());
    let header = beacon(&data["attested_header"], &transition).unwrap().header;
    for (at, version, changed) in [(activation, [6, 0, 0, 0], activation + 1), (activation + 1, VERSION, activation)] {
        prior["data"]["signature_slot"] = at.to_string().into();
        prior["data"]["sync_aggregate"] = signer.sign(&signing_root(&header, &version, &VALIDATORS), 342);
        let mut s = step(&prior, committee(&signer.json).unwrap(), &transition).unwrap();
        let (after, block) = s.check(&transition, transition.first()).unwrap();
        assert_eq!((after.slot, after.next), (finalized, Some(next)));
        assert_eq!(hex0(&block), prior["data"]["finalized_header"]["execution"]["block_hash"]);
        s.signed_at = changed;
        assert_eq!(s.check(&transition, transition.first()), Err(NoStep::FORGED));
    }
}

/// What an operator writes, and what is not taken of it.
#[test]
fn the_operators_file() {
    let w = World::new();
    let c: RelayerConfig = toml::from_str(
        "[[ethereum]]\nchain_id = 1\nrpc_url = \"http://127.0.0.1:8545\"\nbeacon_url = \"http://127.0.0.1:5052\"\n[[ethereum]]\nchain_id = 8453\nrpc_url = \"http://127.0.0.1:9545\"\n",
    )
    .unwrap();
    assert_eq!((c.poll_interval_ms, c.most_wait_ms, c.most_bytes), (12_000, 600_000, 4 << 20));
    c.check(&w.pins()).unwrap();
    assert_eq!(toml::from_str::<RelayerConfig>(&toml::to_string(&c).unwrap()).unwrap(), c);
    // A rollup without the chain it settles to, a chain that the network does not follow, and a word that nobody knows.
    assert!(RelayerConfig { ethereum: c.ethereum[1..].to_vec(), ..c.clone() }.check(&w.pins()).unwrap_err().contains("no endpoint"));
    assert!(c.check(&Pins::default()).unwrap_err().contains("does not follow"));
    assert!(toml::from_str::<RelayerConfig>("signer = \"x\"").is_err());
    // In the network's configuration: a rollup that this program does not know, and one whose chain is not followed.
    assert!(Pins::of(&ChainsConfig { rollups: vec![10], ..w.chains.clone() }).unwrap_err().contains("does not know"));
    assert!(Pins::of(&ChainsConfig { rollups: vec![8_453], ..ChainsConfig::default() }).unwrap_err().contains("does not follow"));
}

/// Regression test: pushing > 4,150 headers through `Anchor::Ethereum` + `ChainRelayer::runs`
/// keeps header-walk liveness past `MOST_BLOCKS` (4,096) by evicting oldest heights, and `opens(..., 0)` never panics.
#[test]
fn relayer_walks_headers_continuously_past_most_blocks_and_opens_index_zero_is_false() {
    // Generalized SSZ index 0 must return false instead of panicking in `ilog2()`.
    assert!(!crate::chain_heads::opens(&[0; 32], &[], 0, &[0; 32]));
    assert!(!crate::chain_heads::opens(&[7; 32], &[[8; 32]], 0, &[7; 32]));

    // Build a synthetic contiguous chain of 4,201 valid RLP headers: heights 10_000..=14_200.
    const BASE_H: u64 = 10_000;
    const TOTAL: usize = MOST_BLOCKS + 105; // 4,201 headers (> 4,150)
    let trimmed = |n: u64| -> Vec<u8> {
        let b = n.to_be_bytes();
        item(&b[b.iter().take_while(|x| **x == 0).count()..])
    };
    let mut raws: Vec<Vec<u8>> = Vec::with_capacity(TOTAL);
    let mut hashes: Vec<Word> = Vec::with_capacity(TOTAL);
    let mut parent = [0x11u8; 32];
    for i in 0..TOTAL {
        let num = BASE_H + i as u64;
        let mut state = [0u8; 32];
        state[..8].copy_from_slice(&num.to_le_bytes());
        let fields = [
            item(&parent),
            item(&[0; 32]),
            item(&[0; 20]),
            item(&state),
            item(&[0; 32]),
            item(&[0; 32]),
            item(&[0; 256]),
            trimmed(0),
            trimmed(num),
            trimmed(30_000_000),
            trimmed(1),
            trimmed(1_700_000_000 + 12 * num),
            item(b""),
            item(&[0; 32]),
            item(&[0; 8]),
        ];
        let raw = framed(0xc0, &fields.concat());
        let h = keccak(&raw);
        raws.push(raw);
        hashes.push(h);
        parent = h;
    }

    // Two checkpoints: height 14_095 (filling the first 4,096 blocks down to 10_000) and height 14_200 (105 blocks higher).
    let first_cp_idx = MOST_BLOCKS - 1; // height 14_095
    let second_cp_idx = TOTAL - 1; // height 14_200
    let chains = ChainsConfig {
        ethereum: vec![EthereumConfig {
            chain_id: MAINNET,
            final_blocks_hex: vec![hex::encode(hashes[first_cp_idx]), hex::encode(hashes[second_cp_idx])],
            light: None,
        }],
        solana: vec![],
        rollups: vec![],
    };
    let pins = Pins::of(&chains).unwrap();

    // Phase 1: push 4,096 headers (14_095 down to 10_000) via Anchor::Ethereum to hit MOST_BLOCKS exactly.
    let mut held = Followed::default();
    let mut cur_idx = first_cp_idx;
    let mut pushed = 0usize;
    loop {
        let take = (cur_idx + 1).min(MOST_HEADERS);
        let under = hashes[cur_idx];
        let batch: Vec<String> = (0..take).map(|k| hex::encode(&raws[cur_idx - k])).collect();
        held.take(&pins, &Anchor::Ethereum { chain_id: MAINNET, under_hex: hex::encode(under), headers_hex: batch }).unwrap();
        pushed += take;
        if cur_idx + 1 == take {
            break;
        }
        cur_idx -= take;
    }
    assert_eq!(pushed, MOST_BLOCKS);
    assert_eq!(held.ethereum[&MAINNET].blocks.len(), MOST_BLOCKS);

    // Phase 2: push newer checkpoint at height 14_200 through Anchor::Ethereum while already at MOST_BLOCKS.
    let newer = Anchor::Ethereum {
        chain_id: MAINNET,
        under_hex: hex::encode(hashes[second_cp_idx]),
        headers_hex: vec![hex::encode(&raws[second_cp_idx])],
    };
    // An open market still needs the oldest sample. Evict the next unused height instead.
    let rule = Rule::Path(Path {
        feed: Feed::Evm { chain: MAINNET, account: POOL, slot: [0; 32] },
        read: Read::Whole(Bits { lo: 0, n: 64 }),
        window: Window::at(BASE_H),
        stat: Stat::Last,
    });
    let mut watching = held.clone();
    let prepared = watching.prepare(&pins, &newer).unwrap();
    watching.apply(prepared, &Watched::of(std::iter::once(&rule)));
    let kept = &watching.ethereum[&MAINNET].blocks;
    assert_eq!(kept.len(), MOST_BLOCKS);
    assert_eq!(kept.block_hash(BASE_H), Some(&hashes[0]));
    assert!(kept.block_hash(BASE_H + 1).is_none());
    assert!(kept.block_hash(BASE_H + second_cp_idx as u64).is_some());

    // Without the watch the oldest height is evicted.
    held.take(&pins, &newer).unwrap();
    pushed += 1;
    assert_eq!(held.ethereum[&MAINNET].blocks.len(), MOST_BLOCKS);
    assert!(held.ethereum[&MAINNET].blocks.state_root(BASE_H).is_none(), "oldest block must be evicted");
    assert!(held.ethereum[&MAINNET].blocks.state_root(BASE_H + second_cp_idx as u64).is_some());

    // Phase 3: run `ChainRelayer::runs` while `e.blocks.len() == MOST_BLOCKS` to walk 80 headers down
    // from 14_199 to 14_120 (bringing total headers pushed through Anchor::Ethereum to 4,177 > 4,150).
    let target_height = BASE_H + second_cp_idx as u64 - 80; // 14_120
    let mut says = Says::default();
    says.chain_ids.insert("l1".into(), MAINNET);
    for idx in (second_cp_idx - 104)..=second_cp_idx {
        says.block("l1", &block_json(&raws[idx]));
    }
    let (url, _says, _asked) = endpoints(says);
    let src = EthereumSource { chain_id: MAINNET, rpc_url: format!("{url}/l1"), beacon_url: None };
    let cfg = RelayerConfig {
        node_url: None,
        poll_interval_ms: 1_000,
        most_wait_ms: 60_000,
        most_bytes: 4 << 20,
        ethereum: vec![src.clone()],
        solana: vec![],
    };
    let mut relayer = ChainRelayer::new(cfg, pins.clone(), Alone { pins: pins.clone(), held: RefCell::new(held.clone()), taken: Cell::new(0) }).unwrap();
    let feed = Feed::Evm { chain: MAINNET, account: POOL, slot: [0; 32] };
    let open = vec![Open {
        market: [1; 4],
        rule: Rule::Path(Path { feed, read: Read::Whole(Bits { lo: 0, n: 64 }), window: Window::at(target_height), stat: Stat::Last }),
    }];
    let mut tick = Tick::default();
    relayer.watched = Watched::of(open.iter().map(|o| &o.rule));
    relayer.runs(&src, &mut held, &mut tick).unwrap();

    pushed += 80;
    assert!(pushed > 4_150, "pushed {pushed} headers");
    assert_eq!(held.ethereum[&MAINNET].blocks.len(), MOST_BLOCKS);
    assert!(held.ethereum[&MAINNET].blocks.state_root(target_height).is_some(), "relayer must reach target height past MOST_BLOCKS");
    assert!(held.ethereum[&MAINNET].blocks.state_root(BASE_H + 80).is_none(), "oldest 81 heights evicted");
    assert!(held.ethereum[&MAINNET].blocks.state_root(BASE_H + 81).is_some(), "height 10_081 still retained");
    assert!(tick.did.contains(&Did::Blocks { chain: MAINNET, from: BASE_H + second_cp_idx as u64 - 1, to: target_height }), "{tick:?}");

    // Phase 4: a market asking for a height already evicted below the 4,096-block window is skipped cleanly without looping.
    let mut stale_tick = Tick::default();
    relayer.watched = Watched::of(std::iter::once(&rule));
    assert!(relayer.covered(&held, MAINNET, &hashes[0], BASE_H));
    assert!(relayer.covered(&watching, MAINNET, &hashes[1], BASE_H + 1));
    assert!(!relayer.covered(&Followed::default(), MAINNET, &hashes[0], BASE_H));
    relayer.runs(&src, &mut held, &mut stale_tick).unwrap();
    assert!(stale_tick.did.is_empty());
}
