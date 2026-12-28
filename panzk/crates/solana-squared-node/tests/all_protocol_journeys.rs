// SPDX-License-Identifier: AGPL-3.0-or-later
//! Live protocol journeys. Socket tests have a local Solana vault, sequencer,
//! committee, provers and gateway. In-process tests compare independent
//! producer and member executions with a third replay from the batch script.
#![cfg(feature = "litesvm-backend")]

use dsig_solana_wire::ledger_run::Crossing;
use std::cell::Cell;
use std::io::Read as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree, pool5_pk_prf};
use dsig_realcrypto::mlkem_diversified::{Address as Payee, Wallet};
use dsig_solana_wire::bridge_vault::{Header, HEADER_BYTES};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::evidence::{StepChain, VkDesc};
use panzk_zkvm::solana_squared::shielded_amm::{self as amm, NoteRecord, Owned, Spending};
use panzk_zkvm::solana_squared::flow_curve::{FlowEpochKey, FlowOrderSpec, FlowSide};
use panzk_zkvm::solana_squared::flow_keeper::{FlowLadder, FlowPayee, KeeperFillCap};
use panzk_zkvm::solana_squared::shielded_note::flow_order_binding;
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::settle::{LightProof, Opening as AccountOpening, light_verify};
use panzk_zkvm::solana_squared::step::{self, Moves, Root, home_of, tx_of, wide};
use panzk_zkvm::solana_squared::{Account, NATIVE, net, solana_key};
use serde_json::{Value, json};
use solana_squared_node::book::{PoolEnv, address_of, flows_of};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, LocalnetHandle, LocalnetOptions, generate_cluster_configs, localnet_up};
use solana_squared_node::config::{L1ExecutionKind, NetworkManifest, RoleConfig, load_ed25519_signing_key};
use solana_squared_node::l1::{L1Action, L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client};
use solana_squared_node::watch::{Watcher, Word};
use solana_squared_node::wire::{
    BinReader, BinWriter, MempoolAction, PeerId, WireMsg, decode_availability, read_op_cert,
};

/// The wallet's own light client, which checks what the gateway shows it.
#[macro_use]
#[allow(dead_code, unused_macros)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;
#[allow(dead_code)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/light.rs"]
mod light;
mod engine {
    pub use panzk_zkvm::solana_squared::operator;
}

include!("multi_node/network.rs");

#[path = "multi_node/names.rs"]
mod names;

/// The CLI starts with a network manifest and a payout address. It has no
/// local copy of the program, the committee keys, or the sponsor's key.
#[test]
fn hunt_bounties_discovers_a_kernel_and_pays_the_finder_on_l1() {
    const REWARD: u64 = 10_000_000;
    const PAYS: u64 = 20_000_000;
    use dsig_slab::slab_circuit::LoadedSlabCircuit;
    use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Circuit, Order, Weights, run_ok};
    use solana_squared_node::wire::write_kernel_bounty_terms;

    // SlabSupercompilePolicy.lengthsAtPrice decodes two ULEB128 lengths
    // in separate loops and prices both at the third input.
    let slbc = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slbc");
    let slrn = include_bytes!("../../../../dsig-v2/crates/dsig-slab/descriptors/structured_priced_lengths.slrn");
    let (c, order) = (Circuit::decode(slbc).unwrap(), Order::decode(slrn).unwrap());
    let kernel = KernelContract::new(slbc.to_vec(), slrn.to_vec());
    let sponsor = user(0x56);
    let finder = addr(&user(0x57));
    let terms = KernelTerms {
        owner: addr(&user(0x55)), sponsor: addr(&sponsor), number: 0, given: 3, reward: REWARD,
        weights: Weights { mul: 16, and: 0, shifted: 0, shout: 0 },
        max_steps: order.defs.len() as u64, max_nodes: c.nodes(&order),
    };
    kernel.direct(&terms).unwrap();
    assert_eq!(kernel.weight(&terms).unwrap(), 32);
    let mut w = BinWriter::new();
    write_kernel_bounty_terms(&mut w, &terms);
    let create = MempoolAction::KernelBountyCreate {
        terms_hex: hex::encode(w.finish()), slbc_hex: hex::encode(&kernel.slbc), slrn_hex: hex::encode(&kernel.slrn),
    };
    let n = Net::with(|o| o.pool = false);
    // Still a decodable SLRN, but no way to construct its output.
    let mut incomplete = order.clone();
    incomplete.defs.clear();
    assert!(!run_ok(&c, &incomplete));
    let mut invalid = create.clone();
    let MempoolAction::KernelBountyCreate { slrn_hex, .. } = &mut invalid else { unreachable!() };
    *slrn_hex = hex::encode(incomplete.encode(&c));
    let why = n.refused("incomplete kernel order", |_| invalid.clone());
    assert!(why.contains("the kernel order does not reach every word"), "{why}");
    n.act(|_| create.clone());
    let created = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let key = root(&created["contracts"].as_array().unwrap().iter().find(|v| v["kind"] == "kernel").unwrap()["address"]);
    let from = account_of(&sponsor);
    n.open_account(&sponsor);
    n.deposit(&address_of(&from), 1_000_000_000);
    let (principal, bounty) = (PAYS, 40 * REWARD);
    let salt = n.salt();
    n.act(|slot| {
        let s = n.shown(&from);
        let tx = tx_of(&salt, &[], [from, key].into_iter());
        let msg = n.leg(&tx, &from, &s, &vk_of(&VkDesc::Signer(addr(&sponsor))), &COMMITMENT,
            Moves::lamports(-((principal + bounty) as i64)), s.nonce, slot);
        MempoolAction::KernelBountyFund {
            address_hex: hex_of(&key), salt, principal, bounty, fee: 0, from, from_new_commitment: COMMITMENT,
            auth_hex: hex::encode(sponsor.sign(&wide(&msg)).to_bytes()), signer_pubkey_hex: Some(hex::encode(addr(&sponsor))),
        }
    });

    assert_eq!(n.shown(&from).lamports, 1_000_000_000 - principal - bounty);
    assert_eq!(n.shown(&key).lamports, principal + bounty);
    let hunt = || {
        let r = std::process::Command::new(env!("CARGO_BIN_EXE_solana-squared"))
            .args(["hunt-bounties", "--network"]).arg(n.of.dir.join("network.toml"))
            .arg("--finder").arg(hex::encode(finder)).output().unwrap();
        let out = String::from_utf8_lossy(&r.stdout);
        assert!(r.status.success() && !out.contains("Failed"), "{out} {}", String::from_utf8_lossy(&r.stderr));
        out.into_owned()
    };
    let (seq, _) = n.still();
    let before = n.balances(&[finder]);
    let outcome = hunt();
    assert!(outcome.contains("Offered"), "{outcome}");
    n.still();
    let prize = (32 - 16) * REWARD;
    n.paid_out(seq, &[(finder, prize)], &before);
    assert_eq!(n.balances(&[finder]), [before[0] + prize]);
    let state = ask("GET", &format!("{}/state", n.gateway), None).unwrap();
    let listing = state["contracts"].as_array().unwrap().iter().find(|v| v["address"] == hex_of(&key)).unwrap();
    assert_eq!(["weight", "principal", "bounty"].map(|field| num(&listing[field])), [16, principal, bounty - prize]);
    assert_eq!(n.shown(&key).lamports, principal + bounty - prize);
    let new = KernelContract { slbc: unhex(&listing["slbc"]), slrn: unhex(&listing["slrn"]), principal, bounty: bounty - prize };
    new.direct(&terms).unwrap();
    assert_eq!(step::narrow(&n.shown(&key).account.as_vk().unwrap().commitment), Some(step::short(&new.commitment(&terms).unwrap())));
    for program in [&kernel, &new] {
        assert!(run_ok(&Circuit::decode(&program.slbc).unwrap(), &Order::decode(&program.slrn).unwrap()));
        let loaded = LoadedSlabCircuit::from_slbc_bytes(&program.slbc).unwrap();
        for price in [13u64, u64::MAX] {
            let public = [0xaa26_8ee5, 0x7f, price, price.wrapping_mul(624_485 + 127)];
            let witness = loaded.run(&program.slrn, &public[..3]).unwrap();
            loaded.check_witness(&public, &witness).unwrap();
        }
    }
    assert!(hunt().contains("Nothing"));
    assert_eq!(n.balances(&[finder]), [before[0] + prize]);

    // The owner, who has no account here yet, takes the principal. The sponsor takes back what no prize can reach.
    let owner = user(0x55);
    let spare = bounty - prize - 16 * REWARD;
    let release = |k: &SigningKey, pay: bool, lamports: u64, by: &SigningKey, slot: u64| {
        let salt = [n.shown(&key).nonce, 0, 0, 0];
        let to = addr(k);
        let home = account_of(k);
        let tx = tx_of(&salt, &[Crossing::value(key_of(&to), lamports)], [key, home].into_iter());
        let nonce = if pay { 0 } else { n.shown(&home).nonce };
        let msg = Claim::Leg { tx, key: home, commitment: COMMITMENT, moves: Moves::lamports(0), before: COMMITMENT,
            vk: vk_of(&VkDesc::Signer(to)), nonce, slot }.digest(&n.inst).unwrap();
        let (address_hex, to_hex) = (hex_of(&key), hex::encode(to));
        let signature_hex = hex::encode(by.sign(&wide(&msg)).to_bytes());
        if pay { MempoolAction::KernelBountyPay { address_hex, to_hex, lamports, signature_hex } }
        else { MempoolAction::KernelBountyRefund { address_hex, to_hex, lamports, signature_hex } }
    };
    n.refused("the principal without its owner", |slot| release(&owner, true, principal, &sponsor, slot));
    n.refused("a prize that can still be asked", |slot| release(&sponsor, false, spare + 1, &sponsor, slot));
    for (k, pay, lamports) in [(&owner, true, principal), (&sponsor, false, spare)] {
        let before = n.balances(&[addr(k)]);
        let seq = n.act(|slot| release(k, pay, lamports, k, slot));
        n.paid_out(seq, &[(addr(k), lamports)], &before);
        assert_eq!(n.balances(&[addr(k)]), [before[0] + lamports]);
    }
    assert_eq!(n.shown(&key).lamports, 16 * REWARD);
}

#[path = "multi_node/venues.rs"]
mod venues;

#[path = "multi_node/shared_book.rs"]
mod shared_book;

#[path = "multi_node/partition_open.rs"]
mod partition_open;

#[path = "multi_node/margin.rs"]
mod margin;

use solana_squared_node::{claims::Act, markets::MarketAct};

fn root(v: &Value) -> Root {
    key_of(&unhex(v).try_into().unwrap())
}

impl Net {
    fn get(&self, path: &str) -> Value {
        ask("GET", &format!("{}{path}", self.gateway), None).unwrap()
    }

    fn quote(&self, question: Value) -> Value {
        self.post("/markets/quote", &question).unwrap()
    }

    fn settled_root(&self) -> Vec<u8> {
        let (seq, _) = self.still();
        let vault = self.see();
        assert_eq!(vault.seq, seq);
        assert_eq!(self.served(0, seq - 1).header.post_state[..], vault.state);
        vault.state
    }

    #[track_caller]
    fn market(&self, act: MarketAct) -> Value {
        let before = self.still().0;
        let receipt = self.post("/market", &serde_json::to_value(act).unwrap()).unwrap();
        until("market action on L1", || (self.see().seq > before).then_some(()));
        self.settled_root();
        receipt
    }

    #[track_caller]
    fn claim(&self, of: Act) -> Value {
        self.market(MarketAct::Claims { of })
    }

    #[track_caller]
    fn reject(&self, act: MarketAct, reason: &str) {
        let why = self.refused(reason, |_| MempoolAction::Market { act: act.clone() });
        assert!(why.contains(reason), "expected {reason:?}, got {why:?}");
    }
}

/// Ethereum block 26,711,054 authenticates two different settlement
/// contracts. Only Base's recorded state includes the pool's slot0 proof.
#[test]
fn canonical_base_market_and_robinhood_finality() {
    use dreggference_wire::solana_fill::evidence::state::header;
    use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle as _};
    use panzk_zkvm::solana_squared::{
        canonical_markets::{BASE, BASE_WETH_USDC, ROBINHOOD, base_weth_usdc},
        market_evidence::{Seen, Shown as Observation, number},
        market_rule::{Feed, Window}, partition_market::Outcome,
    };
    use solana_squared_node::{chain_heads::{Hex, RollupProof}, chains::{Anchor, Followed}, cohort_feeds};
    let capture: std::collections::BTreeMap<_, Vec<_>> = include_str!("../../panzk-zkvm/tests/data/rollup_anchors.txt")
        .lines().map(|line| {
            let mut parts = line.split_whitespace();
            (parts.next().unwrap(), parts.map(|s| hex::decode(s).unwrap()).collect())
        }).collect();
    let nodes = |name: &str| capture[name].iter().cloned().map(Hex).collect();
    let one = |name: &str| Hex(capture[name][0].clone());
    let block = |name: &str| {
        let h = one(name);
        let hash = HostKeccak256.keccak256(&h.0);
        (hash, header(&h.0, &hash).unwrap())
    };
    let (hash, base) = block("base_header");
    let (_, hood) = block("robinhood_header");
    let (parent_hash, parent) = block("l1_header");
    assert_eq!([parent.number, base.number, hood.number], [26_711_054, 73_104_360, 0x0875_e6cf]);
    let op = RollupProof::OpStack {
        account: nodes("registry"), logic: vec![nodes("registry_logic")], anchor: nodes("registry_anchor"),
        validity: std::array::from_fn(|i| nodes(&format!("validity{i}"))),
        parent_header: one("l1_header"), game: nodes("game"), code: one("game_code"),
        state_root: Hex(base.state.to_vec()), message_passer_root: one("base_passer"),
        block_hash: Hex(hash.to_vec()), header: one("base_header"),
    };
    let w = &capture["assertion"];
    let uint = |i: usize| u64::from_be_bytes(w[i][24..].try_into().unwrap());
    let orbit = RollupProof::Orbit {
        account: nodes("rollup"), logic: vec![nodes("rollup_logic0"), nodes("rollup_logic1")],
        confirmed: nodes("rollup_confirmed"), parent_assertion: Hex(w[0].clone()), block_hash: Hex(w[1].clone()),
        send_root: Hex(w[2].clone()), inbox_position: uint(3), position_in_message: uint(4),
        end_history_root: Hex(w[6].clone()), inbox_acc: Hex(w[7].clone()), header: one("robinhood_header"),
    };
    let n = Net::with(|o| o.demo_cohort = true);
    // The four follow/open batches and the storage observation all precede
    // the resolving slot, including when the node makes empty batches.
    let opens = n.still().1 + 5;
    let canonical = base_weth_usdc(1_500_000_000, Window::at(base.number), opens, opens + 60).unwrap();
    let opened = n.claim(Act::Open { of: cohort_feeds::config(&canonical).unwrap() });
    let market = root(&opened["address_hex"]);
    let read_market = |path: &str| {
        let snapshot = n.get(path);
        let markets = snapshot["claims"].as_array().unwrap();
        let feed = markets.iter().find(|c| c["of"]["address"] == hex_of(&market)).unwrap();
        assert_eq!(feed["baseObservation"], json!({
            "ethereumCheckpoint": hex::encode(parent_hash),
            "baseBlock": base.number.to_string(),
            "pool": hex::encode(BASE_WETH_USDC),
        }));
        assert!(feed["dealer"].is_null());
        feed["outcome"].clone()
    };
    assert!(read_market("/markets").is_null());
    let follow = |chain_id, proof| Act::Follow { of: Anchor::Rollup { chain_id, at: parent.number, proof, headers_hex: vec![] } };
    n.reject(MarketAct::Claims { of: follow(BASE, op.clone()) }, "nothing of Ethereum's chain 1 was brought");
    n.claim(Act::Follow { of: Anchor::Ethereum { chain_id: 1, under_hex: hex::encode(parent_hash),
        headers_hex: vec![hex::encode(&capture["l1_header"][0])] } });
    n.reject(MarketAct::Claims { of: follow(ROBINHOOD, op.clone()) }, "not what the rollup's contract holds for final");
    for (id, h, proof) in [(BASE, &base, op), (ROBINHOOD, &hood, orbit)] {
        let act = follow(id, proof);
        let r = n.claim(act.clone());
        assert_eq!([num(&r["from"]), num(&r["to"])], [h.number; 2]);
        n.reject(MarketAct::Claims { of: act }, &format!("block {} of Ethereum's chain {id}, which this network follows already", h.number));
    }
    let wire = unhex(&n.get("/chains")["followed_hex"]);
    let followed = Followed::read(&mut BinReader::new(&wire)).unwrap();
    let mut seen = Seen::default();
    followed.seen(&mut seen);
    for (id, h) in [(1, &parent), (8453, &base), (4663, &hood)] {
        assert_eq!(seen.evm[&id].state_root(h.number), Some(&h.state));
    }
    let shown = Observation::Evm { feed: Feed::Evm { chain: BASE, account: BASE_WETH_USDC, slot: [0; 32] },
        time: base.number, account: capture["pool"].clone(), storage: capture["pool_slot0"].clone() };
    let price = number(&canonical.key.rule, std::slice::from_ref(&shown), &n.inst, &seen).unwrap();
    // Independently read sqrtPriceX96 from the captured slot0. The
    // canonical rule discards the low 64 bits before squaring.
    let word = &capture["pool_word"][0];
    assert_eq!(&word[12..16], &[0; 4]);
    let sqrt = u128::from(u64::from_be_bytes(word[16..24].try_into().unwrap()));
    assert_eq!((sqrt * sqrt * 1_000_000_000_000_000_000u128) >> 64, 1_540_444_315);
    assert_eq!(price, 1_540_444_315);
    let mut bytes = vec![];
    shown.write(&mut bytes);
    let show = Act::Show { market, shown_hex: hex::encode(bytes) };
    let before = n.shown(&market).nonce;
    assert_eq!(n.claim(show.clone())["shows"], 1);
    if read_market("/claims").is_null() { n.open_account(&user(115)); }
    let result = read_market("/claims");
    assert_eq!(read_market("/markets"), result);
    assert_eq!(num(&result["number"]), price);
    let pays: Vec<_> = result["pays"].as_array().unwrap().iter().map(num).collect();
    assert_eq!(pays, canonical.key.pays(&Outcome::Valid(price)).unwrap());
    assert_eq!(pays.iter().sum::<u64>(), canonical.key.q);
    assert!(pays.iter().filter(|n| **n > 0).count() > 1);
    assert_eq!(n.shown(&market).nonce, before + 1);
    n.reject(MarketAct::Claims { of: show }, "evidence that the market does not ask, or has already");
}

#[path = "multi_node/cash.rs"]
mod cash;

#[path = "multi_node/private_sync.rs"]
mod private_sync;

#[path = "multi_node/keyless.rs"]
mod keyless;

#[path = "multi_node/wallet_reader.rs"]
mod wallet_reader;

#[path = "multi_node/proof_notes_flow.rs"]
mod proof_notes_flow;

use solana_squared_node::book::{Assembled, DeskState, Entry, Env, PublicPart, again, assemble};

/// The same bytes go through the proposer's and the member's engines.
/// A fixture supplies the preceding block draw for agent episodes.
struct Pair {
    maker: Env,
    member: Env,
    state: DeskState,
}

impl Pair {
    fn new(m: &NetworkManifest, dir: &Path) -> Self {
        let maker = Env::new(m, None, &dir.join("maker")).unwrap();
        let member = Env::new(m, None, &dir.join("member")).unwrap();
        Self { state: DeskState::genesis(&member, m).unwrap(), maker, member }
    }

    fn batch(&mut self, entries: &[Entry], actions: Vec<MempoolAction>) -> Assembled {
        let items: Vec<_> = actions.into_iter().map(Into::into).collect();
        let public = PublicPart {
            slot: self.state.tip.slot + 1, inbox: self.state.ledger.inbox,
            deposits: entries.iter().map(|e| e.to_bytes().into()).collect(),
            prices: [1, 1, 1_000], tables: self.maker.tables_in(&items), items, ..Default::default()
        };
        let a = assemble(&mut self.maker, &self.state, &public, &[], true).unwrap();
        let wire = PublicPart::from_bytes(&public.to_bytes()).unwrap();
        let b = assemble(&mut self.member, &self.state, &wire, &[], false).unwrap();
        assert_eq!(a.header, b.header);
        assert_eq!(a.results, b.results);
        let bytes = a.after.to_bytes();
        assert_eq!(b.after.to_bytes(), bytes);
        assert_eq!(again(&mut self.member, &self.state, &a.script, &a.header).unwrap().to_bytes(), bytes);
        self.state = DeskState::from_bytes(&self.member, &bytes).unwrap();
        assert_eq!(self.state.ledger.commitment(), a.header.post_state);
        a
    }
}
