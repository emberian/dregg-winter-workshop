// SPDX-License-Identifier: AGPL-3.0-or-later
//! The anchors of Base and Robinhood Chain in a recorded state of Ethereum's mainnet, and small states with a fill and a token's storage on either chain.

use std::collections::HashMap;

use dreggference_wire::interchain::{CrossChainCoReceiptTerms, EVM_QUAD_DEPTH, SolanaOpenOrder, evm_quad_node_hash, solana_pool_scope};
use dreggference_wire::pool5_joinsplit_evm::evm_pool_scope;
use dreggference_wire::solana_fill::SolanaFillLane;

use super::*;
use crate::solana_squared::market_evidence::{Blocks, Shown, number};
use crate::solana_squared::market_rule::{Bits, Feed, Path, Read, Rule, Stat, Window};

const HERE: [u64; 4] = [7; 4];

// --- The mainnet ---

/// Ethereum's block 26,711,054 of 26 December 2026, with the contracts of both rollups opened in its state, and Uniswap's WETH and USDC pool in the state of Base's anchor.
struct Mainnet(HashMap<&'static str, Nodes>);

impl Mainnet {
    fn load() -> Self {
        let bytes = |s: &str| (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
        let line = |l: &'static str| {
            let mut parts = l.split(' ');
            (parts.next().unwrap(), parts.map(bytes).collect())
        };
        Mainnet(include_str!("../../../panzk-zkvm/tests/data/rollup_anchors.txt").lines().map(line).collect())
    }

    fn nodes(&self, name: &str) -> Nodes {
        self.0[name].clone()
    }

    fn one(&self, name: &str) -> Vec<u8> {
        self.0[name][0].clone()
    }

    fn word(&self, name: &str) -> Word {
        self.one(name).try_into().unwrap()
    }

    /// A receiver that has the block of Ethereum, and its number.
    fn seen(&self) -> (Seen, u64) {
        let mut l1 = Blocks::default();
        let last = l1.follow_to(&self.word("l1_hash"), &[self.one("l1_header")]).unwrap().unwrap();
        (Seen { evm: [(1, l1)].into(), ..Seen::default() }, last.number)
    }

    fn base(&self) -> OpStackAnchorProof {
        let raw = self.one("base_header");
        let block_hash = keccak256_hash(&raw);
        OpStackAnchorProof {
            account: self.nodes("registry"),
            logic: vec![self.nodes("registry_logic")],
            anchor: self.nodes("registry_anchor"),
            validity: std::array::from_fn(|i| self.nodes(&format!("validity{i}"))),
            parent_header: self.one("l1_header"),
            game: self.nodes("game"),
            code: self.one("game_code"),
            state_root: header(&raw, &block_hash).unwrap().state,
            message_passer_root: self.word("base_passer"),
            block_hash,
            header: raw,
        }
    }

    fn robinhood(&self) -> ArbitrumOrbitConfirmProof {
        let w: Vec<Word> = self.nodes("assertion").into_iter().map(|x| x.try_into().unwrap()).collect();
        let int = |w: &Word| u64::from_be_bytes(w[24..].try_into().unwrap());
        assert_eq!(w[5], small(1));
        ArbitrumOrbitConfirmProof {
            account: self.nodes("rollup"),
            logic: vec![self.nodes("rollup_logic0"), self.nodes("rollup_logic1")],
            confirmed: self.nodes("rollup_confirmed"),
            parent_assertion: w[0],
            block_hash: w[1],
            send_root: w[2],
            inbox_position: int(&w[3]),
            position_in_message: int(&w[4]),
            end_history_root: w[6],
            inbox_acc: w[7],
            header: self.one("robinhood_header"),
        }
    }
}

/// The rule that reads the lowest `n` bits of a slot at one block.
fn rule(chain: u64, account: Address, slot: Word, time: u64, n: u16) -> (Feed, Rule) {
    let feed = Feed::Evm { chain, account, slot };
    (feed.clone(), Rule::Path(Path { feed, read: Read::Whole(Bits { lo: 0, n }), window: Window::at(time), stat: Stat::Last }))
}

#[test]
fn the_mainnet_has_an_anchor_of_each() {
    let m = Mainnet::load();
    let (mut seen, at) = m.seen();
    assert_eq!(at, 26_711_054);
    let (hash, base) = seen.follow_rollup(&BASE, at, &Anchor::OpStack(m.base()), &[]).unwrap();
    assert_eq!((base.number, hash), (73_104_360, m.base().block_hash));
    let (_, hood) = seen.follow_rollup(&ROBINHOOD, at, &Anchor::Orbit(m.robinhood()), &[]).unwrap();
    assert_eq!(hood.number, 0x0875_e6cf);
    assert_eq!(seen.evm[&CHAIN_ID_BASE].state_root(base.number), Some(&base.state));
    assert_eq!(seen.evm[&CHAIN_ID_ROBINHOOD].state_root(hood.number), Some(&hood.state));

    // The price in Uniswap's pool on Base, for a market: 24 bits of `slot0` are its tick.
    let pool: Address = hex("d0b53d9277642d899df5c87a3966a349a798f224");
    let word = m.word("pool_word");
    let feed = Feed::Evm { chain: CHAIN_ID_BASE, account: pool, slot: [0; 32] };
    let tick = Rule::Path(Path { feed: feed.clone(), read: Read::Whole(Bits { lo: 160, n: 24 }), window: Window::at(base.number), stat: Stat::Last });
    let shown = |feed: &Feed| Shown::Evm { feed: feed.clone(), time: base.number, account: m.nodes("pool"), storage: m.nodes("pool_slot0") };
    let want = u64::from(word[9]) << 16 | u64::from(word[10]) << 8 | u64::from(word[11]);
    assert_eq!(number(&tick, &[shown(&feed)], &HERE, &seen).unwrap(), want);
    // The same proof is of no other chain.
    let (other, asked) = rule(CHAIN_ID_ROBINHOOD, pool, [0; 32], base.number, 24);
    assert!(number(&asked, &[shown(&other)], &HERE, &seen).is_err());
}

#[test]
fn an_anchor_is_of_its_contract_alone() {
    let m = Mainnet::load();
    let (seen, at) = m.seen();
    let refused = |r: &Rollup, a: Anchor| {
        let mut s = seen.clone();
        let e = s.follow_rollup(r, at, &a, &[]).unwrap_err();
        assert!(s.evm.len() == 1, "something was kept of it");
        e
    };
    let (b, h) = (Anchor::OpStack(m.base()), Anchor::Orbit(m.robinhood()));
    // The other chain's proof, and the testnets', whose contracts are on another chain or are none of this one's.
    refused(&BASE, h.clone());
    refused(&ROBINHOOD, b.clone());
    refused(&BASE_SEPOLIA, b.clone());
    refused(&ROBINHOOD_TESTNET, h.clone());
    refused(&Rollup { parent: CHAIN_ID_ETHEREUM, ..BASE_SEPOLIA }, b.clone());
    refused(&Rollup { parent: CHAIN_ID_ETHEREUM, ..ROBINHOOD_TESTNET }, h.clone());
    // A state that the receiver does not have.
    assert!(seen.clone().follow_rollup(&BASE, at + 1, &b, &[]).is_err());

    for i in 0..13 {
        let mut p = m.base();
        p.validity[i].clear();
        refused(&BASE, Anchor::OpStack(p));
    }
    let edits: [fn(&mut OpStackAnchorProof); 12] = [
        |p| p.parent_header[20] ^= 1,
        |p| p.state_root[0] ^= 1,
        |p| p.message_passer_root[31] ^= 1,
        |p| p.block_hash[7] ^= 1,
        |p| p.header[100] ^= 1,
        // The root claim, the implementation and the last byte of the game's code.
        |p| p.code[CLONE + 20] ^= 1,
        |p| p.code[65] ^= 1,
        |p| *p.code.last_mut().unwrap() ^= 1,
        |p| p.logic.clear(),
        |p| p.logic[0] = p.anchor.clone(),
        |p| p.anchor = p.logic[0].clone(),
        |p| p.game = p.account.clone(),
    ];
    for (i, edit) in edits.iter().enumerate() {
        let mut p = m.base();
        edit(&mut p);
        assert!(!refused(&BASE, Anchor::OpStack(p)).is_empty(), "edit {i}");
    }
    let edits: [fn(&mut ArbitrumOrbitConfirmProof); 11] = [
        |p| p.parent_assertion[0] ^= 1,
        |p| p.block_hash[0] ^= 1,
        |p| p.send_root[0] ^= 1,
        |p| p.inbox_position += 1,
        |p| p.position_in_message += 1,
        |p| p.end_history_root[0] ^= 1,
        |p| p.inbox_acc[0] ^= 1,
        |p| p.header[100] ^= 1,
        |p| p.logic.swap(0, 1),
        |p| p.logic.truncate(1),
        |p| p.confirmed = p.logic[0].clone(),
    ];
    for (i, edit) in edits.iter().enumerate() {
        let mut p = m.robinhood();
        edit(&mut p);
        assert!(!refused(&ROBINHOOD, Anchor::Orbit(p)).is_empty(), "edit {i}");
    }
}

// --- Small states ---

fn framed(short: u8, body: &[u8]) -> Vec<u8> {
    let n = body.len();
    let head = match n {
        0..=55 => vec![short + n as u8],
        56..=255 => vec![short + 56, n as u8],
        _ => vec![short + 57, (n >> 8) as u8, n as u8],
    };
    [head, body.to_vec()].concat()
}

fn text(b: &[u8]) -> Vec<u8> {
    if matches!(b, [x] if *x < 128) { b.to_vec() } else { framed(128, b) }
}

fn list(items: &[Vec<u8>]) -> Vec<u8> {
    framed(192, &items.concat())
}

/// A number without its leading zeros.
fn trimmed(b: &[u8]) -> Vec<u8> {
    text(&b[b.iter().take_while(|x| **x == 0).count()..])
}

fn int(n: u64) -> Vec<u8> {
    trimmed(&n.to_be_bytes())
}

/// A trie by the digits of its keys, none of which begins another.
#[derive(Clone)]
struct Trie(Vec<(Vec<u8>, Vec<u8>)>);

impl Trie {
    fn of(l: impl IntoIterator<Item = (Vec<u8>, Vec<u8>)>) -> Self {
        Trie(l.into_iter().map(|(k, v)| (k.iter().flat_map(|b| [b >> 4, b & 15]).collect(), v)).collect())
    }

    /// By the hashes of the keys, as states and storages are.
    fn hashed(l: impl IntoIterator<Item = (Vec<u8>, Vec<u8>)>) -> Self {
        Self::of(l.into_iter().map(|(k, v)| (keccak256_hash(&k).to_vec(), v)))
    }

    fn compact(digits: &[u8], leaf: bool) -> Vec<u8> {
        let (flag, odd) = (if leaf { 2 } else { 0 }, digits.len() % 2);
        let first = if odd == 1 { vec![(flag + 1) << 4 | digits[0]] } else { vec![flag << 4] };
        text(&[first, digits[odd..].chunks(2).map(|d| d[0] << 4 | d[1]).collect()].concat())
    }

    /// The length up to which all keys are one.
    fn shared(&self, at: usize) -> usize {
        let first = &self.0[0].0;
        (at..first.len()).find(|i| self.0.iter().any(|(k, _)| k[*i] != first[*i])).unwrap_or(first.len())
    }

    fn under(&self, at: usize, digit: u8) -> Trie {
        Trie(self.0.iter().filter(|(k, _)| k[at] == digit).cloned().collect())
    }

    fn node(&self, at: usize) -> Vec<u8> {
        let refer = |n: Vec<u8>| if n.len() < 32 { n } else { text(&keccak256_hash(&n)) };
        if let [(k, v)] = &self.0[..] {
            return list(&[Self::compact(&k[at..], true), text(v)]);
        }
        let to = self.shared(at);
        if to > at {
            return list(&[Self::compact(&self.0[0].0[at..to], false), refer(self.node(to))]);
        }
        let mut children: Nodes = (0..16).map(|d| self.under(at, d)).map(|t| if t.0.is_empty() { vec![0x80] } else { refer(t.node(at + 1)) }).collect();
        children.push(vec![0x80]);
        list(&children)
    }

    fn root(&self) -> Word {
        keccak256_hash(&self.node(0))
    }

    fn path(&self, key: &[u8]) -> Nodes {
        let digits: Vec<u8> = key.iter().flat_map(|b| [b >> 4, b & 15]).collect();
        let (mut t, mut at, mut out) = (self.clone(), 0, vec![]);
        while !t.0.is_empty() {
            let n = t.node(at);
            if at == 0 || n.len() >= 32 {
                out.push(n);
            }
            if t.0.len() == 1 {
                break;
            }
            let to = t.shared(at);
            if to > at {
                // An absence proof ends at the first divergent extension.
                if digits[at..to] != t.0[0].0[at..to] {
                    break;
                }
                at = to;
            } else {
                t = t.under(at, digits[at]);
                at += 1;
            }
        }
        out
    }

    fn hashed_path(&self, key: &[u8]) -> Nodes {
        self.path(&keccak256_hash(key))
    }
}

fn account(storage: &Trie, code: &Word) -> Vec<u8> {
    list(&[int(1), int(0), text(&storage.root()), text(code)])
}

fn stored(slots: &[(Word, Word)]) -> Trie {
    Trie::hashed(slots.iter().map(|(s, w)| (s.to_vec(), trimmed(w))))
}

/// A header with as many fields as one of the chain has.
fn header_of(chain: u64, parent: &Word, state: &Word, receipts: &Word, number: u64, stamp: u64) -> Vec<u8> {
    let mut l = vec![
        text(parent), text(&[1; 32]), text(&[2; 20]), text(state), text(&[3; 32]), text(receipts), text(&[0; 256]), int(0), int(number), int(30_000_000), int(21_000), int(stamp),
        text(&[4; 32]), text(&[5; 32]), text(&[0; 8]), int(7),
    ];
    if chain == CHAIN_ID_BASE {
        l.extend([text(&[6; 32]), int(0), int(0), text(&[7; 32]), text(&[8; 32])]);
    }
    list(&l)
}

/// The state root of a parent chain whose contract holds the block with the header `raw` for final, and what shows it. `version`: that of an output root.
fn settled(rollup: &Rollup, raw: &[u8], version: u8) -> (Word, Anchor) {
    controlled(rollup, raw, version, false, 1, 0, 0)
}

fn controlled(rollup: &Rollup, raw: &[u8], version: u8, blacklisted: bool, retired: u8, global: u8, local: u8) -> (Word, Anchor) {
    let block_hash = keccak256_hash(raw);
    let state_root = header(raw, &block_hash).unwrap().state;
    match rollup.settlement {
        Settlement::OpStack { registry, logic, anchor, clone, config } => {
            let passer = [6; 32];
            let claim = keccak256_hash(&[small(version), state_root, passer, block_hash].concat());
            let (game, code) = ([0x99; 20], [&clone[..], &[0xaa; 20], &claim, &[0xbb; 726]].concat());
            let [black, retirement, system] = OpStackConfig::registry_slots(word_of(game));
            let mut packed = small(109);
            packed[27] = retired;
            let mut config_word = small(2);
            config_word[10..30].copy_from_slice(&config.system);
            let mut slots = [logic, &[(anchor, word_of(game)), (retirement, packed), (system, config_word)]].concat();
            if blacklisted {
                slots.push((black, small(1)));
            }
            let storage = stored(&slots);
            let game_storage = stored(&[(small(0), small(2))]);
            let [implementation, sc, portal, feature] = OpStackConfig::system_slots();
            let sys = stored(&[(implementation, word_of(config.system_logic)), (sc, word_of(config.superchain)), (portal, word_of(config.portal))]);
            let [_, all, one] = config.superchain_slots();
            let mut pauses = vec![(implementation, word_of(config.superchain_logic))];
            for (slot, time) in [(all, global), (one, local)] {
                if time != 0 {
                    pauses.push((slot, small(time)));
                }
            }
            let sup = stored(&pauses);
            let state = Trie::hashed([
                (registry.to_vec(), account(&storage, &[1; 32])),
                (game.to_vec(), account(&game_storage, &keccak256_hash(&code))),
                (config.system.to_vec(), account(&sys, &[2; 32])),
                (config.superchain.to_vec(), account(&sup, &[3; 32])),
            ]);
            let proof = OpStackAnchorProof {
                parent_header: header_of(CHAIN_ID_BASE, &[0; 32], &state.root(), &[1; 32], 5, 9),
                validity: [
                    storage.hashed_path(&black), storage.hashed_path(&retirement), storage.hashed_path(&system), game_storage.hashed_path(&small(0)),
                    state.hashed_path(&config.system), sys.hashed_path(&implementation), sys.hashed_path(&sc), sys.hashed_path(&portal), sys.hashed_path(&feature),
                    state.hashed_path(&config.superchain), sup.hashed_path(&implementation), sup.hashed_path(&all), sup.hashed_path(&one),
                ],
                account: state.hashed_path(&registry),
                logic: logic.iter().map(|(s, _)| storage.hashed_path(s)).collect(),
                anchor: storage.hashed_path(&anchor),
                game: state.hashed_path(&game),
                code,
                state_root,
                message_passer_root: passer,
                block_hash,
                header: raw.to_vec(),
            };
            (state.root(), Anchor::OpStack(proof))
        }
        Settlement::Orbit { rollup: contract, logic, confirmed } => {
            let mut proof = ArbitrumOrbitConfirmProof {
                account: vec![],
                logic: vec![],
                confirmed: vec![],
                parent_assertion: [11; 32],
                block_hash,
                send_root: [12; 32],
                inbox_position: 345,
                position_in_message: 0,
                end_history_root: [13; 32],
                inbox_acc: [14; 32],
                header: raw.to_vec(),
            };
            let storage = stored(&[logic, &[(confirmed, proof.assertion())]].concat());
            let state = Trie::hashed([(contract.to_vec(), account(&storage, &[1; 32])), (vec![0x99; 20], account(&stored(&[(small(0), small(2))]), &[2; 32]))]);
            proof.account = state.hashed_path(&contract);
            proof.logic = logic.iter().map(|(s, _)| storage.hashed_path(s)).collect();
            proof.confirmed = storage.hashed_path(&confirmed);
            (state.root(), Anchor::Orbit(proof))
        }
    }
}

const VAULT: Address = [4; 20];
const CODE: Word = [0xc0; 32];
/// A token of a share, whose slot has a price in its lowest bits.
const TOKEN: Address = [0x33; 20];
const PRICE: u64 = 187_250_000;

/// Three blocks of a chain: a fill in the first, its root published in the second, both within a second; and one more, which is the anchor.
struct Chain {
    headers: [Vec<u8>; 3],
    state: Trie,
    token: Trie,
    /// By two transactions, of the first block and the second.
    across: Vec<u8>,
    /// All in one transaction of the second.
    atomic: Vec<u8>,
}

fn chain(rollup: Rollup) -> Chain {
    let lane = SolanaFillLane {
        program: [1; 32],
        genesis: [2; 32],
        origin_pool: [3; 32],
        chain_id: rollup.chain,
        vault: VAULT,
        target_pool: [5; 32],
        spine_scope: [6; 32],
    };
    let order = SolanaOpenOrder { salt: [7; 32] };
    let (origin, target) = (solana_pool_scope(&lane.program, &lane.genesis, &lane.origin_pool), evm_pool_scope(rollup.chain, &VAULT, &lane.target_pool));
    let terms = CrossChainCoReceiptTerms {
        origin_chain_scope: origin,
        target_chain_scope: target,
        origin_nullifier: [8; 32],
        sell_asset: [9; 32],
        sell_amount: 73,
        buy_asset: [0; 32],
        min_buy_amount: 19,
        receive_precommit: [10; 32],
        owner_root: [11; 32],
        target_proceeds_cm: [0; 32],
        expiry_timestamp: 1_700_000_100,
        drglink_bus_commit48: std::array::from_fn(|i| i as u8),
        nonce: order.intent_nonce(lane.scope()).unwrap(),
    };
    let stamp = 1_700_000_099u64;
    let stamp_word = { let mut w = [0; 32]; w[24..].copy_from_slice(&stamp.to_be_bytes()); w };
    let cm = terms.expected_evm_target_proceeds_cm(21);
    let (mut root, mut zero) = (cm, [0; 32]);
    for _ in 0..EVM_QUAD_DEPTH {
        root = evm_quad_node_hash(&[root, zero, zero, zero]);
        zero = evm_quad_node_hash(&[zero; 4]);
    }
    let log = |topics: &[Word], data: &[u8]| list(&[text(&VAULT), list(&topics.iter().map(|t| text(t)).collect::<Vec<_>>()), text(data)]);
    let inserted = log(&[keccak256_hash(b"NoteInserted(uint32,bytes32)"), [0; 32], cm], &[]);
    let filled = log(
        &[keccak256_hash(b"SolanaIntentFilledOnTarget(bytes32,bytes32,bytes32,bytes32,uint128,bytes32,uint64)"), terms.intent_id(), terms.fill_key(), terms.origin_chain_scope],
        &[[0xfe; 32], small(21), cm, stamp_word].concat(),
    );
    let published = log(&[keccak256_hash(b"RootCommitted(uint64,bytes32,uint64)"), small(1), root], &stamp_word);
    let receipt = |logs: &[Vec<u8>]| [vec![2], list(&[int(1), int(90_000), text(&[0; 256]), list(logs)])].concat();
    // The first transaction is the chain's own.
    let own = [vec![if rollup.chain == CHAIN_ID_BASE { 0x7e } else { 0x6a }], list(&[int(1), int(40_000), text(&[0; 256]), list(&[])])].concat();
    let first = Trie::of([(int(0), own.clone()), (int(1), receipt(&[inserted.clone(), filled.clone()]))]);
    let second = Trie::of([(int(0), own), (int(1), receipt(&[published.clone()])), (int(2), receipt(&[inserted, filled, published]))]);

    let pools = stored(&[(small(2), target), (small(9), small(1))]);
    let price = { let mut w = [0; 32]; w[24..].copy_from_slice(&PRICE.to_be_bytes()); w[0] = 0xff; w };
    let token = stored(&[(small(5), price), (small(6), small(1))]);
    let state = Trie::hashed([(VAULT.to_vec(), account(&pools, &CODE)), (TOKEN.to_vec(), account(&token, &[0x77; 32]))]);
    let one = header_of(rollup.chain, &[0; 32], &state.root(), &first.root(), 100, stamp);
    let two = header_of(rollup.chain, &keccak256_hash(&one), &state.root(), &second.root(), 101, stamp);
    let three = header_of(rollup.chain, &keccak256_hash(&two), &[0x55; 32], &[0x56; 32], 102, stamp);

    let bytes = [&lane.program[..], &lane.genesis, &lane.origin_pool, &rollup.chain.to_be_bytes(), &VAULT, &lane.target_pool, &lane.spine_scope, &order.salt, &terms.encode()].concat();
    let nodes = |l: Nodes| list(&l.iter().map(|n| text(n)).collect::<Vec<_>>());
    let evidence = |tag: &[u8], rest: Vec<Vec<u8>>| {
        list(&[vec![text(tag), text(&bytes), text(&two), nodes(state.hashed_path(&VAULT)), nodes(pools.hashed_path(&small(2)))], rest].concat())
    };
    let across = evidence(b"DRGFEV04", vec![text(&one), int(1), nodes(first.path(&int(1))), int(1), nodes(second.path(&int(1))), text(&[])]);
    let atomic = evidence(b"DRGFEV05", vec![int(2), nodes(second.path(&int(2))), text(&[])]);
    Chain { headers: [one, two, three], state, token, across, atomic }
}

/// A receiver whose Ethereum has the state root `root` at block 5.
fn receiver(root: &Word) -> Seen {
    let raw = header_of(CHAIN_ID_BASE, &[0; 32], root, &[1; 32], 5, 9);
    let mut l1 = Blocks::default();
    l1.follow(&keccak256_hash(&raw), &[raw]).unwrap();
    Seen { evm: [(CHAIN_ID_ETHEREUM, l1)].into(), ..Seen::default() }
}

#[test]
fn invalid_anchor_games_leave_no_block() {
    let raw = &chain(BASE).headers[2];
    for (blacklisted, retired, global, local, reason) in [
        (true, 1, 0, 0, "blacklisted"),
        (false, 2, 0, 0, "retired"),
        (false, 3, 0, 0, "retired"),
        (false, 1, 8, 0, "paused"),
        (false, 1, 0, 8, "paused"),
    ] {
        let (root, proof) = controlled(&BASE, raw, 0, blacklisted, retired, global, local);
        let mut seen = receiver(&root);
        let before = seen.evm.clone();
        let err = seen.follow_rollup(&BASE, 5, &proof, &[]).unwrap_err();
        assert!(err.contains(reason), "{err}");
        assert_eq!(seen.evm, before);
    }
}

#[test]
fn a_pause_expires_only_by_the_authenticated_parent_time() {
    let (root, mut proof) = controlled(&BASE, &chain(BASE).headers[2], 0, false, 1, 8, 0);
    let raw = header_of(CHAIN_ID_ETHEREUM, &[0; 32], &root, &[1; 32], 5, 7_884_008);
    let Anchor::OpStack(p) = &mut proof else { unreachable!() };
    p.parent_header = raw.clone();
    assert!(receiver(&root).follow_rollup(&BASE, 5, &proof, &[]).is_err());
    let mut blocks = Blocks::default();
    blocks.follow(&keccak256_hash(&raw), &[raw]).unwrap();
    let mut seen = Seen { evm: [(CHAIN_ID_ETHEREUM, blocks)].into(), ..Seen::default() };
    seen.follow_rollup(&BASE, 5, &proof, &[]).unwrap();
}

#[test]
fn fills_and_prices_of_both_chains() {
    for rollup in [BASE, ROBINHOOD] {
        let c = chain(rollup);
        let [one, two, three] = &c.headers;
        let (root, anchor) = settled(&rollup, three, 0);
        let mut seen = receiver(&root);
        let (block, last) = seen.follow_rollup(&rollup, 5, &anchor, &[two.clone()]).unwrap();
        assert_eq!((block, last.number), (keccak256_hash(two), 101));
        assert_eq!(seen.evm[&rollup.chain].len(), 2);
        seen.follow_rollup(&rollup, 5, &anchor, &[two.clone(), one.clone()]).unwrap();
        assert_eq!(seen.evm[&rollup.chain].len(), 3);

        // One record of the fill, whichever receipts show it.
        let [a, b] = [&c.across, &c.atomic].map(|e| fill(&rollup, &block, &VAULT, &CODE, e).unwrap());
        assert_eq!((a.note.amount, a.index, a.count, a.checkpoint), (21, 0, 1, block));
        assert_eq!(a, b);
        for e in [&c.across, &c.atomic] {
            // Under another block, for another vault, code and chain, and with any byte changed.
            assert!(fill(&rollup, &keccak256_hash(three), &VAULT, &CODE, e).is_err());
            assert!(fill(&rollup, &block, &[5; 20], &CODE, e).is_err());
            assert!(fill(&rollup, &block, &VAULT, &[1; 32], e).is_err());
            let other = if rollup == BASE { ROBINHOOD } else { BASE };
            assert!(fill(&other, &block, &VAULT, &CODE, e).is_err());
            for at in (0..e.len()).step_by(41) {
                let mut x = e.clone();
                x[at] ^= 1;
                assert!(fill(&rollup, &block, &VAULT, &CODE, &x).is_err(), "byte {at}");
            }
        }

        // The token's price for a market, at the block that the anchor's headers come down to.
        let (feed, price) = rule(rollup.chain, TOKEN, small(5), 101, 64);
        let shown = |time| Shown::Evm { feed: feed.clone(), time, account: c.state.hashed_path(&TOKEN), storage: c.token.hashed_path(&small(5)) };
        assert_eq!(number(&price, &[shown(101)], &HERE, &seen).unwrap(), PRICE);
        // A collar of 150 to 180 dollars pays its most, and the state of another block does not have it.
        let (floor, cap) = (150_000_000, 180_000_000);
        assert_eq!(number(&price, &[shown(101)], &HERE, &seen).unwrap().clamp(floor, cap) - floor, cap - floor);
        let (_, late) = rule(rollup.chain, TOKEN, small(5), 102, 64);
        assert!(number(&late, &[shown(102)], &HERE, &seen).is_err());
    }
}

#[test]
fn what_is_no_anchor_or_no_block_before_it() {
    for rollup in [BASE, ROBINHOOD] {
        let c = chain(rollup);
        let [one, two, three] = &c.headers;
        let (root, anchor) = settled(&rollup, three, 0);
        let refused = |root: &Word, r: &Rollup, a: &Anchor, headers: &[Vec<u8>]| {
            let mut s = receiver(root);
            assert!(s.follow_rollup(r, 5, a, headers).is_err() && s.evm.len() == 1);
        };
        // A block left out, one of another chain, and another state of Ethereum's.
        refused(&root, &rollup, &anchor, &[one.clone()]);
        refused(&root, &rollup, &anchor, &[header_of(rollup.chain, &[1; 32], &c.state.root(), &[1; 32], 101, 9)]);
        refused(&settled(&rollup, two, 0).0, &rollup, &anchor, &[]);
        // The contract runs other code than the receiver knows.
        let mut other = rollup;
        match &mut other.settlement {
            Settlement::OpStack { logic, .. } | Settlement::Orbit { logic, .. } => *logic = &[(IMPLEMENTATION, [1; 32])],
        }
        refused(&settled(&other, three, 0).0, &rollup, &settled(&other, three, 0).1, &[]);
    }
    // An output root of a version that is not zero.
    let c = chain(BASE);
    let (root, anchor) = settled(&BASE, &c.headers[2], 1);
    let e = receiver(&root).follow_rollup(&BASE, 5, &anchor, &[]).unwrap_err();
    assert!(e.contains("root claim is of"), "{e}");
    // A block hash and send root as a node of the rollup before BoLD has them, in the place of the assertion.
    let raw = &chain(ROBINHOOD).headers[2];
    let Settlement::Orbit { rollup: contract, logic, confirmed } = ROBINHOOD.settlement else { unreachable!() };
    let (_, Anchor::Orbit(mut p)) = settled(&ROBINHOOD, raw, 0) else { unreachable!() };
    let storage = stored(&[logic, &[(confirmed, keccak256_hash(&[p.block_hash, p.send_root].concat()))]].concat());
    let state = Trie::hashed([(contract.to_vec(), account(&storage, &[1; 32])), (vec![0x99; 20], account(&stored(&[(small(0), small(2))]), &[2; 32]))]);
    p.account = state.hashed_path(&contract);
    p.logic = logic.iter().map(|(s, _)| storage.hashed_path(s)).collect();
    p.confirmed = storage.hashed_path(&confirmed);
    let e = receiver(&state.root()).follow_rollup(&ROBINHOOD, 5, &Anchor::Orbit(p), &[]).unwrap_err();
    assert!(e.contains("confirmed last"), "{e}");
}
