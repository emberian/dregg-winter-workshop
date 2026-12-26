// SPDX-License-Identifier: AGPL-3.0-or-later
//! Numbers read from states: a pool of a ledger over a window of its batches, and Uniswap's pool in the state of Ethereum's mainnet before and after a recorded block.

use std::collections::HashMap;
use std::path::PathBuf;

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};

use super::*;
use crate::solana_squared::market_rule::{Bits, Path, Read, Rule, Stat, Window};
use crate::solana_squared::step::{account, chain};

const INST: Root = [7; 4];
const POOL: Root = [3, 1, 4, 1];
const TAG: Root = [9, 9, 9, 9];

/// The hashes of a pool's commitment, `((reserves, spot), ticks), tag`, which is the shape of `ClmmPool::commitment`.
struct Pool {
    commitment: Root,
    nodes: HashMap<Root, [Root; 2]>,
}

/// A pool whose price has the root `root`, of 64 bits after the point.
fn pool(root: u128) -> Pool {
    let mut nodes = HashMap::new();
    let mut h = |l: Root, r: Root| {
        let x = compress(&l, &r);
        nodes.insert(x, [l, r]);
        x
    };
    let inner = h([5; 4], [root as u64, (root >> 64) as u64, 77, 1]);
    let state = h(inner, chain(&[[1; 4], [2; 4]]));
    Pool { commitment: h(state, TAG), nodes }
}

/// The ledger after slot `slot`, with the pool in it.
fn ledger(slot: u64, p: &Pool) -> Ledger {
    let mut l = Ledger::genesis(vec![(POOL, account(&[8; 4], &p.commitment)), ([1, 2, 3, 4], account(&[8; 4], &[6; 4]))], &[]).unwrap();
    (l.slot, l.inbox) = (slot, slot / 2);
    l
}

/// Lean `poolFeed`, `priceOf`.
pub fn feed() -> Feed {
    Feed::Ledger { inst: INST, key: POOL, block: 4, way: vec![false, false, true] }
}
const PRICE: Read = Read::Square { a: Bits { lo: 0, n: 128 }, cut: 32, shift: 64, unit: 1_000_000 };

fn path(stat: Stat) -> Path {
    Path { feed: feed(), read: PRICE, window: Window { start: 10, every: 1, count: 4 }, stat }
}

/// The ledger's slots 10 to 14, with roots of 1, 2, 3, 2 and 9: what a receiver has of them, and the evidence of each.
pub fn history() -> (Seen, Vec<Shown>) {
    let (mut settled, mut shown) = (Settled::default(), vec![]);
    for (slot, root) in (10..).zip([1u128, 2, 3, 2, 9]) {
        let p = pool(root << 64);
        let l = ledger(slot, &p);
        settled.push(slot, l.root()).unwrap();
        shown.push(show_ledger(&feed(), slot, &l, &|x| p.nodes.get(x).copied()).unwrap());
    }
    (Seen { ledgers: [(INST, settled)].into(), ..Seen::default() }, shown)
}

/// Lean `path_table`, from the roots of a ledger.
#[test]
fn a_window_of_a_ledger_is_read_under_its_roots() {
    let (seen, shown) = history();
    let of = |stat, shown: &[Shown]| number(&Rule::Path(path(stat)), shown, &INST, &seen);
    let table = [
        (Stat::Last, 4_000_000),
        (Stat::Mean, 4_500_000),
        (Stat::Least, 1_000_000),
        (Stat::Most, 9_000_000),
        (Stat::Touches { up: true, level: 9_000_000 }, 1),
        (Stat::Touches { up: true, level: 10_000_000 }, 0),
        (Stat::Within { lo: 2_000_000, hi: 5_000_000 }, 2),
    ];
    table.iter().for_each(|(s, n)| assert_eq!(of(*s, &shown[..4]).unwrap(), *n, "{s:?}"));
    // A level that was touched takes the one slot, and nothing else does with fewer than all.
    assert_eq!(of(Stat::Touches { up: true, level: 9_000_000 }, &shown[2..3]).unwrap(), 1);
    for s in [Stat::Mean, Stat::Last, Stat::Touches { up: true, level: 10_000_000 }] {
        assert!(of(s, &shown[1..4]).is_err(), "{s:?}");
    }
    // The same in bytes.
    let mut b = vec![];
    shown.iter().for_each(|s| s.write(&mut b));
    println!("a slot of a ledger is shown in {} bytes", b.len() / shown.len());
    let mut r = &b[..];
    let back: Vec<Shown> = (0..5).map(|_| Shown::read(&mut r).unwrap()).collect();
    assert!(r.is_empty() && back == shown);
}

#[test]
fn nothing_else_is_read_under_a_root() {
    let (seen, shown) = history();
    let touched = Rule::Path(path(Stat::Touches { up: true, level: 9_000_000 }));
    let take = |s: &Shown, seen: &Seen| number(&touched, std::slice::from_ref(s), &INST, seen);
    take(&shown[2], &seen).unwrap();
    let with = |f: &dyn Fn(&mut u64, &mut Vec<u8>, &mut Vec<[Root; 2]>)| {
        let mut s = shown[2].clone();
        let Shown::Ledger { time, opening, way, .. } = &mut s else { unreachable!() };
        f(time, opening, way);
        s
    };
    // A rule on the ledger that its market is in, whichever that is, reads the same; and in another ledger it reads that one, which this receiver has not seen.
    let mut own = path(Stat::Touches { up: true, level: 9_000_000 });
    own.feed = Feed::Ledger { inst: Feed::HERE, key: POOL, block: 4, way: vec![false, false, true] };
    let mut here = shown[2].clone();
    if let Shown::Ledger { feed, .. } = &mut here { *feed = own.feed.clone() }
    let rule = Rule::Path(own);
    assert_eq!(number(&rule, std::slice::from_ref(&here), &INST, &seen).unwrap(), 1);
    assert!(number(&rule, std::slice::from_ref(&here), &[8; 4], &seen).is_err());
    // The state of one slot as another's, a slot the rule does not ask, any byte of the opening, and another price in the pool's state.
    assert!(take(&with(&|t, _, _| *t = 11), &seen).is_err());
    assert!(take(&shown[4], &seen).unwrap_err().contains("does not ask"));
    let n = with(&|_, _, _| ()).opening_len();
    for at in (0..n).step_by(97) {
        assert!(take(&with(&|_, o, _| o[at] ^= 1), &seen).is_err(), "byte {at}");
    }
    assert!(take(&with(&|_, _, w| w[2][1][1] += 1), &seen).is_err());
    assert!(take(&with(&|_, _, w| w.truncate(2)), &seen).is_err());
    assert!(number(&touched, &[shown[2].clone(), shown[2].clone()], &INST, &seen).is_err());
    // A receiver that has not seen a later slot settled does not know that this one is over, and one that follows another ledger knows nothing of it.
    let upto = |n: usize| {
        let mut s = Settled::default();
        seen.ledgers[&INST].iter().take(n).for_each(|(t, r)| s.push(t, *r).unwrap());
        Seen { ledgers: [(INST, s)].into(), ..Seen::default() }
    };
    assert!(take(&shown[2], &upto(3)).is_err() && take(&shown[2], &upto(4)).is_ok());
    assert!(take(&shown[2], &Seen { ledgers: [([8; 4], seen.ledgers[&INST].clone())].into(), ..Seen::default() }).is_err());
}

impl Shown {
    fn opening_len(&self) -> usize {
        if let Shown::Ledger { opening, .. } = self { opening.len() } else { 0 }
    }
}

/// Lean `joint_cell`, `off_condition_ignores`: two rules in one market, and one on condition of the other.
#[test]
fn rules_of_two_paths() {
    let (seen, shown) = history();
    let p = |s| Box::new(Rule::Path(path(s)));
    let high = || p(Stat::Most);
    let last = || p(Stat::Last);
    // The most is 9 million, in cell 1 of 2; the last is 4 million, in cell 2 of 3.
    let joint = Rule::Joint { a: high(), cuts: vec![5_000_000], b: last(), then: vec![1_000_000, 3_000_000] };
    assert_eq!(number(&joint, &shown[..4], &INST, &seen).unwrap(), 5);
    let given = |row, b| Rule::Given { a: p(Stat::Touches { up: true, level: 9_000_000 }), cuts: vec![1], row, b, then: vec![1_000_000, 3_000_000] };
    assert_eq!(number(&given(1, last()), &shown[..4], &INST, &seen).unwrap(), 2);
    // It was touched, so whoever bet on something given that it was not has its answer before the window ends.
    assert_eq!(number(&given(0, last()), &shown[2..3], &INST, &seen).unwrap(), 3);
    let median = Rule::Median(vec![path(Stat::Last), path(Stat::Least), path(Stat::Most)]);
    assert_eq!(number(&median, &shown[..4], &INST, &seen).unwrap(), 4_000_000);
    for r in [joint, given(1, last()), median] {
        let mut b = vec![];
        r.write(&mut b);
        assert!(r.sound());
        assert_eq!(Rule::read(&mut &b[..]).unwrap(), r);
    }
    // There is no other kind of rule than these.
    assert!((4..=u8::MAX).all(|kind| Rule::read(&mut &[kind; 512][..]).is_none()));
}

/// What a read makes of its bits, at their ends.
#[test]
fn reads_are_exact() {
    let x = [u64::MAX, 1, 0, 1 << 63];
    let whole = |lo, n| Read::Whole(Bits { lo, n }).of(&x);
    assert_eq!([whole(0, 64), whole(64, 64), whole(0, 65), whole(63, 2), whole(255, 1), whole(128, 127)], [u64::MAX, 1, u64::MAX, 3, 1, 0]);
    let ratio = |a, b, unit| Read::Ratio { a: Bits::word(a), b: Bits::word(b), unit }.of(&[7, 2, 0, u64::MAX]);
    assert_eq!([ratio(0, 1, 10), ratio(0, 2, 1), ratio(3, 1, 9), ratio(1, 3, 5)], [35, u64::MAX, u64::MAX, 0]);
    // Every shift against the product in 256 bits.
    for (root, unit) in [(u64::MAX, u64::MAX), (3 << 40, 1_000_000_007), (1 << 32, 1), (12_345_678_901, 999_999_999_989)] {
        for shift in 0..=64u8 {
            let bits = Bits::word(0);
            let (s, u) = (u128::from(root).pow(2), u128::from(unit));
            let (hi, lo) = ((s >> 64) * u + ((s as u64 as u128 * u) >> 64), (s as u64 as u128 * u) as u64);
            let exact = (0..=shift).fold((hi, lo), |(h, l), i| if i == 0 { (h, l) } else { (h >> 1, l >> 1 | (h as u64) << 63) });
            let want = if exact.0 == 0 { exact.1 } else { u64::MAX };
            assert_eq!(Read::Square { a: bits, cut: 0, shift, unit }.of(&[root, 0, 0, 0]), want, "{root} {unit} {shift}");
            let back = (u << shift) / s;
            assert_eq!(Read::Inverse { a: bits, cut: 0, shift, unit }.of(&[root, 0, 0, 0]), u64::try_from(back).unwrap_or(u64::MAX));
        }
    }
    assert_eq!(Read::Inverse { a: Bits::word(1), cut: 0, shift: 9, unit: 1 }.of(&[1, 0, 0, 0]), u64::MAX);
}

// --- Ethereum ---

fn keccak256_hash(b: &[u8]) -> [u8; 32] {
    HostKeccak256.keccak256(b)
}

fn unhex(s: &str) -> Vec<u8> {
    let s = s.trim_start_matches("0x");
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}

/// The items of an RLP list, each with its header, or the bytes of a string.
fn rlp(b: &[u8]) -> (bool, Vec<u8>, usize) {
    let long = |n: usize| b[1..=n].iter().fold(0usize, |x, y| x << 8 | usize::from(*y));
    let (list, at, n) = match b[0] {
        t @ 0..=127 => return (false, vec![t], 1),
        t @ 128..=183 => (false, 1, usize::from(t) - 128),
        t @ 184..=191 => (false, usize::from(t) - 182, long(usize::from(t) - 183)),
        t @ 192..=247 => (true, 1, usize::from(t) - 192),
        t => (true, usize::from(t) - 246, long(usize::from(t) - 247)),
    };
    (list, b[at..at + n].to_vec(), at + n)
}

fn items(b: &[u8]) -> Vec<Vec<u8>> {
    let (_, mut body, _) = rlp(b);
    let mut out = vec![];
    while !body.is_empty() {
        let n = rlp(&body).2;
        out.push(body.drain(..n).collect());
    }
    out
}

/// The nodes from `root` to `key`, out of `all`, as `eth_getProof` lists them; and the value there.
fn walk(all: &HashMap<[u8; 32], Vec<u8>>, root: [u8; 32], key: &[u8; 32]) -> (Vec<Vec<u8>>, Vec<u8>) {
    let nibbles: Vec<u8> = key.iter().flat_map(|b| [b >> 4, b & 15]).collect();
    let (mut proof, mut node, mut at) = (vec![all[&root].clone()], all[&root].clone(), 0);
    loop {
        let l = items(&node);
        let next = if l.len() == 17 {
            at += 1;
            l[usize::from(nibbles[at - 1])].clone()
        } else {
            let path = rlp(&l[0]).1;
            if path[0] >> 4 >= 2 {
                return (proof, rlp(&l[1]).1);
            }
            at += 2 * path.len() - 2 + usize::from(path[0] >> 4);
            l[1].clone()
        };
        node = match rlp(&next) {
            (false, h, _) => {
                let n = all[&<[u8; 32]>::try_from(h).unwrap()].clone();
                proof.push(n.clone());
                n
            }
            _ => next,
        };
    }
}

/// `slot0` of Uniswap's USDC and WETH pool, after blocks 26,651,202 and 26,651,203 of the mainnet.
#[test]
fn a_price_of_ethereums_mainnet() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../consensus/ethcap/mainnet/26651203");
    let mut all = HashMap::new();
    for f in ["pre.nodes", "post.nodes"] {
        let b = std::fs::read(dir.join(f)).unwrap();
        let mut at = 0;
        while at < b.len() {
            let n = rlp(&b[at..]).2;
            all.insert(keccak256_hash(&b[at..at + n]), b[at..at + n].to_vec());
            at += n;
        }
    }
    let block = std::fs::read_to_string(dir.join("block.json")).unwrap();
    // The strings after a name, up to the end of its list.
    let strings = |name: &str| -> Vec<Vec<u8>> {
        let from = &block[block.find(&format!("\"{name}\":")).unwrap() + name.len() + 3..];
        let end = if from.trim_start().starts_with('[') { from.find(']') } else { from.find(',') };
        from[..end.unwrap()].split('"').filter(|x| x.starts_with("0x")).map(unhex).collect()
    };
    let headers: Vec<Vec<u8>> = strings("headers").into_iter().rev().take(5).collect();
    let head: [u8; 32] = strings("hash")[0].clone().try_into().unwrap();
    let mut blocks = Blocks::default();
    blocks.follow(&head, &headers).unwrap();
    assert_eq!(blocks.0.keys().copied().collect::<Vec<_>>(), (26_651_199..=26_651_203).collect::<Vec<_>>());
    // Headers that do not hang together, or under another head.
    let mut other = headers.clone();
    other.remove(1);
    assert!(Blocks::default().follow(&head, &other).is_err() && Blocks::default().follow(&[1; 32], &headers).is_err());

    let account: [u8; 20] = unhex("88e6a0c2ddd26feeb64f039a2c41296fcb3f5640").try_into().unwrap();
    let feed = Feed::Evm { chain: 1, account, slot: [0; 32] };
    let shown: Vec<Shown> = (26_651_202..=26_651_203u64).map(|time| {
        let (a, leaf) = walk(&all, blocks.0[&time], &keccak256_hash(&account));
        let storage = rlp(&items(&leaf)[2]).1.try_into().unwrap();
        let (s, _) = walk(&all, storage, &keccak256_hash(&[0; 32]));
        Shown::Evm { feed: feed.clone(), time, account: a, storage: s }
    }).collect();
    let seen = Seen { evm: [(1, blocks)].into(), ..Seen::default() };
    // `sqrtPriceX96` is the lowest 160 bits, the root of wei of WETH for a unit of USDC: 10^18 wei in units of USDC, so dollars with six places.
    let price = |stat| Rule::Path(Path {
        feed: feed.clone(),
        read: Read::Inverse { a: Bits { lo: 0, n: 160 }, cut: 80, shift: 32, unit: 1_000_000_000_000_000_000 },
        window: Window { start: 26_651_202, every: 1, count: 2 },
        stat,
    });
    let [lo, hi, mean, last] = [Stat::Least, Stat::Most, Stat::Mean, Stat::Last].map(|s| number(&price(s), &shown, &INST, &seen).unwrap());
    println!("ETH in USDC over two blocks of the mainnet: {lo} to {hi}, mean {mean}, last {last} (six places)");
    // The tick beside the root says the same price, to its step of a ten-thousandth.
    let tick = Rule::Path(Path { feed: feed.clone(), read: Read::Whole(Bits { lo: 160, n: 24 }), window: Window::at(26_651_203), stat: Stat::Last });
    let t = number(&tick, &shown[1..], &INST, &seen).unwrap();
    let by_tick = 1e18 / 1.0001f64.powi(t as i32);
    assert!((last as f64 / by_tick - 1.0).abs() < 2e-4, "{last} and {by_tick}");
    assert!(lo <= mean && mean <= hi && lo > 100_000_000);

    // Another slot's proof, a node changed, one left out, and one block's proof under the next.
    let edits: [&dyn Fn(&mut Shown); 4] = [
        &|s| if let Shown::Evm { feed: Feed::Evm { slot, .. }, .. } = s { slot[31] = 1 },
        &|s| if let Shown::Evm { storage, .. } = s { let n = storage.last_mut().unwrap(); *n.last_mut().unwrap() ^= 1 },
        &|s| if let Shown::Evm { account, .. } = s { account.pop(); },
        &|s| if let Shown::Evm { time, .. } = s { *time = 26_651_202 },
    ];
    for (i, edit) in edits.iter().enumerate() {
        let mut s = shown[1].clone();
        edit(&mut s);
        assert!(number(&price(Stat::Touches { up: true, level: 1 }), &[s], &INST, &seen).is_err(), "edit {i}");
    }
    let mut b = vec![];
    shown[1].write(&mut b);
    println!("a block of Ethereum is shown in {} bytes", b.len());
    assert_eq!(Shown::read(&mut &b[..]).unwrap(), shown[1]);
}

/// Zero-signer multi-chain (`Rule::Joint` & `Rule::Given` over `.evm` + `.ledger`) resolution anchored directly to a
/// finalized `EthStep` 92-word public I/O vector (`MarketBridge.ethStep_to_market_evidence`, `Solana.MarketAccount.accounts_agree`).
#[test]
fn beacon_eth_step_anchors_multichain_evm_and_ledger_market() {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../consensus/ethcap/mainnet/26651203");
    let mut all = HashMap::new();
    for f in ["pre.nodes", "post.nodes"] {
        let b = std::fs::read(dir.join(f)).unwrap();
        let mut at = 0;
        while at < b.len() {
            let n = rlp(&b[at..]).2;
            all.insert(keccak256_hash(&b[at..at + n]), b[at..at + n].to_vec());
            at += n;
        }
    }
    let block = std::fs::read_to_string(dir.join("block.json")).unwrap();
    let strings = |name: &str| -> Vec<Vec<u8>> {
        let from = &block[block.find(&format!("\"{name}\":")).unwrap() + name.len() + 3..];
        let end = if from.trim_start().starts_with('[') { from.find(']') } else { from.find(',') };
        from[..end.unwrap()].split('"').filter(|x| x.starts_with("0x")).map(unhex).collect()
    };
    let headers: Vec<Vec<u8>> = strings("headers").into_iter().rev().take(5).collect();
    let tip_state_root: [u8; 32] = rlp(&items(&headers[0])[3]).1.try_into().unwrap();

    // Pack finalized sOut.stateRoot into EthStep's 92-word public I/O vector (words 67..75, big-endian u32 limbs).
    let mut step_pub_io = vec![0u64; ETH_STEP_PUB_IO_WORDS];
    for i in 0..8 {
        let limb = u32::from_be_bytes(tip_state_root[4 * i..4 * i + 4].try_into().unwrap());
        step_pub_io[ETH_STEP_OUT_STATE_ROOT_OFFSET + i] = u64::from(limb);
    }
    assert_eq!(eth_step_out_state_root(&step_pub_io).unwrap(), tip_state_root);

    // Anchor tip + 4 parent headers via EthStep public I/O (no pre-trusted block hash required).
    let mut blocks = Blocks::default();
    let tip_num = blocks.anchor_eth_step_io(&step_pub_io, &headers[0], &headers[1..]).unwrap();
    assert_eq!(tip_num, 26_651_203);
    assert_eq!(blocks.state_root(26_651_203), Some(&tip_state_root));
    assert_eq!(blocks.0.keys().copied().collect::<Vec<_>>(), (26_651_199..=26_651_203).collect::<Vec<_>>());

    // Negative tamper checks on EthStep & Beacon state-root anchoring.
    assert!(eth_step_out_state_root(&step_pub_io[..91]).is_err());
    let mut over_u32 = step_pub_io.clone();
    over_u32[ETH_STEP_OUT_STATE_ROOT_OFFSET] = 1u64 << 32;
    assert!(Blocks::default().anchor_eth_step_io(&over_u32, &headers[0], &[]).is_err());
    let mut wrong_sr = step_pub_io.clone();
    wrong_sr[ETH_STEP_OUT_STATE_ROOT_OFFSET] ^= 1;
    assert!(Blocks::default().anchor_eth_step_io(&wrong_sr, &headers[0], &[]).is_err());
    let mut gapped = headers[1..].to_vec();
    gapped.remove(0);
    assert!(Blocks::default().anchor_eth_step_io(&step_pub_io, &headers[0], &gapped).is_err());
    let mut bad_root = tip_state_root;
    bad_root[0] ^= 0xff;
    assert!(blocks.anchor_state_root(26_651_203, bad_root).is_err());

    // Combine finalized Ethereum mainnet Uniswap V3 slot0 (.evm) with a settled Solana² ledger pool (.ledger) in zero-signer Joint & Given rules.
    let (mut seen, ledger_shown) = history();
    seen.evm.insert(1, blocks.clone());

    let account: [u8; 20] = unhex("88e6a0c2ddd26feeb64f039a2c41296fcb3f5640").try_into().unwrap();
    let evm_feed = Feed::Evm { chain: 1, account, slot: [0; 32] };
    let evm_shown: Vec<Shown> = (26_651_202..=26_651_203u64)
        .map(|time| {
            let (a, leaf) = walk(&all, blocks.0[&time], &keccak256_hash(&account));
            let storage = rlp(&items(&leaf)[2]).1.try_into().unwrap();
            let (s, _) = walk(&all, storage, &keccak256_hash(&[0; 32]));
            Shown::Evm { feed: evm_feed.clone(), time, account: a, storage: s }
        })
        .collect();

    let evm_price_path = Path {
        feed: evm_feed,
        read: Read::Inverse { a: Bits { lo: 0, n: 160 }, cut: 80, shift: 32, unit: 1_000_000_000_000_000_000 },
        window: Window { start: 26_651_202, every: 1, count: 2 },
        stat: Stat::Mean,
    };
    let evm_mean = number(&Rule::Path(evm_price_path.clone()), &evm_shown, &INST, &seen).unwrap();
    assert!(evm_mean > 100_000_000);

    // Multi-chain Joint rule: cell row from Ethereum mainnet Uniswap V3 TWAP mean, column from Solana² ledger max price (9_000_000).
    let multichain_joint = Rule::Joint {
        a: Box::new(Rule::Path(evm_price_path.clone())),
        cuts: vec![evm_mean],
        b: Box::new(Rule::Path(path(Stat::Most))),
        then: vec![5_000_000, 10_000_000],
    };
    let mut combined_shown = evm_shown.clone();
    combined_shown.extend_from_slice(&ledger_shown[..4]);
    // evm_mean >= cuts[0] -> row 1 of 2; ledger Most = 9_000_000 in [5_000_000, 10_000_000) -> col 1 of 3 -> cell 1 * 3 + 1 = 4.
    assert_eq!(number(&multichain_joint, &combined_shown, &INST, &seen).unwrap(), 4);

    // Multi-chain Given rule: off-condition branch settles immediately from Ethereum L1 evidence alone without needing ledger openings.
    let multichain_given_off = Rule::Given {
        a: Box::new(Rule::Path(evm_price_path)),
        cuts: vec![evm_mean],
        row: 0,
        b: Box::new(Rule::Path(path(Stat::Last))),
        then: vec![1_000_000, 3_000_000],
    };
    assert_eq!(number(&multichain_given_off, &evm_shown, &INST, &seen).unwrap(), 3);
}
