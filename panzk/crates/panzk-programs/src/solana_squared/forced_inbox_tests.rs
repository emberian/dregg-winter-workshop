// SPDX-License-Identifier: AGPL-3.0-or-later
//! Batches against an inbox in small states of each chain, and entries through strangers' programs.

use dsig_solana_wire::sealed::{commitment, signers_digest};

use super::*;
use crate::solana_squared::market_evidence::Blocks;

const INBOX: [u8; 20] = [0x1b; 20];
const VAULT: Word = [7; 32];
const LAG: u64 = 600;
const WINDOW: u64 = 900;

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

/// A trie by the digits of the hashes of its keys.
struct Trie(Vec<([u8; 64], Vec<u8>)>);

fn digits(key: &[u8]) -> [u8; 64] {
    let h = keccak(key);
    std::array::from_fn(|i| if i % 2 == 0 { h[i / 2] >> 4 } else { h[i / 2] & 15 })
}

impl Trie {
    /// The node over the keys that begin with the `at` first digits of `key`, and those on the way from it down to `key`.
    fn node(&self, key: &[u8; 64], at: usize) -> (Vec<u8>, Nodes) {
        let under: Vec<_> = self.0.iter().filter(|e| e.0[..at] == key[..at]).collect();
        let compact = |d: &[u8], leaf: u8| {
            let first = if d.len() % 2 == 1 { vec![(leaf + 1) << 4 | d[0]] } else { vec![leaf << 4] };
            text(&[first, d[d.len() % 2..].chunks(2).map(|d| d[0] << 4 | d[1]).collect()].concat())
        };
        let refer = |n: &Vec<u8>| if n.len() < 32 { n.clone() } else { text(&keccak(n)) };
        if let [(k, v)] = under[..] {
            return (list(&[compact(&k[at..], 2), text(v)]), vec![]);
        }
        let first = under[0].0;
        let to = (at..64).find(|i| under.iter().any(|e| e.0[*i] != first[*i])).unwrap();
        if to > at {
            let n = self.node(&first, to).0;
            // What is under it is on the way only to a key that goes there.
            let below = if key[..to] == first[..to] { [vec![n.clone()], self.node(key, to).1].concat() } else { vec![] };
            return (list(&[compact(&first[at..to], 0), refer(&n)]), below);
        }
        let (mut children, mut below) = (vec![], vec![]);
        for d in 0..16 {
            let mut k = *key;
            k[at] = d;
            if !under.iter().any(|e| e.0[at] == d) {
                children.push(vec![0x80]);
                continue;
            }
            let (n, rest) = self.node(&k, at + 1);
            children.push(refer(&n));
            if d == key[at] {
                below = [vec![n], rest].concat();
            }
        }
        children.push(vec![0x80]);
        (list(&children), below)
    }

    fn root(&self) -> Word {
        keccak(&self.node(&self.0[0].0, 0).0)
    }

    fn path(&self, key: &[u8]) -> Nodes {
        let (n, below) = self.node(&digits(key), 0);
        // A node of fewer than 32 bytes is in the one above it.
        std::iter::once(n).chain(below.into_iter().filter(|n| n.len() >= 32)).collect()
    }
}

/// An inbox on a chain, after one block.
struct World {
    header: Vec<u8>,
    hash: Word,
    seen: Seen,
    state: Trie,
    storage: Trie,
}

fn world(chain: u64, number: u64, stamp: u64, entries: &[ForcedEntry]) -> World {
    let mut words = vec![(LEN, small(entries.len() as u64))];
    let mut c = [0; 32];
    for (n, e) in (0..).zip(entries) {
        c = e.link(&c, n);
        words.extend((0..).zip([c, small(e.time), e.who(), e.digest]).map(|(j, w)| (cell(n + 1, j), w)));
    }
    let storage = Trie(words.iter().filter(|w| w.1 != [0; 32]).map(|(k, w)| (digits(k), trimmed(w))).collect());
    let root = if storage.0.is_empty() { keccak(&[0x80]) } else { storage.root() };
    let account = |root: &Word| list(&[vec![1], vec![0x80], text(root), text(&[5; 32])]);
    let state = Trie(vec![(digits(&INBOX), account(&root)), (digits(&[9; 20]), account(&keccak(&[0x80])))]);
    let mut fields = vec![vec![0x80]; 16];
    (fields[0], fields[3]) = (text(&[3; 32]), text(&state.root()));
    (fields[8], fields[11]) = (trimmed(&number.to_be_bytes()), trimmed(&stamp.to_be_bytes()));
    let header = list(&fields);
    let hash = keccak(&header);
    let mut blocks = Blocks::default();
    blocks.follow(&hash, &[header.clone()]).unwrap();
    World { header, hash, seen: Seen { evm: [(chain, blocks)].into(), ..Seen::default() }, state, storage }
}

impl World {
    fn storage(&self, slot: Word) -> Nodes {
        if self.storage.0.is_empty() { vec![] } else { self.storage.path(&slot) }
    }

    /// What a batch shows that takes entries up to `to` of `len`.
    fn open(&self, to: u64, len: u64) -> InboxOpening {
        InboxOpening {
            header: self.header.clone(),
            account: self.state.path(&INBOX),
            len: self.storage(LEN),
            chain: self.storage(cell(to, 0)),
            left: (to < len).then(|| self.storage(cell(to + 1, 1))),
        }
    }
}

/// Entries 100 seconds apart, from 1,000 on.
fn entries(n: u64) -> Vec<ForcedEntry> {
    (0..n).map(|i| ForcedEntry::of(if i % 2 == 0 { ForcedKind::Trade } else { ForcedKind::PocketExit }, [i as u8 + 1; 20], format!("payload {i}").as_bytes(), 1_000 + 100 * i)).collect()
}

fn rule(chain: u64) -> CrossL1ForcedInboxVerifier {
    CrossL1ForcedInboxVerifier::new(chain, INBOX, LAG, WINDOW).unwrap()
}

fn unhex(s: &str) -> Word {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}

// --- The rule ---

/// The chain by an implementation of Keccak-256 that is not this one, over the words that Lean's `link` has.
#[test]
fn a_chain_has_the_contracts_bytes() {
    let e = [ForcedEntry::of(ForcedKind::Trade, [0x11; 20], b"a trade", 1_000), ForcedEntry::of(ForcedKind::PocketExit, [0x22; 20], b"an order", 1_012)];
    let c = Cursor::default().after(&e[..1]).unwrap();
    assert_eq!((c.taken, c.chain), (1, unhex("2cb5af96370b18e802b337ba7421ddfb44a427e29a3e346347311a3c0cd88aca")));
    let c = c.after(&e[1..]).unwrap();
    assert_eq!((c.taken, c.chain), (2, unhex("9a8c4e4882c17496b12440669955d46f95c268fb322f46856f03f440f62a0230")));
    assert_eq!(Cursor::default().after(&e), Some(c));
}

#[test]
fn a_call_has_its_payload_whole() {
    for n in [1, 28, 29, 32, 33, 376 + 14] {
        let p = vec![0xab; n];
        let b = force_call(ForcedKind::PocketExit, &[2; 20], &p).unwrap();
        assert!(b[..4] == FORCE && b[35] == 2 && b[48..68] == [2; 20] && b[99] == 96 && b[132..132 + n] == p[..]);
        assert_eq!((number(&b[100..132].try_into().unwrap()), b.len()), (Some(n as u64), 132 + n.div_ceil(32) * 32));
    }
    assert!(force_call(ForcedKind::Trade, &[2; 20], &[]).is_err() && force_call(ForcedKind::Trade, &[0; 20], b"x").is_err());
    assert!(force_call(ForcedKind::Trade, &[2; 20], &vec![0; PAYLOAD_LIMIT]).is_err());
}

#[test]
fn a_batch_takes_entries_on_each_chain() {
    assert!(CrossL1ForcedInboxVerifier::new(10, INBOX, LAG, WINDOW).is_err());
    let e = entries(7);
    for chain in INBOX_CHAINS {
        let w = world(chain, 50, 1_700, &e);
        let r = rule(chain);
        // All of them, and in two batches.
        let all = r.advance(&w.seen, &w.hash, 1_800, &Cursor::default(), &e, &w.open(7, 7)).unwrap();
        assert_eq!(all, Cursor::default().after(&e).unwrap());
        let some = r.advance(&w.seen, &w.hash, 1_800, &Cursor::default(), &e[..3], &w.open(3, 7)).unwrap();
        assert_eq!(r.advance(&w.seen, &w.hash, 1_800, &some, &e[3..], &w.open(7, 7)).unwrap(), all);
        // None, while none is over its time.
        assert_eq!(r.advance(&w.seen, &w.hash, 1_800, &some, &[], &w.open(3, 7)).unwrap(), some);
        assert_eq!(r.advance(&w.seen, &w.hash, 1_800, &all, &[], &w.open(7, 7)).unwrap(), all);
        // Another chain's receiver has no such block.
        let other = INBOX_CHAINS.into_iter().find(|c| *c != chain).unwrap();
        assert!(rule(other).advance(&w.seen, &w.hash, 1_800, &Cursor::default(), &e, &w.open(7, 7)).unwrap_err().contains("does not have"));
    }
    // An inbox that nobody has sent anything.
    let w = world(1, 50, 1_700, &[]);
    assert_eq!(rule(1).advance(&w.seen, &w.hash, 1_800, &Cursor::default(), &[], &w.open(0, 0)).unwrap(), Cursor::default());
}

/// Lean `no_batch_leaves_it_behind`, and that the bounds are the last seconds at which a batch settles.
#[test]
fn an_entry_is_not_left_behind_for_long() {
    let e = entries(3);
    let r = rule(8_453);
    let go = |stamp, now, take: usize| {
        let w = world(8_453, 50, stamp, &e);
        r.advance(&w.seen, &w.hash, now, &Cursor::default(), &e[..take], &w.open(take as u64, 3))
    };
    // The block may be `LAG` old and no older.
    assert!(go(1_300, 1_300 + LAG, 3).is_ok());
    assert!(go(1_300, 1_301 + LAG, 3).unwrap_err().contains("lag"));
    // The first entry left behind has waited since 1,000, or since 1,100 when one is taken.
    assert!(go(1_900, 1_000 + WINDOW, 0).is_ok());
    assert!(go(1_900, 1_001 + WINDOW, 0).unwrap_err().contains("over its time"));
    assert!(go(1_900, 1_100 + WINDOW, 1).is_ok());
    assert!(go(1_900, 1_101 + WINDOW, 1).unwrap_err().contains("over its time"));
    // After the deadline: a recent block shows the entry, and one from before it is too old. Only a batch that takes it settles.
    let late = r.deadline(1_000) + 1;
    assert_eq!(late, 1_901);
    let old = world(8_453, 40, 999, &[]);
    assert!(r.advance(&old.seen, &old.hash, late, &Cursor::default(), &[], &old.open(0, 0)).unwrap_err().contains("lag"));
    assert!(go(late, late, 0).is_err() && go(late, late, 1).is_ok());
}

#[test]
fn a_batch_says_nothing_else_of_the_inbox() {
    let e = entries(5);
    let (w, r) = (world(1, 50, 1_700, &e), rule(1));
    let start = Cursor::default();
    let go = |from: &Cursor, l: &[ForcedEntry], o: &InboxOpening| r.advance(&w.seen, &w.hash, 1_800, from, l, o);
    go(&start, &e[..4], &w.open(4, 5)).unwrap();
    // Each part of an entry; two in the other order, one left out, and one more.
    let edits: [fn(&mut Vec<ForcedEntry>); 9] = [
        |l| l[1].kind = ForcedKind::Trade,
        |l| l[1].recipient[19] ^= 1,
        |l| l[1].digest[0] ^= 1,
        |l| l[1].time += 1,
        |l| l[1].recipient = [0; 20],
        |l| l.swap(1, 2),
        |l| drop(l.remove(1)),
        |l| l.push(l[0].clone()),
        |l| l.extend(l.clone()),
    ];
    for (i, edit) in edits.iter().enumerate() {
        let mut l = e[..4].to_vec();
        edit(&mut l);
        let to = l.len().min(5) as u64;
        assert!(go(&start, &l, &w.open(4, 5)).is_err() && go(&start, &l, &w.open(to, 5)).is_err(), "edit {i}");
    }
    // Another cursor than the vault's.
    let mut off = start;
    off.chain[0] = 1;
    assert!(go(&off, &e[..4], &w.open(4, 5)).is_err());
    assert!(go(&Cursor { taken: 1, ..start }, &e[..3], &w.open(4, 5)).is_err());
    // What is left behind is said, and is the next one.
    let edits: [fn(&World, &mut InboxOpening); 8] = [
        |_, o| o.left = None,
        |w, o| o.left = Some(w.storage(cell(4, 1))),
        |w, o| o.len = w.storage(cell(4, 1)),
        |w, o| o.chain = w.storage(cell(5, 0)),
        |_, o| drop(o.account.pop()),
        |_, o| *o.chain.last_mut().unwrap().last_mut().unwrap() ^= 1,
        // Another time in the header.
        |_, o| *o.header.last_mut().unwrap() ^= 1,
        |_, o| o.header[50] ^= 1,
    ];
    for (i, edit) in edits.iter().enumerate() {
        let mut o = w.open(4, 5);
        edit(&w, &mut o);
        assert!(go(&start, &e[..4], &o).is_err(), "edit {i}");
    }
    let mut o = w.open(5, 5);
    o.left = Some(w.storage(cell(5, 1)));
    assert!(go(&start, &e, &o).is_err());
    // Another contract's storage, and a block with another hash.
    let other = CrossL1ForcedInboxVerifier::new(1, [9; 20], LAG, WINDOW).unwrap();
    assert!(other.advance(&w.seen, &w.hash, 1_800, &start, &e[..4], &w.open(4, 5)).is_err());
    assert!(r.advance(&w.seen, &[1; 32], 1_800, &start, &e[..4], &w.open(4, 5)).is_err());
    // A block that is true of a chain that this receiver does not follow.
    let fork = world(1, 50, 1_750, &e[..4]);
    assert!(r.advance(&w.seen, &fork.hash, 1_800, &start, &e[..4], &fork.open(4, 4)).unwrap_err().contains("another chain"));
}

/// Adversarial test: mutating RLP header field 11 (`timestamp`) on an ancient block while preserving
/// its authenticated `state_root` and passing the forged header's Keccak hash cannot bypass `self.lag`.
#[test]
fn a_forged_timestamp_on_an_ancient_block_cannot_bypass_lag() {
    let ancient_stamp = 1_000u64;
    let now = ancient_stamp + LAG + 10_000;
    let old = world(1, 50, ancient_stamp, &[]);
    let r = rule(1);

    // Genuine ancient block is rejected for exceeding `lag`.
    assert!(r.advance(&old.seen, &old.hash, now, &Cursor::default(), &[], &old.open(0, 0)).unwrap_err().contains("lag"));

    // Construct a forged RLP header with the exact same `parentHash`, `stateRoot`, and `number = 50`,
    // mutating only field 11 (`timestamp`) to `now`.
    let mut forged_fields = vec![vec![0x80]; 16];
    (forged_fields[0], forged_fields[3]) = (text(&[3; 32]), text(&old.state.root()));
    (forged_fields[8], forged_fields[11]) = (trimmed(&50u64.to_be_bytes()), trimmed(&now.to_be_bytes()));
    let forged_header = list(&forged_fields);
    let forged_hash = keccak(&forged_header);
    assert_ne!(forged_hash, old.hash);
    assert_eq!(old.seen.evm[&1].block_hash(50), Some(&old.hash));
    assert_eq!(old.seen.evm[&1].state_root(50), Some(&old.state.root()));

    // Verify the forged header parses with the ancient state root and fresh timestamp.
    let decoded = header(&forged_header, &forged_hash).unwrap();
    assert_eq!((decoded.number, decoded.state, decoded.timestamp), (50, old.state.root(), now));

    let mut forged_opening = old.open(0, 0);
    forged_opening.header = forged_header;

    // Passing either the forged hash or the real hash must fail authentication.
    assert!(r.advance(&old.seen, &forged_hash, now, &Cursor::default(), &[], &forged_opening).unwrap_err().contains("another chain"));
    assert!(r.advance(&old.seen, &old.hash, now, &Cursor::default(), &[], &forged_opening).is_err());
}

#[test]
fn a_holder_shows_its_entry() {
    let e = entries(6);
    let (w, r) = (world(4_663, 50, 1_700, &e), rule(4_663));
    let chain = |n: usize| Cursor::default().after(&e[..=n]).unwrap().chain;
    let open = |n: u64| EntryOpening { account: w.state.path(&INBOX), row: std::array::from_fn(|j| w.storage(cell(n + 1, j as u8))) };
    for n in 0..6 {
        r.entry(&w.seen, 50, n, &e[n as usize], &chain(n as usize), &open(n)).unwrap();
    }
    assert!(r.entry(&w.seen, 51, 2, &e[2], &chain(2), &open(2)).is_err());
    assert!(r.entry(&w.seen, 50, 3, &e[2], &chain(2), &open(2)).is_err());
    assert!(r.entry(&w.seen, 50, 2, &e[2], &chain(3), &open(2)).is_err());
    assert!(r.entry(&w.seen, 50, u64::MAX, &e[2], &chain(2), &open(2)).is_err());
    let edits: [fn(&mut ForcedEntry); 4] = [|x| x.kind = ForcedKind::PocketExit, |x| x.recipient[0] ^= 1, |x| x.digest[31] ^= 1, |x| x.time -= 1];
    for (i, edit) in edits.iter().enumerate() {
        let mut x = e[2].clone();
        edit(&mut x);
        assert!(r.entry(&w.seen, 50, 2, &x, &chain(2), &open(2)).is_err(), "edit {i}");
    }
}

// --- Carriers ---

fn keys(n: u8) -> Vec<SigningKey> {
    (1..=n).map(|i| SigningKey::from_bytes(&[i; 32])).collect()
}

fn order(by: &[SigningKey]) -> SealOrder {
    let signers: Vec<Word> = by.iter().map(|k| k.verifying_key().to_bytes()).collect();
    let commitment = commitment(&HostKeccak256, &VAULT, &signers_digest(&HostKeccak256, signers.as_flattened()), &[3; 32], b"a message");
    SealOrder { amount: 5, back: [8; 32], commitment, envelope: vec![0xe5; 1_888], signers }
}

/// Lean `orderBytes`, by another implementation of Keccak-256.
#[test]
fn what_signers_sign_is_leans() {
    let o = SealOrder { amount: 5, back: small(3), commitment: small(4), envelope: b"env".to_vec(), signers: vec![small(9)] };
    let bytes = [RELAY, small(7), small(5), small(3), small(4), envelope_digest(&HostKeccak256, b"env"), small(9)].concat();
    assert_eq!(o.digest(&small(7)), keccak(&bytes));
}

/// Lean `caller_agnostic_forwarder_relay_sound`.
#[test]
fn any_carrier_brings_the_same_entry() {
    for n in [1, 3] {
        let s = order(&keys(n)).sign(&VAULT, &keys(n)).unwrap();
        let direct = s.through(VAULT, s.order.signers[0]);
        for (program, payer) in [([1; 32], [2; 32]), ([0xfe; 32], [0; 32]), (VAULT, [9; 32])] {
            let c = s.through(program, payer);
            assert_eq!((&c.data, c.arrives(&VAULT).unwrap()), (&direct.data, s.clone()));
        }
    }
}

/// Lean `relayer_cannot_divert_or_tamper`.
#[test]
fn a_carrier_changes_nothing() {
    let s = order(&keys(2)).sign(&VAULT, &keys(2)).unwrap();
    let c = s.through([1; 32], [2; 32]);
    // Every byte of the head, some of the envelope's, one cut off and one put on.
    let head = c.data.len() - s.order.envelope.len();
    for at in (0..head).chain((head..c.data.len()).step_by(101)) {
        let mut c = c.clone();
        c.data[at] ^= 1;
        assert!(c.arrives(&VAULT).is_err(), "byte {at}");
    }
    for n in [0, 1, head, c.data.len() - 1] {
        assert!(Carried { data: c.data[..n].to_vec(), ..c.clone() }.arrives(&VAULT).is_err(), "{n} bytes");
    }
    assert!(Carried { data: [&c.data[..], &[0]].concat(), ..c.clone() }.arrives(&VAULT).is_err());
    // Another vault, another's keys, and a carrier who signs in the place of a signer.
    assert!(c.arrives(&[6; 32]).is_err());
    assert!(order(&keys(2)).sign(&VAULT, &keys(3)[1..]).is_err() && order(&keys(2)).sign(&VAULT, &keys(1)).is_err());
    assert!(order(&[]).sign(&VAULT, &[]).is_err());
    let mut thief = s.clone();
    thief.order.back = [2; 32];
    thief.signatures[0] = SigningKey::from_bytes(&[9; 32]).sign(&thief.order.digest(&VAULT)).to_bytes();
    assert!(thief.check(&VAULT).is_err());
    let long = SealOrder { envelope: vec![0; MAX_ENVELOPE + 1], ..order(&keys(1)) };
    assert!(long.sign(&VAULT, &keys(1)).is_err());
}
