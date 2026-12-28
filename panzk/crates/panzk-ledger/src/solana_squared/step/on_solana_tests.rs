// SPDX-License-Identifier: AGPL-3.0-or-later
use std::collections::HashMap;

use dsig_solana_wire::kept;
use dsig_solana_wire::ledger_run::EMPTY_DATA;
use dsig_solana_wire::places::{Rise, digit, place};

use super::super::{Account, Auth, Batch, Keys, Moves, StepLeg, Transaction, ZERO, account, wide};
use super::*;
use crate::solana_squared::{NATIVE, VkAccount};

const INST: Root = [5; 4];
const ALICE: Root = [21, 1, 1, 1];
const BOB: Root = [22, 1, 1, 1];

fn plain(lamports: u64) -> Account {
    Account::Svm { lamports, token: None, data: wide(&EMPTY_DATA) }
}

/// Two keys whose places begin with the same digit.
fn neighbours() -> (Root, Root) {
    let mut seen = HashMap::new();
    (1..)
        .find_map(|n| {
            let k = [n, 7, 7, 7];
            seen.insert(digit(&place(&k), 0), k).map(|other| (other, k))
        })
        .unwrap()
}

/// What the proof does with one entry (Lean `Rises`): the root of the accounts' tree before and after it is put, by its siblings, over its old leaf or nothing.
fn put(root: Root, e: &Entry) -> Result<Root, &'static str> {
    let other = match e.other() {
        Some((_, row)) => {
            let record: &Record = row.try_into().map_err(|_| "a record")?;
            Some([place(&record[0]), kept::leaf(record)])
        }
        None => None,
    };
    let old = e.old.as_ref().map_or(ZERO, kept::leaf);
    let trees = e.siblings();
    let mut rise = Rise::begin(place(e.key()), old, kept::leaf(&e.record), trees.len() as u8, e.other().map_or(0, |o| o.0 as u8), other).ok_or("a way")?;
    for t in trees.iter().rev() {
        if let Some([before, after]) = rise.tree(|l| Ok(t[l]), "a tree")? {
            return if before == root { Ok(after) } else { Err("another root") };
        }
    }
    Err("too few trees")
}

/// The table of a vault: one record a key.
type Table = HashMap<Root, Record>;

fn table(l: &Ledger) -> Table {
    l.accounts().map(|(k, a)| (*k, record(k, a).unwrap())).collect()
}

/// The entries between `pre` and `post`, checked as the proof and the vault check them, and put into a table that has `pre`.
fn shown(t: &mut Table, pre: &Ledger, post: &Ledger) -> Vec<Entry> {
    let all = post.net_since(pre).unwrap();
    let mut acc = pre.accounts_root();
    for (i, e) in all.iter().enumerate() {
        assert_eq!(e.new, !t.contains_key(e.key()), "new is whether the table had the key");
        assert_eq!(e.old, t.get(e.key()).copied());
        assert!(e.old != Some(e.record), "an entry that changes nothing");
        assert!(i == 0 || order(all[i - 1].key()) < order(e.key()), "places strictly ascending");
        let mut arena = vec![9, 7, 5];
        let mut cell = e.append_way(&mut arena) as usize;
        assert_eq!(cell, 2);
        assert_eq!(&arena[..4], &[9, 7, 5, 0]);
        for (q, path) in e.siblings().iter().enumerate() {
            let last = q + 1 == e.siblings().len();
            let sib = cell + if last { 2 } else { 16 };
            assert_eq!(arena[cell * 2], sib as u64);
            assert_eq!(arena[cell * 2 + 1], u64::from(!last));
            assert_eq!(&arena[2 * sib..][..128], path.as_flattened());
            if !last {
                let at = 2 * cell + 4;
                assert_eq!(arena[at], (sib + 64) as u64);
                let other = e.other().filter(|(from, _)| q + 1 >= *from);
                assert_eq!(arena[at + 1], if other.is_some() { 3 } else { 0 });
                if let Some((_, record)) = other {
                    assert_eq!(&arena[at + 4..][..24], record.as_flattened());
                }
            }
            cell = sib + 64;
        }
        assert_eq!(arena.len(), cell * 2);
        acc = put(acc, e).unwrap();
        t.insert(*e.key(), e.record);
    }
    assert_eq!(acc, post.accounts_root());
    assert_eq!(post.beside().root(&acc), post.root());
    assert_eq!(*t, table(post));
    let bytes = kept_bytes(&post.beside(), &all);
    assert_eq!(bytes.len(), 128 + 193 * all.len());
    all
}

fn sent(keys: &[(Root, i64)], salt: u64, commitment: u64) -> Transaction {
    let leg = |&(key, n): &(Root, i64)| StepLeg { key, commitment: [commitment, 0, 0, 0], moves: Moves::lamports(n), auth: Auth::Claimed };
    Transaction { salt: [salt; 4], writes: vec![], legs: keys.iter().map(leg).collect(), exits: vec![], fee: 0 }
}

fn start() -> (Ledger, Table) {
    let vk = Keys::new([3; 32]).vk();
    let l = Ledger::genesis([ALICE, BOB].map(|k| (k, account(&vk, &[1, 0, 0, 0]))).to_vec(), &[vk]).unwrap();
    let mut b = Batch::new(INST, &l);
    b.deposit(ALICE, 1_000).unwrap();
    let after = b.ledger().clone();
    let mut t = Table::new();
    assert_eq!(shown(&mut t, &Ledger::default(), &l).len(), 2, "loading is every account, new");
    assert_eq!(shown(&mut t, &l, &after).len(), 1);
    (after, t)
}

#[test]
fn a_transfer_is_two_entries_in_the_order_of_their_places() {
    let (pre, mut t) = start();
    let mut b = Batch::new(INST, &pre);
    b.transaction(&sent(&[(ALICE, -300), (BOB, 300)], 1, 2)).unwrap();
    let all = shown(&mut t, &pre, b.ledger());
    assert_eq!(all.len(), 2);
    assert!(all.iter().all(|e| !e.new));
    // The place of the second is in the tree that has the first: as it was before the span, it shows nothing.
    let first = put(pre.accounts_root(), &all[0]).unwrap();
    let stale = Entry { way: pre.acc.way(all[1].key()), ..all[1].clone() };
    assert!(put(first, &stale).is_err());
}

#[test]
fn a_deposit_to_a_new_account_is_new_and_put_over_nothing() {
    let (pre, mut t) = start();
    let mut b = Batch::new(INST, &pre);
    let new = [23, 1, 1, 1];
    b.deposit(new, 70).unwrap();
    let all = shown(&mut t, &pre, b.ledger());
    assert_eq!(all.iter().map(|e| (*e.key(), e.new, e.flag())).collect::<Vec<_>>(), [(new, true, 1)]);
    // Not again, once it is there; and not as one that was there.
    assert!(put(b.ledger().accounts_root(), &all[0]).is_err());
    let flipped = Entry { new: false, old: Some(all[0].record), ..all[0].clone() };
    assert!(put(pre.accounts_root(), &flipped).is_err());
}

#[test]
fn an_account_written_many_times_in_a_span_is_one_entry_its_last() {
    let (pre, mut t) = start();
    // Three batches of one span.
    let mut b = Batch::new(INST, &pre);
    b.transaction(&sent(&[(ALICE, -300), (BOB, 300)], 1, 2)).unwrap();
    let mut c = Batch::new(INST, b.ledger());
    c.transaction(&sent(&[(BOB, -100), (ALICE, 100)], 2, 3)).unwrap();
    let mut d = Batch::new(INST, c.ledger());
    d.transaction(&sent(&[(BOB, -1), (ALICE, 1)], 3, 4)).unwrap();
    let all = shown(&mut t, &pre, d.ledger());
    assert_eq!(all.len(), 2);
    assert_eq!(t[&ALICE][5], [1, 801, 0, 0]);
    // One that ends as it began is none, and a span that only lets time go by leaves no entry: its blocks are others.
    let mut there = Batch::new(INST, d.ledger());
    there.transaction(&sent(&[(ALICE, -5), (BOB, 5)], 4, 4)).unwrap();
    let mut back = Batch::new(INST, there.ledger());
    back.transaction(&sent(&[(BOB, -5), (ALICE, 5)], 5, 4)).unwrap();
    back.tick();
    let bob_moved = shown(&mut t.clone(), d.ledger(), back.ledger());
    assert!(bob_moved.iter().all(|e| e.old.unwrap()[5] == e.record[5]), "only nonces: {bob_moved:?}");
    let mut idle = Batch::new(INST, d.ledger());
    idle.tick();
    assert!(shown(&mut t, d.ledger(), idle.ledger()).is_empty());
    assert!(idle.ledger().beside() != d.ledger().beside());
    assert_eq!(kept_bytes(&idle.ledger().beside(), &[]).len(), 128);
}

#[test]
fn two_keys_that_share_a_digit_are_put_one_beside_the_other() {
    let ((pre, mut t), (a, b)) = (start(), neighbours());
    let mut one = Batch::new(INST, &pre);
    one.deposit(a, 5).unwrap();
    let mut two = Batch::new(INST, one.ledger());
    two.deposit(b, 6).unwrap();
    assert_eq!(two.ledger().acc.way(&a).trees.len(), 2);
    let mut at_once = t.clone();
    assert_eq!(shown(&mut at_once, &pre, two.ledger()).len(), 2);
    shown(&mut t, &pre, one.ledger());
    assert_eq!(shown(&mut t, one.ledger(), two.ledger()).len(), 1, "the neighbour did not change, though its leaf went down a tree");
    assert_eq!(t, at_once);
    let mut more = Batch::new(INST, two.ledger());
    more.deposit(a, 1).unwrap();
    assert_eq!(shown(&mut t, two.ledger(), more.ledger()).len(), 1);
}

#[test]
fn the_digest_is_of_every_byte() {
    let (pre, mut t) = start();
    let (a, b) = neighbours();
    let mut s = Batch::new(INST, &pre);
    s.deposit(a, 5).unwrap();
    s.deposit(b, 6).unwrap();
    s.transaction(&sent(&[(ALICE, -300), (BOB, 300)], 1, 2)).unwrap();
    let all = shown(&mut t, &pre, s.ledger());
    let beside = s.ledger().beside();
    let (bytes, d) = (kept_bytes(&beside, &all), kept(&beside, &all));
    assert_eq!(d, host_keccak256(&bytes));
    let n = all.len();
    for (i, e) in all.iter().enumerate() {
        assert_eq!(bytes[128 + 192 * i..][..192], record_bytes(&e.record));
        assert_eq!(bytes[128 + 192 * n + i], u8::from(e.new));
    }
    assert_eq!(all.iter().filter(|e| e.new).count(), 2);
    // Dropped, repeated, reordered, flipped, another record, other blocks: another digest.
    let mut others: Vec<Vec<Entry>> = vec![all[1..].to_vec(), [&all[..], &all[..1]].concat(), {
        let mut r = all.clone();
        r.swap(0, 1);
        r
    }];
    for i in 0..n {
        let mut f = all.clone();
        f[i].new ^= true;
        others.push(f);
        let mut r = all.clone();
        r[i].record[5][1] ^= 1;
        others.push(r);
    }
    for o in &others {
        assert!(kept(&beside, o) != d);
    }
    for other in [Blocks { done: [1; 4], ..beside }, Blocks { counts: [1, 0, 0, 0], ..beside }] {
        assert!(kept(&other, &all) != d);
    }
}

fn shard(records: &[Record], blocks: Blocks) -> Vec<u8> {
    let mut data = vec![0; kept::HEAD];
    kept::Head { used: records.len() as u64, loaded: 1, blocks, ..kept::Head::new(0) }.write(&mut data);
    data.extend(records.iter().flat_map(record_bytes));
    data
}

#[test]
fn what_solana_has_is_the_settled_ledger() {
    let (mut l, mut t) = start();
    let (a, b) = neighbours();
    for n in 1..6 {
        let mut batch = Batch::new(INST, &l);
        batch.tick();
        batch.deposit(if n % 2 == 0 { a } else { b }, 10 + n).unwrap();
        batch.transaction(&sent(&[(ALICE, -30), (BOB, 30)], n, n)).unwrap();
        let post = batch.ledger().clone();
        shown(&mut t, &l, &post);
        l = post;
        let records: Vec<_> = t.values().copied().collect();
        let mut data = shard(&records, l.beside());
        let read = Recovered::read(&[&data], l.root()).unwrap();
        assert_eq!(read.root(), l.root());
        for k in t.keys() {
            assert_eq!(read.get(k).as_ref(), l.get(k));
            assert_eq!(read.open(k).unwrap(), l.open(k));
            assert_eq!(read.escape(k, 0), l.escape(k, 0));
        }
        assert!(read.escape(&[99; 4], 0).is_none());
        data[kept::HEAD + 32] ^= 1;
        assert!(Recovered::read(&[&data], l.root()).is_none());
        data[kept::HEAD + 32] ^= 1;
        data[32] ^= 1;
        assert!(Recovered::read(&[&data], l.root()).is_none());
    }
    let records: Vec<_> = t.values().copied().collect();
    let bad = Blocks { counts: [0, 0, 1, 0], ..l.beside() };
    assert!(Recovered::read(&[&shard(&records, bad)], bad.root(&l.accounts_root())).is_none());
    let bad_record = [ALICE, ZERO, [9, 0, 0, 0], ZERO, ZERO, ZERO];
    let root = l.beside().root(&kept::Accounts::new(vec![bad_record]).unwrap().root());
    assert!(Recovered::read(&[&shard(&[bad_record], l.beside())], root).is_none());
}

#[test]
fn a_record_is_read_back() {
    let vk = wide(&[1, 2, 3, 4]);
    let key = |floor, port| Account::Vk(VkAccount { vk, floor, commitment: wide(&[6; 4]), port, nonce: 7 });
    let all = [
        plain(0),
        plain(9),
        Account::Svm { lamports: 3, token: Some((5, 6)), data: vk },
        Account::Mint { lamports: 1, asset: 4, supply: 0, data: vk },
        key(None, vec![]),
        key(Some(vk), vec![(NATIVE, 0)]),
        key(None, vec![(NATIVE, 5), (8, 0)]),
    ];
    for a in all {
        assert_eq!(account_in(&record(&BOB, &a).unwrap()), Some((BOB, a)));
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

#[test]
fn the_bytes_are_leans() {
    // The vector of Lean `OnSolanaKept` (a `#guard` there).
    let beside = Blocks { done: [1, 2, 3, 4], registry: [5, 6, 7, 8], counts: [9, 10, 0, 0], sums: [0x0102030405060708, 11, 12, 0] };
    let entry = |new, record| Entry { new, record, old: None, way: Default::default() };
    let all = [
        entry(true, [[0xaa, 0, 0, 1], ZERO, [1, 7, 0, 0], ZERO, ZERO, ZERO]),
        entry(false, [[0xbb, 0, 0, 2], [3, 0, 0, 0], [2, 9, 0xcc, 4], ZERO, [u64::MAX, 0, 0, 0], [1, 100, 0, 0]]),
    ];
    assert_eq!(kept_bytes(&beside, &all).len(), 514);
    assert_eq!(hex(&kept(&beside, &all)), "c4ed245347ecc3741b126a98bb6881d3edfe674b236e7fbbf250111af37b5abb");
    assert_eq!(hex(&kept(&Blocks::default(), &[])), "012893657d8eb2efad4de0a91bcd0e39ad9837745dec3ea923737ea803fc8e3d");
}
