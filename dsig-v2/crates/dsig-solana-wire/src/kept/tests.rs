// SPDX-License-Identifier: AGPL-3.0-or-later
use alloc::{vec, vec::Vec};

use super::reader::{digits, digits_of};
use super::*;
use crate::places::Rise;

fn rec(key: u64, n: u64) -> Record {
    [[key, 1, 2, 3], [4; 4], [1, n, 0, 0], ZERO, ZERO, [1, n, 0, 0]]
}

/// Two keys whose places begin with the same 32 bits.
fn colliding() -> [u64; 2] {
    let mut seen = alloc::collections::BTreeMap::new();
    (0u64..).find_map(|k| seen.insert(crate::places::digit(&place(&rec(k, 0)[0]), 0), k).map(|j| [j, k])).unwrap()
}

/// By the loop of the ledger's own puts ([`Rise`], which `ledger_run` runs on Solana): the roots of the accounts' tree with the leaf `old` at the place of `r`'s key, or nothing there, and with
/// `r` there, by the siblings `paths` of `trees` trees, the last tree's first; `other` is the one key that a new key shares the trees from `from` on with.
fn rise(old: Option<&Record>, r: &Record, trees: u8, from: u8, other: Option<&Record>, mut paths: &[u8]) -> Option<[Dg; 2]> {
    let mut rise = Rise::begin(placed(r)[0], old.map_or(ZERO, leaf), placed(r)[1], trees, from, other.map(placed))?;
    loop {
        let (which, rest) = paths.split_first_chunk::<4>()?;
        let which = u32::from_le_bytes(*which);
        let (sibs, rest) = rest.split_at_checked(32 * which.count_ones() as usize)?;
        let mut sibs = sibs.chunks_exact(32).map(crate::claim_run::dg);
        paths = rest;
        if let Some(roots) = rise.tree(|l| if which >> l & 1 == 1 { sibs.next().ok_or(()) } else { Ok(EMPTY[l]) }, ()).ok()? {
            return paths.is_empty().then_some(roots);
        }
    }
}

/// Write `r` into `a`, and check it against the ledger's put: from the root before, over the record that its key had or over nothing, to the root after; a key that has a cell keeps it, and a
/// new one takes the next and is said to be new.
fn writes(a: &mut Accounts, r: &Record) {
    let (before, old, cells) = (a.root(), a.get(&r[0]).copied(), a.records().len());
    let cell = a.records().iter().position(|x| x[0] == r[0]).unwrap_or(cells) as u32;
    let (trees, from, other, paths) = a.place(&digits(r).0);
    let other = other.copied();
    assert_eq!(a.write(r), (cell, old.is_none()));
    // A leaf's old record by the leaf `old.map(leaf)`: `rise` takes records, and `leaf` of one is the chain from zero.
    assert_eq!(rise(old.as_ref(), r, trees, from, other.as_ref(), &paths), Some([before, a.root()]));
    assert_eq!((a.get(&r[0]), a.records().len()), (Some(r), cells + usize::from(old.is_none())));
}

/// What a reader of the table has: the tree made from the cells alone is the one that was followed, and every account opens under its root.
fn read_back(a: &Accounts) {
    assert_eq!(Accounts::new(a.records().to_vec()).unwrap().root(), a.root());
    for r in a.records() {
        let (trees, paths) = a.opening(&r[0]).unwrap();
        assert_eq!(rise(Some(r), r, trees, 0, None, &paths), Some([a.root(); 2]));
    }
    assert!(a.opening(&[u64::MAX; 4]).is_none());
}

#[test]
fn records_are_put_as_the_ledger_has_them() {
    let [a, b] = colliding();
    // From nothing, with the two that share a digit in the first ledger, and with one of them, both or none.
    for first in [vec![], vec![rec(a, 1)], vec![rec(b, 1), rec(a, 1), rec(1 << 40, 5)]] {
        let mut t = Accounts::first(first).unwrap();
        read_back(&t);
        for batch in [
            vec![rec(1 << 41, 3), rec(a, 2), rec(b, 2)],
            // Written twice; the last stays.
            vec![rec(b, 3), rec(1 << 42, 1), rec(1 << 42, 2), rec(b, 4)],
        ] {
            batch.iter().for_each(|r| writes(&mut t, r));
            read_back(&t);
        }
        assert_eq!((t.get(&rec(b, 0)[0]), t.get(&rec(1 << 42, 0)[0])), (Some(&rec(b, 4)), Some(&rec(1 << 42, 2))));
    }
}

#[test]
fn an_opening_of_another_record_or_place_is_of_another_root() {
    let [a, b] = colliding();
    let t = Accounts::first(vec![rec(a, 1), rec(1 << 40, 5), rec(1 << 41, 5)]).unwrap();
    let root = t.root();
    let (trees, paths) = t.opening(&rec(1 << 40, 0)[0]).unwrap();
    let opens = |r: &Record, paths: &[u8]| rise(Some(r), r, trees, 0, None, paths).map(|x| x[0]);
    assert_eq!(opens(&rec(1 << 40, 5), &paths), Some(root));
    assert_ne!(opens(&rec(1 << 40, 6), &paths), Some(root));
    let mut sib = paths.clone();
    *sib.last_mut().unwrap() ^= 1;
    assert_ne!(opens(&rec(1 << 40, 5), &sib), Some(root));
    assert_eq!(opens(&rec(1 << 40, 5), &paths[..paths.len() - 1]), None);
    assert_eq!(opens(&rec(1 << 40, 5), &[&paths[..], &[0; 4]].concat()), None);
    // A new key beside the one it shares a digit with: over nothing it climbs to the root; beside another record than that key's it is not put.
    let (trees, from, other, paths) = t.place(&digits(&rec(b, 1)).0);
    assert_eq!((from, other), (1, Some(&rec(a, 1))));
    assert_eq!(rise(None, &rec(b, 1), trees, from, other, &paths).map(|x| x[0]), Some(root));
    assert_eq!(rise(None, &rec(b, 1), trees, from, Some(&rec(a, 2)), &paths), None);
    assert_eq!(rise(Some(&rec(b, 0)), &rec(b, 1), trees, from, other, &paths), None);
}

#[test]
fn a_first_ledger_has_its_cells_in_place_order() {
    let [a, b] = colliding();
    let records = vec![rec(1 << 40, 1), rec(b, 1), rec(3, 1), rec(a, 2)];
    let first = Accounts::first(records.clone()).unwrap();
    assert_eq!(first, Accounts::first(records.iter().rev().copied().collect()).unwrap());
    // Digit zero decides the order except for the two keys that share it.
    let rank = |r: &Record| place(&r[0]).map(|w| w.rotate_left(32));
    assert!(first.records().windows(2).all(|w| rank(&w[0]) < rank(&w[1])));
    // The tree is the same whatever the order its records were put in.
    let mut written = Accounts::default();
    records.iter().for_each(|r| writes(&mut written, r));
    assert_eq!(written.root(), first.root());
    assert_eq!(Accounts::default().root(), no_accounts());
    // One key twice is no ledger.
    assert!(Accounts::first(vec![rec(3, 1), rec(3, 2)]).is_none());
    assert_eq!(digits_of(&place(&rec(3, 1)[0])), digits(&rec(3, 7)).0);
}

/// The table's accounts as a vault would have them after the root of `a` and `blocks`, the head in the first.
fn table(a: &Accounts, blocks: &Blocks) -> Vec<Vec<u8>> {
    let used = a.records().len() as u32;
    let last = cell_at(used.saturating_sub(1)).0;
    let mut t: Vec<Vec<u8>> = (0..=last)
        .map(|n| {
            let mut b = vec![0; table_len(if n == last { used - n * CELLS } else { CELLS })];
            Head::new(n).write(&mut b);
            b
        })
        .collect();
    Head { used: used.into(), loaded: 1, blocks: *blocks, ..Head::new(0) }.write(&mut t[0]);
    for (i, r) in a.records().iter().enumerate() {
        let (n, at) = cell_at(i as u32);
        t[n as usize][at..at + RECORD].copy_from_slice(&record_bytes(r));
    }
    t
}

fn read(t: &[Vec<u8>], root: &Dg) -> Option<Kept> {
    Kept::read(&t.iter().map(|b| &b[..]).collect::<Vec<_>>(), &bytes(root))
}

#[test]
fn a_table_is_read_back_under_the_vaults_root_alone() {
    let mut a = Accounts::first(vec![rec(1, 1), rec(2, 1)]).unwrap();
    [rec(3, 1), rec(1, 9)].iter().for_each(|r| writes(&mut a, r));
    let blocks = Blocks { done: [1; 4], registry: [2; 4], counts: [3, 0, 0, 0], sums: [4, 5, 6, 0] };
    let root = blocks.root(&a.root());
    let t = table(&a, &blocks);
    assert_eq!(Head::read(&t[0]).map(|h| (h.used, h.loaded, h.blocks)), Some((3, 1, blocks)));
    let k = read(&t, &root).unwrap();
    assert_eq!((k.root(), &k.accounts, k.blocks), (root, &a, blocks));
    // Another vault's root; a byte of a cell or of the blocks changed; a table not loaded, cut short, of another magic, or whose first account is not the first.
    assert!(read(&t, &blocks.root(&no_accounts())).is_none());
    for (at, bit) in [(HEAD + 40, 1), (HEAD + RECORD * 2 + 191, 0x80), (32, 1), (HEAD - 1, 0x80)] {
        let mut u = t.clone();
        u[0][at] ^= bit;
        assert!(read(&u, &root).is_none(), "byte {at}");
    }
    for (at, to) in [(24, 0), (0, b'T'), (8, 1)] {
        let mut u = t.clone();
        u[0][at] = to;
        assert!(read(&u, &root).is_none(), "byte {at}");
    }
    assert!(read(&[t[0][..table_len(2)].to_vec()], &root).is_none());
    assert_eq!((cell_at(CELLS - 1), cell_at(CELLS)), ((0, table_len(CELLS - 1)), (1, HEAD)));
    assert!(CELLS == 54_612 && table_len(CELLS) <= 10 * 1024 * 1024 && table_len(CELLS + 1) > 10 * 1024 * 1024);
    assert_eq!(seeds(&[7; 32], &3u32.to_le_bytes()), [&b"SSQKEPT1"[..], &[7; 32], &[3, 0, 0, 0]]);
}

/// A key in two cells: the tree of the keys is that of a table with the first of them alone, so the root would let it through. It is refused.
#[test]
fn a_table_with_two_cells_of_one_key_is_refused() {
    let a = Accounts::first(vec![rec(1, 9), rec(2, 1), rec(3, 1)]).unwrap();
    let blocks = Blocks::default();
    let mut b = a.clone();
    b.write(&rec(4, 1));
    let mut t = table(&b, &blocks);
    let first = t[0][HEAD..HEAD + RECORD].to_vec();
    t[0][HEAD + 3 * RECORD..HEAD + 4 * RECORD].copy_from_slice(&first);
    assert_eq!(Head::read(&t[0]).unwrap().used, 4);
    assert!(read(&t, &blocks.root(&a.root())).is_none());
    assert!(Accounts::new([a.records(), &a.records()[..1]].concat()).is_none());
}

/// A table of two accounts: the cells after the first account's are in the second, which says its number.
#[test]
fn a_table_of_two_accounts_is_read_in_their_order() {
    let a = Accounts::new((0..u64::from(CELLS) + 2).map(|k| rec(k, 1)).collect()).unwrap();
    let blocks = Blocks::default();
    let root = blocks.root(&a.root());
    let t = table(&a, &blocks);
    assert_eq!((t.len(), t[0].len(), t[1].len()), (2, table_len(CELLS), table_len(2)));
    assert_eq!(read(&t, &root).unwrap().accounts, a);
    let mut u = t.clone();
    u[1][8] = 2;
    assert!(read(&u, &root).is_none());
    assert!(read(&[t[1].clone(), t[0].clone()], &root).is_none());
    assert!(read(&t[..1], &root).is_none());
}
