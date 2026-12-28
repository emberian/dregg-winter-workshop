// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::{bridge_vault::SettleStatementV3, keccak::host_keccak256};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, symlink};
use std::sync::Barrier;

struct Directory(PathBuf);

impl Directory {
    fn new() -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let n = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("joint-cuts-{}-{n}", std::process::id()));
        fs::DirBuilder::new().mode(0o700).create(&path).unwrap();
        Self(path)
    }
}

impl Drop for Directory {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

const VAULT: Digest = [41; 32];

// The trusted test transcript has two zero-exit settlements and nine headers.
// Keep its expected cuts and digests separate from the bytes delivered below.
fn example() -> ([Cut; 3], [[u8; INPUT]; 2], [Digest; 2]) {
    example_at(VAULT, 0)
}

fn example_at(vault: Digest, raw: u64) -> ([Cut; 3], [[u8; INPUT]; 2], [Digest; 2]) {
    let cut = |i: u8, next: u64| Cut {
        position: Position {
            vault,
            batch: raw + u64::from(i),
            root: [i + 1; 32],
            consumed: i.into(),
            reference_slot: 100 + u64::from(i),
        },
        next: raw + next,
        trail: [i; 32],
        deposit_chain: [2 * i; 32],
    };
    let row = |a: Cut, b: Cut| {
        let s = SettleStatementV3 {
            instance_id: vault,
            pre_root: a.position.root,
            post_root: b.position.root,
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: [0; 32],
            exits_count: 0,
            exits_sol_total: 0,
            proved_committee_root: [7; 32],
            consumed_inbox_chain: [8; 32],
            consumed_to: b.position.consumed,
            l1_ref_slot: b.position.reference_slot,
        };
        let mut data = b"SSQJNT01".to_vec();
        data.extend(s.to_bytes());
        data.extend([a.position.batch, a.next, b.next, a.position.consumed].into_iter().flat_map(u64::to_le_bytes));
        data.extend([a.trail, b.trail, a.deposit_chain, b.deposit_chain].concat());
        data.resize(INPUT, 0);
        data[424..456].fill(3);
        data[464..496].copy_from_slice(&s.proved_committee_root);
        data[576..].fill(9);
        <[u8; INPUT]>::try_from(data).unwrap()
    };
    let (a, b, c) = (cut(0, 0), cut(1, 1), cut(2, 9));
    let rows = [row(a, b), row(b, c)];
    ([a, b, c], rows, rows.map(|row| host_keccak256(&row)))
}

fn source(tags: [Digest; 2]) -> impl Fn(&Digest, u64) -> io::Result<Digest> {
    move |vault, n| {
        assert_eq!(*vault, VAULT);
        Ok(tags[n as usize])
    }
}

#[test]
fn restart_reads_only_the_requested_raw_interval() {
    let dir = Directory::new();
    let ([a, b, c], tags) = {
        let (cuts @ [a, b, c], rows, tags) = example();
        let mut writer = CutStore::new(&dir.0, source(tags));
        assert_eq!(writer.retain(a, &rows[0]).unwrap(), b);
        assert_eq!(writer.retain(b, &rows[1]).unwrap(), c);
        let path = destination(&dir.0, &VAULT, 0);
        let original = fs::metadata(&path).unwrap();
        assert_eq!(original.mode() & 0o777, 0o600);
        assert_eq!(writer.retain(a, &rows[0]).unwrap(), b);
        assert_eq!(fs::metadata(path).unwrap().ino(), original.ino());
        assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 2);
        (cuts, tags)
    };
    for (start, end, expected) in [(a, c, vec![0, 1]), (b, c, vec![1]), (a, b, vec![0]), (c, c, vec![])] {
        let mut reads = Vec::new();
        let mut reader = CutStore::new(&dir.0, |v, n| {
            reads.push(n);
            source(tags)(v, n)
        });
        assert_eq!(reader.recover(start, end.position).unwrap(), end);
        assert_eq!(reads, expected);
    }
    let mut reader = CutStore::new(&dir.0, source(tags));
    let (mid, first) = reader.read_next(a).unwrap();
    let (end, second) = reader.read_next(mid).unwrap();
    assert_eq!((mid, end), (b, c));
    assert_eq!([first, second].map(|r| host_keccak256(&r)), tags);
    assert!(reader.read_next(Cut { trail: a.trail, ..b }).is_err());
    assert!(reader.recover(a, Position { consumed: 3, ..c.position }).is_err());
    fs::remove_file(destination(&dir.0, &VAULT, 0)).unwrap();
    assert_eq!(reader.recover(a, c.position).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(reader.recover(b, c.position).unwrap(), c);
}

#[test]
fn different_vaults_and_high_raw_bits_have_distinct_slots() {
    let dir = Directory::new();
    let mut other = VAULT;
    other[31] ^= 1;
    let cases = [(VAULT, 0), (other, 0), (VAULT, 1 << 32)];
    for (vault, batch) in cases {
        let ([prior, next, _], [row, _], [tag, _]) = example_at(vault, batch);
        let mut store = CutStore::new(&dir.0, |v, n| {
            assert_eq!((*v, n), (vault, batch));
            Ok(tag)
        });
        assert_eq!(store.retain(prior, &row).unwrap(), next);
        assert_eq!(store.read_next(prior).unwrap(), (next, row));
    }
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), cases.len());
}

#[test]
fn interruption_before_and_after_link_is_retryable() {
    let dir = Directory::new();
    let ([a, b, c], rows, tags) = example();
    let (orphan, mut partial) = Pending::create(&dir.0).unwrap();
    partial.write_all(&rows[0][..173]).unwrap();
    drop(partial);
    let mut retry = CutStore::new(&dir.0, source(tags));
    assert_eq!(retry.read_next(a).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(retry.retain(a, &rows[0]).unwrap(), b);
    assert_eq!(fs::read(&orphan.0).unwrap(), rows[0][..173]);
    let (pending, mut file) = Pending::create(&dir.0).unwrap();
    file.write_all(&rows[1]).unwrap();
    let mut reader = CutStore::new(&dir.0, source(tags));
    assert_eq!(reader.recover(a, b.position).unwrap(), b);
    file.sync_all().unwrap();
    drop(file);
    assert_eq!(reader.recover(a, c.position).unwrap_err().kind(), ErrorKind::NotFound);
    let path = destination(&dir.0, &VAULT, 1);
    fs::hard_link(&pending.0, &path).unwrap();
    // The writer stopped before cleanup and directory sync.
    assert_eq!(reader.retain(b, &rows[1]).unwrap(), c);
    assert_eq!(fs::metadata(&path).unwrap().ino(), fs::metadata(&pending.0).unwrap().ino());
    drop(pending);
    assert_eq!(reader.recover(a, c.position).unwrap(), c);
}

#[test]
fn refuse_wrong_authority_shape_or_predecessor_before_writing() {
    let dir = Directory::new();
    let ([a, b, _], rows, tags) = example();
    let mut writer = CutStore::new(&dir.0, source(tags));
    assert!(writer.retain(a, &rows[1]).is_err());
    assert!(writer.retain(b, &rows[1][..INPUT - 1]).is_err());
    assert!(writer.retain(b, &[&rows[1][..], &[1]].concat()).is_err());
    assert!(writer.retain(Cut { trail: a.trail, ..b }, &rows[1]).is_err());
    for i in [0, 8, 40, 264, 272, 280, 288, 296, 360] {
        let mut bad = rows[1];
        bad[i] ^= if i == 280 { 8 } else { 1 }; // 9 → 1 makes the interval empty.
        // Even a matching digest cannot admit a malformed or misplaced row.
        let mut wrong = CutStore::new(&dir.0, source([tags[0], host_keccak256(&bad)]));
        assert!(wrong.retain(b, &bad).is_err(), "byte {i}");
    }
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 0);
}

#[test]
fn same_final_position_does_not_authorize_another_history() {
    let dir = Directory::new();
    let ([a, b, c], rows, tags) = example();
    let mut store = CutStore::new(&dir.0, source(tags));
    store.retain(a, &rows[0]).unwrap();
    store.retain(b, &rows[1]).unwrap();
    let mut other = rows[1];
    other[328] ^= 1;
    let alt = b.advance(&Opening::read(&other).unwrap()).unwrap();
    assert_eq!(alt.position, c.position);
    assert_ne!(alt.trail, c.trail);
    let mut conflict = CutStore::new(&dir.0, source([tags[0], host_keccak256(&other)]));
    assert_eq!(conflict.retain(b, &other).unwrap_err().kind(), ErrorKind::AlreadyExists);
    assert_eq!(store.recover(a, c.position).unwrap(), c);
    assert!(conflict.recover(a, c.position).is_err());
    let mut missing = CutStore::new(&dir.0, |_, _| Err(io::Error::from(ErrorKind::NotFound)));
    assert_eq!(missing.recover(b, c.position).unwrap_err().kind(), ErrorKind::NotFound);
    assert_eq!(missing.retain(b, &rows[1]).unwrap_err().kind(), ErrorKind::NotFound);
    let path = destination(&dir.0, &VAULT, 1);
    for bad in [other.to_vec(), rows[0].to_vec(), rows[1][..INPUT - 1].to_vec(), [&rows[1][..], &[0]].concat()] {
        fs::write(&path, &bad).unwrap();
        assert!(store.recover(a, c.position).is_err());
        assert!(store.read_next(b).is_err());
        assert!(store.retain(b, &rows[1]).is_err());
        assert_eq!(fs::read(&path).unwrap(), bad);
    }
    let copy = dir.0.join("copy");
    fs::write(&copy, rows[1]).unwrap();
    fs::remove_file(&path).unwrap();
    symlink(&copy, &path).unwrap();
    assert!(store.recover(a, c.position).is_err());
    assert!(store.retain(b, &rows[1]).is_err());
}

#[test]
fn concurrent_conflicting_deliveries_have_one_winner() {
    let dir = Directory::new();
    let ([a, b, _], rows, tags) = example();
    let mut other = rows[0];
    other[576] ^= 1; // Same entire cut, different records digest.
    let choices = [(rows[0], tags[0]), (other, host_keccak256(&other))];
    let start = Barrier::new(2);
    let write = |(row, tag): ([u8; INPUT], Digest)| {
        let mut writer = CutStore::new(&dir.0, source([tag, tags[1]]));
        start.wait();
        writer.retain(a, &row)
    };
    let results = std::thread::scope(|s| {
        let first = s.spawn(|| write(choices[0]));
        let second = write(choices[1]);
        [first.join().unwrap(), second]
    });
    let winner = usize::from(results[1].is_ok());
    assert_eq!(*results[winner].as_ref().unwrap(), b);
    assert_eq!(results[1 - winner].as_ref().unwrap_err().kind(), ErrorKind::AlreadyExists);
    assert_eq!(read_row(&destination(&dir.0, &VAULT, 0)).unwrap().0, choices[winner].0);
    assert_eq!(fs::read_dir(&dir.0).unwrap().count(), 1);
}
