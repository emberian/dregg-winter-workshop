//! Cross-check depth-first verification against a bottom-up reference and
//! the same Rust-generated opening consumed by the Lean EVM tree kernel.
//!
//! Run with `--test row_tree -- --include-ignored --nocapture` and set
//! `ROW_FIXTURES` (Standard128) plus `ROW_EVERYDAY_FIXTURES` (Everyday80)
//! to the corresponding Rust export directories. The host replay starts
//! after the lane evaluation disclosures. It assumes a verified prefix.
use dsig_solana_wire::{
    field::{Ext5, gf64_mul},
    keccak::{Digest48, HostKeccak256, Keccak256Oracle},
    row_tree::suffix::{
        self, Boundary, Schedule, contract, sample, tower_element, tower_word, verify_compressed,
        wire_word,
    },
    row_tree::{Column, verify},
};

fn hash(level: u8, index: u32, payload: &[u8]) -> Digest48 {
    let mut buf = vec![level];
    buf.extend(u64::from(index).to_be_bytes());
    buf.push(0);
    buf.extend(payload);
    let mut digest = [0; 48];
    digest[..32].copy_from_slice(&HostKeccak256.keccak256(&buf));
    buf[9] = 1;
    digest[32..].copy_from_slice(&HostKeccak256.keccak256(&buf)[..16]);
    digest
}

fn make_column(index: u32) -> Column {
    core::array::from_fn(|i| (i as u8) ^ index.to_be_bytes()[i % 4])
}

fn reference(positions: &[u32], make_column: impl Fn(u32) -> Column) -> (Digest48, Vec<Digest48>) {
    let mut layer: Vec<_> = positions
        .iter()
        .map(|&p| (p, hash(0, p, &make_column(p))))
        .collect();
    let mut siblings = Vec::new();
    for level in 1..=18 {
        let mut next = Vec::new();
        let mut children = layer.into_iter().peekable();
        while let Some((index, child)) = children.next() {
            let other = if let Some((_, paired)) = children.next_if(|&(p, _)| p == (index ^ 1)) {
                paired
            } else {
                let sibling = hash(level - 1, index ^ 1, b"sibling");
                siblings.push(sibling);
                sibling
            };
            let pair = if index % 2 == 0 {
                [child, other]
            } else {
                [other, child]
            };
            next.push((index / 2, hash(level, index / 2, pair.as_flattened())));
        }
        layer = next;
    }
    assert_eq!(layer.len(), 1);
    (layer[0].1, siblings)
}

#[test]
fn sparse_and_dense_frontiers() {
    let leaves = |_: usize, pos| Some(make_column(pos));
    let mut seed = 37u32;
    for mut positions in [
        vec![0],
        vec![(1 << 18) - 1],
        vec![0, 1, 511, 512, 0x2aa55, (1 << 18) - 1],
        (0..56).collect(),
        (0..18).map(|b| (1 << 18) - (1 << b)).chain([0]).collect(),
        (0..56)
            .map(|_| {
                seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
                seed >> 14
            })
            .collect(),
    ] {
        positions.sort_unstable();
        positions.dedup();
        let (root, mut siblings) = reference(&positions, make_column);
        assert!(verify(&HostKeccak256, &root, &positions, &siblings, leaves));
        assert!(!verify(
            &HostKeccak256,
            &root,
            &positions,
            &siblings[1..],
            leaves
        ));
        siblings[0][47] ^= 1;
        assert!(!verify(
            &HostKeccak256,
            &root,
            &positions,
            &siblings,
            leaves
        ));
        siblings.push([0; 48]);
        assert!(!verify(
            &HostKeccak256,
            &root,
            &positions,
            &siblings,
            leaves
        ));
    }
    for positions in [
        vec![],
        vec![3, 3],
        vec![2, 1],
        vec![1 << 18],
        vec![0, u32::MAX, 1],
        (0..57).collect(),
    ] {
        assert!(!verify(
            &HostKeccak256,
            &[0; 48],
            &positions,
            &[],
            |_, _| -> Option<Column> {
                panic!("invalid shape must fail before column reconstruction")
            }
        ));
    }
}

#[test]
fn solana_tower_is_the_wire_field() {
    let x = tower_word(2);
    let mut power = 1;
    for i in 0..64 {
        assert_eq!(tower_word(1 << i), power);
        assert_eq!(wire_word(power), 1 << i);
        power = gf64_mul(power, x);
    }
    assert_eq!(power, tower_word(0x1b));
    assert_eq!(
        tower_word(u64::MAX),
        (0..64).fold(0, |sum, i| sum ^ tower_word(1 << i))
    );
}

/// Simulate a process restart after each crank, preserving only stage bytes.
fn resumed(boundary: &Boundary, raw: &[u8]) -> Option<Vec<u8>> {
    let mut scratch = vec![0u8; suffix::SCRATCH_BYTES + 1];
    // Deliberately unaligned. The account byte offset is a caller choice.
    for _ in 0..=56 {
        let mut resumed = scratch.clone();
        if suffix::crank(&HostKeccak256, boundary, raw, &mut resumed[1..])? {
            assert_eq!(
                suffix::crank(&HostKeccak256, boundary, raw, &mut resumed[1..]),
                None
            );
            return Some(resumed[1..].to_vec());
        }
        scratch = resumed;
    }
    panic!("suffix failed to terminate")
}

#[test]
fn both_schedules_consume_raw_compressed_bytes() {
    // Fixed nonce for an all-zero frame input, rounds and projection.
    // No grinding or external fixture needed on CI.
    let nonce = 36_877u64.to_le_bytes();
    let mut scratch = vec![Ext5::ZERO; 456];
    let mut weights = [Ext5::ZERO; 32];
    for (schedule, count) in [(Schedule::Everyday80, 42), (Schedule::Standard128, 56)] {
        let draws = sample(
            &HostKeccak256,
            schedule,
            &[0; 64],
            Ext5::ZERO,
            &[[0; 80]; 5],
            &[0; 456 * 40],
            &nonce,
        )
        .unwrap();
        assert_eq!(draws.positions().len(), count);
        let (root, siblings) = reference(draws.positions(), |_| [0; 256]);
        let boundary = Boundary {
            schedule,
            root,
            prior_chain: [0; 64],
            scalar: Ext5::ZERO,
        };
        let mut raw = 5u64.to_le_bytes().to_vec();
        raw.extend([0; 400 + 8 + 8]);
        raw.extend(456u64.to_le_bytes());
        raw.extend([0; 456 * 40]);
        raw.extend(1u64.to_le_bytes());
        raw.extend((27 * count as u64).to_le_bytes());
        raw.resize(raw.len() + 216 * count, 0);
        raw.extend(0u64.to_le_bytes());
        raw.extend((siblings.len() as u64).to_le_bytes());
        raw.extend(siblings.as_flattened());
        raw.extend(nonce);
        raw.extend(0u64.to_le_bytes());
        let mut check = |input: &[u8]| {
            verify_compressed(
                &HostKeccak256,
                &boundary,
                input,
                scratch.as_mut_slice().try_into().unwrap(),
                &mut weights,
                |_, _| Ext5::ZERO,
            )
            .is_some()
        };
        assert!(check(&raw));
        let state = resumed(&boundary, &raw).unwrap();
        assert_eq!(suffix::point(&state), draws.point);
        assert_eq!(suffix::terminal_scalar(&state), Ext5::ZERO);
        assert_eq!(suffix::projection(&state), &[0; 456 * 40]);
        assert_eq!(
            suffix::crank(
                &HostKeccak256,
                &boundary,
                &raw,
                &mut [0; suffix::SCRATCH_BYTES - 1]
            ),
            None
        );
        raw[18_688] ^= 1;
        assert!(!check(&raw));
        assert!(resumed(&boundary, &raw).is_none());
    }
}

#[test]
#[ignore = "set ROW_FIXTURES to the export directory from docs/notes/joined-row.md"]
fn same_opening_as_evm() {
    replay("ROW_FIXTURES", Schedule::Standard128);
    if std::env::var_os("ROW_EVERYDAY_FIXTURES").is_some() {
        replay("ROW_EVERYDAY_FIXTURES", Schedule::Everyday80);
    }
}

fn replay(path: &str, schedule: Schedule) {
    let dir = std::env::var_os(path).expect(path);
    let load = |name: &str| {
        std::fs::read(std::path::Path::new(&dir).join(format!("row-{name}.bin"))).unwrap()
    };
    let wire = load("tree");
    let root: &Digest48 = wire[..48].try_into().unwrap();
    let be = |data: &[u8]| {
        assert_eq!(&data[..28], &[0; 28]);
        u32::from_be_bytes(data[28..32].try_into().unwrap())
    };
    let count = be(&wire[48..80]) as usize;
    let (columns, tail) = wire[80..].split_at(288 * count);
    let positions: Vec<_> = columns.chunks_exact(288).map(be).collect();
    let (siblings, rest) = tail.as_chunks::<48>();
    assert!(rest.is_empty());
    let fs = load("fs");
    let scalar = load("scalar");
    let y = load("y");
    let scalar = scalar.as_chunks::<40>().0;
    assert_eq!(&fs[..8], b"\x04\x00\x02DRGF1");
    let y = y.as_slice().try_into().unwrap();
    let derive = |schedule, frame: &[u8]| {
        sample(
            &HostKeccak256,
            schedule,
            frame[8..72].try_into().unwrap(),
            tower_element(&scalar[0]),
            frame[72..472].as_chunks::<80>().0.try_into().unwrap(),
            y,
            frame[472..].try_into().unwrap(),
        )
    };
    let start = std::time::Instant::now();
    let draws = derive(schedule, &fs).expect("valid PoW");
    assert_eq!(draws.positions(), positions);
    let wrong = match schedule {
        Schedule::Everyday80 => Schedule::Standard128,
        Schedule::Standard128 => Schedule::Everyday80,
    };
    assert_ne!(derive(wrong, &fs).unwrap().positions(), positions);
    for (i, &x) in draws.point.iter().enumerate() {
        assert_eq!(x, tower_element(&scalar[1 + i]));
    }
    let mut weights = [Ext5::ZERO; 32];
    draws.row_weights(&mut weights);
    let setup = start.elapsed();
    let expected = load("weights");
    assert_eq!(expected.len(), 32 * 40);
    for (i, w) in expected.as_chunks::<40>().0.iter().enumerate() {
        assert_eq!(weights[i], tower_element(w));
    }
    // Diagnostic h comes from native verification, outside the proof.
    let start = std::time::Instant::now();
    let mut scratch = vec![Ext5::ZERO; 456];
    let buf: &mut [Ext5; 456] = scratch.as_mut_slice().try_into().unwrap();
    let projection = draws
        .check_scalar(buf, |i| tower_element(&scalar[6 + i]))
        .unwrap();
    let scalar_time = start.elapsed();
    assert_eq!(projection.at(1 << 18), None);
    let mut changed = fs.clone();
    changed[472] ^= 1;
    assert!(derive(schedule, &changed).is_none_or(|wrong| wrong.positions() != positions));

    let column = |i: usize, _: u32| -> Option<&Column> {
        columns[288 * i + 32..288 * (i + 1)].try_into().ok()
    };
    let start = std::time::Instant::now();
    assert!(verify(
        &HostKeccak256,
        root,
        draws.positions(),
        siblings,
        column
    ));
    let tree_time = start.elapsed();
    let claims = load("claims");
    assert_eq!(claims.len(), 40 * count);
    let start = std::time::Instant::now();
    for (i, claim) in claims.as_chunks::<40>().0.iter().enumerate() {
        assert_eq!(
            contract(&weights, column(i, positions[i]).unwrap()),
            tower_element(claim)
        );
    }
    let contract_time = start.elapsed();
    let start = std::time::Instant::now();
    for (i, claim) in claims.as_chunks::<40>().0.iter().enumerate() {
        assert_eq!(projection.at(positions[i]), Some(tower_element(claim)));
    }
    let eval = start.elapsed();
    assert!(draws.check_scalar(buf, |_| Ext5::ZERO).is_none());
    println!(
        "{schedule:?} host replay+weights={setup:?} scalar={scalar_time:?} tree={tree_time:?} contractions={contract_time:?} evaluate_y={eval:?}"
    );
    assert!(!verify(
        &HostKeccak256,
        root,
        &positions,
        siblings,
        |i, p| {
            let mut c = *column(i, p)?;
            if i == count - 1 {
                c[255] ^= 1;
            }
            Some(c)
        }
    ));
    // Both depth-16 fixtures have a 21,672-byte PIOP prefix and a further
    // 4,280 bytes of framing and lane claims. Check the precise boundary.
    let proof = load("proof");
    let suffix = &proof[21_672 + 4_280..];
    assert_eq!(&suffix[8..408], &fs[72..472]);
    let boundary = Boundary {
        schedule,
        root: *root,
        prior_chain: fs[8..72].try_into().unwrap(),
        scalar: tower_element(&scalar[0]),
    };
    let mut check = |input: &[u8]| {
        verify_compressed(
            &HostKeccak256,
            &boundary,
            input,
            buf,
            &mut weights,
            |_, i| tower_element(&scalar[6 + i]),
        )
        .is_some()
    };
    let timer = std::time::Instant::now();
    assert!(check(suffix));
    println!(
        "raw suffix={} host compressed={:?}",
        suffix.len(),
        timer.elapsed()
    );
    let state = resumed(&boundary, suffix).unwrap();
    assert_eq!(suffix::point(&state), draws.point);
    assert_eq!(suffix::terminal_scalar(&state), draws.terminal_scalar);
    for (a, b) in suffix::projection(&state)
        .as_chunks::<40>()
        .0
        .iter()
        .zip(y.as_chunks::<40>().0)
    {
        assert_eq!(Ext5::from_bytes(a), tower_element(b));
    }
    assert!(!check(&suffix[..suffix.len() - 1]));
    let mut altered = suffix.to_vec();
    // First sumcheck coefficient, first Y coefficient, first packed
    // word, final sibling, nonce and canopy count in the fixed format.
    for byte in [
        8,
        432,
        18_688,
        suffix.len() - 17,
        suffix.len() - 16,
        suffix.len() - 1,
    ] {
        altered[byte] ^= 1;
        assert!(!check(&altered));
        assert!(resumed(&boundary, &altered).is_none());
        altered[byte] ^= 1;
    }
    altered.push(0);
    assert!(!check(&altered));
    // Each inner node joins two children. n leaves and s siblings give n+s-1 inner nodes.
    println!(
        "samples={count} siblings={} keccak_calls={}",
        siblings.len(),
        2 * (2 * count + siblings.len() - 1)
    );
}
