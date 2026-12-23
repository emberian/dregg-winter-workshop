// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rows that hash: what a filled table has in them, and the equations of their cells.

use dsig_field::keccak::{State, keccak_p12, turboshake256};
use dsig_lastproof::circuit::{Circuit, random, sample_hashed};
use dsig_lastproof::hashing::{Kind, defect};
use rayon::prelude::*;

/// The first cell with an equation that does not hold, over all rows that hash and the zero ones around them.
fn first(table: &[u8]) -> Option<(usize, usize, usize, [i64; 2])> {
    (2..table.len() >> 11).into_par_iter().find_map_first(|r| {
        (0..2048).map(|c| (r, c % 32, c / 32, defect(table, r, c % 32, c / 32))).find(|d| d.3 != [0; 2])
    })
}

#[test]
fn the_rows_are_the_calls() {
    let (c, streams) = sample_hashed(9, 200);
    assert_eq!(Circuit::read(&c.bytes()).unwrap(), c);
    let (table, _) = c.fill(&streams).unwrap();
    assert_eq!(first(&table), None);
    // What is drawn is the duplex's.
    let mut state: State = [0; 25];
    let (mut taken, mut drawn) = (&streams[0][..], &streams[1][..]);
    for (len, squeezed) in &c.hashing.calls {
        let len = *len as usize;
        (0..len).for_each(|l| state[l] ^= taken[l]);
        state[len] ^= 0x30;
        state[16] ^= 1 << 63;
        keccak_p12(&mut state);
        taken = &taken[len..];
        if *squeezed {
            assert_eq!(drawn[..17], state[..17]);
            drawn = &drawn[17..];
        }
    }
    // And a tree's message has its digest.
    let mut trees = &streams[3][..];
    for s in &c.hashing.sponges {
        let len = s.blocks.iter().map(|b| *b as usize).sum();
        let bytes: Vec<u8> = trees[..len].iter().flat_map(|w| w.to_le_bytes()).collect();
        let mut digest = [0; 136];
        turboshake256(&bytes, s.domain, &mut digest);
        assert!(trees[len..len + 17].iter().zip(digest.chunks_exact(8)).all(|(w, d)| w.to_le_bytes() == d));
        trees = &trees[len + 17..];
    }
    // A word that its call does not give.
    let mut other = streams;
    other[1][20] ^= 1;
    assert!(c.fill(&other).unwrap_err().contains("word 20 of stream 1"));
}

/// Any cell that an equation speaks of, changed alone, breaks one.
#[test]
fn a_changed_cell_breaks_an_equation() {
    let (c, streams) = sample_hashed(9, 200);
    let (table, _) = c.fill(&streams).unwrap();
    let base = c.hashing.base as usize;
    let schedule = c.hashing.schedule();
    let mut read = [0usize; 9];
    for (i, h) in schedule.iter().enumerate() {
        let next = schedule.get(i + 1).copied().unwrap_or_default();
        let words = match h.kind {
            Kind::Theta0 => 0..15,
            Kind::Theta => 0..26,
            // The row of words before a call.
            Kind::None => 0..next.len as usize,
            _ => 0..25,
        };
        // Some places of each word, and every place of one.
        for b in words.filter(|b| h.kind != Kind::Theta || !(15..25).contains(b)) {
            for u in (0..64).filter(|u| b == i % 5 || (u * 7 + b + i) % 16 == 0) {
                for by in [1, 2] {
                    let mut t = table.clone();
                    let at = ((base + i) << 11) + b + 32 * u;
                    t[at] = (t[at] + by) % 5;
                    let near = base + i..(base + i + 3).min(1 << c.k);
                    let broken = near.into_iter().any(|r| (0..2048).any(|x| defect(&t, r, x % 32, x / 32) != [0; 2]));
                    assert!(broken, "cell {u} of word {b} of row {i}, a {:?}", h.kind);
                    read[h.kind as usize] += 1;
                }
            }
        }
    }
    println!("{read:?}");
}

/// The hashing's rows of the file `LAST_PROOF_ROWS`, on words made up for what its transcript and trees take.
#[test]
#[ignore = "reads LAST_PROOF_ROWS"]
fn the_rows_of_a_file() {
    let c = Circuit::read(&std::fs::read(std::env::var_os("LAST_PROOF_ROWS").expect("LAST_PROOF_ROWS")).unwrap()).unwrap();
    let streams = c.made_up(random(1));
    let table = c.fill_hashing(&streams).unwrap();
    assert_eq!(first(&table), None);
    println!("{} rows from {} on, {} calls and {} sponges: every equation holds", c.hashing.rows, c.hashing.base, c.hashing.calls.len(), c.hashing.sponges.len());
}
