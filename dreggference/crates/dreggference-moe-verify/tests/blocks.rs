// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rows of `MXFP4` blocks against `MXFP4` weights, in BF16: the arithmetic against Lean's vectors, and its receipt.
use std::borrow::Cow;

use dreggference_moe_verify::net::*;
use dreggference_moe_verify::receipt::*;
use dsig_projection::mxfp4::{Mxfp4, BIAS, MAX_SHIFT};
use dsig_projection::mxfp4_dot::{exact, Rebased};
use dsig_projection::release::{BlockSource, MatrixId, MatrixShape, DENSE};
use dsig_projection::{SumcheckVerifyError, WeightFormat};

const CELLS: usize = 11;
const CONTEXT: [u8; 32] = [7; 32];
const SHAPE: Shape = Shape { d: 96, h: 64, layers: 1, experts: 2, k: 1, shared: true, outputs: 5, memory: None };

fn lcg(s: &mut u64) -> u64 {
    *s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *s >> 33
}

/// Rows of blocks with scale bytes in `least..least + spread`.
fn blocks(n: usize, least: u8, spread: u64, s: &mut u64) -> Vec<u8> {
    (0..n).flat_map(|_| (0..17).map(|i| if i < 16 { lcg(s) as u8 } else { least + (lcg(s) % spread) as u8 }).collect::<Vec<_>>()).collect()
}

struct Generated;

impl BlockSource for Generated {
    type Format = Mxfp4;

    fn read_rows(&self, m: &MatrixShape, start: usize, rows: usize) -> Result<Cow<'_, [u8]>, SumcheckVerifyError> {
        let row = |r: usize| blocks(m.cols / 32, 118, 8, &mut (u64::from(m.id.slot) << 40 ^ u64::from(m.id.expert) << 20 ^ r as u64));
        Ok(Cow::Owned((start..start + rows).flat_map(row).collect()))
    }
}

/// `xs ws bits` in hex, or `nan` for the bits (`mxfp4-dot-vectors`).
#[test]
fn the_rounded_products_are_leans() {
    let (mut all, mut parted) = (0, 0);
    for line in include_str!("../artifacts/mxfp4_dot.txt").lines() {
        let f: Vec<&str> = line.split(' ').collect();
        let bytes = |h: &str| (0..h.len() / 2).map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap()).collect::<Vec<u8>>();
        let (x, w) = (bytes(f[0]), bytes(f[1]));
        all += 1;
        if f[2] == "nan" {
            assert!(exact(&x, &w).is_err(), "{line}");
            continue;
        }
        let bits = u16::from_str_radix(f[2], 16).unwrap();
        assert_eq!(exact(&x, &w).unwrap().bf16(), bits, "{line}");
        // The way a receipt has it, where the second row is one of weights.
        let cols = x.len() / 17 * 32;
        if let Ok(tile) = Mxfp4::decode(1, cols, &w) {
            let r = Rebased::new(cols, &x).unwrap();
            assert_eq!(r.round(&tile.product(&r.x), 1).unwrap(), [bits], "{line}");
            parted += 1;
        }
    }
    assert!(all > 300 && parted > 100, "{all} vectors, {parted} in parts");
}

/// Scales next to each other are one part, and over the whole range as many as it takes; every sum is the definition's.
#[test]
fn a_row_in_parts_has_the_same_sum() {
    let mut s = 5;
    for (least, spread, most) in [(120, 12, 1), (110, 40, 4), (0, 255, 22)] {
        let (x, w) = (blocks(64, least, spread, &mut s), blocks(64, BIAS, u64::from(MAX_SHIFT) + 1, &mut s));
        let r = Rebased::new(2048, &x).unwrap();
        assert!((1..=most).contains(&r.parts()), "{} parts", r.parts());
        let y = Mxfp4::decode(1, 2048, &w).unwrap().product(&r.x);
        assert_eq!(r.round(&y, 1).unwrap(), [exact(&x, &w).unwrap().bf16()]);
        assert!(r.round(&y[1..], 1).is_err());
    }
}

#[test]
fn block_products_are_opened_without_weights() {
    let (t, mut s) = (Tables::default(), 9);
    let dense = |slot| MatrixId { layer: 0, slot, expert: DENSE };
    let calls = [
        BlockRows { id: dense(ROUTER), raw: blocks(4 * 3, 120, 6, &mut s) },
        BlockRows { id: MatrixId { layer: 0, slot: UP, expert: 1 }, raw: blocks(2 * 3, 90, 60, &mut s) },
        BlockRows { id: dense(DOWN), raw: blocks(2, 120, 6, &mut s) },
    ];
    let groups = Groups::build(&SHAPE, Grouping::Whole, &Generated, CELLS).unwrap();
    let run = Run::of_blocks(&SHAPE, &Generated, &calls, CELLS).unwrap();
    let outputs = run.outputs.clone();
    for (c, y) in calls.iter().zip(&outputs) {
        let (rows, cols) = SHAPE.matrix(c.id).unwrap();
        let w = Generated.read_rows(&MatrixShape::tiled(c.id, rows, cols, CELLS), 0, rows).unwrap();
        let n = Mxfp4::block_bytes(1, cols);
        let want: Vec<u16> = c.raw.chunks(n).flat_map(|x| w.chunks(n).map(|w| exact(x, w).unwrap().bf16()).collect::<Vec<_>>()).collect();
        assert_eq!(*y, want);
    }
    let receipt = run.prove_blocks(&SHAPE, &t, Prover::Groups(&groups), &Generated, &CONTEXT, &calls).unwrap();
    let release = Release { shape: SHAPE, root: groups.root() };
    let check = |calls: &[BlockRows], r: &Receipt| verify_blocks(&release, &t, None::<&Generated>, &CONTEXT, calls, r);
    let bytes = receipt.to_bytes().unwrap();
    assert_eq!(check(&calls, &Receipt::from_bytes(&bytes).unwrap()).unwrap(), outputs);
    let raw: usize = calls.iter().map(|c| c.raw.len()).sum();
    println!("{raw} B of blocks ({} B as 16-bit integers), receipt {} B, of it products {} B", raw / 17 * 64, bytes.len(), receipt.product_bytes());

    // Another product, too small a change for BF16 to show included; another scale; other rows.
    for i in 0..3 {
        let mut r = receipt.clone();
        r.products[i][0] += 1;
        assert!(check(&calls, &r).is_err(), "product {i}");
        let mut c = calls.clone();
        c[i].raw[16] += 1;
        assert!(check(&c, &receipt).is_err(), "scale {i}");
    }
    assert!(check(&calls[..2], &receipt).is_err());
}
