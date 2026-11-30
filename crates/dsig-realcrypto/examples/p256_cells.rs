//! Where the committed cells of the pinned P-256 ECDSA descriptors are, per table: committed
//! columns (`4 rows` cells each in the hiding mode's batched commitment,
//! `dsig_piop::zk::BatchLayout`) and bus terms, and the power-of-two sizes both commitments pad
//! to. The `psi` commitment of blinded inverses has one inverse (`5` limbs of `4 rows` cells) per
//! group of at most `k` bus terms of a table (`dsig_piop::zk::PsiGroups`): its cells are given
//! for `k = 1, 2, 4, 8`, the public entry points' `dsig_piop::zk::psi_group_size` marked. The batch also holds one
//! Libra mask block, which is not counted here.
//!
//! `p256_ecdsa` commits its limbs as bits; `p256_ecdsa_a` range-checks them by one LogUp pull
//! per column, and each pull is two bus terms (its source rows and the range table's
//! multiplicity), so in hiding mode the `psi` commitment carries most of its cells.
//!
//! `cargo run -p dsig-realcrypto --example p256_cells`

use dsig_piop::ir::ColumnKind;
use dsig_piop::zk::psi_group_size;
use dsig_realcrypto::pinned::Pinned;

fn log2_ceil(x: usize) -> u32 {
    x.max(1).next_power_of_two().trailing_zeros()
}

/// The group sizes reported.
const KS: [usize; 4] = [1, 2, 4, 8];

/// The `psi` cells of `terms` bus terms on a table of `rows` rows with groups of `k`.
fn psi_cells(terms: usize, rows: usize, k: usize) -> usize {
    terms.div_ceil(k) * 5 * 4 * rows
}

fn report(pinned: Pinned) {
    let desc = pinned.load();
    let mut terms = vec![0usize; desc.tables().len()];
    for bus in desc.buses() {
        for t in bus.terms() {
            terms[t.table()] += 1;
        }
    }
    let (mut cells, mut batch, mut psi) = (0usize, 0usize, [0usize; KS.len()]);
    println!("{}", pinned.name());
    let auto = psi_group_size(&desc);
    let head: Vec<String> = KS.iter().map(|k| format!("psi k={k}{}", if *k == auto { "*" } else { "" })).collect();
    println!("{:<8} {:>7} {:>5} {:>6} {:>11} {:>11} {:>11} {:>11} {:>11} {:>11}", "table", "rows", "cols", "terms", "cells", "batch cells", head[0], head[1], head[2], head[3]);
    for (i, t) in desc.tables().iter().enumerate() {
        let cols = t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count();
        let b = cols * 4 * t.rows();
        let p = KS.map(|k| psi_cells(terms[i], t.rows(), k));
        cells += cols * t.rows();
        batch += b;
        for (acc, v) in psi.iter_mut().zip(p) {
            *acc += v;
        }
        println!(
            "{:<8} {:>7} {:>5} {:>6} {:>11} {:>11} {:>11} {:>11} {:>11} {:>11}",
            t.name(), t.rows(), cols, terms[i], cols * t.rows(), b, p[0], p[1], p[2], p[3]
        );
    }
    println!("gates {}, buses {}", desc.poly_gates().len(), desc.buses().len());
    println!("committed cells {cells}; batch {batch} (2^{})", log2_ceil(batch));
    for (k, p) in KS.iter().zip(psi) {
        println!("psi k = {k}: {p} (2^{})", log2_ceil(p));
    }
    println!();
}

fn main() {
    report(Pinned::P256Ecdsa);
    report(Pinned::P256EcdsaA);
    report(Pinned::P256EcdsaAShared);
}
