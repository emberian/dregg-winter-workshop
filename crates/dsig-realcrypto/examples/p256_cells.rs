//! Where the committed cells of the pinned P-256 ECDSA descriptors are, per table: committed
//! columns (`4 rows` cells each in the hiding mode's batched commitment,
//! `dsig_piop::zk::BatchLayout`) and bus terms (`5` limbs of `4 rows` cells each in the `psi`
//! commitment of blinded inverses), and the power-of-two sizes both commitments pad to. The
//! batch also holds one Libra mask block, which is not counted here.
//!
//! `p256_ecdsa` commits its limbs as bits; `p256_ecdsa_a` range-checks them by one LogUp pull
//! per column, and each pull is two bus terms (its source rows and the range table's
//! multiplicity), so in hiding mode the `psi` commitment carries most of its cells.
//!
//! `cargo run -p dsig-realcrypto --example p256_cells`

use dsig_piop::ir::ColumnKind;
use dsig_realcrypto::pinned::Pinned;

fn log2_ceil(x: usize) -> u32 {
    x.max(1).next_power_of_two().trailing_zeros()
}

fn report(pinned: Pinned) {
    let desc = pinned.load();
    let mut terms = vec![0usize; desc.tables().len()];
    for bus in desc.buses() {
        for t in bus.terms() {
            terms[t.table()] += 1;
        }
    }
    let (mut cells, mut batch, mut psi) = (0usize, 0usize, 0usize);
    println!("{}", pinned.name());
    println!("{:<8} {:>7} {:>5} {:>6} {:>11} {:>11} {:>11}", "table", "rows", "cols", "terms", "cells", "batch cells", "psi cells");
    for (i, t) in desc.tables().iter().enumerate() {
        let cols = t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count();
        let b = cols * 4 * t.rows();
        let p = terms[i] * 5 * 4 * t.rows();
        cells += cols * t.rows();
        batch += b;
        psi += p;
        println!("{:<8} {:>7} {:>5} {:>6} {:>11} {:>11} {:>11}", t.name(), t.rows(), cols, terms[i], cols * t.rows(), b, p);
    }
    println!("gates {}, buses {}", desc.poly_gates().len(), desc.buses().len());
    println!("committed cells {cells}; batch {batch} (2^{}), psi {psi} (2^{})", log2_ceil(batch), log2_ceil(psi));
    println!();
}

fn main() {
    report(Pinned::P256Ecdsa);
    report(Pinned::P256EcdsaA);
}
