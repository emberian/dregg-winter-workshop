//! Where the committed cells of the pinned ML-DSA-65 descriptors are, per table, for
//! `mldsa65_verify` (with the row machine `m`, whose rows are the 18 NTTs and the pointwise
//! products of `A z - c t1 2^d`) and `mldsa65_residue` (`m` replaced by the eval check
//! `residue`): committed columns (`4 rows` cells each in the batched commitment,
//! `dsig_piop::zk::BatchLayout`) and bus terms (one inverse, `5` limbs of `4 rows` cells, per group
//! of at most `dsig_piop::zk::psi_group_size` terms of a table in the `psi` commitment), and the
//! power-of-two sizes both commitments pad to. For `mldsa65_verify` also
//! the sizes without `m`. The batch also holds one Libra mask block
//! (`BatchLayout::for_descriptor`), which is not counted here.
//!
//! `cargo run -p dsig-realcrypto --example mldsa65_cells`

use dsig_piop::ir::ColumnKind;
use dsig_piop::zk::psi_group_size;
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
    let (mut batch, mut psi, mut batch_m, mut psi_m) = (0usize, 0usize, 0usize, 0usize);
    println!("{} (psi_group_size {})", pinned.name(), psi_group_size(&desc));
    println!("{:<8} {:>7} {:>5} {:>6} {:>11} {:>11}", "table", "rows", "cols", "terms", "batch cells", "psi cells");
    for (i, t) in desc.tables().iter().enumerate() {
        let cols = t.columns().iter().filter(|c| c.kind() == ColumnKind::Committed).count();
        let b = cols * 4 * t.rows();
        let p = terms[i].div_ceil(psi_group_size(&desc)) * 5 * 4 * t.rows();
        batch += b;
        psi += p;
        if t.name() == "m" {
            batch_m = b;
            psi_m = p;
        }
        println!("{:<8} {:>7} {:>5} {:>6} {:>11} {:>11}", t.name(), t.rows(), cols, terms[i], b, p);
    }
    let checks: Vec<String> = desc.eval_checks().iter().map(|c| format!("{} (degree {})", c.name(), c.degree())).collect();
    println!("eval checks: {}", if checks.is_empty() { "none".into() } else { checks.join(", ") });
    println!("total batch {batch} (2^{}), psi {psi} (2^{})", log2_ceil(batch), log2_ceil(psi));
    if batch_m > 0 {
        println!(
            "without m: batch {} (2^{}), psi {} (2^{})",
            batch - batch_m,
            log2_ceil(batch - batch_m),
            psi - psi_m,
            log2_ceil(psi - psi_m)
        );
    }
    println!();
}

fn main() {
    report(Pinned::MlDsa65Verify);
    report(Pinned::MlDsa65Residue);
}
