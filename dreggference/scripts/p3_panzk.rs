//! Read the registered HOL leaf's flat public word systems. No prover.
use panzk_zkvm::zolean::zkhol_semvm_program;
use std::io::{self, Write};
fn main() {
    let leaf = zkhol_semvm_program();
    let mut out = io::BufWriter::new(io::stdout().lock());
    out.write_all(leaf.book_digest()).unwrap();
    for (i, r) in leaf.regions().iter().enumerate() {
        let sys = &r.system;
        eprintln!(
            "{i} {} {} rows {} blocks",
            r.name,
            sys.consts.len(),
            sys.blocks.len()
        );
        if !sys.blocks.is_empty() {
            continue;
        }
        out.write_all(&sys.digest48()).unwrap();
        for x in [
            r.region_id as usize,
            sys.transparent_row_vars(),
            sys.transparent_word_vars(),
            sys.consts.len(),
        ] {
            out.write_all(&(x as u64).to_le_bytes()).unwrap();
        }
        for v in sys.consts.iter().flatten() {
            out.write_all(&v.to_le_bytes()).unwrap();
        }
    }
}
