// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit the proof-independent Pool5Spend receiver shape.
use panzk_zkvm::{solana_squared::shielded_spend::spend_circuit, transparent320};

fn main() {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).expect("output directory"));
    let shape = transparent320::shape(spend_circuit()).expect("Standard128 shape");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("shape.txt"), shape).unwrap();
}
