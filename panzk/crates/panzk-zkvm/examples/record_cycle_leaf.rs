// SPDX-License-Identifier: AGPL-3.0-or-later
//! `record_cycle_leaf DIR ROOM..`: what `cycle-leaf-emit` reads of a room's proofs over `GF(2^320)` at the cycle's tier, to `DIR/ROOM`.
//! It proves the room's full batch once, with fixed seeds, and reads no file.
use dsig_binfield::BinExt;
use panzk_zkvm::solana_squared::step::{fold, last_wire::LastOpening};

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = std::path::PathBuf::from(args.next().expect("a directory"));
    for name in args {
        let proof = fold::room(&name).expect("a room of a fold").last_wire_proof::<BinExt>(LastOpening::CYCLE).unwrap();
        proof.verify().unwrap();
        let at = dir.join(&name);
        std::fs::create_dir_all(&at).unwrap();
        for (file, text) in proof.files().unwrap() {
            std::fs::write(at.join(file), text).unwrap();
        }
    }
}
