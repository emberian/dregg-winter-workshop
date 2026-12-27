// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the default room's L1 key once, alongside its verifier. The sequencer
//! can check a proof without building a prover's table for an empty batch.
use std::path::PathBuf;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, closed::mosaic, fold, l1::{Opening1, Programs}};

fn main() {
    let rooms = PathBuf::from(std::env::args_os().nth(1).expect("rooms directory"));
    let programs = Programs::read(&rooms, mosaic::ROOM).unwrap();
    let book = mosaic::node_book(&rooms).unwrap();
    let mut batch = Batch::new([1; 4], &Ledger::default());
    batch.tick();
    let mut tape = batch.proving_tape();
    mosaic::attach(&mut tape, &[]).unwrap();
    tape.run().unwrap();
    let proof = mosaic::prove(book, &tape.inst, tape.pre, tape.arena(), Opening1::EVERYDAY, [4; 32]).unwrap();
    assert_eq!(proof.statement.settled_root, tape.post);
    assert!(proof.opening_is_a_row().unwrap());
    let key = proof.key(&programs).unwrap();
    let bytes = key.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>();
    std::fs::write(rooms.join(mosaic::ROOM).join(fold::KEY_FILE), bytes).unwrap();
}
