// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the joint directory seal/clock shape under its own name.
//! Both branches use this one book, room, opening and descriptor.
use panzk_zkvm::solana_squared::{
    oblivious_directory_account::{Action, Directory, FORCE_WINDOW, NotarylessJudge},
    step::{
        ZERO, closed::directory::Replay,
        closing::directory::{Binding, Candidate, DirectoryMeta, Frame, Pins, clock},
    },
};

fn main() {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).expect("verifier directory")).join(clock::SHAPE);
    let state = Directory::genesis([7; 50], FORCE_WINDOW);
    let meta = DirectoryMeta::of_directory(&state, 0, ZERO, ZERO).commitment();
    let pins = Pins { authority: [1; 4], edit: [2; 4], gate: [3; 4], studio: [4; 4] };
    let before = Frame {
        directory: Frame::directory_leaf(&state, meta),
        studio: [5; 4], doors: [6; 4], config: pins.config(),
    };
    let binding = Binding { instance: [7; 4], tx: [8; 4], account: [9; 4], nonce: 0, slot: 1 };
    let replay = Replay::new(&state, &NotarylessJudge::new([10; 50]), &Action::SealBatch(binding.slot)).unwrap();
    let seal = Candidate::directory(pins, binding, before, [meta; 2], &replay).unwrap();
    let seal = seal.joint_seal().unwrap();
    let proof = seal.prove(None, [11; 32]).unwrap();
    proof.verify().unwrap();
    println!("{}: {:?}, {} proof bytes", clock::SHAPE, seal.room(), proof.proof.to_bytes().len());
    std::fs::create_dir_all(&dir).unwrap();
    for (file, text) in proof.files().unwrap() {
        std::fs::write(dir.join(file), text).unwrap();
    }
}
