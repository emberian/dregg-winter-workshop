// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the shapes of `payword_leg`, a channel's leg on a shielded account, and of `payword_wrap`, the proof of that proof which a node
//! takes. The second is made with the verifier of the first, which `panzk-verifier-emit` writes between them.

use std::path::{Path, PathBuf};
use std::process::Command;

use panzk_zkvm::sem_vm::SemVmProgram;
use panzk_zkvm::solana_squared::step::{
    closing::{descriptor, payword::{load_payword_leg_from_path, record_payword_shapes}},
    last_wire::LastWireProof,
};

fn record(dir: &Path, proof: &LastWireProof) {
    std::fs::create_dir_all(dir).unwrap();
    for (name, body) in proof.files().unwrap() {
        std::fs::write(dir.join(name), body).unwrap();
    }
}

fn main() {
    let mut args = std::env::args_os().skip(1);
    let dir = PathBuf::from(args.next().expect("record_payword_leg <sem_vm-dir> <panzk-verifier-emit>"));
    let emit = args.next().expect("path to panzk-verifier-emit");
    // A proof keeps its book for as long as the program runs.
    let prog = Box::leak(Box::new(load_payword_leg_from_path(&dir.join("pool5_payword_leg.semstate")).unwrap()));
    let wrap = SemVmProgram::from_lean_state_book_bytes(&std::fs::read(dir.join("masp_wrap.semstate")).unwrap()).unwrap();
    let verifier = dir.join("verifier");
    let outer = record_payword_shapes(prog, Box::leak(Box::new(wrap)), &verifier, |inner| {
        let leg = verifier.join("payword_leg");
        record(&leg, inner);
        assert!(Command::new(emit).arg("--descriptor").arg(&leg).status().unwrap().success());
        descriptor(&verifier, "payword_leg").unwrap()
    })
    .unwrap();
    record(&verifier.join("payword_wrap"), &outer);
}
