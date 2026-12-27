// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record `verifier/payword_leg/{shape,header,cursors,calls,runs}.txt` from the unified live-`View`
//! `pool5_payword_leg.semstate` book and hiding child descriptors `verifier/{pool5,payword}/verifier.desc`.

use std::path::PathBuf;

use panzk_zkvm::solana_squared::step::closing::payword::{
    load_payword_leg_from_path, payword_leg_shape_files,
};

fn main() {
    let mut args = std::env::args().skip(1);
    let sem_vm = PathBuf::from(args.next().expect("usage: record_payword_leg <sem_vm-dir>"));
    let book_path = sem_vm.join("pool5_payword_leg.semstate");
    let verifier_dir = sem_vm.join("verifier");
    // A proof keeps its book for as long as the program runs.
    let prog = Box::leak(Box::new(load_payword_leg_from_path(&book_path).expect("load pool5_payword_leg.semstate")));
    let files = payword_leg_shape_files(prog, &verifier_dir).expect("record payword_leg shape");
    let out = verifier_dir.join("payword_leg");
    std::fs::create_dir_all(&out).expect("create payword_leg dir");
    for (name, body) in files {
        std::fs::write(out.join(name), body).expect("write shape file");
    }
    eprintln!("recorded payword_leg shape files into {}", out.display());
}
