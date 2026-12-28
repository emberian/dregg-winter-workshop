// SPDX-License-Identifier: AGPL-3.0-or-later
use panzk_ledger::solana_squared::step::closing::launchpad;
fn main() {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).expect("directory"));
    let proof = launchpad::recording().unwrap().prove([7; 32]).unwrap();
    proof.verify().unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    for (name, data) in proof.files().unwrap() {
        std::fs::write(dir.join(name), data).unwrap();
    }
}
