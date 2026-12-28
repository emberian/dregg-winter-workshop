// SPDX-License-Identifier: AGPL-3.0-or-later
//! Emit only the rehearsal shape. It never enters the deployed key tree.
use panzk_zkvm::{sem_vm::SemVmProgram, solana_squared::step::sbpf_evidence_book::pair_shape_files};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).ok_or("missing shape directory")?);
    let bytes = include_bytes!("../artifacts/sem_vm/solana_squared_sbpf_evidence_pair.semstate");
    let vm = SemVmProgram::from_lean_state_book_bytes(bytes).expect("emitted pair state");
    std::fs::create_dir_all(&dir)?;
    for (file, text) in pair_shape_files(Box::leak(Box::new(vm))).map_err(|err| format!("recording the paid pair: {err:?}"))? {
        std::fs::write(dir.join(file), text)?;
    }
    Ok(())
}
