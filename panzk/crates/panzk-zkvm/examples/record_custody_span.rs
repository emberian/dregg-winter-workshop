// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the custody span room after the recursive registry and its book exist.
use panzk_zkvm::solana_squared::step::{closed::custody_span::{CustodySpanBook, SPAN_OPENING}, fold::Keys};
use std::{fs, path::PathBuf};

fn main() -> Result<(), String> {
    let dir = PathBuf::from(std::env::args_os().nth(1).ok_or("expected sem_vm directory")?);
    let keys = Keys::read(&dir.join("verifier"))?;
    let book = CustodySpanBook::read(&dir, &keys)?;
    let out = dir.join("last_proof/custody_span");
    fs::create_dir_all(&out).map_err(|e| e.to_string())?;
    for (file, text) in book.shape_files(&keys, SPAN_OPENING).map_err(|e| format!("{e:?}"))? {
        fs::write(out.join(file), text).map_err(|e| format!("{file}: {e}"))?;
    }
    Ok(())
}
