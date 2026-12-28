// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the single shield invoice shape for the paired closing lane.
use panzk_zkvm::solana_squared::note_box;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).ok_or("missing verifier directory")?).join(note_box::SHAPE);
    std::fs::create_dir_all(&dir)?;
    for (file, text) in note_box::shape_files().map_err(|e| format!("note box shape: {e:?}"))? {
        std::fs::write(dir.join(file), text)?;
    }
    Ok(())
}
