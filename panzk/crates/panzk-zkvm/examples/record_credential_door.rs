// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the `TransparentMachine` shape inputs of the lane-18 credential door's three programs
//! (`credential_word`, `credential_leg` and `credential_pass`).
use panzk_zkvm::solana_squared::step::closing::credential_door;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let dir = std::path::PathBuf::from(args.next().ok_or("missing verifier directory")?);
    let selected: Vec<String> = args.map(|a| a.to_string_lossy().into_owned()).collect();
    let want = |name: &str| selected.is_empty() || selected.iter().any(|s| s == name);
    for name in [credential_door::WORD_SHAPE, credential_door::ACT_SHAPE, credential_door::PASS_SHAPE] {
        if !want(name) {
            continue;
        }
        let files = match name {
            credential_door::WORD_SHAPE => credential_door::word_shape_files(&dir),
            credential_door::ACT_SHAPE => credential_door::act_shape_files(&dir),
            credential_door::PASS_SHAPE => credential_door::pass_shape_files(&dir),
            _ => unreachable!(),
        }
        .map_err(|e| format!("{name}: {e:?}"))?;
        let shape = dir.join(name);
        std::fs::create_dir_all(&shape)?;
        for (file, text) in files {
            std::fs::write(shape.join(file), text)?;
        }
    }
    Ok(())
}
