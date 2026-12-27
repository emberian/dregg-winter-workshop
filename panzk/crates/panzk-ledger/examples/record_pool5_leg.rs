// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the Common128-backed Pool5 bound program for ClosingBook lane 18.
use panzk_ledger::solana_squared::step::closing::shielded::pool5_leg_shape_files;

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).ok_or("missing verifier directory")?);
    let wide = std::env::args_os().nth(2).as_deref() == Some(std::ffi::OsStr::new("--wide"));
    let (target, files) = if wide {
        use panzk_ledger::solana_squared::{shielded_spend::wide_spend_circuit, step::last_wire::hiding};
        (dir.join("pool5_wide"), hiding::files(wide_spend_circuit(),32).map_err(|e| format!("pool5_wide: {e:?}"))?)
    } else {
        (dir.join("pool5_leg"), pool5_leg_shape_files(&dir).map_err(|e| format!("pool5_leg: {e:?}"))?)
    };
    std::fs::create_dir_all(&target)?;
    for (name, text) in files {
        std::fs::write(target.join(name), text)?;
    }
    Ok(())
}
