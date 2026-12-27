// SPDX-License-Identifier: AGPL-3.0-or-later
//! Record the three shape inputs for the bound venue and local feed.
use panzk_zkvm::solana_squared::venue_circuit::general::{autopoietic, hall, partition_feed};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let dir = std::path::PathBuf::from(std::env::args_os().nth(1).ok_or("missing verifier directory")?);
    for (name, files) in [
        (autopoietic::SHAPE, autopoietic::shape_files()?),
        (partition_feed::SHAPE, partition_feed::shape_files()?),
        (hall::SHAPE, hall::shape_files()?),
    ] {
        let shape = dir.join(name);
        std::fs::create_dir_all(&shape)?;
        for (file, text) in files {
            std::fs::write(shape.join(file), text)?;
        }
    }
    Ok(())
}
