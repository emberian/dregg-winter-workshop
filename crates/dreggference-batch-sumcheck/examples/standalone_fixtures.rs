// SPDX-License-Identifier: Apache-2.0 OR MIT
use dreggference_batch_sumcheck::prover::standalone_fixture;

fn main() -> std::io::Result<()> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/fixtures");
    for (name, rings) in [("r1", 16), ("r2", 900)] {
        std::fs::write(
            root.join(format!("ring71_outer_lab_{name}.bin")),
            standalone_fixture(rings),
        )?;
    }
    Ok(())
}
