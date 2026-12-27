// SPDX-License-Identifier: AGPL-3.0-or-later
// The browser fetches just the selected drawing or move program's pinned word circuit.
// Authenticate the byte lengths and the contents of both files before loading either.
use sha2::{Digest, Sha256};
use std::{env, fs, path::Path};

fn main() {
    let pins = ["agate", "bloom", "weave", "move"].map(|name| {
        let mut hash = Sha256::new();
        for ext in ["slbc", "slrn"] {
            let path = format!("../../../../panzk/crates/panzk-zkvm/artifacts/rvlift_art/gen_art_{name}/guest.words.{ext}");
            println!("cargo:rerun-if-changed={path}");
            let bytes = fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
            hash.update(u32::try_from(bytes.len()).unwrap().to_le_bytes());
            hash.update(bytes);
        }
        <[u8; 32]>::from(hash.finalize())
    });
    let flat: Vec<u8> = pins.into_iter().flatten().collect();
    fs::write(Path::new(&env::var_os("OUT_DIR").unwrap()).join("studio_pins.bin"), flat).unwrap();
}
