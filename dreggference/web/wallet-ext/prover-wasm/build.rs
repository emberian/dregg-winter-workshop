// SPDX-License-Identifier: AGPL-3.0-or-later
//! Group like bytes of the circuit's word indices for the browser's Brotli stream.
//! Witness programs have runs of triples, so store the difference from the preceding triple.
#[path = "src/descriptor.rs"]
mod descriptor;
use std::{env, fs, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-changed=src/descriptor.rs");
    if env::var_os("CARGO_FEATURE_CREDENTIALS").is_none() {
        return;
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    for name in ["vc_sdjwt.slcl", "vc_sdjwt.slrn", "vc_sdjwt_kb.slcl", "vc_sdjwt_kb.slrn", "vc_mdl.slcl", "vc_mdl.slrn"] {
        let path = format!("../../../../panzk/crates/panzk-zkvm/descriptors/{name}");
        println!("cargo:rerun-if-changed={path}");
        let bytes = fs::read(path).expect("run scripts/emit-all for the credential descriptors");
        let mut packed = bytes.clone();
        let words = bytes.len() / 4;
        let stride = descriptor::stride(name);
        let word = |i: usize| u32::from_le_bytes(bytes[i * 4..i * 4 + 4].try_into().unwrap());
        for i in 0..words {
            let delta = if stride != 0 && i >= stride { word(i).wrapping_sub(word(i - stride)) } else { word(i) };
            for (lane, b) in delta.to_le_bytes().into_iter().enumerate() {
                packed[lane * words + i] = b;
            }
        }
        assert!(descriptor::unpack(&packed, name) == bytes, "failed to round-trip {name}");
        fs::write(out.join(name), packed).unwrap();
    }
}
