// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registration needs only the pinned circuit and the context byte count.
//! `record_hiding DIR pool5|credential|PATH.slbc|PATH.slcl CONTEXT_BYTES`
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use panzk_zkvm::solana_squared::{shielded_payword::payword_circuit, shielded_spend::spend_circuit, step::last_wire::hiding};
use std::path::PathBuf;

fn main() {
    let mut args = std::env::args().skip(1);
    let dir = PathBuf::from(args.next().expect("output directory"));
    let name = args.next().expect("pool5, credential or path to the pinned circuit");
    let n = args.next().expect("context length").parse().expect("a byte count");
    assert!(args.next().is_none());
    let loaded;
    let circuit = match name.as_str() {
        "pool5" => spend_circuit(),
        "payword" => payword_circuit(),
        "credential" => {
            loaded = LoadedSlabCircuit::from_slbc_bytes(include_bytes!("../descriptors/uniform_blind_vc_c5_r5_h2.slbc")).unwrap();
            &loaded
        }
        path => {
            let bytes = std::fs::read(path).unwrap();
            loaded = if bytes.starts_with(b"SLCL") {
                LoadedSlabCircuit::from_slcl_bytes(&bytes)
            } else {
                LoadedSlabCircuit::from_slbc_bytes(&bytes)
            }.unwrap();
            &loaded
        }
    };
    let files = hiding::files(circuit, n).expect("unsupported hiding child");
    std::fs::create_dir_all(&dir).unwrap();
    for (file, data) in files {
        std::fs::write(dir.join(file), data).unwrap();
    }
}
