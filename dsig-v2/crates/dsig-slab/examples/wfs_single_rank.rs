//! Measure one hiding proof per native Lean WFS export.
//! Run the paper's wfs-bench --export DIR, then pass DIR as the only argument.
//! The deterministic benchmark coins are for these public synthetic fixtures only.

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit,
};
use std::{fs, path::Path, time::Instant};

fn words(path: &Path) -> Vec<u64> {
    let bytes = fs::read(path).expect("read Lean words");
    assert_eq!(bytes.len() % 8, 0);
    bytes.chunks_exact(8).map(|x| u64::from_le_bytes(x.try_into().unwrap())).collect()
}

fn main() {
    let dir = std::env::args_os().nth(1).expect("directory from wfs-bench --export");
    let mut rng = XofRng::from_seed([0xb7; 32]);
    let context = b"wfs/single-rank/benchmark/v1";
    let profile = BinZkProfile::Everyday80;
    let dest = Destination::Offchain;
    println!("family,n,words,prove_ms,verify_ms,proof_bytes");
    for n in [1024, 4096] {
        for family in ["singleSccChain", "mixed"] {
            let stem = Path::new(&dir).join(format!("{family}-{n}"));
            let bytes = fs::read(stem.with_extension("slbc")).expect("read Lean SLBC");
            let circuit = LoadedSlabCircuit::from_slbc_bytes(&bytes).expect("load descriptor");
            let public = words(&stem.with_extension("pub"));
            let mut witness = words(&stem.with_extension("wit"));
            assert_eq!(public.len(), 2 * n);
            assert_eq!(circuit.pub_io_len(), public.len());
            assert_eq!(circuit.num_words(), witness.len());
            // The guard is false and c_0 true. The mixed program starts with a fact.
            assert_eq!(&public[..2], if family == "mixed" { &[1, 0] } else { &[0, 1] });
            circuit.check_witness(&public, &witness).expect("Lean witness satisfies circuit");
            let rank = witness[2];
            witness[2] = n as u64;
            assert!(circuit.check_witness(&public, &witness).is_err());
            witness[2] = rank;
            let start = Instant::now();
            let proof = prove_slab_circuit(&circuit, &public, &witness, context, profile, dest, &mut rng)
                .expect("prove WFS circuit");
            let prove = start.elapsed().as_nanos();
            let encoded = proof.to_bytes();
            let decoded = SlabCircuitProof::from_bytes(&encoded).expect("proof wire roundtrip");
            let start = Instant::now();
            verify_slab_circuit(&circuit, &public, context, profile, dest, &decoded).expect("verify WFS");
            let verify = start.elapsed().as_nanos();
            println!("{family},{n},{},{:.6},{:.6},{}", witness.len(), prove as f64 / 1e6,
                verify as f64 / 1e6, encoded.len());
        }
    }
}
