//! Time the native Bushel zkML adapter on the synthetic public ternary layer
//! and lookup used by `zkml_oracle::tests`. Run with
//! `DSIG_THREADS=2 cargo run --profile test -p panzk-zkvm --example zkml_layer_profile`.
//!
//! Both WHIR openings are transparent. The public projection result feeds eight
//! six-bit indices into a ReLU-like table. There is no prompt binding, SemVM
//! execution or full-model replay. A fixed UMEM boundary enters the transcript,
//! but the timer excludes a Twist proof, grant authentication and host resumption.
//! Component byte counts exclude public vectors, boundary and receipt framing.

#[cfg(not(feature = "full"))]
fn main() {
    eprintln!("zkml_layer_profile requires the full feature");
}

#[cfg(feature = "full")]
fn main() {
    use dsig_field::Fp;
    use dsig_field::rng::{SplitMix64, XofRng};
    use dsig_hypergraph::ternary_bonsai::TernaryGroupMatrix;
    use dsig_twist::{UmemBoundary, UmemRoot};
    use panzk_zkvm::zkml_oracle::{
        NonlinearQuantize, ZkMlBonsaiCaveat, build_lookup_activation_graph, nonlinear_graph_digest,
        prove_bonsai_layer_receipt, verify_bonsai_layer_receipt,
    };
    use std::time::{Duration, Instant};

    let (rows, cols) = (16, 256);
    let layer = TernaryGroupMatrix::sample_bonsai_layer(rows, cols, 0xB045_A101);
    let table: Vec<_> = (0..64u64)
        .map(|i| Fp::new(i.saturating_sub(31) * 3))
        .collect();
    let graph = build_lookup_activation_graph(&table, 8).unwrap();
    let boundary = UmemBoundary {
        init_root: UmemRoot::D32([0x10; 32]),
        final_root: UmemRoot::D32([0x20; 32]),
    };
    let caveat = ZkMlBonsaiCaveat {
        verifier: 11,
        caveat_id: 42,
        model_layer_digest: layer.transcript_digest(),
        rows: rows as u32,
        cols: cols as u32,
        hadamard_block: cols as u32,
        expected_input_commitment: None,
        expected_output_digest: None,
        nonlinear: Some((
            nonlinear_graph_digest(&graph),
            NonlinearQuantize::LowBits { count: 8, bits: 6 },
        )),
        required_umem_boundary: Some(boundary),
    };
    let mut prng = SplitMix64::new(0xBEEF);
    let x: Vec<Fp> = (0..cols).map(|_| prng.fp()).collect();
    let mut proving = [Duration::ZERO; 5];
    let mut verifying = [Duration::ZERO; 5];
    println!(
        "Native public ternary {rows}x{cols} + 8 lookups, transparent WHIR, proof components only"
    );
    for i in 0..=proving.len() {
        let mut rng = XofRng::from_seed([0x31 + i as u8; 32]);
        let start = Instant::now();
        let (receipt, _) =
            prove_bonsai_layer_receipt(&caveat, &layer, Some(&graph), &x, Some(boundary), &mut rng)
                .unwrap();
        let prove = start.elapsed();
        let start = Instant::now();
        verify_bonsai_layer_receipt(&caveat, &layer, Some(&graph), &receipt).unwrap();
        let verify = start.elapsed();
        if i == 0 {
            continue;
        }
        proving[i - 1] = prove;
        verifying[i - 1] = verify;
        let linear = receipt.optic_proof.size_bytes();
        let nonlinear = receipt.nonlinear.as_ref().unwrap().proof.size_bytes();
        println!(
            "run={i} prove={prove:?} verify={verify:?} bytes={} (linear={linear} nonlinear={nonlinear})",
            linear + nonlinear
        );
    }
    proving.sort_unstable();
    verifying.sort_unstable();
    println!(
        "Warm medians prove={:?} verify={:?}",
        proving[2], verifying[2]
    );
}
