//! Same deterministic Standard128 tile, with and without dense caches.
//! Run `cargo run --profile test -p dsig-lattice-pcs --example packed_bonsai -- 20`.
use dsig_field::{rng::SplitMix64, transcript::Transcript};
use dsig_lattice_pcs::{
    params::{OuterLab71Params, ColumnKind},
    prover::prove_open,
    ring71::SecurityTier,
    ternary_bonsai::{CompactTernaryState, PackedTernaryTile, commit_ternary_packed},
    verifier::verify_open,
};
use std::{mem::size_of_val, time::Instant};

fn main() {
    let log_n: usize = std::env::args().nth(1).map_or(20, |s| s.parse().unwrap());
    assert!((12..=24).contains(&log_n));
    let params =
        OuterLab71Params::setup_norm1_for_tier(log_n, SecurityTier::Standard128, [0x34; 32]).unwrap();
    let tile = PackedTernaryTile::sample_bonsai_tile(1, 1 << log_n, log_n, 42);
    let mut rng = SplitMix64::new(211);
    let point: Vec<_> = (0..log_n).map(|_| rng.ext5()).collect();
    let transcript = || Transcript::new(b"dww/packed-compare");
    let seed = [0x87; 32];
    let start = Instant::now();
    let (dense, stats) = commit_ternary_packed(&params, &tile, seed);
    let dense_time = start.elapsed();
    let before = stats.prover_state_bytes
        + size_of_val(tile.pos_words.as_slice())
        + size_of_val(tile.neg_words.as_slice())
        + size_of_val(dense.root.0.as_slice());
    let start = Instant::now();
    let packed = CompactTernaryState::commit(&params, tile, seed).unwrap();
    let packed_time = start.elapsed();
    assert_eq!(packed.root(), &dense.root);
    println!(
        "2^{log_n} Standard128, vector payload {before} -> {} B, commit {dense_time:?} -> {packed_time:?}",
        packed.payload_bytes()
    );
    // Alternate order to expose warmup and avoid hiding variance.
    for reverse in [false, true] {
        let mut expected = None;
        for compact in [reverse, !reverse] {
            let mut tr = transcript();
            let start = Instant::now();
            let (value, proof) = if compact {
                packed.open(&params, &point, &mut tr)
            } else {
                prove_open(&params, &dense, &point, &mut tr)
            }
            .unwrap();
            let elapsed = start.elapsed();
            let start = Instant::now();
            verify_open(
                &params,
                packed.root(),
                &point,
                value,
                ColumnKind::Ternary,
                None,
                &proof,
                &mut transcript(),
            )
            .unwrap();
            let verify = start.elapsed();
            let wire = proof.to_bytes();
            println!(
                "{}: open {elapsed:?}, verify {verify:?}, {} B",
                if compact { "packed" } else { "dense" },
                wire.len()
            );
            let result = (value, tr.challenge_bytes32(), wire);
            if let Some(previous) = expected.take() {
                assert!(previous == result, "opening, value or transcript changed");
            } else {
                expected = Some(result);
            }
        }
    }
}
