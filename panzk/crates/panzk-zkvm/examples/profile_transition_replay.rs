//! Local computation control for the registered recursive examples: the
//! node's replay of one block from its advice, digest included.
//! Run from the workspace root with the optimized test profile.
use panzk_zkvm::word_ivc::{Tip, WordIvc};
use std::{hint::black_box, time::Instant};
fn main() {
    for (name, k, advice, idx, count) in [
        (
            "mixer",
            64,
            (1u64..=64).map(|x| vec![x]).collect::<Vec<_>>(),
            vec![8],
            10000,
        ),
        ("permutation", 16, vec![vec![]; 16], vec![], 1000),
    ] {
        let base = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../dsig-v2/crates/dsig-sheetpan/descriptors");
        let bytes = std::fs::read(base.join(format!("transition_{name}.wprg"))).unwrap();
        let app = WordIvc::register(&bytes, k, &idx).unwrap();
        let mut tip = Tip::genesis(app.program(), vec![1, 17, 23, 41]).unwrap();
        let first = app.check_block(&tip, &advice).unwrap();
        let start = Instant::now();
        for _ in 0..count {
            tip = app.check_block(black_box(&tip), black_box(&advice)).unwrap();
        }
        println!(
            "{name} k={k} native Replay+check per block {:?} first={:?} last={:?}",
            start.elapsed() / count,
            first.state,
            black_box(tip.state)
        );
    }
}
