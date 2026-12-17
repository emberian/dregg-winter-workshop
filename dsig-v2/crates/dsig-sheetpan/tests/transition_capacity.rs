//! Compare the same 2,048 nonlinear updates packed in 16, 8, 4, 2 and 1 lanes.
#[path = "support/permutation.rs"]
mod permutation;

use dsig_sheetpan::transition::{State, Transition, TransitionPorts};
use dsig_slab::word_ops::{WordSystem, WordSystemComposer};

const CIRCUIT: &[u8] = include_bytes!("../descriptors/transition_permutation.wprg");
const INITIAL: State = [1, 17, 23, 41];

/// Alias the output of each Lean circuit with the next circuit's input.
fn chain(copies: usize) -> WordSystem {
    let gadget = WordSystem::from_lean_wprg_bytes(CIRCUIT).unwrap();
    let mut composer = WordSystemComposer::empty();
    let indices = composer.alloc_vec(copies * 128 + 4);
    for i in 0..copies {
        composer
            .embed(&gadget, &indices[128 * i..128 * i + 132])
            .unwrap();
    }
    composer.finish().unwrap()
}

fn register(copies: usize, lanes: usize) -> Result<Transition, dsig_sheetpan::StepError> {
    let ports = TransitionPorts {
        input: [0, 1, 2, 3],
        output: core::array::from_fn(|i| 128 * copies + i),
        lanes,
    };
    Transition::new(chain(copies), ports)
}

#[test]
fn registered_width_trades_lanes_for_rows() {
    let mut keys = std::collections::HashSet::new();
    for copies in [1, 2, 4, 8, 16] {
        let lanes = 16 / copies;
        let app = register(copies, lanes).unwrap();
        assert!(keys.insert(app.key_digest()));
        let geometry = app.capacity();
        eprintln!("{geometry:?}");
        assert_eq!(geometry.words_per_lane * geometry.physical_lanes, 4096);
        assert_eq!(geometry.rows_per_lane * geometry.physical_lanes, 2048);
        assert_eq!(geometry.physical_lanes, lanes);
        assert!(register(copies, lanes + 1).is_err());
    }
    assert!(register(17, 1).is_err());
}

/// Two recursive blocks of one 4,096-word lane holding 16 chained permutations.
/// `cargo test --locked -j4 -p dsig-sheetpan --test transition_capacity -- maximum_width_recurses --nocapture`
/// with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`: 14 to 20 s wall, 1.72 GiB peak RSS
/// (this Mac, 2026-12-17; a block proves in 7 to 12 s, verifies in 20 to 31 ms, 526 KB).
#[test]
fn maximum_width_recurses() {
    use std::time::Instant;
    let app = register(16, 1).unwrap();
    let small = register(1, 16).unwrap();
    let mut state = INITIAL;
    let mut prior = None;
    for block in 0..2 {
        let mut words = vec![0; app.lane_words()];
        for i in 0..16 {
            let trace = permutation::witness(state);
            words[128 * i..128 * i + 132].copy_from_slice(&trace[..132]);
            state = trace[128..132].try_into().unwrap();
        }
        let start = Instant::now();
        let receipt = app
            .append_wide(INITIAL, prior.as_ref(), &[words], [42 + block as u8; 32])
            .unwrap();
        eprintln!("block {block} prove {:?}", start.elapsed());
        let start = Instant::now();
        let checked = app.verify(&receipt, INITIAL, block + 1, state).unwrap();
        eprintln!(
            "block {block} {} B verify {:?}",
            receipt.len(),
            start.elapsed()
        );
        assert_eq!(checked.state(), state);
        assert_eq!(checked.steps(), block + 1);
        // Same state endpoints, same physical block count, distinct registered relations.
        assert!(
            small
                .verify(&receipt, INITIAL, 16 * (block + 1), state)
                .is_err()
        );
        prior = Some(checked);
    }
}
