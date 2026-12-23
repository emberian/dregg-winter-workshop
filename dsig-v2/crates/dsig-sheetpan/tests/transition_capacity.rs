//! How wide a lane the recursive step takes: the same 2,048 nonlinear updates packed in 16 lanes of
//! one permutation, or in fewer lanes of a chain of them. The step checks its parent's word rows by the rows
//! of one recorded receiver, about 1,300 more for each permutation in a lane (`Dsig.Verifier.BatchRows`), and
//! has room for those of one ([`WIDEST`]). A receiver that reads the statement's words as data has as many rows
//! for any chain; with it `WIDEST` is 16.
#[path = "support/permutation.rs"]
mod permutation;

use dsig_sheetpan::StepError;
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

fn register(copies: usize, lanes: usize) -> Result<Transition, StepError> {
    let ports = TransitionPorts {
        input: [0, 1, 2, 3],
        output: core::array::from_fn(|i| 128 * copies + i),
        lanes,
    };
    Transition::new(chain(copies), ports)
}

/// The longest chain in one lane that registers.
const WIDEST: usize = 1;
/// The lanes that hold 16 permutations in chains of `WIDEST`.
const LANES: usize = 16 / WIDEST;

/// Chains up to `WIDEST` register, a longer lane for fewer of them, and longer chains are refused: no rows
/// are emitted for their receiver.
#[test]
fn registered_width_trades_lanes_for_rows() {
    let mut keys = std::collections::HashSet::new();
    for copies in [1, 2, 4, 8, 16] {
        let lanes = 16 / copies;
        if copies > WIDEST {
            let refusal = StepError::BadStatement("no emitted batch rows for this word system");
            assert_eq!(register(copies, lanes).err(), Some(refusal), "a chain of {copies}");
            continue;
        }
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

/// Two recursive blocks of 16 permutations in lanes of the widest chain that registers.
/// `cargo test --locked -j4 -p dsig-sheetpan --test transition_capacity -- maximum_width_recurses --nocapture`
#[test]
fn maximum_width_recurses() {
    use std::time::Instant;
    let app = register(WIDEST, LANES).unwrap();
    let mut state = INITIAL;
    let mut prior = None;
    for block in 0..2 {
        let mut lanes = vec![vec![0; app.lane_words()]; LANES];
        for words in &mut lanes {
            for i in 0..WIDEST {
                let trace = permutation::witness(state);
                words[128 * i..128 * i + 132].copy_from_slice(&trace[..132]);
                state = trace[128..132].try_into().unwrap();
            }
        }
        let start = Instant::now();
        let receipt = app.append_wide(INITIAL, prior.as_ref(), &lanes, [42 + block as u8; 32]).unwrap();
        eprintln!("block {block} prove {:?}", start.elapsed());
        let (count, start) = ((block + 1) * LANES as u64, Instant::now());
        let checked = app.verify(&receipt, INITIAL, count, state).unwrap();
        eprintln!("block {block} {} B verify {:?}", receipt.len(), start.elapsed());
        assert_eq!(checked.state(), state);
        assert_eq!(checked.steps(), count);
        // The same end states and permutations in lanes of one are another registered relation.
        if WIDEST > 1 {
            assert!(register(1, 16).unwrap().verify(&receipt, INITIAL, 16 * (block + 1), state).is_err());
        }
        prior = Some(checked);
    }
}
