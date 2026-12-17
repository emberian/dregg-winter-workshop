//! Check that the independent witness satisfies the Lean-emitted transition.
#[path = "support/permutation.rs"]
mod permutation;

use dsig_slab::word_ops::WordCircuitBundle;

const PROGRAM: &[u8] = include_bytes!("../descriptors/transition_permutation.wprg");

// Recover the input using only the output registers, reversing the
// state update independently of the witness tape.
fn inverse(mut state: [u64; 4]) -> [u64; 4] {
    for _ in 0..128 {
        let [b, c, d, y] = state;
        state = [y ^ d.rotate_left(23) ^ (b & c.rotate_left(47)), b, c, d];
    }
    state
}

#[test]
fn permutation_trace_and_endpoints() {
    let circuit = WordCircuitBundle::from_lean_wprg_bytes(PROGRAM).unwrap();
    assert_eq!(
        (
            circuit.input_words,
            circuit.output_offset,
            circuit.output_words
        ),
        (4, 128, 4)
    );
    assert!(circuit.mul_rows.is_empty());
    let sys = circuit.and_system;
    assert_eq!((sys.word_count, sys.num_rows()), (132, 128));
    let mut state = [1, 17, 23, 41];
    for _ in 0..16 {
        let mut trace = permutation::witness(state);
        assert!(sys.eval_check(&trace[..132]));
        let output = trace[128..132].try_into().unwrap();
        assert_eq!(inverse(output), state);
        for i in 4..132 {
            let bit = 1 << (i % 64);
            trace[i] ^= bit;
            assert!(!sys.eval_check(&trace[..132]), "changed word {i}");
            trace[i] ^= bit;
        }
        state = output;
    }
}

/// Two recursive blocks of 16 permutation lanes, 256 words per lane.
/// `cargo test --locked -j4 -p dsig-sheetpan --test permutation -- wide_permutation_ivc --nocapture`
/// with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`: 11 to 15 s wall, 1.71 GiB peak RSS
/// (this Mac, 2026-12-17; each block proves in 5 to 6 s, verifies in 18 ms, 527 KB).
#[test]
fn wide_permutation_ivc() {
    use dsig_sheetpan::transition::Transition;
    use std::time::Instant;

    const LANES: usize = 16;
    let initial = [1, 17, 23, 41];
    let app = Transition::from_lean_wprg(PROGRAM, LANES).unwrap();
    assert_eq!(app.lane_words(), 256);
    assert!(Transition::from_lean_wprg(PROGRAM, LANES + 1).is_err());
    let mut state = initial;
    let mut prior = None;
    for block in 0..2 {
        let mut traces = Vec::with_capacity(LANES);
        for _ in 0..LANES {
            let trace = permutation::witness(state);
            let next = trace[128..132].try_into().unwrap();
            assert_eq!(inverse(next), state);
            traces.push(trace);
            state = next;
        }
        let start = Instant::now();
        let bytes = app
            .append_wide(initial, prior.as_ref(), &traces, [42 + block as u8; 32])
            .unwrap();
        eprintln!("block {block} proving took {:?}", start.elapsed());
        let count = ((block + 1) * LANES) as u64;
        let start = Instant::now();
        let tip = app.verify(&bytes, initial, count, state).unwrap();
        eprintln!(
            "verified {count} transitions in {:?}, {} bytes",
            start.elapsed(),
            bytes.len()
        );
        assert_eq!(tip.steps(), count);
        assert_eq!(tip.state(), state);
        assert!(
            app.verify(&bytes, initial, count + LANES as u64, state)
                .is_err()
        );
        let mut wrong = state;
        wrong[2] ^= 1;
        assert!(app.verify(&bytes, initial, count, wrong).is_err());
        prior = Some(tip);
    }
}
