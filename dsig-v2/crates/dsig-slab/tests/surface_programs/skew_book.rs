// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Surface tick walk through the whole-book prover and receiver. The key
//! and witnesses are the ones `skew_tick` reads. Here the receiver is given
//! the book, the call and a capacity per region: no lane order, no clocks.

use dsig_binfield::wire::Reader;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::skew_mosaic::{
    Memory, SkewMode, SkewMosaicBook, SkewShape, Statement, prove_skew_mosaic_book, verify_skew_mosaic_book,
};

fn call(entry: [u64; 7], exit: [u64; 7]) -> Statement {
    Statement {
        entry: entry.to_vec(),
        exit: exit.to_vec(),
        initial: Memory::new(),
        final_memory: Memory::new(),
        tape: vec![],
    }
}

#[test]
fn surface_tick_walk_proves_with_a_private_schedule() {
    let mut r = Reader::new(include_bytes!("../../descriptors/tick.skw"));
    let n = r.count().unwrap();
    let book = SkewMosaicBook::from_bytes(r.part(n).unwrap()).unwrap();
    let plain = SkewMode::Transparent(BinTarget::Qrom128);
    let hiding = SkewMode::Hiding(BinZkProfile::Everyday80);
    // One public cover for every walk of up to 256 ticks.
    let cover = SkewShape { lanes: vec![1, 256, 1] };
    let mut hidden = vec![];
    for k in [3u64, 250, 0] {
        let n = r.count().unwrap();
        let witness = r.part(n).unwrap();
        let entry = [0, 0, 0, 1, 2, k, 1000];
        let exit = [2, k + 2, 0, 1, 2, 0, 1000 + 7 * k];
        let s = call(entry, exit);
        let exact = book.exact_shape(&s, witness).unwrap();
        let body = if k == 0 { 0 } else { (k as usize).next_power_of_two() };
        assert_eq!(exact.lanes, [1, body, 1]);
        for (shape, mode) in [(&exact, plain), (&cover, hiding)] {
            let mut rng = XofRng::from_seed([k as u8 + 1; 32]);
            let proof = prove_skew_mosaic_book(&book, &s, witness, shape, mode, &mut rng).unwrap();
            verify_skew_mosaic_book(&book, &s, shape, mode, &proof).unwrap();
            // One unit of balance, one tick more at entry, one step more.
            let mut other = exit;
            other[6] ^= 1;
            assert!(verify_skew_mosaic_book(&book, &call(entry, other), shape, mode, &proof).is_err());
            let mut other = entry;
            other[5] += 1;
            assert!(verify_skew_mosaic_book(&book, &call(other, exit), shape, mode, &proof).is_err());
            let mut other = exit;
            other[1] += 1;
            assert!(verify_skew_mosaic_book(&book, &call(entry, other), shape, mode, &proof).is_err());
            if matches!(mode, SkewMode::Hiding(_)) {
                hidden.push((call(entry, exit), proof));
            }
        }
    }
    // Under the common cover the three hiding proofs have one layout. Each
    // still verifies only for its own call.
    for (i, (_, proof)) in hidden.iter().enumerate() {
        for (j, (s, _)) in hidden.iter().enumerate() {
            assert_eq!(verify_skew_mosaic_book(&book, s, &cover, hiding, proof).is_ok(), i == j);
        }
    }

    // The same 250 ticks in three proofs under the same key. A cut ends on a
    // lane that does not continue, and the next proof starts from the tuple
    // the last one ended on, with the clock set back.
    let mut entry = [0, 0, 0, 1, 2, 250, 1000];
    for (steps, pc, remaining, balance) in [(101, 1, 150, 1700), (100, 1, 50, 2400), (51, 2, 0, 2750)] {
        let exit = [pc, steps, 0, 1, 2, remaining, balance];
        let s = call(entry, exit);
        let n = r.count().unwrap();
        let witness = r.part(n).unwrap();
        let shape = book.exact_shape(&s, witness).unwrap();
        let mut rng = XofRng::from_seed([steps as u8; 32]);
        let proof = prove_skew_mosaic_book(&book, &s, witness, &shape, plain, &mut rng).unwrap();
        verify_skew_mosaic_book(&book, &s, &shape, plain, &proof).unwrap();
        let mut other = exit;
        other[5] += 1;
        assert!(verify_skew_mosaic_book(&book, &call(entry, other), &shape, plain, &proof).is_err());
        entry = exit;
        entry[book.clock] = 0;
    }
    r.finish().unwrap();
}
