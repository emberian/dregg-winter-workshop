//! The duplex transcript's cost rule (`notes/wire.md` 2.1), counted by the crate's operation
//! counter: a turn of `W >= 1` absorbed and `D >= 1` drawn words costs
//! `ceil(W / 16) + ceil(D / 17) - 1` permutations. The counter is process-wide, so this is the
//! only test in its binary. `cargo test -p dsig-field --features opcount --test duplex_cost`
#![cfg(feature = "opcount")]

use dsig_field::Duplex;
use dsig_field::opcount::{Op, snapshot};

fn permutations() -> u64 {
    snapshot()[Op::Permutation12 as usize]
}

#[test]
fn a_turn_costs_its_blocks_and_outputs_less_one() {
    let mut d = Duplex::new();
    let mut word = 0x9E37_79B9_7F4A_7C15u64;
    let mut turns = 0;
    // From the start (nothing absorbed) and after every earlier turn's draws, partial or whole.
    for w in 1..=50u64 {
        for dr in 1..=52u64 {
            let before = permutations();
            for _ in 0..w {
                word = word.rotate_left(7) ^ w;
                d.absorb(word);
            }
            for _ in 0..dr {
                d.draw();
            }
            assert_eq!(permutations() - before, w.div_ceil(16) + dr.div_ceil(17) - 1, "W {w}, D {dr}");
            turns += 1;
        }
    }
    assert_eq!(turns, 50 * 52);
    // A round message of up to 3 field elements (15 words) with its 5-word challenge is one call;
    // 20 words with one challenge are two.
    let before = permutations();
    d.absorb_words(&[1; 15]);
    d.draw_ext_words();
    assert_eq!(permutations() - before, 1);
    let before = permutations();
    d.absorb_words(&[2; 20]);
    d.draw_ext_words();
    assert_eq!(permutations() - before, 2);
}
