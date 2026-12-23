// SPDX-License-Identifier: AGPL-3.0-or-later
//! The trace of one-block `TurboSHAKE256` calls in a word circuit: what Lean's
//! `SlabKeccak.absorbRow` and `emitTurboShake12OneBlock` constrain (`SlabDsl.turboShake1Block32`).

use dsig_field::keccak::{RC12, State, round};

/// The calls' domain byte.
const DOMAIN: u8 = 0x1F;

/// Words of one call: the padded block, then the state after each of the twelve rounds.
pub const SLOT_WORDS: usize = 13 * 25;
/// Where a slot's output state starts.
pub const SLOT_OUT: usize = 12 * 25;
/// The longest message of one block, in bytes.
pub const MAX_MESSAGE: usize = 135;

/// The padded block of `tag` followed by the little-endian `words`.
fn padded(tag: &[u8], words: &[u64]) -> State {
    let len = tag.len() + 8 * words.len();
    assert!(len <= MAX_MESSAGE, "a message of {len} bytes is more than one block");
    let mut state = [0u64; 25];
    let bytes = tag.iter().copied().chain(words.iter().flat_map(|w| w.to_le_bytes()));
    for (i, b) in bytes.chain([DOMAIN]).enumerate() {
        state[i / 8] ^= u64::from(b) << (8 * (i % 8));
    }
    state[MAX_MESSAGE / 8] ^= 0x80 << (8 * (MAX_MESSAGE % 8));
    state
}

/// Write the states of `TurboSHAKE256(tag || words)` to `slot`; the first 32 output bytes, as words.
pub fn fill(slot: &mut [u64], tag: &[u8], words: &[u64]) -> [u64; 4] {
    assert_eq!(slot.len(), SLOT_WORDS);
    let mut state = padded(tag, words);
    slot[..25].copy_from_slice(&state);
    for (rc, out) in RC12.iter().zip(slot[25..].chunks_exact_mut(25)) {
        round(&mut state, *rc);
        out.copy_from_slice(&state);
    }
    core::array::from_fn(|k| state[k])
}

/// The first 32 bytes of `TurboSHAKE256(tag || words)`, as words.
pub fn hash(tag: &[u8], words: &[u64]) -> [u64; 4] {
    let mut state = padded(tag, words);
    RC12.iter().for_each(|rc| round(&mut state, *rc));
    core::array::from_fn(|k| state[k])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_block_is_the_sponges() {
        for (tag, n) in [(&b""[..], 0usize), (b"abc", 3), (b"seven..", 16), (b"x", 12)] {
            let words: Vec<u64> = (0..n as u64).map(|i| i.wrapping_mul(0x9e37_79b9_7f4a_7c15)).collect();
            let bytes: Vec<u8> = tag.iter().copied().chain(words.iter().flat_map(|w| w.to_le_bytes())).collect();
            let mut want = [0u8; 32];
            dsig_field::keccak::turboshake256(&bytes, DOMAIN, &mut want);
            let mut slot = [0u64; SLOT_WORDS];
            let got = fill(&mut slot, tag, &words);
            assert_eq!(got.map(u64::to_le_bytes).concat(), want);
            assert_eq!((hash(tag, &words), &slot[SLOT_OUT..SLOT_OUT + 4]), (got, &got[..]));
        }
    }
}
