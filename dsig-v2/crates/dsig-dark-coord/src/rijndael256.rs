// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rijndael with a 256-bit block and a 256-bit key, the ideal cipher of `AESOP`'s base OT (ePrint
//! 2026/3223, section 7.1). AES's round functions apply to each half of the state once its bytes are
//! moved to where AES's `ShiftRows` finds them; Rijndael's shifts at this width are 0, 1, 3 and 4.
use aes::Block;
use aes::hazmat::{cipher_round, equiv_inv_cipher_round, inv_mix_columns, mix_columns};

const ROUNDS: usize = 14;
/// Columns by which `ShiftRows` moves each row.
const SHIFTS: [usize; 4] = [0, 1, 3, 4];

type State = [u8; 32];

fn halves(state: &State, half: impl Fn(&mut Block)) -> State {
    let mut out = *state;
    for lane in out.chunks_exact_mut(16) {
        half(Block::from_mut_slice(lane));
    }
    out
}

fn xor(a: &State, b: &State) -> State {
    core::array::from_fn(|i| a[i] ^ b[i])
}

/// `MixColumns` of `ShiftRows` of `SubBytes`.
fn round(state: &State) -> State {
    let mut moved = [0; 32];
    for (at, byte) in moved.iter_mut().enumerate() {
        let (lane, column, row) = (at / 16, at / 4 % 4, at % 4);
        // AES moves this byte to column `column - row` of its half.
        let to = 4 * lane + (column + 4 - row) % 4;
        *byte = state[4 * ((to + SHIFTS[row]) % 8) + row];
    }
    halves(&moved, |b| cipher_round(b, &Block::default()))
}

/// The inverse of `ShiftRows` of `SubBytes`.
fn inverse_substitution(state: &State) -> State {
    let mut moved = [0; 32];
    for (at, byte) in moved.iter_mut().enumerate() {
        let (lane, column, row) = (at / 16, at / 4 % 4, at % 4);
        let to = 4 * lane + (column + row) % 4;
        *byte = state[4 * ((to + 8 - SHIFTS[row]) % 8) + row];
    }
    halves(&moved, |b| {
        equiv_inv_cipher_round(b, &Block::default());
        mix_columns(b);
    })
}

fn sub_word(word: [u8; 4]) -> [u8; 4] {
    // Four equal columns are fixed by `ShiftRows`.
    let mut block = Block::from([word; 4].as_flattened().try_into().map(|b: [u8; 16]| b).expect("16 bytes"));
    cipher_round(&mut block, &Block::default());
    inv_mix_columns(&mut block);
    [block[0], block[1], block[2], block[3]]
}

fn round_keys(key: &State) -> [State; ROUNDS + 1] {
    let mut words = [[0u8; 4]; 8 * (ROUNDS + 1)];
    for (word, bytes) in words.iter_mut().zip(key.chunks_exact(4)) {
        word.copy_from_slice(bytes);
    }
    let mut constant = 1u8;
    for i in 8..words.len() {
        let mut t = words[i - 1];
        if i % 8 == 0 {
            t.rotate_left(1);
            t = sub_word(t);
            t[0] ^= constant;
            constant = (constant << 1) ^ (constant >> 7) * 0x1b;
        } else if i % 8 == 4 {
            t = sub_word(t);
        }
        words[i] = core::array::from_fn(|k| words[i - 8][k] ^ t[k]);
    }
    core::array::from_fn(|r| words[8 * r..8 * (r + 1)].as_flattened().try_into().expect("32 bytes"))
}

pub(crate) fn encrypt(key: &State, block: &State) -> State {
    let keys = round_keys(key);
    let mut state = xor(block, &keys[0]);
    for key in &keys[1..ROUNDS] {
        state = xor(&round(&state), key);
    }
    xor(&halves(&round(&state), inv_mix_columns), &keys[ROUNDS])
}

pub(crate) fn decrypt(key: &State, block: &State) -> State {
    let keys = round_keys(key);
    let mut state = inverse_substitution(&xor(block, &keys[ROUNDS]));
    for key in keys[1..ROUNDS].iter().rev() {
        state = inverse_substitution(&halves(&xor(&state, key), inv_mix_columns));
    }
    xor(&state, &keys[0])
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Values of a direct transcription of the Rijndael specification, whose 128-bit block case was
    /// checked against FIPS 197.
    #[test]
    fn known_answers_and_inverse() {
        let hex = |s: &str| -> State {
            core::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
        };
        for (key, plain, cipher) in [
            (
                "2b7e151628aed2a6abf7158809cf4f3c762e7160f38b4da56a784d9045190cfe",
                "3243f6a8885a308d313198a2e03707344a4093822299f31d0082efa98ec4e6c8",
                "a49406115dfb30a40418aafa4869b7c6a886ff31602a7dd19c889dc64f7e4e7a",
            ),
            (
                "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f",
                "fffefdfcfbfaf9f8f7f6f5f4f3f2f1f0efeeedecebeae9e8e7e6e5e4e3e2e1e0",
                "c12091eabd46e218174f86df7c2aa2055fab9283653e8e2038ec0c4ba47428f2",
            ),
        ] {
            let (key, plain) = (hex(key), hex(plain));
            assert_eq!(encrypt(&key, &plain), hex(cipher));
            assert_eq!(decrypt(&key, &hex(cipher)), plain);
        }
    }
}
