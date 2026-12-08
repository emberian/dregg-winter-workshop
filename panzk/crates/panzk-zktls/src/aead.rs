//! Reference RFC 8439 `ChaCha20-Poly1305`, used to build records and to check a witness before
//! it is proven. The proof itself runs on the Lean-emitted word gadgets of the crate root.

use dsig_slab::intmul::poly1305_steps;

const CHACHA20_CONSTANTS: [u32; 4] = [0x6170_7865, 0x3320_646e, 0x7962_2d32, 0x6b20_6574];

fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]);
    s[d] = (s[d] ^ s[a]).rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]);
    s[b] = (s[b] ^ s[c]).rotate_left(7);
}

/// The RFC 8439 §2.3 ChaCha20 block function: 64 keystream bytes for `(key, counter, nonce)`.
pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let word = |b: &[u8], i: usize| u32::from_le_bytes(b[4 * i..4 * i + 4].try_into().unwrap());
    let mut init = [0u32; 16];
    init[..4].copy_from_slice(&CHACHA20_CONSTANTS);
    for i in 0..8 {
        init[4 + i] = word(key, i);
    }
    init[12] = counter;
    for i in 0..3 {
        init[13 + i] = word(nonce, i);
    }
    let mut s = init;
    for _ in 0..10 {
        quarter_round(&mut s, 0, 4, 8, 12);
        quarter_round(&mut s, 1, 5, 9, 13);
        quarter_round(&mut s, 2, 6, 10, 14);
        quarter_round(&mut s, 3, 7, 11, 15);
        quarter_round(&mut s, 0, 5, 10, 15);
        quarter_round(&mut s, 1, 6, 11, 12);
        quarter_round(&mut s, 2, 7, 8, 13);
        quarter_round(&mut s, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[4 * i..4 * i + 4].copy_from_slice(&s[i].wrapping_add(init[i]).to_le_bytes());
    }
    out
}

/// XOR `data` with the ChaCha20 keystream starting at block `initial_counter` (RFC 8439 §2.4).
pub fn chacha20_xor(key: &[u8; 32], initial_counter: u32, nonce: &[u8; 12], data: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(data.len());
    for (idx, chunk) in data.chunks(64).enumerate() {
        let ks = chacha20_block(key, initial_counter.wrapping_add(idx as u32), nonce);
        out.extend(chunk.iter().zip(&ks).map(|(&p, &k)| p ^ k));
    }
    out
}

/// Whether bit `j` (`0 <= j < 128`) of the raw Poly1305 `r` survives RFC 8439 §2.5 clamping
/// (`r & 0x0ffffffc_0ffffffc_0ffffffc_0fffffff`).
pub const fn is_poly1305_r_bit_kept(j: usize) -> bool {
    let byte = j / 8;
    let bit = j % 8;
    if matches!(byte, 3 | 7 | 11 | 15) && bit >= 4 {
        return false;
    }
    if matches!(byte, 4 | 8 | 12) && bit < 2 {
        return false;
    }
    true
}

/// The RFC 8439 §2.8.1 Poly1305 input `pad16(aad) || pad16(ciphertext) || len(aad) || len(ciphertext)`,
/// always a non-empty multiple of 16 bytes, and the byte offset at which `ciphertext` starts.
pub fn aead_poly1305_data(aad: &[u8], ciphertext: &[u8]) -> (Vec<u8>, usize) {
    let mut out = Vec::with_capacity(aad.len() + ciphertext.len() + 48);
    out.extend_from_slice(aad);
    out.resize(out.len().next_multiple_of(16), 0);
    let ct_offset = out.len();
    out.extend_from_slice(ciphertext);
    out.resize(out.len().next_multiple_of(16), 0);
    out.extend_from_slice(&(aad.len() as u64).to_le_bytes());
    out.extend_from_slice(&(ciphertext.len() as u64).to_le_bytes());
    (out, ct_offset)
}

/// RFC 8439 §2.8 `ChaCha20-Poly1305` encryption: `(ciphertext, tag)`.
pub fn chacha20_poly1305_encrypt(
    key: &[u8; 32],
    nonce: &[u8; 12],
    aad: &[u8],
    plaintext: &[u8],
) -> (Vec<u8>, [u8; 16]) {
    let otk: [u8; 32] = chacha20_block(key, 0, nonce)[..32].try_into().unwrap();
    let ciphertext = chacha20_xor(key, 1, nonce, plaintext);
    let (mac_data, _) = aead_poly1305_data(aad, &ciphertext);
    let (_, _, tag) = poly1305_steps(&otk, &mac_data);
    (ciphertext, tag)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rfc8439_section_2_8_2_aead_vector() {
        let key: [u8; 32] = core::array::from_fn(|i| 0x80 + i as u8);
        let nonce = [0x07, 0, 0, 0, 0x40, 0x41, 0x42, 0x43, 0x44, 0x45, 0x46, 0x47];
        let aad = [0x50, 0x51, 0x52, 0x53, 0xc0, 0xc1, 0xc2, 0xc3, 0xc4, 0xc5, 0xc6, 0xc7];
        let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
        let (ct, tag) = chacha20_poly1305_encrypt(&key, &nonce, &aad, pt);
        assert_eq!(
            ct[..16],
            [0xd3, 0x1a, 0x8d, 0x34, 0x64, 0x8e, 0x60, 0xdb, 0x7b, 0x86, 0xaf, 0xbc, 0x53, 0xef, 0x7e, 0xc2]
        );
        assert_eq!(
            tag,
            [0x1a, 0xe1, 0x0b, 0x59, 0x4f, 0x09, 0xe2, 0x6a, 0x7e, 0x90, 0x2e, 0xcb, 0xd0, 0x60, 0x06, 0x91]
        );
        assert_eq!(chacha20_xor(&key, 1, &nonce, &ct), pt);
    }
}
