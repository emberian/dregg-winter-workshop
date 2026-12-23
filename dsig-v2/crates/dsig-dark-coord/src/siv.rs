// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic authenticated encryption under a one-time key: a `TurboSHAKE256` tag of the plaintext,
//! which also selects the keystream. The tag commits to the key and the associated digest.
use dsig_field::keccak::TurboShake256;

const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// The domain labels of one use.
pub(crate) struct Siv {
    pub tag: &'static [u8],
    pub stream: &'static [u8],
}

impl Siv {
    pub fn tag(&self, key: &[u8; 32], aad: &[u8; 32], plaintext: &[u8]) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(self.tag);
        h.absorb(key);
        h.absorb(aad);
        h.absorb_u64(plaintext.len() as u64);
        h.absorb(plaintext);
        h.digest32()
    }

    /// `data` under the keystream that `tag` selects: encryption and decryption both.
    pub fn xor(&self, key: &[u8; 32], aad: &[u8; 32], tag: &[u8; 32], data: &[u8]) -> Vec<u8> {
        let mut xof = TurboShake256::new(TURBOSHAKE_DOMAIN);
        xof.absorb(self.stream);
        xof.absorb(key);
        xof.absorb(aad);
        xof.absorb(tag);
        let mut out = vec![0u8; data.len()];
        xof.squeeze(&mut out);
        for (o, b) in out.iter_mut().zip(data) {
            *o ^= b;
        }
        out
    }
}
