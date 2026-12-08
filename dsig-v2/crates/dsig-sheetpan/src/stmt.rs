//! Public IVC statement (`StepStmt`) of the flat recursive proof and the dimensions of its
//! receipt segment (`S_BATCH`): `B = 64` receipts per step, each one 64-word block of the
//! Lean-emitted 400-bit `Digest50` slot circuit ([`crate::receipt_step`]).
//!
//! `genesis_state` and `current_state` are roots of a receipt chain
//! ([`crate::receipt_step::ReceiptChainState::root_bytes`]).

use dsig_field::keccak::Digest;

/// Log2 of the number of receipts folded by one flat step (`B = 64`).
pub const BATCH_LANE_VARS: usize = 6;
/// Number of receipts folded by one flat step (`B = 2^6 = 64`).
pub const BATCH_LANES: usize = 1 << BATCH_LANE_VARS;

/// Canonical serialized byte length of [`StepStmt`]: `50 + 32 + 32 + 8 + 8 = 130` bytes.
pub const STEP_STMT_BYTES: usize = 130;
/// Number of 64-bit words packing [`StepStmt`]: `7` (`step_vk_digest`) + `4` (`genesis_state`)
/// + `4` (`current_state`) + `1` (`height`) + `1` (`total_txs`) = `17` words.
pub const STEP_STMT_WORDS: usize = 17;

/// Number of 64-bit witness words of one receipt block of `S_BATCH` (`2^6 = 64`).
pub const BATCH_LANE_WORD_VARS: usize = 6;
pub const BATCH_LANE_WORDS: usize = 1 << BATCH_LANE_WORD_VARS;

/// Public IVC statement committed and proved by each flat recursive step.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepStmt {
    /// Canonical 50-byte `TurboSHAKE256` digest pinning the fixed step verification key.
    pub step_vk_digest: Digest,
    /// Root of the receipt chain at genesis.
    pub genesis_state: [u8; 32],
    /// Root of the receipt chain after `(height + 1) * BATCH_LANES` receipts.
    pub current_state: [u8; 32],
    /// Zero-indexed block height (`0` at genesis, `parent.height + 1` for recursive steps).
    pub height: u64,
    /// Cumulative receipt count (`(height + 1) * BATCH_LANES`).
    pub total_txs: u64,
}

impl StepStmt {
    /// Canonical 130-byte encoding absorbed as the `dsig-slab` statement.
    pub fn to_bytes(&self) -> [u8; STEP_STMT_BYTES] {
        let mut out = [0u8; STEP_STMT_BYTES];
        out[0..50].copy_from_slice(&self.step_vk_digest);
        out[50..82].copy_from_slice(&self.genesis_state);
        out[82..114].copy_from_slice(&self.current_state);
        out[114..122].copy_from_slice(&self.height.to_le_bytes());
        out[122..130].copy_from_slice(&self.total_txs.to_le_bytes());
        out
    }

    /// Decode a canonical 130-byte [`StepStmt`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != STEP_STMT_BYTES {
            return None;
        }
        Some(Self {
            step_vk_digest: bytes[0..50].try_into().ok()?,
            genesis_state: bytes[50..82].try_into().ok()?,
            current_state: bytes[82..114].try_into().ok()?,
            height: u64::from_le_bytes(bytes[114..122].try_into().ok()?),
            total_txs: u64::from_le_bytes(bytes[122..130].try_into().ok()?),
        })
    }

    /// Pack into 17 little-endian `u64` words (`digest` in words `0..7` with top 48 bits of word `6` zero).
    pub fn to_words(&self) -> [u64; STEP_STMT_WORDS] {
        let mut w = [0u64; STEP_STMT_WORDS];
        let d = digest_to_words(&self.step_vk_digest);
        w[0..7].copy_from_slice(&d);
        let g = state_to_words(&self.genesis_state);
        w[7..11].copy_from_slice(&g);
        let c = state_to_words(&self.current_state);
        w[11..15].copy_from_slice(&c);
        w[15] = self.height;
        w[16] = self.total_txs;
        w
    }

    /// Unpack from 17 little-endian `u64` words (rejects nonzero high 48 bits in word `6`).
    pub fn from_words(w: &[u64; STEP_STMT_WORDS]) -> Option<Self> {
        if (w[6] >> 16) != 0 {
            return None;
        }
        Some(Self {
            step_vk_digest: words_to_digest(&w[0..7].try_into().ok()?),
            genesis_state: words_to_state(&w[7..11].try_into().ok()?),
            current_state: words_to_state(&w[11..15].try_into().ok()?),
            height: w[15],
            total_txs: w[16],
        })
    }
}

/// Pack a 50-byte digest into 7 little-endian `u64` words (word `6` uses only its low 16 bits).
#[inline]
pub fn digest_to_words(d: &Digest) -> [u64; 7] {
    let mut w = [0u64; 7];
    for i in 0..6 {
        w[i] = u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap());
    }
    w[6] = u16::from_le_bytes([d[48], d[49]]) as u64;
    w
}

/// Unpack 7 little-endian `u64` words into a 50-byte digest.
#[inline]
pub fn words_to_digest(w: &[u64; 7]) -> Digest {
    let mut d = [0u8; 50];
    for i in 0..6 {
        d[8 * i..8 * i + 8].copy_from_slice(&w[i].to_le_bytes());
    }
    let tail = (w[6] as u16).to_le_bytes();
    d[48] = tail[0];
    d[49] = tail[1];
    d
}

/// Pack a 32-byte state into 4 little-endian `u64` words.
#[inline]
pub fn state_to_words(s: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|i| u64::from_le_bytes(s[8 * i..8 * i + 8].try_into().unwrap()))
}

/// Unpack 4 little-endian `u64` words into a 32-byte state.
#[inline]
pub fn words_to_state(w: &[u64; 4]) -> [u8; 32] {
    let mut s = [0u8; 32];
    for i in 0..4 {
        s[8 * i..8 * i + 8].copy_from_slice(&w[i].to_le_bytes());
    }
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn step_stmt_round_trips_bytes_and_words() {
        let stmt = StepStmt {
            step_vk_digest: [0xAB; 50],
            genesis_state: [0x42; 32],
            current_state: core::array::from_fn(|i| i as u8),
            height: 7,
            total_txs: 8 * BATCH_LANES as u64,
        };
        assert_eq!(StepStmt::from_bytes(&stmt.to_bytes()), Some(stmt.clone()));
        assert_eq!(StepStmt::from_words(&stmt.to_words()), Some(stmt));
    }
}
