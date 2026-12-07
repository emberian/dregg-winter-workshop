//! Public IVC statement (`StepStmt`) of the flat recursive proof and the **synthetic mixer** it
//! folds (`S_BATCH`, `B = 64` lanes of `SimdWordAndCo`).
//!
//! The mixer is a stand-in workload for the recursion: [`synthetic_mixer_step`] is a fixed
//! AND/rotate/XOR function chosen for cheap in-circuit verification. Its "state" and "payloads"
//! are opaque 256-bit values. It is not a receipt, an object transition or a spine step, and a
//! proof over it says only that the mixer was iterated. Real receipt batches are
//! [`crate::receipt_step`].

use dsig_field::keccak::Digest;
use dsig_slab::word_ops::{BitAndEntry, ShiftOp, WordLin, WordSystem};

/// Log2 of the number of chained mixer iterations proved in one flat step (`B = 64`).
pub const BATCH_LANE_VARS: usize = 6;
/// Number of chained mixer iterations proved in one flat step (`B = 2^6 = 64`).
pub const BATCH_LANES: usize = 1 << BATCH_LANE_VARS;

/// Canonical serialized byte length of [`StepStmt`]: `50 + 32 + 32 + 8 + 8 = 130` bytes.
pub const STEP_STMT_BYTES: usize = 130;
/// Number of 64-bit words packing [`StepStmt`]: `7` (`step_vk_digest`) + `4` (`genesis_state`)
/// + `4` (`current_state`) + `1` (`height`) + `1` (`total_txs`) = `17` words.
pub const STEP_STMT_WORDS: usize = 17;

/// Number of 64-bit witness words per lane of the `S_BATCH` transition [`WordSystem`] (`2^4 = 16`).
pub const BATCH_LANE_WORD_VARS: usize = 4;
pub const BATCH_LANE_WORDS: usize = 1 << BATCH_LANE_WORD_VARS;

/// One opaque 256-bit payload mixed into the synthetic state. It carries no meaning.
pub type SyntheticMixerTx = [u64; 4];

/// Public IVC statement committed and proved by each flat recursive step over the synthetic mixer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StepStmt {
    /// Canonical 50-byte `TurboSHAKE256` digest pinning the fixed step verification key.
    pub step_vk_digest: Digest,
    /// Initial 256-bit mixer state at height `0`.
    pub genesis_state: [u8; 32],
    /// Mixer state after `(height + 1) * BATCH_LANES` iterations.
    pub current_state: [u8; 32],
    /// Zero-indexed block height (`0` at genesis, `parent.height + 1` for recursive steps).
    pub height: u64,
    /// Cumulative mixer iteration count (`(height + 1) * BATCH_LANES`).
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

const RC0: u64 = 0x9E37_79B9_7F4A_7C15;
const RC1: u64 = 0xBF58_476D_1CE4_E5B9;
const RC2: u64 = 0x94D0_49BB_1331_11EB;
const RC3: u64 = 0xD6E8_FEB8_6659_FD93;

/// The synthetic mixer: a two-round nonlinear bitwise-AND + rotate map `post = F(pre, tx)` over 256-bit state
/// using 5 byte-aligned rotations (`8, 16, 24, 32, 48`) plus 2 odd rotations (`7, 19`) for compact
/// recursive `shift_bilinear` verification with full cross-byte diffusion in both rounds.
pub fn synthetic_mixer_step(pre: &[u64; 4], tx: &SyntheticMixerTx) -> [u64; 4] {
    let x: [u64; 4] = core::array::from_fn(|i| pre[i] ^ tx[i]);
    let m0 = (x[0] & x[1].rotate_right(8)) ^ x[2].rotate_right(24) ^ RC0;
    let m1 = (x[1] & x[2].rotate_right(16)) ^ x[3].rotate_right(32) ^ RC1;
    let m2 = (x[2] & x[3].rotate_right(24)) ^ x[0].rotate_right(48) ^ RC2;
    let m3 = (x[3] & x[0].rotate_right(7)) ^ x[1].rotate_right(19) ^ RC3;

    let p0 = (m0 & (!m1).rotate_right(7)) ^ m2 ^ m3.rotate_right(16) ^ pre[3];
    let p1 = (m1 & (!m2).rotate_right(8)) ^ m3 ^ m0.rotate_right(24) ^ pre[0];
    let p2 = (m2 & (!m3).rotate_right(19)) ^ m0 ^ m1.rotate_right(32) ^ pre[1];
    let p3 = (m3 & (!m0).rotate_right(16)) ^ m1 ^ m2.rotate_right(48) ^ pre[2];
    [p0, p1, p2, p3]
}

/// Apply `BATCH_LANES` chained [`synthetic_mixer_step`]s from `prev_state`, returning `(final_state, lane_witnesses)`.
pub fn execute_synthetic_mixer_batch(prev_state: &[u8; 32], txs: &[SyntheticMixerTx; BATCH_LANES]) -> ([u8; 32], Vec<[u64; BATCH_LANE_WORDS]>) {
    let mut cur = state_to_words(prev_state);
    let mut lanes = Vec::with_capacity(BATCH_LANES);
    for tx in txs {
        let x: [u64; 4] = core::array::from_fn(|i| cur[i] ^ tx[i]);
        let m0 = (x[0] & x[1].rotate_right(8)) ^ x[2].rotate_right(24) ^ RC0;
        let m1 = (x[1] & x[2].rotate_right(16)) ^ x[3].rotate_right(32) ^ RC1;
        let m2 = (x[2] & x[3].rotate_right(24)) ^ x[0].rotate_right(48) ^ RC2;
        let m3 = (x[3] & x[0].rotate_right(7)) ^ x[1].rotate_right(19) ^ RC3;

        let p0 = (m0 & (!m1).rotate_right(7)) ^ m2 ^ m3.rotate_right(16) ^ cur[3];
        let p1 = (m1 & (!m2).rotate_right(8)) ^ m3 ^ m0.rotate_right(24) ^ cur[0];
        let p2 = (m2 & (!m3).rotate_right(19)) ^ m0 ^ m1.rotate_right(32) ^ cur[1];
        let p3 = (m3 & (!m0).rotate_right(16)) ^ m1 ^ m2.rotate_right(48) ^ cur[2];

        let mut w = [0u64; BATCH_LANE_WORDS];
        w[0..4].copy_from_slice(&cur);
        w[4..8].copy_from_slice(tx);
        w[8..12].copy_from_slice(&[m0, m1, m2, m3]);
        w[12..16].copy_from_slice(&[p0, p1, p2, p3]);
        lanes.push(w);
        cur = [p0, p1, p2, p3];
    }
    (words_to_state(&cur), lanes)
}

/// Build the 16-word, 8-row [`WordSystem`] enforcing [`synthetic_mixer_step`] in each lane of `S_BATCH`.
///
/// Word layout per lane:
/// - `0..4`: `pre[0..4]`
/// - `4..8`: `tx[0..4]`
/// - `8..12`: intermediate `m[0..4]`
/// - `12..16`: `post[0..4]`
pub fn build_synthetic_mixer_word_system() -> WordSystem {
    let x_rot = |i: usize, r: u8| -> WordLin {
        let op = if r == 0 { ShiftOp::Id } else { ShiftOp::Rotr64(r) };
        WordLin::shifted(i, op).xor_with(&WordLin::shifted(4 + i, op))
    };

    let mut entries = Vec::with_capacity(8);
    let r1 = [(0, 1, 2, 8u8, 24u8, RC0), (1, 2, 3, 16, 32, RC1), (2, 3, 0, 24, 48, RC2), (3, 0, 1, 7, 19, RC3)];
    for (idx, &(i0, i1, i2, rot1, rot2, rc)) in r1.iter().enumerate() {
        entries.push(BitAndEntry {
            a: x_rot(i0, 0),
            b: x_rot(i1, rot1),
            c: WordLin::word(8 + idx).xor_with(&x_rot(i2, rot2)).xor_with(&WordLin::from_const(rc)),
        });
    }

    let r2 = [
        (0, 1, 2, 3, 3, 7u8, 16u8),
        (1, 2, 3, 0, 0, 8, 24),
        (2, 3, 0, 1, 1, 19, 32),
        (3, 0, 1, 2, 2, 16, 48),
    ];
    for (idx, &(m_a, m_b, m_c, m_d, pre_k, rot_b, rot_d)) in r2.iter().enumerate() {
        entries.push(BitAndEntry {
            a: WordLin::word(8 + m_a),
            b: WordLin::shifted(8 + m_b, ShiftOp::Rotr64(rot_b)).xor_with(&WordLin::from_const(u64::MAX)),
            c: WordLin::word(12 + idx)
                .xor_with(&WordLin::word(8 + m_c))
                .xor_with(&WordLin::shifted(8 + m_d, ShiftOp::Rotr64(rot_d)))
                .xor_with(&WordLin::word(pre_k)),
        });
    }

    WordSystem::from_entries(BATCH_LANE_WORDS, entries)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mixer_word_system_matches_synthetic_mixer_step() {
        let sys = build_synthetic_mixer_word_system();
        assert_eq!(sys.word_count, BATCH_LANE_WORDS);
        assert_eq!(sys.num_rows(), 8);
        assert_eq!(sys.transparent_word_vars(), BATCH_LANE_WORD_VARS);
        assert_eq!(sys.transparent_row_vars(), 3);

        let genesis = [0x42u8; 32];
        let txs: [SyntheticMixerTx; BATCH_LANES] = core::array::from_fn(|l| {
            let k = l as u64 + 1;
            [k, k.wrapping_mul(3), k.wrapping_mul(7), k.wrapping_mul(11)]
        });
        let (final_st, lanes) = execute_synthetic_mixer_batch(&genesis, &txs);
        let mut cur = state_to_words(&genesis);
        for (l, w) in lanes.iter().enumerate() {
            assert_eq!(&w[0..4], &cur);
            cur = synthetic_mixer_step(&cur, &txs[l]);
            assert_eq!(&w[12..16], &cur);
            assert!(sys.eval_check(w), "lane {l}");
        }
        assert_eq!(words_to_state(&cur), final_st);

        // Tampering any output bit must fail WordSystem check.
        let mut bad = lanes[0];
        bad[12] ^= 1;
        assert!(!sys.eval_check(&bad));

        // StepStmt round-trips bytes and words.
        let stmt = StepStmt {
            step_vk_digest: [0xAB; 50],
            genesis_state: genesis,
            current_state: final_st,
            height: 7,
            total_txs: 8 * BATCH_LANES as u64,
        };
        assert_eq!(StepStmt::from_bytes(&stmt.to_bytes()), Some(stmt.clone()));
        assert_eq!(StepStmt::from_words(&stmt.to_words()), Some(stmt));
    }
}
