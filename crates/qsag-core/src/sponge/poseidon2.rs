//! Width-12 Goldilocks `Poseidon2` permutation (`poseidon2_perm12`) and 256-bit sponge
//! (`poseidon2_hash32`), matching `lean/Qsag/Oracle/Poseidon2.lean` bit-for-bit.
//!
//! Includes the fixed internal-round ordering (`sbox7(st[0] + rc)` BEFORE `apply_mi`) and
//! nothing-up-my-sleeve Stafford-13 round constants anchored at `POSEIDON2_CONST_IV = "POS2_GL1"`.

use alloc::vec::Vec;

use crate::field::goldilocks::Goldilocks;

/// The round-constant generator shared with the accelerator kernels: the bijective 64-bit
/// Stafford-13 avalanching step (`poseidon2_rc_bijection`), its domain IV, ASCII
/// `"POS2_GL1"` (`poseidon2ConstIV`), `poseidon2ConstWord` (`(tag, round, lane)` absorbed
/// into the IV), and the round counts ($R_F = 2 \cdot 4$ external, $R_P = 22$ internal).
pub use qsag_accel::poseidon2::{
    POSEIDON2_CONST_IV, POSEIDON2_GL24_CAPACITY, POSEIDON2_GL24_DIGEST_LIMBS,
    POSEIDON2_GL24_HALF_EXTERNAL_ROUNDS, POSEIDON2_GL24_INTERNAL_DIAG,
    POSEIDON2_GL24_INTERNAL_ROUNDS, POSEIDON2_GL24_IV, POSEIDON2_GL24_MERKLE_TAG,
    POSEIDON2_GL24_RATE, POSEIDON2_GL24_RC, POSEIDON2_GL24_SBOX_COUNT, POSEIDON2_GL24_WIDTH,
    POSEIDON2_HALF_EXTERNAL_ROUNDS, POSEIDON2_INTERNAL_ROUNDS, Poseidon2Gl24Sponge, gl_shl_small,
    poseidon2_const_word, poseidon2_gl24_grain_constants, poseidon2_rc_bijection,
};

/// `poseidon2ConstAt`: round constant reduced modulo $p$.
#[inline]
pub const fn poseidon2_const_at(tag: u64, round: u64, index: u64) -> Goldilocks {
    Goldilocks::from_u64_reduced(qsag_accel::poseidon2::poseidon2_const_at(tag, round, index))
}

/// Width-12 sponge state: lanes `0..8` are the rate, lanes `8..12` are the 256-bit capacity.
pub type Poseidon2State12 = [Goldilocks; 12];

/// Monomial S-box $x \mapsto x^7 \bmod p$ via 4 modular multiplications (`gcd(7, p - 1) = 1`).
#[inline]
pub const fn poseidon2_sbox7(x: Goldilocks) -> Goldilocks {
    Goldilocks::from_u64_reduced(qsag_accel::poseidon2::poseidon2_sbox7(x.to_canonical_u64()))
}

#[inline]
fn apply_words<const N: usize>(state: &mut [Goldilocks; N], layer: impl FnOnce(&mut [u64; N])) {
    let mut words = state.map(Goldilocks::to_canonical_u64);
    layer(&mut words);
    *state = words.map(Goldilocks::from_u64_reduced);
    qsag_asm::volatile_fill(&mut words, 0);
}

/// External diffusion layer $M_E = M_4 \otimes P_3$.
pub fn poseidon2_apply_me(st: &mut Poseidon2State12) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_apply_me);
}

/// Internal diffusion layer $M_I = \mathbf{1}\mathbf{1}^T + \text{diag}(-64, 1, 2, 4, \dots, 1024)$.
pub fn poseidon2_apply_mi(st: &mut Poseidon2State12) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_apply_mi);
}

/// External round: add 12 round constants, apply $x^7$ to every lane, then apply $M_E$.
pub fn poseidon2_external_round(tag: u64, round: u64, st: &mut Poseidon2State12) {
    for (lane, x) in st.iter_mut().enumerate() {
        *x = poseidon2_sbox7(*x + poseidon2_const_at(tag, round, lane as u64));
    }
    poseidon2_apply_me(st);
}

/// Internal round: add constant to lane `0`, apply $x^7$ to lane `0` only, then apply $M_I$.
pub fn poseidon2_internal_round(round: u64, st: &mut Poseidon2State12) {
    st[0] = poseidon2_sbox7(st[0] + poseidon2_const_at(1, round, 0));
    poseidon2_apply_mi(st);
}

/// Width-12 `Poseidon2` permutation: initial $M_E$, 4 external rounds (`tag = 0`), 22 internal
/// rounds (`tag = 1`), 4 external rounds (`tag = 2`).
pub fn poseidon2_perm12(st: &mut Poseidon2State12) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_perm12);
}

/// Pack arbitrary byte slice into `< 2^56` Goldilocks limbs (`0x01` delimiter + zero pad to 7-byte
/// boundary), matching `Qsag.bytesToLimbs56`, with zero heap reallocation and deterministic wipe
/// of temporary byte buffers (`[P1-09]`).
pub fn bytes_to_limbs56(msg: &[u8]) -> Vec<Goldilocks> {
    let words = qsag_accel::goldilocks::delimited_limbs56(msg);
    let mut out = Vec::with_capacity(words.len() + 9);
    out.extend(words.map(Goldilocks::from_u64_reduced));
    out
}

/// Pack a fixed 32-byte digest into **5 canonical 56-bit Goldilocks limbs** (`5 * 7 = 35 >= 33` bytes)
/// on the stack (`0` heap allocations, `0` modulo-$p$ wraparound collisions `[P1-02]`).
#[inline]
pub fn pack_bytes32_to_limbs56_canonical(digest: &[u8; 32]) -> [Goldilocks; 5] {
    qsag_accel::goldilocks::pack_bytes32_to_limbs56(digest).map(Goldilocks::from_u64_reduced)
}

/// Multi-rate `10*1` sponge padding (`rate = 8`), matching `Qsag.poseidon2Pad`.
pub fn poseidon2_pad(limbs: &mut Vec<Goldilocks>) {
    let z = (8 - (limbs.len() + 1) % 8) % 8;
    limbs.reserve_exact(z + 2);
    if z == 0 {
        limbs.push(Goldilocks::from_u64_reduced((1u64 << 56) + 1));
    } else {
        limbs.push(Goldilocks::ONE);
        limbs.extend(core::iter::repeat_n(Goldilocks::ZERO, z - 1));
        limbs.push(Goldilocks::from_u64_reduced(1u64 << 56));
    }
}

/// Domain-separated initial Width-12 sponge state: zero rate, capacity `(8, 4, 32, "POS2_GL1")`.
pub const POSEIDON2_INIT_STATE: Poseidon2State12 = {
    let mut st = [Goldilocks::ZERO; 12];
    st[8] = Goldilocks::from_u64_reduced(8);
    st[9] = Goldilocks::from_u64_reduced(4);
    st[10] = Goldilocks::from_u64_reduced(32);
    st[11] = Goldilocks::from_u64_reduced(POSEIDON2_CONST_IV);
    st
};

/// 256-bit algebraic Goldilocks `Poseidon2` sponge hash matching `Qsag.poseidon2Hash32`,
/// deterministically wiping intermediate rate limbs and sponge state before returning (`[P1-09]`).
pub fn poseidon2_hash32(msg: &[u8]) -> [u8; 32] {
    let mut sponge = qsag_accel::poseidon2::Poseidon2Sponge::new_with_domain(32);
    sponge.absorb_delimited_bytes(msg);
    let mut words = sponge.finalize_digest4();
    let mut out = [0; 32];
    for (bytes, word) in out.as_chunks_mut::<8>().0.iter_mut().zip(&words) {
        *bytes = word.to_be_bytes();
    }
    qsag_asm::volatile_fill(&mut words, 0);
    out
}

/// Zero-heap streaming `poseidon2_hash32(&encode_multi_frame(fields))` (`0 B` heap, `< 160 B` stack),
/// bit-for-bit identical to [`poseidon2_hash32`] over [`crate::sponge::keccak::encode_multi_frame`].
pub fn poseidon2_hash32_multi_frame(fields: &[&[u8]]) -> [u8; 32] {
    struct DelimitedPacker {
        sponge: qsag_accel::poseidon2::Poseidon2Sponge,
        word: u64,
        len: u8,
    }
    impl DelimitedPacker {
        #[inline]
        fn push_bytes(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.word = (self.word << 8) | (b as u64);
                self.len += 1;
                if self.len == 7 {
                    self.sponge.absorb_limb(self.word);
                    self.word = 0;
                    self.len = 0;
                }
            }
        }
        #[inline]
        fn push_leb128(&mut self, mut n: usize) {
            let mut buf = [0u8; 10];
            let mut count = 0usize;
            loop {
                if n < 128 {
                    buf[count] = n as u8;
                    count += 1;
                    break;
                }
                buf[count] = 0x80 | ((n & 0x7F) as u8);
                count += 1;
                n >>= 7;
            }
            self.push_bytes(&buf[..count]);
        }
        #[inline]
        fn finalize_32(mut self) -> [u8; 32] {
            self.word = (self.word << 8) | 1;
            self.len += 1;
            if self.len < 7 {
                self.word <<= 8 * (7 - self.len);
            }
            self.sponge.absorb_limb(self.word);
            self.word = 0;
            let mut words = self.sponge.finalize_digest4();
            let mut out = [0u8; 32];
            for (bytes, w) in out.as_chunks_mut::<8>().0.iter_mut().zip(&words) {
                *bytes = w.to_be_bytes();
            }
            qsag_asm::volatile_fill(&mut words, 0);
            out
        }
    }

    let mut packer = DelimitedPacker {
        sponge: qsag_accel::poseidon2::Poseidon2Sponge::new_with_domain(32),
        word: 0,
        len: 0,
    };
    packer.push_leb128(fields.len());
    for f in fields {
        packer.push_leb128(f.len());
        packer.push_bytes(f);
    }
    packer.finalize_32()
}

/// Absorb the domain, input length and field words into an explicit capacity.
pub fn poseidon2_sponge_hash_limbs(
    domain_tag: u64,
    init_cap: [Goldilocks; 4],
    limbs: &[Goldilocks],
) -> [Goldilocks; 4] {
    qsag_accel::poseidon2::poseidon2_sponge_hash_words(
        domain_tag,
        init_cap.map(Goldilocks::to_canonical_u64),
        limbs.iter().copied().map(Goldilocks::to_canonical_u64),
    )
    .map(Goldilocks::from_u64_reduced)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_poseidon2_padding_injectivity_and_determinism() {
        let mut l1 = bytes_to_limbs56(b"abc\x00");
        let mut l2 = bytes_to_limbs56(b"abc");
        poseidon2_pad(&mut l1);
        poseidon2_pad(&mut l2);
        assert_ne!(l1, l2);
        assert_eq!(l1.len() % 8, 0);
        assert_eq!(l2.len() % 8, 0);

        let d1 = poseidon2_hash32(b"abc\x00");
        let d2 = poseidon2_hash32(b"abc");
        assert_ne!(d1, d2);
        assert_eq!(d2, poseidon2_hash32(b"abc"));
    }
}

#[cfg(test)]
mod canonical_kat {
    use super::*;
    #[test]
    fn poseidon2_canonical_sequence_kat() {
        let mut st = core::array::from_fn(|i| Goldilocks::from_u64_reduced(i as u64));
        poseidon2_perm12(&mut st);
        assert_eq!(
            st.map(|x| u64::from_be_bytes(x.to_be_bytes())),
            [
                13782584570844608145,
                13136387643152332171,
                7171133015474200819,
                7643370872200861694,
                14144755201299840503,
                16470027036684692562,
                1748465969625202405,
                1718729118078964347,
                6141020819996733037,
                16322330185628708898,
                11650380702735067362,
                2734959974607798415
            ]
        );
    }
}

// ============================================================================
// Width-24 Goldilocks `Poseidon2-GL-w24` (`rate = 16, capacity = 8`, 7-limb digest)
// ============================================================================

/// Width-24 sponge state: lanes `0..16` are the rate (`7 + 7 + 2`), lanes `16..24` are the 512-bit capacity.
pub type Poseidon2State24 = [Goldilocks; 24];

/// Shift-only scaling $(x \cdot 2^{\text{shift}}) \bmod p$ (`shift <= 23`, `0` field multiplications).
#[inline]
pub const fn goldilocks_shl_small(x: Goldilocks, shift: u32) -> Goldilocks {
    Goldilocks::from_u64_reduced(gl_shl_small(x.to_canonical_u64(), shift))
}

/// Kronecker-swapped Width-24 external diffusion layer $M_E = M_4 \otimes P_6$ (`0` field muls;
/// immune to `ePrint 2026/306` subfield/subspace trail skipping).
pub fn poseidon2_gl24_apply_me(st: &mut Poseidon2State24) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_gl24_apply_me);
}

/// Shift-only Width-24 internal diffusion layer $M_I = J_{24} + \mathrm{diag}(-2^{23}, 1, 2, \dots, 2^{22})$
/// (`0` field multiplications, Rabin-irreducible degree-24 charpoly over Goldilocks, nonzero-sum branch number `25`).
pub fn poseidon2_gl24_apply_mi(st: &mut Poseidon2State24) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_gl24_apply_mi);
}

/// Width-24 `Poseidon2-GL-w24` permutation (`(R_F, R_P) = (8, 44)`, `236` Grain constants).
pub fn poseidon2_gl24_perm(st: &mut Poseidon2State24) {
    apply_words(st, qsag_accel::poseidon2::poseidon2_gl24_perm);
}

/// 1-call 2-to-1 Merkle compression of two 7-limb (56-byte) digests + 2 tweak limbs (`7 + 7 + 2 = 16`
/// rate limbs) with Jive-weighted feed-forward (`left + 2 * right + 4 * tweak`).
pub fn poseidon2_gl24_compress_merkle(
    left: &[Goldilocks; 7],
    right: &[Goldilocks; 7],
    tweak: &[Goldilocks; 2],
) -> [Goldilocks; 7] {
    let mut st = [Goldilocks::ZERO; 24];
    st[0..7].copy_from_slice(left);
    st[7..14].copy_from_slice(right);
    st[14] = tweak[0];
    st[15] = tweak[1];
    st[16] = Goldilocks::from_u64_reduced(POSEIDON2_GL24_RATE as u64);
    st[17] = Goldilocks::from_u64_reduced(POSEIDON2_GL24_CAPACITY as u64);
    st[18] = Goldilocks::from_u64_reduced(POSEIDON2_GL24_DIGEST_LIMBS as u64);
    st[19] = Goldilocks::from_u64_reduced(POSEIDON2_GL24_MERKLE_TAG);
    st[23] = Goldilocks::from_u64_reduced(POSEIDON2_GL24_IV);

    let mut perm = st;
    poseidon2_gl24_perm(&mut perm);

    let mut out = [Goldilocks::ZERO; 7];
    for i in 0..7 {
        let mut ff = st[i] + goldilocks_shl_small(st[7 + i], 1);
        if i < 2 {
            ff += goldilocks_shl_small(st[14 + i], 2);
        }
        out[i] = perm[i] + ff;
    }
    crate::wipe::wipe_goldilocks(&mut st);
    crate::wipe::wipe_goldilocks(&mut perm);
    out
}

/// 448-bit (56-byte, 7-limb) algebraic `Poseidon2-GL-w24` sponge hash (`rate = 16, capacity = 8`).
pub fn poseidon2_gl24_hash56(domain_tag: u64, msg: &[u8]) -> [u8; 56] {
    qsag_accel::poseidon2::poseidon2_gl24_hash56(domain_tag, msg)
}

#[cfg(test)]
mod gl24_tests {
    use super::*;

    #[test]
    fn gl24_field_and_accel_match_bit_for_bit() {
        let mut st_field: Poseidon2State24 =
            core::array::from_fn(|i| Goldilocks::from_u64_reduced(i as u64));
        let mut st_u64: [u64; 24] = core::array::from_fn(|i| i as u64);
        poseidon2_gl24_perm(&mut st_field);
        qsag_accel::poseidon2::poseidon2_gl24_perm(&mut st_u64);
        assert_eq!(st_field.map(|x| x.to_canonical_u64()), st_u64);

        let left: [Goldilocks; 7] =
            core::array::from_fn(|i| Goldilocks::from_u64_reduced((i + 1) as u64));
        let right: [Goldilocks; 7] =
            core::array::from_fn(|i| Goldilocks::from_u64_reduced((i + 8) as u64));
        let tweak = [
            Goldilocks::from_u64_reduced(100),
            Goldilocks::from_u64_reduced(200),
        ];
        let out_field = poseidon2_gl24_compress_merkle(&left, &right, &tweak);
        let out_u64 = qsag_accel::poseidon2::poseidon2_gl24_compress_merkle(
            &left.map(|x| x.to_canonical_u64()),
            &right.map(|x| x.to_canonical_u64()),
            &tweak.map(|x| x.to_canonical_u64()),
        );
        assert_eq!(out_field.map(|x| x.to_canonical_u64()), out_u64);

        let d1 = poseidon2_gl24_hash56(0x4142, b"abc");
        let d2 = poseidon2_gl24_hash56(0x4142, b"abc\x00");
        let d3 = poseidon2_gl24_hash56(0x4143, b"abc");
        assert_ne!(d1, d2);
        assert_ne!(d1, d3);
    }
}
