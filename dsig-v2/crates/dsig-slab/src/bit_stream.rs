//! Fast word-level linear evaluation `sum_b weights[b] * bit_b(word)` over 64-bit packed table words.

use dsig_binfield::{BinExt, ChallengeField};
use dsig_binfield::poly::WordBitMap;

/// `sum_b weights[b] * bit_b(word)` for a word (backed by a 2.5 KiB GFNI+VBMI bit-matrix on
/// AVX-512+GFNI CPUs and a sparse-aware 8-byte lookup table elsewhere).
pub(crate) struct ByteLut<E: ChallengeField = BinExt>(WordBitMap<E>);

impl<E: ChallengeField> ByteLut<E> {
    pub(crate) fn new(weights: &[E; 64]) -> Self {
        Self(WordBitMap::new(weights))
    }

    #[inline(always)]
    pub(crate) fn eval(&self, word: u64) -> E {
        self.0.eval(word)
    }

    #[inline(always)]
    pub(crate) fn eval8(&self, words: &[u64; 8]) -> [E; 8] {
        self.0.eval8(words)
    }
}
