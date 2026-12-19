//! The bytes of the binary system's proofs: one writer and one reader, so that a change of the
//! format (wire.md section 9.3) is a change of the primitives here.
//!
//! A proof is whole little-endian words (wire.md 9.3): a [`GF2_64`] is one word, a [`BinExt`]
//! five, a digest of the binary system's trees six ([`BIN_DIGEST_BYTES`]), a count one
//! ([`COUNT_BYTES`]), a flag one word holding a value below 256, a tag (a part's name of at most
//! eight bytes) one word, zero-padded. A sum-check
//! transcript `rounds: &[Vec<BinExt>]` is the count of rounds, the width, then the rounds' elements
//! round by round; the width is `0` exactly when there are no rounds.

use crate::merkle::{BIN_DIGEST_BYTES, BinDigest, DigestWidth};
use crate::{BinExt, ChallengeField, GF2_64};

/// The bytes of a count or a length.
pub const COUNT_BYTES: usize = 8;

/// A tag as its word: the bytes zero-padded (a tag is at most eight bytes).
fn tag_word(t: &[u8]) -> [u8; 8] {
    assert!(t.len() <= 8, "a tag is at most one word");
    let mut w = [0u8; 8];
    w[..t.len()].copy_from_slice(t);
    w
}

#[derive(Clone, Debug, Default)]
pub struct Writer(Vec<u8>);

impl Writer {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(bytes: usize) -> Self {
        Self(Vec::with_capacity(bytes))
    }

    pub fn count(&mut self, n: usize) {
        self.word(n as u64);
    }

    pub fn word(&mut self, w: u64) {
        self.0.extend_from_slice(&w.to_le_bytes());
    }

    pub fn gf64(&mut self, x: GF2_64) {
        self.0.extend_from_slice(&x.to_bytes());
    }

    pub fn gf64s(&mut self, xs: &[GF2_64]) {
        xs.iter().for_each(|&x| self.gf64(x));
    }

    pub fn ext<E: ChallengeField>(&mut self, e: E) {
        self.0.extend_from_slice(ChallengeField::to_bytes(e).as_ref());
    }

    pub fn exts<E: ChallengeField>(&mut self, es: &[E]) {
        es.iter().for_each(|&e| self.ext(e));
    }

    pub fn digest(&mut self, d: &BinDigest) {
        self.0.extend_from_slice(d);
    }

    pub fn digests(&mut self, ds: &[BinDigest]) {
        ds.iter().for_each(|d| self.digest(d));
    }

    /// A Merkle digest of `width` (its first `width.bytes()` bytes; the rest are zero).
    pub fn digest_at(&mut self, width: DigestWidth, d: &BinDigest) {
        debug_assert!(width.holds(d), "a digest is zero past its width");
        self.0.extend_from_slice(&d[..width.bytes()]);
    }

    pub fn digests_at(&mut self, width: DigestWidth, ds: &[BinDigest]) {
        ds.iter().for_each(|d| self.digest_at(width, d));
    }

    /// Panics on rounds of unequal width, which no prover in the tree emits.
    pub fn rounds<E: ChallengeField>(&mut self, rounds: &[Vec<E>]) {
        let width = rounds.first().map_or(0, Vec::len);
        assert!(rounds.iter().all(|r| r.len() == width), "sumcheck rounds of one width");
        self.count(rounds.len());
        self.count(width);
        rounds.iter().for_each(|r| self.exts(r));
    }

    /// A marker, one word: whether an optional part follows, or which variant does.
    pub fn flag(&mut self, b: u8) {
        self.word(b as u64);
    }

    /// A fixed marker that names a part (a wire tag), one word.
    pub fn tag(&mut self, t: &[u8]) {
        self.0.extend_from_slice(&tag_word(t));
    }

    /// A part already encoded by its own writer.
    pub fn part(&mut self, bytes: &[u8]) {
        self.0.extend_from_slice(bytes);
    }

    pub fn len(&self) -> usize {
        self.0.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn finish(self) -> Vec<u8> {
        self.0
    }
}

/// The inverse of [`Writer`]: each read takes exactly its bytes or fails, and a count is checked
/// against the bytes left before anything is allocated for it.
#[derive(Clone, Debug)]
pub struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self(bytes)
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, rest) = self.0.split_at_checked(n)?;
        self.0 = rest;
        Some(head)
    }

    pub fn count(&mut self) -> Option<usize> {
        usize::try_from(self.word()?).ok()
    }

    /// A count at most `limit` whose items, of at least `item_bytes` each, fit the bytes left.
    pub fn count_within(&mut self, limit: usize, item_bytes: usize) -> Option<usize> {
        let n = self.count()?;
        (n <= limit && n <= self.0.len() / item_bytes.max(1)).then_some(n)
    }

    pub fn word(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    pub fn gf64(&mut self) -> Option<GF2_64> {
        Some(GF2_64::from_bytes(self.take(8)?.try_into().ok()?))
    }

    pub fn gf64s(&mut self, n: usize) -> Option<Vec<GF2_64>> {
        if self.0.len() < n.checked_mul(8)? {
            return None;
        }
        (0..n).map(|_| self.gf64()).collect()
    }

    pub fn ext(&mut self) -> Option<BinExt> {
        self.field()
    }

    pub fn exts(&mut self, n: usize) -> Option<Vec<BinExt>> {
        self.fields(n)
    }

    /// An element of the challenge field `E`, [`ChallengeField::BYTES`] bytes.
    pub fn field<E: ChallengeField>(&mut self) -> Option<E> {
        Some(E::from_bytes(self.take(E::BYTES)?))
    }

    /// `n` elements of `E`, refused before reading when fewer bytes are left.
    pub fn fields<E: ChallengeField>(&mut self, n: usize) -> Option<Vec<E>> {
        if self.0.len() < n.checked_mul(E::BYTES)? {
            return None;
        }
        (0..n).map(|_| self.field()).collect()
    }

    pub fn digest(&mut self) -> Option<BinDigest> {
        self.take(BIN_DIGEST_BYTES)?.try_into().ok()
    }

    pub fn digests(&mut self, n: usize) -> Option<Vec<BinDigest>> {
        if self.0.len() < n.checked_mul(BIN_DIGEST_BYTES)? {
            return None;
        }
        (0..n).map(|_| self.digest()).collect()
    }

    /// A Merkle digest of `width`: `width.bytes()` bytes, zero-padded.
    pub fn digest_at(&mut self, width: DigestWidth) -> Option<BinDigest> {
        let mut d = [0u8; BIN_DIGEST_BYTES];
        d[..width.bytes()].copy_from_slice(self.take(width.bytes())?);
        Some(d)
    }

    pub fn digests_at(&mut self, width: DigestWidth, n: usize) -> Option<Vec<BinDigest>> {
        if self.0.len() < n.checked_mul(width.bytes())? {
            return None;
        }
        (0..n).map(|_| self.digest_at(width)).collect()
    }

    pub fn rounds(&mut self) -> Option<Vec<Vec<BinExt>>> {
        self.field_rounds()
    }

    /// Sum-check rounds over the challenge field `E`: the count, the width, then the elements;
    /// refused before reading when fewer bytes are left.
    pub fn field_rounds<E: ChallengeField>(&mut self) -> Option<Vec<Vec<E>>> {
        let (count, width) = (self.count()?, self.count()?);
        if (count == 0) != (width == 0) || self.0.len() < count.checked_mul(width)?.checked_mul(E::BYTES)? {
            return None;
        }
        (0..count).map(|_| self.fields(width)).collect()
    }

    /// A flag word; a word of 256 or more is refused.
    pub fn flag(&mut self) -> Option<u8> {
        u8::try_from(self.word()?).ok()
    }

    /// Consume the tag `t`, or fail.
    pub fn tag(&mut self, t: &[u8]) -> Option<()> {
        (self.take(8)? == tag_word(t)).then_some(())
    }

    /// Consume the tag `t` if the bytes left start with its word.
    pub fn optional_tag(&mut self, t: &[u8]) -> bool {
        match self.0.strip_prefix(&tag_word(t)[..]) {
            Some(rest) => {
                self.0 = rest;
                true
            }
            None => false,
        }
    }

    /// The next `n` bytes, a part encoded by its own writer.
    pub fn part(&mut self, n: usize) -> Option<&'a [u8]> {
        self.take(n)
    }

    /// Everything left, a final part encoded by its own writer.
    pub fn rest(&mut self) -> &'a [u8] {
        core::mem::take(&mut self.0)
    }

    pub fn remaining(&self) -> usize {
        self.0.len()
    }

    /// `Some(())` iff every byte was read.
    pub fn finish(self) -> Option<()> {
        self.0.is_empty().then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::BIN_EXT_BYTES;

    #[test]
    fn every_read_inverts_its_write_and_refuses_short_or_long_input() {
        let ext = |k: u64| BinExt::from_bytes(&core::array::from_fn(|i| (i as u64 * 31 + k) as u8));
        let mut w = Writer::new();
        w.tag(b"TAG1");
        w.count(3);
        w.word(0x0123_4567_89ab_cdef);
        w.gf64(GF2_64(7));
        w.exts(&[ext(1), ext(2)]);
        w.digest(&[9u8; BIN_DIGEST_BYTES]);
        w.rounds(&[vec![ext(3), ext(4)], vec![ext(5), ext(6)]]);
        w.flag(1);
        let bytes = w.finish();
        assert_eq!(bytes.len(), 8 + 8 + 8 + 8 + 2 * BIN_EXT_BYTES + BIN_DIGEST_BYTES + 16 + 4 * BIN_EXT_BYTES + 8);
        assert_eq!(bytes.len() % 8, 0, "a proof is whole words");

        let read = |bytes: &[u8]| -> Option<()> {
            let mut r = Reader::new(bytes);
            r.tag(b"TAG1")?;
            (r.count_within(3, 1)? == 3).then_some(())?;
            (r.word()? == 0x0123_4567_89ab_cdef).then_some(())?;
            (r.gf64()? == GF2_64(7)).then_some(())?;
            (r.exts(2)? == [ext(1), ext(2)]).then_some(())?;
            (r.digest()? == [9u8; BIN_DIGEST_BYTES]).then_some(())?;
            (r.rounds()? == [vec![ext(3), ext(4)], vec![ext(5), ext(6)]]).then_some(())?;
            (r.flag()? == 1).then_some(())?;
            r.finish()
        };
        assert_eq!(read(&bytes), Some(()));
        assert_eq!(read(&bytes[..bytes.len() - 1]), None);
        assert_eq!(read(&[bytes.as_slice(), &[0]].concat()), None);
        let mut bad = bytes.clone();
        bad[0] ^= 1;
        assert_eq!(read(&bad), None);
        assert_eq!(Reader::new(&3u64.to_le_bytes()).count_within(2, 1), None);
        assert_eq!(Reader::new(&[&3u64.to_le_bytes()[..], &[0, 0]].concat()).count_within(9, 1), None);
        // A flag word above 255 and a tag word with a byte after the tag are refused.
        assert_eq!(Reader::new(&256u64.to_le_bytes()).flag(), None);
        assert_eq!(Reader::new(b"TAG1\0\0\0\x01").tag(b"TAG1"), None);
        assert!(!Reader::new(b"TAG1\0\0\0\x01").optional_tag(b"TAG1"));
    }
}
