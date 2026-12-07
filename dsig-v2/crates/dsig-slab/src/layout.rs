//! Segments of the committed table.
//!
//! A segment of `vars` variables occupies the table positions `offset .. offset + 2^vars` with
//! `offset` a multiple of `2^vars`, so it is the sub-cube obtained by fixing the table's top
//! `n - vars` index bits to the bits of `offset >> vars`. For a point `z` of the segment,
//! `seg~(z) = m~(z, sel)` with `sel` those bits as field constants ([`Layout::lift`]).

use dsig_binfield::BinExt;

/// Index of a segment in its [`Layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SegId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub name: String,
    /// Number of index variables: the segment holds `2^vars` bits.
    pub vars: usize,
    /// First table position, a multiple of `2^vars`.
    pub offset: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// A segment has fewer than 6 variables (it must be whole 64-bit words) or the table would
    /// exceed 2^40 bits.
    Size,
    DuplicateName,
}

/// The segments of one table of `2^bit_vars` bits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    bit_vars: usize,
    segments: Vec<Segment>,
}

/// Fewest variables a `BinPcs` table can have.
pub const MIN_TABLE_VARS: usize = 13;

impl Layout {
    /// Place the named segments (`(name, vars)`, `vars >= 6`). Segments are packed in order of
    /// decreasing size, which keeps every offset aligned; the table is the next power of two, at
    /// least `2^13` bits. [`SegId`]s index `segments` in the order given.
    pub fn new(segments: &[(&str, usize)]) -> Result<Self, LayoutError> {
        if segments.iter().any(|&(_, v)| !(6..=40).contains(&v)) {
            return Err(LayoutError::Size);
        }
        for (i, (name, _)) in segments.iter().enumerate() {
            if segments[..i].iter().any(|(other, _)| other == name) {
                return Err(LayoutError::DuplicateName);
            }
        }
        let mut order: Vec<usize> = (0..segments.len()).collect();
        order.sort_by_key(|&i| core::cmp::Reverse(segments[i].1));
        let mut placed = vec![0usize; segments.len()];
        let mut next = 0usize;
        for i in order {
            placed[i] = next;
            next += 1 << segments[i].1;
        }
        let bit_vars = (next.max(1).next_power_of_two().trailing_zeros() as usize).max(MIN_TABLE_VARS);
        if bit_vars > 40 {
            return Err(LayoutError::Size);
        }
        let segments = segments
            .iter()
            .zip(placed)
            .map(|(&(name, vars), offset)| Segment { name: name.to_string(), vars, offset })
            .collect();
        Ok(Self { bit_vars, segments })
    }

    pub fn bit_vars(&self) -> usize {
        self.bit_vars
    }

    /// Number of `u64` words of the table.
    pub fn words(&self) -> usize {
        1 << (self.bit_vars - 6)
    }

    pub fn segments(&self) -> &[Segment] {
        &self.segments
    }

    pub fn segment(&self, id: SegId) -> &Segment {
        &self.segments[id.0]
    }

    pub fn id(&self, name: &str) -> Option<SegId> {
        self.segments.iter().position(|s| s.name == name).map(SegId)
    }

    /// Table position of bit `index` of segment `id`.
    pub fn position(&self, id: SegId, index: usize) -> usize {
        let s = &self.segments[id.0];
        assert!(index < 1 << s.vars, "index inside the segment");
        s.offset + index
    }

    /// The table point at which the table's extension equals the segment's extension at `point`.
    pub fn lift(&self, id: SegId, point: &[BinExt]) -> Vec<BinExt> {
        let s = &self.segments[id.0];
        assert_eq!(point.len(), s.vars, "one coordinate per segment variable");
        let sel = s.offset >> s.vars;
        let mut z = point.to_vec();
        z.extend((0..self.bit_vars - s.vars).map(|i| BinExt::from_bit((sel >> i) & 1 == 1)));
        z
    }

    /// [`Layout::lift`] for the aligned sub-cube of segment `id` that has `point.len()` variables
    /// and index `sub` among the sub-cubes of that size: the segment's remaining variables are
    /// fixed to the bits of `sub`.
    pub fn lift_sub(&self, id: SegId, point: &[BinExt], sub: usize) -> Vec<BinExt> {
        let s = &self.segments[id.0];
        assert!(point.len() <= s.vars && sub < 1 << (s.vars - point.len()), "sub-cube inside the segment");
        let mut z = point.to_vec();
        z.extend((0..s.vars - point.len()).map(|i| BinExt::from_bit((sub >> i) & 1 == 1)));
        self.lift(id, &z)
    }

    /// The word range of segment `id` in the packed table.
    pub fn word_range(&self, id: SegId) -> core::ops::Range<usize> {
        let s = &self.segments[id.0];
        s.offset / 64..(s.offset + (1 << s.vars)) / 64
    }

    /// Canonical bytes, absorbed with the commitment.
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-spine/layout/v1".to_vec();
        out.extend_from_slice(&(self.bit_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.segments.len() as u64).to_le_bytes());
        for s in &self.segments {
            out.extend_from_slice(&(s.name.len() as u64).to_le_bytes());
            out.extend_from_slice(s.name.as_bytes());
            out.extend_from_slice(&(s.vars as u64).to_le_bytes());
            out.extend_from_slice(&(s.offset as u64).to_le_bytes());
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::rng::XofRng;

    #[test]
    fn segments_are_aligned_and_disjoint() {
        let l = Layout::new(&[("a", 7), ("b", 12), ("c", 6), ("d", 12)]).unwrap();
        assert_eq!(l.bit_vars(), 14);
        let mut used = vec![false; 1 << l.bit_vars()];
        for s in l.segments() {
            assert_eq!(s.offset % (1 << s.vars), 0);
            for p in s.offset..s.offset + (1 << s.vars) {
                assert!(!core::mem::replace(&mut used[p], true));
            }
        }
        assert_eq!(Layout::new(&[("a", 5)]), Err(LayoutError::Size));
        assert_eq!(Layout::new(&[("a", 6), ("a", 6)]), Err(LayoutError::DuplicateName));
    }

    #[test]
    fn lifted_point_evaluates_the_segment() {
        let l = Layout::new(&[("a", 7), ("b", 12), ("c", 6), ("d", 12)]).unwrap();
        let mut rng = XofRng::from_seed([7; 32]);
        let words: Vec<u64> = (0..l.words()).map(|_| rng.next_u64()).collect();
        for id in (0..4).map(SegId) {
            let z: Vec<BinExt> = (0..l.segment(id).vars).map(|_| BinExt::from_gf64(dsig_binfield::GF2_64(rng.next_u64()))).collect();
            let seg = &words[l.word_range(id)];
            assert_eq!(mle_eval_bits(seg, &z), mle_eval_bits(&words, &l.lift(id, &z)));
        }
    }
}
