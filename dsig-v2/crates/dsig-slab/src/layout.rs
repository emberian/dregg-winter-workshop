//! Segments of the logical table, and the dense table committed for them.
//!
//! **Logical table.** A segment of `vars` variables occupies the positions `offset .. offset + 2^vars`
//! with `offset` a multiple of `2^vars`, so it is the sub-cube obtained by fixing the table's top
//! `n - vars` index bits to the bits of `offset >> vars`. For a point `z` of the segment,
//! `seg~(z) = P~(z, sel)` with `sel` those bits as field constants ([`Layout::lift`]). Coprocessors
//! read this table ([`crate::Bits`]) and make their claims on it.
//!
//! **Axes.** Above the 64 bits of a word, a segment's index is a list of [`Axis`] (least
//! significant first): `vars` variables of which entries `0 .. live` hold data, entries past `live`
//! being zeros ([`Pad::Zero`]: unused words of a lane, unused ports, the arena's tail) or copies of
//! entry `live` ([`Pad::Repeat`]: one padding instance standing for every padding lane). A segment
//! given by its size alone ([`Layout::new`]) is one whole axis.
//!
//! **Parts.** A segment whose data is not one product of prefixes is a list of *parts*
//! ([`Layout::tiled_parts`]), each its own list of axes over the segment's variables, with
//! disjoint supports; an axis of a part may hold data in one entry only ([`Pad::Only`]), which
//! places the part's lower axes in an aligned block. A lane that is a body of words and, further
//! up, an aligned block of slots of which a prefix of each is used, is two parts: the words by a
//! prefix, and (the words of a slot, the slots, the block's index). A position no part covers
//! reads zero.
//!
//! **Tiling.** If no axis is cut, the committed table *is* the logical table. Otherwise
//! ([`Layout::tiled`]) each axis is cut into the aligned blocks of the binary digits of `live`, in
//! decreasing size at the canonical offsets, plus for [`Pad::Repeat`] one copy cover mapping every
//! entry past `live` to entry `live`; the *pieces* of a segment are the products of its axes'
//! covers (of each part's axes), and the committed table `W` is the pieces packed like segments. Both sides derive the
//! pieces from the axes; nothing about them is sent. The logical table is the tiled view of `W`:
//! a covered position reads its piece's entry, and every other position (zero padding, the table
//! past the last segment) reads zero. A claim `P~(z) = v` on it is the linear claim
//!
//! ```text
//! sum_T c_T(z) W~(pi_T(z)) = v,
//! c_T(z) = eq(z_top, sel_s) * prod_{block axes} eq(z_a[free..], offset >> free)
//!                           * prod_{repeat axes} (1 + prefix(z_a, live)),
//! ```
//!
//! `pi_T(z)` the free coordinates of `z` in axis order followed by the piece's selector bits in `W`,
//! and `prefix(z, n) = sum_{l < n} eq(z, l)` ([`Layout::terms`]; Lean `Dsig.Spine.Tiling`). The
//! claim batch ([`crate::claim_batch`]) proves these linear claims on `W`.

use std::collections::HashMap;
use std::sync::Arc;

use dsig_binfield::ChallengeField;
use dsig_field::par;

use crate::claim_batch::{ClaimView, Term};

pub mod transfer;

/// Index of a segment in its [`Layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SegId(pub usize);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Segment {
    pub name: String,
    /// Number of index variables: the segment holds `2^vars` bits.
    pub vars: usize,
    /// First position in the logical table, a multiple of `2^vars` (`offset_bits as usize` on 32-bit targets).
    pub offset: usize,
    /// Exact 64-bit bit offset in the logical table (supports logical tables up to `2^40` bits on `wasm32`).
    pub(crate) offset_bits: u64,
}

/// What the entries of an [`Axis`] past its live extent hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Pad {
    /// Zeros.
    Zero,
    /// Copies of entry `live`, the padding instance.
    Repeat,
    /// Entry `live` alone holds data (`live < 2^vars`): the entries before it are zeros too, or
    /// another part's.
    Only,
}

/// One index axis of a segment above the bits of a word.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Axis {
    /// Index variables of the axis (at least one).
    pub vars: usize,
    /// Entries `0 .. live` hold data (`1 <= live <= 2^vars`); for [`Pad::Only`], entry `live`.
    pub live: usize,
    pub pad: Pad,
}

impl Axis {
    /// Every entry holds data.
    pub const fn whole(vars: usize) -> Self {
        Self { vars, live: 1 << vars, pad: Pad::Zero }
    }

    /// Entries past `live` are zero.
    pub const fn zero(vars: usize, live: usize) -> Self {
        Self { vars, live, pad: Pad::Zero }
    }

    /// Entries past `live` are copies of entry `live`.
    pub const fn repeat(vars: usize, live: usize) -> Self {
        Self { vars, live, pad: Pad::Repeat }
    }

    /// Entry `index` alone holds data.
    pub const fn only(vars: usize, index: usize) -> Self {
        Self { vars, live: index, pad: Pad::Only }
    }

    fn is_whole(&self) -> bool {
        self.live == 1 << self.vars
    }

    fn valid(&self) -> bool {
        let entries = 1usize << self.vars;
        self.vars > 0 && self.vars <= 34 && if self.pad == Pad::Only { self.live < entries } else { (1..=entries).contains(&self.live) }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// A segment has fewer than 6 variables (it must be whole 64-bit words) or the table would
    /// exceed 2^40 bits.
    Size,
    DuplicateName,
    /// An axis has no variables, or a live extent outside `1 ..= 2^vars`.
    Axis,
    /// A segment has no part, parts of different sizes, or two parts not shown disjoint: parts
    /// must agree on their upper axes and, below them, lie in disjoint ranges of entries.
    Parts,
}

/// Why a logical table cannot be committed under its tiled [`Layout`]: the honest table reads
/// zero in every zero padding and repeats its padding instance, and the tiling commits only that.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PaddingError {
    /// A zero padding position of the segment is set, or a padding instance differs from entry
    /// `live` of its axis.
    Segment(SegId),
    /// A position past the last segment is set.
    Tail,
}

/// How a piece covers one axis.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Cover {
    /// Entries `offset .. offset + 2^free` (`offset` a multiple of `2^free`).
    Block { free: usize, offset: usize },
    /// Entries `live ..`, every one read from entry `live`.
    Repeat { live: usize },
}

impl Cover {
    fn free(&self) -> usize {
        match *self {
            Cover::Block { free, .. } => free,
            Cover::Repeat { .. } => 0,
        }
    }
}

/// A piece of a segment, placed in the committed table.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Piece {
    seg: usize,
    /// The part of the segment it belongs to.
    part: usize,
    /// One cover per axis of the part.
    covers: Vec<Cover>,
    /// `6 + sum of free`.
    vars: usize,
    /// Position in the committed table, a multiple of `2^vars`.
    offset: u64,
}

/// The segments of one logical table of `2^bit_vars` bits, and the table committed for them.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Layout {
    bit_vars: usize,
    segments: Vec<Segment>,
    /// Lookup only. Segment order in all encodings is still the caller's order.
    by_name: Arc<HashMap<Box<str>, SegId>>,
    /// Per segment its parts, each a list of axes (one part unless [`Layout::tiled_parts`]).
    parts: Vec<Vec<Vec<Axis>>>,
    /// Empty when no axis is cut: the committed table is the logical table.
    pieces: Vec<Piece>,
    /// The pieces of segment `s` are `pieces[piece_range[s]]`.
    piece_range: Vec<core::ops::Range<usize>>,
    /// Piece indices in order of committed offset.
    by_offset: Vec<usize>,
    committed_vars: usize,
}

/// Fewest variables a `BinPcs` table can have.
pub const MIN_TABLE_VARS: usize = 13;

/// Offsets of blocks of `2^vars[i]` packed in order of decreasing size (stable), which keeps every
/// offset aligned, and the bits used. Uses `u64` so logical tables up to `2^40` bits never overflow
/// on 32-bit targets (`wasm32`).
fn pack(vars: &[usize]) -> (Vec<u64>, u64, Vec<usize>) {
    // A piece cannot exceed its validated segment width. Counting by width
    // gives both the stable packing order and the inverse offsets in linear time.
    let mut cursor = [0usize; 41];
    for &width in vars {
        cursor[width] += 1;
    }
    let mut base = 0;
    for count in cursor.iter_mut().rev() {
        let n = *count;
        *count = base;
        base += n;
    }
    let mut order = vec![0; vars.len()];
    for (i, &width) in vars.iter().enumerate() {
        order[cursor[width]] = i;
        cursor[width] += 1;
    }
    let mut placed = vec![0u64; vars.len()];
    let mut next = 0u64;
    for &i in &order {
        placed[i] = next;
        next += 1u64 << vars[i];
    }
    (placed, next, order)
}

fn table_vars(used: u64) -> usize {
    (used.max(1).next_power_of_two().trailing_zeros() as usize).max(MIN_TABLE_VARS)
}

/// The covers of an axis: the blocks of the binary digits of `live` in decreasing size, each at
/// the canonical offset (the sum of the larger digits), and for [`Pad::Repeat`] the copy cover.
fn covers(a: &Axis) -> Vec<Cover> {
    if a.pad == Pad::Only {
        return vec![Cover::Block { free: 0, offset: a.live }];
    }
    if a.is_whole() {
        return vec![Cover::Block { free: a.vars, offset: 0 }];
    }
    let mut out = Vec::new();
    let mut offset = 0usize;
    for b in (0..a.vars).rev() {
        if (a.live >> b) & 1 == 1 {
            out.push(Cover::Block { free: b, offset });
            offset += 1 << b;
        }
    }
    if a.pad == Pad::Repeat {
        out.push(Cover::Repeat { live: a.live });
    }
    out
}

/// A range of entries that holds everything the axes (least significant first) hold: axes that
/// name one entry fix the range's top bits, and the first axis below them that does not bounds it.
fn bounds(axes: &[Axis]) -> core::ops::Range<usize> {
    let mut shift: usize = axes.iter().map(|a| a.vars).sum();
    let mut base = 0usize;
    for a in axes.iter().rev() {
        shift -= a.vars;
        match a.pad {
            Pad::Only => base += a.live << shift,
            Pad::Zero => return base..base + (a.live << shift),
            Pad::Repeat => return base..base + (1 << (shift + a.vars)),
        }
    }
    base..base + 1
}

/// Whether the parts of a segment are shown disjoint: above their longest common run of upper
/// axes, their [`bounds`] do not meet.
fn parts_disjoint(parts: &[Vec<Axis>]) -> bool {
    let shortest = parts.iter().map(Vec::len).min().unwrap_or(0);
    let common = (0..shortest)
        .take_while(|&k| parts.iter().all(|p| p[p.len() - 1 - k] == parts[0][parts[0].len() - 1 - k]))
        .count();
    let mut ranges: Vec<core::ops::Range<usize>> = parts.iter().map(|p| bounds(&p[..p.len() - common])).collect();
    ranges.sort_by_key(|r| r.start);
    ranges.windows(2).all(|w| w[0].end <= w[1].start)
}

/// `eq(z, k)` at the Boolean point of the bits of `k`.
fn eq_bits<E: ChallengeField>(z: &[E], k: u64) -> E {
    z.iter()
        .enumerate()
        .fold(E::ONE, |acc, (i, &r)| acc * if (k >> i) & 1 == 1 { r } else { E::ONE ^ r })
}

/// `(prefix(z, n), eq(z, n))` with `prefix(z, n) = sum_{l < min(n, 2^|z|)} eq(z, l)` and
/// `eq(z, n) = 0` for `n >= 2^|z|`, in `O(|z|)`: with `n = 2q + b`, the `l < n` are the `l' < q`
/// with either low bit, and for `b = 1` also `2q`. Lean: `Dsig.Spine.Tiling.prefixEq`.
fn prefix_eq<E: ChallengeField>(z: &[E], n: usize) -> (E, E) {
    match z.split_first() {
        None => {
            if n == 0 {
                (E::ZERO, E::ONE)
            } else {
                (E::ONE, E::ZERO)
            }
        }
        Some((&z0, rest)) => {
            let (p, e) = prefix_eq(rest, n >> 1);
            if n & 1 == 1 { (p ^ ((E::ONE ^ z0) * e), z0 * e) } else { (p, (E::ONE ^ z0) * e) }
        }
    }
}

/// `prefix(z, n) = sum_{l < n} eq(z, l)`.
pub fn prefix_weight<E: ChallengeField>(z: &[E], n: usize) -> E {
    prefix_eq(z, n).0
}

impl Layout {
    /// Place the named segments (`(name, vars)`, `vars >= 6`), every one whole. Segments are
    /// packed in order of decreasing size, which keeps every offset aligned; the table is the next
    /// power of two, at least `2^13` bits, and it is committed as is. [`SegId`]s index `segments`
    /// in the order given.
    pub fn new(segments: &[(&str, usize)]) -> Result<Self, LayoutError> {
        if segments.iter().any(|&(_, v)| !(6..=40).contains(&v)) {
            return Err(LayoutError::Size);
        }
        let shaped: Vec<(&str, Vec<Vec<Axis>>)> =
            segments.iter().map(|&(name, v)| (name, vec![if v > 6 { vec![Axis::whole(v - 6)] } else { Vec::new() }])).collect();
        Self::build(&shaped)
    }

    /// Place the named segments, each given by its axes above the 64 bits of a word (least
    /// significant first; a segment has `6 + sum vars` variables). The logical table is placed as by
    /// [`Layout::new`]; if an axis is cut, the committed table is the dense table of the pieces.
    pub fn tiled(segments: &[(&str, &[Axis])]) -> Result<Self, LayoutError> {
        let shaped: Vec<(&str, Vec<Vec<Axis>>)> = segments.iter().map(|&(name, axes)| (name, vec![axes.to_vec()])).collect();
        Self::build(&shaped)
    }

    /// [`Layout::tiled`] with each segment given by its parts: lists of axes over the same
    /// variables whose supports are disjoint (they agree on their upper axes and lie, below
    /// those, in disjoint ranges of entries). The segment's pieces are its parts' pieces.
    pub fn tiled_parts(segments: &[(&str, &[&[Axis]])]) -> Result<Self, LayoutError> {
        let shaped: Vec<(&str, Vec<Vec<Axis>>)> =
            segments.iter().map(|&(name, parts)| (name, parts.iter().map(|axes| axes.to_vec()).collect())).collect();
        Self::build(&shaped)
    }

    fn build(segments: &[(&str, Vec<Vec<Axis>>)]) -> Result<Self, LayoutError> {
        let seg_vars = |parts: &[Vec<Axis>]| 6 + parts[0].iter().map(|a| a.vars).sum::<usize>();
        for (_, parts) in segments {
            if parts.iter().flatten().any(|a| !a.valid()) {
                return Err(LayoutError::Axis);
            }
            if parts.is_empty() || parts.iter().any(|p| 6 + p.iter().map(|a| a.vars).sum::<usize>() != seg_vars(parts)) {
                return Err(LayoutError::Parts);
            }
            if seg_vars(parts) > 40 {
                return Err(LayoutError::Size);
            }
            if parts.len() > 1 && !parts_disjoint(parts) {
                return Err(LayoutError::Parts);
            }
        }
        let mut by_name = HashMap::with_capacity(segments.len());
        for (i, &(name, _)) in segments.iter().enumerate() {
            if by_name.insert(Box::<str>::from(name), SegId(i)).is_some() {
                return Err(LayoutError::DuplicateName);
            }
        }
        let by_name = Arc::new(by_name);
        let vars: Vec<usize> = segments.iter().map(|(_, parts)| seg_vars(parts)).collect();
        let (placed, used, _) = pack(&vars);
        let bit_vars = table_vars(used);
        if bit_vars > 40 {
            return Err(LayoutError::Size);
        }
        let segs: Vec<Segment> = segments
            .iter()
            .zip(&vars)
            .zip(placed)
            .map(|((&(name, _), &vars), offset_bits)| Segment {
                name: name.to_string(),
                vars,
                offset: offset_bits as usize,
                offset_bits,
            })
            .collect();
        let parts: Vec<Vec<Vec<Axis>>> = segments.iter().map(|(_, p)| p.clone()).collect();

        let tiled = parts.iter().flatten().flatten().any(|a| !a.is_whole() || a.pad == Pad::Only);
        let (mut pieces, mut piece_range) = (Vec::new(), Vec::new());
        if tiled {
            for (s, seg_parts) in parts.iter().enumerate() {
                let start = pieces.len();
                for (part, axes) in seg_parts.iter().enumerate() {
                    let mut combos: Vec<Vec<Cover>> = vec![Vec::new()];
                    for a in axes {
                        let options = covers(a);
                        combos = combos.iter().flat_map(|c| options.iter().map(move |o| [c.as_slice(), &[*o]].concat())).collect();
                    }
                    for covers in combos {
                        let vars = 6 + covers.iter().map(Cover::free).sum::<usize>();
                        pieces.push(Piece { seg: s, part, covers, vars, offset: 0 });
                    }
                }
                piece_range.push(start..pieces.len());
            }
            let (placed, used, by_offset) = pack(&pieces.iter().map(|p| p.vars).collect::<Vec<_>>());
            for (p, off) in pieces.iter_mut().zip(placed) {
                p.offset = off;
            }
            let committed_vars = table_vars(used);
            return Ok(Self { bit_vars, segments: segs, by_name, parts, pieces, piece_range, by_offset, committed_vars });
        }
        Ok(Self { bit_vars, segments: segs, by_name, parts, pieces, piece_range, by_offset: Vec::new(), committed_vars: bit_vars })
    }

    /// Variables of the logical table.
    pub fn bit_vars(&self) -> usize {
        self.bit_vars
    }

    /// Number of `u64` words of the logical table.
    pub fn words(&self) -> usize {
        1 << (self.bit_vars - 6)
    }

    /// Variables of the committed table (`bit_vars` unless the layout is tiled).
    pub fn committed_vars(&self) -> usize {
        self.committed_vars
    }

    /// Number of `u64` words of the committed table.
    pub fn committed_words(&self) -> usize {
        1 << (self.committed_vars - 6)
    }

    /// Whether some axis is cut, so the committed table is the dense table of the pieces.
    pub fn is_tiled(&self) -> bool {
        !self.pieces.is_empty()
    }

    /// Number of pieces (`0` unless tiled).
    pub fn pieces(&self) -> usize {
        self.pieces.len()
    }

    /// Bits of the committed table that hold pieces (the segments when not tiled).
    pub fn committed_data_bits(&self) -> usize {
        if self.is_tiled() {
            self.pieces.iter().map(|p| 1usize << p.vars).sum()
        } else {
            self.segments.iter().map(|s| 1usize << s.vars).sum()
        }
    }

    pub fn segments(&self) -> &[Segment] {
        &self.segments
    }

    pub fn segment(&self, id: SegId) -> &Segment {
        &self.segments[id.0]
    }

    /// The axes of segment `id` above the bits of a word (of its first part, if it has several).
    pub fn axes(&self, id: SegId) -> &[Axis] {
        &self.parts[id.0][0]
    }

    /// The parts of segment `id`, each its axes above the bits of a word.
    pub fn parts(&self, id: SegId) -> &[Vec<Axis>] {
        &self.parts[id.0]
    }

    /// Number of pieces of segment `id` (`0` unless tiled).
    pub fn segment_pieces(&self, id: SegId) -> usize {
        self.piece_range.get(id.0).map_or(0, |r| r.len())
    }

    /// Bits of the committed table that hold segment `id`: its pieces, or all of it when not tiled.
    pub fn segment_data_bits(&self, id: SegId) -> usize {
        match self.piece_range.get(id.0) {
            Some(r) => self.pieces[r.clone()].iter().map(|p| 1usize << p.vars).sum(),
            None => 1 << self.segments[id.0].vars,
        }
    }

    pub fn id(&self, name: &str) -> Option<SegId> {
        self.by_name.get(name).copied()
    }

    /// Table position of bit `index` of segment `id`.
    pub fn position(&self, id: SegId, index: usize) -> usize {
        let s = &self.segments[id.0];
        assert!(index < 1 << s.vars, "index inside the segment");
        s.offset + index
    }

    /// The table point at which the table's extension equals the segment's extension at `point`.
    pub fn lift<E: ChallengeField>(&self, id: SegId, point: &[E]) -> Vec<E> {
        let s = &self.segments[id.0];
        assert_eq!(point.len(), s.vars, "one coordinate per segment variable");
        let sel = s.offset_bits >> s.vars;
        let mut z = point.to_vec();
        z.extend((0..self.bit_vars - s.vars).map(|i| if (sel >> i) & 1 == 1 { E::ONE } else { E::ZERO }));
        z
    }

    /// [`Layout::lift`] for the aligned sub-cube of segment `id` that has `point.len()` variables
    /// and index `sub` among the sub-cubes of that size: the segment's remaining variables are
    /// fixed to the bits of `sub`.
    pub fn lift_sub<E: ChallengeField>(&self, id: SegId, point: &[E], sub: usize) -> Vec<E> {
        let s = &self.segments[id.0];
        assert!(point.len() <= s.vars && sub < 1 << (s.vars - point.len()), "sub-cube inside the segment");
        let mut z = point.to_vec();
        z.extend((0..s.vars - point.len()).map(|i| if (sub >> i) & 1 == 1 { E::ONE } else { E::ZERO }));
        self.lift(id, &z)
    }

    /// The word range of segment `id` in the logical table.
    pub fn word_range(&self, id: SegId) -> core::ops::Range<usize> {
        let s = &self.segments[id.0];
        ((s.offset_bits / 64) as usize)..(((s.offset_bits + (1u64 << s.vars)) / 64) as usize)
    }

    /// Canonical word encoding of the layout, absorbed in the proof's header (`wire.md` §2.3):
    /// `[bit_vars, segments.len()]`, per segment `[name_len, name_words.., vars, offset]`, then
    /// `is_tiled` (`0` or `1`), and when tiled per segment its parts (`u64::MAX, parts.len()` when
    /// `parts.len() > 1`) and per part `[axes.len(), (vars, live, pad_tag)..]`.
    pub fn descriptor_words(&self) -> Vec<u64> {
        let mut out = vec![self.bit_vars as u64, self.segments.len() as u64];
        for s in &self.segments {
            out.push(s.name.len() as u64);
            for chunk in s.name.as_bytes().chunks(8) {
                let mut w = [0u8; 8];
                w[..chunk.len()].copy_from_slice(chunk);
                out.push(u64::from_le_bytes(w));
            }
            out.push(s.vars as u64);
            out.push(s.offset_bits);
        }
        out.push(u64::from(self.is_tiled()));
        if self.is_tiled() {
            for parts in &self.parts {
                if parts.len() > 1 {
                    out.push(u64::MAX);
                    out.push(parts.len() as u64);
                }
                for axes in parts {
                    out.push(axes.len() as u64);
                    for a in axes {
                        out.push(a.vars as u64);
                        out.push(a.live as u64);
                        out.push(match a.pad {
                            Pad::Zero => 0,
                            Pad::Repeat => 1,
                            Pad::Only => 2,
                        });
                    }
                }
            }
        }
        out
    }

    /// Canonical bytes, absorbed with the commitment. A tiled layout appends every segment's axes
    /// (for a segment of several parts: an all-ones count, the number of parts, each part's axes).
    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-spine/layout/v1".to_vec();
        out.extend_from_slice(&(self.bit_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.segments.len() as u64).to_le_bytes());
        for s in &self.segments {
            out.extend_from_slice(&(s.name.len() as u64).to_le_bytes());
            out.extend_from_slice(s.name.as_bytes());
            out.extend_from_slice(&(s.vars as u64).to_le_bytes());
            out.extend_from_slice(&s.offset_bits.to_le_bytes());
        }
        if self.is_tiled() {
            out.extend_from_slice(b"dsig-spine/layout/tiling");
            for parts in &self.parts {
                if parts.len() > 1 {
                    out.extend_from_slice(&u64::MAX.to_le_bytes());
                    out.extend_from_slice(&(parts.len() as u64).to_le_bytes());
                }
                for axes in parts {
                    out.extend_from_slice(&(axes.len() as u64).to_le_bytes());
                    for a in axes {
                        out.extend_from_slice(&(a.vars as u64).to_le_bytes());
                        out.extend_from_slice(&(a.live as u64).to_le_bytes());
                        out.push(match a.pad {
                            Pad::Zero => 0,
                            Pad::Repeat => 1,
                            Pad::Only => 2,
                        });
                    }
                }
            }
        }
        out
    }

    /// What [`Self::terms`] reads of the layout, as the parameters of the Lean closing step
    /// (`PanZk.Zkvm.TransparentClosing`): `0` when no axis is cut; otherwise `1`, the number of
    /// segments, and per segment `vars`, `offset >> vars`, its parts (per part the number of axes
    /// and each axis's `vars`) and its pieces (per piece its part, `vars`, `offset >> vars` in the
    /// committed table, and per axis of the part its cover: `0 free offset` for a block,
    /// `1 live` for a repeat).
    pub fn tiling_shape(&self) -> Vec<u64> {
        if !self.is_tiled() {
            return vec![0];
        }
        let mut out = vec![1, self.segments.len() as u64];
        for (s, seg) in self.segments.iter().enumerate() {
            out.extend([seg.vars as u64, seg.offset_bits >> seg.vars, self.parts[s].len() as u64]);
            for axes in &self.parts[s] {
                out.push(axes.len() as u64);
                out.extend(axes.iter().map(|a| a.vars as u64));
            }
            let pieces = &self.pieces[self.piece_range[s].clone()];
            out.push(pieces.len() as u64);
            for p in pieces {
                out.extend([p.part as u64, p.vars as u64, p.offset >> p.vars]);
                for c in &p.covers {
                    match *c {
                        Cover::Block { free, offset } => out.extend([0, free as u64, offset as u64]),
                        Cover::Repeat { live } => out.extend([1, live as u64]),
                    }
                }
            }
        }
        out
    }

    /// The terms of the claim `P~(z) = v` on the committed table (`z` a logical table point):
    /// `P~(z) = sum_k coef_k W~(z_k)`. With no axis cut, the claim itself.
    pub fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
        assert_eq!(z.len(), self.bit_vars, "a logical table point");
        if !self.is_tiled() {
            return vec![Term::eq(E::ONE, z)];
        }
        terms_of(&self.segments, &self.parts, &self.pieces, &self.piece_range, self.committed_vars, z)
    }

    /// Decompose the tiling transfer matrix `T_layout(z, r)` (over `claim_vars + committed_vars`
    /// binary variables, `z` first then `r`) into a disjoint sum of pure product pieces. Each
    /// [`PureTilingPiece`] fixes some bits to constants, pairs free logical bits with their
    /// corresponding committed bits (`eq1(z_a, r_b)`), and leaves any remaining bits (inside
    /// `Cover::Repeat` aligned suffix blocks) unconstrained (`1`).
    pub(crate) fn pure_tiling_pieces(&self) -> Vec<PureTilingPiece> {
        let n_log = self.bit_vars;
        let n_com = self.committed_vars;
        if !self.is_tiled() {
            return vec![PureTilingPiece {
                fixed_bits: Vec::new(),
                paired_bits: (0..n_log).map(|i| (i, n_log + i)).collect(),
            }];
        }
        let mut out = Vec::new();
        for (s, seg) in self.segments.iter().enumerate() {
            let mut seg_fixed = Vec::new();
            let seg_sel = seg.offset_bits >> seg.vars;
            for t in 0..(n_log - seg.vars) {
                seg_fixed.push((seg.vars + t, ((seg_sel >> t) & 1) == 1));
            }
            for p in &self.pieces[self.piece_range[s].clone()] {
                let mut partials = vec![PureTilingPiece {
                    fixed_bits: seg_fixed.clone(),
                    paired_bits: (0..6).map(|b| (b, n_log + b)).collect(),
                }];
                let r_sel = p.offset >> p.vars;
                for t in 0..(n_com - p.vars) {
                    let bit = ((r_sel >> t) & 1) == 1;
                    for item in &mut partials {
                        item.fixed_bits.push((n_log + p.vars + t, bit));
                    }
                }
                let mut z_at = 6usize;
                let mut r_at = 6usize;
                for (a, cov) in self.parts[p.seg][p.part].iter().zip(&p.covers) {
                    match *cov {
                        Cover::Block { free, offset } => {
                            for item in &mut partials {
                                for t in 0..free {
                                    item.paired_bits.push((z_at + t, n_log + r_at + t));
                                }
                                for t in free..a.vars {
                                    item.fixed_bits.push((z_at + t, ((offset >> t) & 1) == 1));
                                }
                            }
                            r_at += free;
                        }
                        Cover::Repeat { live } => {
                            // `[val(za) >= live]` = disjoint union of aligned power-of-two blocks in `[live .. 2^a.vars)`.
                            let mut buckets = vec![Vec::new(); a.vars + 1];
                            aligned_blocks_in(live, 1usize << a.vars, &mut buckets);
                            let mut next = Vec::new();
                            for (free, starts) in buckets.iter().enumerate() {
                                for &start in starts {
                                    for base in &partials {
                                        let mut cloned = base.clone();
                                        for t in free..a.vars {
                                            cloned.fixed_bits.push((z_at + t, ((start >> t) & 1) == 1));
                                        }
                                        next.push(cloned);
                                    }
                                }
                            }
                            partials = next;
                        }
                    }
                    z_at += a.vars;
                }
                debug_assert_eq!(r_at, p.vars);
                out.extend(partials);
            }
        }
        out
    }

    /// Place every segment (or tiled piece) of this layout together with `bank_words` mask-bank
    /// words into a committed table of `2^committed_vars` bits, leaving every reserved word range
    /// `(first_word, words)` in `reserved` (for example
    /// [`dsig_binfield::pcs::uniform::UniformPlan::reserved_blocks`]) untouched.
    ///
    /// The bank is placed greedily in the earliest unreserved words (for `UniformPlan`, right
    /// after row 0's pad block so all bank indices share low row bits and `WordClaim` evaluation
    /// is cheapest, spilling to subsequent data rows only on tiny tables). Pieces larger than
    /// any remaining aligned free block are split recursively along their highest free axis into
    /// aligned halves until they fit; returns [`LayoutError::Size`] if the total piece words plus
    /// `bank_words` exceed the unreserved capacity.
    pub fn place_with_reserved(
        &self,
        committed_vars: usize,
        reserved: &[(usize, usize)],
        bank_words: usize,
        bank_align: usize,
    ) -> Result<ReservedLayout, LayoutError> {
        if !(MIN_TABLE_VARS..=40).contains(&committed_vars) || !bank_align.is_power_of_two() {
            return Err(LayoutError::Size);
        }
        let total_words = 1usize << (committed_vars - 6);
        let mut res: Vec<(usize, usize)> = reserved.iter().copied().filter(|&(_, len)| len > 0).collect();
        res.sort_unstable();
        let mut free_intervals: Vec<core::ops::Range<usize>> = Vec::with_capacity(res.len() + 1);
        let mut cursor = 0usize;
        for (start, len) in res {
            let end = start.checked_add(len).ok_or(LayoutError::Size)?;
            if start < cursor || end > total_words {
                return Err(LayoutError::Size);
            }
            if start > cursor {
                free_intervals.push(cursor..start);
            }
            cursor = end;
        }
        if cursor < total_words {
            free_intervals.push(cursor..total_words);
        }

        // Allocate `bank_words` greedily from the front of the free intervals (row 0 after its
        // pad block first), rounding the end of the bank's reservation up to `bank_align` so no
        // data piece shares a `bank_align`-word subcube with the bank.
        let mut bank_ranges = Vec::new();
        let mut rem_bank = bank_words;
        let mut remaining_free = Vec::with_capacity(free_intervals.len());
        for iv in free_intervals {
            if rem_bank > 0 {
                let take = rem_bank.min(iv.len());
                bank_ranges.push(iv.start..iv.start + take);
                rem_bank -= take;
                let end_aligned = (iv.start + take).next_multiple_of(bank_align).min(iv.end);
                if end_aligned < iv.end {
                    remaining_free.push(end_aligned..iv.end);
                }
            } else {
                remaining_free.push(iv);
            }
        }
        if rem_bank > 0 {
            return Err(LayoutError::Size);
        }

        let word_vars = committed_vars - 6;
        let mut buckets: Vec<Vec<usize>> = vec![Vec::new(); word_vars + 1];
        let mut free_words = 0usize;
        for iv in &remaining_free {
            free_words += iv.len();
            aligned_blocks_in(iv.start, iv.end, &mut buckets);
        }
        // Sort each bucket descending so `pop()` always yields the lowest offset.
        for b in &mut buckets {
            b.sort_unstable_by(|a, c| c.cmp(a));
        }

        // Initial pieces: existing tiled pieces, or one whole piece per segment when untiled.
        let mut queue: Vec<Piece> = if self.is_tiled() {
            self.pieces.clone()
        } else {
            self.segments
                .iter()
                .enumerate()
                .map(|(s, seg)| {
                    let covers = self.parts[s][0]
                        .iter()
                        .map(|a| Cover::Block { free: a.vars, offset: 0 })
                        .collect();
                    Piece { seg: s, part: 0, covers, vars: seg.vars, offset: 0 }
                })
                .collect()
        };
        let need_words: usize = queue.iter().map(|p| 1usize << (p.vars - 6)).sum();
        if need_words > free_words {
            return Err(LayoutError::Size);
        }

        // Bucket pieces by `word_vars = p.vars - 6` and place largest first, splitting pieces that
        // exceed every available free block along their highest free `Cover::Block`.
        let max_piece_w = queue.iter().map(|p| p.vars - 6).max().unwrap_or(0);
        let mut by_size: Vec<Vec<Piece>> = vec![Vec::new(); max_piece_w + 1];
        for p in queue.drain(..) {
            by_size[p.vars - 6].push(p);
        }
        let mut placed: Vec<Piece> = Vec::with_capacity(need_words.min(1024));
        for w in (0..=max_piece_w).rev() {
            let level = core::mem::take(&mut by_size[w]);
            for mut p in level {
                if let Some(mut k) = (w..=word_vars).find(|&k| !buckets[k].is_empty()) {
                    let off = buckets[k].pop().expect("non-empty bucket");
                    while k > w {
                        k -= 1;
                        let buddy = off + (1usize << k);
                        let pos = buckets[k].partition_point(|&x| x > buddy);
                        buckets[k].insert(pos, buddy);
                    }
                    p.offset = (off as u64) << 6;
                    placed.push(p);
                } else {
                    if w == 0 {
                        return Err(LayoutError::Size);
                    }
                    let (lo, hi) = split_piece(p).ok_or(LayoutError::Size)?;
                    by_size[w - 1].push(lo);
                    by_size[w - 1].push(hi);
                }
            }
        }

        // Group pieces by segment index so `piece_range[s]` is contiguous.
        placed.sort_by_key(|p| (p.seg, p.part, p.offset));
        let mut piece_range = Vec::with_capacity(self.segments.len());
        let mut at = 0usize;
        for s in 0..self.segments.len() {
            let start = at;
            while at < placed.len() && placed[at].seg == s {
                at += 1;
            }
            piece_range.push(start..at);
        }
        let mut by_offset: Vec<usize> = (0..placed.len()).collect();
        by_offset.sort_by_key(|&i| placed[i].offset);

        Ok(ReservedLayout {
            logical: self.clone(),
            committed_vars,
            pieces: placed,
            piece_range,
            by_offset,
            bank_ranges,
            bank_words,
        })
    }

    /// The committed table for the logical table `logical` (`words()` words): `None` when the
    /// layout is not tiled (the logical table is committed), else the dense table of the pieces,
    /// after checking that `logical` is the tiled view of it.
    pub fn committed_table(&self, logical: &[u64]) -> Result<Option<Vec<u64>>, PaddingError> {
        assert_eq!(logical.len(), self.words(), "the logical table");
        if !self.is_tiled() {
            return Ok(None);
        }
        for (s, seg) in self.segments.iter().enumerate() {
            let words = &logical[self.word_range(SegId(s))];
            let ok = match self.parts[s].as_slice() {
                [axes] => seg.vars == 6 || conforms(axes, words),
                parts => conforms_parts(parts, words),
            };
            if !ok {
                return Err(PaddingError::Segment(SegId(s)));
            }
        }
        let used = (self.segments.iter().map(|s| 1u64 << s.vars).sum::<u64>() / 64) as usize;
        if logical[used..].iter().any(|&w| w != 0) {
            return Err(PaddingError::Tail);
        }
        let mut dense = vec![0u64; self.committed_words()];
        par::for_each_chunk_mut(&mut dense, 1 << 12, |off, part| self.fill_tiled_chunk(logical, off, part));
        Ok(Some(dense))
    }

    /// Fill a zeroed interval of the packed table from a previously checked
    /// logical table. The prover also uses this to pack directly into the
    /// coefficient buffer after the last logical read.
    pub(crate) fn fill_tiled_chunk(&self, logical: &[u64], off: usize, part: &mut [u64]) {
        let end = off + part.len();
        let first = self.by_offset.partition_point(|&i| {
            let p = &self.pieces[i];
            ((p.offset + (1u64 << p.vars)) / 64) as usize <= off
        });
        for &i in &self.by_offset[first..] {
            let p = &self.pieces[i];
            let (ps, pe) = ((p.offset / 64) as usize, ((p.offset + (1u64 << p.vars)) / 64) as usize);
            if ps >= end {
                break;
            }
            let src = &logical[self.word_range(SegId(p.seg))];
            self.copy_piece(p, src, ps.max(off) - ps..pe.min(end) - ps, &mut part[ps.max(off) - off..]);
        }
    }

    /// Repack a tiled table checked at commitment, now on its last read.
    /// The destination starts zero, including all gaps between the pieces.
    pub(crate) fn move_tiled_into(&self, logical: &mut [u64], out: &mut [u64]) {
        assert!(self.is_tiled());
        assert_eq!(logical.len(), self.words());
        assert_eq!(out.len(), self.committed_words());
        self.move_pieces(&self.pieces, &self.piece_range, logical, out);
    }

    // A segment can contribute several disjoint pieces. Give back its
    // pages only after copying the last one, largest segments first.
    fn move_pieces(&self, pieces: &[Piece], piece_range: &[core::ops::Range<usize>], logical: &mut [u64], out: &mut [u64]) {
        let mut segments: Vec<usize> = (0..piece_range.len()).collect();
        segments.sort_by_key(|&s| core::cmp::Reverse(self.segments[s].vars));
        for s in segments {
            let from = self.word_range(SegId(s));
            for p in &pieces[piece_range[s].clone()] {
                let at = (p.offset / 64) as usize;
                par::for_each_chunk_mut(&mut out[at..at + (1usize << p.vars) / 64], 1 << 12, |off, part| {
                    copy_piece_of(&self.parts, p, &logical[from.clone()], off..off + part.len(), part);
                });
            }
            dsig_field::arena::zero_and_release(&mut logical[from]);
        }
    }

    /// Copy the words `local` of piece `p` from its segment's logical words `src` into `dst`.
    fn copy_piece(&self, p: &Piece, src: &[u64], local: core::ops::Range<usize>, dst: &mut [u64]) {
        copy_piece_of(&self.parts, p, src, local, dst);
    }
}

/// Decompose `[pos, end)` into maximal aligned power-of-two blocks `(start, log2_len)`, pushing
/// each `start` into `buckets[log2_len]`.
fn aligned_blocks_in(mut pos: usize, end: usize, buckets: &mut [Vec<usize>]) {
    while pos < end {
        let align = if pos == 0 { end.next_power_of_two() } else { 1usize << pos.trailing_zeros() };
        let room = 1usize << (usize::BITS - 1 - (end - pos).leading_zeros());
        let len = align.min(room);
        buckets[len.trailing_zeros() as usize].push(pos);
        pos += len;
    }
}

/// Split piece `p` in half along its highest `Cover::Block` with `free >= 1`.
fn split_piece(p: Piece) -> Option<(Piece, Piece)> {
    let idx = p.covers.iter().rposition(|c| matches!(c, Cover::Block { free, .. } if *free >= 1))?;
    let Cover::Block { free, offset } = p.covers[idx] else { unreachable!() };
    let half_free = free - 1;
    let mut lo = p.clone();
    lo.covers[idx] = Cover::Block { free: half_free, offset };
    lo.vars -= 1;
    let mut hi = p;
    hi.covers[idx] = Cover::Block { free: half_free, offset: offset + (1usize << half_free) };
    hi.vars -= 1;
    Some((lo, hi))
}

fn weight_and_point_of<E: ChallengeField>(parts: &[Vec<Vec<Axis>>], p: &Piece, z: &[E]) -> (E, Vec<E>) {
    let mut c = E::ONE;
    let mut pt = Vec::with_capacity(p.vars);
    pt.extend_from_slice(&z[..6]);
    let mut at = 6;
    for (a, cov) in parts[p.seg][p.part].iter().zip(&p.covers) {
        let za = &z[at..at + a.vars];
        match *cov {
            Cover::Block { free, offset } => {
                pt.extend_from_slice(&za[..free]);
                c *= eq_bits(&za[free..], (offset >> free) as u64);
            }
            Cover::Repeat { live } => c *= E::ONE ^ prefix_weight(za, live),
        }
        at += a.vars;
    }
    (c, pt)
}

/// The words of `Dsig.Verifier.ClaimBatchC` (read back by `Dsig.Verifier.ClaimBatchCSound.decode`
/// as a `ClaimBatchSpec.Shape`): `[tiled, bit_vars, committed_vars, segments, pieces, axes]`; per
/// segment `[offset, vars, first piece, pieces]`; per piece `[offset >> vars` in the committed
/// table`, first axis, axes]`; per axis of the piece's part `[vars, 0, free, offset >> free]` for a
/// block and `[vars, 1, live, 0]` for a copy. An untiled layout lists its segments without pieces
/// (its claims are their own terms).
fn shape_words_of(
    tiled: bool,
    bit_vars: usize,
    committed_vars: usize,
    segments: &[Segment],
    parts: &[Vec<Vec<Axis>>],
    pieces: &[Piece],
    piece_range: &[core::ops::Range<usize>],
) -> Vec<u64> {
    let ranges: Vec<core::ops::Range<usize>> =
        (0..segments.len()).map(|s| if tiled { piece_range.get(s).cloned().unwrap_or(0..0) } else { 0..0 }).collect();
    let listed: Vec<&Piece> = ranges.iter().flat_map(|r| &pieces[r.clone()]).collect();
    let axes: usize = listed.iter().map(|p| p.covers.len()).sum();
    let mut out = Vec::with_capacity(6 + 4 * segments.len() + 3 * listed.len() + 4 * axes);
    out.extend([u64::from(tiled), bit_vars as u64, committed_vars as u64, segments.len() as u64, listed.len() as u64, axes as u64]);
    let mut first = 0u64;
    for (s, r) in segments.iter().zip(&ranges) {
        out.extend([s.offset_bits, s.vars as u64, first, r.len() as u64]);
        first += r.len() as u64;
    }
    let mut first_axis = 0u64;
    for p in &listed {
        out.extend([p.offset >> p.vars, first_axis, p.covers.len() as u64]);
        first_axis += p.covers.len() as u64;
    }
    for p in &listed {
        for (a, c) in parts[p.seg][p.part].iter().zip(&p.covers) {
            out.extend(match *c {
                Cover::Block { free, offset } => [a.vars as u64, 0, free as u64, (offset >> free) as u64],
                Cover::Repeat { live } => [a.vars as u64, 1, live as u64, 0],
            });
        }
    }
    out
}

fn terms_of<E: ChallengeField>(
    segments: &[Segment],
    parts: &[Vec<Vec<Axis>>],
    pieces: &[Piece],
    piece_range: &[core::ops::Range<usize>],
    committed_vars: usize,
    z: &[E],
) -> Vec<Term<E>> {
    let mut out = Vec::new();
    for (s, seg) in segments.iter().enumerate() {
        let f = eq_bits(&z[seg.vars..], seg.offset_bits >> seg.vars);
        if f == E::ZERO {
            continue;
        }
        for p in &pieces[piece_range[s].clone()] {
            let (c, mut point) = weight_and_point_of(parts, p, &z[..seg.vars]);
            let c = c * f;
            if c == E::ZERO {
                continue;
            }
            let sel = p.offset >> p.vars;
            point.extend((0..committed_vars - p.vars).map(|i| if (sel >> i) & 1 == 1 { E::ONE } else { E::ZERO }));
            out.push(Term::eq(c, &point));
        }
    }
    out
}

fn copy_piece_of(parts: &[Vec<Vec<Axis>>], p: &Piece, src: &[u64], local: core::ops::Range<usize>, dst: &mut [u64]) {
    let axes = &parts[p.seg][p.part];
    // Runs along the lowest axis are contiguous in both tables.
    let run = match p.covers.first() {
        Some(&Cover::Block { free, .. }) => 1usize << free,
        _ => 1,
    };
    let mut s = local.start;
    while s < local.end {
        let start = s & !(run - 1);
        let take = (start + run).min(local.end) - s;
        let (mut rest, mut idx, mut shift) = (start, 0usize, 0usize);
        for (a, c) in axes.iter().zip(&p.covers) {
            let e = match *c {
                Cover::Block { free, offset } => {
                    let e = offset + (rest & ((1 << free) - 1));
                    rest >>= free;
                    e
                }
                Cover::Repeat { live } => live,
            };
            idx |= e << shift;
            shift += a.vars;
        }
        let from = idx + (s - start);
        dst[s - local.start..s - local.start + take].copy_from_slice(&src[from..from + take]);
        s += take;
    }
}

/// Placement of a [`Layout`]'s pieces and a mask bank inside a committed table with reserved
/// uniform blocks kept free ([`Layout::place_with_reserved`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReservedLayout {
    logical: Layout,
    committed_vars: usize,
    pieces: Vec<Piece>,
    piece_range: Vec<core::ops::Range<usize>>,
    by_offset: Vec<usize>,
    bank_ranges: Vec<core::ops::Range<usize>>,
    bank_words: usize,
}

impl ReservedLayout {
    pub fn logical(&self) -> &Layout {
        &self.logical
    }

    pub fn committed_vars(&self) -> usize {
        self.committed_vars
    }

    pub fn committed_words(&self) -> usize {
        1usize << (self.committed_vars - 6)
    }

    pub fn pieces(&self) -> usize {
        self.pieces.len()
    }

    pub fn bank_words(&self) -> usize {
        self.bank_words
    }

    /// Contiguous table-word ranges holding the mask bank, in bank-word order.
    pub fn bank_ranges(&self) -> &[core::ops::Range<usize>] {
        &self.bank_ranges
    }

    /// Table-word index of the `word_offset`-th word of the mask bank (`0 <= word_offset < bank_words`).
    #[inline]
    pub fn bank_word_index(&self, mut word_offset: usize) -> usize {
        debug_assert!(word_offset < self.bank_words, "bank_word_index out of range");
        for r in &self.bank_ranges {
            let len = r.len();
            if word_offset < len {
                return r.start + word_offset;
            }
            word_offset -= len;
        }
        unreachable!("bank_word_index checked within bank_words")
    }

    /// Bitwise OR of every table-word index occupied by the mask bank.
    pub fn bank_index_mask(&self) -> usize {
        self.bank_ranges
            .iter()
            .flat_map(|r| r.clone())
            .fold(0usize, |m, idx| m | idx)
    }

    /// Write all placed pieces of `logical` (`logical.len() == logical().words()`) and all
    /// `bank_values`, each its field's [`ChallengeField::WORDS`] words in order
    /// (`E::WORDS * bank_values.len() == bank_words()`), into `out` (table-index order,
    /// `out.len() == committed_words()`), leaving every reserved block untouched.
    pub fn fill_committed_table<E: ChallengeField>(&self, logical: &[u64], bank_values: &[E], out: &mut [u64]) -> Result<(), PaddingError> {
        assert_eq!(out.len(), self.committed_words(), "committed table word count");
        self.check_padding(logical)?;
        self.fill_committed_range(logical, bank_values, 0, out);
        Ok(())
    }

    /// [`Self::fill_committed_table`] from a logical table that is not needed after: a segment is zeroed and
    /// its pages given back once its pieces are written, the longest first, so the two tables together never
    /// take more than one of them and the longest segment.
    pub fn move_into_committed_table<E: ChallengeField>(&self, logical: &mut [u64], bank_values: &[E], out: &mut [u64]) -> Result<(), PaddingError> {
        assert_eq!(out.len(), self.committed_words(), "committed table word count");
        self.check_padding(logical)?;
        self.logical.move_pieces(&self.pieces, &self.piece_range, logical, out);
        self.fill_bank_range(bank_values, 0, out);
        Ok(())
    }

    /// Whether `logical` is the tiled view the pieces are cut from: every segment's padding
    /// conforms and the words past the segments are zero.
    pub fn check_padding(&self, logical: &[u64]) -> Result<(), PaddingError> {
        assert_eq!(logical.len(), self.logical.words(), "the logical table");
        if self.logical.is_tiled() {
            for (s, seg) in self.logical.segments.iter().enumerate() {
                let words = &logical[self.logical.word_range(SegId(s))];
                let ok = match self.logical.parts[s].as_slice() {
                    [axes] => seg.vars == 6 || conforms(axes, words),
                    parts => conforms_parts(parts, words),
                };
                if !ok {
                    return Err(PaddingError::Segment(SegId(s)));
                }
            }
        }
        let used = (self.logical.segments.iter().map(|s| 1u64 << s.vars).sum::<u64>() / 64) as usize;
        if logical[used..].iter().any(|&w| w != 0) {
            return Err(PaddingError::Tail);
        }
        Ok(())
    }

    /// The words `start .. start + out.len()` of what [`Self::fill_committed_table`] writes, for a
    /// table [`Self::check_padding`] accepts.
    pub fn fill_committed_range<E: ChallengeField>(&self, logical: &[u64], bank_values: &[E], start: usize, out: &mut [u64]) {
        assert_eq!(logical.len(), self.logical.words(), "the logical table");
        let stop = start + out.len();
        assert!(stop <= self.committed_words(), "a range of the committed table");
        par::for_each_chunk_mut(out, 1 << 12, |off, part| {
            let off = start + off;
            let end = off + part.len();
            let first = self.by_offset.partition_point(|&i| {
                let p = &self.pieces[i];
                ((p.offset + (1u64 << p.vars)) / 64) as usize <= off
            });
            for &i in &self.by_offset[first..] {
                let p = &self.pieces[i];
                let (ps, pe) = ((p.offset / 64) as usize, ((p.offset + (1u64 << p.vars)) / 64) as usize);
                if ps >= end {
                    break;
                }
                let src = &logical[self.logical.word_range(SegId(p.seg))];
                copy_piece_of(&self.logical.parts, p, src, ps.max(off) - ps..pe.min(end) - ps, &mut part[ps.max(off) - off..]);
            }
        });
        self.fill_bank_range(bank_values, start, out);
    }

    /// The bank's words of [`Self::fill_committed_range`].
    fn fill_bank_range<E: ChallengeField>(&self, bank_values: &[E], start: usize, out: &mut [u64]) {
        assert_eq!(bank_values.len() * E::WORDS, self.bank_words, "bank word count");
        let stop = start + out.len();
        let mut at = 0usize;
        for r in &self.bank_ranges {
            for idx in r.clone() {
                if (start..stop).contains(&idx) {
                    out[idx - start] = bank_values[at / E::WORDS].words()[at % E::WORDS].0;
                }
                at += 1;
            }
        }
        debug_assert_eq!(at, self.bank_words);
    }
}

impl ClaimView for ReservedLayout {
    fn claim_vars(&self) -> usize {
        self.logical.bit_vars
    }

    fn committed_vars(&self) -> usize {
        self.committed_vars
    }

    fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
        assert_eq!(z.len(), self.logical.bit_vars, "a logical table point");
        terms_of(&self.logical.segments, &self.logical.parts, &self.pieces, &self.piece_range, self.committed_vars, z)
    }

    /// Always tiled: its claims' terms are the placed pieces ([`shape_words_of`]).
    fn shape_words(&self) -> Vec<u64> {
        let l = &self.logical;
        shape_words_of(true, l.bit_vars, self.committed_vars, &l.segments, &l.parts, &self.pieces, &self.piece_range)
    }
}

/// Whether the words of a segment with these axes (least significant first) are zero in every
/// zero padding and repeat entry `live` of every repeat axis.
fn conforms(axes: &[Axis], words: &[u64]) -> bool {
    let Some((top, lower)) = axes.split_last() else { return true };
    let sub = words.len() >> top.vars;
    let block = |e: usize| &words[e * sub..(e + 1) * sub];
    let holds = |e: usize| {
        let data = match top.pad {
            Pad::Zero => e < top.live,
            Pad::Repeat => e <= top.live,
            Pad::Only => e == top.live,
        };
        if data {
            conforms(lower, block(e))
        } else if top.pad == Pad::Repeat {
            block(e) == block(top.live)
        } else {
            block(e).iter().all(|&w| w == 0)
        }
    };
    // Tasks of `2^14` words and more: the axes below the top one are checked on the thread that has the block.
    let entries = 1usize << top.vars;
    par::fold_range(entries, ((1 << 14) / sub.max(1)).max(1), || true, |ok, e| ok && holds(e), |a, b| a && b)
}

/// [`conforms`] for a segment of several parts: a word no part covers is zero, and a word a part
/// reads from a padding instance is that instance's word.
fn conforms_parts(parts: &[Vec<Axis>], words: &[u64]) -> bool {
    // The word whose value word `i` must have under these axes, if they cover it.
    let source = |axes: &[Axis], i: usize| -> Option<usize> {
        let (mut rest, mut src, mut shift) = (i, 0usize, 0usize);
        for a in axes {
            let mut e = rest & ((1 << a.vars) - 1);
            rest >>= a.vars;
            match a.pad {
                Pad::Zero if e >= a.live => return None,
                Pad::Only if e != a.live => return None,
                Pad::Repeat if e > a.live => e = a.live,
                _ => {}
            }
            src |= e << shift;
            shift += a.vars;
        }
        Some(src)
    };
    let holds = |i: usize| match parts.iter().find_map(|axes| source(axes, i)) {
        Some(src) => words[i] == words[src],
        None => words[i] == 0,
    };
    const RUN: usize = 1 << 12;
    let run = |r: usize| (r * RUN..((r + 1) * RUN).min(words.len())).all(holds);
    par::fold_range(words.len().div_ceil(RUN), 4, || true, |ok, r| ok && run(r), |a, b| a && b)
}

/// One pure product term of `Layout::pure_tiling_pieces` over `n = claim_vars + committed_vars`
/// binary variables (`z` in `0..claim_vars`, `r` in `claim_vars..n`). Every variable appears in at
/// most one entry across `fixed_bits` and `paired_bits`; omitted variables are unconstrained (`1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct PureTilingPiece {
    pub(crate) fixed_bits: Vec<(usize, bool)>,
    pub(crate) paired_bits: Vec<(usize, usize)>,
}

impl ClaimView for Layout {
    fn claim_vars(&self) -> usize {
        self.bit_vars
    }

    fn committed_vars(&self) -> usize {
        self.committed_vars
    }

    fn terms<E: ChallengeField>(&self, z: &[E]) -> Vec<Term<E>> {
        Layout::terms(self, z)
    }

    /// [`shape_words_of`] of the layout.
    fn shape_words(&self) -> Vec<u64> {
        shape_words_of(self.is_tiled(), self.bit_vars, self.committed_vars, &self.segments, &self.parts, &self.pieces, &self.piece_range)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::rng::XofRng;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn indexed_segments_keep_stable_packing_and_descriptor_order() {
        let names: Vec<_> = (0..1024).map(|i| format!("s{i:04}")).collect();
        let mut inputs: Vec<_> = names.iter().enumerate().map(|(i, n)| (n.as_str(), 6 + (17 * i % 11))).collect();
        let layout = Layout::new(&inputs).unwrap();
        let mut order: Vec<_> = (0..inputs.len()).collect();
        order.sort_by_key(|&i| core::cmp::Reverse(inputs[i].1));
        let mut offsets = vec![0u64; inputs.len()];
        let mut used = 0;
        for i in order {
            offsets[i] = used;
            used += 1u64 << inputs[i].1;
        }
        let mut words = vec![table_vars(used) as u64, inputs.len() as u64];
        for (i, &(name, width)) in inputs.iter().enumerate() {
            assert_eq!(layout.id(name), Some(SegId(i)));
            let mut bytes = [0; 8];
            bytes[..name.len()].copy_from_slice(name.as_bytes());
            words.extend([name.len() as u64, u64::from_le_bytes(bytes), width as u64, offsets[i]]);
        }
        words.push(0);
        assert_eq!(layout.descriptor_words(), words);
        assert_eq!(layout.id("missing"), None);
        inputs.push(inputs[0]);
        assert_eq!(Layout::new(&inputs), Err(LayoutError::DuplicateName));
        let (tiled, _) = sample();
        for (i, segment) in tiled.segments().iter().enumerate() {
            assert_eq!(tiled.id(&segment.name), Some(SegId(i)));
        }
        let mut sorted: Vec<_> = (0..tiled.pieces.len()).collect();
        sorted.sort_by_key(|&i| core::cmp::Reverse(tiled.pieces[i].vars));
        assert_eq!(tiled.by_offset, sorted);
    }

    #[test]
    fn segments_are_aligned_and_disjoint() {
        let l = Layout::new(&[("a", 7), ("b", 12), ("c", 6), ("d", 12)]).unwrap();
        assert_eq!(l.bit_vars(), 14);
        assert!(!l.is_tiled());
        assert_eq!(l.committed_vars(), l.bit_vars());
        let mut used = vec![false; 1 << l.bit_vars()];
        for s in l.segments() {
            assert_eq!(s.offset % (1 << s.vars), 0);
            for p in s.offset..s.offset + (1 << s.vars) {
                assert!(!core::mem::replace(&mut used[p], true));
            }
        }
        assert_eq!(Layout::new(&[("a", 5)]), Err(LayoutError::Size));
        assert_eq!(Layout::new(&[("a", 6), ("a", 6)]), Err(LayoutError::DuplicateName));
        assert_eq!(Layout::tiled(&[("a", &[Axis::zero(3, 9)])]), Err(LayoutError::Axis));
        assert_eq!(Layout::tiled(&[("a", &[Axis::zero(3, 0)])]), Err(LayoutError::Axis));
        assert_eq!(Layout::tiled(&[("a", &[Axis::whole(0)])]), Err(LayoutError::Axis));
        // Whole axes cut nothing: the same layout as by sizes, committed as is.
        let w = Layout::tiled(&[("a", &[Axis::whole(1)]), ("b", &[Axis::whole(6)]), ("c", &[]), ("d", &[Axis::whole(6)])]).unwrap();
        assert_eq!(w, l);
        assert_eq!(w.descriptor(), l.descriptor());
        assert_eq!(w.descriptor_words(), l.descriptor_words());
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
            assert_eq!(l.terms(&l.lift(id, &z)), vec![Term::eq(BinExt::ONE, &l.lift(id, &z))]);
        }
    }

    #[test]
    fn prefix_weight_is_the_sum_of_eq_below_n() {
        let mut rng = XofRng::from_seed([3; 32]);
        for len in 0..6 {
            let z: Vec<BinExt> = (0..len).map(|_| rand_ext(&mut rng)).collect();
            for n in 0..=(1usize << len) + 3 {
                let want = (0..n.min(1 << len) as u64).fold(BinExt::ZERO, |acc, l| acc ^ eq_bits(&z, l));
                assert_eq!(prefix_weight(&z, n), want, "len {len} n {n}");
            }
        }
    }

    /// A layout of a region-like segment (words 52 of 64, lanes 9 of 16 repeating), a
    /// pointer-like one (ports 3 of 4, lanes 5 of 8 repeating), an arena (words 100 of 128), a
    /// sponge-like one (rows 25 of 32, instances 3 of 4 repeating, two halves) and a whole one.
    fn sample() -> (Layout, Vec<u64>) {
        let l = Layout::tiled(&[
            ("region", &[Axis::zero(6, 52), Axis::repeat(4, 9)]),
            ("ptr", &[Axis::zero(2, 3), Axis::repeat(3, 5)]),
            ("arena", &[Axis::zero(7, 100)]),
            ("sponge", &[Axis::zero(5, 25), Axis::repeat(2, 3), Axis::whole(1)]),
            ("entry", &[Axis::whole(3)]),
        ])
        .unwrap();
        let mut words = vec![0u64; l.words()];
        for s in 0..l.segments().len() {
            let axes = l.axes(SegId(s)).to_vec();
            let range = l.word_range(SegId(s));
            for w in 0..range.len() {
                // Entry of each axis, a repeat axis past `live` reading entry `live`.
                let (mut rest, mut src, mut shift, mut zero) = (w, 0usize, 0usize, false);
                for a in &axes {
                    let mut e = rest & ((1 << a.vars) - 1);
                    rest >>= a.vars;
                    if e >= a.live {
                        match a.pad {
                            Pad::Zero => zero = true,
                            Pad::Repeat => e = a.live,
                            Pad::Only => zero = e != a.live,
                        }
                    }
                    src |= e << shift;
                    shift += a.vars;
                }
                if !zero {
                    words[range.start + w] = ((src as u64) ^ ((s as u64) << 40)).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
                }
            }
        }
        (l, words)
    }

    #[test]
    fn tiled_claims_recompose_every_segment_and_read_zero_padding() {
        let (l, words) = sample();
        assert!(l.is_tiled());
        assert!(l.committed_vars() < l.bit_vars(), "the dense table is smaller: 2^{} of 2^{}", l.committed_vars(), l.bit_vars());
        let dense = l.committed_table(&words).unwrap().expect("tiled");
        let mut rng = XofRng::from_seed([5; 32]);
        let check = |words: &[u64], dense: &[u64], z: &[BinExt]| {
            let via = l.terms(z).iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(dense));
            assert_eq!(mle_eval_bits(words, z), via);
        };
        for s in 0..l.segments().len() {
            for _ in 0..3 {
                let z: Vec<BinExt> = (0..l.segment(SegId(s)).vars).map(|_| rand_ext(&mut rng)).collect();
                check(&words, &dense, &l.lift(SegId(s), &z));
            }
            // A Boolean point inside a padding instance, and a sub-cube claim.
            let z: Vec<BinExt> = (0..l.segment(SegId(s)).vars).map(|i| BinExt::from_bit(i % 3 == 1)).collect();
            check(&words, &dense, &l.lift(SegId(s), &z));
            let half: Vec<BinExt> = (0..l.segment(SegId(s)).vars - 1).map(|_| rand_ext(&mut rng)).collect();
            check(&words, &dense, &l.lift_sub(SegId(s), &half, 1));
        }
        // A point of the whole table: every segment's terms, and zero past the last segment.
        let z: Vec<BinExt> = (0..l.bit_vars()).map(|_| rand_ext(&mut rng)).collect();
        check(&words, &dense, &z);

        // Padding that is not zero, or a padding lane that is not the padding instance, is refused.
        let region = l.word_range(SegId(0));
        let mut bad = words.clone();
        bad[region.start + 60] ^= 1;
        assert_eq!(l.committed_table(&bad), Err(PaddingError::Segment(SegId(0))));
        let mut bad = words.clone();
        bad[region.start + 64 * 15 + 3] ^= 4;
        assert_eq!(l.committed_table(&bad), Err(PaddingError::Segment(SegId(0))));
        let mut bad = words.clone();
        *bad.last_mut().unwrap() = 1;
        assert_eq!(l.committed_table(&bad), Err(PaddingError::Tail));
        // A bit flipped in a piece changes its segment's claims.
        let mut flipped = dense.clone();
        flipped[3] ^= 1 << 9;
        let z = l.lift(SegId(0), &(0..l.segment(SegId(0)).vars).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>());
        let at = |d: &[u64]| l.terms(&z).iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(d));
        assert_ne!(at(&flipped), at(&dense));
    }

    /// The teeth of the weights: a copy cover weighted by `prefix` instead of `1 + prefix`, or a
    /// piece read at another selector, gives a wrong value.
    #[test]
    fn misweighted_or_misplaced_pieces_give_wrong_values() {
        let (l, words) = sample();
        let dense = l.committed_table(&words).unwrap().unwrap();
        let mut rng = XofRng::from_seed([9; 32]);
        let z = l.lift(SegId(0), &(0..l.segment(SegId(0)).vars).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>());
        let want = mle_eval_bits(&words, &z);
        let terms = l.terms(&z);
        let value = |ts: &[Term]| ts.iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(&dense));
        assert_eq!(value(&terms), want);
        // The repeat pieces are the ones whose lane coordinates are not in the point.
        let region = &l.pieces[l.piece_range[0].clone()];
        let rep = region.iter().position(|p| matches!(p.covers[1], Cover::Repeat { .. })).unwrap();
        let zs = &z[..l.segment(SegId(0)).vars];
        let za = &zs[12..16];
        let mut wrong = terms.clone();
        wrong[rep].coef = wrong[rep].coef * (BinExt::ONE ^ prefix_weight(za, 9)).inverse() * prefix_weight(za, 9);
        assert_ne!(value(&wrong), want);
        let mut moved = terms.clone();
        let last = moved[0].point.len() - 1;
        moved[0].point[last] ^= BinExt::ONE;
        assert_ne!(value(&moved), want);
    }

    /// A segment of two parts, as a region with field rows is laid out: lanes of 128 words whose
    /// body is words `0 .. 37` and whose slot block is words `64 .. 128` (block 1 of 2), 8 slots of
    /// 8 words of which the first 6 slots and the first 5 words of a slot hold data; 5 lanes of 8,
    /// the padding lane repeated. Beside it an arena of one part. The words are written from this
    /// description, not from the axes.
    fn parts_sample() -> (Layout, Vec<u64>) {
        let body = [Axis::zero(7, 37), Axis::repeat(3, 5)];
        let slots = [Axis::zero(3, 5), Axis::zero(3, 6), Axis::only(1, 1), Axis::repeat(3, 5)];
        let arena = [Axis::zero(7, 100)];
        let l = Layout::tiled_parts(&[("region", &[&body[..], &slots[..]]), ("arena", &[&arena[..]])]).unwrap();
        let mut words = vec![0u64; l.words()];
        let datum = |i: usize, tag: u64| ((i as u64) ^ (tag << 40)).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
        let region = l.word_range(SegId(0)).start;
        for lane in 0..8 {
            for w in 0..128 {
                if parts_live(w) {
                    words[region + lane * 128 + w] = datum(lane.min(5) * 128 + w, 7);
                }
            }
        }
        let arena = l.word_range(SegId(1)).start;
        for w in 0..100 {
            words[arena + w] = datum(w, 9);
        }
        (l, words)
    }

    /// Whether word `w` of a lane of [`parts_sample`] holds data.
    fn parts_live(w: usize) -> bool {
        w < 37 || (w >= 64 && (w - 64) / 8 < 6 && (w - 64) % 8 < 5)
    }

    #[test]
    fn moving_tiled_segments_preserves_every_packed_word() {
        for (layout, mut logical) in [sample(), parts_sample()] {
            let expected = layout.committed_table(&logical).unwrap().expect("tiled");
            assert!(expected.iter().any(|&v| v != 0));
            let mut packed = vec![0; layout.committed_words()];
            layout.move_tiled_into(&mut logical, &mut packed);
            assert_eq!(packed, expected);
            assert!(logical.iter().all(|&v| v == 0));
        }
    }

    #[test]
    fn a_lane_of_two_parts_commits_its_live_words_and_recomposes() {
        let (l, words) = parts_sample();
        // 37 body words and 6 slots of 5 words, in 5 lanes and the padding lane; the arena's 100.
        assert_eq!(l.committed_data_bits(), 64 * ((37 + 6 * 5) * 6 + 100));
        assert_eq!((l.segment_data_bits(SegId(0)), l.segment_data_bits(SegId(1))), (64 * (37 + 6 * 5) * 6, 64 * 100));
        // The body: the digits of 37 by the lanes' covers (the digits of 5, and the copy). The
        // slots: the digits of 5, of 6, the block, by the lanes' covers.
        assert_eq!(l.segment_pieces(SegId(0)), 3 * 3 + 2 * 2 * 3);
        assert_eq!((l.bit_vars(), l.committed_vars()), (17, 15));
        // The same lanes as one prefix of words commit the gap, the tails and the unused slots.
        let prefix = Layout::tiled(&[("region", &[Axis::whole(7), Axis::repeat(3, 5)]), ("arena", &[Axis::zero(7, 100)])]).unwrap();
        assert_eq!((prefix.committed_data_bits(), prefix.committed_vars()), (64 * (128 * 6 + 100), 16));

        let dense = l.committed_table(&words).unwrap().expect("tiled");
        let via = |dense: &[u64], z: &[BinExt]| l.terms(z).iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(dense));
        let mut rng = XofRng::from_seed([11; 32]);
        for s in 0..2 {
            for _ in 0..3 {
                let z = l.lift(SegId(s), &(0..l.segment(SegId(s)).vars).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>());
                assert_eq!(via(&dense, &z), mle_eval_bits(&words, &z));
            }
            let half: Vec<BinExt> = (0..l.segment(SegId(s)).vars - 1).map(|_| rand_ext(&mut rng)).collect();
            let z = l.lift_sub(SegId(s), &half, 1);
            assert_eq!(via(&dense, &z), mle_eval_bits(&words, &z));
        }
        let z: Vec<BinExt> = (0..l.bit_vars()).map(|_| rand_ext(&mut rng)).collect();
        assert_eq!(via(&dense, &z), mle_eval_bits(&words, &z));
        // Positions one at a time: the body's ends, the gap, a slot's limbs and tail, the last
        // live slot and the first unused one, the lane's last word; live lanes and padding lanes.
        let region = l.word_range(SegId(0)).start;
        let noise: Vec<u64> = (0..dense.len()).map(|_| rng.next_u64() | 1).collect();
        for lane in [0, 4, 5, 6, 7] {
            for w in [0, 36, 37, 63, 64, 68, 69, 71, 64 + 8 * 5 + 4, 64 + 8 * 6, 127] {
                for bit in [0, 23, 63] {
                    let index = (lane << 13) | (w << 6) | bit;
                    let z = l.lift(SegId(0), &(0..16).map(|i| BinExt::from_bit((index >> i) & 1 == 1)).collect::<Vec<_>>());
                    let stored = words[region + lane * 128 + w];
                    assert_eq!(via(&dense, &z), BinExt::from_bit((stored >> bit) & 1 == 1), "lane {lane} word {w} bit {bit}");
                    assert!(parts_live(w) || stored == 0);
                    // A word no part covers reads zero whatever is committed.
                    if !parts_live(w) {
                        assert_eq!(via(&noise, &z), BinExt::ZERO, "lane {lane} word {w} bit {bit}");
                    }
                }
            }
        }

        // What the parts do not cover is not committed: a set bit in the gap, in a slot's tail or
        // in an unused slot is refused, and so is a padding lane that is not the padding instance,
        // in the body or in a slot. A changed live word is another table, and is committed.
        let with = |lane: usize, w: usize| {
            let mut t = words.clone();
            t[region + lane * 128 + w] ^= 1 << 17;
            l.committed_table(&t).map(|d| d.is_some())
        };
        for (lane, w) in [(0, 37), (2, 63), (1, 64 + 5), (3, 64 + 8 * 2 + 7), (0, 64 + 8 * 6), (4, 127), (6, 3), (7, 64 + 8 + 2), (5, 3)] {
            assert_eq!(with(lane, w), Err(PaddingError::Segment(SegId(0))), "lane {lane} word {w}");
        }
        for (lane, w) in [(0, 36), (4, 64 + 8 * 5 + 4)] {
            assert_eq!(with(lane, w), Ok(true), "lane {lane} word {w}");
        }
        // A bit of the dense table is a bit of the view.
        let mut flipped = dense.clone();
        flipped[5] ^= 1 << 9;
        let z = l.lift(SegId(0), &(0..16).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>());
        assert_ne!(via(&flipped, &z), via(&dense, &z));
    }

    /// The tooth of the block's weight: the slot part read as block 0 of the lane (where the body
    /// is) gives a wrong value.
    #[test]
    fn a_slot_block_read_at_another_block_gives_a_wrong_value() {
        let (l, words) = parts_sample();
        let dense = l.committed_table(&words).unwrap().unwrap();
        let mut rng = XofRng::from_seed([13; 32]);
        let z = l.lift(SegId(0), &(0..16).map(|_| rand_ext(&mut rng)).collect::<Vec<_>>());
        let want = mle_eval_bits(&words, &z);
        let terms = l.terms(&z);
        let value = |ts: &[Term]| ts.iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(&dense));
        assert_eq!(value(&terms), want);
        let region = &l.pieces[l.piece_range[0].clone()];
        assert_eq!(terms.len(), region.len(), "a lifted point has the terms of its segment's pieces");
        // The block's coordinate is the top word variable: `eq(z, 1) = z`, `eq(z, 0) = 1 + z`.
        let zb = z[6 + 6];
        let mut wrong = terms.clone();
        for (t, p) in wrong.iter_mut().zip(region) {
            if p.part == 1 {
                t.coef = t.coef * zb.inverse() * (BinExt::ONE ^ zb);
            }
        }
        assert_ne!(value(&wrong), want);
    }

    #[test]
    fn parts_must_be_shown_disjoint_and_one_part_is_the_plain_layout() {
        let lanes = Axis::repeat(3, 5);
        let slots = [Axis::zero(3, 5), Axis::zero(3, 6), Axis::only(1, 1), lanes];
        let with_body = |words: usize| Layout::tiled_parts(&[("region", &[&[Axis::zero(7, words), lanes][..], &slots[..]])]);
        assert!(with_body(64).is_ok(), "a body up to the block");
        assert_eq!(with_body(65), Err(LayoutError::Parts), "a body that reaches into the block");
        assert_eq!(Layout::tiled_parts(&[("region", &[&slots[..], &slots[..]])]), Err(LayoutError::Parts), "a part twice");
        // Parts whose lanes differ share no upper axis, so their ranges are whole and meet.
        assert_eq!(Layout::tiled_parts(&[("region", &[&[Axis::zero(7, 37), Axis::repeat(3, 4)][..], &slots[..]])]), Err(LayoutError::Parts));
        assert_eq!(Layout::tiled_parts(&[("region", &[&[Axis::zero(6, 37), lanes][..], &slots[..]])]), Err(LayoutError::Parts), "parts of two sizes");
        assert_eq!(Layout::tiled_parts(&[("region", &[])]), Err(LayoutError::Parts), "no part");
        assert_eq!(Layout::tiled_parts(&[("a", &[&[Axis::only(1, 2)][..]])]), Err(LayoutError::Axis), "the one entry is an entry");

        // One part is the plain tiled layout: the same pieces and the same descriptor bytes.
        let axes = [Axis::zero(6, 52), Axis::repeat(4, 9)];
        let one = Layout::tiled_parts(&[("region", &[&axes[..]])]).unwrap();
        let plain = Layout::tiled(&[("region", &axes)]).unwrap();
        assert_eq!(one, plain);
        assert_eq!(one.descriptor(), plain.descriptor());
        assert_eq!(one.descriptor_words(), plain.descriptor_words());
        // A second part is bound: the descriptor differs from the body's alone.
        let body = Layout::tiled(&[("region", &[Axis::zero(7, 37), lanes])]).unwrap();
        let both = with_body(37).unwrap();
        assert_eq!((body.bit_vars(), body.segment(SegId(0))), (both.bit_vars(), both.segment(SegId(0))));
        assert_ne!(body.descriptor(), both.descriptor());
        assert_ne!(body.descriptor_words(), both.descriptor_words());
        // `Pad::Zero`, `Pad::Repeat`, and `Pad::Only` produce pairwise distinct descriptor words.
        let pz = Layout::tiled(&[("s", &[Axis::zero(3, 5)])]).unwrap();
        let pr = Layout::tiled(&[("s", &[Axis::repeat(3, 5)])]).unwrap();
        let po = Layout::tiled(&[("s", &[Axis::only(3, 5)])]).unwrap();
        assert_ne!(pz.descriptor_words(), pr.descriptor_words());
        assert_ne!(pz.descriptor_words(), po.descriptor_words());
        assert_ne!(pr.descriptor_words(), po.descriptor_words());
    }

    #[test]
    fn reserved_layout_places_untiled_tiled_multipart_and_bank_outside_reserved() {
        use dsig_binfield::pcs::uniform::UniformPlan;
        use dsig_binfield::BinTarget;

        // 1. Tiled + multi-part + large segment (exceeding one row) + bank in row 0.
        let plan = UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap();
        let reserved = plan.reserved_blocks();
        let lanes = Axis::repeat(3, 5);
        let slots = [Axis::zero(3, 5), Axis::zero(3, 6), Axis::only(1, 1), lanes];
        let body = [Axis::zero(7, 37), lanes];
        // A segment of 2^15 bits = 512 words > 256 words/row: must split cleanly across data rows!
        let layout = Layout::tiled_parts(&[
            ("big", &[&[Axis::whole(9)][..]]),
            ("field_reg", &[&body[..], &slots[..]]),
            ("one_word", &[&[][..]]),
        ])
        .unwrap();
        let num_masks = 40usize;
        let rl = layout
            .place_with_reserved(plan.params.bit_vars, &reserved, 5 * num_masks, 1usize << plan.pad_bits)
            .unwrap();

        // Bank starts right after row 0's pad block (`1 << pad_bits`).
        assert_eq!(rl.bank_ranges()[0].start, 1usize << plan.pad_bits);
        // Every piece word and bank word is disjoint from `reserved`, from each other, and aligned.
        let total_words = rl.committed_words();
        let mut owner = vec![0u8; total_words]; // 1 = reserved, 2 = bank, 3 = piece
        for &(start, len) in &reserved {
            for w in start..start + len {
                assert_eq!(core::mem::replace(&mut owner[w], 1), 0);
            }
        }
        for k in 0..5 * num_masks {
            let idx = rl.bank_word_index(k);
            assert!(!plan.is_uniform(idx));
            assert_eq!(core::mem::replace(&mut owner[idx], 2), 0);
        }
        for p in &rl.pieces {
            assert_eq!(p.offset % (1u64 << p.vars), 0, "piece aligned");
            let ws = (p.offset / 64) as usize;
            let we = ((p.offset + (1u64 << p.vars)) / 64) as usize;
            for w in ws..we {
                assert!(!plan.is_uniform(w));
                assert_eq!(core::mem::replace(&mut owner[w], 3), 0);
            }
        }

        // Fill logical table conforming to tiling + bank values + uniform noise in reserved blocks.
        let mut rng = XofRng::from_seed([0x2B; 32]);
        let mut logical = vec![0u64; layout.words()];
        for w in &mut logical[layout.word_range(layout.id("big").unwrap())] {
            *w = rng.next_u64();
        }
        logical[layout.word_range(layout.id("one_word").unwrap())][0] = rng.next_u64();
        {
            let seg = &mut logical[layout.word_range(layout.id("field_reg").unwrap())];
            for l in 0..6 {
                let lane = &mut seg[l * 128..(l + 1) * 128];
                for w in &mut lane[..37] {
                    *w = rng.next_u64();
                }
                for s in 0..6 {
                    for limb in 0..5 {
                        lane[64 + 8 * s + limb] = rng.next_u64();
                    }
                }
            }
            let pad = seg[5 * 128..6 * 128].to_vec();
            for l in 6..8 {
                seg[l * 128..(l + 1) * 128].copy_from_slice(&pad);
            }
        }
        let bank: Vec<BinExt> = (0..num_masks).map(|_| rand_ext(&mut rng)).collect();
        let mut committed = vec![0u64; total_words];
        for &(start, len) in &reserved {
            for w in &mut committed[start..start + len] {
                *w = rng.next_u64();
            }
        }
        rl.fill_committed_table(&logical, &bank, &mut committed).unwrap();
        // Verify bank limbs were written to the exact `bank_word_index` positions.
        for (slot, &val) in bank.iter().enumerate() {
            for limb in 0..5 {
                assert_eq!(committed[rl.bank_word_index(5 * slot + limb)], val.0[limb].0);
            }
        }
        // Verify `mle_eval_bits(logical, z) == sum_k term.eval(committed)` at random logical points!
        for _ in 0..4 {
            let z: Vec<BinExt> = (0..layout.bit_vars()).map(|_| rand_ext(&mut rng)).collect();
            let got = rl.terms(&z).iter().fold(BinExt::ZERO, |acc, t| acc ^ t.eval(&committed));
            assert_eq!(got, mle_eval_bits(&logical, &z));
        }

        // 2. Bank spillover across multiple data rows when `bank_words` exceeds row 0's free words.
        let tiny = Layout::new(&[("a", 8)]).unwrap();
        let big_bank = 300usize; // 1500 words > 128 free words/row at bit_vars = 19 (spills across 12 rows!)
        let rl_spill = tiny
            .place_with_reserved(plan.params.bit_vars, &reserved, 5 * big_bank, 1usize << plan.pad_bits)
            .unwrap();
        assert!(rl_spill.bank_ranges().len() > 1);
        for k in 0..5 * big_bank {
            assert!(!plan.is_uniform(rl_spill.bank_word_index(k)));
        }
        // Exceeding total free capacity fails cleanly with `LayoutError::Size`.
        assert_eq!(
            tiny.place_with_reserved(plan.params.bit_vars, &reserved, plan.data_words() + 1, 1usize << plan.pad_bits),
            Err(LayoutError::Size)
        );
    }
}
