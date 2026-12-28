//! A verified leaf's rows and carry ([`Start::Verified`]).
//!
//! A Machine leaf installs the transcript and ring switch in [`crate::machine_leaf`].
//! Its carry states a fold or the expanded key's weight. The emitted piece below is the
//! other receiver and has its own layout.
//!
//! The emitted receiver uses the `leafrows` segment for a flat proof's recorded
//! piece (`Dsig.Sheetpan.TraceRows.rowsOf` of each receiver's recording, with its check rows and
//! the zero row, laid out by `Dsig.Verifier.LeafLay`): slot `k` of the segment is words
//! `8k .. 8k + 4` (`LeafLay.limbs`; the Gates rows read it at lane `k / 512`, slot `k % 512`). The
//! received values and challenges of the proof are written into their slots before the rows are
//! installed; a row naming its destination then defines that cell. What a table on which these
//! rows hold says about the flat proof is `Dsig.Verifier.LeafSound` (`wordKey_leaf` for the
//! word-rows-only key). The wiring's rows (`leaf-rows wiring`) record `WiringCDefer.receiveD`: block
//! 0's check reads its weight from a slot (`WiringCDeferRows.wiringD_leaf`), the carried value.
//!
//! The leaf's carry is written by `Dsig.Sheetpan.Carry.template` over `[leafrows, leafconst]`
//! (`CycleVerified.carry_claim`: statement word `carryAt + 5i + j` is word `j` of carry slot `i`'s
//! source): the recorded point's coordinates from their challenge slots or constant bits, the
//! value from its slot (the deferred weight the rows read, so the carry is the receiver's own),
//! the third selector one and the tree selectors the bits of the deferred map's index
//! (`SlotLeaf.selects_slot`), the mix and the unused coordinates zero. The leaf registers
//! `Leaf.template` at line width 0 (`CycleVerified.base_verified`), so nothing else writes them.
use super::Form;
use super::super::proof_leaf::{self, ProofLeaf, Segments, Streams};
use crate::structured::RowBinExtRegion;
use crate::lean_piece::{CARRY, Template};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::Layout;

use super::super::super::work::Start;

/// The segment of the rows.
pub(crate) const SEGMENT: &str = "leafrows";
/// The second segment of a whole proof's rows, where they need one.
pub(crate) const MORE: &str = "leafmore";
/// The constant segment of the carry piece: sixteen one-word lanes, zero in slot 0 and one in
/// slot 1 (`Carry.constT`).
pub(crate) const CONSTS: &str = "leafconst";
pub(crate) const CONST_VARS: usize = 10;
const CONST_LANES_VARS: u64 = 4;
/// Words of a slot (`LeafLay.limbs` reads five of them).
const SLOT_WORDS: usize = 8;

/// A coordinate of the recorded point: a slot of `leafrows` (a challenge the flat proof drew), or
/// a constant bit (a block's selector bits, `WiringC.Focus`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Coord {
    Slot(usize),
    Bit(bool),
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Rows {
    Piece { bytes: Vec<u8>, params: Vec<u64> },
    Machine { header: Vec<u64>, expanded: Option<crate::machine_leaf::Plan> },
    /// The whole verifier of a transparent proof. It defers nothing.
    Proof(std::sync::Arc<ProofLeaf>),
}

/// What a verified leaf's key fixes: the receiver over `leafrows`, where
/// the recorded point and the carried value sit, and which deferred map the carry claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recorded {
    rows: Rows,
    /// Variables of the `leafrows` segment: `9` bits a slot, so `2^(vars - 9)` slots.
    vars: usize,
    /// The recorded point's coordinates, in the order the deferred map reads them.
    point: Vec<Coord>,
    /// The slot of the carried value.
    value: usize,
    /// The deferred map the carry claims (`Deferred::index`).
    pub(super) flat: usize,
}

impl Recorded {
    /// The recorded rows `rows` (an `.spg` of one row region, `leaf-rows`) at parameters
    /// `params`, whose carry claims deferred map `flat` at `point` with the value in slot
    /// `value`. The `leafrows` segment has the region's variables.
    pub fn new(rows: Vec<u8>, params: Vec<u64>, point: Vec<Coord>, value: usize, flat: usize) -> Result<Self, String> {
        let vars = Template::decode(&rows)?
            .piece(&params)?
            .region_segment_vars()
            .ok_or("the recorded rows are not one row region")?;
        let slots = 1usize << (vars - 9);
        let past = |s: usize| s >= slots;
        if past(value) || point.iter().any(|c| matches!(*c, Coord::Slot(s) if past(s))) {
            return Err("a recorded slot past the leaf rows segment".into());
        }
        Ok(Self { rows: Rows::Piece { bytes: rows, params }, vars, point, value, flat })
    }

    pub(crate) fn machine(
        header: Vec<u64>,
        expanded: Option<crate::machine_leaf::Plan>,
        vars: usize,
        point: Vec<Coord>,
        value: usize,
    ) -> Self {
        Self { rows: Rows::Machine { header, expanded }, vars, point, value, flat: 0 }
    }

    /// The leaf that checks a whole proof of one shape, from the two files `PanZk.Zkvm.CycleLeafEmit` writes of it.
    pub fn proof(piece: Vec<u8>, schedule: &[u8]) -> Result<Self, String> {
        let leaf = ProofLeaf::decode(piece, schedule)?;
        Ok(Self { rows: Rows::Proof(std::sync::Arc::new(leaf)), vars: proof_leaf::VARS, point: vec![], value: 0, flat: 0 })
    }

    /// Whether the leaf carries a claim on a deferred map.
    pub(super) fn defers(&self) -> bool {
        !matches!(self.rows, Rows::Proof(_))
    }

    /// Opening hashes placed between the leaf transcript and Work.Base.
    pub(super) fn path_rows(&self) -> usize {
        match &self.rows {
            Rows::Machine { expanded: Some(_), .. } => crate::machine_leaf::PATH_ROWS,
            Rows::Proof(leaf) => leaf.instances,
            _ => 0,
        }
    }

    /// Variables of the `leafrows` segment.
    pub fn vars(&self) -> usize {
        self.vars
    }
}

/// The segments of a registration's leaf rows, which every key of it carries: `leafrows` with its variables and, for a whole proof
/// that needs it, the second.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Room {
    vars: usize,
    more: bool,
}

impl Room {
    pub fn segments(self) -> impl Iterator<Item = (&'static str, usize)> {
        [(SEGMENT, self.vars), (CONSTS, CONST_VARS)].into_iter().chain(self.more.then_some((MORE, proof_leaf::MORE_VARS)))
    }
}

/// The room of a registration whose leaf is verified.
pub(crate) fn room(start: &Start) -> Option<Room> {
    match start {
        Start::Verified(r) => Some(Room { vars: r.vars, more: matches!(&r.rows, Rows::Proof(leaf) if leaf.more) }),
        _ => None,
    }
}

/// What a verified leaf is made from.
#[derive(Clone, Copy)]
pub(super) enum Values<'a> {
    /// The recorded values, each at its slot of the rows' segment.
    Slots(&'a [(usize, E)]),
    /// The streams of a whole proof.
    Proof(&'a Streams),
}

impl<'a> Values<'a> {
    fn slots(values: Option<Self>) -> Result<&'a [(usize, E)], String> {
        match values {
            None => Ok(&[]),
            Some(Self::Slots(v)) => Ok(v),
            Some(Self::Proof(_)) => Err("this leaf is made from recorded values".into()),
        }
    }

    fn streams(values: Option<Self>) -> Result<Option<&'a Streams>, String> {
        match values {
            None => Ok(None),
            Some(Self::Proof(s)) => Ok(Some(s)),
            Some(Self::Slots(_)) => Err("this leaf is made from a proof's streams".into()),
        }
    }
}

fn assign(w: &mut [u64], values: &[(usize, E)]) -> Result<(), String> {
    for &(slot, x) in values {
        if slot >= w.len() / SLOT_WORDS {
            return Err("a recorded slot past the leaf rows segment".into());
        }
        RowBinExtRegion::write_slot(w, 0, slot, 0, x);
    }
    Ok(())
}

/// Machine shares the Base Keccak segment. Extend its tape before compilation.
#[allow(clippy::too_many_arguments)]
pub(super) fn transcript(
    layout: &Layout,
    rec: &Recorded,
    values: Option<Values<'_>>,
    program: &super::Program,
    state: Option<&[u64]>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    tape: &mut super::TranscriptRecorder,
    dst: &mut Vec<super::SqueezeDstSpan>,
) -> Result<(), String> {
    let seg = layout.id(SEGMENT).ok_or("no leaf rows segment")?;
    let header = match &rec.rows {
        Rows::Piece { .. } => return Ok(()),
        Rows::Proof(leaf) => {
            let segs = Segments { rows: seg, more: layout.id(MORE) };
            if let Some(streams) = Values::streams(values)? {
                leaf.assign(layout, segs, streams, words)?;
            }
            return leaf.transcript(layout, segs, words, tape, dst);
        }
        Rows::Machine { header, .. } => header,
    };
    let w = &mut words[layout.word_range(seg)];
    assign(w, Values::slots(values)?)?;
    crate::machine_leaf::install(header, layout, program, state, seg, w, spec, tape, dst)
}

/// The single emitted piece has no transcript and installs after the work.
pub(super) fn install(
    layout: &Layout,
    rec: &Recorded,
    values: Option<Values<'_>>,
    program: &super::Program,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    if let Rows::Proof(leaf) = &rec.rows {
        use super::super::super::wrap;
        let id = |name: &str| layout.id(name).ok_or_else(|| format!("no segment {name}"));
        let (segs, tree) = (Segments { rows: id(SEGMENT)?, more: layout.id(MORE) }, id("tree")?);
        // A leaf opens no table of the cycle, so the instances of a parent's paths are its own.
        let rows = wrap::rows(layout, tree, &wrap::compact_params(layout.committed_vars())?)?;
        return leaf.install(layout, segs, [tree, id("work")?], rows.base, rows.instances, &program.ports().state_out, Values::streams(values)?, words, spec);
    }
    if let Rows::Machine { expanded: Some(plan), .. } = &rec.rows {
        use super::super::super::wrap;
        let seg = layout.id(SEGMENT).ok_or("no leaf rows segment")?;
        let tree = layout.id("tree").ok_or("no Machine tree segment")?;
        let rows = wrap::rows(layout, tree, &wrap::compact_params(layout.committed_vars())?)?;
        // Work.Base hashes the 41 output words in three blocks just below base.
        if rows.base < crate::machine_leaf::PATH_END + 41usize.div_ceil(16) {
            return Err("Machine openings overlap the leaf digest".into());
        }
        return crate::machine_leaf::expand(plan, layout, seg, words, spec);
    }
    let Rows::Piece { bytes, params } = &rec.rows else { return Ok(()) };
    let seg = layout.id(SEGMENT).ok_or("no leaf rows segment")?;
    assign(&mut words[layout.word_range(seg)], Values::slots(values)?)?;
    Template::decode(bytes)?.piece(params)?.install(layout, &[seg], words, spec)
}

/// The source of each carry slot (`Carry` parameter `tab + i`): `0` zero, `1` one, `s >= 2`
/// slot `s - 2` of `leafrows`.
fn sources(form: Form, rec: &Recorded) -> Result<Vec<u64>, String> {
    let sel2 = form.sel2().ok_or("a verified leaf claims a deferred map")?;
    if rec.point.len() > sel2.min(form.taps()) {
        return Err("the recorded point is longer than the queried coordinates".into());
    }
    let mut src = vec![0u64; super::WIDTH];
    for (i, c) in rec.point.iter().enumerate() {
        src[i] = match *c {
            Coord::Slot(slot) => slot as u64 + 2,
            Coord::Bit(b) => b as u64,
        };
    }
    src[sel2] = 1;
    src[form.lo()] = (rec.flat & 1) as u64;
    match form.hi() {
        Some(hi) => src[hi] = ((rec.flat >> 1) & 1) as u64,
        None if rec.flat > 1 => return Err("a chain has two deferred maps".into()),
        None => {}
    }
    src[super::S] = rec.value as u64 + 2;
    Ok(src)
}

/// Install the carry piece and return the carry it publishes from `carry_at`.
pub(super) fn carry(
    form: Form,
    layout: &Layout,
    rec: &Recorded,
    carry_at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Vec<E>, String> {
    let src = sources(form, rec)?;
    let (rows, consts) = (
        layout.id(SEGMENT).ok_or("no leaf rows segment")?,
        layout.id(CONSTS).ok_or("no leaf constant segment")?,
    );
    let c = &mut words[layout.word_range(consts)];
    c.fill(0);
    c[SLOT_WORDS] = 1;
    // Each carry word is published by exactly one of the piece's two publishes, in slot order
    // within each; the positions are reserved first.
    let end = carry_at + 5 * super::WIDTH;
    if spec.dynamic_positions.len() != carry_at {
        return Err("carry statement position".into());
    }
    spec.dynamic_positions.resize(end, usize::MAX);
    let mut ps = vec![CONST_LANES_VARS, carry_at as u64, 3];
    ps.extend(&src);
    static CARRY_T: std::sync::OnceLock<Result<Template, String>> = std::sync::OnceLock::new();
    crate::lean_piece::install_with(&CARRY_T, CARRY, &ps, layout, &[rows, consts], words, spec)?;
    if spec.dynamic_positions.len() != end || spec.dynamic_positions.contains(&usize::MAX) {
        return Err("the carry piece did not publish every carry word".into());
    }
    Ok(spec.dynamic_positions[carry_at..end]
        .chunks_exact(5)
        .map(|p| E(core::array::from_fn(|j| dsig_binfield::GF2_64(words[p[j]]))))
        .collect())
}
