//! A verified leaf's rows and carry ([`Start::Verified`]).
//!
//! The leaf's `leafrows` segment holds the rows of a flat proof's recorded receivers, an emitted
//! piece (`Dsig.Sheetpan.TraceRows.rowsOf` of each receiver's recording, with its check rows and
//! the zero row, laid out by `Dsig.Verifier.LeafLay`): slot `k` of the segment is words
//! `8k .. 8k + 4` (`LeafLay.limbs`; the Gates rows read it at lane `k / 512`, slot `k % 512`). The
//! received values and challenges of the proof are written into their slots before the rows are
//! installed; a row naming its destination then defines that cell. What a table on which these
//! rows hold says about the flat proof is `Dsig.Verifier.LeafSound` (`wordKey_leaf` for the
//! word-rows-only key).
//!
//! The leaf's carry is written by `Dsig.Sheetpan.Carry.template` over `[leafrows, leafconst]`
//! (`CycleVerified.carry_claim`: statement word `carryAt + 5i + j` is word `j` of carry slot `i`'s
//! source): the recorded point's coordinates from their challenge slots, the value from its slot,
//! the third selector one and the tree selectors the bits of the deferred map's index
//! (`SlotLeaf.selects_slot`), the mix and the unused coordinates zero. The leaf registers
//! `Leaf.template` at line width 0 (`CycleVerified.base_verified`), so nothing else writes them.
use super::Form;
use crate::lean_piece::{CARRY, Template};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::Layout;

use super::super::super::work::Start;

/// The segment of the rows.
pub(crate) const SEGMENT: &str = "leafrows";
/// The constant segment of the carry piece: sixteen one-word lanes, zero in slot 0 and one in
/// slot 1 (`Carry.constT`).
pub(crate) const CONSTS: &str = "leafconst";
pub(crate) const CONST_VARS: usize = 10;
const CONST_LANES_VARS: u64 = 4;
/// Words of a slot (`LeafLay.limbs` reads five of them).
const SLOT_WORDS: usize = 8;

/// What a verified leaf's key fixes: the recorded rows as an emitted piece over `leafrows`, where
/// the recorded point and the carried value sit, and which deferred map the carry claims.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Recorded {
    /// The rows' template (`.spg`) and its parameter words.
    pub rows: Vec<u8>,
    pub params: Vec<u64>,
    /// Variables of the `leafrows` segment: `9` bits a slot, so `2^(vars - 9)` slots.
    pub vars: usize,
    /// The slots of the recorded point's coordinates, in the order the deferred map reads them.
    pub point: Vec<usize>,
    /// The slot of the carried value.
    pub value: usize,
    /// The deferred map the carry claims (`Deferred::index`).
    pub flat: usize,
}

/// The `leafrows` variables of a registration whose leaf is verified.
pub(crate) fn vars(start: &Start) -> Option<usize> {
    match start {
        Start::Verified(r) => Some(r.vars),
        _ => None,
    }
}

/// Write the proof's values into their slots of `leafrows` and install the recorded rows.
pub(super) fn install(
    layout: &Layout,
    rec: &Recorded,
    values: &[(usize, E)],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let seg = layout.id(SEGMENT).ok_or("no leaf rows segment")?;
    let w = &mut words[layout.word_range(seg)];
    for &(slot, x) in values {
        let at = SLOT_WORDS * slot;
        let cell = w.get_mut(at..at + SLOT_WORDS).ok_or("a recorded slot past the leaf rows segment")?;
        cell[..5].copy_from_slice(&x.0.map(|c| c.0));
        cell[5..].fill(0);
    }
    Template::decode(&rec.rows)?.piece(&rec.params)?.install(layout, &[seg], words, spec)
}

/// The source of each carry slot (`Carry` parameter `tab + i`): `0` zero, `1` one, `s >= 2`
/// slot `s - 2` of `leafrows`.
fn sources(form: Form, rec: &Recorded) -> Result<Vec<u64>, String> {
    let sel2 = form.sel2().ok_or("a verified leaf claims a deferred map")?;
    if rec.point.len() > sel2.min(form.taps()) {
        return Err("the recorded point is longer than the queried coordinates".into());
    }
    let mut src = vec![0u64; super::WIDTH];
    for (i, &slot) in rec.point.iter().enumerate() {
        src[i] = slot as u64 + 2;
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
