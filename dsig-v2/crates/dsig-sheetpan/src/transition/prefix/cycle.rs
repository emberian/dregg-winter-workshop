//! Fixed-width repetition from a leaf. The leaf key and the recursive keys
//! share a message schedule but have distinct equations.
use dsig_binfield::merkle::DigestWidth;
use super::super::{
    cycle_key as ck, line_gate as gate, line_poly, pin_gate,
    uniform::Shape,
    work::{Digest, Program, Start},
};
use super::*;
use crate::transcript_tape::SqueezeDstSpan;
use dsig_binfield::{BinExt as E, GF2_64, pcs::forest};

#[path = "leaf_rows.rs"]
pub(super) mod leaf_rows;
pub use leaf_rows::{Coord, Recorded};
pub use super::proof_leaf::Streams;

const WIDTH: usize = 224;
const B: usize = WIDTH - 2;
const S: usize = WIDTH - 1;
/// Binary powers of the scale coordinate and of the squeeze coordinate in a
/// fresh point (`Powers::alpha`, `Powers::squeeze`).
const ALPHA: usize = 8;
const SQUEEZE: usize = 16;
/// The fewest binary powers of the transcript coordinate a fresh point
/// carries (`Powers::zeta`): they index 2^16 stream words, a tape of 4,096
/// permutation calls. A registration whose keys have longer tapes carries
/// more ([`Form::lift`]).
const LIFT: usize = 16;
/// The most: the 16,384 Keccak rows of a 28-variable table are at most that
/// many calls, 2^18 stream words (`KeyWeightDegree.Envelope.liftTr_le`).
const MAX_LIFT: usize = 18;

/// The table every key of a registration is proved over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Size {
    /// 27 variables and 8,192 Keccak rows.
    Compact,
    /// 28 variables and 16,384 Keccak rows: about 9,000 more rows for a
    /// program's own hashes, at about twice the proving work.
    Wide,
}

impl Size {
    fn vars(self) -> usize {
        match self {
            Self::Compact => 27,
            Self::Wide => 28,
        }
    }
}

/// What the keys of a registration are: a leaf and a Step (a chain), or
/// a leaf, a Step, a Join and a fourth key of kind 3 (a tree). A tree
/// statement also carries the digests of the Join and of the fourth key,
/// and its fresh claims have two selector coordinates. Every fresh claim of
/// the registration carries `lift` binary powers of the transcript
/// coordinate, as many as the longest tape among its keys needs
/// (`Cycle::settle`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Form {
    pub tree: bool,
    pub lift: usize,
    /// The registration blends deferred maps ([`Deferred`]) under a third
    /// selector coordinate ([`Form::sel2`]).
    pub deferred: bool,
}

impl Form {
    /// The selector coordinate that is bit 0 of a child's kind: one at a
    /// Step child, and in a tree at a child of kind 3.
    const fn lo(self) -> usize {
        if self.tree { WIDTH - 4 } else { WIDTH - 3 }
    }
    /// The selector coordinate that is bit 1 of a child's kind: one at a
    /// child of kind 2 or 3.
    const fn hi(self) -> Option<usize> {
        if self.tree { Some(WIDTH - 3) } else { None }
    }
    /// The third selector coordinate of a registration with deferred maps,
    /// the highest bit of a map's index (`CycleKeyList.select` over
    /// `[sel2, hi, lo]`): one only at a verified leaf's carry, which claims
    /// a deferred map. It is the coordinate below the ladders, in
    /// `[nq, taps)`, where `Line.Bind` makes every fresh point zero
    /// (`CycleStep.zero_of_bind`, `Geo.Below`), so a child still selects its
    /// key by the tree's selectors (`CycleKeyList.selects_append`) and no
    /// gate changes.
    const fn sel2(self) -> Option<usize> {
        if self.deferred { Some(self.taps() - 1) } else { None }
    }
    // The three power ladders end at the selectors.
    const fn taps(self) -> usize {
        self.lo() - (ALPHA - 1) - (self.lift - 1) - (SQUEEZE - 1)
    }
    /// The first coordinate of each ladder and the squarings it holds past
    /// its tapped coordinate: the scale's, the transcript's, the squeeze's
    /// (`Dsig.Sheetpan.Line.Bind.first`, `sq`).
    const fn ladders(self) -> [(usize, usize); 3] {
        let a = self.taps();
        let z = a + ALPHA - 1;
        [(a, ALPHA - 1), (z, self.lift - 1), (z + self.lift - 1, SQUEEZE - 1)]
    }
    // The kind word, the carried Step digest, in a tree the carried Join
    // and Shared digests, and five size words.
    const fn head(self) -> usize {
        1 + 7 + if self.tree { 14 } else { 0 } + 5
    }
    /// Statement words after the program's: the head and the carried
    /// line claim.
    pub(super) const fn extra(self) -> usize {
        self.head() + 5 * WIDTH
    }
    // See docs/notes/cycle-degree.md. Independent power coordinates
    // bound the widest term of a chain by 1 + 7 + 28 + 43 = 79 over a
    // 27-variable table and by 80 over a 28-variable one, whose weight has
    // one more table coordinate. A tree blends four keys, each term with
    // the two selectors as factors, one degree more: 81, the degree
    // `PanZk.Zkvm.CycleSound.budget` charges. The third selector of
    // deferred maps is one more factor: 82, `Play ι 80` with quotients of
    // 81 coefficients (`SlotLeaf.slot_failures`).
    const fn degree(self) -> usize {
        (if self.tree { 81 } else { 80 }) + self.deferred as usize
    }
    /// The gate of the Step key. A leaf runs no gate and keeps its head
    /// where this gate has it. Every gate of a tree has the same head
    /// words and the same counter width.
    pub(super) fn step(self) -> ck::Gate {
        if self.tree {
            ck::Gate::Step
        } else {
            ck::Gate::Chain
        }
    }
}

type Quotient<'a> = dyn Fn(&[E], &[E], &mut [E]) -> Result<(), String> + 'a;
const WIRE: &[u8; 4] = b"SCYC";
pub type Count = [u64; 5];
/// The line segments of the merges of a Join: merge `m` folds the running
/// result (the first child's folded claim, then merge `m - 1`'s) with child
/// `m + 1`'s folded claim. A key of `n` children has `n - 1`.
pub(super) const MERGES: [&str; 3] = ["merge", "merge1", "merge2"];

/// The registered programs: the Step's, and in a tree the Join's and the
/// fourth key's, which is the Join's applied once per child after the
/// first (`Program::repeated`).
#[derive(Clone, Copy)]
pub(super) struct Programs<'a> {
    pub step: &'a Program,
    pub join: Option<&'a Program>,
    pub shared: Option<&'a Program>,
    /// [`Form::lift`] of the registration.
    pub lift: usize,
    /// [`Form::deferred`] of the registration.
    pub deferred: bool,
    /// The variables of the `leafrows` segment of a registration whose
    /// leaf is verified ([`Start::Verified`]): every key carries it, and
    /// the leaf's recorded rows fill it.
    pub leaf_rows: Option<leaf_rows::Room>,
}

impl Programs<'_> {
    pub(super) fn form(&self) -> Form {
        Form {
            tree: self.join.is_some(),
            lift: self.lift,
            deferred: self.deferred,
        }
    }
    /// Children of the fourth key of a tree, which is the number of child
    /// slots of the registration's table. Zero in a chain.
    pub(super) fn fan(&self) -> usize {
        self.shared.map_or(0, Program::children)
    }
}

/// A Step (one child), a Join (two), or the fourth key of a tree (as many
/// as the registration's `Programs::fan`).
#[derive(Clone, Copy)]
pub(super) struct Job<'a> {
    pub base: [u8; 50],
    pub step: [u8; 50],
    /// Read only in a tree, as is `shared`.
    pub join: [u8; 50],
    pub shared: [u8; 50],
    /// The gate this key runs.
    gate: ck::Gate,
    /// Each child's kind word and size.
    pub children: &'a [(u64, Count)],
    maps: Option<&'a Maps>,
    quotient: Option<&'a Quotient<'a>>,
    pub programs: Programs<'a>,
    /// Absent while registering. The key does not depend on it.
    pub witness: Option<&'a [u64]>,
}
impl<'a> Job<'a> {
    pub(super) fn form(&self) -> Form {
        self.programs.form()
    }
    pub(super) fn gate(&self) -> ck::Gate {
        self.gate
    }
    /// The program this key applies.
    pub(super) fn program(&self) -> &'a Program {
        match (self.gate, self.programs.join, self.programs.shared) {
            (ck::Gate::Join, Some(join), _) => join,
            (ck::Gate::Shared(_), _, Some(comb)) => comb,
            _ => self.programs.step,
        }
    }
    // The digest a child of kind `kind` is verified under.
    fn digest(&self, kind: u64) -> [u8; 50] {
        match kind {
            ck::LEAF => self.base,
            ck::STEP => self.step,
            ck::JOIN => self.join,
            _ => self.shared,
        }
    }
}
/// The binary powers a fresh point carries, each ladder a tapped coordinate and its
/// squarings: alpha, the transcript coordinate (as many as the registration's longest tape
/// needs) and the squeeze coordinate.
struct Powers {
    alpha: [E; 8],
    zeta: Vec<E>,
    squeeze: [E; 16],
}
struct Maps {
    form: Form,
    base: Key,
    step: Key,
    /// The Join key and the fourth key of a tree.
    join: Option<Key>,
    shared: Option<Key>,
    shape: Shape,
    q: Query,
    taps: [usize; 3],
    base_id: [u8; 50],
    step_id: [u8; 50],
    join_id: [u8; 50],
    shared_id: [u8; 50],
    /// Each key encoded for the compiled `KeyWeight` (`key_weight::Code`): base, Step, Join,
    /// fourth key.
    codes: [Option<crate::key_weight::Code>; 4],
    /// Scratch registers of the compiled `KeyWeight`, one set taken per evaluation in flight.
    regs: std::sync::Mutex<Vec<Vec<E>>>,
    /// The deferred maps, at blend indices `4 + index`.
    deferred: Vec<Deferred>,
}

/// A map of the blend under which no receipt is accepted: the weight of a
/// flat key on which a verified leaf carries a claim, at blend index
/// `4 + index` (`CycleKeyList` with selectors `[sel2, hi, lo]`; the slot
/// registration's `hmap : (k.maps flat).weight = P.wiring K`, with
/// correction zero). `eval` is that flat receiver's own compiled kernel,
/// read at the carried point's coordinates; the final receiver evaluates it
/// once per receipt, and a fold along a line at each of its nodes.
pub struct Deferred {
    /// `0 .. 4` in a tree registration, `0 .. 2` in a chain (no `hi`).
    pub index: usize,
    pub eval: Box<dyn Fn(&[E]) -> Result<E, String> + Send + Sync>,
}
fn digest_words(id: &[u8; 50]) -> [u64; 7] {
    let mut out = [0; 7];
    for (i, w) in id.chunks(8).enumerate() {
        let mut b = [0; 8];
        b[..w.len()].copy_from_slice(w);
        out[i] = u64::from_le_bytes(b);
    }
    out
}
fn encode(out: &mut Vec<u64>, xs: &[E]) {
    for x in xs {
        out.extend(x.0.map(|y| y.0));
    }
}
fn decode(words: &[u64]) -> Vec<E> {
    words
        .chunks_exact(5)
        .map(|c| E(core::array::from_fn(|j| GF2_64(c[j]))))
        .collect()
}
impl Maps {
    fn power(&self, x: &[E]) -> Powers {
        let [a, z, q] = self.taps;
        let [(alpha, _), (zeta, squarings), (squeeze, _)] = self.form.ladders();
        // A tapped coordinate, then the ladder coordinates after it.
        fn ladder<const N: usize>(x: &[E], tap: usize, first: usize) -> [E; N] {
            core::array::from_fn(|k| if k == 0 { x[tap] } else { x[first + k - 1] })
        }
        Powers {
            alpha: ladder(x, a, alpha),
            zeta: core::iter::once(x[z])
                .chain(x[zeta..zeta + squarings].iter().copied())
                .collect(),
            squeeze: ladder(x, q, squeeze),
        }
    }
    /// `[correction, weight]` of the registered key of kind `kind` at the point `x`: the
    /// compiled `KeyWeight` (`key_weight::Code::evaluate`), which
    /// `PanZk.Zkvm.KeyWeightCMain.compiled_eq` makes `Key.correction` and `Key.weight` of the
    /// encoded key at `Key.point`.
    fn weigh(&self, kind: u64, x: &[E]) -> Result<[E; 2], String> {
        let code = match kind {
            ck::LEAF => &self.codes[0],
            ck::STEP => &self.codes[1],
            ck::JOIN => &self.codes[2],
            ck::SHARED => &self.codes[3],
            _ => &None,
        };
        let code = code.as_ref().ok_or("no key of that kind")?;
        let p = self.power(x);
        let mut regs = self.regs.lock().map_err(|_| "register pool")?.pop().unwrap_or_default();
        let out = code.evaluate(
            &mut regs,
            &x[..self.q.len()],
            crate::key_weight::Ladders { alpha: &p.alpha, zeta: &p.zeta, squeeze: &p.squeeze },
        );
        self.regs.lock().map_err(|_| "register pool")?.push(regs);
        out
    }
    // The registered key of a receipt or child of kind `kind`.
    fn key(&self, kind: u64) -> Option<(&Key, [u8; 50])> {
        match kind {
            ck::LEAF => Some((&self.base, self.base_id)),
            ck::STEP => Some((&self.step, self.step_id)),
            ck::JOIN => self.join.as_ref().map(|k| (k, self.join_id)),
            ck::SHARED => self.shared.as_ref().map(|k| (k, self.shared_id)),
            _ => None,
        }
    }
    /// The registered line polynomial: each key's weight plus `b` times
    /// its correction, blended by the selector coordinates. A chain
    /// interpolates the leaf and the Step by its one selector. A tree
    /// interpolates the leaf and the Step, and the Join and the fourth
    /// key, by the low selector, and the two results by the high one:
    /// `CycleSound.blend`, and `CycleSound.Keys.maps` of the keys.
    fn at(&self, x: &[E]) -> Result<E, String> {
        if x.len() != S {
            return Err("cycle point length".into());
        }
        // The maps of the blend by index: the keys' at 0 to 3, the deferred maps at 4 to 7, an
        // absent one the zero map.
        let value = |index: usize| -> Result<E, String> {
            if index < 4 {
                let [a, w] = self.weigh(index as u64, x)?;
                return Ok(w ^ x[B] * a);
            }
            match self.deferred.iter().find(|d| d.index == index - 4) {
                Some(d) => (d.eval)(x),
                None => Ok(E::ZERO),
            }
        };
        let hi = self.form.hi().map(|hi| x[hi]);
        let tree = self.join.is_some() && self.shared.is_some();
        blended(x[self.form.lo()], hi, tree, self.form.sel2().map(|s| x[s]), &value)
    }
}

/// The blend of the maps `value(0 .. 8)` at the selectors: `lo` between the two maps of a pair,
/// `hi` (a tree's) between the pairs, `sel2` (a registration with deferred maps) between the keys'
/// blend (indices 0 to 3; without `tree` keys, the first pair alone) and the deferred maps' (4 to
/// 7). Each blend is `u + s (u + v)`, so a selector that is zero or one keeps one side, and the
/// other side's maps are not evaluated. A line whose two ends select keys of the same pair (the
/// fold of a leaf's or a Step's claim into a carry no Join has entered) is at `hi = 0` at every
/// node, and the Join's and the fourth key's weights are evaluated at none of them.
fn blended(
    lo: E,
    hi: Option<E>,
    tree: bool,
    sel2: Option<E>,
    value: &dyn Fn(usize) -> Result<E, String>,
) -> Result<E, String> {
    fn blend(
        s: E,
        u: impl FnOnce() -> Result<E, String>,
        v: impl FnOnce() -> Result<E, String>,
    ) -> Result<E, String> {
        if s == E::ZERO {
            u()
        } else if s == E::ONE {
            v()
        } else {
            let (u, v) = (u()?, v()?);
            Ok(u ^ s * (u ^ v))
        }
    }
    let pair = |first: usize| blend(lo, || value(first), || value(first + 1));
    let keys = || match hi {
        Some(hi) if tree => blend(hi, || pair(0), || pair(2)),
        _ => pair(0),
    };
    let Some(sel2) = sel2 else {
        return keys();
    };
    let flat = || match hi {
        Some(hi) => blend(hi, || pair(4), || pair(6)),
        None => pair(4),
    };
    blend(sel2, keys, flat)
}

#[cfg(test)]
mod blend_tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    use std::cell::RefCell;

    /// At every choice of zero, one or a drawn element for each selector, the blend is the
    /// formula over all eight maps, and it evaluates exactly the maps whose coefficient in that
    /// formula is not identically zero at those selectors.
    #[test]
    fn a_blend_is_its_formula_and_evaluates_only_the_maps_it_keeps() {
        let mut t = BinTranscript::new(b"cycle blend");
        let maps = t.challenge_exts(8);
        let drawn = t.challenge_exts(3);
        let choices = |r: E| [E::ZERO, E::ONE, r];
        let mix = |s: E, u: E, v: E| u ^ s * (u ^ v);
        for lo in choices(drawn[0]) {
            for hi in [None].into_iter().chain(choices(drawn[1]).map(Some)) {
                for tree in [false, true] {
                    for sel2 in [None].into_iter().chain(choices(drawn[2]).map(Some)) {
                        let pair = |i: usize| mix(lo, maps[i], maps[i + 1]);
                        let keys = match hi {
                            Some(hi) if tree => mix(hi, pair(0), pair(2)),
                            _ => pair(0),
                        };
                        let flat = match hi {
                            Some(hi) => mix(hi, pair(4), pair(6)),
                            None => pair(4),
                        };
                        let expected = match sel2 {
                            Some(s) => mix(s, keys, flat),
                            None => keys,
                        };
                        // The maps a side keeps: both of a pair unless `lo` is zero or one.
                        let side = |s: E| if s == E::ZERO { vec![0] } else if s == E::ONE { vec![1] } else { vec![0, 1] };
                        let pairs = |first: usize, of: Option<E>, both: bool| -> Vec<usize> {
                            let halves = match of {
                                Some(hi) if both => side(hi),
                                _ => vec![0],
                            };
                            halves.into_iter().flat_map(|h| side(lo).into_iter().map(move |l| first + 2 * h + l)).collect()
                        };
                        let mut kept = vec![];
                        for half in sel2.map_or(vec![0], side) {
                            kept.extend(if half == 0 { pairs(0, hi, tree) } else { pairs(4, hi, true) });
                        }
                        kept.sort_unstable();
                        let asked = RefCell::new(vec![]);
                        let got = blended(lo, hi, tree, sel2, &|i| {
                            asked.borrow_mut().push(i);
                            Ok(maps[i])
                        })
                        .unwrap();
                        assert_eq!(got, expected, "lo {lo:?} hi {hi:?} tree {tree} sel2 {sel2:?}");
                        let mut asked = asked.into_inner();
                        asked.sort_unstable();
                        assert_eq!(asked, kept, "lo {lo:?} hi {hi:?} tree {tree} sel2 {sel2:?}");
                    }
                }
            }
        }
        // A map's failure is the blend's only when the blend keeps that map.
        let fails = |i: usize| if i == 2 { Err("no key of that kind".to_string()) } else { Ok(maps[i]) };
        assert_eq!(blended(drawn[0], Some(E::ZERO), true, None, &fails), Ok(mix(drawn[0], maps[0], maps[1])));
        assert!(blended(drawn[0], Some(drawn[1]), true, None, &fails).is_err());
    }
}

/// The head and carry of a leaf statement: kind zero, the Step digest
/// `step`, in a tree the Join and Shared digests `tree`, size zero, and the
/// neutral carry, or a verified leaf's carry (`leaf_rows::carry`).
pub(super) fn base_bind(
    form: Form,
    a: &mut successor::Assembly,
    public: &mut Vec<u64>,
    step: &[u8; 50],
    tree: Option<[&[u8; 50]; 2]>,
    verified: Option<&Recorded>,
) -> Result<(), String> {
    if form.tree != tree.is_some() {
        return Err("a tree leaf carries the Join and Shared digests".into());
    }
    // A leaf runs no gate. It keeps its head where a Step's gate has it.
    let gate = form.step();
    let layout = &a.key.layout;
    let spec = &mut a.key.spec;
    let counter = layout.id("counter").unwrap();
    let line = layout.id("line").unwrap();
    let at = layout.word_range(counter).start;
    a.words[at..at + 7].copy_from_slice(&digest_words(step));
    let digests = match (tree, gate.join_word(), gate.shared_word()) {
        (Some(ids), Some(join), Some(shared)) => {
            for (id, word) in ids.into_iter().zip([join, shared]) {
                a.words[at + word..at + word + 7].copy_from_slice(&digest_words(id));
            }
            [1, join, shared]
        }
        _ => [0; 3],
    };
    // A leaf's kind, size and carry are zero, and it publishes them with
    // the key digests: `Dsig.Sheetpan.Leaf.template`, whose statement
    // `Dsig.Sheetpan.LeafSound.leaf_holds` proves. A verified leaf
    // registers it at line width 0 and its carry piece publishes the carry
    // (`CycleVerified.base_verified`, `carry_claim`).
    let ps = [
        layout.segment(counter).vars - 6,
        gate.kind_word(),
        gate.new_word(),
        gate::VARS - 6,
        if verified.is_some() { 0 } else { WIDTH },
        spec.dynamic_positions.len(),
        digests[0],
        digests[1],
        digests[2],
    ]
    .map(|x| x as u64);
    static LEAF: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> = std::sync::OnceLock::new();
    LEAF.get_or_init(|| crate::lean_piece::Template::decode(crate::lean_piece::LEAF))
        .as_ref()
        .map_err(Clone::clone)?
        .piece(&ps)?
        .install(layout, &[counter, line], &mut a.words, spec)?;
    let count_words = 5;
    public.push(ck::LEAF);
    public.extend(digest_words(step));
    for id in tree.into_iter().flatten() {
        public.extend(digest_words(id));
    }
    public.resize(public.len() + count_words, 0);
    match verified {
        Some(rec) => {
            let carry = leaf_rows::carry(form, layout, rec, public.len(), &mut a.words, spec)?;
            encode(public, &carry);
        }
        None => public.resize(public.len() + 5 * WIDTH, 0),
    }
    spec.validate(layout).map_err(reason)
}
/// One verified child's line fold: its carried claim `old` with the
/// fresh claim of its verification.
pub(super) struct Fold<'a> {
    old: Vec<E>,
    fresh: Vec<E>,
    quotient: Vec<E>,
    t: E,
    line: SegId,
    oracle: Option<&'a Quotient<'a>>,
    pub responses: [E; 2],
    static_correction: E,
}
fn draw(
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    line: SegId,
    offset: usize,
) -> E {
    dst.push(SqueezeDstSpan {
        sqz_word_offset: rec.squeezed_words(),
        sqz_word_stride: 0,
        seg: line,
        base_word: offset,
        stride_words: 0,
        count: 1,
        elem_words: 5,
    });
    rec.challenge_ext().0
}
// The claim the line rows compute from two claims, a quotient and the
// challenge: every field interpolated at `t`, and the answer corrected by
// t(t + 1) times the quotient at `t`.
fn folded(old: &[E], fresh: &[E], quotient: &[E], t: E) -> Vec<E> {
    let mut out: Vec<_> = old
        .iter()
        .zip(fresh)
        .map(|(&a, &b)| a ^ t * (a ^ b))
        .collect();
    let value = quotient.iter().rev().fold(E::ZERO, |v, &c| c ^ t * v);
    out[S] ^= t * (t ^ E::ONE) * value;
    out
}
impl Fold<'_> {
    pub(super) fn record(
        &mut self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
    ) -> Result<(), String> {
        // The tape already fixes both claims up to the two proposed
        // answers: the carried claim is the child's statement, absorbed at
        // the head of the child's stream, and the fresh point is drawn by
        // that stream (for a child that is not the last, through the
        // state `close` absorbs). Every other word of the fold is a
        // function of these by the line rows and links. So the stream of
        // a fold is the two answers before `b` and the quotient before
        // `t`, the cuts of `CycleSound.Link`.
        rec.absorb_const_header(b"dsig-sheetpan/cycle/line/v2");
        rec.absorb_witness_exts(
            self.line,
            gate::CORRECTION_WORD,
            &[self.static_correction, self.responses[1]],
        );
        let b = draw(rec, dst, self.line, gate::fresh_b_word(WIDTH));
        self.fresh[B] = b;
        self.fresh[S] = self.responses[1] ^ b * self.static_correction;
        if let Some(fill) = self.oracle {
            fill(&self.old, &self.fresh, &mut self.quotient)?;
        }
        rec.absorb_witness_exts(self.line, gate::QUOTIENT_WORD, &self.quotient);
        self.t = draw(rec, dst, self.line, gate::T_WORD);
        Ok(())
    }

    // The fold's rows and assignment. Returns the folded claim.
    fn rows(&self, a: &mut successor::Assembly) -> Result<Vec<E>, String> {
        let key = &mut a.key;
        gate::build(
            &key.layout,
            self.line,
            &self.old,
            &self.fresh,
            &self.quotient,
            self.t,
            self.static_correction,
            self.responses[1],
            &mut a.words,
            &mut key.spec,
        )
    }
}

/// A merge of a Join: the running result of the children before it with
/// the next child's folded claim, with no projection of a fresh query. It
/// is a `Rows` of `CycleSound.Fan`'s merges, at weight the right claim's
/// answer and correction zero.
pub(super) struct Merge {
    left: Vec<E>,
    right: Vec<E>,
    quotient: Vec<E>,
    t: E,
    line: SegId,
}

/// Record every fold of a Step or Join after its children's streams: each
/// child's projection and fold in order, then the merges of their results
/// as a left comb, the first child's result with the second's and each
/// result with the next child's. This is the coin order of
/// `CycleSound.Fan`. The folds continue the last child's duplex. `earlier` is, for each
/// child before the last, the segment, word and value of the 25-word
/// state its prefix verifier ended in, which that child's opening
/// circuit already holds linked to the Keccak rows: absorbing it makes
/// the fold coins depend on that child's statement and fresh point.
pub(super) fn close(
    job: Job<'_>,
    layout: &Layout,
    folds: &mut [Fold<'_>],
    earlier: &[(SegId, usize, &[u64])],
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
) -> Result<Vec<Merge>, String> {
    for &(seg, word, state) in earlier {
        rec.absorb_const_header(b"dsig-sheetpan/cycle/child/v1");
        rec.absorb_witness_words(seg, word, state);
    }
    for fold in folds.iter_mut() {
        fold.record(rec, dst)?;
    }
    let mut results = folds
        .iter()
        .map(|f| folded(&f.old, &f.fresh, &f.quotient, f.t));
    let mut left = results.next().ok_or("a node folds a child")?;
    let mut merges = vec![];
    for (m, right) in results.enumerate() {
        let name = MERGES.get(m).ok_or("more children than merge lines")?;
        let line = layout.id(name).ok_or("missing merge line")?;
        let mut quotient = vec![E::ZERO; job.form().degree() - 1];
        if let Some(fill) = job.quotient {
            fill(&left, &right, &mut quotient)?;
        }
        // Both claims are folded claims, functions of what the tape holds.
        rec.absorb_const_header(b"dsig-sheetpan/cycle/merge/v2");
        rec.absorb_witness_exts(line, gate::QUOTIENT_WORD, &quotient);
        let t = draw(rec, dst, line, gate::T_WORD);
        let result = folded(&left, &right, &quotient, t);
        merges.push(Merge {
            left,
            right,
            quotient,
            t,
            line,
        });
        left = result;
    }
    Ok(merges)
}

/// Register the fold rows and publish the head and carry of a Step or
/// Join statement. `public` holds the first child's pins, with the work
/// words already replaced by this key's.
pub(super) fn publish(
    job: Job<'_>,
    folds: Vec<Fold<'_>>,
    merges: Vec<Merge>,
    a: &mut successor::Assembly,
    public: &mut Vec<u64>,
) -> Result<(), String> {
    let (form, gate) = (job.form(), job.gate());
    let mut lines = vec![];
    let mut out = vec![];
    for fold in &folds {
        out = fold.rows(a)?;
        lines.push(fold.line);
    }
    if merges.len() + 1 != lines.len() {
        return Err("a node of n children has n - 1 merges".into());
    }
    let mut line = *lines.first().ok_or("a node folds a child")?;
    for (m, &child) in merges.iter().zip(&lines[1..]) {
        let key = &mut a.key;
        out = gate::build(
            &key.layout,
            m.line,
            &m.left,
            &m.right,
            &m.quotient,
            m.t,
            E::ZERO,
            m.right[S],
            &mut a.words,
            &mut key.spec,
        )?;
        // Its old claim is the running result, the first child's folded
        // claim or the merge before's, and its fresh claim the next
        // child's folded claim: `Dsig.Sheetpan.Line.Merge`
        // (`LineSound.merged`).
        static MERGE_LINKS: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> =
            std::sync::OnceLock::new();
        crate::lean_piece::install_with(
            &MERGE_LINKS,
            crate::lean_piece::LINE_MERGE,
            &[WIDTH as u64],
            &key.layout,
            &[line, child, m.line],
            &mut a.words,
            &mut key.spec,
        )?;
        line = m.line;
    }
    let key = &mut a.key;
    let base = public.len() - form.extra();
    let spec = &mut key.spec;
    if spec.dynamic_positions.len() != public.len() {
        return Err("child cycle port count".into());
    }
    // Keep the kind word and the carried digests.
    let keep = base + form.head() - 5;
    spec.dynamic_positions.truncate(keep);
    public.truncate(keep);
    let counter = key.layout.id("counter").unwrap();
    // The key's own kind is a constant of its gate. A child's kind stays
    // linked to the gate and is no longer published. The statement's kind,
    // carried digests, size and carry words are `Dsig.Sheetpan.Line.Publish`
    // (`LineSound.published`, `published_digests`): the digests are the
    // counter words the gate selects each child's key digest among.
    static PUBLISH: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> =
        std::sync::OnceLock::new();
    let ps = [
        base,
        gate.kind_word(),
        gate.new_word(),
        form.head(),
        WIDTH,
        form.tree as usize,
        ck::STEP_WORD,
        gate.join_word().unwrap_or(0),
        gate.shared_word().unwrap_or(0),
    ]
    .map(|x| x as u64);
    crate::lean_piece::install_with(
        &PUBLISH,
        crate::lean_piece::LINE_PUBLISH,
        &ps,
        &key.layout,
        &[counter, line],
        &mut a.words,
        spec,
    )?;
    let at = key.layout.word_range(counter).start + gate.new_word();
    public[base] = gate.kind();
    public.extend_from_slice(&a.words[at..at + 5]);
    encode(public, &out);
    spec.validate(&key.layout).map_err(reason)
}

pub(super) fn indices(q: &Query, s: &uni::Slots) -> [usize; 3] {
    [s.alpha_in, s.tr_zeta, s.sq_zeta].map(|slot| q.slots.iter().position(|&i| i == slot).unwrap())
}

/// The segments of one child slot that the fold reads.
#[derive(Clone, Copy)]
pub(super) struct Seat {
    pub main: SegId,
    pub claims: SegId,
    pub pin: SegId,
    pub line: SegId,
}

/// Bind child `index` of a Step or Join: copy its head into the gate and
/// its carried claim into the line segment, read the fresh claim of its
/// verification, bind the selector coordinates to the gate's selector
/// words and fold its public words.
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare<'a>(
    layout: &Layout,
    seat: Seat,
    index: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    job: Job<'a>,
    pins: &[u64],
    q: &Query,
    s: &uni::Slots,
    registration: bool,
) -> Result<Fold<'a>, String> {
    let form = job.form();
    let ck_gate = job.gate();
    let slot = *ck_gate.slots().get(index).ok_or("no such child of the gate")?;
    let (kind, _) = *job.children.get(index).ok_or("missing child size")?;
    let (head, taps_at) = (form.head(), form.taps());
    let Seat {
        main,
        claims: weights,
        pin,
        line,
    } = seat;
    // A third selector sits below the ladders, past the queried coordinates.
    if pins.len() < form.extra() || q.len() > taps_at || form.sel2().is_some_and(|z| q.len() > z) {
        return Err(format!("cycle geometry {} {}", pins.len(), q.len()));
    }
    let base = pins.len() - form.extra();
    let counter = layout.id("counter").unwrap();
    let old = decode(&pins[base + head..]);
    let mut fresh = vec![E::ZERO; WIDTH];
    let inputs = &words[layout.word_range(main)];
    for (j, &slot) in q.slots.iter().enumerate() {
        fresh[j] = read(inputs, slot);
    }
    let taps = indices(q, s);
    // The fresh point past the queried coordinates: three Frobenius
    // ladders of the tapped coordinates, zeros up to them, and the
    // selector coordinates, the bits of the child's kind as the gate's
    // selector words with four zero limbs (a chain has the low one).
    let ladders = form.ladders();
    for (tap, (first, squarings)) in taps.into_iter().zip(ladders) {
        let mut v = fresh[tap];
        for i in 0..squarings {
            v = v.square();
            fresh[first + i] = v;
        }
    }
    let lo = form.lo();
    fresh[lo] = E::from_bit(kind & 1 == 1);
    let tree = match (form.hi(), slot.hi, ck_gate.join_word(), ck_gate.shared_word()) {
        (Some(hi), Some(word), Some(join), Some(shared)) => {
            fresh[hi] = E::from_bit((kind >> 1) & 1 == 1);
            Some([word, hi, join, shared])
        }
        (None, None, None, None) => None,
        _ => return Err("cycle gate and form disagree".into()),
    };
    let [hi_slot, hi, join, shared] = tree.unwrap_or([0; 4]);
    // `Dsig.Sheetpan.Line.Bind`: the ladders, the selectors, the child's
    // kind, carried digests and size into the gate, its carried claim and
    // queried coordinates into the fold (`LineSound.bound`, `flagged`,
    // `ladders`).
    let mut ps = vec![
        uni::PIN_WORD,
        base,
        head,
        WIDTH,
        tree.is_some() as usize,
        slot.kind,
        slot.old,
        slot.lo,
        hi_slot,
        lo,
        hi,
        ck::STEP_WORD,
        join,
        shared,
        taps_at,
        taps[0],
        taps[1],
        taps[2],
        q.len(),
    ];
    ps.extend(ladders.map(|(_, squarings)| squarings));
    ps.extend(q.slots.iter().copied());
    static BIND: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> = std::sync::OnceLock::new();
    let ps: Vec<u64> = ps.into_iter().map(|x| x as u64).collect();
    crate::lean_piece::install_with(
        &BIND,
        crate::lean_piece::LINE_BIND,
        &ps,
        layout,
        &[main, counter, line],
        words,
        spec,
    )?;
    let [a, w] = if registration {
        [E::ZERO; 2]
    } else {
        let m = job.maps.ok_or("missing cycle maps")?;
        if m.taps != taps || &m.q != q {
            return Err("fresh query slots changed".into());
        }
        m.weigh(kind, &fresh)?
    };
    let priors = super::standard_claims::PRIORS;
    let correction = pin_gate::finish(layout, main, pin, s, pins.len(), priors, a, words, spec)?;
    // `Dsig.Sheetpan.Line.Answers`: the proposed correction and weight are
    // the child verifier's (`LineSound.answered`).
    static ANSWERS: std::sync::OnceLock<Result<crate::lean_piece::Template, String>> =
        std::sync::OnceLock::new();
    crate::lean_piece::install_with(
        &ANSWERS,
        crate::lean_piece::LINE_ANSWERS,
        &[pin_gate::STATIC_WORD as u64, claims::WEIGHT_WORD as u64],
        layout,
        &[pin, weights, line],
        words,
        spec,
    )?;
    Ok(Fold {
        old,
        fresh,
        quotient: vec![E::ZERO; form.degree() - 1],
        t: E::ZERO,
        line,
        oracle: job.quotient,
        responses: [correction, w],
        static_correction: a,
    })
}


/// One registered [`Program`] repeated from a leaf, and in a tree
/// registration ([`Cycle::register_tree`]) a second program that joins
/// two histories.
///
/// A leaf states a first state the registration admits ([`Start`]) and
/// verifies no child. A receipt of size `n` states: `n` applications of
/// the program lead from a start the registration admits to `state`,
/// publishing words whose rolling digest is `digest`. Receipts have the same length at every
/// size. The receiver runs one Slab verification of the latest proof and
/// one evaluation of the registered line polynomial. The five-word size
/// cannot wrap, so every accepted receipt has a leaf below it. Receipts
/// are transparent.
pub struct Cycle {
    maps: Maps,
    program: Program,
    /// The join program of a tree registration.
    join: Option<Program>,
    /// The program of the fourth key of a tree registration: the join
    /// program applied once per child after the first.
    shared: Option<Program>,
    start: Start,
}

/// The statement of an accepted receipt, as the receiver's own verification
/// read it. `public` holds the words of the latest step only. Earlier ones
/// are bound through `digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accepted {
    pub state: Vec<u64>,
    pub public: Vec<u64>,
    pub digest: Digest,
}

/// A node proved without its opening ([`Cycle::leaf_held`],
/// [`Cycle::advance_held`], [`Cycle::join_held`]): its frame, and its
/// committed table with the claims an opening of it must prove. Its
/// statement is established by nothing yet. [`Cycle::close`] opens it alone
/// into an ordinary receipt; [`Cycle::bundle`] opens several held nodes with
/// one opening. It is not `Clone`: a root is opened once, with all its
/// claims, so either consumes it.
pub struct Held {
    kind: u64,
    count: Count,
    /// The digest of the key that proved it.
    id: [u8; 50],
    /// The frame up to the proof, as a receipt writes it.
    head: Vec<u8>,
    proof: opening::Held,
}

impl Held {
    /// The size of the node's statement, which a receiver names.
    pub fn count(&self) -> Count {
        self.count
    }

    /// The kind of the key that proved it (0 a leaf, 1 a Step, 2 a Join,
    /// 3 the fourth key of a tree).
    pub fn kind(&self) -> u64 {
        self.kind
    }
}

/// A leaf's table with the constraints of its key ([`Cycle::leaf_table`]).
#[doc(hidden)]
pub struct LeafTable {
    assembly: successor::Assembly,
    public: Vec<u64>,
}

impl LeafTable {
    pub fn words(&self) -> &[u64] {
        &self.assembly.words
    }

    /// The table's words that the segment `name` has.
    pub fn segment(&self, name: &str) -> Option<std::ops::Range<usize>> {
        let layout = &self.assembly.key.layout;
        layout.id(name).map(|id| layout.word_range(id))
    }

    /// The duplex calls take in the constants and the witness words that the key says, padded, over what the call before left. The
    /// key's argument checks this at a random point (`TranscriptCheckSpec`); here it is word by word.
    fn absorbs(&self, words: &[u64], input: &[u64], output: &[u64]) -> Result<(), String> {
        let key = &self.assembly.key;
        let t = key.spec.transcript.as_ref().ok_or("no transcript")?;
        let mut stream: Vec<Option<u64>> = vec![None; 16 * t.t_calls];
        for (at, run) in &t.const_runs {
            for (i, w) in run.iter().enumerate() {
                stream[at + i] = Some(*w);
            }
        }
        for s in &t.witness_spans {
            let from = key.layout.word_range(s.seg).start + s.base_word;
            for lane in 0..s.count {
                for j in 0..s.words_per_lane() {
                    let word = match s.elem_kind {
                        crate::transcript_tape::WitnessElemKind::RawWords { .. } => j,
                        crate::transcript_tape::WitnessElemKind::BinExtSlots { .. } => 8 * (j / 5) + j % 5,
                    };
                    stream[s.stream_word_offset + lane * s.stream_word_stride + j] = Some(words[from + lane * s.stride_words + word]);
                }
            }
        }
        for (p, block) in stream.chunks_exact(16).enumerate() {
            let taken = block.iter().take_while(|w| w.is_some()).count();
            let mut want = [0u64; 25];
            if !t.starts_fresh(p) {
                want.copy_from_slice(&output[32 * (p - 1)..][..25]);
            }
            want.iter_mut().zip(block).for_each(|(x, w)| *x ^= w.unwrap_or(0));
            want[taken] ^= u64::from(dsig_field::keccak::DOMAIN_DUPLEX);
            want[16] ^= 1 << 63;
            if input[32 * p..][..25] != want {
                return Err(format!("transcript call {p}"));
            }
        }
        Ok(())
    }

    /// Whether `words` satisfies every constraint of the key: its rows, links, transcript and statement, and each Keccak instance.
    pub fn holds(&self, words: &[u64]) -> Result<(), String> {
        let key = &self.assembly.key;
        key.spec.check_witness(&dsig_slab::Bits { layout: &key.layout, words }, &self.public)?;
        let tree = &words[self.segment("tree").ok_or("no Keccak table")?];
        let (input, output) = tree.split_at(tree.len() / 2);
        self.absorbs(words, input, output)?;
        for (i, (x, y)) in input.chunks_exact(32).zip(output.chunks_exact(32)).enumerate() {
            let mut state: [u64; 25] = x[..25].try_into().unwrap();
            dsig_field::keccak::keccak_p12(&mut state);
            if state != y[..25] {
                return Err(format!("Keccak instance {i}"));
            }
        }
        Ok(())
    }
}

/// A node compiled for its statement and not yet proved.
struct Node {
    kind: u64,
    count: Count,
    assembly: successor::Assembly,
    public: Vec<u64>,
}

const BUNDLE: &[u8; 4] = b"SCYB";

fn normalized(c: &mut Compiled, shape: &Shape) -> Result<(), String> {
    let k = &mut c.assembly.key;
    shape.apply(&k.layout, &mut k.spec)
}

const LEAF: &[u8] = b"dsig-sheetpan/cycle/leaf/v1";

/// The key of a leaf for the starts `start` admits,
/// assigned for the stated first state `stated` (`None` in a registration
/// compile), the Step digest `step` and, in a tree, the Join and Shared
/// digests `tree`. It verifies no child. Its equations publish the stated
/// state, zero published words and the leaf digest of the state
/// ([`Program::leaf_digest`]), and fix the kind and size to zero and the
/// carry to the neutral claim.
/// It has the layout, coprocessors, transcript and squeeze arguments and
/// codeword relation of the Step key that verifies it, so the two share
/// one message schedule. Its transcript is one header and one draw.
fn leaf(
    programs: Programs<'_>,
    start: &Start,
    stated: Option<&[u64]>,
    values: Option<leaf_rows::Values<'_>>,
    step: &[u8; 50],
    tree: Option<[&[u8; 50]; 2]>,
    vars: usize,
) -> Result<(successor::Assembly, Vec<u64>), String> {
    let program = programs.step;
    let layout = cycle_layout(programs, vars)?;
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
    let line = layout.id("line").unwrap();
    let mut rec = TranscriptRecorder::new(LEAF);
    rec.absorb_const_header(LEAF);
    let mut dst = vec![];
    let t = draw(&mut rec, &mut dst, line, gate::T_WORD);
    let at = layout.word_range(line).start + gate::T_WORD;
    words[at..at + 5].copy_from_slice(&t.0.map(|x| x.0));
    if let Start::Verified(rows) = start {
        leaf_rows::transcript(
            &layout, rows, values, program, stated,
            &mut words, &mut spec, &mut rec, &mut dst,
        )?;
    }
    tape::compile_into(&layout, layout.id("tree").unwrap(), rec, &dst, &mut words, &mut spec)?;
    // A parent replays its child's unified argument, which draws tail
    // challenges for the child's extension regions. Even a leaf with
    // no receiver rows needs one region without rows, at the
    // geometry of the Step's line fold and with no tail lane.
    let mut rowless = RowBinExtRegion::new(line, gate::VARS - 9, 0);
    rowless.tail_lane_end = 0;
    spec.binext_regions.push(rowless);
    let mut public = vec![];
    let rows = wrap::rows(
        &layout,
        layout.id("tree").unwrap(),
        &wrap::compact_params(layout.committed_vars())?,
    )?;
    super::super::work::base(
        &layout,
        program,
        start,
        stated,
        rows,
        &mut words,
        &mut spec,
        &mut public,
    )?;
    let verified = match start {
        Start::Verified(rec) => Some(rec),
        _ => None,
    };
    if let Some(rec) = verified {
        leaf_rows::install(&layout, rec, values, program, &mut words, &mut spec)?;
    }
    let mut a = successor::childless(layout, words, spec)?;
    base_bind(programs.form(), &mut a, &mut public, step, tree, verified.filter(|r| r.defers()))?;
    Ok((a, public))
}

impl Cycle {
    /// Register a cycle whose first state is `initial`, over the compact
    /// table.
    pub fn register(program: Program, initial: Vec<u64>) -> Result<Self, StepError> {
        Self::register_sized(program, Start::Constant(initial), Size::Compact)
    }

    /// [`Self::register`] over a table of the given size. The size is
    /// part of the registration: keys of different sizes have different
    /// digests and accept none of each other's receipts.
    pub fn register_sized(
        program: Program,
        start: Start,
        size: Size,
    ) -> Result<Self, StepError> {
        let programs = Programs {
            step: &program,
            join: None,
            shared: None,
            lift: LIFT,
            deferred: false,
            leaf_rows: leaf_rows::room(&start),
        };
        let (a, _) = leaf(programs, &start, None, None, &[0; 50], None, size.vars())
            .map_err(StepError::Verifier)?;
        Self::settle(a.key, program, None, None, start, vec![]).map_err(StepError::Verifier)
    }

    /// Register a tree: leaves at the starts `start` admits, Steps that apply `step` to
    /// one child and Joins that apply `join` to two. The declared input
    /// state of `join` is the left child's state followed by the right
    /// child's, and its output state has the length of one. Any receipt
    /// of the registration is a child of a Step ([`Cycle::advance`]) or
    /// of a Join ([`Cycle::join`]), so independently advanced histories
    /// meet in any tree shape. Every key is 28 variables. The statement
    /// has as many public words as the wider of the two programs: a node
    /// of the other program publishes zeros after its own.
    ///
    /// The registration has a fourth key, of kind 3
    /// ([`Cycle::shared_key_digest`]): the Join of nodes their prover
    /// still holds, verified through one opening of all their tables
    /// ([`Cycle::join_shared`]). Its receipt states what the Joins of the
    /// same nodes in order state and every key takes it as a child. It
    /// takes two nodes here; [`Self::register_tree_with`] chooses.
    pub fn register_tree(
        step: Program,
        join: Program,
        start: Start,
    ) -> Result<Self, StepError> {
        Self::register_tree_with(step, join, start, 2)
    }

    /// [`Self::register_tree`] with a fourth key that takes `children`
    /// held nodes, two or four ([`Self::shared_arity`]), and applies `join`
    /// once per node after the first. The number is part of the
    /// registration: every key's table has that many child slots, so a
    /// tree of four leaves room for smaller programs and fewer of their
    /// hashes than a tree of two.
    ///
    /// The fourth key of a tree of four has the longest tape of any key
    /// (4,620 permutation calls for the payment tree, below the 4,813
    /// Keccak rows under its paths), past the 4,096 that sixteen binary
    /// powers of the transcript coordinate index: the fresh claims of such
    /// a registration carry seventeen ([`Self::transcript_powers`]).
    pub fn register_tree_with(
        step: Program,
        join: Program,
        start: Start,
        children: usize,
    ) -> Result<Self, StepError> {
        Self::register_tree_deferred(step, join, start, children, vec![])
    }

    /// [`Self::register_tree_with`] whose blend also holds the maps
    /// `deferred` at indices 4 to 7, under a third selector coordinate
    /// ([`Deferred`]): every fold is then of line degree 82. A verified leaf
    /// ([`Start::Verified`]) carries a claim on one of them, which the final
    /// receiver decides by evaluating it.
    pub fn register_tree_deferred(
        step: Program,
        join: Program,
        start: Start,
        children: usize,
        deferred: Vec<Deferred>,
    ) -> Result<Self, StepError> {
        let mut indices: Vec<usize> = deferred.iter().map(|d| d.index).collect();
        indices.sort_unstable();
        indices.dedup();
        if indices.len() != deferred.len() || indices.iter().any(|&i| i >= 4) {
            return Err(StepError::BadStatement("deferred maps take distinct indices below 4"));
        }
        if join.state_words() != 2 * step.state_words()
            || join.ports().state_out.len() != step.state_words()
            || join.copies() != 1
        {
            return Err(StepError::BadStatement(
                "a join program takes two states and leaves one",
            ));
        }
        if !matches!(children, 2 | 4) {
            return Err(StepError::BadStatement(
                "the fourth key of a tree takes two or four children",
            ));
        }
        let public = step.public_words().max(join.public_words());
        let (step, join) = (step.padded(public)?, join.padded(public)?);
        let comb = join.clone().repeated(children - 1)?;
        let programs = Programs {
            step: &step,
            join: Some(&join),
            shared: Some(&comb),
            lift: LIFT,
            deferred: !deferred.is_empty(),
            leaf_rows: leaf_rows::room(&start),
        };
        let (a, _) = leaf(
            programs,
            &start,
            None,
            None,
            &[0; 50],
            Some([&[0; 50]; 2]),
            Size::Wide.vars(),
        )
        .map_err(StepError::Verifier)?;
        Self::settle(a.key, step, Some(join), Some(comb), start, deferred).map_err(StepError::Verifier)
    }

    // Find the common message schedule of the leaf key and the keys that
    // verify any kind of child: the Step key, and in a tree the Join key
    // and the fourth key.
    fn settle(
        mut base: Key,
        program: Program,
        join: Option<Program>,
        shared: Option<Program>,
        start: Start,
        deferred: Vec<Deferred>,
    ) -> Result<Self, String> {
        let raw = base.spec.clone();
        let has_deferred = !deferred.is_empty();
        let rows_room = leaf_rows::room(&start);
        let blank = vec![0; base.spec.dynamic_positions.len()];
        let mut shape = None;
        // The fresh point's transcript powers: the fewest, until a key's
        // tape is found to need more. A leaf verifies no child and reads
        // no fresh point, so `base` does not depend on them.
        let mut lift = LIFT;
        // A registration compile of a node under `gate` over children of
        // the given keys, kinds and sizes, in a registration of `lift`
        // transcript powers. The key does not depend on the digests.
        let node = |lift: usize,
                    gate: ck::Gate,
                    children: &[(&Key, u64, Count)],
                    ids: [[u8; 50]; 4]|
         -> Result<Compiled, String> {
            let programs = Programs {
                step: &program,
                join: join.as_ref(),
                shared: shared.as_ref(),
                lift,
                deferred: has_deferred,
                leaf_rows: rows_room,
            };
            let inputs = children
                .iter()
                .map(|(key, ..)| Input::dummy(key))
                .collect::<Result<Vec<_>, _>>()?;
            let sizes: Vec<_> = children.iter().map(|&(_, kind, size)| (kind, size)).collect();
            let job = Job {
                base: ids[0],
                step: ids[1],
                join: ids[2],
                shared: ids[3],
                gate,
                children: &sizes,
                maps: None,
                quotient: None,
                programs,
                witness: None,
            };
            let children: Vec<_> = children
                .iter()
                .zip(&inputs)
                .map(|(&(key, kind, _), input)| Child {
                    key,
                    digest: job.digest(kind),
                    pins: &blank,
                    input,
                })
                .collect();
            let pool = match (gate, children.first()) {
                (ck::Gate::Shared(_), Some(first)) => {
                    Some(successor::dummy_pool(&first.key.pcs, children.len()))
                }
                _ => None,
            };
            compile_mode(&children, pool.as_ref(), true, job)
        };
        let zero = [0; 5];
        let one = [1, 0, 0, 0, 0];
        let tree = join.is_some();
        let fan = shared.as_ref().map_or(0, Program::children);
        for _ in 0..12 {
            let form = Form { tree, lift, deferred: has_deferred };
            let step_gate = form.step();
            let node = |gate, children: &[(&Key, u64, Count)], ids| node(lift, gate, children, ids);
            let base_id = base.spec.spec_digest();
            let ids = [base_id, [0; 50], [0; 50], [0; 50]];
            let mut next = node(step_gate, &[(&base, ck::LEAF, zero)], ids)?;
            // The keys of several children in a tree: the Join, which
            // verifies each of two children's own opening, and the fourth
            // key, which verifies one opening of all its children's tables.
            let mut pairs = vec![];
            if form.tree {
                for (gate, children) in [(ck::Gate::Join, 2), (ck::Gate::Shared(fan), fan)] {
                    let leaves = vec![(&base, ck::LEAF, zero); children];
                    pairs.push(node(gate, &leaves, ids)?);
                }
            }
            // The longest tape decides the transcript powers of every
            // fresh point of the registration. A key's tape does not
            // depend on them (a claim has `WIDTH` fields at any number),
            // so one more round of compiles settles it.
            let need = core::iter::once(&next)
                .chain(&pairs)
                .filter_map(|c| c.assembly.key.spec.transcript.as_ref())
                .map(|t| t.lift_width())
                .max()
                .unwrap_or(0);
            if need > lift {
                if need > MAX_LIFT {
                    return Err(format!(
                        "a key's transcript needs {need} binary powers of the transcript \
                         coordinate, past the {MAX_LIFT} a fresh point can carry"
                    ));
                }
                lift = need;
                shape = None;
                continue;
            }
            let mut specs = vec![&raw, &next.assembly.key.spec];
            specs.extend(pairs.iter().map(|c| &c.assembly.key.spec));
            let union = Shape::union(&specs)?;
            if shape.as_ref() == Some(&union) {
                normalized(&mut next, &union)?;
                let step = next.assembly.key;
                let step_id = step.spec.spec_digest();
                let mut two = vec![];
                for mut c in pairs {
                    normalized(&mut c, &union)?;
                    if c.query != next.query || c.taps != next.taps {
                        return Err("a key of two children reads another fresh query".into());
                    }
                    let id = c.assembly.key.spec.spec_digest();
                    two.push((Some(c.assembly.key), id));
                }
                let mut two = two.into_iter();
                let (join_key, join_id) = two.next().unwrap_or((None, [0; 50]));
                let (shared_key, shared_id) = two.next().unwrap_or((None, [0; 50]));
                let ids = [base_id, step_id, join_id, shared_id];
                // Every key is the same key over every kind of child.
                let mut cases: Vec<(ck::Gate, &Key, Vec<(&Key, u64, Count)>)> =
                    vec![(step_gate, &step, vec![(&step, ck::STEP, one)])];
                if let (Some(join), Some(shared)) = (&join_key, &shared_key) {
                    let l = (&base, ck::LEAF, zero);
                    let s = (&step, ck::STEP, one);
                    let j = (join, ck::JOIN, one);
                    let f = (shared, ck::SHARED, one);
                    cases.extend([
                        (step_gate, &step, vec![j]),
                        (step_gate, &step, vec![f]),
                        (ck::Gate::Join, join, vec![s, j]),
                        (ck::Gate::Join, join, vec![j, l]),
                        (ck::Gate::Join, join, vec![f, s]),
                    ]);
                    // The fourth key over children of every kind, in
                    // every slot parity.
                    for kinds in [[s, j, l, f], [f, l, j, s]] {
                        let children = (0..fan).map(|i| kinds[i % 4]).collect();
                        cases.push((ck::Gate::Shared(fan), shared, children));
                    }
                }
                for (gate, key, children) in cases {
                    let mut check = node(gate, &children, ids)?;
                    normalized(&mut check, &union)?;
                    if !key.same_registration(&check.assembly.key)
                        || next.query != check.query
                        || next.taps != check.taps
                    {
                        return Err("a recursive key did not reproduce its registration".into());
                    }
                }
                // A key's evaluation is recorded without the others'.
                let keys = [Some(&base), Some(&step), join_key.as_ref(), shared_key.as_ref()];
                let draws = next.query.len();
                let mut codes = dsig_field::par::map_range(keys.len(), 1, |i| {
                    let code = |k: &Key| crate::key_weight::Code::new(&k.layout, &k.spec, super::standard_claims::PRIORS, draws, form.lift);
                    keys[i].map(code).transpose()
                })
                .into_iter();
                let mut code = || codes.next().expect("a code a key");
                let codes = [code()?, code()?, code()?, code()?];
                let maps = Maps {
                    codes,
                    regs: std::sync::Mutex::new(vec![]),
                    deferred,
                    form,
                    base,
                    step,
                    join: join_key,
                    shared: shared_key,
                    shape: union,
                    q: next.query,
                    taps: next.taps,
                    base_id,
                    step_id,
                    join_id,
                    shared_id,
                };
                if maps.at(&[E::ZERO; S])? != E::ZERO {
                    return Err("cycle base has no neutral carry".into());
                }
                return Ok(Self {
                    maps,
                    program,
                    join,
                    shared,
                    start,
                });
            }
            base.spec = raw.clone();
            union.apply(&base.layout, &mut base.spec)?;
            shape = Some(union);
        }
        Err("no stable compact schedule".into())
    }

    /// The parameters every key of the registration opens its table under.
    pub fn opening_params(&self) -> &dsig_binfield::pcs::BinPcsParams {
        &self.maps.step.pcs
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The join program of a tree registration.
    pub fn join_program(&self) -> Option<&Program> {
        self.join.as_ref()
    }

    /// Digests of the registered Base and Step keys. Two registrations
    /// with equal digests enforce the same equations.
    pub fn key_digests(&self) -> [[u8; 50]; 2] {
        [self.maps.base_id, self.maps.step_id]
    }

    /// Digest of the registered Join key of a tree registration.
    pub fn join_key_digest(&self) -> Option<[u8; 50]> {
        self.maps.join.as_ref().map(|_| self.maps.join_id)
    }

    /// Digest of the registered fourth key (kind 3) of a tree
    /// registration.
    pub fn shared_key_digest(&self) -> Option<[u8; 50]> {
        self.maps.shared.as_ref().map(|_| self.maps.shared_id)
    }

    /// How many held nodes [`Self::join_shared`] takes, in a tree
    /// registration: the children of the fourth key, which the
    /// registration chose ([`Self::register_tree_with`]). Callers size
    /// their batches by it.
    pub fn shared_arity(&self) -> Option<usize> {
        self.shared.as_ref().map(Program::children)
    }

    /// Binary powers of the transcript coordinate in every fresh claim of
    /// the registration: sixteen, or as many as the stream words of its
    /// longest tape need, sixteen words a permutation call.
    pub fn transcript_powers(&self) -> usize {
        self.maps.form.lift
    }

    /// Table variables, public words, local query fields, transcript
    /// calls and structured regions of the Step key.
    pub fn dimensions(&self) -> (usize, usize, usize, usize, usize) {
        let k = &self.maps.step;
        (
            k.layout.bit_vars(),
            k.spec.dynamic_positions.len(),
            self.maps.q.len(),
            k.spec.transcript.as_ref().unwrap().t_calls,
            k.spec.word_regions.len() + k.spec.binext_regions.len(),
        )
    }

    pub fn link_dimensions(&self) -> (usize, usize, usize) {
        self.maps.step.spec.link_dims()
    }

    /// Keccak rows between the Step transcript and the rows this program
    /// already reserves. Each further hash port or digest block takes one.
    pub fn free_hash_instances(&self) -> usize {
        let c = self.program.capacity();
        let k = &self.maps.step;
        let calls = k.spec.transcript.as_ref().unwrap().t_calls;
        let base = k
            .layout
            .id("tree")
            .and_then(|tree| wrap::rows(&k.layout, tree, &k.pcs).ok())
            .map_or(0, |rows| rows.base);
        base.saturating_sub(c.digest_blocks + c.hashes + calls)
    }

    /// The Keccak rows of the key of kind `kind` (0 a leaf, 1 a Step,
    /// 2 a Join, 3 the fourth key of a tree): the rows of the segment,
    /// the rows its openings' Merkle paths take, the calls of its
    /// transcript, and the rows its program's hash ports and digest
    /// blocks reserve. The rest are free.
    pub fn hash_rows(&self, kind: u64) -> Option<[usize; 4]> {
        let (k, _) = self.maps.key(kind)?;
        let tree = k.layout.id("tree")?;
        let rows = wrap::rows(&k.layout, tree, &k.pcs).ok()?;
        let program = match (kind, &self.join, &self.shared) {
            (ck::JOIN, Some(join), _) => join,
            (ck::SHARED, _, Some(comb)) => comb,
            _ => &self.program,
        };
        let c = program.capacity();
        let leaf_paths = match (kind, &self.start) {
            (ck::LEAF, Start::Verified(rec)) => rec.path_rows(),
            _ => 0,
        };
        Some([
            rows.instances,
            rows.instances - rows.base + leaf_paths,
            k.spec.transcript.as_ref()?.t_calls,
            c.digest_blocks + c.hashes,
        ])
    }

    /// Name and variables of every segment of the table, which every key
    /// of the registration is proved over.
    pub fn segments(&self) -> Vec<(String, usize)> {
        let layout = &self.maps.step.layout;
        layout
            .segments()
            .iter()
            .map(|s| (s.name.clone(), s.vars))
            .collect()
    }

    /// Bits of the table not occupied by any segment.
    pub fn free_table_bits(&self) -> usize {
        let layout = &self.maps.step.layout;
        (1usize << layout.bit_vars())
            - layout
                .segments()
                .iter()
                .map(|s| 1usize << s.vars)
                .sum::<usize>()
    }

    fn public(&self, kind: u64, count: Count, carry: &[E], work: &[u64]) -> Vec<u64> {
        let mut public = work.to_vec();
        public.push(kind);
        public.extend(digest_words(&self.maps.step_id));
        if self.maps.form.tree {
            public.extend(digest_words(&self.maps.join_id));
            public.extend(digest_words(&self.maps.shared_id));
        }
        public.extend(count);
        encode(&mut public, carry);
        public
    }
}
/// Print, under `DSIG_SLAB_TRACE`, each segment of a node's table: its bits, the bits of its
/// nonzero words, and the bits up to its last nonzero word.
fn trace_occupancy(kind: u64, layout: &Layout, words: &[u64]) {
    let (mut size, mut nonzero, mut reach) = (0usize, 0usize, 0usize);
    for s in layout.segments() {
        let range = (s.offset >> 6)..((s.offset >> 6) + (1usize << s.vars.saturating_sub(6)));
        let seg = &words[range];
        let n = seg.iter().filter(|&&w| w != 0).count();
        let last = seg.iter().rposition(|&w| w != 0).map_or(0, |i| i + 1);
        eprintln!(
            "[cycle] kind {kind} segment {:<10} 2^{} bits, nonzero words {} ({} bits), to last nonzero word {} bits",
            s.name, s.vars, n, 64 * n, 64 * last
        );
        size += 1 << s.vars;
        nonzero += 64 * n;
        reach += 64 * last;
    }
    eprintln!(
        "[cycle] kind {kind} table 2^{} bits: segments {size} bits, nonzero {nonzero} bits, to last nonzero word {reach} bits",
        layout.bit_vars()
    );
}

/// How the last node of a receipt is opened.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ending {
    /// BinPcs, transparent: the receipt can be advanced.
    Open,
    /// The Ring71 lattice wrap: compression, ends the history.
    Lattice,
    /// The hiding mode on the uniform opening: ends the history.
    Sealed,
}
struct Frame<'a> {
    /// The kind word of the receipt's statement.
    kind: u64,
    carry: Vec<E>,
    work: Vec<u64>,
    proof: &'a [u8],
}
// Without a Join key a receipt of size zero is a leaf and every other
// receipt is a Step.
fn kind(count: Count) -> u64 {
    if count == [0; 5] { ck::LEAF } else { ck::STEP }
}
// left + right + 1 as five-word unsigned integers, without wrap.
fn sum(left: Count, right: Count) -> Result<Count, StepError> {
    let mut out = [0; 5];
    let mut carry = 1u128;
    for i in 0..5 {
        let v = left[i] as u128 + right[i] as u128 + carry;
        out[i] = v as u64;
        carry = v >> 64;
    }
    if carry != 0 {
        return Err(StepError::BadStatement("cycle counter exhausted"));
    }
    Ok(out)
}
fn increment(old: Count) -> Result<Count, StepError> {
    sum(old, [0; 5])
}
impl Cycle {
    fn read<'a>(&self, count: Count, bytes: &'a [u8]) -> Result<Frame<'a>, StepError> {
        let mut r = Reader::new(bytes);
        r.tag(WIRE).ok_or(StepError::Codec)?;
        for expected in count {
            if r.word() != Some(expected) {
                return Err(StepError::BadStatement("wrong cycle count"));
            }
        }
        // A tree receipt says which key it is under. Size zero is a leaf
        // and nothing else is.
        let kind = if self.maps.form.tree {
            r.word().ok_or(StepError::Codec)?
        } else {
            kind(count)
        };
        if (kind == ck::LEAF) != (count == [0; 5]) || self.maps.key(kind).is_none() {
            return Err(StepError::BadStatement("wrong cycle kind"));
        }
        let mut work = vec![0; self.program.statement_words()];
        for word in &mut work {
            *word = r.word().ok_or(StepError::Codec)?;
        }
        let carry = r.exts(WIDTH).ok_or(StepError::Codec)?;
        Ok(Frame {
            kind,
            carry,
            work,
            proof: r.rest(),
        })
    }

    /// Decide a receipt for the receiver's own size `count`, and return
    /// the statement it proves. Compare `state` and `digest` with the
    /// expected values. [`Program::digest`]
    /// recomputes a requested history.
    pub fn verify(&self, count: Count, bytes: &[u8]) -> Result<Accepted, StepError> {
        self.decide(count, bytes, Ending::Open)
    }

    fn decide(&self, count: Count, bytes: &[u8], ending: Ending) -> Result<Accepted, StepError> {
        let frame = self.read(count, bytes)?;
        let (key, pins) = self.pins(&frame, count)?;
        match ending {
            Ending::Open => key.verify_values(&pins, frame.proof),
            Ending::Lattice => terminal::verify(key, &pins, frame.proof),
            Ending::Sealed => terminal::verify_sealed(key, &pins, frame.proof),
        }
        .map_err(StepError::Verifier)?;
        self.accept(frame)
    }

    // The key of a frame's kind and the statement the receiver rebuilds
    // from the frame and its own size `count`.
    fn pins(&self, frame: &Frame<'_>, count: Count) -> Result<(&Key, Vec<u64>), StepError> {
        let pins = self.public(frame.kind, count, &frame.carry, &frame.work);
        let (key, _) = self.maps.key(frame.kind).ok_or(StepError::Codec)?;
        Ok((key, pins))
    }

    // The terminal check of a frame whose proof was accepted, and the
    // statement it proves.
    fn accept(&self, frame: Frame<'_>) -> Result<Accepted, StepError> {
        if self
            .maps
            .at(&frame.carry[..S])
            .map_err(StepError::Verifier)?
            != frame.carry[S]
        {
            return Err(StepError::Verifier("cycle terminal scalar".into()));
        }
        // The words the receipt's own program publishes. A statement
        // wider than them holds zeros up to the digest.
        let s = self.program.state_words();
        let m = match (frame.kind, &self.join) {
            (ck::JOIN | ck::SHARED, Some(join)) => join.public_words(),
            _ => self.program.public_words(),
        };
        let digest = frame.work.len() - 4;
        Ok(Accepted {
            state: frame.work[..s].to_vec(),
            public: frame.work[s..s + m].to_vec(),
            digest: frame.work[digest..].try_into().unwrap(),
        })
    }

    // Check a compiled node against the registration and its statement,
    // salt its table and write its frame up to the proof. Returns the key,
    // its digest, the frame head, the statement and the table.
    #[allow(clippy::type_complexity)]
    fn frame(
        &self,
        node: Node,
        seed: [u8; 32],
    ) -> Result<(&Key, [u8; 50], Vec<u8>, Vec<u64>, Vec<u64>), StepError> {
        let Node {
            kind,
            count,
            assembly: mut a,
            public,
        } = node;
        let k = &mut a.key;
        self.maps
            .shape
            .apply(&k.layout, &mut k.spec)
            .map_err(StepError::Prover)?;
        let (key, id) = self.maps.key(kind).ok_or(StepError::Codec)?;
        if !key.same_registration(&a.key) {
            return Err(StepError::BadStatement("cycle registration drift"));
        }
        let carry = decode(&public[public.len() - WIDTH * 5..]);
        let end = public.len() - self.maps.form.extra();
        let work = public[end - self.program.statement_words()..end].to_vec();
        if self.public(kind, count, &carry, &work) != public {
            return Err(StepError::BadStatement("cycle statement drift"));
        }
        // Four words of the line segment that no row reads. With them the
        // commitment, and so every draw of this node's transcript, is not
        // a function of the statement and witness alone. The carry a
        // parent derives from those draws is then no check on a guessed
        // history (PanZk.Zkvm.CycleSeal.carry_eq_sim).
        let layout = &a.key.layout;
        let at = layout.word_range(layout.id("line").unwrap()).start + gate::OLD_WORD + 8 * WIDTH;
        let mut salt = XofRng::bound(seed, b"dsig-sheetpan/cycle/salt", &[], &[]);
        for word in &mut a.words[at..at + 4] {
            *word = salt.next_u64();
        }
        let mut w = Writer::new();
        w.tag(WIRE);
        for value in count {
            w.word(value);
        }
        if self.maps.form.tree {
            w.word(kind);
        }
        for x in work {
            w.word(x);
        }
        w.exts(&carry);
        Ok((key, id, w.finish(), public, a.words))
    }

    /// Prove a compiled node and end it as `ending` says. An open node is
    /// held, then closed.
    fn issue(&self, node: Node, seed: [u8; 32], ending: Ending) -> Result<Vec<u8>, StepError> {
        if ending == Ending::Open {
            return self.close(self.hold(node, seed)?);
        }
        let (key, _, mut bytes, public, words) = self.frame(node, seed)?;
        let proof = match ending {
            Ending::Sealed => terminal::prove_sealed(key, &public, words, seed),
            _ => terminal::prove(key, &public, words, seed),
        }
        .map_err(StepError::Prover)?;
        bytes.extend(proof);
        Ok(bytes)
    }

    fn hold(&self, node: Node, seed: [u8; 32]) -> Result<Held, StepError> {
        let (kind, count) = (node.kind, node.count);
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let (key, id, head, public, words) = self.frame(node, seed)?;
        phase.lap("cycle/frame: the node against its registration and statement");
        if dsig_slab::slab::trace_enabled() {
            trace_occupancy(kind, &key.layout, &words);
        }
        let proof = key
            .prove_held(&public, words, seed)
            .map_err(StepError::Prover)?;
        Ok(Held {
            kind,
            count,
            id,
            head,
            proof,
        })
    }

    // The key of this registration that proved a held node.
    fn held_key(&self, node: &Held) -> Result<&Key, StepError> {
        match self.maps.key(node.kind) {
            Some((key, id)) if id == node.id => Ok(key),
            _ => Err(StepError::BadStatement("held node of another registration")),
        }
    }

    /// Open a held node alone: the ordinary receipt that [`Self::verify`]
    /// decides and a later node takes as a child.
    pub fn close(&self, node: Held) -> Result<Vec<u8>, StepError> {
        let key = self.held_key(&node)?;
        let Held {
            mut head, proof, ..
        } = node;
        head.extend(key.close(proof).map_err(StepError::Prover)?);
        Ok(head)
    }

    /// Open `2^k` held nodes (`k >= 1`) of this registration with one
    /// opening. The bundle is each node's frame with its root and claim
    /// batch in place of its own opening, in the given order, then one
    /// opening of every node's table ([`dsig_binfield::pcs::forest`]),
    /// whose transcript continues from every node's own. A receiver
    /// decides it with [`Self::verify_bundle`] for the nodes' sizes in this
    /// order. Bundled nodes are not receipts a later node takes as children.
    pub fn bundle(&self, nodes: Vec<Held>) -> Result<Vec<u8>, StepError> {
        let n = nodes.len();
        if n < 2 || !n.is_power_of_two() || n > forest::MAX_TABLES {
            return Err(StepError::BadStatement("a bundle holds 2^k nodes, k >= 1"));
        }
        let mut w = Writer::new();
        w.tag(BUNDLE);
        w.count(n);
        for node in &nodes {
            let key = self.held_key(node)?;
            let packet = key.held_packet(&node.proof);
            w.count(node.head.len() + packet.len());
            w.part(&node.head);
            w.part(&packet);
        }
        let proofs: Vec<_> = nodes.into_iter().map(|n| n.proof).collect();
        let opening =
            opening::open_bundle(&self.maps.step.pcs, &proofs).map_err(StepError::Prover)?;
        w.part(&opening.to_bytes());
        Ok(w.finish())
    }

    /// Decide a bundle ([`Self::bundle`]) for the receiver's own sizes
    /// `counts`, in order, and return the statement of each node. Each node
    /// is decided as [`Self::verify`] decides a receipt: its statement
    /// rebuilt from its frame and size, its proof replayed and its carry's
    /// terminal check; the one opening of the bundle stands in for each
    /// node's own.
    pub fn verify_bundle(&self, counts: &[Count], bytes: &[u8]) -> Result<Vec<Accepted>, StepError> {
        let mut r = Reader::new(bytes);
        r.tag(BUNDLE).ok_or(StepError::Codec)?;
        if r.count() != Some(counts.len()) {
            return Err(StepError::BadStatement("wrong bundle size"));
        }
        let pcs = &self.maps.step.pcs;
        let mut replayed = Vec::with_capacity(counts.len());
        let mut accepted = Vec::with_capacity(counts.len());
        for &count in counts {
            let len = r.count().ok_or(StepError::Codec)?;
            let frame = self.read(count, r.part(len).ok_or(StepError::Codec)?)?;
            let (key, pins) = self.pins(&frame, count)?;
            if key.pcs != *pcs {
                return Err(StepError::Codec);
            }
            replayed.push(
                key.replay_held(&pins, frame.proof)
                    .map_err(StepError::Verifier)?,
            );
            accepted.push(self.accept(frame)?);
        }
        let proof = forest::ForestProof::from_bytes(r.rest(), DigestWidth::W48).ok_or(StepError::Codec)?;
        opening::verify_bundle(pcs, &replayed, &proof).map_err(StepError::Verifier)?;
        Ok(accepted)
    }

    fn programs(&self) -> Programs<'_> {
        Programs {
            step: &self.program,
            join: self.join.as_ref(),
            shared: self.shared.as_ref(),
            lift: self.maps.form.lift,
            deferred: self.maps.form.deferred,
            leaf_rows: leaf_rows::room(&self.start),
        }
    }

    /// Prove the leaf of a cycle registered with a constant start
    /// ([`Cycle::register`], or [`Cycle::register_tree`] at
    /// `Start::Constant`).
    pub fn leaf(&self, seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        self.close(self.leaf_held(seed)?)
    }

    /// [`Self::leaf`] without its opening.
    pub fn leaf_held(&self, seed: [u8; 32]) -> Result<Held, StepError> {
        let Start::Constant(initial) = &self.start else {
            return Err(StepError::BadStatement("the leaf states its start: use leaf_at"));
        };
        self.leaf_at_held(initial, seed)
    }

    /// Prove a leaf that states the first state `start`, which the
    /// registration must admit: its constant, any state for
    /// `Start::Stated`, a state whose leaf digest is the checkpoint for
    /// `Start::Checkpoint`.
    pub fn leaf_at(&self, start: &[u64], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        self.close(self.leaf_at_held(start, seed)?)
    }

    /// [`Self::leaf_at`] without its opening.
    pub fn leaf_at_held(&self, start: &[u64], seed: [u8; 32]) -> Result<Held, StepError> {
        self.leaf_node(start, None, seed)
    }

    /// The verified leaf ([`Start::Verified`]) that states `start`, its
    /// recorded rows run on `values`: the flat proof's received values and
    /// challenges, each at its slot of the `leafrows` segment. Its carry
    /// claims the registration's deferred map at the recorded point.
    pub fn leaf_verified_held(
        &self,
        start: &[u64],
        values: &[(usize, E)],
        seed: [u8; 32],
    ) -> Result<Held, StepError> {
        if !matches!(self.start, Start::Verified(_)) {
            return Err(StepError::BadStatement("the registration's leaf is not verified"));
        }
        self.leaf_node(start, Some(leaf_rows::Values::Slots(values)), seed)
    }

    /// The leaf that checks a whole proof ([`Recorded::proof`]) whose verifier has the streams `streams` and whose statement's varying
    /// words are `start`. The streams are a witness: a proof that its verifier refuses gives no leaf.
    pub fn leaf_proof_held(&self, start: &[u64], streams: &Streams, seed: [u8; 32]) -> Result<Held, StepError> {
        if !matches!(self.start, Start::Verified(_)) {
            return Err(StepError::BadStatement("the registration's leaf is not verified"));
        }
        self.leaf_node(start, Some(leaf_rows::Values::Proof(streams)), seed)
    }

    /// The table of the leaf of a whole proof, for tests that look for what its constraints let pass.
    #[doc(hidden)]
    pub fn leaf_table(&self, start: &[u64], streams: &Streams) -> Result<LeafTable, StepError> {
        let m = &self.maps;
        let tree = m.form.tree.then_some([&m.join_id, &m.shared_id]);
        let values = Some(leaf_rows::Values::Proof(streams));
        let (a, public) = leaf(self.programs(), &self.start, Some(start), values, &m.step_id, tree, m.step.layout.bit_vars())
            .map_err(StepError::Prover)?;
        Ok(LeafTable { assembly: a, public })
    }

    fn leaf_node(&self, start: &[u64], values: Option<leaf_rows::Values<'_>>, seed: [u8; 32]) -> Result<Held, StepError> {
        let m = &self.maps;
        let vars = m.step.layout.bit_vars();
        let tree = m.form.tree.then_some([&m.join_id, &m.shared_id]);
        let (assembly, public) =
            leaf(self.programs(), &self.start, Some(start), values, &m.step_id, tree, vars)
                .map_err(StepError::Prover)?;
        let node = Node {
            kind: ck::LEAF,
            count: [0; 5],
            assembly,
            public,
        };
        self.hold(node, seed)
    }

    /// The line restriction's quotient by T(T+1), as an honest issuer
    /// computes it for [`Self::advance_with_quotient`].
    pub fn quotient(&self, old: &[E], fresh: &[E], out: &mut [E]) -> Result<(), String> {
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let q = line_poly::prove(old, fresh, self.maps.form.degree(), |x| self.maps.at(x))?;
        phase.lap("cycle/line quotient: the registered map at every node of the line");
        out.copy_from_slice(&q);
        Ok(())
    }

    /// Prove one application of the program from only the predecessor
    /// receipt at `count`. `witness` assigns every program word and starts
    /// at the predecessor's state. The predecessor is not decided here.
    /// Its claim is merged into the new terminal equation.
    pub fn advance(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        self.close(self.advance_held(count, bytes, witness, seed)?)
    }

    /// [`Self::advance`] without the new node's opening. The predecessor
    /// is a closed receipt.
    pub fn advance_held(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Held, StepError> {
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let frame = self.read(count, bytes)?;
        self.program
            .check(&frame.work[..self.program.state_words()], witness)?;
        phase.lap("cycle/step: the program on the witness");
        let node = self.step_node(frame, count, witness, |old, fresh, out| {
            self.quotient(old, fresh, out)
        })?;
        phase.lap("cycle/step: the child's verifier, the line fold and the key's table");
        self.hold(node, seed)
    }

    /// Prove a candidate assignment without evaluating the program first,
    /// and delegate the line restriction. The inputs end in (b, s), and
    /// `out` holds ascending coefficients of the quotient by T(T+1),
    /// supplied before the merge draw. Neither the witness nor the
    /// quotient is trusted. A wrong one gives a receipt that `verify`
    /// rejects.
    pub fn advance_with_quotient(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
    ) -> Result<Vec<u8>, StepError> {
        let frame = self.read(count, bytes)?;
        self.advance_frame(frame, count, witness, seed, fill, Ending::Open)
    }

    fn advance_frame(
        &self,
        frame: Frame<'_>,
        count: Count,
        witness: &[u64],
        seed: [u8; 32],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
        ending: Ending,
    ) -> Result<Vec<u8>, StepError> {
        let node = self.step_node(frame, count, witness, fill)?;
        self.issue(node, seed, ending)
    }

    // Compile a Step over the receipt `frame` of size `count`.
    fn step_node(
        &self,
        frame: Frame<'_>,
        count: Count,
        witness: &[u64],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
    ) -> Result<Node, StepError> {
        if witness.len() != self.program.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        let next = increment(count)?;
        let pins = self.public(frame.kind, count, &frame.carry, &frame.work);
        let input = Input::read(&mut Reader::new(frame.proof))?;
        let m = &self.maps;
        let (child, id) = m.key(frame.kind).ok_or(StepError::Codec)?;
        let job = Job {
            base: m.base_id,
            step: m.step_id,
            join: m.join_id,
            shared: m.shared_id,
            gate: m.form.step(),
            children: &[(frame.kind, count)],
            maps: Some(m),
            quotient: Some(&fill),
            programs: self.programs(),
            witness: Some(witness),
        };
        let c = compile_mode(
            &[Child {
                key: child,
                digest: id,
                pins: &pins,
                input: &input,
            }],
            None,
            false,
            job,
        )
        .map_err(StepError::Prover)?;
        Ok(Node {
            kind: ck::STEP,
            count: next,
            assembly: c.assembly,
            public: c.public,
        })
    }

    /// Join two receipts of a tree registration into one of size
    /// `left + right + 1`. `witness` assigns every word of the join
    /// program and starts at the left state followed by the right state.
    /// Neither receipt is decided here: both claims are merged into the
    /// new terminal equation. The joined receipt is an ordinary child of
    /// a later [`Self::advance`] or [`Self::join`].
    pub fn join(
        &self,
        left: (Count, &[u8]),
        right: (Count, &[u8]),
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        self.close(self.join_held(left, right, witness, seed)?)
    }

    /// [`Self::join`] without the new node's opening. The two children are
    /// closed receipts.
    pub fn join_held(
        &self,
        left: (Count, &[u8]),
        right: (Count, &[u8]),
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Held, StepError> {
        self.join_node(left, right, witness, seed, true)
    }

    /// Prove a candidate Join without the issuer's check: the witness is
    /// not evaluated against the join program and is not trusted. A
    /// witness outside the join relation gives a receipt that `verify`
    /// does not accept.
    pub fn join_candidate(
        &self,
        left: (Count, &[u8]),
        right: (Count, &[u8]),
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        self.close(self.join_node(left, right, witness, seed, false)?)
    }

    fn join_node(
        &self,
        left: (Count, &[u8]),
        right: (Count, &[u8]),
        witness: &[u64],
        seed: [u8; 32],
        checked: bool,
    ) -> Result<Held, StepError> {
        let program = self
            .join
            .as_ref()
            .ok_or(StepError::BadStatement("cycle has no Join key"))?;
        if witness.len() != program.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        let mut phase = dsig_slab::slab::PhaseTimer::start();
        let frames = [self.read(left.0, left.1)?, self.read(right.0, right.1)?];
        if checked {
            let s = self.program.state_words();
            let old: Vec<u64> = frames.iter().flat_map(|f| &f.work[..s]).copied().collect();
            program.check(&old, witness)?;
        }
        let count = sum(left.0, right.0)?;
        let m = &self.maps;
        let mut pins = vec![];
        let mut inputs = vec![];
        for (frame, size) in frames.iter().zip([left.0, right.0]) {
            pins.push(self.public(frame.kind, size, &frame.carry, &frame.work));
            inputs.push(Input::read(&mut Reader::new(frame.proof))?);
        }
        let fill = |old: &[E], fresh: &[E], out: &mut [E]| self.quotient(old, fresh, out);
        let job = Job {
            base: m.base_id,
            step: m.step_id,
            join: m.join_id,
            shared: m.shared_id,
            gate: ck::Gate::Join,
            children: &[(frames[0].kind, left.0), (frames[1].kind, right.0)],
            maps: Some(m),
            quotient: Some(&fill),
            programs: self.programs(),
            witness: Some(witness),
        };
        let mut children = vec![];
        for (i, frame) in frames.iter().enumerate() {
            let (key, digest) = m.key(frame.kind).ok_or(StepError::Codec)?;
            children.push(Child {
                key,
                digest,
                pins: &pins[i],
                input: &inputs[i],
            });
        }
        let c = compile_mode(&children, None, false, job).map_err(StepError::Prover)?;
        phase.lap("cycle/join: the program, the children's verifiers, the line folds and the key's table");
        let node = Node {
            kind: ck::JOIN,
            count,
            assembly: c.assembly,
            public: c.public,
        };
        self.hold(node, seed)
    }

    /// Join the nodes this prover still holds, [`Self::shared_arity`] of
    /// them ([`Self::leaf_held`], [`Self::advance_held`],
    /// [`Self::join_held`], [`Self::join_shared_held`]), into one receipt
    /// under the fourth key of a tree registration (kind 3). It states
    /// what joining them in order states: the first with the second, the
    /// result with the third, and so on, one application of the join
    /// program per node after the first, so its size is the sum of the
    /// nodes' sizes plus one per application. `witness` is the trace of
    /// each application in order (`Program::trace`): the first starts at
    /// the first node's state followed by the second's, as in
    /// [`Self::join`], and each later one at the state the one before
    /// leaves followed by the next node's.
    ///
    /// The children have no openings of their own: the new node verifies
    /// their proofs and one opening of all their tables
    /// ([`dsig_binfield::pcs::forest`]), which only a prover holding every
    /// table can make. So the children are consumed, and exist as
    /// receipts nowhere. The joined receipt is an ordinary receipt: a
    /// receiver decides it with [`Self::verify`], and it is a child of a
    /// later [`Self::advance`], [`Self::join`] or `join_shared`.
    pub fn join_shared(
        &self,
        children: Vec<Held>,
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        self.close(self.join_shared_held(children, witness, seed)?)
    }

    /// [`Self::join_shared`] without the new node's opening.
    pub fn join_shared_held(
        &self,
        children: Vec<Held>,
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Held, StepError> {
        let program = self
            .shared
            .as_ref()
            .ok_or(StepError::BadStatement("cycle has no Join key"))?;
        if witness.len() != program.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        if children.len() != program.children() {
            return Err(StepError::BadStatement(
                "the shared-opening Join takes as many held nodes as its gate has children",
            ));
        }
        let m = &self.maps;
        let s = self.program.state_words();
        let mut old = vec![];
        let mut sizes = vec![];
        let mut pins = vec![];
        let mut inputs = vec![];
        for node in &children {
            self.held_key(node)?;
            let frame = self.read(node.count, &node.head)?;
            if frame.kind != node.kind || !frame.proof.is_empty() {
                return Err(StepError::Codec);
            }
            old.extend_from_slice(&frame.work[..s]);
            sizes.push((frame.kind, node.count));
            pins.push(self.public(frame.kind, node.count, &frame.carry, &frame.work));
            inputs.push(Input::held(&node.proof)?);
        }
        program.check(&old, witness)?;
        let mut count = sizes[0].1;
        for &(_, size) in &sizes[1..] {
            count = sum(count, size)?;
        }
        let proofs: Vec<_> = children.into_iter().map(|node| node.proof).collect();
        let pool = opening::open_bundle(&m.step.pcs, &proofs).map_err(StepError::Prover)?;
        let fill = |old: &[E], fresh: &[E], out: &mut [E]| self.quotient(old, fresh, out);
        let job = Job {
            base: m.base_id,
            step: m.step_id,
            join: m.join_id,
            shared: m.shared_id,
            gate: ck::Gate::Shared(sizes.len()),
            children: &sizes,
            maps: Some(m),
            quotient: Some(&fill),
            programs: self.programs(),
            witness: Some(witness),
        };
        let mut kids = vec![];
        for (i, &(kind, _)) in sizes.iter().enumerate() {
            let (key, digest) = m.key(kind).ok_or(StepError::Codec)?;
            kids.push(Child {
                key,
                digest,
                pins: &pins[i],
                input: &inputs[i],
            });
        }
        let c = compile_mode(&kids, Some(&pool), false, job).map_err(StepError::Prover)?;
        let node = Node {
            kind: ck::SHARED,
            count,
            assembly: c.assembly,
            public: c.public,
        };
        self.hold(node, seed)
    }
}

#[path = "terminal.rs"]
mod terminal;
