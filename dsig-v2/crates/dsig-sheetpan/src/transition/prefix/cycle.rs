//! Fixed-width repetition over an SFQ1 anchor. A base adapter and one
//! recursive step share a message schedule but have distinct equations.
use super::super::{
    cycle_key as ck, line_gate as gate, line_poly, pin_gate,
    uniform::Shape,
    work::{Digest, Program, Start},
};
use super::*;
use crate::structured::{RowBinExtTerm as Term, StructWordLin as W, StructWordRegion};
use crate::transcript_tape::SqueezeDstSpan;
use crate::unified::Powers;
use dsig_binfield::{BinExt as E, GF2_64, pcs::forest};

const WIDTH: usize = 224;
const B: usize = WIDTH - 2;
const S: usize = WIDTH - 1;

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
/// and its fresh claims have two selector coordinates.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Form {
    pub tree: bool,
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
    // The three power ladders (7, 15 and 15 fields) end at the selectors.
    const fn taps(self) -> usize {
        self.lo() - 37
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
    // `PanZk.Zkvm.CycleSound.budget` charges.
    const fn degree(self) -> usize {
        if self.tree { 81 } else { 80 }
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
/// The line segment of the fold of a Join's two folded claims.
pub(super) const MERGE: &str = "line2";

/// The registered programs: the Step's, and the Join's in a tree.
#[derive(Clone, Copy)]
pub(super) struct Programs<'a> {
    pub step: &'a Program,
    pub join: Option<&'a Program>,
}

impl Programs<'_> {
    pub(super) fn form(&self) -> Form {
        Form {
            tree: self.join.is_some(),
        }
    }
}

/// The registered programs and where the first state comes from.
#[derive(Clone, Copy)]
pub(super) struct Work<'a> {
    pub programs: Programs<'a>,
    pub start: &'a Start,
    pub tip_pin: usize,
}
#[derive(Clone, Copy)]
pub(super) enum Phase<'a> {
    Plain,
    Base([u8; 50], Work<'a>),
    Node(Job<'a>),
}
/// A Step (one child), or a Join or the fourth key of a tree (two).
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
        match (self.gate, self.programs.join) {
            (ck::Gate::Join | ck::Gate::Shared, Some(join)) => join,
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
impl<'a> Phase<'a> {
    pub(super) fn programs(&self) -> Option<Programs<'a>> {
        match self {
            Phase::Plain => None,
            Phase::Base(_, work) => Some(work.programs),
            Phase::Node(job) => Some(job.programs),
        }
    }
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
    fn check(key: &Key) -> Result<(), String> {
        let spec = &key.spec;
        let (r, l, p) = spec.link_dims();
        if !matches!(key.layout.bit_vars(), 27 | 28)
            || spec.max_outer_vars() > 31
            || r + l + p > 43
            || spec.word_regions.len() + spec.binext_regions.len() > 128
            || spec.transcript.as_ref().is_none_or(|t| t.lift_width() > 16)
            || spec.squeeze.as_ref().is_none_or(|t| t.lift_width() > 16)
            || spec.bshout.is_some()
            || spec.ring_frob.is_some()
            || spec
                .fft_gkr
                .as_ref()
                .is_none_or(|f| f.final_vars != 10 || f.d_final() != 13)
        {
            return Err(format!(
                "outside compact line degree budget: links {}, regions {}, outer {}",
                r + l + p,
                spec.word_regions.len() + spec.binext_regions.len(),
                spec.max_outer_vars()
            ));
        }
        Ok(())
    }
    fn power(&self, x: &[E]) -> Powers {
        let [a, z, q] = self.taps;
        let taps = self.form.taps();
        let ladder = |i: usize, base: usize| {
            core::array::from_fn(|k| if k == 0 { x[i] } else { x[base + k - 1] })
        };
        Powers {
            alpha: core::array::from_fn(|k| if k == 0 { x[a] } else { x[taps + k - 1] }),
            zeta: ladder(z, taps + 7),
            squeeze: ladder(q, taps + 22),
        }
    }
    /// Compare, at `x`, each key's `[correction, weight]` from
    /// `Query::evaluate_at` with the compiled `KeyWeight` (`key_weight`),
    /// before `at` runs the compiled one alone.
    fn compiled_agrees(&self, x: &[E]) -> Result<(), String> {
        let p = self.power(x);
        let keys = [Some(&self.base), Some(&self.step), self.join.as_ref(), self.shared.as_ref()];
        let ids = [self.base_id, self.step_id, self.join_id, self.shared_id];
        for (i, (k, id)) in keys.into_iter().zip(ids).enumerate() {
            let Some(k) = k else { continue };
            let rust = self.q.evaluate_at(&k.layout, &k.spec, id, &[], &x[..self.q.len()], None, Some(self.power(x)))?;
            let code = crate::key_weight::encode(&k.layout, &k.spec)?;
            let lean = crate::key_weight::evaluate(
                &code,
                &x[..self.q.len()],
                crate::key_weight::Ladders { alpha: &p.alpha, zeta: &p.zeta, squeeze: &p.squeeze },
            )?;
            if rust != lean {
                return Err(format!(
                    "key {i}: evaluate_at gives correction {:?} weight {:?}, KeyWeightC gives {:?} {:?}",
                    rust[0], rust[1], lean[0], lean[1]
                ));
            }
        }
        Ok(())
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
        let value = |k: &Key, id: [u8; 50]| -> Result<E, String> {
            let [a, w] = self.q.evaluate_at(
                &k.layout,
                &k.spec,
                id,
                &[],
                &x[..self.q.len()],
                None,
                Some(self.power(x)),
            )?;
            Ok(w ^ x[B] * a)
        };
        let a = value(&self.base, self.base_id)?;
        let lo = x[self.form.lo()];
        let low = a ^ lo * (a ^ value(&self.step, self.step_id)?);
        let (Some(hi), Some(join), Some(shared)) = (self.form.hi(), &self.join, &self.shared)
        else {
            return Ok(low);
        };
        let j = value(join, self.join_id)?;
        let high = j ^ lo * (j ^ value(shared, self.shared_id)?);
        Ok(low ^ x[hi] * (low ^ high))
    }
}

/// The head and neutral carry of a leaf statement: kind zero, the Step
/// digest `step`, in a tree the Join and Shared digests `tree`, size zero.
pub(super) fn base_bind(
    a: &mut successor::Assembly,
    public: &mut Vec<u64>,
    step: &[u8; 50],
    tree: Option<[&[u8; 50]; 2]>,
) -> Result<(), String> {
    let form = Form {
        tree: tree.is_some(),
    };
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
    // `Dsig.Sheetpan.LeafSound.leaf_holds` proves.
    let ps = [
        gate.vars() - 6,
        gate.kind_word(),
        gate.new_word(),
        gate::VARS - 6,
        WIDTH,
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
    public.resize(public.len() + count_words + 5 * WIDTH, 0);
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

/// The third fold of a Join: the two children's folded claims, with no
/// projection of a fresh query. It is the last `Rows` of
/// `CycleSound.Fork`, at weight the right claim's answer and correction
/// zero.
pub(super) struct Merge {
    left: Vec<E>,
    right: Vec<E>,
    quotient: Vec<E>,
    t: E,
    line: SegId,
}

/// Record every fold of a Step or Join after its children's streams: the
/// left child's projection and fold, the right child's, then the fold of
/// the two results. This is the coin order of `CycleSound.Residual`.
/// The folds continue the last child's duplex. `earlier` is, for each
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
) -> Result<Option<Merge>, String> {
    for &(seg, word, state) in earlier {
        rec.absorb_const_header(b"dsig-sheetpan/cycle/child/v1");
        rec.absorb_witness_words(seg, word, state);
    }
    for fold in folds.iter_mut() {
        fold.record(rec, dst)?;
    }
    let [left, right] = folds else {
        return Ok(None);
    };
    let line = layout.id(MERGE).ok_or("missing merge line")?;
    let (left, right) = (
        folded(&left.old, &left.fresh, &left.quotient, left.t),
        folded(&right.old, &right.fresh, &right.quotient, right.t),
    );
    let mut quotient = vec![E::ZERO; job.form().degree() - 1];
    if let Some(fill) = job.quotient {
        fill(&left, &right, &mut quotient)?;
    }
    // Both claims are folded claims, functions of what the tape holds.
    rec.absorb_const_header(b"dsig-sheetpan/cycle/merge/v2");
    rec.absorb_witness_exts(line, gate::QUOTIENT_WORD, &quotient);
    let t = draw(rec, dst, line, gate::T_WORD);
    Ok(Some(Merge {
        left,
        right,
        quotient,
        t,
        line,
    }))
}

/// Register the fold rows and publish the head and carry of a Step or
/// Join statement. `public` holds the first child's pins, with the work
/// words already replaced by this key's.
pub(super) fn publish(
    job: Job<'_>,
    folds: Vec<Fold<'_>>,
    merge: Option<Merge>,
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
    let mut line = *lines.first().ok_or("a node folds a child")?;
    if let Some(m) = merge {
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
        // Its two claims are the children's folded claims.
        for (from, to) in lines.iter().zip([gate::OLD_WORD, gate::FRESH_WORD]) {
            let pairs: Vec<_> = (0..WIDTH)
                .flat_map(|j| (0..5).map(move |limb| 8 * j + limb))
                .map(|w| (gate::OUT_WORD + w, to + w))
                .collect();
            copy(&mut key.spec, *from, m.line, &pairs);
        }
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
    let counter = key
        .layout
        .word_range(key.layout.id("counter").unwrap())
        .start;
    // The key's own kind is a constant of its gate. A child's kind stays
    // linked to the gate and is no longer published.
    spec.dynamic_positions[base] = counter + gate.kind_word();
    public[base] = gate.kind();
    for i in 0..5 {
        spec.dynamic_positions.push(counter + gate.new_word() + i);
        public.push(a.words[counter + gate.new_word() + i]);
    }
    let start = key.layout.word_range(line).start + gate::OUT_WORD;
    for i in 0..WIDTH {
        spec.dynamic_positions
            .extend(start + i * 8..start + i * 8 + 5);
    }
    encode(public, &out);
    spec.validate(&key.layout).map_err(reason)
}

fn copy(spec: &mut UnifiedStepSpec, a: SegId, b: SegId, pairs: &[(usize, usize)]) {
    for group in pairs.chunks(240) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: a,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: b,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: group.to_vec(),
        });
    }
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
    child: &Key,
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
    if pins.len() < form.extra() || q.len() > taps_at {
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
    let mut reg = RowBinExtRegion::new(line, gate::VARS - 9, 0);
    reg.tail_lane_end = 0;
    let f = gate::FRESH_WORD / 8;
    for (tap, start, bits) in [
        (taps[0], taps_at, 7),
        (taps[1], taps_at + 7, 15),
        (taps[2], taps_at + 22, 15),
    ] {
        let mut v = fresh[tap];
        for i in 0..bits {
            v = v.square();
            fresh[start + i] = v;
            reg.push_lin(
                f + start + i,
                1,
                L::same(0).with_term(Term::fixed(0, (i + 1) as u16, (f + tap) as u32)),
            );
        }
    }
    if q.len() < taps_at {
        reg.push_lin(f + q.len(), taps_at - q.len(), L::same(0));
    }
    spec.binext_regions.push(reg);
    // The selector coordinates are the gate's selector words as field
    // elements: one word each, the other four limbs zero.
    // They are the two bits of the child's kind. A chain has the low one.
    let lo = form.lo();
    fresh[lo] = E::from_bit(kind & 1 == 1);
    let mut selectors = vec![(slot.lo, (f + lo) * 8)];
    if let (Some(hi), Some(word)) = (form.hi(), slot.hi) {
        fresh[hi] = E::from_bit((kind >> 1) & 1 == 1);
        selectors.push((word, (f + hi) * 8));
    }
    let mut flag = StructWordRegion::new(line, gate::VARS - 9, 3);
    for w in 1..5 {
        flag.push_xor(f + lo, selectors.len(), W::same(w));
    }
    spec.word_regions.push(flag);
    copy(spec, counter, line, &selectors);
    let mut pairs = vec![(uni::compact_pin_word(base), slot.kind)];
    for i in 0..7 {
        pairs.push((uni::compact_pin_word(base + 1 + i), ck::STEP_WORD + i));
    }
    if let (Some(join), Some(shared)) = (ck_gate.join_word(), ck_gate.shared_word()) {
        for i in 0..7 {
            pairs.push((uni::compact_pin_word(base + 8 + i), join + i));
        }
        for i in 0..7 {
            pairs.push((uni::compact_pin_word(base + 15 + i), shared + i));
        }
    }
    for i in 0..5 {
        pairs.push((uni::compact_pin_word(base + head - 5 + i), slot.old + i));
    }
    copy(spec, main, counter, &pairs);
    pairs.clear();
    for j in 0..WIDTH {
        for limb in 0..5 {
            pairs.push((
                uni::compact_pin_word(base + head + j * 5 + limb),
                gate::OLD_WORD + 8 * j + limb,
            ));
        }
    }
    for (j, slot) in q.slots.iter().enumerate() {
        for limb in 0..5 {
            pairs.push((8 * slot + limb, gate::FRESH_WORD + 8 * j + limb));
        }
    }
    copy(spec, main, line, &pairs);
    let [a, w] = if registration {
        [E::ZERO; 2]
    } else {
        let m = job.maps.ok_or("missing cycle maps")?;
        if m.taps != taps || &m.q != q {
            return Err("fresh query slots changed".into());
        }
        q.evaluate_at(
            &child.layout,
            &child.spec,
            job.digest(kind),
            &[],
            &fresh[..q.len()],
            None,
            Some(m.power(&fresh)),
        )?
    };
    let correction = pin_gate::finish(layout, main, pin, s, pins.len(), a, words, spec)?;
    for (src, from, to) in [
        (pin, pin_gate::STATIC_WORD, gate::CORRECTION_WORD),
        (weights, claims::WEIGHT_WORD, gate::WEIGHT_WORD),
    ] {
        copy(
            spec,
            src,
            line,
            &(0..5).map(|i| (from + i, to + i)).collect::<Vec<_>>(),
        );
    }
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
/// A leaf is either the registered constant state with no child
/// ([`Cycle::register`]) or the continuation of an SFQ1 anchor
/// ([`Graph::register_cycle`]). A receipt of size `n` states: the anchor
/// graph, if any, has the given outputs, and `n` applications of the
/// program lead from the registered start to `state`, publishing words
/// whose rolling digest is `digest`. Receipts have the same length at every
/// size. The receiver runs one Slab verification of the latest proof and
/// one evaluation of the registered line polynomial. The five-word size
/// cannot wrap, so every accepted receipt has a leaf below it. Receipts
/// are transparent.
pub struct Cycle<'g, 'a> {
    anchor: Option<Anchor<'g, 'a>>,
    maps: Maps,
    program: Program,
    /// The join program of a tree registration.
    join: Option<Program>,
    start: Start,
}

struct Anchor<'g, 'a> {
    first: ProjectedVerifier<'g, 'a>,
    bridge: Query,
    id: [u8; 50],
    tip_pin: usize,
}

/// The statement of an accepted receipt, as the receiver's own verification
/// read it. `outputs` are the anchor graph's states, the last being its
/// tip, and are empty without an anchor. `public` holds the words of the
/// latest step only. Earlier ones are bound through `digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accepted {
    pub outputs: Vec<State>,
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

/// A node compiled for its statement and not yet proved.
struct Node {
    outputs: Vec<State>,
    kind: u64,
    count: Count,
    anchor: Vec<E>,
    assembly: successor::Assembly,
    public: Vec<u64>,
}

const BUNDLE: &[u8; 4] = b"SCYB";

impl<'a> Graph<'a> {
    /// Register the Base and Step keys of `program` over this graph.
    pub fn register_cycle(
        &self,
        program: Program,
        start: Start,
    ) -> Result<Cycle<'_, 'a>, StepError> {
        let first = self.register_projected()?;
        let tip_pin = if start == Start::Tip {
            self.tip_pin(&first)?
        } else {
            0
        };
        Cycle::anchored(first, program, start, tip_pin).map_err(StepError::Verifier)
    }

    // first_values packs the folded statement, then copies its raw pins.
    // Locate a direct copy of the tip using the receiver's own serializer,
    // before reading any receipt. Seal and Pair have different pin
    // layouts. Ignore all packed statement bytes.
    fn tip_pin(&self, first: &ProjectedVerifier<'_, 'a>) -> Result<usize, StepError> {
        let mut blank = vec![[0; 4]; self.nodes.len()];
        let (statement, _, _) = self.prepare(&blank)?;
        let pins = first.child.values(&blank)?;
        let header = packed_header(&first.child.key, &first.digest, &pins)
            .1
            .len();
        let mut probe = |tip: State| -> Result<Vec<u64>, StepError> {
            *blank.last_mut().ok_or(StepError::Codec)? = tip;
            first.child.values(&blank)
        };
        let left: State = [1, 2, 4, 8];
        let right = left.map(|word| !word);
        let lo = probe(left)?;
        let hi = probe(right)?;
        if lo.len() != pins.len() || hi.len() != pins.len() {
            return Err(StepError::Codec);
        }
        pins.windows(left.len())
            .enumerate()
            .skip(statement.len().div_ceil(8))
            .find_map(|(i, zero)| {
                let range = i..i + left.len();
                (zero == [0; 4] && lo[range.clone()] == left && hi[range] == right)
                    .then_some(header + i)
            })
            .ok_or(StepError::BadStatement("missing graph tip pins"))
    }
}
fn normalized(c: &mut Compiled, shape: &Shape) -> Result<(), String> {
    let k = &mut c.assembly.key;
    shape.apply(&k.layout, &mut k.spec)
}

const LEAF: &[u8] = b"dsig-sheetpan/cycle/leaf/v1";

/// The key of a leaf without an anchor for the starts `start` admits,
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
    tape::compile_into(&layout, layout.id("tree").unwrap(), rec, &dst, &mut words, &mut spec)?;
    // A parent replays its child's unified argument, which draws tail
    // challenges for the child's extension regions. A leaf has no
    // extension equation, so it registers one region without rows, at the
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
        layout.id("main").unwrap(),
        program,
        start,
        stated,
        0,
        &[],
        rows,
        &mut words,
        &mut spec,
        &mut public,
    )?;
    let mut a = successor::childless(layout, words, spec)?;
    base_bind(&mut a, &mut public, step, tree)?;
    Ok((a, public))
}

impl Cycle<'static, 'static> {
    /// Register a cycle whose first state is `initial`, with no anchor,
    /// over the compact table.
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
        if start == Start::Tip {
            return Err(StepError::BadStatement("a tip start needs an anchor"));
        }
        let programs = Programs {
            step: &program,
            join: None,
        };
        let (a, _) = leaf(programs, &start, None, &[0; 50], None, size.vars())
            .map_err(StepError::Verifier)?;
        Self::settle(None, a.key, program, None, start).map_err(StepError::Verifier)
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
    /// ([`Cycle::shared_key_digest`]): the Join's verifier of two closed
    /// children under its own gate. Every key takes a receipt of that
    /// kind as a child. No function issues one yet.
    pub fn register_tree(
        step: Program,
        join: Program,
        start: Start,
    ) -> Result<Self, StepError> {
        if start == Start::Tip {
            return Err(StepError::BadStatement("a tip start needs an anchor"));
        }
        if join.state_words() != 2 * step.state_words()
            || join.ports().state_out.len() != step.state_words()
            || join.copies() != 1
        {
            return Err(StepError::BadStatement(
                "a join program takes two states and leaves one",
            ));
        }
        let public = step.public_words().max(join.public_words());
        let (step, join) = (step.padded(public)?, join.padded(public)?);
        let programs = Programs {
            step: &step,
            join: Some(&join),
        };
        let (a, _) = leaf(
            programs,
            &start,
            None,
            &[0; 50],
            Some([&[0; 50]; 2]),
            Size::Wide.vars(),
        )
        .map_err(StepError::Verifier)?;
        Self::settle(None, a.key, step, Some(join), start).map_err(StepError::Verifier)
    }
}

impl<'g, 'a> Cycle<'g, 'a> {
    fn anchored(
        first: ProjectedVerifier<'g, 'a>,
        program: Program,
        start: Start,
        tip_pin: usize,
    ) -> Result<Self, String> {
        let id = first.key.spec.spec_digest();
        let blank = vec![0; first.key.spec.dynamic_positions.len()];
        let work = Work {
            programs: Programs {
                step: &program,
                join: None,
            },
            start: &start,
            tip_pin,
        };
        let seed = compile_mode(
            &[Child {
                key: &first.key,
                digest: id,
                pins: &blank,
                input: &Input::dummy(&first.key)?,
            }],
            true,
            Phase::Base([0; 50], work),
        )?;
        let anchor = Anchor {
            first,
            bridge: seed.query,
            id,
            tip_pin,
        };
        Self::settle(Some(anchor), seed.assembly.key, program, None, start)
    }

    // Find the common message schedule of the leaf key and the keys that
    // verify any kind of child: the Step key, and in a tree the Join key
    // and the fourth key.
    fn settle(
        anchor: Option<Anchor<'g, 'a>>,
        mut base: Key,
        program: Program,
        join: Option<Program>,
        start: Start,
    ) -> Result<Self, String> {
        let programs = Programs {
            step: &program,
            join: join.as_ref(),
        };
        let form = programs.form();
        let raw = base.spec.clone();
        let blank = vec![0; base.spec.dynamic_positions.len()];
        let mut shape = None;
        // A registration compile of a node under `gate` over children of
        // the given keys, kinds and sizes. The key does not depend on the
        // digests.
        let node = |gate: ck::Gate,
                    children: &[(&Key, u64, Count)],
                    ids: [[u8; 50]; 4]|
         -> Result<Compiled, String> {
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
            compile_mode(&children, true, Phase::Node(job))
        };
        let zero = [0; 5];
        let one = [1, 0, 0, 0, 0];
        let step_gate = form.step();
        for _ in 0..10 {
            let base_id = base.spec.spec_digest();
            let ids = [base_id, [0; 50], [0; 50], [0; 50]];
            let mut next = node(step_gate, &[(&base, ck::LEAF, zero)], ids)?;
            // The keys of two children in a tree: the Join and the fourth
            // key, the same verifier under their own gates.
            let mut pairs = vec![];
            if form.tree {
                for gate in [ck::Gate::Join, ck::Gate::Shared] {
                    let leaves = [(&base, ck::LEAF, zero), (&base, ck::LEAF, zero)];
                    pairs.push(node(gate, &leaves, ids)?);
                }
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
                        (ck::Gate::Shared, shared, vec![s, j]),
                        (ck::Gate::Shared, shared, vec![f, l]),
                    ]);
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
                Maps::check(&step)?;
                Maps::check(&base)?;
                for key in [&join_key, &shared_key].into_iter().flatten() {
                    Maps::check(key)?;
                }
                let maps = Maps {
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
                    anchor,
                    maps,
                    program,
                    join,
                    start,
                });
            }
            base.spec = raw.clone();
            union.apply(&base.layout, &mut base.spec)?;
            shape = Some(union);
        }
        Err("no stable compact schedule".into())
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

    /// Whether the compiled `KeyWeight` (`dsig-v2/lean/Dsig/Sheetpan/KeyWeightC.lean`) gives
    /// every registered key the correction and weight `Query::evaluate_at` gives, at the zero
    /// point and at `points` points drawn from `seed`.
    pub fn compiled_key_weight_agrees(&self, seed: u64, points: usize) -> Result<(), String> {
        let mut rng = dsig_field::rng::SplitMix64::new(seed);
        let mut x = vec![E::ZERO; S];
        self.maps.compiled_agrees(&x)?;
        for _ in 0..points {
            for v in &mut x {
                *v = E(core::array::from_fn(|_| GF2_64(rng.next_u64())));
            }
            self.maps.compiled_agrees(&x)?;
        }
        Ok(())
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
        let program = match (kind, &self.join) {
            (ck::JOIN | ck::SHARED, Some(join)) => join,
            _ => &self.program,
        };
        let c = program.capacity();
        Some([
            rows.instances,
            rows.instances - rows.base,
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

    fn public(
        &self,
        outputs: &[State],
        coords: &[E],
        kind: u64,
        count: Count,
        carry: &[E],
        work: &[u64],
    ) -> Result<Vec<u64>, StepError> {
        let mut public = match &self.anchor {
            Some(anchor) => anchor.values(outputs, coords)?,
            None if outputs.is_empty() && coords.is_empty() => vec![],
            None => return Err(StepError::Codec),
        };
        public.extend(work);
        public.push(kind);
        public.extend(digest_words(&self.maps.step_id));
        if self.maps.form.tree {
            public.extend(digest_words(&self.maps.join_id));
            public.extend(digest_words(&self.maps.shared_id));
        }
        public.extend(count);
        encode(&mut public, carry);
        Ok(public)
    }
}
impl Anchor<'_, '_> {
    /// Anchor coordinates a receipt carries: the SFQ1 query and the Base's
    /// own residual query.
    fn coords(&self) -> usize {
        self.first.query.len() + self.bridge.len()
    }

    fn first_values(&self, outputs: &[State], coords: &[E]) -> Result<Vec<u64>, StepError> {
        let pins = self.first.child.values(outputs)?;
        let k = &self.first.child.key;
        let answer = self
            .first
            .query
            .evaluate(&k.layout, &k.spec, self.first.digest, &pins, coords)
            .map_err(StepError::Verifier)?;
        let (_, mut public) = packed_header(k, &self.first.digest, &pins);
        public.extend(pins);
        append_query(&mut public, coords, answer);
        Ok(public)
    }

    /// The statement prefix of every receipt over this anchor.
    fn values(&self, outputs: &[State], coords: &[E]) -> Result<Vec<u64>, StepError> {
        if coords.len() != self.coords() {
            return Err(StepError::Codec);
        }
        let (a, b) = coords.split_at(self.first.query.len());
        let mut public = self.first_values(outputs, a)?;
        let k = &self.first.key;
        let answer = self
            .bridge
            .evaluate(&k.layout, &k.spec, self.id, &public, b)
            .map_err(StepError::Verifier)?;
        append_query(&mut public, b, answer);
        Ok(public)
    }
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
    outputs: Vec<State>,
    anchor: Vec<E>,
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
impl Cycle<'_, '_> {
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
        let nodes = self
            .anchor
            .as_ref()
            .map_or(0, |a| a.first.child.graph.nodes.len());
        let mut outputs = vec![[0; 4]; nodes];
        for word in outputs.iter_mut().flatten() {
            *word = r.word().ok_or(StepError::Codec)?;
        }
        let mut work = vec![0; self.program.statement_words()];
        for word in &mut work {
            *word = r.word().ok_or(StepError::Codec)?;
        }
        let anchor = r
            .exts(self.anchor.as_ref().map_or(0, Anchor::coords))
            .ok_or(StepError::Codec)?;
        let carry = r.exts(WIDTH).ok_or(StepError::Codec)?;
        Ok(Frame {
            kind,
            outputs,
            anchor,
            carry,
            work,
            proof: r.rest(),
        })
    }

    /// Decide a receipt for the receiver's own size `count`, and return
    /// the statement it proves. Compare `outputs` (over an anchor),
    /// `state` and `digest` with the expected values. [`Program::digest`]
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
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            frame.kind,
            count,
            &frame.carry,
            &frame.work,
        )?;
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
            outputs: frame.outputs,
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
            outputs,
            kind,
            count,
            anchor,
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
        if self.public(&outputs, &anchor, kind, count, &carry, &work)? != public {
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
        for &x in outputs.iter().flatten() {
            w.word(x);
        }
        for x in work {
            w.word(x);
        }
        w.exts(&anchor);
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
        let (key, id, head, public, words) = self.frame(node, seed)?;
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
        let proof = forest::ForestProof::from_bytes(r.rest()).ok_or(StepError::Codec)?;
        opening::verify_bundle(pcs, &replayed, &proof).map_err(StepError::Verifier)?;
        Ok(accepted)
    }

    /// Consume an unverified SFQ1 with tip `tip` as the witness of the
    /// leaf of an anchored cycle.
    pub fn begin(&self, tip: State, bytes: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let first = self
            .anchor
            .as_ref()
            .ok_or(StepError::BadStatement("cycle has no anchor"))?;
        let mut r = Reader::new(bytes);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, first.first.child.graph.nodes.len(), tip)?;
        let mut anchor = r.exts(first.first.query.len()).ok_or(StepError::Codec)?;
        let pins = first.first_values(&outputs, &anchor)?;
        let input = Input::read(&mut r, true)?;
        let work = Work {
            programs: self.programs(),
            start: &self.start,
            tip_pin: first.tip_pin,
        };
        let c = compile_mode(
            &[Child {
                key: &first.first.key,
                digest: first.id,
                pins: &pins,
                input: &input,
            }],
            false,
            Phase::Base(self.maps.step_id, work),
        )
        .map_err(StepError::Prover)?;
        anchor.extend_from_slice(&c.coords);
        let node = Node {
            outputs,
            kind: ck::LEAF,
            count: [0; 5],
            anchor,
            assembly: c.assembly,
            public: c.public,
        };
        self.issue(node, seed, Ending::Open)
    }

    fn programs(&self) -> Programs<'_> {
        Programs {
            step: &self.program,
            join: self.join.as_ref(),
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
        if self.anchor.is_some() || self.start == Start::Tip {
            return Err(StepError::BadStatement("cycle starts at an anchor"));
        }
        let m = &self.maps;
        let vars = m.step.layout.bit_vars();
        let tree = m.form.tree.then_some([&m.join_id, &m.shared_id]);
        let (assembly, public) =
            leaf(self.programs(), &self.start, Some(start), &m.step_id, tree, vars)
                .map_err(StepError::Prover)?;
        let node = Node {
            outputs: vec![],
            kind: ck::LEAF,
            count: [0; 5],
            anchor: vec![],
            assembly,
            public,
        };
        self.hold(node, seed)
    }

    /// The line restriction's quotient by T(T+1), as an honest issuer
    /// computes it for [`Self::advance_with_quotient`].
    pub fn quotient(&self, old: &[E], fresh: &[E], out: &mut [E]) -> Result<(), String> {
        let q = line_poly::prove(old, fresh, self.maps.form.degree(), |x| self.maps.at(x))?;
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
        let frame = self.read(count, bytes)?;
        self.program
            .check(&frame.work[..self.program.state_words()], witness)?;
        let node = self.step_node(frame, count, witness, |old, fresh, out| {
            self.quotient(old, fresh, out)
        })?;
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
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            frame.kind,
            count,
            &frame.carry,
            &frame.work,
        )?;
        let input = Input::read(&mut Reader::new(frame.proof), true)?;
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
            false,
            Phase::Node(job),
        )
        .map_err(StepError::Prover)?;
        Ok(Node {
            outputs: frame.outputs,
            kind: ck::STEP,
            count: next,
            anchor: frame.anchor,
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
            pins.push(self.public(&[], &[], frame.kind, size, &frame.carry, &frame.work)?);
            inputs.push(Input::read(&mut Reader::new(frame.proof), true)?);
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
        let c = compile_mode(&children, false, Phase::Node(job)).map_err(StepError::Prover)?;
        let node = Node {
            outputs: vec![],
            kind: ck::JOIN,
            count,
            anchor: vec![],
            assembly: c.assembly,
            public: c.public,
        };
        self.hold(node, seed)
    }
}

#[path = "terminal.rs"]
mod terminal;
