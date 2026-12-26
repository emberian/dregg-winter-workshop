//! The multiplier's receiver compiled from Lean: `dsig-v2/lean/Dsig/Verifier/IntMulC.lean`,
//! linked by `build.rs` as `slab_intmul`. This module supplies the operations the compiled code
//! calls (`im_mul`, ..., `im_assert_zero`) over an [`Arena`] in the mode of an [`Algebra`], so
//! that one compiled receiver serves the transparent and the hiding mode. Every verifier runs
//! [`crate::native::intmul`]; the compiled code is what [`Receivers::Lean`] runs and the tests hold
//! that equal to. [`receive`] runs either for `IntMulCo::verify_by` on the statement words of
//! [`plan_words`]. The [`Arena`] serves the
//! compiled `ArxCo` receiver as well (`crate::arx`'s `lean` module), whose operations are these
//! and a few public constants, and the claim batch's receiver (`crate::claim_batch_lean`), which
//! also reads a point ([`Arena::coord`], [`Arena::coord_eq`]: its input coordinates, then every
//! challenge drawn) and absorbs values it holds ([`Arena::absorb`], [`Arena::absorb_word`]).
//! `Dsig.Verifier.IntMulCSound` proves each compiled kernel equal to its sum at the model
//! instance, whose operations are those of a commutative ring and whose scratch list is a list;
//! what this module must do for that to describe a run is (the kernel contract):
//!
//! * `im_mul`, `im_add`, `im_sub`: the product, sum and difference in `GF(2^320)`; `im_zero`,
//!   `im_one`: its constants. A value is public (a field element) or as the mode carries it
//!   (`A::V`): a sum or difference with a carried value is carried, a product of a public value
//!   and a carried one is the carried value scaled, a product of two carried values is
//!   [`Algebra::mul`]. In characteristic two `a - b = a + b`.
//! * `im_is_zero(h)`: whether `h` is a public zero; false for a carried value.
//! * `im_frob(h, j)`: `h^(2^j)`, `j` squarings, of a public `h`; a carried `h` fails the
//!   evaluation (the receiver squares only public values).
//! * `im_gpow(o)`: `g^u` for the generator of order `2^320 - 1` and the weight `u` whose five
//!   little-endian limbs are the statement's words `o .. o + 4` ([`pow_weight`]).
//! * `im_basis(t, j)`: `basis(t)^(2^j)` for `t, j < 64 d` (`BinExt::basis`), `d` the statement's
//!   width word (word `3`, the field's `ChallengeField::WORDS`); zero past.
//! * `im_eq_idx(tk, b, n, i)`: `prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})`, `x` the
//!   public scratch entries `b .. b + n` below the token `tk`, `n <= 64` (from a table of the run
//!   once it has been read a few times); a carried coordinate or a read at or past the token
//!   fails the evaluation.
//! * `im_word(i)`: word `i` of the statement, zero past it.
//! * the scratch list only grows: `im_push(tk, h)` appends `h` when `tk` is the list's length and
//!   returns the new length; `im_get(tk, i)` is entry `i` when `i < tk <= length`. A push
//!   through a stale token, a read at or past its token, or a handle that names no value fails
//!   the evaluation, and a failed evaluation has no result.
//! * `im_recv(tk, tag, k)`: the next `k` values of the proof, absorbed under the transcript label
//!   of `tag` ([`Algebra::recv`]) and pushed; `im_draw(tk)`: the transcript's next challenge,
//!   pushed; `im_assert_zero(tk, h)`: [`Algebra::zero`] of `h`, the evaluation failed unless it
//!   holds.
use std::collections::HashMap;
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use crate::flat_lean::Receivers;
use crate::hidden::{Algebra, Val};
use crate::intmul::{MulField, frobenius, pow_weight};
use crate::lean_arena::at;

#[cfg(test)]
unsafe extern "C" {
    fn im_eq_pts(cx: u64, t: u64, xb: u64, yb: u64, n: u64) -> u64;
    fn im_col_fold(cx: u64, t: u64, rb: u64, kv: u64, cb: u64, len: u64) -> u64;
    fn im_frob_sum(cx: u64, t: u64, gb: u64, kb: u64, c0: u64, cb: u64, lb: u64) -> u64;
    fn im_twist_tab(cx: u64, t: u64, r1b: u64, r2b: u64, n: u64, j: u64) -> u64;
    fn im_w_cols(cx: u64, t: u64, gb: u64, kb: u64, c0: u64, lb: u64, tb: u64, n: u64) -> u64;
    fn im_run_a(cx: u64, t: u64, th: u64, eb: u64, rb: u64, ka: u64, wo: u64, la: u64, lb: u64, w: u64) -> u64;
    fn im_run_b(cx: u64, t: u64, th: u64, eb: u64, wb: u64, lb: u64, w: u64) -> u64;
    fn im_run_c(cx: u64, t: u64, th: u64, eb: u64, rb: u64, kc: u64, wo: u64, leaf: u64, lc: u64, w: u64) -> u64;
    fn im_basis_tab(cx: u64, t: u64, th: u64, d: u64, j: u64) -> u64;
    fn im_mask_cols(
        cx: u64, t: u64, bt: u64, d: u64, ea: u64, ec: u64, rb: u64, kv: u64, i0: u64, gb: u64, kb: u64, c0: u64,
        lb: u64,
    ) -> u64;
    fn im_gather_listed(
        cx: u64, t: u64, rw: u64, m: u64, xb: u64, nr: u64, count: u64, at: u64, stride: u64, off: u64, w: u64, wb: u64,
    ) -> u64;
    fn im_gather_strided(
        cx: u64, t: u64, rw: u64, m: u64, s: u64, i: u64, hi: u64, xb: u64, nr: u64, p: u64, tat: u64, row_w: u64, off: u64,
        w: u64, wb: u64,
    ) -> u64;
    fn im_mask_gather(cx: u64, t: u64, rm: u64, mm: u64, wm: u64, cnt: u64) -> u64;
}

/// `coord_eq` reads of up to this many coordinates are served from one table; longer reads
/// multiply tables of this many.
const EQ_BITS: u64 = 12;
/// A run of coordinates gets its table when it has been read this many times.
const EQ_TABLE_AFTER: u8 = 3;
/// `eq_idx` reads of up to this many scratch entries are served from one table once read often
/// enough ([`eq_idx_after`]); longer reads multiply tables of this many.
const EQ_IDX_BITS: u64 = 16;
/// `eq_push` lays out tables of at most this many variables.
const EQ_PUSH_BITS: u64 = 24;

/// How often `eq_idx` reads a run of `n` entries before the run gets its table: `EQ_TABLE_AFTER`
/// times, and a long run until its reads' products (`n` each) have cost about `2^n / 64 n`.
fn eq_idx_after(n: u64) -> u32 {
    u32::from(EQ_TABLE_AFTER).max((1u32 << n) >> 6)
}

/// A value of an evaluation: public, or as the mode carries it.
#[derive(Clone)]
enum Slot<E, V> {
    Pub(E),
    Hid(V),
}

/// By message tag, the transcript label and whether the message is public (absorbed and used in
/// the clear, as the columns `sHat`) or carried by the mode; `None` for a tag the receiver does
/// not use, whose message fails the evaluation.
pub(crate) type Labels = &'static [Option<(&'static [u8], bool)>];

/// The state of one evaluation of compiled code in the mode of `A`: its values, its scratch list
/// of handles, the statement's words, the proof's values in the order the code receives them, the
/// transcript and the mode. Public values (zero and one first) and values the mode carries are
/// kept apart: a handle with [`HID`] set names a carried value, any other a public one, so an
/// operation on two public values reads and writes field elements only and costs in every mode
/// what it costs in the evaluator's arena (`crate::lean_arena`), the hiding prover's replay
/// included.
pub(crate) struct Arena<'a, A, E = BinExt>
where
    E: ChallengeField,
    A: Algebra<E>,
{
    alg: &'a mut A,
    tx: &'a mut BinTranscript,
    labels: Labels,
    sent: &'a [E],
    at: usize,
    words: &'a [u64],
    /// Whether [`crate::native`]'s receiver runs on the arena, and not the compiled one.
    native: bool,
    pubs: Vec<E>,
    hids: Vec<A::V>,
    scratch: Vec<u64>,
    failed: bool,
    /// The first handle of the table of `eq(x[b .. b + n], .)`, keyed by `(b, n)`, and how often
    /// that run was read before it had one; `(b, n, first handle)` of the table read last.
    eq: HashMap<(u64, u64), u32>,
    eq_reads: HashMap<(u64, u64), u32>,
    eq_last: (u64, u64, u64),
    /// The evaluation's point, which `coord` and `coord_eq` read (the claim batch's): its input
    /// coordinates, then every challenge `draw` took, in order; the handle of each coordinate
    /// once read.
    coords: Vec<E>,
    coord_h: Vec<u64>,
    /// The first handle of the table of `eq(coords[b .. b + n], .)` at `b * (EQ_BITS + 1) + n`,
    /// and how often that run was read before it had one.
    ceq: Vec<u32>,
    ceq_reads: Vec<u8>,
    /// `(b, n, i, handle)` of the last `coord_eq` read of more than `EQ_BITS` coordinates, `i`
    /// masked to `n` bits: consecutive stretches of one instance read the same high unit, and a
    /// repeated read returns the handle of the same value without a product or a new value.
    ceq_last: (u64, u64, u64, u64),
    /// Gather buffers of `dot`.
    gx: Vec<E>,
    gy: Vec<E>,
    /// Sums and products of two public values, and those with a carried operand, since the
    /// evaluation began (tests).
    #[cfg(test)]
    pub(crate) public_ops: u64,
    #[cfg(test)]
    pub(crate) carried_ops: u64,
}

/// No handle yet.
const NO_H: u64 = u64::MAX;

/// The public values an evaluation over `words` statement words reserves when it starts
/// ([`Arena::new`]): [`PUBS_PER_WORD`] a word. Reserved whole, the store is one block: nothing is
/// copied as it grows, and a binary with the huge-page allocator (`dsig_field::huge_alloc`)
/// faults it in once per 2 MiB instead of once per 4 KiB. Only the pages written are ever backed;
/// a run that makes more values grows the store as before. On `wasm32`, where a reservation is
/// committed linear memory, nothing is reserved.
fn pubs_reserve(words: usize) -> usize {
    if cfg!(target_arch = "wasm32") { 2 } else { PUBS_PER_WORD.saturating_mul(words).min(1 << 27) + 2 }
}

/// See [`pubs_reserve`].
const PUBS_PER_WORD: usize = 8;

/// The bit of a handle that names a value the mode carries; the rest is its index among those.
const HID: u64 = 1 << 63;

/// The handles of zero and one in every evaluation.
pub(crate) const ZERO_H: u64 = 0;
pub(crate) const ONE_H: u64 = 1;

/// How a run of scratch entries names its values ([`Arena::run_kind`]).
#[derive(Clone, Copy)]
enum Run {
    /// Consecutive public values from this index of the public values.
    Pub(usize),
    /// Every entry zero.
    Zero,
    Other,
}

/// The memory of an arena's values and scratch list, empty, for the next evaluation to fill: a
/// verifier runs a receiver after another, and fresh memory for each faults in every page again.
pub(crate) struct Store<E, V> {
    pubs: Vec<E>,
    hids: Vec<V>,
    scratch: Vec<u64>,
}

impl<E, V> Default for Store<E, V> {
    fn default() -> Self {
        Self { pubs: Vec::new(), hids: Vec::new(), scratch: Vec::new() }
    }
}

impl<'a, E: MulField, A: Algebra<E>> Arena<'a, A, E> {
    pub(crate) fn new(alg: &'a mut A, tx: &'a mut BinTranscript, labels: Labels, sent: &'a [E], words: &'a [u64]) -> Self {
        Self::new_in(Store::default(), alg, tx, labels, sent, words)
    }

    /// [`Self::new`] in the memory of `store`.
    pub(crate) fn new_in(
        store: Store<E, A::V>,
        alg: &'a mut A,
        tx: &'a mut BinTranscript,
        labels: Labels,
        sent: &'a [E],
        words: &'a [u64],
    ) -> Self {
        Self {
            alg,
            tx,
            labels,
            sent,
            at: 0,
            words,
            native: false,
            pubs: {
                let mut pubs = store.pubs;
                pubs.reserve(pubs_reserve(words.len()));
                pubs.extend([E::ZERO, E::ONE]);
                pubs
            },
            hids: store.hids,
            scratch: store.scratch,
            failed: false,
            eq: HashMap::new(),
            eq_reads: HashMap::new(),
            eq_last: (NO_H, NO_H, 0),
            coords: Vec::new(),
            coord_h: Vec::new(),
            ceq: Vec::new(),
            ceq_reads: Vec::new(),
            ceq_last: (NO_H, 0, 0, ZERO_H),
            gx: Vec::new(),
            gy: Vec::new(),
            #[cfg(test)]
            public_ops: 0,
            #[cfg(test)]
            carried_ops: 0,
        }
    }

    /// The arena's memory, emptied, when its evaluation is over.
    pub(crate) fn into_store(self) -> Store<E, A::V> {
        let Self { mut pubs, mut hids, mut scratch, .. } = self;
        pubs.clear();
        hids.clear();
        scratch.clear();
        Store { pubs, hids, scratch }
    }

    /// The arena for a receiver of [`crate::native`], which reads the statement itself.
    pub(crate) fn new_native(alg: &'a mut A, tx: &'a mut BinTranscript, labels: Labels, sent: &'a [E]) -> Self {
        Self { native: true, ..Self::new(alg, tx, labels, sent, &[]) }
    }

    /// Whether [`crate::native`]'s receiver runs on this arena.
    pub(crate) fn is_native(&self) -> bool {
        self.native
    }

    /// The next `k` values of the proof and the label of message `tag`, with whether it is public;
    /// a tag the receiver does not use or a proof of too few values fails the evaluation.
    fn next_sent(&mut self, tag: u64, k: usize) -> Option<(&'static [u8], bool, &'a [E])> {
        let label = self.labels.get(at(tag)).copied().flatten();
        let msg = self.at.checked_add(k).and_then(|end| self.sent.get(self.at..end));
        let (Some((label, public)), Some(msg)) = (label, msg) else {
            self.failed = true;
            return None;
        };
        self.at += k;
        Some((label, public, msg))
    }

    // What follows is for the receivers of [`crate::native`], which hold their values themselves: the
    // same messages, draws and checks as `recv`, `draw` and `assert_zero`, on no handle.

    /// The next `k` values of the proof, absorbed as message `tag`, as the mode carries them; zeros
    /// when that fails the evaluation.
    pub(crate) fn take(&mut self, tag: u64, k: usize) -> Vec<A::V> {
        match self.next_sent(tag, k) {
            Some((label, false, msg)) => self.alg.recv(self.tx, label, msg),
            Some((label, true, msg)) => {
                self.tx.absorb_ext(label, msg);
                msg.iter().map(|&x| A::V::from(x)).collect()
            }
            None => vec![A::V::from(E::ZERO); k],
        }
    }

    /// The next `k` values of the public message `tag`, absorbed; zeros when that fails the
    /// evaluation, as a message the mode carries does.
    pub(crate) fn take_public(&mut self, tag: u64, k: usize) -> Vec<E> {
        match self.next_sent(tag, k) {
            Some((label, true, msg)) => {
                self.tx.absorb_ext(label, msg);
                msg.to_vec()
            }
            _ => {
                self.failed = true;
                vec![E::ZERO; k]
            }
        }
    }

    /// The transcript's next challenge, on the point.
    pub(crate) fn challenge(&mut self) -> E {
        let r = self.tx.challenge_field::<E>();
        self.coords.push(r);
        self.coord_h.push(NO_H);
        r
    }

    /// The product of two carried values.
    pub(crate) fn product(&mut self, u: A::V, v: A::V) -> A::V {
        dsig_field::opcount::count(dsig_field::opcount::Op::ReceivedMul, 1);
        self.alg.mul(u, v)
    }

    /// State that the carried value `v` is zero; the evaluation failed when it is known not to be.
    pub(crate) fn check(&mut self, v: A::V) {
        dsig_field::opcount::count(dsig_field::opcount::Op::ZeroCheck, 1);
        if !self.alg.zero(v) {
            self.failed = true;
        }
    }

    /// Absorb `x` under the label of message `tag`.
    pub(crate) fn bind(&mut self, tag: u64, x: E) {
        match self.labels.get(at(tag)).copied().flatten() {
            Some((label, _)) => self.tx.absorb_ext(label, &[x]),
            None => self.failed = true,
        }
    }

    /// Start the point with the input coordinates `point`; `draw` appends to it.
    pub(crate) fn set_point(&mut self, point: impl IntoIterator<Item = E>) {
        self.coords.clear();
        self.coords.extend(point);
        self.coord_h.clear();
        self.coord_h.resize(self.coords.len(), NO_H);
        self.ceq.clear();
        self.ceq_reads.clear();
        self.ceq_last = (NO_H, 0, 0, ZERO_H);
    }

    /// The point: its input coordinates, then the challenges drawn so far.
    pub(crate) fn point(&self) -> &[E] {
        &self.coords
    }

    /// Coordinate `i` of the point as a handle; a coordinate not on the point (past the input and
    /// the challenges drawn so far) fails the evaluation.
    pub(crate) fn coord(&mut self, i: u64) -> u64 {
        let Some(&x) = self.coords.get(at(i)) else {
            return self.fail();
        };
        let h = self.coord_h[i as usize];
        if h != NO_H {
            return h;
        }
        let h = self.pubv(x);
        self.coord_h[i as usize] = h;
        h
    }

    /// `eq(coords[b .. b + n], i) = prod_{u < n} (bit u of i ? x_{b+u} : 1 + x_{b+u})` as a handle,
    /// `n <= 64`, the run on the point: from the run's table once it has been read a few times,
    /// else the product; above `EQ_BITS` coordinates the high ones first, the low ones not read
    /// when the high give zero (at a piece's selector they hold its bits).
    pub(crate) fn coord_eq(&mut self, b: u64, n: u64, i: u64) -> u64 {
        if n > 64 || b.checked_add(n).is_none_or(|e| e > self.coords.len() as u64) {
            return self.fail();
        }
        if n > EQ_BITS {
            let i = if n == 64 { i } else { i & ((1u64 << n) - 1) };
            let (lb, ln, li, lh) = self.ceq_last;
            if lb == b && ln == n && li == i {
                return lh;
            }
            let hi = self.coord_eq(b + EQ_BITS, n - EQ_BITS, i >> EQ_BITS);
            let hv = self.public(hi);
            let h = if hv == E::ZERO {
                ZERO_H
            } else {
                let lo = self.coord_eq(b, EQ_BITS, i);
                let lv = self.public(lo);
                self.pubv(lv * hv)
            };
            self.ceq_last = (b, n, i, h);
            return h;
        }
        let i = if n == 0 { 0 } else { i & ((1u64 << n) - 1) };
        let slot = b as usize * (EQ_BITS as usize + 1) + n as usize;
        if slot >= self.ceq.len() {
            self.ceq.resize(slot + 1, u32::MAX);
            self.ceq_reads.resize(slot + 1, 0);
        }
        if self.ceq[slot] != u32::MAX {
            return u64::from(self.ceq[slot]) + i;
        }
        self.ceq_reads[slot] = self.ceq_reads[slot].saturating_add(1);
        let run = &self.coords[b as usize..(b + n) as usize];
        if self.ceq_reads[slot] >= EQ_TABLE_AFTER && self.pubs.len() + (1usize << n) < u32::MAX as usize {
            let start = self.pubs.len();
            self.pubs.extend(eq_table(run));
            self.ceq[slot] = start as u32;
            return start as u64 + i;
        }
        let v = run.iter().enumerate().fold(E::ONE, |v, (u, &x)| v * if (i >> u) & 1 == 1 { x } else { E::ONE ^ x });
        self.pubv(v)
    }

    /// `a + h · eq(coords[b .. b + n], i)` (the wiring evaluator's fused `addEqMul`); `a` when `h`
    /// or the `eq` factor is zero, `eq` not read when `h` is.
    pub(crate) fn add_eq_mul(&mut self, a: u64, h: u64, b: u64, n: u64, i: u64) -> u64 {
        if self.is_zero(h) == 1 {
            return a;
        }
        let e = self.coord_eq(b, n, i);
        if self.is_zero(e) == 1 {
            return a;
        }
        let p = self.mul(h, e);
        self.add(a, p)
    }

    /// Absorb the value of handle `h` as the mode binds it (`Val::public_part`) under the label of
    /// message `tag`; a tag the receiver does not use fails the evaluation.
    pub(crate) fn absorb(&mut self, tk: u64, tag: u64, h: u64) -> u64 {
        let Some((label, _)) = self.labels.get(at(tag)).copied().flatten() else {
            self.failed = true;
            return tk;
        };
        let x = match self.val(h) {
            Slot::Pub(x) => x,
            Slot::Hid(v) => v.public_part(),
        };
        self.tx.absorb_ext(label, &[x]);
        tk
    }

    /// Absorb the word `w` under the label of message `tag`.
    pub(crate) fn absorb_word(&mut self, tk: u64, tag: u64, w: u64) -> u64 {
        let Some((label, _)) = self.labels.get(at(tag)).copied().flatten() else {
            self.failed = true;
            return tk;
        };
        self.tx.absorb_word(label, w);
        tk
    }

    /// Whether `h` is a public zero (false for a carried value).
    pub(crate) fn is_zero(&mut self, h: u64) -> u8 {
        if h == ZERO_H {
            return 1;
        }
        if h & HID == 0 {
            return u8::from(self.pub_at(h) == E::ZERO);
        }
        if at(h & !HID) >= self.hids.len() {
            self.failed = true;
        }
        0
    }

    /// Push a value the caller holds (a claim's value, as the mode carries it) onto the scratch
    /// list before the compiled code runs; the token after it.
    pub(crate) fn push_carried(&mut self, v: A::V) -> u64 {
        let h = self.push_hid(v);
        self.scratch.push(h);
        self.scratch.len() as u64
    }

    /// Push a public value onto the scratch list before the compiled code runs; the token after it.
    pub(crate) fn push_public(&mut self, x: E) -> u64 {
        let h = self.pubv(x);
        self.scratch.push(h);
        self.scratch.len() as u64
    }

    fn push_hid(&mut self, v: A::V) -> u64 {
        self.hids.push(v);
        (self.hids.len() - 1) as u64 | HID
    }

    /// A handle of the carried value `v`, not pushed onto the scratch list.
    pub(crate) fn carry(&mut self, v: A::V) -> u64 {
        self.push_hid(v)
    }

    /// The mode the evaluation runs in.
    pub(crate) fn alg(&mut self) -> &mut A {
        self.alg
    }

    pub(crate) fn pubv(&mut self, x: E) -> u64 {
        if x == E::ZERO {
            return ZERO_H;
        }
        self.pubs.push(x);
        (self.pubs.len() - 1) as u64
    }

    /// The value of the public handle `h`; a handle that names no value fails the evaluation.
    fn pub_at(&mut self, h: u64) -> E {
        match self.pubs.get(at(h)) {
            Some(&x) => x,
            None => {
                self.failed = true;
                E::ZERO
            }
        }
    }

    /// Whether `h` names a value.
    fn names(&self, h: u64) -> bool {
        if h & HID == 0 { at(h) < self.pubs.len() } else { (at(h & !HID)) < self.hids.len() }
    }

    fn val(&mut self, h: u64) -> Slot<E, A::V> {
        if h & HID == 0 {
            return Slot::Pub(self.pub_at(h));
        }
        match self.hids.get(at(h & !HID)) {
            Some(v) => Slot::Hid(v.clone()),
            None => {
                self.failed = true;
                Slot::Pub(E::ZERO)
            }
        }
    }

    /// The public value of handle `h`; a carried value fails the evaluation.
    pub(crate) fn public(&mut self, h: u64) -> E {
        match self.val(h) {
            Slot::Pub(x) => x,
            Slot::Hid(_) => {
                self.failed = true;
                E::ZERO
            }
        }
    }

    pub(crate) fn add(&mut self, a: u64, b: u64) -> u64 {
        if (a | b) & HID == 0 {
            #[cfg(test)]
            {
                self.public_ops += 1;
            }
            let (x, y) = (self.pub_at(a), self.pub_at(b));
            return if x == E::ZERO {
                b
            } else if y == E::ZERO {
                a
            } else {
                self.pubv(x ^ y)
            };
        }
        #[cfg(test)]
        {
            self.carried_ops += 1;
        }
        match (self.val(a), self.val(b)) {
            (Slot::Pub(x), _) if x == E::ZERO => b,
            (_, Slot::Pub(y)) if y == E::ZERO => a,
            (Slot::Pub(x), Slot::Pub(y)) => self.pubv(x ^ y),
            (Slot::Pub(x), Slot::Hid(v)) | (Slot::Hid(v), Slot::Pub(x)) => self.push_hid(v + A::V::from(x)),
            (Slot::Hid(u), Slot::Hid(v)) => self.push_hid(u + v),
        }
    }

    pub(crate) fn mul(&mut self, a: u64, b: u64) -> u64 {
        if (a | b) & HID == 0 {
            #[cfg(test)]
            {
                self.public_ops += 1;
            }
            let (x, y) = (self.pub_at(a), self.pub_at(b));
            return if x == E::ZERO || y == E::ZERO { ZERO_H } else { self.pubv(x * y) };
        }
        #[cfg(test)]
        {
            self.carried_ops += 1;
        }
        match (self.val(a), self.val(b)) {
            (Slot::Pub(x), _) if x == E::ZERO => ZERO_H,
            (_, Slot::Pub(y)) if y == E::ZERO => ZERO_H,
            (Slot::Pub(x), Slot::Pub(y)) => self.pubv(x * y),
            (Slot::Pub(x), Slot::Hid(v)) | (Slot::Hid(v), Slot::Pub(x)) => {
                dsig_field::opcount::count(dsig_field::opcount::Op::ReceivedMul, 1);
                self.push_hid(v * x)
            }
            (Slot::Hid(u), Slot::Hid(v)) => {
                dsig_field::opcount::count(dsig_field::opcount::Op::ReceivedMul, 1);
                let p = self.alg.mul(u, v);
                self.push_hid(p)
            }
        }
    }

    /// The scratch entry `i` read through the token `tk`.
    pub(crate) fn entry(&mut self, tk: u64, i: u64) -> u64 {
        if i >= tk || tk > self.scratch.len() as u64 {
            self.failed = true;
            return ZERO_H;
        }
        self.scratch[i as usize]
    }

    /// `eq(x[b .. b + n], i)` over the public scratch entries below `tk`, as a handle.
    pub(crate) fn eq_idx(&mut self, tk: u64, b: u64, n: u64, i: u64) -> u64 {
        if n > 64 || b.checked_add(n).is_none_or(|e| e > tk) || tk > self.scratch.len() as u64 {
            self.failed = true;
            return ZERO_H;
        }
        if n > EQ_IDX_BITS {
            let lo = self.eq_idx(tk, b, EQ_IDX_BITS, i);
            let lo = self.public(lo);
            if lo == E::ZERO {
                return ZERO_H;
            }
            let hi = self.eq_idx(tk, b + EQ_IDX_BITS, n - EQ_IDX_BITS, i >> EQ_IDX_BITS);
            let hi = self.public(hi);
            return self.pubv(lo * hi);
        }
        let i = if n == 0 { 0 } else { i & ((1u64 << n) - 1) };
        if self.eq_last.0 == b && self.eq_last.1 == n {
            return self.eq_last.2 + i;
        }
        if let Some(&start) = self.eq.get(&(b, n)) {
            self.eq_last = (b, n, u64::from(start));
            return u64::from(start) + i;
        }
        let reads = self.eq_reads.entry((b, n)).or_insert(0);
        *reads = reads.saturating_add(1);
        if *reads >= eq_idx_after(n) && self.pubs.len() + (1usize << n) < u32::MAX as usize {
            let mut point = Vec::with_capacity(n as usize);
            for k in b..b + n {
                let h = self.scratch[k as usize];
                point.push(self.public(h));
            }
            let start = self.pubs.len();
            self.pubs.extend(eq_table(&point));
            self.eq.insert((b, n), start as u32);
            return start as u64 + i;
        }
        let mut v = E::ONE;
        for u in 0..n {
            let h = self.scratch[(b + u) as usize];
            let x = self.public(h);
            v *= if (i >> u) & 1 == 1 { x } else { E::ONE ^ x };
        }
        self.pubv(v)
    }

    pub(crate) fn push(&mut self, tk: u64, h: u64) -> u64 {
        if tk != self.scratch.len() as u64 || !self.names(h) {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        self.scratch.push(h);
        self.scratch.len() as u64
    }

    pub(crate) fn recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        if tk != self.scratch.len() as u64 {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        let Some((label, public, msg)) = self.next_sent(tag, at(k)) else {
            return self.scratch.len() as u64;
        };
        if public {
            self.tx.absorb_ext(label, msg);
            for &x in msg {
                let h = self.pubv(x);
                self.scratch.push(h);
            }
        } else {
            for v in self.alg.recv(self.tx, label, msg) {
                let h = self.push_hid(v);
                self.scratch.push(h);
            }
        }
        self.scratch.len() as u64
    }

    pub(crate) fn draw(&mut self, tk: u64) -> u64 {
        if tk != self.scratch.len() as u64 {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        let r = self.tx.challenge_field::<E>();
        self.pubs.push(r);
        let h = (self.pubs.len() - 1) as u64;
        self.scratch.push(h);
        self.coords.push(r);
        self.coord_h.push(h);
        self.scratch.len() as u64
    }

    pub(crate) fn assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        dsig_field::opcount::count(dsig_field::opcount::Op::ZeroCheck, 1);
        let ok = match self.val(h) {
            Slot::Pub(x) => x == E::ZERO,
            Slot::Hid(v) => self.alg.zero(v),
        };
        if !ok {
            self.failed = true;
        }
        tk
    }

    /// Whether the `n` entries from `b` lie below the token `tk`, itself at most the list's length.
    fn run_below(&self, tk: u64, b: u64, n: u64) -> bool {
        tk <= self.scratch.len() as u64 && b.checked_add(n).is_some_and(|e| e <= tk)
    }

    /// Push `eq(x[b .. b + n], i)` for `i < 2^n`, `x` the public scratch entries below `tk`, the
    /// low variable first (`poly::eq_table`); the token after them.
    pub(crate) fn eq_push(&mut self, tk: u64, b: u64, n: u64) -> u64 {
        if tk != self.scratch.len() as u64 || n > EQ_PUSH_BITS || !self.run_below(tk, b, n) {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        let mut point = Vec::with_capacity(n as usize);
        for k in b..b + n {
            let h = self.scratch[k as usize];
            point.push(self.public(h));
        }
        let start = self.pubs.len() as u64;
        self.pubs.extend(eq_table(&point));
        self.scratch.extend(start..start + (1u64 << n));
        self.scratch.len() as u64
    }

    /// How the `n` scratch entries from `b` name their values: consecutive public values from
    /// `pubs[i]`, all zero, or otherwise.
    fn run_kind(&self, b: u64, n: u64) -> Run {
        let hs = &self.scratch[b as usize..(b + n) as usize];
        let Some(&h0) = hs.first() else { return Run::Zero };
        if hs.iter().all(|&h| h == ZERO_H) {
            return Run::Zero;
        }
        if h0 & HID == 0
            && (h0 + n) as usize <= self.pubs.len()
            && hs.iter().enumerate().all(|(i, &h)| h == h0 + i as u64)
        {
            return Run::Pub(h0 as usize);
        }
        Run::Other
    }

    /// `Σ_{i < n} x[xb + i] y[yb + i]` over the scratch entries below `tk`: public operands are
    /// multiplied in one inner product (read in place when their handles are consecutive,
    /// gathered otherwise); a carried one takes the sums and products of [`Arena::add`] and
    /// [`Arena::mul`].
    pub(crate) fn dot(&mut self, tk: u64, xb: u64, yb: u64, n: u64) -> u64 {
        if !self.run_below(tk, xb, n) || !self.run_below(tk, yb, n) {
            self.failed = true;
            return ZERO_H;
        }
        let (kx, ky) = (self.run_kind(xb, n), self.run_kind(yb, n));
        if matches!(kx, Run::Zero) || matches!(ky, Run::Zero) {
            return ZERO_H;
        }
        let (xs, ys) = (xb as usize..(xb + n) as usize, yb as usize..(yb + n) as usize);
        let public = self.scratch[xs.clone()].iter().chain(&self.scratch[ys.clone()]).all(|&h| h & HID == 0);
        if public {
            #[cfg(test)]
            {
                self.public_ops += 2 * n;
            }
            let (mut gx, mut gy) = (std::mem::take(&mut self.gx), std::mem::take(&mut self.gy));
            for (g, k, r) in [(&mut gx, kx, xs.clone()), (&mut gy, ky, ys.clone())] {
                g.clear();
                if !matches!(k, Run::Pub(_)) {
                    for i in r {
                        let h = self.scratch[i];
                        g.push(self.pub_at(h));
                    }
                }
            }
            let at = |k: Run, g: &[E]| -> (usize, bool) {
                match k {
                    Run::Pub(i) => (i, true),
                    _ => (0, g.is_empty()),
                }
            };
            let ((ix, px), (iy, py)) = (at(kx, &gx), at(ky, &gy));
            let a: &[E] = if px { &self.pubs[ix..ix + n as usize] } else { &gx };
            let b: &[E] = if py { &self.pubs[iy..iy + n as usize] } else { &gy };
            let v = dsig_binfield::ext::dot(a, b);
            (self.gx, self.gy) = (gx, gy);
            return self.pubv(v);
        }
        let mut acc = ZERO_H;
        for (i, j) in xs.zip(ys) {
            let (hx, hy) = (self.scratch[i], self.scratch[j]);
            let p = self.mul(hx, hy);
            acc = self.add(acc, p);
        }
        acc
    }

    /// Push `x[xb + i] + y[yb + i] + z[zb + i]` for `i < n`, over the scratch entries below `tk`;
    /// the token after them. Runs of consecutive public values or of zeros are added in place
    /// into consecutive new values.
    pub(crate) fn vadd(&mut self, tk: u64, xb: u64, yb: u64, zb: u64, n: u64) -> u64 {
        if tk != self.scratch.len() as u64 || !self.run_below(tk, xb, n) || !self.run_below(tk, yb, n) || !self.run_below(tk, zb, n)
        {
            self.failed = true;
            return self.scratch.len() as u64;
        }
        let kinds = [self.run_kind(xb, n), self.run_kind(yb, n), self.run_kind(zb, n)];
        if kinds.iter().all(|k| !matches!(k, Run::Other)) {
            #[cfg(test)]
            {
                self.public_ops += 2 * n;
            }
            let start = self.pubs.len() as u64;
            self.pubs.reserve(n as usize);
            for i in 0..n as usize {
                let mut v = E::ZERO;
                for k in kinds {
                    if let Run::Pub(a) = k {
                        v ^= self.pubs[a + i];
                    }
                }
                self.pubs.push(v);
            }
            self.scratch.extend(start..start + n);
            return self.scratch.len() as u64;
        }
        self.scratch.reserve(n as usize);
        for i in 0..n {
            let (hx, hy, hz) = (
                self.scratch[(xb + i) as usize],
                self.scratch[(yb + i) as usize],
                self.scratch[(zb + i) as usize],
            );
            let h = if (hx | hy | hz) & HID == 0 {
                #[cfg(test)]
                {
                    self.public_ops += 2;
                }
                let (x, y, z) = (self.pub_at(hx), self.pub_at(hy), self.pub_at(hz));
                match (x == E::ZERO, y == E::ZERO, z == E::ZERO) {
                    (_, true, true) => hx,
                    (true, _, true) => hy,
                    (true, true, _) => hz,
                    _ => self.pubv(x ^ y ^ z),
                }
            } else {
                let s = self.add(hx, hy);
                self.add(s, hz)
            };
            self.scratch.push(h);
        }
        self.scratch.len() as u64
    }

    /// `Σ_{b < n, bit b of x set} e[xb + b]` over the scratch entries below `tk`, `n ≤ 64`.
    pub(crate) fn msum(&mut self, tk: u64, xb: u64, x: u64, n: u64) -> u64 {
        if n > 64 || !self.run_below(tk, xb, n) {
            self.failed = true;
            return ZERO_H;
        }
        let x = if n == 64 { x } else { x & ((1u64 << n) - 1) };
        let mut acc = E::ZERO;
        let mut carried = ZERO_H;
        let mut bits = x;
        while bits != 0 {
            let b = u64::from(bits.trailing_zeros());
            bits &= bits - 1;
            let h = self.scratch[(xb + b) as usize];
            if h & HID == 0 {
                acc ^= self.pub_at(h);
            } else {
                carried = self.add(carried, h);
            }
        }
        #[cfg(test)]
        {
            self.public_ops += u64::from(x.count_ones());
        }
        let p = self.pubv(acc);
        if carried == ZERO_H { p } else { self.add(carried, p) }
    }

    /// Word `i` of the statement, zero past it.
    pub(crate) fn word(&self, i: u64) -> u64 {
        self.words.get(at(i)).copied().unwrap_or(0)
    }

    /// Mark the evaluation failed; the handle of zero.
    pub(crate) fn fail(&mut self) -> u64 {
        self.failed = true;
        ZERO_H
    }

    /// The public values made so far, zero and one included.
    pub(crate) fn public_values(&self) -> usize {
        self.pubs.len()
    }

    /// Whether the evaluation failed.
    pub(crate) fn failed(&self) -> bool {
        self.failed
    }

    /// Whether every value of the proof was received.
    pub(crate) fn all_received(&self) -> bool {
        self.at == self.sent.len()
    }

    /// How many of the proof's values were received.
    #[cfg(test)]
    pub(crate) fn received(&self) -> usize {
        self.at
    }

    /// The scratch list's handles.
    pub(crate) fn scratch(&self) -> &[u64] {
        &self.scratch
    }

    /// The value of handle `h` as the mode carries it.
    pub(crate) fn carried(&mut self, h: u64) -> A::V {
        match self.val(h) {
            Slot::Pub(x) => A::V::from(x),
            Slot::Hid(v) => v,
        }
    }

    /// Run `f` on this arena's address; the value of the scratch list's last entry after the
    /// token it returned, `None` when the evaluation failed.
    #[cfg(test)]
    fn run_public(&mut self, f: impl FnOnce(u64) -> u64) -> Option<E> {
        let t = self.call(f);
        if self.failed || t == 0 || t != self.scratch.len() as u64 {
            return None;
        }
        let top = self.scratch[t as usize - 1];
        let v = self.public(top);
        (!self.failed).then_some(v)
    }

    /// Run `f` with the address the operations below take as `cx`.
    fn call(&mut self, f: impl FnOnce(u64) -> u64) -> u64 {
        let mut ops: &mut dyn ImOps = self;
        let cx = &mut ops as *mut &mut dyn ImOps as usize as u64;
        f(cx)
    }
}

unsafe extern "C" {
    fn im_receive(cx: u64, t: u64) -> u64;
    #[cfg(test)]
    fn im_plan_ok(cx: u64) -> u8;
}

/// The rows of one group, as the statement words carry them.
pub(crate) enum GroupRows<'a> {
    /// The row's words of each row, row after row.
    Listed(&'a [u32]),
    /// `p` template rows over `2^i` instances: row `q 2^i + x` names the words
    /// `hi 2^(s+i) + x 2^s + t` for the offsets `t` of template row `q`.
    Strided { template: &'a [u32], s: u64, i: u64, hi: u64, p: u64 },
}

/// One group of a multiplier statement: its row count, its products `(u, la, lb)` and linear
/// terms `(v, lc)` (weights as five little-endian limbs), and its rows.
pub(crate) struct GroupWords<'a> {
    pub count: u64,
    pub prods: Vec<([u64; 5], u64, u64)>,
    pub lins: Vec<([u64; 5], u64)>,
    pub rows: GroupRows<'a>,
}

/// The statement words of `IntMulC`'s module doc ("The statement"): `n`, `m`, `G`, the field's
/// width `d` in 64-bit words (`ChallengeField::WORDS`), the directory of group records, each record, then every group's rows
/// or template.
pub(crate) fn plan_words(d: usize, n: usize, m: usize, groups: &[GroupWords<'_>]) -> Vec<u64> {
    let gn = groups.len();
    let mut out = vec![n as u64, m as u64, gn as u64, d as u64];
    out.resize(4 + gn, 0);
    let records: usize = groups.iter().map(|g| 9 + 7 * g.prods.len() + 6 * g.lins.len()).sum();
    let mut rows_at = 4 + gn + records;
    for (gi, g) in groups.iter().enumerate() {
        out[4 + gi] = out.len() as u64;
        let (kind, s, i, hi, p) = match g.rows {
            GroupRows::Listed(_) => (0, 0, 0, 0, 0),
            GroupRows::Strided { s, i, hi, p, .. } => (1, s, i, hi, p),
        };
        out.extend([g.count, g.prods.len() as u64, g.lins.len() as u64, kind, rows_at as u64, s, i, hi, p]);
        for (u, la, lb) in &g.prods {
            out.extend(u);
            out.extend([*la, *lb]);
        }
        for (v, lc) in &g.lins {
            out.extend(v);
            out.push(*lc);
        }
        rows_at += match g.rows {
            GroupRows::Listed(r) | GroupRows::Strided { template: r, .. } => r.len(),
        };
    }
    for g in groups {
        match g.rows {
            GroupRows::Listed(r) | GroupRows::Strided { template: r, .. } => out.extend(r.iter().map(|&w| u64::from(w))),
        }
    }
    debug_assert_eq!(out.len(), rows_at);
    out
}

/// `planOk` of the statement `words` (`IntMulC.planOk`): whether the compiled receiver takes it, the
/// oracle of [`crate::native::intmul::plan_ok`].
#[cfg(test)]
pub(crate) fn plan_ok(words: &[u64]) -> bool {
    let mut alg = crate::hidden::Plain;
    let mut tx = BinTranscript::new(b"dsig-slab/intmul-lean/plan");
    let mut arena = Arena::<_, BinExt>::new(&mut alg, &mut tx, &[], &[], words);
    // SAFETY: as in `receive`.
    let ok = arena.call(|cx| u64::from(unsafe { im_plan_ok(cx) }));
    ok == 1 && !arena.failed
}

/// What the compiled receiver hands to the polynomial commitment: the segment's value and the
/// mask's (as the mode carries them), at the segment's point `theta ++ rho_w` and the mask's
/// `theta ++ rho_m`.
pub(crate) struct Received<E, V> {
    pub seg_val: V,
    pub mask_val: V,
    pub seg_point: Vec<E>,
    pub mask_point: Vec<E>,
}

/// Run the receiver of the statement `words` (`IntMulC.receive`: the compiled definition, or
/// [`crate::native::intmul`]'s) on the proof's values `sent` in the order it receives them,
/// absorbing and drawing on `tx` in the mode of `alg`. `None` when the evaluation failed: a check
/// did not hold, the proof had too few or too many values, or the code broke the operations'
/// contract.
#[allow(clippy::too_many_arguments)]
pub(crate) fn receive<E: MulField, A: Algebra<E>>(
    receivers: Receivers,
    alg: &mut A,
    tx: &mut BinTranscript,
    labels: Labels,
    words: &[u64],
    sent: &[E],
    m: usize,
    mm: usize,
) -> Option<Received<E, A::V>> {
    let mut arena = match receivers {
        Receivers::Rust => Arena::new_native(alg, tx, labels, sent),
        Receivers::Lean => Arena::new(alg, tx, labels, sent, words),
    };
    let t = receive_raw(&mut arena, words, 0, 0);
    let tail = 2 + 12 + m + mm;
    if arena.failed || arena.at != sent.len() || t != arena.scratch.len() as u64 || (t as usize) < tail {
        return None;
    }
    let hs: Vec<u64> = arena.scratch[t as usize - tail..].to_vec();
    let (seg_val, mask_val) = (arena.carried(hs[0]), arena.carried(hs[1]));
    let seg_point: Vec<E> = hs[2..2 + 6 + m].iter().map(|&h| arena.public(h)).collect();
    let mask_point: Vec<E> = hs[2 + 6 + m..].iter().map(|&h| arena.public(h)).collect();
    (!arena.failed).then_some(Received { seg_val, mask_val, seg_point, mask_point })
}

/// `IntMulC.receive` on `arena`, compiled (`im_receive`) or, on a native arena, in Rust
/// ([`crate::native::intmul::receive`]): the token after it. The flat verifier's run of a
/// multiplier (`crate::flat_lean::Receive`).
pub(crate) fn receive_raw<A: Algebra<E>, E: MulField>(arena: &mut Arena<'_, A, E>, words: &[u64], _a: u64, _b: u64) -> u64 {
    // The statement's width word must be this field's: the receiver reads `d` words a mask
    // column and `64 d` basis elements.
    if words.get(3).copied() != Some(E::WORDS as u64) {
        return arena.fail();
    }
    if arena.is_native() {
        return crate::native::intmul::receive(words, arena);
    }
    // SAFETY: the compiled code reaches the arena only through the operations below, each given
    // `cx`; the arena is not otherwise used until the call returns.
    arena.call(|cx| unsafe { im_receive(cx, 0) })
}

/// The operations of one evaluation, behind the address the compiled code carries.
trait ImOps {
    fn op_mul(&mut self, a: u64, b: u64) -> u64;
    fn op_add(&mut self, a: u64, b: u64) -> u64;
    fn op_is_zero(&mut self, h: u64) -> u8;
    fn op_frob(&mut self, h: u64, j: u64) -> u64;
    fn op_gpow(&mut self, o: u64) -> u64;
    fn op_basis(&mut self, t: u64, j: u64) -> u64;
    fn op_eq_idx(&mut self, tk: u64, b: u64, n: u64, i: u64) -> u64;
    fn op_word(&mut self, i: u64) -> u64;
    fn op_push(&mut self, tk: u64, h: u64) -> u64;
    fn op_get(&mut self, tk: u64, i: u64) -> u64;
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64;
    fn op_draw(&mut self, tk: u64) -> u64;
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64;
}

impl<E: MulField, A: Algebra<E>> ImOps for Arena<'_, A, E> {
    fn op_mul(&mut self, a: u64, b: u64) -> u64 {
        self.mul(a, b)
    }
    fn op_add(&mut self, a: u64, b: u64) -> u64 {
        self.add(a, b)
    }
    fn op_is_zero(&mut self, h: u64) -> u8 {
        self.is_zero(h)
    }
    fn op_frob(&mut self, h: u64, j: u64) -> u64 {
        let x = self.public(h);
        self.pubv(frobenius(x, (j % E::BITS as u64) as usize))
    }
    fn op_gpow(&mut self, o: u64) -> u64 {
        let w: [u64; 5] = core::array::from_fn(|i| o.checked_add(i as u64).and_then(|k| self.words.get(at(k))).copied().unwrap_or(0));
        self.pubv(pow_weight(&w))
    }
    fn op_basis(&mut self, t: u64, j: u64) -> u64 {
        if t >= E::BITS as u64 || j >= E::BITS as u64 {
            return ZERO_H;
        }
        self.pubv(frobenius(E::basis(t as usize), j as usize))
    }
    fn op_eq_idx(&mut self, tk: u64, b: u64, n: u64, i: u64) -> u64 {
        self.eq_idx(tk, b, n, i)
    }
    fn op_word(&mut self, i: u64) -> u64 {
        self.word(i)
    }
    fn op_push(&mut self, tk: u64, h: u64) -> u64 {
        self.push(tk, h)
    }
    fn op_get(&mut self, tk: u64, i: u64) -> u64 {
        self.entry(tk, i)
    }
    fn op_recv(&mut self, tk: u64, tag: u64, k: u64) -> u64 {
        self.recv(tk, tag, k)
    }
    fn op_draw(&mut self, tk: u64) -> u64 {
        self.draw(tk)
    }
    fn op_assert_zero(&mut self, tk: u64, h: u64) -> u64 {
        self.assert_zero(tk, h)
    }
}

/// The operations an evaluation's compiled code was given.
///
/// # Safety
/// `cx` is the address [`Arena::call`] passed for the duration of its call into the compiled
/// code, and nothing else borrows the arena meanwhile.
unsafe fn ops<'b>(cx: u64) -> &'b mut dyn ImOps {
    unsafe { &mut **(cx as usize as *mut &mut dyn ImOps) }
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_mul(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_mul(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_add(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

/// `a - b`, which is `a + b` in characteristic two.
#[unsafe(no_mangle)]
unsafe extern "C" fn im_sub(cx: u64, a: u64, b: u64) -> u64 {
    unsafe { ops(cx) }.op_add(a, b)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_zero(_cx: u64) -> u64 {
    ZERO_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_one(_cx: u64) -> u64 {
    ONE_H
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_is_zero(cx: u64, h: u64) -> u8 {
    unsafe { ops(cx) }.op_is_zero(h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_frob(cx: u64, h: u64, j: u64) -> u64 {
    unsafe { ops(cx) }.op_frob(h, j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_gpow(cx: u64, o: u64) -> u64 {
    unsafe { ops(cx) }.op_gpow(o)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_basis(cx: u64, t: u64, j: u64) -> u64 {
    unsafe { ops(cx) }.op_basis(t, j)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_eq_idx(cx: u64, tk: u64, b: u64, n: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_eq_idx(tk, b, n, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_word(cx: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_word(i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_push(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_push(tk, h)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_get(cx: u64, tk: u64, i: u64) -> u64 {
    unsafe { ops(cx) }.op_get(tk, i)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_recv(cx: u64, tk: u64, tag: u64, k: u64) -> u64 {
    unsafe { ops(cx) }.op_recv(tk, tag, k)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_draw(cx: u64, tk: u64) -> u64 {
    unsafe { ops(cx) }.op_draw(tk)
}

#[unsafe(no_mangle)]
unsafe extern "C" fn im_assert_zero(cx: u64, tk: u64, h: u64) -> u64 {
    unsafe { ops(cx) }.op_assert_zero(tk, h)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hidden::Plain;
    use dsig_binfield::GF2_64;
    use dsig_binfield::poly::{eq_at_index, eq_eval};
    use dsig_field::rng::XofRng;

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// A public evaluation over `scratch` (pushed first, in order) and `words`; `f` gets `cx`
    /// and the token after the pushes.
    fn eval(scratch: &[BinExt], words: &[u64], f: impl FnOnce(u64, u64) -> u64) -> Option<BinExt> {
        let mut alg = Plain;
        let mut tx = BinTranscript::new(b"intmul-lean test");
        let mut arena = Arena::new(&mut alg, &mut tx, &[], &[], words);
        for &x in scratch {
            let h = arena.pubv(x);
            arena.scratch.push(h);
        }
        let t0 = arena.scratch.len() as u64;
        arena.run_public(|cx| f(cx, t0))
    }

    /// Every pushed value of an evaluation, from the scratch list's entry `from` on.
    fn eval_all(scratch: &[BinExt], words: &[u64], f: impl FnOnce(u64, u64) -> u64) -> Option<Vec<BinExt>> {
        let mut alg = Plain;
        let mut tx = BinTranscript::new(b"intmul-lean test");
        let mut arena = Arena::new(&mut alg, &mut tx, &[], &[], words);
        for &x in scratch {
            let h = arena.pubv(x);
            arena.scratch.push(h);
        }
        let t0 = arena.scratch.len() as u64;
        let t = arena.call(|cx| f(cx, t0));
        if arena.failed || t != arena.scratch.len() as u64 {
            return None;
        }
        let hs: Vec<u64> = arena.scratch[t0 as usize..].to_vec();
        let out: Vec<BinExt> = hs.into_iter().map(|h| arena.public(h)).collect();
        (!arena.failed).then_some(out)
    }

    fn rho(rng: &mut XofRng, n: usize) -> Vec<BinExt> {
        (0..n).map(|_| rand_ext(rng)).collect()
    }

    /// Each operation, called as the compiled code calls it but outside its terms, fails the
    /// evaluation; none panics, which across `extern "C"` would abort the process. The arena every
    /// receiver runs on: the runs `ax_*`, `cb_*`, `wr_*` and `sw_*` read are its methods.
    #[test]
    fn operations_outside_their_terms_fail_the_evaluation() {
        const M: u64 = u64::MAX;
        let mut alg = crate::hidden::Plain;
        let words = [7u64];
        let sent = [BinExt::ONE; 3];
        type Ar<'x, 'a> = &'x mut Arena<'a, crate::hidden::Plain, BinExt>;
        // After one value received and one challenge drawn: scratch list and token 2, point 1.
        let mut run = |f: &dyn Fn(Ar<'_, '_>) -> u64| {
            let mut tx = BinTranscript::new(b"dsig-slab/intmul-lean/terms");
            let mut a = Arena::new(&mut alg, &mut tx, crate::claim_batch_lean::LABELS, &sent, &words);
            // SAFETY: as in `receive_raw`.
            let t = a.call(|cx| unsafe { im_draw(cx, im_recv(cx, 0, 1, 1)) });
            assert!(!a.failed && t == 2 && a.at == 1);
            let v = f(&mut a);
            (v, a.failed, a.at, a.scratch.len())
        };
        assert_eq!(run(&|a| a.call(|cx| unsafe { im_recv(cx, 2, 1, 2) })), (4, false, 3, 4));
        assert_eq!(run(&|a| a.call(|cx| unsafe { im_word(cx, 0) })), (7, false, 1, 2));
        assert_eq!(run(&|a| a.call(|cx| unsafe { im_word(cx, 1) | im_word(cx, M) | im_basis(cx, M, 0) | im_basis(cx, 0, M) })), (0, false, 1, 2));
        let fails: [(&str, &dyn Fn(Ar<'_, '_>) -> u64); 27] = [
            ("recv of 2^64 - 1 values", &|a| a.call(|cx| unsafe { im_recv(cx, 2, 1, M) })),
            ("recv past the proof", &|a| a.call(|cx| unsafe { im_recv(cx, 2, 1, 3) })),
            ("recv under no label", &|a| a.call(|cx| unsafe { im_recv(cx, 2, M, 1) })),
            ("recv through a stale token", &|a| a.call(|cx| unsafe { im_recv(cx, 1, 1, 1) })),
            ("draw through a stale token", &|a| a.call(|cx| unsafe { im_draw(cx, 1) })),
            ("push through a stale token", &|a| a.call(|cx| unsafe { im_push(cx, 1, ONE_H) })),
            ("push of no public value", &|a| a.call(|cx| unsafe { im_push(cx, 2, M >> 1) })),
            ("push of no carried value", &|a| a.call(|cx| unsafe { im_push(cx, 2, M) })),
            ("get at the token", &|a| a.call(|cx| unsafe { im_get(cx, 2, 2) })),
            ("get through a token past the list", &|a| a.call(|cx| unsafe { im_get(cx, 3, 0) })),
            ("mul of no value", &|a| a.call(|cx| unsafe { im_mul(cx, M, ONE_H) })),
            ("add of no value", &|a| a.call(|cx| unsafe { im_add(cx, M >> 1, ONE_H) })),
            ("frob of no value", &|a| a.call(|cx| unsafe { im_frob(cx, M, M) })),
            ("eq_idx of 65 entries", &|a| a.call(|cx| unsafe { im_eq_idx(cx, 2, 0, 65, 0) })),
            ("eq_idx from 2^64 - 1", &|a| a.call(|cx| unsafe { im_eq_idx(cx, 2, M, 2, 0) })),
            ("eq_idx past the token", &|a| a.call(|cx| unsafe { im_eq_idx(cx, 1, 0, 2, 0) })),
            ("coord not drawn", &|a| a.coord(1)),
            ("coord 2^64 - 1", &|a| a.coord(M)),
            ("coord_eq past the point", &|a| a.coord_eq(M, 2, 0)),
            ("coord_eq of 65 coordinates", &|a| a.coord_eq(0, 65, 0)),
            ("absorb under no label", &|a| a.absorb(2, M, ONE_H)),
            ("eq_push of 25 entries", &|a| a.eq_push(2, 0, EQ_PUSH_BITS + 1)),
            ("eq_push from 2^64 - 1", &|a| a.eq_push(2, M, 2)),
            ("dot from 2^64 - 1", &|a| a.dot(2, M, 0, 2)),
            ("dot of 2^64 - 1 entries", &|a| a.dot(2, 1, 0, M)),
            ("vadd past the token", &|a| a.vadd(2, 0, 0, 1, 2)),
            ("msum of 65 entries", &|a| a.msum(2, 0, 0, 65)),
        ];
        for (what, f) in fails {
            let (_, failed, at, len) = run(f);
            assert!(failed, "{what}");
            assert_eq!((at, len), (1, 2), "{what}: nothing is received or pushed");
        }
    }

    /// The compiled eq kernels and the columns' folds against `eq_eval`, `eq_table` and the
    /// formulas of `verify_in` (`interp`, `twist_public`, `twist_weights`).
    #[test]
    fn compiled_column_kernels_are_the_receivers_sums() {
        let mut rng = XofRng::from_seed([0x71; 32]);
        for n in [0usize, 1, 3, 5, 13] {
            let (x, y) = (rho(&mut rng, n), rho(&mut rng, n));
            let s: Vec<BinExt> = x.iter().chain(&y).copied().collect();
            let got = eval(&s, &[], |cx, t| unsafe {
                let h = im_eq_pts(cx, t, 0, n as u64, n as u64);
                im_push(cx, t, h)
            });
            assert_eq!(got, Some(eq_eval(&x, &y)), "eq_points over {n}");
        }
        for (kv, len) in [(1usize, 2usize), (4, 13), (10, 528)] {
            let (r, cols) = (rho(&mut rng, kv), rho(&mut rng, len));
            let s: Vec<BinExt> = r.iter().chain(&cols).copied().collect();
            let eq = eq_table(&r);
            let want = (0..len).fold(BinExt::ZERO, |acc, i| acc ^ (eq[i] * (cols[i] ^ BinExt::ONE)));
            assert_eq!(eval(&s, &[], |cx, t| unsafe { im_col_fold(cx, t, 0, kv as u64, kv as u64, len as u64) }), Some(want));
        }
        // A product's part of the Frobenius step's public claim and its twist weights.
        let (kb, n) = (6usize, 5usize);
        let (gamma, cols, r1, r2) = (rho(&mut rng, kb), rho(&mut rng, 40), rho(&mut rng, n), rho(&mut rng, n));
        let (c0, lb) = (7usize, 30usize);
        let eq_g = eq_table(&gamma);
        let want: BinExt = (0..lb).fold(BinExt::ZERO, |acc, i| acc ^ (eq_g[c0 + i] * frobenius(cols[c0 + i], lb - 1 - i)));
        let s: Vec<BinExt> = gamma.iter().chain(&cols).copied().collect();
        assert_eq!(eval(&s, &[], |cx, t| unsafe { im_frob_sum(cx, t, 0, kb as u64, c0 as u64, kb as u64, lb as u64) }), Some(want));
        let s: Vec<BinExt> = gamma.iter().chain(&r1).chain(&r2).copied().collect();
        let (g0, r1b, r2b) = (0u64, kb as u64, (kb + n) as u64);
        let got = eval_all(&s, &[], |cx, t| unsafe {
            let t1 = im_twist_tab(cx, t, r1b, r2b, n as u64, lb as u64);
            im_w_cols(cx, t1, g0, kb as u64, c0 as u64, lb as u64, t, n as u64)
        })
        .expect("an evaluation");
        let w = &got[got.len() - lb..];
        for i in 0..lb {
            let j = lb - 1 - i;
            let twisted: Vec<BinExt> = r1.iter().map(|&c| frobenius(c, j)).collect();
            assert_eq!(w[i], eq_g[c0 + i] * eq_eval(&twisted, &r2), "W of column {i}");
        }
    }

    /// The bit batching's word weights of an `a`, a `b` and a linear run against `run_coefs`
    /// folded at `theta`, and the mask word weights against `mask_word_weights`.
    #[test]
    fn compiled_word_weights_are_the_receivers_folds() {
        let mut rng = XofRng::from_seed([0x72; 32]);
        let theta = rho(&mut rng, 6);
        let eq_t = eq_table(&theta);
        let eta = rand_ext(&mut rng);
        let weight = [rng.next_u64(), rng.next_u64(), 3, 0, 1];
        let fold = |coef: &[BinExt], words: usize| -> Vec<BinExt> {
            (0..words).map(|u| (0..64).fold(BinExt::ZERO, |acc, j| acc ^ (eq_t[j] * coef[64 * u + j]))).collect()
        };
        // `a_k`: bit `s` has `eta eq(rho_a, s) (G_s + 1)`, `G_s = g^(u 2^(s + lb - 1))`.
        let (la, lb, ka) = (130usize, 66usize, 8usize);
        let rho_a = rho(&mut rng, ka);
        let eq_a = eq_table(&rho_a);
        let g0 = frobenius(pow_weight::<BinExt>(&weight), lb - 1);
        let words_a = la.div_ceil(64);
        let mut coef = vec![BinExt::ZERO; 64 * words_a];
        for s in 0..la {
            coef[s] = eta * eq_a[s] * (frobenius(g0, s) ^ BinExt::ONE);
        }
        let s: Vec<BinExt> = theta.iter().chain([&eta]).chain(&rho_a).copied().collect();
        let got = eval_all(&s, &weight, |cx, t| unsafe {
            im_run_a(cx, t, 0, 6, 7, ka as u64, 0, la as u64, lb as u64, words_a as u64)
        })
        .expect("an evaluation");
        assert_eq!(&got[got.len() - words_a..], fold(&coef, words_a).as_slice(), "a run");
        // `b_k`: bit `s` has `eta W_s`.
        let wc = rho(&mut rng, lb);
        let words_b = lb.div_ceil(64);
        let mut coef = vec![BinExt::ZERO; 64 * words_b];
        for s in 0..lb {
            coef[s] = eta * wc[s];
        }
        let s: Vec<BinExt> = theta.iter().chain([&eta]).chain(&wc).copied().collect();
        let got = eval_all(&s, &[], |cx, t| unsafe { im_run_b(cx, t, 0, 6, 7, lb as u64, words_b as u64) }).expect("an evaluation");
        assert_eq!(got, fold(&coef, words_b), "b run");
        // A linear run of `lc` bits from leaf `leaf`: `eta eq(rho_c, leaf + s) (H_s + 1)`.
        let (lc, leaf, kc) = (127usize, 64usize, 8usize);
        let rho_c = rho(&mut rng, kc);
        let eq_c = eq_table(&rho_c);
        let h0 = pow_weight::<BinExt>(&weight);
        let words_c = lc.div_ceil(64);
        let mut coef = vec![BinExt::ZERO; 64 * words_c];
        for s in 0..lc {
            coef[s] = eta * eq_c[leaf + s] * (frobenius(h0, s) ^ BinExt::ONE);
        }
        let s: Vec<BinExt> = theta.iter().chain([&eta]).chain(&rho_c).copied().collect();
        let got = eval_all(&s, &weight, |cx, t| unsafe {
            im_run_c(cx, t, 0, 6, 7, kc as u64, 0, leaf as u64, lc as u64, words_c as u64)
        })
        .expect("an evaluation");
        assert_eq!(&got[got.len() - words_c..], fold(&coef, words_c).as_slice(), "linear run");
        // Mask words of the columns `c0 + i` of one product: `a basis(t) + c basis(t)^(2^j)`.
        let (kv, kb, c0, i0, lbm) = (5usize, 7usize, 9usize, 3usize, 20usize);
        let (rho_v, gamma, ea, ec) = (rho(&mut rng, kv), rho(&mut rng, kb), rand_ext(&mut rng), rand_ext(&mut rng));
        let (eq_v, eq_g) = (eq_table(&rho_v), eq_table(&gamma));
        let s: Vec<BinExt> = theta.iter().chain([&ea, &ec]).chain(&rho_v).chain(&gamma).copied().collect();
        let got = eval_all(&s, &[], |cx, t| unsafe {
            let tb = t;
            let t1 = im_basis_tab(cx, t, 0, 5, lbm as u64);
            im_mask_cols(cx, t1, tb, 5, 6, 7, 8, kv as u64, i0 as u64, (8 + kv) as u64, kb as u64, c0 as u64, lbm as u64)
        })
        .expect("an evaluation");
        let got = &got[got.len() - 5 * lbm..];
        for i in 0..lbm {
            let (a, c, j) = (ea * eq_v[i0 + i], ec * eq_g[c0 + i], lbm - 1 - i);
            for u in 0..5 {
                let want = (0..64).fold(BinExt::ZERO, |acc, jj| {
                    let b = BinExt::basis(64 * u + jj);
                    acc ^ (eq_t[jj] * ((a * b) ^ (c * frobenius(b, j))))
                });
                assert_eq!(got[5 * i + u], want, "mask word {u} of column {i}");
            }
        }
    }

    /// The gathers against `Omega~(rho)` summed row by row: listed rows, strided rows (the
    /// closed form of `gather_weight_at`) and the mask.
    #[test]
    fn compiled_gathers_are_the_row_sums() {
        let mut rng = XofRng::from_seed([0x73; 32]);
        let (m, nr) = (14usize, 5usize);
        let (rho_w, r) = (rho(&mut rng, m), rho(&mut rng, nr));
        // Listed: `count` rows of `stride` words, the run at offset `off`, `w` words.
        let (count, stride, off, w, at) = (21usize, 7usize, 2usize, 3usize, 4usize);
        let mut words = vec![0u64; at + count * stride];
        for v in &mut words[at..] {
            *v = rng.next_u64() % (1 << m);
        }
        let wb = rho(&mut rng, w);
        let eq_r = eq_table(&r);
        let mut want = BinExt::ZERO;
        for u in 0..w {
            for x in 0..count {
                want ^= wb[u] * eq_r[x] * eq_at_index(&rho_w, words[at + x * stride + off + u] as usize);
            }
        }
        let s: Vec<BinExt> = rho_w.iter().chain(&r).chain(&wb).copied().collect();
        let got = eval(&s, &words, |cx, t| unsafe {
            im_gather_listed(cx, t, 0, m as u64, m as u64, nr as u64, count as u64, at as u64, stride as u64, off as u64, w as u64, (m + nr) as u64)
        });
        assert_eq!(got, Some(want), "listed");
        // Strided: `p_rows` template rows of `row_w` offsets below `2^s`, `2^i` instances.
        let (s_vars, i_vars, p_rows, row_w, hi) = (4usize, 3usize, 3usize, 5usize, 5u64);
        let tat = 2usize;
        let mut words = vec![0u64; tat + p_rows * row_w];
        for v in &mut words[tat..] {
            *v = rng.next_u64() % (1 << s_vars);
        }
        let mut want = BinExt::ZERO;
        for p in 0..p_rows {
            for x in 0..(1usize << i_vars) {
                for u in 0..w {
                    let word = (hi << (s_vars + i_vars)) as usize + (x << s_vars) + words[tat + p * row_w + off + u] as usize;
                    want ^= wb[u] * eq_r[(p << i_vars) + x] * eq_at_index(&rho_w, word);
                }
            }
        }
        let s: Vec<BinExt> = rho_w.iter().chain(&r).chain(&wb).copied().collect();
        let got = eval(&s, &words, |cx, t| unsafe {
            im_gather_strided(
                cx, t, 0, m as u64, s_vars as u64, i_vars as u64, hi, m as u64, nr as u64, p_rows as u64, tat as u64, row_w as u64,
                off as u64, w as u64, (m + nr) as u64,
            )
        });
        assert_eq!(got, Some(want), "strided");
        // The mask gather.
        let (mm, cnt) = (9usize, 300usize);
        let (rho_m, wm) = (rho(&mut rng, mm), rho(&mut rng, cnt));
        let eq_m = eq_table(&rho_m);
        let want = (0..cnt).fold(BinExt::ZERO, |acc, k| acc ^ (wm[k] * eq_m[k]));
        let s: Vec<BinExt> = rho_m.iter().chain(&wm).copied().collect();
        assert_eq!(eval(&s, &[], |cx, t| unsafe { im_mask_gather(cx, t, 0, mm as u64, mm as u64, cnt as u64) }), Some(want), "mask");
    }

    /// A read of a coordinate at or past the token, or a push through a stale token, fails the
    /// evaluation.
    #[test]
    fn a_read_past_the_token_or_a_stale_push_fails_the_evaluation() {
        let x = [BinExt::ONE, BinExt::ONE];
        assert_eq!(eval(&x, &[], |cx, t| unsafe { im_col_fold(cx, t, 0, 2, 1, 4) }), None);
        assert_eq!(eval(&x, &[], |cx, t| unsafe { im_push(cx, t - 1, 1) }), None);
    }
}
