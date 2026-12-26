//! Hiding as a mode: one coprocessor implementation, run transparent or hiding.
//!
//! A coprocessor ([`Coprocessor`]) is written once. Its prover sends every field element through
//! a [`Tx`]; its verifier computes on [`Algebra::V`] values and states its checks with
//! [`Algebra::zero`]. The mode decides what those are:
//!
//! * **Transparent** ([`Tx::plain`], [`Plain`]): a sent value is absorbed as it is, a verifier
//!   value is a `BinExt`, a check is an equality. This is the coprocessor's [`crate::CoProver`] /
//!   [`crate::CoVerifier`] (same transcript, same proof bytes, same field operations).
//! * **Hiding** ([`Tx::padded`], [`Recorder`]): the prover sends `m + pad`, with each pad a slot
//!   of the mask bank committed with the table before the first challenge
//!   ([`crate::zk::ZkSlabProver`]). The verifier never sees `m`. It carries every value as a
//!   [`Hid`], a public constant plus a linear form in the bank's slots, and each check becomes a
//!   linear query on the bank (`SparseQuery`), which the slab's one opening discharges. A product
//!   of two hidden values is a new hidden value with its own pad, tied to its factors by the
//!   product check below.
//!
//! Nothing in the coprocessor is specific to the mode: no blinding rows in its segments, no
//! second relation on them, no span conditions on its points, no second protocol. This is the
//! transcript half of the VEIL compiler (Dalal, Hemo, Rabinovich, Rothblum, ePrint 2026/683,
//! Lemma 4.3 and Remark 4.4) on the slab's own commitment: pads in the commitment, the
//! verifier's decision as linear constraints on them, a small product argument for what is not
//! linear.
//!
//! # The product check
//!
//! For hidden `a`, `b` the prover sends `w' = a b + pad_w` (so `W = w' + pad_w` is the product
//! as a hidden value) and, once the coprocessor's verifier has run, `t' = alpha b + pad_t` for
//! each product, with `alpha` a third slot. The verifier draws one `e`; the prover opens
//! `z = e a + alpha`. Two linear checks per product: `e a + alpha = z` and `z b = e W + T`
//! (`T = t' + pad_t`). If `W != a b`, the second is `e (a b - W) + (alpha b - T) = 0` with every
//! term but `e` fixed before `e`: at most one `e` of `2^320` (Lean
//! `Dsig.Crypto.HiddenAlgebra.product_check_sound`). `z` is uniform because `alpha` is used
//! nowhere else in the clear (`product_check_opened_uniform`). This is the line-point check of
//! QuickSilver (Yang, Sarkar, Weng, Wang, ePrint 2021/076) over a linear commitment.
//!
//! The products are deferred to the end of the coprocessor's run; nothing the verifier draws in
//! between depends on them, and each product is exact, so the constraints are the transparent
//! verifier's checks on the hidden values.
//!
//! # What the verifier sees
//!
//! Padded messages, the `w'`, `t'` and `z` of the products, and the opening's view of the linear
//! queries. With each pad used once, the padded messages are uniform and independent of the
//! witness; for two witnesses and fixed verifier coins, shifting the pads by the difference of the
//! clear messages maps one view onto the other (Lean `HiddenAlgebra.view_shift`; Rust
//! `the_pads_of_one_witness_explain_the_view_of_another`). The queries' values are functions of
//! that view. The rest is the opening's own zero knowledge for linear queries.

use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::slab::{Bits, Claim};

pub(crate) const LABEL_PRODUCTS: &[u8] = b"dsig-spine/hidden/products";
pub(crate) const LABEL_OPENED: &[u8] = b"dsig-spine/hidden/opened";

/// A value of the verifier's algebra over the challenge field `E`: sums and multiples by public
/// scalars.
pub trait Val<E: ChallengeField = BinExt>: Clone + From<E> + core::ops::Add<Output = Self> + core::ops::Mul<E, Output = Self> {
    /// What the transcript binds of the value: the value itself in the clear, the public constant
    /// part of a carried one (the claim batch absorbs its claims' values so).
    fn public_part(&self) -> E;

    /// Sum the pairwise products in `values.zip(weights)`. Carried values can gather all
    /// their bank terms before combining slots, avoiding a merge of every prefix.
    fn weighted_sum<'a>(values: impl Iterator<Item = &'a Self> + Clone, weights: impl Iterator<Item = E>) -> Self
    where
        Self: 'a,
    {
        values.zip(weights).fold(Self::from(E::ZERO), |acc, (v, w)| acc + v.clone() * w)
    }
}

impl<E: ChallengeField> Val<E> for E {
    fn public_part(&self) -> E {
        *self
    }
}

/// The verifier's side of a mode, over the challenge field `E`.
pub trait Algebra<E: ChallengeField = BinExt> {
    type V: Val<E>;
    /// Values the prover sent, as the proof carries them, in the order it sent them: absorbed
    /// under `label` and lifted.
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<Self::V>;
    /// The product of two values.
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V;
    /// One sum-check round: the next claim from the running `claim`, the round's message and its
    /// challenge (`dsig_field::sumcheck::reduce_round`).
    fn reduce_round(&mut self, claim: Self::V, msg: &[Self::V], degree: usize, r: E) -> Option<Self::V>;
    /// State that `x` is zero. `false` when it is known not to be.
    #[must_use = "a check that is known to fail must refuse the proof"]
    fn zero(&mut self, x: Self::V) -> bool;
}

/// The transparent mode: values are field elements and a check is an equality.
pub struct Plain;

impl<E: ChallengeField> Algebra<E> for Plain {
    type V = E;

    #[inline]
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<E> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }

    #[inline]
    fn mul(&mut self, a: E, b: E) -> E {
        a * b
    }

    #[inline]
    fn reduce_round(&mut self, claim: E, msg: &[E], degree: usize, r: E) -> Option<E> {
        dsig_field::sumcheck::reduce_round(claim, msg, degree, r)
    }

    #[inline]
    fn zero(&mut self, x: E) -> bool {
        x == E::ZERO
    }
}

/// Replay `vars` sum-check rounds of `degree` against `claim` in the mode of `a`; the point and
/// the reduced claim. In the transparent mode this is `dsig_field::sumcheck::verify_rounds`.
pub fn verify_rounds<E: ChallengeField, A: Algebra<E>>(
    a: &mut A,
    t: &mut BinTranscript,
    label: &[u8],
    mut claim: A::V,
    msgs: &[Vec<E>],
    vars: usize,
    degree: usize,
) -> Option<(Vec<E>, A::V)> {
    if msgs.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for msg in msgs {
        if msg.len() != degree || degree == 0 {
            return None;
        }
        let m = a.recv(t, label, msg);
        let r = t.challenge_field::<E>();
        claim = a.reduce_round(claim, &m, degree, r)?;
        point.push(r);
    }
    Some((point, claim))
}

/// Replay `vars` rounds of a degree-2 sum-check whose messages are `(c0, c2)` of
/// `g(X) = c0 + c1 X + c2 X^2` in the mode of `a`; the point and the reduced claim. In
/// characteristic 2 the round claim `g(0) + g(1)` is `c1 + c2`, which fixes `c1`, so
/// `g(r) = c0 + (claim + c2 + c2 r) r`.
pub fn verify_quad_rounds<E: ChallengeField, A: Algebra<E>>(
    a: &mut A,
    t: &mut BinTranscript,
    label: &[u8],
    mut claim: A::V,
    rounds: &[[E; 2]],
    vars: usize,
) -> Option<(Vec<E>, A::V)> {
    if rounds.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for msg in rounds {
        let m = a.recv(t, label, msg);
        let r = t.challenge_field::<E>();
        claim = m[0].clone() + (claim + m[1].clone() + m[1].clone() * r) * r;
        point.push(r);
    }
    Some((point, claim))
}

/// A hidden value: `c + sum_i coeff_i bank[slot_i]`, slots ascending, no zero coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hid<E: ChallengeField = BinExt> {
    pub c: E,
    pub terms: Vec<(usize, E)>,
}

impl<E: ChallengeField> Hid<E> {
    /// The value of bank slot `slot`.
    pub fn slot(slot: usize) -> Self {
        Self { c: E::ZERO, terms: vec![(slot, E::ONE)] }
    }

    /// `sent + bank[slot]`: what a padded message stands for.
    pub fn padded(sent: E, slot: usize) -> Self {
        Self { c: sent, terms: vec![(slot, E::ONE)] }
    }

    pub fn is_public(&self) -> bool {
        self.terms.is_empty()
    }

    /// The value under the bank `bank` (prover side and tests).
    pub fn eval(&self, bank: impl Fn(usize) -> E) -> E {
        self.terms.iter().fold(self.c, |acc, &(s, k)| acc + k * bank(s))
    }

    /// The same sparse sum serves both carried claims and bank queries. Allocate once for
    /// all input terms, then sort and coalesce in place. Equal slots can be added in any
    /// order in the field. Only drop zeros after the whole run of equal slots is combined.
    pub(crate) fn weighted_parts<'a>(
        values: impl Iterator<Item = (E, &'a [(usize, E)])> + Clone,
        weights: impl Iterator<Item = E>,
    ) -> Self {
        let mut terms = Vec::with_capacity(values.clone().map(|(_, xs)| xs.len()).sum());
        let mut c = E::ZERO;
        for ((v, xs), w) in values.zip(weights) {
            c += v * w;
            terms.extend(xs.iter().map(|&(slot, x)| (slot, x * w)));
        }
        terms.sort_unstable_by_key(|&(slot, _)| slot);
        terms.dedup_by(|x, into| {
            if x.0 != into.0 {
                return false;
            }
            into.1 += x.1;
            true
        });
        terms.retain(|&(_, x)| x != E::ZERO);
        Self { c, terms }
    }

    pub(crate) fn reduce_round(self, msg: &[Self], degree: usize, r: E) -> Option<Self> {
        if msg.len() != degree || degree == 0 {
            return None;
        }
        // p(1) = claim + p(0), so the first two weights on [claim, p(0), p(2), ...]
        // are L_1(r) and L_0(r) + L_1(r).
        let mut w = lagrange_at(degree, r);
        let (l0, l1) = (w[0], w[1]);
        w[0] = l1;
        w[1] = l0 + l1;
        Some(Self::weighted_sum(core::iter::once(&self).chain(msg), w.into_iter()))
    }
}

impl<E: ChallengeField> From<E> for Hid<E> {
    fn from(c: E) -> Self {
        Self { c, terms: Vec::new() }
    }
}

impl<E: ChallengeField> core::ops::Add for Hid<E> {
    type Output = Hid<E>;

    fn add(self, rhs: Hid<E>) -> Hid<E> {
        let mut terms = Vec::with_capacity(self.terms.len() + rhs.terms.len());
        let (mut x, mut y) = (self.terms.into_iter().peekable(), rhs.terms.into_iter().peekable());
        loop {
            let next = match (x.peek(), y.peek()) {
                (Some(&(i, _)), Some(&(j, _))) if i == j => {
                    let (a, b) = (x.next().expect("peeked").1, y.next().expect("peeked").1);
                    (i, a + b)
                }
                (Some(&(i, _)), Some(&(j, _))) if i < j => x.next().expect("peeked"),
                (Some(_), Some(_)) | (None, Some(_)) => y.next().expect("peeked"),
                (Some(_), None) => x.next().expect("peeked"),
                (None, None) => break,
            };
            if next.1 != E::ZERO {
                terms.push(next);
            }
        }
        Hid { c: self.c + rhs.c, terms }
    }
}

impl<E: ChallengeField> core::ops::Mul<E> for Hid<E> {
    type Output = Hid<E>;

    fn mul(self, k: E) -> Hid<E> {
        if k == E::ZERO {
            return Hid::from(E::ZERO);
        }
        Hid { c: self.c * k, terms: self.terms.into_iter().map(|(s, x)| (s, x * k)).collect() }
    }
}

impl<E: ChallengeField> Val<E> for Hid<E> {
    fn public_part(&self) -> E {
        self.c
    }

    fn weighted_sum<'a>(values: impl Iterator<Item = &'a Self> + Clone, weights: impl Iterator<Item = E>) -> Self
    where
        Self: 'a,
    {
        Self::weighted_parts(values.map(|v| (v.c, v.terms.as_slice())), weights)
    }
}

/// How many bank slots a coprocessor's hiding run uses: one per field element it sends and three
/// per product of hidden values its verifier takes. Both are functions of the public shape.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HiddenShape {
    pub sends: usize,
    pub products: usize,
}

impl HiddenShape {
    pub const fn slots(&self) -> usize {
        self.sends + 3 * self.products
    }

    /// The shape to give [`crate::zk::ZkSlabProver::commit_uniform`] and the verifier for this
    /// coprocessor: one block of `slots` uniform bank slots.
    pub fn mask_shape(&self) -> Vec<Vec<usize>> {
        vec![vec![self.slots().max(1) - 1]]
    }
}

enum Pads<'a, E> {
    Plain,
    Committed(&'a [E]),
    /// Capture the padded values in send order for a second witness to explain.
    #[cfg(test)]
    Recording { pads: &'a [E], view: &'a mut Vec<E> },
    /// The padded values are given (`view`); the pads that explain them are collected.
    #[cfg(any(test, feature = "hiding-check"))]
    Explained { view: &'a [E], pads: Vec<E> },
}

/// Restricted public-header binding view of a [`BinTranscript`], usable **only** before the
/// first prover message is sent through [`Tx`]. Exposes only public header/descriptor absorption
/// (digests, descriptor words, counts, small tags) and challenge draws — intentionally omitting
/// `absorb_ext` and `absorb_gf64` — so a [`Coprocessor::prove_in`] cannot accidentally absorb
/// unpadded private witness field elements directly into the Fiat–Shamir transcript.
pub struct PublicHeader<'a> {
    t: Sink<'a>,
}

/// Where a [`PublicHeader`]'s words go: into a transcript, or onto a list (the flat verifier's
/// statement words, `crate::flat_lean`, which its compiled sequence absorbs in their place).
enum Sink<'a> {
    Transcript(&'a mut BinTranscript),
    /// The words in the order the transcript would absorb them, and whether a draw was asked
    /// for (a header that draws has no word list: its words depend on the transcript).
    Words { out: &'a mut Vec<u64>, drew: bool },
}

/// Bytes as little-endian words, the last zero-padded (`BinTranscript`'s encoding of digests and
/// byte strings).
fn le_words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks(8).map(|c| {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

impl<'a> PublicHeader<'a> {
    /// Wrap a verifier's transcript so `Coprocessor::verify_in` shares the exact same `bind`
    /// routine as `prove_in`.
    #[inline]
    pub fn new(t: &'a mut BinTranscript) -> Self {
        Self { t: Sink::Transcript(t) }
    }

    /// A header that writes onto `out` the words [`Self::new`] would absorb, in order.
    pub(crate) fn recording(out: &'a mut Vec<u64>) -> Self {
        Self { t: Sink::Words { out, drew: false } }
    }

    /// Whether a recording header was asked for a challenge.
    pub(crate) fn drew(&self) -> bool {
        matches!(self.t, Sink::Words { drew: true, .. })
    }

    fn words(&mut self, label: &[u8], words: impl Iterator<Item = u64>) {
        match &mut self.t {
            Sink::Transcript(t) => words.for_each(|w| t.absorb_word(label, w)),
            Sink::Words { out, .. } => out.extend(words),
        }
    }

    #[inline]
    pub fn absorb_digest32(&mut self, label: &[u8], digest: &[u8; 32]) {
        self.words(label, le_words(digest));
    }

    /// An application digest (a key or statement digest), as [`BinTranscript::absorb_app_digest`].
    #[inline]
    pub fn absorb_app_digest(&mut self, label: &[u8], digest: &dsig_field::keccak::Digest) {
        self.words(label, le_words(digest));
    }

    #[inline]
    pub fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        self.words(label, words.iter().copied());
    }

    #[inline]
    pub fn absorb_word(&mut self, label: &[u8], word: u64) {
        self.words(label, core::iter::once(word));
    }

    #[inline]
    pub fn absorb_count(&mut self, label: &[u8], count: usize) {
        self.absorb_word(label, count as u64);
    }

    /// A byte string: its length in bytes, then the bytes as little-endian words.
    #[inline]
    pub fn absorb_header(&mut self, label: &[u8], bytes: &[u8]) {
        self.words(label, core::iter::once(bytes.len() as u64).chain(le_words(bytes)));
    }

    #[inline]
    pub fn absorb_small(&mut self, label: &[u8], params: &[u8]) {
        self.words(label, params.iter().map(|&b| u64::from(b)));
    }

    #[inline]
    pub fn draw_challenge(&mut self) -> BinExt {
        self.draw_field()
    }

    #[inline]
    pub fn draw_challenges(&mut self, count: usize) -> Vec<BinExt> {
        self.draw_fields(count)
    }

    /// One challenge in the field `E` (at `BinExt`, [`Self::draw_challenge`]).
    #[inline]
    pub fn draw_field<E: ChallengeField>(&mut self) -> E {
        match &mut self.t {
            Sink::Transcript(t) => t.challenge_field(),
            Sink::Words { drew, .. } => {
                *drew = true;
                E::ZERO
            }
        }
    }

    /// `count` challenges in the field `E`.
    #[inline]
    pub fn draw_fields<E: ChallengeField>(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.draw_field()).collect()
    }
}

/// The prover's channel: where a coprocessor sends its elements of the challenge field `E`.
pub struct Tx<'a, E: ChallengeField = BinExt> {
    t: &'a mut BinTranscript,
    pads: Pads<'a, E>,
    next: usize,
    short: bool,
    header_bound: bool,
}

impl<'a, E: ChallengeField> Tx<'a, E> {
    /// The transparent channel: values are absorbed as they are.
    pub fn plain(t: &'a mut BinTranscript) -> Self {
        Self { t, pads: Pads::Plain, next: 0, short: false, header_bound: false }
    }

    /// The hiding channel: the `i`-th value sent is absorbed as `value + pads[i]`.
    pub fn padded(t: &'a mut BinTranscript, pads: &'a [E]) -> Self {
        Self { t, pads: Pads::Committed(pads), next: 0, short: false, header_bound: false }
    }

    #[cfg(test)]
    pub(crate) fn recording(t: &'a mut BinTranscript, pads: &'a [E], view: &'a mut Vec<E>) -> Self {
        Self { pads: Pads::Recording { pads, view }, ..Self::padded(t, pads) }
    }

    /// A channel that sends `view[i]` as its `i`-th value whatever the prover computed, and
    /// collects the pad that explains it ([`Tx::explained_pads`]).
    #[cfg(any(test, feature = "hiding-check"))]
    pub(crate) fn explaining(t: &'a mut BinTranscript, view: &'a [E]) -> Self {
        Self { t, pads: Pads::Explained { view, pads: Vec::new() }, next: 0, short: false, header_bound: false }
    }

    #[cfg(any(test, feature = "hiding-check"))]
    pub(crate) fn explained_pads(self) -> Vec<E> {
        match self.pads {
            Pads::Explained { pads, .. } => pads,
            _ => Vec::new(),
        }
    }

    /// Bind public statement/descriptor metadata once at the start of a coprocessor run, before
    /// any prover field element is sent through [`Tx::send`]. Calling this after a send or more
    /// than once invalidates the hiding channel ([`Tx::used_exactly`] returns `false`).
    pub fn bind_public_header<R>(&mut self, f: impl FnOnce(&mut PublicHeader<'_>) -> R) -> R {
        if self.next != 0 || self.header_bound {
            self.short = true;
        }
        self.header_bound = true;
        let mut header = PublicHeader::new(self.t);
        f(&mut header)
    }

    /// Draw one Fiat–Shamir challenge from the transcript.
    #[inline]
    pub fn draw_challenge(&mut self) -> E {
        self.t.challenge_field()
    }

    /// Draw `count` Fiat–Shamir challenges from the transcript.
    #[inline]
    pub fn draw_challenges(&mut self, count: usize) -> Vec<E> {
        self.t.challenge_fields(count)
    }

    fn pad(&mut self, vals: &[E]) -> Vec<E> {
        if self.short {
            return vec![E::ZERO; vals.len()];
        }
        let at = self.next;
        let source = match &mut self.pads {
            Pads::Plain => return vals.to_vec(),
            Pads::Committed(pads) => at.checked_add(vals.len()).and_then(|end| pads.get(at..end)),
            #[cfg(test)]
            Pads::Recording { pads, .. } => at.checked_add(vals.len()).and_then(|end| pads.get(at..end)),
            #[cfg(any(test, feature = "hiding-check"))]
            Pads::Explained { view, pads } => {
                self.next += vals.len();
                let sent = &view[at..at + vals.len()];
                pads.extend(vals.iter().zip(sent).map(|(&v, &s)| v + s));
                return sent.to_vec();
            }
        };
        self.next = self.next.saturating_add(vals.len());
        match source {
            Some(p) => vals.iter().zip(p).map(|(&v, &p)| v + p).collect(),
            None => {
                self.short = true;
                vec![E::ZERO; vals.len()]
            }
        }
    }

    /// Send `vals`: absorbed under `label` as sent. Returns what the proof carries.
    pub fn send(&mut self, label: &[u8], vals: &[E]) -> Vec<E> {
        let sent = self.pad(vals);
        self.t.absorb_ext(label, &sent);
        #[cfg(test)]
        if let Pads::Recording { view, .. } = &mut self.pads {
            view.extend_from_slice(&sent);
        }
        sent
    }

    /// Send values that are public by construction, in both modes as they are and without a
    /// pad: each must already be masked by committed randomness that the coprocessor uses nowhere
    /// else in the clear (a field element of a segment it owns), so that it is uniform to the
    /// verifier. The verifier absorbs them under `label` from the proof.
    pub fn send_public(&mut self, label: &[u8], vals: &[E]) -> Vec<E> {
        self.t.absorb_ext(label, vals);
        vals.to_vec()
    }

    /// Send the two values of a degree-2 round ([`verify_quad_rounds`]).
    pub fn send_pair(&mut self, label: &[u8], msg: [E; 2]) -> [E; 2] {
        let sent = self.send(label, &msg);
        [sent[0], sent[1]]
    }

    /// A `send` for `dsig_field::sumcheck::prove_multivariate_with`: each round message is sent
    /// under `label` and kept in `msgs`, and the round's challenge is returned.
    pub fn rounds<'b>(&'b mut self, label: &'b [u8], msgs: &'b mut Vec<Vec<E>>) -> impl FnMut(&[E]) -> E + 'b {
        move |msg| {
            let sent = self.send(label, msg);
            msgs.push(sent);
            self.t.challenge_field()
        }
    }

    /// Whether exactly `sends` pads were used (always true of the transparent channel).
    pub fn used_exactly(&self, sends: usize) -> bool {
        matches!(self.pads, Pads::Plain) || (!self.short && self.next == sends)
    }

    /// The transcript itself, in the transparent mode only, for a component that has no hiding
    /// implementation and absorbs its messages directly. In the hiding mode it is `None`, and
    /// the run no longer counts as hiding ([`Tx::used_exactly`] is `false`).
    pub fn transparent(&mut self) -> Option<&mut BinTranscript> {
        match self.pads {
            Pads::Plain => Some(&mut *self.t),
            _ => {
                self.short = true;
                None
            }
        }
    }
}

/// The device continuation of a channel ([`crate::quad::RoundStart`]).
impl<'a, E: ChallengeField> Tx<'a, E> {
    /// How a device continues this channel for `rounds` rounds of [`Self::send_pair`] then
    /// [`Self::draw_challenge`] ([`crate::quad::RoundStart`]): the transcript's duplex words and the
    /// next `2 rounds` pads (none on the transparent channel). `None` where only the host can run
    /// them: an EVM transcript, a channel that ran short or has fewer pads left, an explaining one.
    pub fn round_start(&self, rounds: usize) -> Option<crate::quad::RoundStart<E>> {
        let duplex = self.t.device_duplex()?;
        if self.short {
            return None;
        }
        let pads = match &self.pads {
            Pads::Plain => Vec::new(),
            Pads::Committed(pads) => pads.get(self.next..self.next.checked_add(2 * rounds)?)?.to_vec(),
            #[cfg(test)]
            Pads::Recording { pads, .. } => pads.get(self.next..self.next.checked_add(2 * rounds)?)?.to_vec(),
            #[cfg(any(test, feature = "hiding-check"))]
            Pads::Explained { .. } => return None,
        };
        Some(crate::quad::RoundStart::Duplex { duplex, pads })
    }
}

/// Whether the challenge field `E` is `GF(2^320)`. The provers are written over `E` (and the device
/// runs both fields); the forms that exist only at `GF(2^320)` (the reduced fiber wire, the arx
/// programs' runs) ask this, a test each instance decides when it is compiled, and
/// [`from_320`] hands their values over unchanged.
pub(crate) fn is_320<E: ChallengeField>() -> bool {
    core::any::TypeId::of::<E>() == core::any::TypeId::of::<BinExt>()
}

/// A value of a form that exists only at `GF(2^320)`, at the prover's field `E`: reached only when
/// `E` is `BinExt` ([`is_320`]), so this is `x` itself.
pub(crate) fn from_320<T: 'static, U: 'static>(x: T) -> U {
    let mut slot = Some(x);
    (&mut slot as &mut dyn core::any::Any)
        .downcast_mut::<Option<U>>()
        .and_then(Option::take)
        .expect("a GF(2^320) form is used only at GF(2^320)")
}

mod payload_seal {
    pub trait Sealed {}
}

/// Sealed marker for audited [`Coprocessor::Proof`] payloads whose entire representation is
/// padded [`BinExt`] values with public vector shapes fixed by the coprocessor's public
/// parameters and [`HiddenShape`].
///
/// Only audited field-padded proof structs within `dsig-slab` may implement this trait.
/// [`crate::zk::HidingProof`] is implemented for [`HiddenProof<P>`] **only** when
/// `P: ApprovedHidingPayload`, so arbitrary unpadded bytes or witness-dependent metadata cannot
/// pass [`crate::zk::assert_hiding`]:
///
/// ```compile_fail
/// use dsig_slab::hidden::HiddenProof;
/// use dsig_slab::zk::assert_hiding;
/// const _: () = assert_hiding::<HiddenProof<Vec<u8>>>();
/// ```
///
/// ```compile_fail
/// use dsig_slab::hidden::HiddenProof;
/// use dsig_slab::slab::SlabOpening;
/// use dsig_slab::zk::assert_hiding;
/// const _: () = assert_hiding::<HiddenProof<SlabOpening>>();
/// ```
///
/// External crates also cannot implement `ApprovedHidingPayload` or forge a `HiddenProof` literal:
///
/// ```compile_fail
/// use dsig_slab::hidden::{ApprovedHidingPayload, HiddenProof};
/// struct Leak { bit: bool }
/// impl ApprovedHidingPayload for Leak {
///     fn payload_field_count(&self) -> Option<usize> { Some(0) }
/// }
/// ```
pub trait ApprovedHidingPayload: payload_seal::Sealed {
    /// Total number of [`BinExt`] elements carried by this proof payload, or `None` if an
    /// internal round vector has an invalid width.
    fn payload_field_count(&self) -> Option<usize>;

    /// Verify that the payload's field-element counts and structural invariants match `shape`.
    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for crate::arx::ArxProof {}
impl ApprovedHidingPayload for crate::arx::ArxProof {
    fn payload_field_count(&self) -> Option<usize> {
        self.field_count()
    }

    /// One product of hidden values per part: each part's `A~ B~`.
    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == self.finals.len() && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::word_ops::WordAndProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::word_ops::WordAndProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if !self.outer.iter().all(|r| r.len() == 3) {
            return None;
        }
        let outer = self.outer.len().checked_mul(3)?;
        let inner = self.inner.len().checked_mul(2)?;
        outer.checked_add(3)?.checked_add(inner)?.checked_add(1)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 1 && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for crate::word_ops::SimdWordAndProof {}
impl ApprovedHidingPayload for crate::word_ops::SimdWordAndProof {
    fn payload_field_count(&self) -> Option<usize> {
        if !self.outer.iter().all(|r| r.len() == 3) {
            return None;
        }
        let outer = self.outer.len().checked_mul(3)?;
        let inner = self.inner.len().checked_mul(2)?;
        outer.checked_add(3)?.checked_add(inner)?.checked_add(1)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 1 && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::word_ops::RaggedSimdWordAndProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::word_ops::RaggedSimdWordAndProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        let k = self.finals.len();
        if k == 0 || self.seg_vals.len() != k {
            return None;
        }
        if !self.outer.iter().all(|r| r.len() == 3) {
            return None;
        }
        let outer = self.outer.len().checked_mul(3)?;
        let finals = k.checked_mul(3)?;
        let inner = self.inner.len().checked_mul(2)?;
        outer.checked_add(finals)?.checked_add(inner)?.checked_add(k)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.finals.len() == shape.products && self.payload_field_count() == Some(shape.sends)
    }
}

fn claim_batch_field_count<E: ChallengeField>(b: &crate::pointer_link::ClaimBatchProof<E>) -> Option<usize> {
    if !b.rounds.iter().all(|r| r.len() == 2) {
        return None;
    }
    b.rounds.len().checked_mul(2)?.checked_add(1)
}

impl<E: ChallengeField> payload_seal::Sealed for crate::adjacent_link::AdjacentLinkProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::adjacent_link::AdjacentLinkProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if self.groups.is_empty() {
            return None;
        }
        let mut total = 0usize;
        for g in &self.groups {
            if !g.shift_rounds.iter().all(|r| r.len() == 3) || !g.lane_rounds.iter().all(|r| r.len() == 2) {
                return None;
            }
            total = total
                .checked_add(g.shift_rounds.len().checked_mul(3)?)?
                .checked_add(g.shift_vals.len())?
                .checked_add(g.lane_rounds.len().checked_mul(2)?)?
                .checked_add(claim_batch_field_count(&g.batch)?)?;
            for s in &g.sources {
                if !s.lane_rounds.iter().all(|r| r.len() == 2) {
                    return None;
                }
                total = total.checked_add(s.lane_rounds.len().checked_mul(2)?)?.checked_add(claim_batch_field_count(&s.batch)?)?;
            }
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products >= self.groups.len() && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::pointer_link::PointerLinkProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::pointer_link::PointerLinkProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if self.target_batches.is_empty()
            || self.hosts.is_empty()
            || self.t_vals.len() != self.target_batches.len()
            || !self.index_rounds.iter().all(|r| r.len() == 2)
        {
            return None;
        }
        let d = self.hosts[0].chunk.len();
        if d == 0 {
            return None;
        }
        let row_deg = d.checked_add(2)?.max(3);
        let rows = |rounds: &[Vec<E>]| rounds.iter().all(|r| r.len() == row_deg).then(|| rounds.len().checked_mul(row_deg)).flatten();
        let mut total = 2usize
            .checked_add(self.index_rounds.len().checked_mul(2)?)?
            .checked_add(self.t_vals.len())?;
        for b in &self.target_batches {
            total = total.checked_add(claim_batch_field_count(b)?)?;
        }
        // A link with shared rounds sends no shares and its rounds once, for all hosts and segments.
        let shares = match &self.shared {
            None => 2,
            Some(shared) => {
                if !shared.batch.iter().all(|r| r.len() == 2) {
                    return None;
                }
                total = total.checked_add(rows(&shared.row)?)?.checked_add(shared.batch.len().checked_mul(2)?)?;
                0
            }
        };
        for h in &self.hosts {
            if h.chunk.len() != d || h.mirror.len() != d {
                return None;
            }
            let hb = claim_batch_field_count(&h.host_batch)?;
            let pb = claim_batch_field_count(&h.ptr_batch)?;
            total = total
                .checked_add(shares + 2)?
                .checked_add(rows(&h.row_rounds)?)?
                .checked_add(d.checked_mul(2)?)?
                .checked_add(hb)?
                .checked_add(pb)?;
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        let Some(d) = self.hosts.first().map(|h| h.chunk.len()) else {
            return false;
        };
        let expected_products = d
            .checked_mul(2)
            .and_then(|x| x.checked_mul(self.hosts.len()))
            .and_then(|x| x.checked_add(1));
        expected_products == Some(shape.products) && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for crate::binext_mul::BinExtMulProof {}
impl ApprovedHidingPayload for crate::binext_mul::BinExtMulProof {
    fn payload_field_count(&self) -> Option<usize> {
        if !self.outer.iter().all(|r| r.len() == 3) {
            return None;
        }
        let outer = self.outer.len().checked_mul(3)?;
        let inner = self.inner.len().checked_mul(2)?;
        outer.checked_add(3)?.checked_add(inner)?.checked_add(1)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 1 && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::binext_mul::SimdBinExtMulProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::binext_mul::SimdBinExtMulProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if !self.outer.iter().all(|r| r.len() == 3) {
            return None;
        }
        let outer = self.outer.len().checked_mul(3)?;
        let inner = self.inner.len().checked_mul(2)?;
        outer.checked_add(3)?.checked_add(inner)?.checked_add(1)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 1 && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::wiring::WiringProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::wiring::WiringProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        let mut total = 0usize;
        for p in &self.parts {
            total = total.checked_add(2)?.checked_add(p.rounds.len().checked_mul(2)?)?;
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 0 && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: crate::intmul::MulField> payload_seal::Sealed for crate::intmul::IntMulProof<E> {}
/// Every field element of an [`crate::intmul::IntMulProof`] is padded except its `columns`, which
/// the coprocessor sends with [`Tx::send_public`]: each is a value plus a field element of the
/// coprocessor's mask segment, committed with the table and used nowhere else in the clear.
impl<E: crate::intmul::MulField> ApprovedHidingPayload for crate::intmul::IntMulProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        self.padded_fields()
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == self.products() && self.padded_fields() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for dsig_twist::TwistProof {}
impl ApprovedHidingPayload for dsig_twist::TwistProof {
    fn payload_field_count(&self) -> Option<usize> {
        self.payload_field_count()
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.expected_hidden_products() == Some(shape.products) && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for dsig_twist::TwistContinuationProof {}
impl ApprovedHidingPayload for dsig_twist::TwistContinuationProof {
    fn payload_field_count(&self) -> Option<usize> {
        self.payload_field_count()
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.expected_hidden_products() == Some(shape.products) && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for dsig_twist::SharedProof {}
impl ApprovedHidingPayload for dsig_twist::SharedProof {
    /// Every element of a one-address proof is sent through the channel.
    fn payload_field_count(&self) -> Option<usize> {
        Some(self.field_count())
    }
}

impl payload_seal::Sealed for crate::twist::TwistLaneProof {}
impl ApprovedHidingPayload for crate::twist::TwistLaneProof {
    /// The digit widths and cycle count are public shape; every field element is sent through
    /// the channel.
    fn payload_field_count(&self) -> Option<usize> {
        Some(self.proof.field_count())
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::twist::one_hot::FrobeniusOneHotProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::twist::one_hot::FrobeniusOneHotProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if !self.rounds.iter().all(|r| r.len() == 4) {
            return None;
        }
        self.rounds.len().checked_mul(4)?.checked_add(self.evals.len().checked_mul(2)?)
    }

    /// Two products a field: its cube.
    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.evals.len().checked_mul(2) == Some(shape.products) && self.payload_field_count() == Some(shape.sends)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::binary_router::BinaryRouterProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::binary_router::BinaryRouterProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        let degree = self.lane_rounds.first().map_or(0, Vec::len);
        if !self.lane_rounds.iter().all(|r| r.len() == degree) {
            return None;
        }
        let rounds = self.route_rounds.len().checked_mul(2)?.checked_add(self.lane_rounds.len().checked_mul(degree)?)?;
        rounds.checked_add(self.evals.len())?.checked_add(2)
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::aligned_link::AlignedLinkProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::aligned_link::AlignedLinkProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        if self.hosts.is_empty() {
            return None;
        }
        let mut total = 0usize;
        for h in &self.hosts {
            if h.vals.is_empty() || h.target_batches.is_empty() {
                return None;
            }
            total = total
                .checked_add(h.vals.len())?
                .checked_add(claim_batch_field_count(&h.host_batch)?)?;
            for b in &h.target_batches {
                total = total.checked_add(claim_batch_field_count(b)?)?;
            }
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        shape.products == 0 && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for dsig_keccak_gkr::GkrProof {}
impl ApprovedHidingPayload for dsig_keccak_gkr::GkrProof {
    fn payload_field_count(&self) -> Option<usize> {
        self.has_valid_shape().then(|| self.element_count())
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.rounds() == shape.products && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for crate::twist::mem_port::MemPortProof {}
impl ApprovedHidingPayload for crate::twist::mem_port::MemPortProof {
    fn payload_field_count(&self) -> Option<usize> {
        Some(self.field_count())
    }
}

impl<E: ChallengeField> payload_seal::Sealed for crate::keccak_in_place::KeccakInPlaceProof<E> {}
impl<E: ChallengeField> ApprovedHidingPayload for crate::keccak_in_place::KeccakInPlaceProof<E> {
    fn payload_field_count(&self) -> Option<usize> {
        let boundaries = self.gkr.boundary_count();
        if !self.gkr.has_valid_shape() {
            return None;
        }
        // A single-host shared gather reuses the GKR boundary values.
        // The verifier independently checks the mode against the bound layout.
        if self.gkr.variant().mixed() && self.vals.is_empty() && self.batches.len() == 1 {
            return self.gkr.element_count().checked_add(claim_batch_field_count(&self.batches[0])?);
        }
        if boundaries > 4 || self.vals.len() != boundaries {
            return None;
        }
        let n_hosts = self.vals[0].len();
        let n_vals = n_hosts.checked_mul(boundaries)?;
        if n_hosts == 0 || self.vals.iter().any(|v| v.len() != n_hosts) || self.batches.len() != n_vals {
            return None;
        }
        let mut total = self.gkr.element_count().checked_add(n_vals)?;
        for b in &self.batches {
            total = total.checked_add(claim_batch_field_count(b)?)?;
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        self.gkr.rounds() == shape.products
            && self.payload_field_count() == Some(shape.sends)
    }
}

impl payload_seal::Sealed for crate::channel::ChannelProof {}
impl ApprovedHidingPayload for crate::channel::ChannelProof {
    fn payload_field_count(&self) -> Option<usize> {
        let n_emit = self.emit.len();
        let n_recv = self.recv.len();
        let n_ports = n_emit.checked_add(n_recv)?;
        let mut total = 0usize;
        match &self.gkr {
            None => {
                if n_ports != 0 {
                    return None;
                }
            }
            Some(g) => {
                if n_ports == 0 {
                    return None;
                }
                let n_max = g.layers.len();
                if n_max == 0 {
                    if !g.padded_leaf_evals.is_empty() {
                        return None;
                    }
                } else {
                    if g.padded_leaf_evals.len() != n_ports {
                        return None;
                    }
                    let kappa = n_ports.next_power_of_two().trailing_zeros() as usize;
                    for (d, layer) in g.layers.iter().enumerate() {
                        if layer.rounds.len() != d.checked_add(kappa)? {
                            return None;
                        }
                        total = total
                            .checked_add(layer.rounds.len().checked_mul(2)?)?
                            .checked_add(2)?;
                    }
                    total = total.checked_add(g.padded_leaf_evals.len())?;
                }
            }
        }
        for p in self.emit.iter().chain(&self.recv) {
            if !p.leaf_rounds.iter().all(|r| r.len() == 3) {
                return None;
            }
            total = total
                .checked_add(1)?
                .checked_add(p.leaf_rounds.len().checked_mul(3)?)?
                .checked_add(2)?
                .checked_add(p.col_rounds.len().checked_mul(2)?)?
                .checked_add(1)?;
        }
        Some(total)
    }

    fn matches_hidden_shape(&self, shape: HiddenShape) -> bool {
        let n_emit = self.emit.len();
        let n_recv = self.recv.len();
        let n_ports = n_emit + n_recv;
        let n_max = self.gkr.as_ref().map_or(0, |g| g.layers.len());
        let expected_products = n_emit
            .saturating_sub(1)
            .checked_add(n_recv.saturating_sub(1))
            .and_then(|v| v.checked_add(n_max))
            .and_then(|v| v.checked_add(n_ports));
        expected_products == Some(shape.products) && self.payload_field_count() == Some(shape.sends)
    }
}

/// Sealed, pure-[`BinExt`] proof payload for external [`Coprocessor`] implementations.
///
/// Its entire representation is the flat sequence of padded [`BinExt`] field elements the prover
/// sent, in send order, its length checked against [`HiddenShape::sends`] in
/// [`ApprovedHidingPayload::matches_hidden_shape`], so external coprocessors cannot carry unpadded
/// bytes, witness-dependent vector splits or metadata inside a [`HiddenProof<FieldPayload>`]. The
/// coprocessor's verifier reads the structure back from its public parameters. The number of
/// products is the coprocessor's ([`Coprocessor::hidden_shape`]), which
/// [`run_coprocessor_verifier`] checks against the proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FieldPayload {
    elems: Vec<BinExt>,
}

impl FieldPayload {
    #[inline]
    pub fn new(elems: Vec<BinExt>) -> Self {
        Self { elems }
    }

    #[inline]
    pub fn as_slice(&self) -> &[BinExt] {
        &self.elems
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.elems.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.elems.is_empty()
    }

    /// Field-element payload bytes (`elems.len() * BIN_EXT_BYTES`).
    #[inline]
    pub fn byte_len(&self) -> usize {
        self.elems.len() * dsig_binfield::BIN_EXT_BYTES
    }

    /// Canonical wire length of [`Self::to_bytes`].
    #[inline]
    pub fn wire_len(&self) -> usize {
        dsig_binfield::wire::COUNT_BYTES + self.byte_len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = dsig_binfield::wire::Writer::with_capacity(self.wire_len());
        w.count(self.elems.len());
        w.exts(&self.elems);
        let out = w.finish();
        debug_assert_eq!(out.len(), self.wire_len());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = dsig_binfield::wire::Reader::new(bytes);
        let n = r.count_within(usize::MAX, dsig_binfield::BIN_EXT_BYTES)?;
        let elems = r.exts(n)?;
        r.finish()?;
        Some(Self { elems })
    }

    /// Test-only mutable slice hook for cross-crate verifier tests (never compiled in production).
    #[cfg(any(test, feature = "test-tamper"))]
    #[doc(hidden)]
    pub fn as_mut_slice_for_test(&mut self) -> &mut [BinExt] {
        &mut self.elems
    }
}

impl payload_seal::Sealed for FieldPayload {}
impl ApprovedHidingPayload for FieldPayload {
    fn payload_field_count(&self) -> Option<usize> {
        Some(self.elems.len())
    }
}

/// A coprocessor with one implementation for both modes, over the challenge field `E`.
pub trait Coprocessor<E: ChallengeField = BinExt> {
    type Proof: ApprovedHidingPayload;
    type Error;
    /// The slots a hiding run uses.
    fn hidden_shape(&self, layout: &Layout) -> HiddenShape;
    /// Prove, sending every field element through `tx`. The claims carry their true values.
    fn prove_in(&self, table: &Bits<'_>, rng: &mut XofRng, tx: &mut Tx<'_, E>) -> Result<(Self::Proof, Vec<Claim<E>>), Self::Error>;
    /// Verify in the mode of `a`. The claims' values are the mode's.
    #[allow(clippy::type_complexity)]
    fn verify_in<A: Algebra<E>>(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<E>, A::V)>, Self::Error>;
}

/// What a hiding run adds to a coprocessor's proof: per product of hidden values, the padded
/// product `w'`, the padded cross term `t'` and the opened `z`.
///
/// Internals are `pub(crate)` so external crates cannot forge a `HiddenProof` from a transparent
/// proof without going through [`crate::zk::ZkSlabProver::run_hidden`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HiddenProof<P, E: ChallengeField = BinExt> {
    pub(crate) inner: P,
    pub(crate) products: Vec<E>,
    pub(crate) cross: Vec<E>,
    pub(crate) opened: Vec<E>,
}

impl<P, E: ChallengeField> HiddenProof<P, E> {
    /// Read-only access to the padded inner coprocessor proof payload.
    #[inline]
    pub fn inner(&self) -> &P {
        &self.inner
    }

    /// Read-only access to the padded product wires `w'`.
    #[inline]
    pub fn products(&self) -> &[E] {
        &self.products
    }

    /// Read-only access to the padded product cross terms `t'`.
    #[inline]
    pub fn cross(&self) -> &[E] {
        &self.cross
    }

    /// Read-only access to the opened product check values `z`.
    #[inline]
    pub fn opened(&self) -> &[E] {
        &self.opened
    }

    /// Bytes of what the hiding run adds to the coprocessor's proof: three field elements per product.
    pub fn added_bytes(&self) -> usize {
        E::BYTES * (self.products.len() + self.cross.len() + self.opened.len())
    }

    /// Test-only tamper hook for cross-crate verifier tests (never compiled in production).
    #[cfg(any(test, feature = "test-tamper"))]
    #[doc(hidden)]
    pub fn tamper_for_test(&mut self, f: impl FnOnce(&mut P, &mut [E], &mut [E], &mut [E])) {
        f(&mut self.inner, &mut self.products, &mut self.cross, &mut self.opened);
    }
}

impl<P: ApprovedHidingPayload, E: ChallengeField> HiddenProof<P, E> {
    /// Encode a sealed hiding coprocessor proof onto `w` given the inner payload's canonical bytes
    /// (zero-padded to 64-bit word alignment).
    pub fn write_with(&self, w: &mut dsig_binfield::wire::Writer, inner_bytes: &[u8]) {
        assert_eq!(self.products.len(), self.cross.len());
        assert_eq!(self.products.len(), self.opened.len());
        w.count(inner_bytes.len());
        w.part(inner_bytes);
        let pad = (8 - (inner_bytes.len() % 8)) % 8;
        if pad > 0 {
            w.part(&[0u8; 8][..pad]);
        }
        w.count(self.products.len());
        w.exts(&self.products);
        w.exts(&self.cross);
        w.exts(&self.opened);
    }

    /// Decode a sealed hiding coprocessor proof over `E` from `r`, enforcing [`ApprovedHidingPayload::matches_hidden_shape`].
    pub fn decode_with(
        r: &mut dsig_binfield::wire::Reader<'_>,
        decode_inner: impl FnOnce(&[u8]) -> Option<P>,
    ) -> Option<Self> {
        let inner_len = r.count_within(usize::MAX, 1)?;
        let inner_bytes = r.part(inner_len)?;
        let pad = (8 - (inner_len % 8)) % 8;
        if pad > 0 && r.part(pad)?.iter().any(|&b| b != 0) {
            return None;
        }
        let inner = decode_inner(inner_bytes)?;
        let n_prod = r.count_within(usize::MAX, 3 * E::BYTES)?;
        let products = r.fields(n_prod)?;
        let cross = r.fields(n_prod)?;
        let opened = r.fields(n_prod)?;
        let shape = HiddenShape {
            sends: inner.payload_field_count()?,
            products: n_prod,
        };
        if !inner.matches_hidden_shape(shape) {
            return None;
        }
        Some(Self { inner, products, cross, opened })
    }
}

impl<P: ApprovedHidingPayload> HiddenProof<P> {
    /// [`HiddenProof::decode_with`] at `GF(2^320)`.
    pub fn read_with(r: &mut dsig_binfield::wire::Reader<'_>, decode_inner: impl FnOnce(&[u8]) -> Option<P>) -> Option<Self> {
        Self::decode_with(r, decode_inner)
    }
}

/// The prover's `Masks` refusal, naming in test builds the step that refused.
fn masks_at<E>(_step: &str) -> crate::zk::ZkSlabError<E> {
    #[cfg(test)]
    eprintln!("run_coprocessor_prover: Masks at {_step}");
    crate::zk::ZkSlabError::Masks
}

/// Single-source hiding coprocessor prover execution shared by [`crate::zk::ZkSlabProver::run_hidden`]
/// and external hiding slab backends (e.g. `SLBZ` v2).
///
/// Runs `c.prove_in` over `Tx::padded`, replays `c.verify_in` on `Recorder::prover`, verifies all
/// collected bank queries hold against `pads` (an honest prover stops on a false one), and returns the
/// sealed [`HiddenProof`], hidden table claims `(point, Hid)`, and bank `SparseQuery` obligations.
#[allow(clippy::type_complexity)]
pub fn run_coprocessor_prover<E: crate::intmul::MulField, C: Coprocessor<E>>(
    c: &C,
    bits: &Bits<'_>,
    base: usize,
    pads: &[E],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(HiddenProof<C::Proof, E>, Vec<(Vec<E>, Hid<E>)>, Vec<SparseQuery<E>>), crate::zk::ZkSlabError<C::Error>> {
    let shape = c.hidden_shape(bits.layout);
    if pads.len() < shape.slots() {
        return Err(masks_at("pads"));
    }
    let mut replay = t.clone();
    let mut tx = Tx::padded(t, &pads[..shape.sends]);
    let (inner, true_claims) = c.prove_in(bits, rng, &mut tx).map_err(crate::zk::ZkSlabError::Coprocessor)?;
    if !tx.used_exactly(shape.sends) || !inner.matches_hidden_shape(shape) {
        #[cfg(test)]
        eprintln!("sends {} payload {:?} products {} used {}", shape.sends, inner.payload_field_count(), shape.products, tx.used_exactly(shape.sends));
        return Err(masks_at("shape"));
    }
    let mut rec = Recorder::prover(base, shape, pads);
    let hidden = c.verify_in(bits.layout, &inner, &mut rec, &mut replay).map_err(crate::zk::ZkSlabError::Coprocessor)?;
    if t.clone().challenge_ext() != replay.clone().challenge_ext() {
        return Err(masks_at("transcript"));
    }
    let same = hidden.len() == true_claims.len()
        && hidden.iter().zip(&true_claims).all(|((z, v), (tz, tv))| z == tz && v.eval(|s| pads[s - base]) == *tv);
    if !same {
        #[cfg(test)]
        eprintln!("claims {} true {} points {:?}", hidden.len(), true_claims.len(), hidden.iter().zip(&true_claims).map(|((z, v), (tz, tv))| (z == tz, v.eval(|s| pads[s - base]) == *tv)).collect::<Vec<_>>());
        return Err(masks_at("claims"));
    }
    let ((products, cross, opened), queries) = rec.seal_prover(t).ok_or_else(|| masks_at("seal"))?;
    let fails = queries.iter().any(|q| {
        q.terms.iter().fold(E::ZERO, |acc, &(slot, coeff)| acc + coeff * pads[slot - base]) != q.value
    });
    #[cfg(test)]
    let fails = fails && !KEEP_FALSE.get();
    if fails {
        return Err(masks_at("queries"));
    }
    Ok((HiddenProof { inner, products, cross, opened }, hidden, queries))
}

/// Single-source hiding coprocessor verifier execution matching [`run_coprocessor_prover`].
#[allow(clippy::type_complexity)]
pub fn run_coprocessor_verifier<E: crate::intmul::MulField, C: Coprocessor<E>>(
    c: &C,
    layout: &Layout,
    proof: &HiddenProof<C::Proof, E>,
    base: usize,
    t: &mut BinTranscript,
) -> Result<(Vec<(Vec<E>, Hid<E>)>, Vec<SparseQuery<E>>), crate::zk::ZkSlabError<C::Error>> {
    let shape = c.hidden_shape(layout);
    if !proof.inner.matches_hidden_shape(shape)
        || proof.products.len() != shape.products
        || proof.cross.len() != shape.products
        || proof.opened.len() != shape.products
    {
        return Err(crate::zk::ZkSlabError::Masks);
    }
    let mut rec = Recorder::verifier(base, shape, &proof.products);
    let hidden = c.verify_in(layout, &proof.inner, &mut rec, t).map_err(crate::zk::ZkSlabError::Coprocessor)?;
    let queries = rec.seal_verifier(&proof.cross, &proof.opened, t).ok_or(crate::zk::ZkSlabError::Masks)?;
    Ok((hidden, queries))
}

impl HiddenProof<FieldPayload> {
    /// Total field-element bytes carried by this hiding coprocessor proof (padded inner messages
    /// plus product-check wires).
    #[inline]
    pub fn byte_len(&self) -> usize {
        self.inner.byte_len() + self.added_bytes()
    }

    /// Canonical wire length of [`Self::to_bytes`].
    #[inline]
    pub fn wire_len(&self) -> usize {
        // `FieldPayload::wire_len` is `8 + 40 * N`, already 8-byte aligned (zero pad bytes).
        dsig_binfield::wire::COUNT_BYTES
            + self.inner.wire_len()
            + dsig_binfield::wire::COUNT_BYTES
            + self.added_bytes()
    }

    /// Encode this sealed hiding proof canonically.
    pub fn to_bytes(&self) -> Vec<u8> {
        let inner_bytes = self.inner.to_bytes();
        let mut w = dsig_binfield::wire::Writer::with_capacity(self.wire_len());
        self.write_with(&mut w, &inner_bytes);
        let out = w.finish();
        debug_assert_eq!(out.len(), self.wire_len());
        out
    }

    /// Decode a canonical sealed hiding proof, with bounded lengths before allocation. The
    /// verifier checks both counts against the coprocessor's [`HiddenShape`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = dsig_binfield::wire::Reader::new(bytes);
        let proof = Self::read_with(&mut r, FieldPayload::from_bytes)?;
        r.finish()?;
        Some(proof)
    }
}

#[cfg(test)]
thread_local! {
    /// The index of a check ([`Algebra::zero`]) that every [`Recorder`] made on this thread skips.
    pub(crate) static DROP_CHECK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
    /// The prover of a hiding run goes on when a check fails of its pads
    /// ([`crate::zk::ZkSlabProver::run_hidden`]): the prover of a false statement, which makes
    /// every check and leaves the verdict to the verifier.
    pub(crate) static KEEP_FALSE: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// One hiding run from commitment to verdict, for the coprocessors' tests.
#[cfg(test)]
pub(crate) mod harness {
    use super::*;
    use crate::zk::{ZkSlabProver, ZkSlabVerifier};
    use dsig_binfield::BinZkProfile;

    /// How a test run differs from an honest run.
    #[derive(Clone, Copy, Default)]
    pub(crate) struct Variant {
        /// The index of a check the prover's replay of the verifier skips.
        pub prover_drops: Option<usize>,
        /// The index of a check the verifier skips.
        pub verifier_drops: Option<usize>,
        /// The prover goes on when a check fails of its pads.
        pub keeps_false: bool,
    }

    /// Commit `table`, run `co` hiding, open, verify. An error names its step: `prove` (the
    /// prover's run or opening), `run` (the verifier's replay) or `finish` (the opening's check).
    pub(crate) fn run<C: Coprocessor>(layout: &Layout, table: &[u64], co: &C, variant: Variant) -> Result<HiddenProof<C::Proof>, String>
    where
        C::Error: core::fmt::Debug,
    {
        run_changed(layout, table, co, variant, &|_| ())
    }

    /// [`run`], with the coprocessor's proof changed by `change` between the prover and the verifier.
    pub(crate) fn run_changed<C: Coprocessor>(
        layout: &Layout,
        table: &[u64],
        co: &C,
        variant: Variant,
        change: &dyn Fn(&mut HiddenProof<C::Proof>),
    ) -> Result<HiddenProof<C::Proof>, String>
    where
        C::Error: core::fmt::Debug,
    {
        let shapes = vec![co.hidden_shape(layout).mask_shape()];
        let profile = BinZkProfile::Everyday80;
        let mut rng = XofRng::from_seed([0x51; 32]);
        let (mut proof, opening) = {
            const MAX_GP_RETRIES: usize = 16;
            let mut res = None;
            for _ in 0..MAX_GP_RETRIES {
                let mut t = BinTranscript::new(b"hidden-run");
                let mut sp = ZkSlabProver::commit_uniform(layout.clone(), table, &shapes, b"stmt", profile, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t)
                    .map_err(|e| format!("prove: {e:?}"))?;
                DROP_CHECK.set(variant.prover_drops);
                KEEP_FALSE.set(variant.keeps_false);
                let proof = sp.run_hidden(co, &mut rng, &mut t);
                DROP_CHECK.set(None);
                KEEP_FALSE.set(false);
                let proof = proof.map_err(|e| format!("prove: {e:?}"))?;
                match sp.open_slab(&mut t) {
                    Ok(opening) => {
                        res = Some((proof, opening));
                        break;
                    }
                    Err(crate::zk::ZkSlabError::GeneralPosition) => continue,
                    Err(e) => return Err(format!("prove: {e:?}")),
                }
            }
            res.ok_or_else(|| "prove: GeneralPosition".to_string())?
        };
        change(&mut proof);
        let mut t = BinTranscript::new(b"hidden-run");
        let mut sv = ZkSlabVerifier::new_for_opening(layout.clone(), &shapes, &opening, b"stmt", profile, &crate::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut t)
            .map_err(|e| format!("run: {e:?}"))?;
        DROP_CHECK.set(variant.verifier_drops);
        let ran = sv.run_hidden(co, &proof, &mut t);
        DROP_CHECK.set(None);
        ran.map_err(|e| format!("run: {e:?}"))?;
        sv.finish_slab(&opening, &mut t).map_err(|e| format!("finish: {e:?}"))?;
        Ok(proof)
    }

    /// The verdict on a prover that makes every check on a false table and goes on
    /// ([`Variant::keeps_false`]). The coset BaseFold prover opens whatever it is asked, so the
    /// verifier rejects it directly in every build. The Ligero prover checks its own combined
    /// query under `debug_assertions` and stops there; without them it opens and the verifier
    /// refuses. `Ok(())` when the false table was refused in the way the build allows.
    pub(crate) fn false_table_rejected<C: Coprocessor>(layout: &Layout, table: &[u64], co: &C) -> Result<(), String>
    where
        C::Error: core::fmt::Debug,
    {
        let variant = Variant { keeps_false: true, ..Variant::default() };
        let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(layout, table, co, variant)));
        DROP_CHECK.set(None);
        KEEP_FALSE.set(false);
        match verdict {
            Ok(Err(e)) if e.starts_with("finish: ") => Ok(()),
            Ok(Ok(_)) => Err("the false table was accepted".into()),
            Ok(Err(e)) => Err(format!("refused before the opening: {e}")),
            Err(_) => Err("the prover panicked where no assertion of its own stands".into()),
        }
    }

    /// What becomes of a false `table`, `check` being the index of the check of `co` that its
    /// falsity fails. The honest prover stops on it. A prover that skips the check is rejected
    /// at the opening, since the verifier's query is not one it opened. With the check skipped
    /// by both parties the false table is accepted: that check carries the relation. And a
    /// prover that makes every check and goes on is rejected by the verifier
    /// ([`false_table_rejected`]).
    pub(crate) fn false_table_outcomes<C: Coprocessor>(layout: &Layout, table: &[u64], co: &C, check: usize)
    where
        C::Error: core::fmt::Debug,
    {
        let honest = run(layout, table, co, Variant::default()).map(|_| ()).unwrap_err();
        assert_eq!(honest, "prove: Masks");
        let alone = Variant { prover_drops: Some(check), ..Variant::default() };
        let refused = run(layout, table, co, alone).map(|_| ()).unwrap_err();
        assert!(refused.starts_with("finish: "), "{refused}");
        let both = Variant { prover_drops: Some(check), verifier_drops: Some(check), keeps_false: false };
        run(layout, table, co, both).map(|_| ()).unwrap_or_else(|e| panic!("the false table without check {check}: {e}"));
        false_table_rejected(layout, table, co).unwrap_or_else(|e| panic!("{e}"));
    }

    pub(crate) use super::two_views::one_view_two_witnesses;
}

/// Zero knowledge of one coprocessor run as a statement about pads, for the tests of the
/// coprocessors in this crate and in the crates that define their own (`hiding-check`).
#[cfg(any(test, feature = "hiding-check"))]
pub mod two_views {
    use super::*;

    /// Everything a hiding run shows before the opening, and the pads it ran under.
    pub struct View {
        /// The padded messages, in the order sent.
        pub sent: Vec<BinExt>,
        /// The products' messages: `w'`, `t'` and `z`.
        pub products: (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>),
        pub queries: Vec<SparseQuery>,
        /// The claims: their points, public parts and pads.
        pub claims: Vec<(Vec<BinExt>, Hid)>,
        pub pads: Vec<BinExt>,
    }

    /// The view of `co`'s honest run on `words`. `sends` is `Ok(pads)`, the committed pads of
    /// the messages, or `Err(view)`, the padded messages themselves, from which the pads are
    /// derived; `product_pads` gives the products' slots from their factors.
    fn view<C: Coprocessor>(
        layout: &Layout,
        co: &C,
        words: &[u64],
        sends: Result<&[BinExt], &[BinExt]>,
        product_pads: &dyn Fn(&[(BinExt, BinExt)]) -> Vec<BinExt>,
        sent_in_order: &dyn Fn(&C::Proof) -> Vec<BinExt>,
    ) -> View
    where
        C::Error: core::fmt::Debug,
    {
        let shape = co.hidden_shape(layout);
        let bits = Bits { layout, words };
        let mut t = BinTranscript::new(b"view");
        let replay = t.clone();
        let (proof, true_claims, send_pads) = match sends {
            Ok(pads) => {
                let mut tx = Tx::padded(&mut t, pads);
                let (p, c) = co.prove_in(&bits, &mut XofRng::from_seed([0; 32]), &mut tx).unwrap();
                assert!(tx.used_exactly(shape.sends));
                (p, c, pads.to_vec())
            }
            Err(view) => {
                let mut tx = Tx::explaining(&mut t, view);
                let (p, c) = co.prove_in(&bits, &mut XofRng::from_seed([0; 32]), &mut tx).unwrap();
                (p, c, tx.explained_pads())
            }
        };
        assert_eq!(send_pads.len(), shape.sends);
        // The factors of the products depend on the message pads only: no product feeds another
        // in the coprocessors this is used on.
        let mut pads = send_pads.clone();
        pads.resize(shape.slots(), BinExt::ZERO);
        let factors = {
            let mut rec = Recorder::prover(0, shape, &pads);
            co.verify_in(layout, &proof, &mut rec, &mut replay.clone()).unwrap();
            rec.factor_values()
        };
        pads.truncate(shape.sends);
        pads.extend(product_pads(&factors));
        let mut rec = Recorder::prover(0, shape, &pads);
        let claims = co.verify_in(layout, &proof, &mut rec, &mut replay.clone()).unwrap();
        let (products, queries) = rec.seal_prover(&mut t).unwrap();
        for ((z, v), (tz, tv)) in claims.iter().zip(&true_claims) {
            assert_eq!((z, v.eval(|s| pads[s])), (tz, *tv), "a hidden claim is the true claim under the pads");
        }
        assert!(queries.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads[s]) == q.value), "every query holds of the pads");
        View { sent: sent_in_order(&proof), products, queries, claims, pads }
    }

    /// Zero knowledge of a run, as a statement about pads: take the view of the table `wa` under
    /// uniform pads; for another table `wb` that satisfies `co` there are pads (the first
    /// table's, shifted) under which its honest run shows exactly that view, with the same
    /// queries, all of them true, and the same public parts of its claims. The pads are in
    /// bijection, so under uniform pads the two views are identically distributed. What is left
    /// is the opening. `sent_in_order` lists a proof's field elements in the order sent.
    pub fn one_view_two_witnesses<C: Coprocessor>(layout: &Layout, co: &C, wa: &[u64], wb: &[u64], sent_in_order: &dyn Fn(&C::Proof) -> Vec<BinExt>)
    where
        C::Error: core::fmt::Debug,
    {
        assert_ne!(wa, wb);
        let shape = co.hidden_shape(layout);
        let mut rng = XofRng::from_seed([0x77; 32]);
        let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
        let pads_a: Vec<BinExt> = (0..shape.slots()).map(|_| ext()).collect();
        let a = view(layout, co, wa, Ok(&pads_a[..shape.sends]), &|_| pads_a[shape.sends..].to_vec(), sent_in_order);
        assert_eq!(a.sent.len(), shape.sends);
        let (products, cross, opened) = &a.products;
        assert_eq!(products.len(), shape.products);

        // The verifier's `e` of the products, from the view alone.
        let e = {
            let mut t = BinTranscript::new(b"view");
            let mut tx = Tx::explaining(&mut t, &a.sent);
            co.prove_in(&Bits { layout, words: wb }, &mut XofRng::from_seed([0; 32]), &mut tx).unwrap();
            t.absorb_ext(LABEL_PRODUCTS, products);
            t.absorb_ext(LABEL_PRODUCTS, cross);
            t.challenge_ext()
        };
        // The second table's pads: its messages' pads are derived from the view; per product,
        // `alpha' = z + e a'`, and the two pads that keep `w'` and `t'`.
        let b = view(
            layout,
            co,
            wb,
            Err(&a.sent),
            &|factors| {
                factors
                    .iter()
                    .enumerate()
                    .flat_map(|(j, &(fa, fb))| {
                        let alpha = opened[j] + e * fa;
                        [products[j] + fa * fb, alpha, cross[j] + alpha * fb]
                    })
                    .collect()
            },
            sent_in_order,
        );
        assert!((&a.sent, &a.products, &a.queries) == (&b.sent, &b.products, &b.queries), "one view, two witnesses");
        assert!(a.claims == b.claims, "the claims' points, public parts and pads");
        assert_ne!(a.pads, b.pads, "under different pads");
    }
}

enum Side<'a, E: ChallengeField> {
    /// The prover, replaying its own proof: `pads` are this block's slot values.
    Prover { pads: &'a [E] },
    /// The verifier: `products` are the proof's `w'`.
    Verifier { products: &'a [E] },
}

/// The hiding mode's algebra. Both parties run the coprocessor's verifier on one: the verifier to
/// collect the linear queries, the prover (which knows the pads) to produce the products'
/// messages as well.
pub struct Recorder<'a, E: ChallengeField = BinExt> {
    base: usize,
    shape: HiddenShape,
    side: Side<'a, E>,
    sent: usize,
    factors: Vec<(Hid<E>, Hid<E>)>,
    products: Vec<E>,
    queries: Vec<SparseQuery<E>>,
    bad: bool,
    #[cfg(test)]
    pub(crate) forge_product: Option<E>,
    #[cfg(test)]
    pub(crate) skip_product_check: bool,
    #[cfg(test)]
    checks: usize,
}

impl<'a, E: crate::intmul::MulField> Recorder<'a, E> {
    fn new(base: usize, shape: HiddenShape, side: Side<'a, E>) -> Self {
        Self {
            base,
            shape,
            side,
            sent: 0,
            factors: Vec::new(),
            products: Vec::new(),
            queries: Vec::new(),
            bad: false,
            #[cfg(test)]
            forge_product: None,
            #[cfg(test)]
            skip_product_check: false,
            #[cfg(test)]
            checks: 0,
        }
    }

    /// The factors of every product so far, in the clear (prover side).
    #[cfg(any(test, feature = "hiding-check"))]
    pub(crate) fn factor_values(&self) -> Vec<(E, E)> {
        self.factors.iter().map(|(a, b)| (self.value(a), self.value(b))).collect()
    }

    /// The prover's recorder for a block of `shape.slots()` slots at bank slot `base` with the
    /// values `pads`.
    pub fn prover(base: usize, shape: HiddenShape, pads: &'a [E]) -> Self {
        assert!(pads.len() >= shape.slots(), "one pad per slot");
        Self::new(base, shape, Side::Prover { pads })
    }

    /// The verifier's recorder, reading the padded products `products` of the proof.
    pub fn verifier(base: usize, shape: HiddenShape, products: &'a [E]) -> Self {
        Self::new(base, shape, Side::Verifier { products })
    }

    fn value(&self, x: &Hid<E>) -> E {
        match self.side {
            Side::Prover { pads } => x.eval(|s| pads[s - self.base]),
            Side::Verifier { .. } => unreachable!("only the prover evaluates"),
        }
    }

    /// The slots of product `j`: its pad, `alpha` and the cross term's pad.
    fn product_slots(&self, j: usize) -> [usize; 3] {
        let at = self.base + self.shape.sends + 3 * j;
        [at, at + 1, at + 2]
    }

    fn product_wire(&self, j: usize) -> Hid<E> {
        Hid::padded(self.products[j], self.product_slots(j)[0])
    }

    /// The product check's two linear queries per product, with `e` drawn after `w'` and `t'`
    /// (`Dsig.Verifier.SealC.checkFrom`): the verifier's, and the prover's replay of it.
    fn check_products(&mut self, cross: &[E], opened: &[E], e: E) {
        for j in 0..self.factors.len() {
            let [_, s_alpha, s_t] = self.product_slots(j);
            let (a, b) = self.factors[j].clone();
            let z = opened[j];
            let opens = a * e + Hid::slot(s_alpha) + Hid::from(z);
            let ties = b * z + self.product_wire(j) * e + Hid::padded(cross[j], s_t);
            #[cfg(test)]
            if self.skip_product_check {
                let _ = self.zero(opens);
                continue;
            }
            let ok = self.zero(opens) & self.zero(ties);
            self.bad |= !ok;
        }
    }

    /// Prover: finish after replaying the verifier. Sends the products' messages on `t`; returns
    /// `(products, cross, opened)` and the block's linear queries, or `None` when the run did not
    /// have the declared shape.
    #[allow(clippy::type_complexity)]
    pub fn seal_prover(mut self, t: &mut BinTranscript) -> Option<((Vec<E>, Vec<E>, Vec<E>), Vec<SparseQuery<E>>)> {
        if self.bad || self.sent != self.shape.sends || self.factors.len() != self.shape.products {
            return None;
        }
        let Side::Prover { pads } = self.side else { return None };
        let n = self.factors.len();
        let (mut cross, mut opened) = (Vec::with_capacity(n), Vec::with_capacity(n));
        if n > 0 {
            for j in 0..n {
                let [_, s_alpha, s_t] = self.product_slots(j);
                cross.push(pads[s_alpha - self.base] * self.value(&self.factors[j].1) + pads[s_t - self.base]);
            }
            t.absorb_ext(LABEL_PRODUCTS, &self.products);
            t.absorb_ext(LABEL_PRODUCTS, &cross);
            let e = t.challenge_field::<E>();
            for j in 0..n {
                let s_alpha = self.product_slots(j)[1];
                opened.push(e * self.value(&self.factors[j].0) + pads[s_alpha - self.base]);
            }
            t.absorb_ext(LABEL_OPENED, &opened);
            self.check_products(&cross, &opened, e);
        }
        Some(((core::mem::take(&mut self.products), cross, opened), self.queries))
    }

    /// Verifier: finish after the coprocessor's verifier: the product check
    /// (`Dsig.Verifier.SealC.check`) on the proof's products, cross terms and opened values. The
    /// block's linear queries, or `None` when the proof does not have the declared shape or a
    /// public check failed.
    pub fn seal_verifier(self, cross: &[E], opened: &[E], t: &mut BinTranscript) -> Option<Vec<SparseQuery<E>>> {
        self.seal_verifier_by(crate::flat_lean::Receivers::Rust, cross, opened, t)
    }

    /// [`Self::seal_verifier`] by `receivers`: here, or compiled from Lean ([`crate::seal_lean`]).
    pub(crate) fn seal_verifier_by(
        mut self,
        receivers: crate::flat_lean::Receivers,
        cross: &[E],
        opened: &[E],
        t: &mut BinTranscript,
    ) -> Option<Vec<SparseQuery<E>>> {
        let n = self.shape.products;
        if self.bad || self.sent != self.shape.sends || self.factors.len() != n || cross.len() != n || opened.len() != n {
            return None;
        }
        let Side::Verifier { products } = self.side else { return None };
        if products.len() != n {
            return None;
        }
        let held = match receivers {
            crate::flat_lean::Receivers::Lean => {
                let words = [self.base as u64, self.shape.sends as u64, n as u64];
                let sent: Vec<E> = products.iter().chain(cross).chain(opened).copied().collect();
                crate::seal_lean::check(&mut self, t, &words, &sent)
            }
            crate::flat_lean::Receivers::Rust => {
                if n > 0 {
                    t.absorb_ext(LABEL_PRODUCTS, products);
                    t.absorb_ext(LABEL_PRODUCTS, cross);
                    let e = t.challenge_field::<E>();
                    t.absorb_ext(LABEL_OPENED, opened);
                    self.check_products(cross, opened, e);
                }
                true
            }
        };
        (held && !self.bad).then_some(self.queries)
    }

    /// Factor `i` (`0` or `1`) of product `j`, in the order the run multiplied.
    pub(crate) fn factor(&self, j: usize, i: u64) -> Option<Hid<E>> {
        let (a, b) = self.factors.get(j)?;
        match i {
            0 => Some(a.clone()),
            1 => Some(b.clone()),
            _ => None,
        }
    }
}

impl<E: crate::intmul::MulField> Algebra<E> for Recorder<'_, E> {
    type V = Hid<E>;

    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[E]) -> Vec<Hid<E>> {
        t.absorb_ext(label, sent);
        let at = self.sent;
        self.sent += sent.len();
        if self.sent > self.shape.sends {
            self.bad = true;
        }
        sent.iter().enumerate().map(|(i, &v)| Hid::padded(v, self.base + at + i)).collect()
    }

    fn mul(&mut self, a: Hid<E>, b: Hid<E>) -> Hid<E> {
        if a.is_public() {
            return b * a.c;
        }
        if b.is_public() {
            return a * b.c;
        }
        let j = self.factors.len();
        if j >= self.shape.products {
            self.bad = true;
            return Hid::from(E::ZERO);
        }
        let padded = match self.side {
            Side::Prover { pads } => {
                let w = self.value(&a) * self.value(&b);
                #[cfg(test)]
                let w = self.forge_product.unwrap_or(w);
                w + pads[self.product_slots(j)[0] - self.base]
            }
            Side::Verifier { products } => match products.get(j) {
                Some(&w) => w,
                None => {
                    self.bad = true;
                    E::ZERO
                }
            },
        };
        self.products.push(padded);
        self.factors.push((a, b));
        self.product_wire(j)
    }

    fn reduce_round(&mut self, claim: Hid<E>, msg: &[Hid<E>], degree: usize, r: E) -> Option<Hid<E>> {
        claim.reduce_round(msg, degree, r)
    }

    fn zero(&mut self, x: Hid<E>) -> bool {
        #[cfg(test)]
        {
            self.checks += 1;
            if DROP_CHECK.get() == Some(self.checks - 1) {
                return true;
            }
        }
        if x.is_public() {
            let ok = x.c == E::ZERO;
            self.bad |= !ok;
            return ok;
        }
        self.queries.push(SparseQuery { terms: x.terms, value: x.c });
        true
    }
}

/// `L_j(r)` for the nodes `domain_node(0..=degree)`: the weights of `interpolate_at`.
pub fn lagrange_at<E: ChallengeField>(degree: usize, r: E) -> Vec<E> {
    let xs: Vec<E> = (0..=degree as u64).map(E::domain_node).collect();
    (0..=degree)
        .map(|j| {
            let (mut num, mut den) = (E::ONE, E::ONE);
            for (i, &x) in xs.iter().enumerate() {
                if i != j {
                    num *= r + x;
                    den *= xs[j] + x;
                }
            }
            num * den.inverse()
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::GF2_64;
    use dsig_field::poly::interpolate_at;

    fn ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn weighted_claims_match_every_slot_of_the_pairwise_sum() {
        let mut rng = XofRng::from_seed([0x54; 32]);
        let disjoint: Vec<_> = (0..257).rev().map(|i| Hid::padded(ext(&mut rng), i * 17)).collect();
        let repeated: Vec<_> = (0..257)
            .map(|i| Hid::padded(ext(&mut rng), i % 13) + Hid::slot(19) * ext(&mut rng))
            .collect();
        let cancel = vec![repeated[0].clone(), repeated[1].clone(), repeated[0].clone(), repeated[1].clone()];
        for values in [vec![], vec![Hid::from(ext(&mut rng))], disjoint, repeated, cancel] {
            for gamma in [BinExt::ZERO, BinExt::ONE, ext(&mut rng)] {
                let weights = core::iter::successors(Some(BinExt::ONE), |p| Some(*p * gamma));
                let expected = values.iter().zip(weights.clone()).fold(Hid::from(BinExt::ZERO), |s, (v, w)| s + v.clone() * w);
                assert_eq!(Hid::weighted_sum(values.iter(), weights), expected);
            }
        }
    }

    #[test]
    fn hidden_sums_and_multiples_evaluate_to_the_clear_ones() {
        let mut rng = XofRng::from_seed([1; 32]);
        let bank: Vec<BinExt> = (0..6).map(|_| ext(&mut rng)).collect();
        let at = |s: usize| bank[s];
        let (x, y) = (Hid::padded(ext(&mut rng), 4), Hid::padded(ext(&mut rng), 1) + Hid::slot(4) * ext(&mut rng));
        let k = ext(&mut rng);
        assert_eq!((x.clone() + y.clone()).eval(at), x.eval(at) + y.eval(at));
        assert_eq!((x.clone() * k).eval(at), x.eval(at) * k);
        assert!((x.clone() + x.clone()).is_public(), "a value cancels itself");
        assert_eq!((x.clone() + x).c, BinExt::ZERO);
        assert!(y.terms.windows(2).all(|w| w[0].0 < w[1].0), "slots ascending");
    }

    /// The hidden round reduction is the transparent one on the values the pads hide, for every
    /// degree the coprocessors use.
    #[test]
    fn the_hidden_round_reduction_is_the_transparent_one() {
        let mut rng = XofRng::from_seed([2; 32]);
        for degree in 1..=9usize {
            let r = ext(&mut rng);
            let w = lagrange_at(degree, r);
            let evals: Vec<BinExt> = (0..=degree).map(|_| ext(&mut rng)).collect();
            assert_eq!(w.iter().zip(&evals).fold(BinExt::ZERO, |a, (&x, &y)| a + x * y), interpolate_at(&evals, r));

            let pads: Vec<BinExt> = (0..degree + 1).map(|_| ext(&mut rng)).collect();
            let claim = ext(&mut rng);
            let msg: Vec<BinExt> = (0..degree).map(|_| ext(&mut rng)).collect();
            let shape = HiddenShape { sends: degree + 1, products: 0 };
            let mut rec = Recorder::prover(10, shape, &pads);
            let mut t = BinTranscript::new(b"t");
            let sent: Vec<BinExt> = msg.iter().zip(&pads).map(|(&m, &p)| m + p).collect();
            let hid = rec.recv(&mut t, b"m", &sent);
            let hclaim = Hid::padded(claim + pads[degree], 10 + degree);
            let got = rec.reduce_round(hclaim, &hid, degree, r).unwrap();
            let want = dsig_field::sumcheck::reduce_round(claim, &msg, degree, r).unwrap();
            assert_eq!(got.eval(|s| pads[s - 10]), want, "degree {degree}");
        }
    }

    /// The quadratic rounds ([`verify_quad_rounds`]) in both modes against the round's meaning:
    /// `g = c0 + c1 X + c2 X^2` with `g(0) + g(1)` the claim, reduced to `g(r)`. The hidden replay
    /// of the padded rounds evaluates, under the pads, to that reduction of the clear rounds
    /// (Lean `Hid.eval_quadNext`, `quadNext_eq`).
    #[test]
    fn the_hidden_quadratic_rounds_are_the_transparent_ones() {
        let mut rng = XofRng::from_seed([9; 32]);
        let vars = 5;
        let shape = HiddenShape { sends: 2 * vars + 1, products: 0 };
        let pads: Vec<BinExt> = (0..shape.slots()).map(|_| ext(&mut rng)).collect();
        let claim = ext(&mut rng);
        let rounds: Vec<[BinExt; 2]> = (0..vars).map(|_| [ext(&mut rng), ext(&mut rng)]).collect();
        let by_meaning = |point: &[BinExt]| {
            rounds.iter().zip(point).fold(claim, |claim, (&[c0, c2], &r)| {
                let g = |x: BinExt| c0 + (claim + c2) * x + c2 * x * x;
                assert_eq!(g(BinExt::ZERO) + g(BinExt::ONE), claim);
                g(r)
            })
        };

        let (point, got) = verify_quad_rounds(&mut Plain, &mut BinTranscript::new(b"q"), b"r", claim, &rounds, vars).unwrap();
        assert_eq!(got, by_meaning(&point));
        assert!(verify_quad_rounds(&mut Plain, &mut BinTranscript::new(b"q"), b"r", claim, &rounds, vars + 1).is_none());

        let sent: Vec<[BinExt; 2]> = rounds.iter().enumerate().map(|(k, m)| [m[0] + pads[2 * k], m[1] + pads[2 * k + 1]]).collect();
        let mut rec = Recorder::prover(0, shape, &pads);
        let hidden_claim = Hid::padded(claim + pads[2 * vars], 2 * vars);
        let (hidden_point, got) = verify_quad_rounds(&mut rec, &mut BinTranscript::new(b"q"), b"r", hidden_claim, &sent, vars).unwrap();
        assert_ne!(hidden_point, point, "the coins are drawn from the padded rounds");
        assert_eq!(got.eval(|s| pads[s]), by_meaning(&hidden_point));
    }

    /// A toy relation with one product: the prover sends `x`, `y`, `z` and the verifier checks
    /// `x y = z`. Run on a prover's recorder and a verifier's recorder; returns whether every
    /// query the verifier collected holds of the committed pads.
    fn product_run(x: BinExt, y: BinExt, z: BinExt, forge: Option<BinExt>, skip: bool, seed: u8) -> bool {
        let mut rng = XofRng::from_seed([seed; 32]);
        let shape = HiddenShape { sends: 3, products: 1 };
        let pads: Vec<BinExt> = (0..shape.slots()).map(|_| ext(&mut rng)).collect();
        let base = 7;
        let relation = |a: &mut Recorder<'_>, t: &mut BinTranscript, sent: &[BinExt]| {
            let v = a.recv(t, b"xyz", sent);
            let w = a.mul(v[0].clone(), v[1].clone());
            a.zero(w + v[2].clone())
        };
        let mut tp = BinTranscript::new(b"toy");
        let sent = Tx::padded(&mut tp, &pads[..3]).send(b"xyz", &[x, y, z]);
        let mut shadow = BinTranscript::new(b"toy");
        let mut rec = Recorder::prover(base, shape, &pads);
        rec.forge_product = forge;
        rec.skip_product_check = skip;
        assert!(relation(&mut rec, &mut shadow, &sent));
        let ((products, cross, opened), prover_queries) = rec.seal_prover(&mut tp).unwrap();

        let holds = |queries: &[SparseQuery]| queries.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads[s - base]) == q.value);
        if skip {
            return holds(&prover_queries);
        }
        let mut tv = BinTranscript::new(b"toy");
        let mut rec = Recorder::verifier(base, shape, &products);
        assert!(relation(&mut rec, &mut tv, &sent));
        let queries = rec.seal_verifier(&cross, &opened, &mut tv).unwrap();
        assert_eq!(queries, prover_queries);
        assert_eq!(tp.challenge_ext(), tv.challenge_ext(), "the transcripts agree");
        holds(&queries)
    }

    /// A true product passes. A false one is refused whether the prover sends the true product
    /// (the relation's own check fails) or forges it to `z` (the verifier's compiled product check
    /// fails). The prover's queries with the product check's second fact left out hold of the
    /// forged product: that fact is what binds a product.
    #[test]
    fn a_false_product_fails_the_product_check_and_passes_without_it() {
        let mut rng = XofRng::from_seed([3; 32]);
        let (x, y) = (ext(&mut rng), ext(&mut rng));
        assert!(product_run(x, y, x * y, None, false, 4));
        let lie = x * y + BinExt::ONE;
        assert!(!product_run(x, y, lie, None, false, 5), "the relation's check");
        assert!(!product_run(x, y, lie, Some(lie), false, 6), "the product check");
        assert!(product_run(x, y, lie, Some(lie), true, 6), "accepted with the product check off");
        assert!(product_run(x, y, x * y, None, true, 7));
    }

    /// The opened `z = e a + alpha` and the padded `w'`, `t'` take every value as the pads vary:
    /// for a target view of another pair of factors, the pads that explain it satisfy every query.
    #[test]
    fn the_products_view_is_explained_by_pads_for_any_factors() {
        let mut rng = XofRng::from_seed([8; 32]);
        let shape = HiddenShape { sends: 2, products: 1 };
        let (base, label) = (0usize, b"xy");
        let run = |x: BinExt, y: BinExt, pads: &[BinExt]| {
            let mut tp = BinTranscript::new(b"toy");
            let sent = Tx::padded(&mut tp, &pads[..2]).send(label, &[x, y]);
            let mut shadow = BinTranscript::new(b"toy");
            let mut rec = Recorder::prover(base, shape, pads);
            let v = rec.recv(&mut shadow, label, &sent);
            let _ = rec.mul(v[0].clone(), v[1].clone());
            let (msgs, queries) = rec.seal_prover(&mut tp).unwrap();
            (sent, msgs, queries, tp.challenge_ext())
        };
        let pads: Vec<BinExt> = (0..shape.slots()).map(|_| ext(&mut rng)).collect();
        let (x, y, x2, y2) = (ext(&mut rng), ext(&mut rng), ext(&mut rng), ext(&mut rng));
        let view = run(x, y, &pads);
        // The verifier's `e` is fixed by the view up to the opened values; recover it from a replay.
        let e = {
            let mut t = BinTranscript::new(b"toy");
            t.absorb_ext(label, &view.0);
            t.absorb_ext(LABEL_PRODUCTS, &view.1.0);
            t.absorb_ext(LABEL_PRODUCTS, &view.1.1);
            t.challenge_ext()
        };
        // Pads for `(x2, y2)` with the same view: message pads shifted by the messages' difference,
        // `alpha' = alpha + e (x + x2)`, and the product's two pads shifted to keep `w'` and `t'`.
        let alpha2 = pads[3] + e * (x + x2);
        let mut pads2 = vec![pads[0] + x + x2, pads[1] + y + y2, BinExt::ZERO, alpha2, BinExt::ZERO];
        pads2[2] = view.1.0[0] + x2 * y2;
        pads2[4] = view.1.1[0] + alpha2 * y2;
        assert_eq!(run(x2, y2, &pads2), view);
        assert!(view.2.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads2[s]) == q.value));
    }

    #[test]
    fn approved_hiding_payload_seal_and_shape_checks() {
        // Compile-time assertions that every audited payload's HiddenProof satisfies HidingProof.
        crate::zk::assert_hiding::<HiddenProof<crate::word_ops::WordAndProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::word_ops::SimdWordAndProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::word_ops::RaggedSimdWordAndProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::adjacent_link::AdjacentLinkProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::aligned_link::AlignedLinkProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::keccak_in_place::KeccakInPlaceProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::pointer_link::PointerLinkProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::binext_mul::BinExtMulProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::binext_mul::SimdBinExtMulProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::wiring::WiringProof>>();
        crate::zk::assert_hiding::<HiddenProof<crate::intmul::IntMulProof>>();
        crate::zk::assert_hiding::<HiddenProof<dsig_twist::TwistProof>>();
        crate::zk::assert_hiding::<HiddenProof<dsig_twist::TwistContinuationProof>>();
        crate::zk::assert_hiding::<HiddenProof<FieldPayload>>();

        // Sealed external `FieldPayload`: exact send count and canonical wire.
        let fp1 = FieldPayload::new(vec![BinExt::ONE, BinExt::ZERO]);
        assert!(fp1.matches_hidden_shape(HiddenShape { sends: 2, products: 1 }));
        assert!(!fp1.matches_hidden_shape(HiddenShape { sends: 3, products: 1 }));
        let hp1 = HiddenProof {
            inner: fp1,
            products: vec![BinExt::ONE],
            cross: vec![BinExt::ZERO],
            opened: vec![BinExt::ONE],
        };
        let hp1_bytes = hp1.to_bytes();
        assert_eq!(hp1_bytes.len(), hp1.wire_len());
        assert_eq!(HiddenProof::<FieldPayload>::from_bytes(&hp1_bytes), Some(hp1));
        assert_eq!(HiddenProof::<FieldPayload>::from_bytes(&hp1_bytes[..hp1_bytes.len() - 1]), None);

        // Valid WordAndProof matches its declared HiddenShape; malformed outer round width or
        // mismatched product/send counts are rejected.
        let valid = crate::word_ops::WordAndProof {
            outer: vec![vec![BinExt::ZERO; 3]; 2],
            finals: [BinExt::ZERO; 3],
            inner: vec![[BinExt::ZERO; 2]; 3],
            seg_val: BinExt::ZERO,
        };
        let shape = HiddenShape { sends: 2 * 3 + 3 + 3 * 2 + 1, products: 1 };
        assert!(valid.matches_hidden_shape(shape));
        assert!(!valid.matches_hidden_shape(HiddenShape { sends: shape.sends + 1, products: 1 }));
        assert!(!valid.matches_hidden_shape(HiddenShape { sends: shape.sends, products: 2 }));

        // Smuggled uneven round split (same total element count 6, wrong per-round width 4+2) fails.
        let mut uneven = valid.clone();
        uneven.outer = vec![vec![BinExt::ZERO; 4], vec![BinExt::ZERO; 2]];
        assert_eq!(uneven.payload_field_count(), None);
        assert!(!uneven.matches_hidden_shape(shape));

        // Out-of-phase `Tx::bind_public_header` (after a send, or called twice) invalidates `used_exactly`.
        let pads = [BinExt::ONE; 2];
        let mut t = BinTranscript::new(b"phase");
        let mut tx = Tx::padded(&mut t, &pads);
        tx.bind_public_header(|h| h.absorb_word(b"hdr", 1));
        let _ = tx.send(b"m", &[BinExt::ZERO]);
        assert!(tx.used_exactly(1));
        tx.bind_public_header(|h| h.absorb_word(b"late", 2));
        assert!(!tx.used_exactly(1), "late bind_public_header must invalidate the hiding channel");

        let mut t2 = BinTranscript::new(b"phase2");
        let mut tx2 = Tx::padded(&mut t2, &pads);
        tx2.bind_public_header(|h| h.absorb_word(b"hdr", 1));
        tx2.bind_public_header(|h| h.absorb_word(b"hdr2", 2));
        let _ = tx2.send(b"m", &[BinExt::ZERO]);
        assert!(!tx2.used_exactly(1), "double bind_public_header must invalidate the hiding channel");

        // Short-pad exhaustion must fail closed by emitting/absorbing public zeros, never clear `vals`.
        let run_short = |secret_a: BinExt, secret_b: BinExt| -> (Vec<BinExt>, Vec<BinExt>, BinExt) {
            let one_pad = [BinExt([dsig_binfield::GF2_64(0x1357_9BDF_2468_ACE0); 5])];
            let mut tr = BinTranscript::new(b"short-pad-zero-absorb");
            let mut tx = Tx::padded(&mut tr, &one_pad);
            let s1 = tx.send(b"round0", &[BinExt::ONE]);
            // Pad bank is now exhausted (`next == 1 == one_pad.len()`); sending `secret_a` and
            // `secret_b` must return zeros and leave the transcript challenge 100% independent of secrets.
            let s2 = tx.send(b"round1", &[secret_a, secret_b]);
            let s3 = tx.send(b"round2", &[secret_b]);
            assert!(!tx.used_exactly(1));
            assert!(!tx.used_exactly(4));
            let _ = s1;
            (s2, s3, tr.challenge_ext())
        };
        let sec_x = BinExt([dsig_binfield::GF2_64(0xDEAD_BEEF_CAFE_BABE); 5]);
        let sec_y = BinExt([dsig_binfield::GF2_64(0x0123_4567_89AB_CDEF); 5]);
        let (out2_a, out3_a, chal_a) = run_short(sec_x, sec_y);
        let (out2_b, out3_b, chal_b) = run_short(BinExt::ONE, BinExt([dsig_binfield::GF2_64(u64::MAX); 5]));
        assert_eq!(out2_a, vec![BinExt::ZERO; 2]);
        assert_eq!(out3_a, vec![BinExt::ZERO; 1]);
        assert_eq!(out2_a, out2_b);
        assert_eq!(out3_a, out3_b);
        assert_eq!(chal_a, chal_b, "short-pad transcript state must be 100% independent of clear vals");
    }
}
