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
//! clear messages maps one view onto the other (Lean `padded_view_simulator`; Rust
//! `the_pads_of_one_witness_explain_the_view_of_another`). The queries' values are functions of
//! that view. The rest is the opening's own zero knowledge for linear queries.

use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::Field;
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::slab::{Bits, Claim};

pub(crate) const LABEL_PRODUCTS: &[u8] = b"dsig-spine/hidden/products";
const LABEL_OPENED: &[u8] = b"dsig-spine/hidden/opened";

/// A value of the verifier's algebra: sums and multiples by public scalars.
pub trait Val: Clone + From<BinExt> + core::ops::Add<Output = Self> + core::ops::Mul<BinExt, Output = Self> {}

impl Val for BinExt {}

/// The verifier's side of a mode.
pub trait Algebra {
    type V: Val;
    /// Values the prover sent, as the proof carries them, in the order it sent them: absorbed
    /// under `label` and lifted.
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[BinExt]) -> Vec<Self::V>;
    /// The product of two values.
    fn mul(&mut self, a: Self::V, b: Self::V) -> Self::V;
    /// One sum-check round: the next claim from the running `claim`, the round's message and its
    /// challenge (`dsig_field::sumcheck::reduce_round`).
    fn reduce_round(&mut self, claim: Self::V, msg: &[Self::V], degree: usize, r: BinExt) -> Option<Self::V>;
    /// State that `x` is zero. `false` when it is known not to be.
    #[must_use = "a check that is known to fail must refuse the proof"]
    fn zero(&mut self, x: Self::V) -> bool;
}

/// The transparent mode: values are field elements and a check is an equality.
pub struct Plain;

impl Algebra for Plain {
    type V = BinExt;

    #[inline]
    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[BinExt]) -> Vec<BinExt> {
        t.absorb_ext(label, sent);
        sent.to_vec()
    }

    #[inline]
    fn mul(&mut self, a: BinExt, b: BinExt) -> BinExt {
        a * b
    }

    #[inline]
    fn reduce_round(&mut self, claim: BinExt, msg: &[BinExt], degree: usize, r: BinExt) -> Option<BinExt> {
        dsig_field::sumcheck::reduce_round(claim, msg, degree, r)
    }

    #[inline]
    fn zero(&mut self, x: BinExt) -> bool {
        x == BinExt::ZERO
    }
}

/// Replay `vars` sum-check rounds of `degree` against `claim` in the mode of `a`; the point and
/// the reduced claim. In the transparent mode this is `dsig_field::sumcheck::verify_rounds`.
pub fn verify_rounds<A: Algebra>(
    a: &mut A,
    t: &mut BinTranscript,
    label: &[u8],
    mut claim: A::V,
    msgs: &[Vec<BinExt>],
    vars: usize,
    degree: usize,
) -> Option<(Vec<BinExt>, A::V)> {
    if msgs.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for msg in msgs {
        if msg.len() != degree || degree == 0 {
            return None;
        }
        let m = a.recv(t, label, msg);
        let r = t.challenge_ext();
        claim = a.reduce_round(claim, &m, degree, r)?;
        point.push(r);
    }
    Some((point, claim))
}

/// A hidden value: `c + sum_i coeff_i bank[slot_i]`, slots ascending, no zero coefficient.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hid {
    pub c: BinExt,
    pub terms: Vec<(usize, BinExt)>,
}

impl Hid {
    /// The value of bank slot `slot`.
    pub fn slot(slot: usize) -> Self {
        Self { c: BinExt::ZERO, terms: vec![(slot, BinExt::ONE)] }
    }

    /// `sent + bank[slot]`: what a padded message stands for.
    pub fn padded(sent: BinExt, slot: usize) -> Self {
        Self { c: sent, terms: vec![(slot, BinExt::ONE)] }
    }

    pub fn is_public(&self) -> bool {
        self.terms.is_empty()
    }

    /// The value under the bank `bank` (prover side and tests).
    pub fn eval(&self, bank: impl Fn(usize) -> BinExt) -> BinExt {
        self.terms.iter().fold(self.c, |acc, &(s, k)| acc + k * bank(s))
    }
}

impl From<BinExt> for Hid {
    fn from(c: BinExt) -> Self {
        Self { c, terms: Vec::new() }
    }
}

impl core::ops::Add for Hid {
    type Output = Hid;

    fn add(self, rhs: Hid) -> Hid {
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
            if next.1 != BinExt::ZERO {
                terms.push(next);
            }
        }
        Hid { c: self.c + rhs.c, terms }
    }
}

impl core::ops::Mul<BinExt> for Hid {
    type Output = Hid;

    fn mul(self, k: BinExt) -> Hid {
        if k == BinExt::ZERO {
            return Hid::from(BinExt::ZERO);
        }
        Hid { c: self.c * k, terms: self.terms.into_iter().map(|(s, x)| (s, x * k)).collect() }
    }
}

impl Val for Hid {}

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

    /// The shape to give [`crate::zk::ZkSlabProver::commit`] and the verifier for this
    /// coprocessor: one block of `slots` uniform bank slots.
    pub fn mask_shape(&self) -> Vec<Vec<usize>> {
        vec![vec![self.slots().max(1) - 1]]
    }
}

enum Pads<'a> {
    Plain,
    Committed(&'a [BinExt]),
    /// The padded values are given (`view`); the pads that explain them are collected.
    #[cfg(test)]
    Explained { view: &'a [BinExt], pads: Vec<BinExt> },
}

/// The prover's channel: where a coprocessor sends its field elements.
pub struct Tx<'a> {
    t: &'a mut BinTranscript,
    pads: Pads<'a>,
    next: usize,
    short: bool,
}

impl<'a> Tx<'a> {
    /// The transparent channel: values are absorbed as they are.
    pub fn plain(t: &'a mut BinTranscript) -> Self {
        Self { t, pads: Pads::Plain, next: 0, short: false }
    }

    /// The hiding channel: the `i`-th value sent is absorbed as `value + pads[i]`.
    pub fn padded(t: &'a mut BinTranscript, pads: &'a [BinExt]) -> Self {
        Self { t, pads: Pads::Committed(pads), next: 0, short: false }
    }

    /// A channel that sends `view[i]` as its `i`-th value whatever the prover computed, and
    /// collects the pad that explains it ([`Tx::explained_pads`]).
    #[cfg(test)]
    pub(crate) fn explaining(t: &'a mut BinTranscript, view: &'a [BinExt]) -> Self {
        Self { t, pads: Pads::Explained { view, pads: Vec::new() }, next: 0, short: false }
    }

    #[cfg(test)]
    pub(crate) fn explained_pads(self) -> Vec<BinExt> {
        match self.pads {
            Pads::Explained { pads, .. } => pads,
            _ => Vec::new(),
        }
    }

    /// The transcript, for challenges and public data.
    pub fn t(&mut self) -> &mut BinTranscript {
        self.t
    }

    fn pad(&mut self, vals: &[BinExt]) -> Vec<BinExt> {
        let at = self.next;
        let source = match &mut self.pads {
            Pads::Plain => return vals.to_vec(),
            Pads::Committed(pads) => pads.get(at..at + vals.len()),
            #[cfg(test)]
            Pads::Explained { view, pads } => {
                self.next += vals.len();
                let sent = &view[at..at + vals.len()];
                pads.extend(vals.iter().zip(sent).map(|(&v, &s)| v + s));
                return sent.to_vec();
            }
        };
        self.next += vals.len();
        match source {
            Some(p) => vals.iter().zip(p).map(|(&v, &p)| v + p).collect(),
            None => {
                self.short = true;
                vals.to_vec()
            }
        }
    }

    /// Send `vals`: absorbed under `label` as sent. Returns what the proof carries.
    pub fn send(&mut self, label: &[u8], vals: &[BinExt]) -> Vec<BinExt> {
        let sent = self.pad(vals);
        self.t.absorb_ext(label, &sent);
        sent
    }

    /// A `send` for `dsig_field::sumcheck::prove_multivariate_with`: each round message is sent
    /// under `label` and kept in `msgs`, and the round's challenge is returned.
    pub fn rounds<'b>(&'b mut self, label: &'b [u8], msgs: &'b mut Vec<Vec<BinExt>>) -> impl FnMut(&[BinExt]) -> BinExt + 'b {
        move |msg| {
            let sent = self.send(label, msg);
            msgs.push(sent);
            self.t.challenge_ext()
        }
    }

    /// Whether exactly `sends` pads were used (always true of the transparent channel).
    pub fn used_exactly(&self, sends: usize) -> bool {
        matches!(self.pads, Pads::Plain) || (!self.short && self.next == sends)
    }
}

/// A coprocessor with one implementation for both modes.
pub trait Coprocessor {
    type Proof;
    type Error;
    /// The slots a hiding run uses.
    fn hidden_shape(&self, layout: &Layout) -> HiddenShape;
    /// Prove, sending every field element through `tx`. The claims carry their true values.
    fn prove_in(&self, table: &Bits<'_>, rng: &mut XofRng, tx: &mut Tx<'_>) -> Result<(Self::Proof, Vec<Claim>), Self::Error>;
    /// Verify in the mode of `a`. The claims' values are the mode's.
    #[allow(clippy::type_complexity)]
    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &Self::Proof,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, Self::Error>;
}

/// What a hiding run adds to a coprocessor's proof: per product of hidden values, the padded
/// product `w'`, the padded cross term `t'` and the opened `z`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HiddenProof<P> {
    pub inner: P,
    pub products: Vec<BinExt>,
    pub cross: Vec<BinExt>,
    pub opened: Vec<BinExt>,
}

#[cfg(test)]
thread_local! {
    /// The index of a check ([`Algebra::zero`]) that every [`Recorder`] made on this thread skips.
    pub(crate) static DROP_CHECK: core::cell::Cell<Option<usize>> = const { core::cell::Cell::new(None) };
}

enum Side<'a> {
    /// The prover, replaying its own proof: `pads` are this block's slot values.
    Prover { pads: &'a [BinExt] },
    /// The verifier: `products` are the proof's `w'`.
    Verifier { products: &'a [BinExt] },
}

/// The hiding mode's algebra. Both parties run the coprocessor's verifier on one: the verifier to
/// collect the linear queries, the prover (which knows the pads) to produce the products'
/// messages as well.
pub struct Recorder<'a> {
    base: usize,
    shape: HiddenShape,
    side: Side<'a>,
    sent: usize,
    factors: Vec<(Hid, Hid)>,
    products: Vec<BinExt>,
    queries: Vec<SparseQuery>,
    bad: bool,
    #[cfg(test)]
    pub(crate) forge_product: Option<BinExt>,
    #[cfg(test)]
    pub(crate) skip_product_check: bool,
    #[cfg(test)]
    checks: usize,
}

impl<'a> Recorder<'a> {
    fn new(base: usize, shape: HiddenShape, side: Side<'a>) -> Self {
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
    #[cfg(test)]
    pub(crate) fn factor_values(&self) -> Vec<(BinExt, BinExt)> {
        self.factors.iter().map(|(a, b)| (self.value(a), self.value(b))).collect()
    }

    /// The prover's recorder for a block of `shape.slots()` slots at bank slot `base` with the
    /// values `pads`.
    pub fn prover(base: usize, shape: HiddenShape, pads: &'a [BinExt]) -> Self {
        assert!(pads.len() >= shape.slots(), "one pad per slot");
        Self::new(base, shape, Side::Prover { pads })
    }

    /// The verifier's recorder, reading the padded products `products` of the proof.
    pub fn verifier(base: usize, shape: HiddenShape, products: &'a [BinExt]) -> Self {
        Self::new(base, shape, Side::Verifier { products })
    }

    fn value(&self, x: &Hid) -> BinExt {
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

    fn product_wire(&self, j: usize) -> Hid {
        Hid::padded(self.products[j], self.product_slots(j)[0])
    }

    /// The product check's two linear queries per product, with `e` drawn after `w'` and `t'`.
    fn check_products(&mut self, cross: &[BinExt], opened: &[BinExt], e: BinExt) {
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
    pub fn seal_prover(mut self, t: &mut BinTranscript) -> Option<((Vec<BinExt>, Vec<BinExt>, Vec<BinExt>), Vec<SparseQuery>)> {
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
            let e = t.challenge_ext();
            for j in 0..n {
                let s_alpha = self.product_slots(j)[1];
                opened.push(e * self.value(&self.factors[j].0) + pads[s_alpha - self.base]);
            }
            t.absorb_ext(LABEL_OPENED, &opened);
            self.check_products(&cross, &opened, e);
        }
        Some(((core::mem::take(&mut self.products), cross, opened), self.queries))
    }

    /// Verifier: finish after the coprocessor's verifier. The block's linear queries, or `None`
    /// when the proof does not have the declared shape or a public check failed.
    pub fn seal_verifier(mut self, cross: &[BinExt], opened: &[BinExt], t: &mut BinTranscript) -> Option<Vec<SparseQuery>> {
        let n = self.shape.products;
        if self.bad || self.sent != self.shape.sends || self.factors.len() != n || cross.len() != n || opened.len() != n {
            return None;
        }
        let Side::Verifier { products } = self.side else { return None };
        if products.len() != n {
            return None;
        }
        if n > 0 {
            t.absorb_ext(LABEL_PRODUCTS, products);
            t.absorb_ext(LABEL_PRODUCTS, cross);
            let e = t.challenge_ext();
            t.absorb_ext(LABEL_OPENED, opened);
            self.check_products(cross, opened, e);
        }
        (!self.bad).then_some(self.queries)
    }
}

impl Algebra for Recorder<'_> {
    type V = Hid;

    fn recv(&mut self, t: &mut BinTranscript, label: &[u8], sent: &[BinExt]) -> Vec<Hid> {
        t.absorb_ext(label, sent);
        let at = self.sent;
        self.sent += sent.len();
        if self.sent > self.shape.sends {
            self.bad = true;
        }
        sent.iter().enumerate().map(|(i, &v)| Hid::padded(v, self.base + at + i)).collect()
    }

    fn mul(&mut self, a: Hid, b: Hid) -> Hid {
        if a.is_public() {
            return b * a.c;
        }
        if b.is_public() {
            return a * b.c;
        }
        let j = self.factors.len();
        if j >= self.shape.products {
            self.bad = true;
            return Hid::from(BinExt::ZERO);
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
                    BinExt::ZERO
                }
            },
        };
        self.products.push(padded);
        self.factors.push((a, b));
        self.product_wire(j)
    }

    fn reduce_round(&mut self, claim: Hid, msg: &[Hid], degree: usize, r: BinExt) -> Option<Hid> {
        if msg.len() != degree || degree == 0 {
            return None;
        }
        // `p(1) = claim - p(0)`, then `p(r) = sum_j L_j(r) p(node_j)`.
        let w = lagrange_at(degree, r);
        let mut acc = msg[0].clone() * w[0] + (claim + msg[0].clone()) * w[1];
        for (m, &wj) in msg[1..].iter().zip(&w[2..]) {
            acc = acc + m.clone() * wj;
        }
        Some(acc)
    }

    fn zero(&mut self, x: Hid) -> bool {
        #[cfg(test)]
        {
            self.checks += 1;
            if DROP_CHECK.get() == Some(self.checks - 1) {
                return true;
            }
        }
        if x.is_public() {
            let ok = x.c == BinExt::ZERO;
            self.bad |= !ok;
            return ok;
        }
        self.queries.push(SparseQuery { terms: x.terms, value: x.c });
        true
    }
}

/// `L_j(r)` for the nodes `domain_node(0..=degree)`: the weights of `interpolate_at`.
pub fn lagrange_at(degree: usize, r: BinExt) -> Vec<BinExt> {
    let xs: Vec<BinExt> = (0..=degree as u64).map(BinExt::domain_node).collect();
    (0..=degree)
        .map(|j| {
            let (mut num, mut den) = (BinExt::ONE, BinExt::ONE);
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

        let mut tv = BinTranscript::new(b"toy");
        let mut rec = Recorder::verifier(base, shape, &products);
        rec.skip_product_check = skip;
        assert!(relation(&mut rec, &mut tv, &sent));
        let queries = rec.seal_verifier(&cross, &opened, &mut tv).unwrap();
        assert_eq!(queries, prover_queries);
        assert_eq!(tp.challenge_ext(), tv.challenge_ext(), "the transcripts agree");
        queries.iter().all(|q| q.terms.iter().fold(BinExt::ZERO, |a, &(s, k)| a + k * pads[s - base]) == q.value)
    }

    /// A true product passes. A false one is refused whether the prover sends the true product
    /// (the relation's own check fails) or forges it to `z` (the product check fails). With the
    /// product check off the forged product is accepted: that check is what binds a product.
    #[test]
    fn a_forged_product_is_refused_by_the_product_check_and_passes_without_it() {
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
}
