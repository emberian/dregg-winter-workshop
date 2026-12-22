//! The ends of the flat verifier: the claim batch (`Dsig.Verifier.ClaimBatchC.receive`) and the
//! bank fold (`SealC.fold`) on unboxed field elements. The sequence itself is
//! `crate::flat_lean`'s, and the hiding product check (`SealC.check`)
//! [`crate::hidden::Recorder::seal_verifier`]'s.
//!
//! The messages, draws and checks are the Lean definitions', in their order. A piece's selector
//! `eq(rho, sel)` does not depend on the claim and is computed once for all of them, and the bank
//! fold adds its queries by slot where the compiled one merges their sorted terms one query at a
//! time.
use dsig_binfield::zk_masks::SparseQuery;
use dsig_binfield::{BinTranscript, ChallengeField};

use super::{eq_at, eq_below, eq_points, quad_next};
use crate::claim_batch_lean::{LABELS, Received};
use crate::hidden::Algebra;
use crate::intmul::MulField;
use crate::intmul_lean::Arena;

/// A claim view's words (`ClaimBatchC`'s module doc, "The words"), accepted by `wordsOk`.
struct View<'a> {
    words: &'a [u64],
    tiled: bool,
    /// The variables of a claim and of the committed table.
    n: usize,
    nc: usize,
    segments: u64,
    pieces: u64,
}

impl<'a> View<'a> {
    fn new(words: &'a [u64]) -> Option<Self> {
        let rd = |i: u64| words.get(i as usize).copied().unwrap_or(0);
        let [tiled, n, nc, segments, pieces, axes] = [0, 1, 2, 3, 4, 5].map(rd);
        let sizes = (6..=63).contains(&n) && (6..=63).contains(&nc) && (tiled != 0 || n == nc);
        if !sizes || [segments, pieces, axes].into_iter().any(|x| x >= 1 << 24) {
            return None;
        }
        let v = Self { words, tiled: tiled != 0, n: n as usize, nc: nc as usize, segments, pieces };
        let axis_ok = |a: u64| {
            let [vars, cover, free, _] = v.axis(a);
            vars <= 63 && (cover == 1 || (cover == 0 && free <= vars))
        };
        let piece_ok = |vars: u64, q: u64| {
            let [_, first, count] = v.piece(q);
            if first > axes || count > axes - first {
                return false;
            }
            let (all, free) = (first..first + count).map(|a| v.axis(a)).fold((6, 6), |(all, free), [vars, cover, x, _]| {
                (all + vars, free + if cover == 0 { x } else { 0 })
            });
            all == vars && free <= nc
        };
        let segment_ok = |s: u64| {
            let [_, vars, first, count] = v.segment(s);
            (6..=n).contains(&vars)
                && first <= pieces
                && count <= pieces - first
                && (first..first + count).all(|q| piece_ok(vars, q))
        };
        ((0..axes).all(axis_ok) && (0..segments).all(segment_ok)).then_some(v)
    }

    fn read<const K: usize>(&self, at: u64) -> [u64; K] {
        core::array::from_fn(|i| self.words.get(at as usize + i).copied().unwrap_or(0))
    }

    /// Segment `s`: its offset, variables, first piece and number of pieces.
    fn segment(&self, s: u64) -> [u64; 4] {
        self.read(6 + 4 * s)
    }

    /// Piece `q`: its selector, first axis and number of axes.
    fn piece(&self, q: u64) -> [u64; 3] {
        self.read(6 + 4 * self.segments + 3 * q)
    }

    /// Axis `a`: its variables, its cover (`0` a block, `1` a copy), then `free, offset >> free`
    /// or `live, 0`.
    fn axis(&self, a: u64) -> [u64; 4] {
        self.read(6 + 4 * self.segments + 3 * self.pieces + 4 * a)
    }
}

/// `eq(point, k)`, zero for `k >= 2^point.len()`, ending at a zero product (`ClaimBatchC.eqAtC`): a
/// claim's coordinates past its segment are bits, most of them another segment's.
fn eq_bits<E: ChallengeField>(point: &[E], k: u64) -> E {
    if k >> point.len() != 0 {
        return E::ZERO;
    }
    let mut acc = E::ONE;
    for (u, &x) in point.iter().enumerate() {
        let f = if k >> u & 1 == 1 { x } else { E::ONE ^ x };
        if f == E::ZERO {
            return E::ZERO;
        }
        if f != E::ONE {
            acc *= f;
        }
    }
    acc
}

/// The claims' tiling weights at one committed point (`ClaimBatchC.claimWeight`).
struct Weights<'a, E> {
    view: &'a View<'a>,
    rho: &'a [E],
    /// By piece, `eq` of the coordinates of `rho` its axes leave at its selector, once read.
    selectors: Vec<Option<E>>,
}

impl<'a, E: ChallengeField> Weights<'a, E> {
    fn new(view: &'a View<'a>, rho: &'a [E]) -> Self {
        Self { view, rho, selectors: vec![None; if view.tiled { view.pieces as usize } else { 0 }] }
    }

    /// The weight of the claim at the logical point `z`.
    fn at(&mut self, z: &[E]) -> E {
        if !self.view.tiled {
            return eq_points(z, self.rho);
        }
        let mut acc = E::ZERO;
        for s in 0..self.view.segments {
            let [offset, vars, first, count] = self.view.segment(s);
            let f = eq_bits(&z[vars as usize..], offset >> vars);
            if f != E::ZERO {
                acc ^= f * (first..first + count).fold(E::ZERO, |v, q| v ^ self.piece(q, z));
            }
        }
        acc * eq_points(&z[..6], &self.rho[..6])
    }

    /// `ClaimBatchC.pieceTerm`: the product over piece `q`'s axes, and its selector.
    fn piece(&mut self, q: u64, z: &[E]) -> E {
        let [selector, first, count] = self.view.piece(q);
        let (mut z, mut rho) = (&z[6..], &self.rho[6..]);
        let mut acc = E::ONE;
        for [vars, cover, x, at] in (first..first + count).map(|a| self.view.axis(a)) {
            let (own, rest) = z.split_at(vars as usize);
            z = rest;
            if cover == 0 {
                let (free, fixed) = own.split_at(x as usize);
                let (here, rest) = rho.split_at(x as usize);
                rho = rest;
                acc *= eq_bits(fixed, at) * eq_points(free, here);
            } else {
                acc *= E::ONE ^ eq_below(own, x);
            }
            if acc == E::ZERO {
                return acc;
            }
        }
        acc * *self.selectors[q as usize].get_or_insert_with(|| eq_at(rho, selector))
    }
}

/// `ClaimBatchC.wordsOk` of a claim view's `words`.
pub(crate) fn words_ok(words: &[u64]) -> bool {
    View::new(words).is_some()
}

/// Each claim's tiling weight at the committed point `rho`, the claims' logical points `points`, on
/// the view of `words`; `None` for words `wordsOk` refuses or a point of another length.
pub(crate) fn tiling_weights<E: ChallengeField>(words: &[u64], rho: &[E], points: &[&[E]]) -> Option<Vec<E>> {
    let view = View::new(words)?;
    if rho.len() != view.nc || points.iter().any(|z| z.len() != view.n) {
        return None;
    }
    let mut weights = Weights::new(&view, rho);
    Some(points.iter().map(|z| weights.at(z)).collect())
}

/// `ClaimBatchC.receive`, with the arguments, the refusals and the result of the compiled one
/// ([`crate::claim_batch_lean::receive`]).
pub(crate) fn claim_batch<E: MulField, A: Algebra<E>>(
    alg: &mut A,
    tx: &mut BinTranscript,
    words: &[u64],
    points: &[&[E]],
    values: Vec<A::V>,
    deferred: Option<&[E]>,
    sent: &[E],
) -> Option<Received<A::V, E>> {
    use crate::hidden::Val;
    let view = View::new(words)?;
    let k = points.len();
    if k == 0 || k >= 1 << 24 || values.len() != k || points.iter().any(|z| z.len() != view.n) || deferred.is_some_and(|d| d.len() != k) {
        return None;
    }
    tx.absorb_word(crate::claim_batch::LABEL_HEAD, k as u64);
    let mut arena = Arena::new_native(alg, tx, LABELS, sent);
    values.iter().for_each(|v| arena.bind(1, v.public_part()));
    let gamma = arena.challenge();
    let mut pw = E::ONE;
    let mut batched = |v: A::V, x: A::V| {
        let y = v + x * pw;
        pw *= gamma;
        y
    };
    let initial = values.into_iter().fold(A::V::from(E::ZERO), &mut batched);
    let mut claim = initial.clone();
    let mut point = Vec::with_capacity(view.nc);
    for _ in 0..view.nc {
        let msg = arena.take(2, 2);
        let r = arena.challenge();
        claim = quad_next(claim, msg, r);
        point.push(r);
    }
    let value = arena.take_public(3, 1)[0];
    if arena.failed() || !arena.all_received() {
        return None;
    }
    let mut all = Weights::new(&view, &point);
    let weight = (0..k).rev().fold(E::ZERO, |v, i| v * gamma ^ deferred.map_or_else(|| all.at(points[i]), |d| d[i]));
    arena.check(claim + A::V::from(value * weight));
    (!arena.failed()).then_some(Received { point, value, weight, initial })
}

/// `SealC.fold` of the bank queries `queries`, in order, with the result of the compiled one
/// ([`crate::seal_lean::fold`]): `None` when their batch is a public value that is not zero, else its
/// one bank query, `None` inside when there was no query or the batch is a public zero.
pub(crate) fn fold<E: ChallengeField>(t: &mut BinTranscript, queries: &[SparseQuery<E>]) -> Option<Option<SparseQuery<E>>> {
    if queries.is_empty() {
        return Some(None);
    }
    let lambda = t.challenge_field::<E>();
    let mut pw = E::ONE;
    let mut value = E::ZERO;
    let mut terms: Vec<(usize, E)> = Vec::with_capacity(queries.iter().map(|q| q.terms.len()).sum());
    for q in queries {
        value ^= pw * q.value;
        terms.extend(q.terms.iter().map(|&(slot, x)| (slot, pw * x)));
        pw *= lambda;
    }
    terms.sort_by_key(|&(slot, _)| slot);
    terms.dedup_by(|x, into| {
        let same = x.0 == into.0;
        if same {
            into.1 ^= x.1;
        }
        same
    });
    terms.retain(|&(_, x)| x != E::ZERO);
    match terms.is_empty() {
        true => (value == E::ZERO).then_some(None),
        false => Some(Some(SparseQuery { terms, value })),
    }
}
