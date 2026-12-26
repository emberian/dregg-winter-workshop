//! The claim batch shared by all segments of a link (Lean
//! `Dsig.Crypto.HiddenRun.sharedProg`, `Dsig.Spine.SharedLinkBatch`): the
//! target's parts, then each host's host segment and pointer segment. Every
//! claim's value must already be absorbed. Each segment gets its own
//! coefficient challenge and independent outer mix. A smaller dot product
//! enters exactly when its low variables can bind the remaining challenge
//! suffix. Dummy variables cancel in char 2.
//!
//! Proving holds every segment's fold in memory until the shared rounds start.
use super::*;

pub(super) type Pair<V, E = BinExt> = (SegClaims<V, Gather<E>, E>, SegClaims<V, Vec<E>, E>);

/// A segment of the batch: a part or a host segment (claims that gather words), or a pointer
/// segment (claims at points).
enum Seg<'a, V, E: ChallengeField> {
    Gathers(&'a SegClaims<V, Gather<E>, E>),
    Points(&'a SegClaims<V, Vec<E>, E>),
}

impl<V: Val<E>, E: ChallengeField> Seg<'_, V, E> {
    fn free_vars(&self) -> usize {
        match self {
            Seg::Gathers(g) => g.free_vars(),
            Seg::Points(g) => g.free_vars(),
        }
    }

    fn target(&self, beta: E) -> V {
        match self {
            Seg::Gathers(g) => g.target(beta),
            Seg::Points(g) => g.target(beta),
        }
    }

    fn weights(&self, beta: E) -> Vec<E> {
        match self {
            Seg::Gathers(g) => g.weights(beta),
            Seg::Points(g) => g.weights(beta),
        }
    }

    fn weight_eval(&self, beta: E, x: &[E]) -> E {
        match self {
            Seg::Gathers(g) => g.weight_eval(beta, x),
            Seg::Points(g) => g.weight_eval(beta, x),
        }
    }

    /// The table point of a point over the segment's free variables.
    fn lift(&self, layout: &Layout, x: &[E]) -> Vec<E> {
        match self {
            Seg::Gathers(g) => layout.lift(g.seg, &g.point(x)),
            Seg::Points(g) => layout.lift(g.seg, &g.point(x)),
        }
    }
}

/// The segments in their order: the parts, then host and pointer segment a host.
fn segments<'a, V, E: ChallengeField>(parts: &'a [SegClaims<V, Gather<E>, E>], groups: &'a [Pair<V, E>]) -> Vec<Seg<'a, V, E>> {
    parts.iter().map(Seg::Gathers).chain(groups.iter().flat_map(|(h, p)| [Seg::Gathers(h), Seg::Points(p)])).collect()
}

struct Term<E: ChallengeField> {
    start: usize,
    target: E,
    mix: E,
    product: BatchProduct<E>,
}

/// Prove the batch: `part_folds` and `host_folds` are the parts' and the host segments'
/// [`fold_shared`] at their claims' shared block. Returns the rounds and each segment's value at
/// its point, in the segments' order; the table claims are pushed onto `claims` in that order.
pub(super) fn prove<E: ChallengeField>(
    table: &Bits<'_>,
    parts: &[SegClaims<E, Gather<E>, E>],
    part_folds: Vec<Vec<E>>,
    groups: &[Pair<E, E>],
    host_folds: Vec<Vec<E>>,
    tx: &mut Tx<'_, E>,
    claims: &mut Vec<Claim<E>>,
) -> (Vec<Vec<E>>, Vec<E>) {
    let segs = segments(parts, groups);
    let n = segs.iter().map(Seg::free_vars).max().unwrap();
    let mut folds = part_folds;
    for ((_, p), m) in groups.iter().zip(host_folds) {
        folds.push(m);
        folds.push(fold_shared(table.segment(p.seg), p.vars, p.lo, &p.shared));
    }
    let coins = tx.draw_challenges(segs.len());
    let mut terms: Vec<Term<E>> = segs
        .iter()
        .zip(&coins)
        .zip(folds)
        .map(|((s, &c), m)| Term { start: n - s.free_vars(), target: s.target(c), mix: E::ZERO, product: BatchProduct::new(s.weights(c), m) })
        .collect();
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    let mut claim = E::ZERO;
    for i in 0..=n {
        // Never sample these early. A constant offset to a round polynomial
        // cancels in the Boolean sum in characteristic two, so the incoming
        // claim must already be fixed when the next segment is mixed in.
        for term in terms.iter_mut().filter(|s| s.start == i) {
            term.mix = tx.draw_challenge();
            claim ^= term.mix * term.target;
        }
        if i == n {
            break;
        }
        let (mut h0, mut c2) = (E::ZERO, E::ZERO);
        for term in terms.iter_mut().filter(|s| s.start <= i) {
            let [a, b] = term.product.products(&point[term.start..]);
            h0 ^= term.mix * a;
            c2 ^= term.mix * b;
        }
        rounds.push(tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]));
        let r = tx.draw_challenge();
        point.push(r);
        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
        for term in terms.iter_mut().filter(|s| s.start <= i) {
            term.product.bind(&point[term.start..]);
        }
    }
    let values: Vec<E> = terms.into_iter().map(|t| t.product.finish()[1]).collect();
    let sent = tx.send(LABEL_BATCH_FINAL, &values);
    for (s, &v) in segs.iter().zip(&values) {
        claims.push((s.lift(table.layout, &point[n - s.free_vars()..]), v));
    }
    (rounds, sent)
}

/// Verify the batch on `rounds` and the segments' `values` (in their order); the table claims are
/// pushed onto `claims` in that order.
pub(super) fn verify<E: ChallengeField, A: Algebra<E>>(
    layout: &Layout,
    parts: &[SegClaims<A::V, Gather<E>, E>],
    groups: &[Pair<A::V, E>],
    rounds: &[Vec<E>],
    values: &[E],
    a: &mut A,
    t: &mut BinTranscript,
    claims: &mut Vec<(Vec<E>, A::V)>,
) -> Result<(), PointerLinkError> {
    let segs = segments(parts, groups);
    let n = segs.iter().map(Seg::free_vars).max().unwrap();
    if rounds.len() != n || values.len() != segs.len() {
        return Err(PointerLinkError::ProofShape);
    }
    let coins: Vec<E> = t.challenge_fields(segs.len());
    let mut mixes = vec![E::ZERO; segs.len()];
    let mut point = Vec::with_capacity(n);
    let mut claim = A::V::from(E::ZERO);
    let mut entering = Vec::new();
    for i in 0..=n {
        for ((s, &c), mix) in segs.iter().zip(&coins).zip(&mut mixes) {
            if n - s.free_vars() == i {
                *mix = t.challenge_field();
                entering.push((s.target(c), *mix));
            }
        }
        // Each segment's mix is drawn only at its first round. Batch only that round's arrivals.
        if !entering.is_empty() {
            claim = claim + A::V::weighted_sum(entering.iter().map(|(v, _)| v), entering.iter().map(|(_, w)| *w));
            entering.clear();
        }
        if i == n {
            break;
        }
        let msg = &rounds[i];
        if msg.len() != 2 {
            return Err(PointerLinkError::ProofShape);
        }
        let recv = a.recv(t, LABEL_BATCH, msg);
        let r = t.challenge_field();
        point.push(r);
        claim = a.reduce_round(claim, &recv, 2, r).ok_or(PointerLinkError::ProofShape)?;
    }
    let recv = a.recv(t, LABEL_BATCH_FINAL, values);
    let weights = segs.iter().zip(&coins).zip(mixes).map(|((s, &c), mix)| mix * s.weight_eval(c, &point[n - s.free_vars()..]));
    claim = claim + A::V::weighted_sum(recv.iter(), weights);
    for (s, v) in segs.iter().zip(recv) {
        let x = &point[n - s.free_vars()..];
        claims.push((s.lift(layout, x), v));
    }
    if !a.zero(claim) {
        return Err(PointerLinkError::BatchFinal);
    }
    Ok(())
}
