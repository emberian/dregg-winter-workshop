//! Second-stage reduction shared by all segments of a link (Lean
//! `Dsig.Spine.SharedLinkBatch`). All host row finals must already be
//! absorbed. Each segment gets its own coefficient challenge and independent
//! outer mix. A smaller dot product enters exactly when its low variables can
//! bind the remaining challenge suffix. Dummy variables cancel in char 2.
//!
//! Reuse the existing wire framing. Only the first host batch stores rounds,
//! and all segments still supply their own terminal value and slab claim.
//! Proving holds all host folds in memory until the shared rounds start.
use super::*;

pub(super) type Pair<V, E = BinExt> = (SegClaims<V, Gather<E>, E>, SegClaims<V, Vec<E>, E>);

struct Term<E> {
    start: usize,
    target: E,
    mix: E,
    w: Vec<E>,
    m: Vec<E>,
}

fn dimensions<E: ChallengeField, V: Val<E>>(groups: &[Pair<V, E>]) -> usize {
    groups
        .iter()
        .map(|(h, p)| h.free_vars().max(p.free_vars()))
        .max()
        .unwrap()
}

pub(super) fn prove<E: ChallengeField>(
    table: &Bits<'_>,
    groups: &[Pair<E, E>],
    folds: Vec<Vec<E>>,
    hosts: &mut [HostLinkProof<E>],
    tx: &mut Tx<'_, E>,
    claims: &mut Vec<Claim<E>>,
) {
    let n = dimensions(groups);
    let mut terms = Vec::with_capacity(2 * groups.len());
    let coins = tx.draw_challenges(2 * groups.len());
    for (((h, p), m), c) in groups.iter().zip(folds).zip(coins.chunks_exact(2)) {
        terms.push(Term {
            start: n - h.free_vars(),
            target: h.target(c[0]),
            mix: E::ZERO,
            w: h.weights(c[0]),
            m,
        });
        terms.push(Term {
            start: n - p.free_vars(),
            target: p.target(c[1]),
            mix: E::ZERO,
            w: p.weights(c[1]),
            m: fold_shared(table.segment(p.seg), p.vars, p.lo, &p.shared),
        });
    }
    let mut point = Vec::with_capacity(n);
    let mut claim = E::ZERO;
    for i in 0..=n {
        // Never sample these early. A constant offset to a round polynomial
        // cancels in the Boolean sum in characteristic two, so the incoming
        // claim must already be fixed when the next group is mixed in.
        for term in terms.iter_mut().filter(|s| s.start == i) {
            term.mix = tx.draw_challenge();
            claim ^= term.mix * term.target;
        }
        if i == n {
            break;
        }
        let len = 1usize << (n - i);
        let (mut h0, mut c2) = (E::ZERO, E::ZERO);
        for term in terms.iter().filter(|s| s.w.len() == len) {
            let [a, b] = pair_products_c02(&term.w, &term.m);
            h0 ^= term.mix * a;
            c2 ^= term.mix * b;
        }
        let sent = tx.send(LABEL_BATCH, &[h0, at_node2_claim(claim, h0, c2)]);
        hosts[0].host_batch.rounds.push(sent);
        let r = tx.draw_challenge();
        point.push(r);
        claim = h0 ^ (r * ((claim ^ c2) ^ (r * c2)));
        for term in terms.iter_mut().filter(|s| s.w.len() == len) {
            term.w = fold(&term.w, r);
            term.m = fold(&term.m, r);
        }
    }
    for (((h, p), hp), pair) in groups.iter().zip(hosts).zip(terms.chunks_exact(2)) {
        let (hv, pv) = (pair[0].m[0], pair[1].m[0]);
        let sent = tx.send(LABEL_BATCH_FINAL, &[hv, pv]);
        hp.host_batch.value = sent[0];
        hp.ptr_batch.value = sent[1];
        claims.push((
            table
                .layout
                .lift(h.seg, &h.point(&point[n - h.free_vars()..])),
            hv,
        ));
        claims.push((
            table
                .layout
                .lift(p.seg, &p.point(&point[n - p.free_vars()..])),
            pv,
        ));
    }
}

pub(super) fn verify<E: ChallengeField, A: Algebra<E>>(
    layout: &Layout,
    groups: &[Pair<A::V, E>],
    hosts: &[HostLinkProof<E>],
    a: &mut A,
    t: &mut BinTranscript,
    claims: &mut Vec<(Vec<E>, A::V)>,
) -> Result<(), PointerLinkError> {
    let n = dimensions(groups);
    let rounds = &hosts[0].host_batch.rounds;
    if rounds.len() != n
        || hosts.iter().enumerate().any(|(i, h)| {
            !h.ptr_batch.rounds.is_empty() || (i != 0 && !h.host_batch.rounds.is_empty())
        })
    {
        return Err(PointerLinkError::ProofShape);
    }
    let coins = t.challenge_fields(2 * groups.len());
    let mut mixes = vec![[E::ZERO; 2]; groups.len()];
    let mut point = Vec::with_capacity(n);
    let mut claim = A::V::from(E::ZERO);
    for i in 0..=n {
        for (((h, p), c), mix) in groups.iter().zip(coins.chunks_exact(2)).zip(&mut mixes) {
            if n - h.free_vars() == i {
                mix[0] = t.challenge_field();
                claim = claim + h.target(c[0]) * mix[0];
            }
            if n - p.free_vars() == i {
                mix[1] = t.challenge_field();
                claim = claim + p.target(c[1]) * mix[1];
            }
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
        claim = a
            .reduce_round(claim, &recv, 2, r)
            .ok_or(PointerLinkError::ProofShape)?;
    }
    for ((((h, p), hp), c), mix) in groups
        .iter()
        .zip(hosts)
        .zip(coins.chunks_exact(2))
        .zip(mixes)
    {
        let recv = a.recv(
            t,
            LABEL_BATCH_FINAL,
            &[hp.host_batch.value, hp.ptr_batch.value],
        );
        let xh = &point[n - h.free_vars()..];
        let xp = &point[n - p.free_vars()..];
        claim = claim
            + recv[0].clone() * (mix[0] * h.weight_eval(c[0], xh))
            + recv[1].clone() * (mix[1] * p.weight_eval(c[1], xp));
        claims.push((layout.lift(h.seg, &h.point(xh)), recv[0].clone()));
        claims.push((layout.lift(p.seg, &p.point(xp)), recv[1].clone()));
    }
    if !a.zero(claim) {
        return Err(PointerLinkError::BatchFinal);
    }
    Ok(())
}
