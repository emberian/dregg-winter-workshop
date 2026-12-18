//! What Twist adds to the shared sum-check engine ([`dsig_field::sumcheck`]): the fixed
//! polynomials its verifier evaluates itself (`eq`, less-than, the lane weights) and a line
//! evaluator that steps along the engine's nodes with `GF(2^64)` scalars.
//!
//! Round messages are the engine's: a polynomial of degree at most `deg` travels as its values
//! at the nodes `0, 2, 3, ..., deg`, the value at node 1 being `claim - s(0)`.

#[cfg(test)]
use dsig_binfield::BinTranscript;
use dsig_binfield::{BinExt, ChallengeField, GF2_64};
use dsig_field::sumcheck;

pub(crate) type E = BinExt;

/// Absorb a round message, draw the round challenge, and return it with the next claim.
/// `None` if the message is empty.
#[cfg(test)]
pub(crate) fn round_step(t: &mut BinTranscript, label: &[u8], msg: &[E], claim: E) -> Option<(E, E)> {
    let (next, r) = sumcheck::verifier_round(t, label, claim, msg, msg.len())?;
    Some((r, next))
}

/// The engine's round message for `sum_x f(tables[0][x], tables[1][x], ...)` in the low
/// variable, `f` of degree at most `deg`. Node `x` of `BinExt` is the `GF(2^64)` element with
/// bit pattern `x`, so stepping to a node is a scalar multiplication.
pub(crate) fn dense_round<F: ChallengeField>(tables: &[Vec<F>], deg: usize, f: impl Fn(&[F]) -> F + Sync) -> Vec<F> {
    let evals = sumcheck::line_round_evals(tables, deg, tables.len(), &|lo: &[F], step: &[F], out: &mut [F], cur: &mut [F]| {
        out[0] += f(lo);
        for x in 2..=deg {
            for ((c, &l), s) in cur.iter_mut().zip(lo).zip(step) {
                *c = l + s.mul_gf64(GF2_64(x as u64));
            }
            out[x] += f(cur);
        }
    });
    sumcheck::encode_round_evals(&evals)
}

/// [`dense_round`] for `sum_x a(x) b(x) c(x)` (degree 3) on dsig-binfield's product kernel, in
/// chunks of pairs across threads: the message `[s(0), s(2), s(3)]`.
pub(crate) fn product3_round<F: ChallengeField>(a: &[F], b: &[F], c: &[F]) -> Vec<F> {
    const CHUNK: usize = 1 << 12;
    let pairs = a.len() / 2;
    let sums = dsig_field::par::fold_range(
        pairs.div_ceil(CHUNK),
        1,
        || [F::ZERO; 3],
        |mut acc, k| {
            let range = 2 * k * CHUNK..(2 * (k + 1) * CHUNK).min(a.len());
            let s = dsig_binfield::ext::product3_evals(&a[range.clone()], &b[range.clone()], &c[range]);
            for (x, y) in acc.iter_mut().zip(s) {
                *x += y;
            }
            acc
        },
        |mut x, y| {
            for (p, q) in x.iter_mut().zip(y) {
                *p += q;
            }
            x
        },
    );
    sums.to_vec()
}

/// `eq(a, b) = prod_i (1 + a_i + b_i)`.
pub(crate) fn eq_points<F: ChallengeField>(a: &[F], b: &[F]) -> F {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(F::ONE, |acc, (&x, &y)| acc * (F::ONE + x + y))
}

/// The multilinear extension of `[x < y]` (little-endian integers) at field points.
pub(crate) fn lt_points<F: ChallengeField>(x: &[F], y: &[F]) -> F {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(F::ZERO, |lt, (&a, &b)| (F::ONE + a) * b + (F::ONE + a + b) * lt)
}

/// `LT~(j, y)` for every Boolean `j`.
pub(crate) fn lt_table_first_boolean<F: ChallengeField>(y: &[F]) -> Vec<F> {
    let mut table = vec![F::ZERO];
    for (m, &r) in y.iter().enumerate() {
        let mut next = vec![F::ZERO; 2 << m];
        for (x, &l) in table.iter().enumerate() {
            let rl = r * l;
            next[x] = r + l + rl;
            next[x | (1 << m)] = rl;
        }
        table = next;
    }
    table
}

/// `LT~(x, j)` for every Boolean `j`.
pub(crate) fn lt_table_second_boolean<F: ChallengeField>(x: &[F]) -> Vec<F> {
    let mut table = vec![F::ZERO];
    for (m, &r) in x.iter().enumerate() {
        let mut next = vec![F::ZERO; 2 << m];
        for (j, &l) in table.iter().enumerate() {
            let rl = r * l;
            next[j] = l + rl;
            next[j | (1 << m)] = F::ONE + r + rl;
        }
        table = next;
    }
    table
}

/// The multilinear extension of `u -> X^u` on six lane bits, `prod_i (1 + x_i + x_i X^(2^i))`.
pub(crate) fn lane_weight<F: ChallengeField>(point: &[F]) -> F {
    assert_eq!(point.len(), 6);
    point
        .iter()
        .enumerate()
        .fold(F::ONE, |acc, (i, &x)| acc * (F::ONE + x + x.mul_gf64(GF2_64(1u64 << (1 << i)))))
}
