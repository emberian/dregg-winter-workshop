//! Sum-check plumbing over `BinExt`: round messages, dense rounds, and the fixed polynomials
//! (`eq`, less-than, the lane weights) the verifier evaluates itself.
//!
//! A round polynomial `s` of degree at most `deg` is sent as its values at the nodes
//! `0, 2, 3, ..., deg` (node `i` is the element of `GF(2^64)` with bit pattern `i`); the value at
//! node 1 is `claim + s(0)`, so the check `s(0) + s(1) = claim` holds by construction and the
//! whole message is bound by the next claim `s(r)`.

use dsig_binfield::poly::{fold, interpolate_at};
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::par;

pub(crate) type E = BinExt;

#[inline(always)]
pub(crate) fn node(i: usize) -> GF2_64 {
    GF2_64(i as u64)
}

/// The nodes a message of degree `deg` carries values at.
pub(crate) fn sent_nodes(deg: usize) -> impl Iterator<Item = usize> {
    std::iter::once(0).chain(2..=deg)
}

/// `s(r)` for the message `msg` under the running `claim`.
pub(crate) fn next_claim(msg: &[E], claim: E, r: E) -> E {
    let mut evals = Vec::with_capacity(msg.len() + 1);
    evals.push(msg[0]);
    evals.push(claim + msg[0]);
    evals.extend_from_slice(&msg[1..]);
    interpolate_at(&evals, r)
}

/// Absorb a round message, draw the round challenge, and return it with the next claim.
pub(crate) fn round_step(t: &mut BinTranscript, label: &[u8], msg: &[E], claim: E) -> (E, E) {
    t.absorb_ext(label, msg);
    let r = t.challenge_ext();
    (r, next_claim(msg, claim, r))
}

/// `eq(a, b) = prod_i (1 + a_i + b_i)`.
pub(crate) fn eq_points(a: &[E], b: &[E]) -> E {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(E::ONE, |acc, (&x, &y)| acc * (E::ONE + x + y))
}

/// The multilinear extension of `[x < y]` (little-endian integers) at field points.
pub(crate) fn lt_points(x: &[E], y: &[E]) -> E {
    assert_eq!(x.len(), y.len());
    x.iter().zip(y).fold(E::ZERO, |lt, (&a, &b)| (E::ONE + a) * b + (E::ONE + a + b) * lt)
}

/// `LT~(j, y)` for every Boolean `j`.
pub(crate) fn lt_table_first_boolean(y: &[E]) -> Vec<E> {
    let mut table = vec![E::ZERO];
    for (m, &r) in y.iter().enumerate() {
        let mut next = vec![E::ZERO; 2 << m];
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
pub(crate) fn lt_table_second_boolean(x: &[E]) -> Vec<E> {
    let mut table = vec![E::ZERO];
    for (m, &r) in x.iter().enumerate() {
        let mut next = vec![E::ZERO; 2 << m];
        for (j, &l) in table.iter().enumerate() {
            let rl = r * l;
            next[j] = l + rl;
            next[j | (1 << m)] = E::ONE + r + rl;
        }
        table = next;
    }
    table
}

/// The multilinear extension of `u -> X^u` on six lane bits, `prod_i (1 + x_i + x_i X^(2^i))`.
pub(crate) fn lane_weight(point: &[E]) -> E {
    assert_eq!(point.len(), 6);
    point
        .iter()
        .enumerate()
        .fold(E::ONE, |acc, (i, &x)| acc * (E::ONE + x + x.mul_gf64(GF2_64(1u64 << (1 << i)))))
}

/// One round of a dense sum-check of `sum_x f(tables[0][x], tables[1][x], ...)` in the low
/// variable: the values of the round polynomial at [`sent_nodes`]`(deg)`.
pub(crate) fn dense_round(tables: &[Vec<E>], deg: usize, f: impl Fn(&[E]) -> E + Sync) -> Vec<E> {
    let half = tables[0].len() / 2;
    let n = tables.len();
    let init = || (vec![E::ZERO; deg], vec![E::ZERO; n], vec![E::ZERO; n], vec![E::ZERO; n]);
    let (acc, ..) = par::fold_range(
        half,
        1 << 10,
        init,
        |(mut acc, mut lo, mut diff, mut cur), p| {
            for (i, table) in tables.iter().enumerate() {
                lo[i] = table[2 * p];
                diff[i] = table[2 * p] + table[2 * p + 1];
            }
            acc[0] += f(&lo);
            for (slot, x) in (2..=deg).enumerate() {
                for i in 0..n {
                    cur[i] = lo[i] + diff[i].mul_gf64(node(x));
                }
                acc[slot + 1] += f(&cur);
            }
            (acc, lo, diff, cur)
        },
        |(mut a, lo, diff, cur), (b, ..)| {
            for (x, y) in a.iter_mut().zip(b) {
                *x += y;
            }
            (a, lo, diff, cur)
        },
    );
    acc
}

pub(crate) fn fold_all(tables: &mut [Vec<E>], r: E) {
    for table in tables.iter_mut() {
        *table = fold(table, r);
    }
}
