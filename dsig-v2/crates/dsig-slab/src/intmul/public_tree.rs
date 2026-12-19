//! Product trees whose leaves `sel(bit, constant)` have public constants, proved without storing
//! their lowest levels: the trees of [`IntMulCo`] whose bases are public (the linear trees and
//! the base trees), and the forest of [`super::bitz_proto`]. A level over `2^l` leaves of known
//! constants takes one of `2^(2^l)` values by its bits, so it is built from a table, and the first
//! round of the layer whose children it holds is a sum over buckets of `eq` weights by the bits of
//! a pair of rows (sixteen buckets for the leaves, 256 for level 1); the halves folded once are read
//! from a table of four (sixteen) values a column. [`prove_batch`] gives every message the stored
//! levels would (`public_leaves_give_the_stored_leaves_proof`).

use super::*;

// Whether the provers of this thread store every leaf (the reduction's reference path; tests
// compare the two paths' proofs).
#[cfg(test)]
thread_local! {
    pub(super) static STORED_LEAVES: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

pub(super) fn stored_leaves() -> bool {
    #[cfg(test)]
    {
        STORED_LEAVES.with(core::cell::Cell::get)
    }
    #[cfg(not(test))]
    {
        false
    }
}

/// The tree of depth `k` over `rows` rows whose leaves are `sel(bit, constant)` of the columns
/// `cols`, and whether it is public (its lowest levels unstored, [`build_public_tree`]) or stored
/// ([`fixed_leaves`] and [`build_tree`]): public when it has rows and two levels.
pub(super) fn fixed_tree<E: MulField>(cols: &[FixedCol<'_, E>], k: usize, rows: usize, spare: &mut Spare<E>) -> (Vec<Vec<E>>, Vec<E>, bool) {
    if rows >= 2 && k >= 2 && !stored_leaves() {
        let (levels, root) = build_public_tree(cols, k, rows, spare);
        (levels, root, true)
    } else {
        let (levels, root) = build_tree(fixed_leaves(rows, cols, spare), k, rows, spare);
        (levels, root, false)
    }
}

/// [`build_tree`] of the leaves `sel(bit, constant)` of `cols` without storing its lowest
/// [`public_levels`] levels: with three levels or more, level 2 (each node the product of the
/// leaves `s + m 2^(k-2)`, `m < 4`) is one of sixteen subset products of their constants by the
/// four bits; with two, level 1 is one of four. The unstored levels are left empty
/// ([`prove_batch`] reads them from `cols`). `k >= 2`.
pub(super) fn build_public_tree<E: MulField>(cols: &[FixedCol<'_, E>], k: usize, rows: usize, spare: &mut Spare<E>) -> (Vec<Vec<E>>, Vec<E>) {
    let virt = public_levels(k);
    // The lowest stored level: nodes over `2^virt` leaves `s + m 2^(k - virt)`.
    let stride = 1usize << (k - virt);
    let stored_cols = cols.len().min(stride);
    let zeros = vec![0u64; rows];
    let mut level = spare.take(stored_cols * rows);
    par::for_each_aligned_chunk_mut(&mut level, rows, 1, |at, chunk| {
        for (q, node) in chunk.chunks_mut(rows).enumerate() {
            let s = at / rows + q;
            let mut tab = [E::ONE; 16];
            for m in 0..1usize << virt {
                let c = cols.get(s + m * stride).map_or(E::ONE, |c| c.constant);
                for subset in 0..1usize << m {
                    tab[subset | (1 << m)] = tab[subset] * c;
                }
            }
            let src: [(&[u64], u32); 4] = core::array::from_fn(|m| if m < 1 << virt { col_bits(cols, s + m * stride, &zeros) } else { (&zeros[..], 0) });
            for (x, v) in node.iter_mut().enumerate() {
                let i = bit_at(src[0].0[x], src[0].1) | (bit_at(src[1].0[x], src[1].1) << 1) | (bit_at(src[2].0[x], src[2].1) << 2) | (bit_at(src[3].0[x], src[3].1) << 3);
                *v = tab[i];
            }
        }
    });
    let (mut levels, root) = build_tree(level, k - virt, rows, spare);
    for _ in 0..virt {
        levels.insert(0, Vec::new());
    }
    (levels, root)
}

/// The first round's `[sum w a0 b0, sum w a1 b1, sum w (a0 + a1)(b0 + b1)]` of the leaf layer of a
/// public tree over `rows` rows ([`round_terms`] on its stored halves would give the same): `point`
/// is the layer's point (`n` row coordinates, then the slots'), `w` its `eq` without the first
/// coordinate, so the weight of the pair of rows `2 xp, 2 xp + 1` in column `s` is
/// `e_row[xp] e_slot[s]`. Column `s` of the first half pairs with column `s + half` of the second;
/// a column past `cols` is ones. The four bits `(a0, a1, b0, b1)` of a pair of rows fix its three
/// products, so each column pair adds every pair's `e_row` into one of sixteen buckets (no field
/// product) and takes the sums from the buckets: with `P = constant + 1` a leaf is `1 + bit P`, the
/// products at the even rows are `1`, `P_a + 1`, `P_b + 1`, `(P_a + 1)(P_b + 1)` by `(a0, b0)` (the
/// same at the odd rows by `(a1, b1)`), and at infinity `P_a P_b` where both pairs of bits differ.
pub(super) fn public_round0<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, point: &[E]) -> [E; 3] {
    let n = rows.trailing_zeros() as usize;
    let e_row = eq_table(&point[1..n]);
    let e_slot = eq_table(&point[n..]);
    let half = e_slot.len();
    let e_all = e_row.iter().fold(E::ZERO, |acc, &e| acc ^ e);
    par::fold_range(
        half,
        1,
        || [E::ZERO; 3],
        |acc, s| {
            let (a, b) = (cols.get(s), cols.get(s + half));
            let t = match (a, b) {
                (None, None) => [e_all, e_all, E::ZERO],
                _ => {
                    // A missing column reads zero bits; its constant is never used.
                    let zero = [0u64; 0];
                    let (wa, ba, ca) = a.map_or((&zero[..], 0, E::ONE), |c| (c.word, c.bit, c.constant));
                    let (wb, bb, cb) = b.map_or((&zero[..], 0, E::ONE), |c| (c.word, c.bit, c.constant));
                    // Bucket `a0 | a1 << 1 | b0 << 2 | b1 << 3`.
                    let mut w = [E::ZERO; 16];
                    match (a, b) {
                        (Some(_), Some(_)) => {
                            for (xp, &e) in e_row.iter().enumerate() {
                                let i = ((wa[2 * xp] >> ba) & 1)
                                    | (((wa[2 * xp + 1] >> ba) & 1) << 1)
                                    | (((wb[2 * xp] >> bb) & 1) << 2)
                                    | (((wb[2 * xp + 1] >> bb) & 1) << 3);
                                w[i as usize] ^= e;
                            }
                        }
                        (Some(_), None) => {
                            for (xp, &e) in e_row.iter().enumerate() {
                                w[(((wa[2 * xp] >> ba) & 1) | (((wa[2 * xp + 1] >> ba) & 1) << 1)) as usize] ^= e;
                            }
                        }
                        _ => {
                            for (xp, &e) in e_row.iter().enumerate() {
                                w[((((wb[2 * xp] >> bb) & 1) << 2) | (((wb[2 * xp + 1] >> bb) & 1) << 3)) as usize] ^= e;
                            }
                        }
                    }
                    // `even[p]` sums the buckets whose even-row bits `(a0, b0)` are `p = a0 | b0 << 1`,
                    // `odd[p]` by the odd-row bits, `diff` those where `a0 != a1` and `b0 != b1`.
                    let (mut even, mut odd) = ([E::ZERO; 4], [E::ZERO; 4]);
                    for (i, &v) in w.iter().enumerate() {
                        even[(i & 1) | ((i >> 1) & 2)] ^= v;
                        odd[((i >> 1) & 1) | ((i >> 2) & 2)] ^= v;
                    }
                    let diff = w[0b0110] ^ w[0b1001] ^ w[0b1010] ^ w[0b0101];
                    let prod = [E::ONE, ca, cb, ca * cb];
                    let side = |g: &[E; 4]| g[0] ^ (prod[1] * g[1]) ^ (prod[2] * g[2]) ^ (prod[3] * g[3]);
                    [side(&even), side(&odd), (ca ^ E::ONE) * (cb ^ E::ONE) * diff]
                }
            };
            add3(acc, scale3(e_slot[s], t))
        },
        add3,
    )
}

/// The halves of a public tree's leaf layer folded once at `r` (the first half's stored columns,
/// then the second's: together the columns of `cols` in order), `rows / 2` values a column. The pair
/// of rows `2 xp, 2 xp + 1` of a column of constant `B` folds to `1 + (B + 1) phi`, `phi` one of
/// `0, 1 + r, r, 1` by the two bits.
pub(super) fn prefold_public<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, r: E, dst: &mut [E]) {
    let hr = rows / 2;
    debug_assert_eq!(dst.len(), cols.len() * hr);
    par::for_each_aligned_chunk_mut(dst, hr, 1, |at, chunk| {
        for (q, out) in chunk.chunks_mut(hr).enumerate() {
            let c = &cols[at / hr + q];
            let p = c.constant ^ E::ONE;
            let tab = [E::ONE, E::ONE ^ (p * (E::ONE ^ r)), E::ONE ^ (p * r), c.constant];
            for (xp, v) in out.iter_mut().enumerate() {
                let i = ((c.word[2 * xp] >> c.bit) & 1) | (((c.word[2 * xp + 1] >> c.bit) & 1) << 1);
                *v = tab[i as usize];
            }
        }
    });
}

/// Virtual levels of a public tree of depth `k`: its leaves, and level 1 when the tree has three
/// levels or more ([`build_public_tree`] stores from level `public_levels(k)` up).
pub(super) const fn public_levels(k: usize) -> usize {
    if k >= 3 { 2 } else { 1 }
}

/// Leaf `slot`'s words and bit, a column past the stored ones reading `zeros` (a slice of zero
/// words at least as long as the rows), so the loops read bits with no branch or lookup.
#[inline(always)]
fn col_bits<'a, E>(cols: &'a [FixedCol<'a, E>], slot: usize, zeros: &'a [u64]) -> (&'a [u64], u32) {
    cols.get(slot).map_or((zeros, 0), |c| (c.word, c.bit as u32))
}

/// Bit `b` of `v`.
#[inline(always)]
fn bit_at(v: u64, b: u32) -> usize {
    ((v >> b) & 1) as usize
}

/// The four values of level-1 node `s` of a tree of `2 half` leaf columns: the product of leaves
/// `s` and `s + half` by their bits (`bit(s) | bit(s + half) << 1`).
fn level1_table<E: MulField>(cols: &[FixedCol<'_, E>], s: usize, half: usize) -> [E; 4] {
    let c = |slot: usize| cols.get(slot).map_or(E::ONE, |c| c.constant);
    let (lo, hi) = (c(s), c(s + half));
    [E::ONE, lo, hi, lo * hi]
}

/// A round's three sums over pairs whose two halves each take one of four values `ta[p]`, `tb[p]`
/// by a 2-bit pattern at either end of the pair, from the buckets `w[pa0 | pa1 << 2 | pb0 << 4 |
/// pb1 << 6]` of the pairs' weights: `sum w ta[pa0] tb[pb0]`, `sum w ta[pa1] tb[pb1]` and
/// `sum w (ta[pa0] + ta[pa1]) (tb[pb0] + tb[pb1])`.
fn sums_256<E: MulField>(w: &[E], ta: &[E; 4], tb: &[E; 4]) -> [E; 3] {
    let (mut even, mut odd) = ([E::ZERO; 16], [E::ZERO; 16]);
    for (i, &v) in w.iter().enumerate() {
        even[(i & 3) | ((i >> 2) & 12)] ^= v;
        odd[((i >> 2) & 3) | ((i >> 4) & 12)] ^= v;
    }
    let side = |g: &[E; 16]| {
        (0..16).fold(E::ZERO, |acc, p| if g[p] == E::ZERO { acc } else { acc ^ (ta[p & 3] * tb[p >> 2] * g[p]) })
    };
    let da: [E; 16] = core::array::from_fn(|ia| ta[ia & 3] ^ ta[ia >> 2]);
    let db: [E; 16] = core::array::from_fn(|ib| tb[ib & 3] ^ tb[ib >> 2]);
    let mut inf = E::ZERO;
    for (ia, &d) in da.iter().enumerate() {
        if d == E::ZERO {
            continue;
        }
        let inner = (0..16).fold(E::ZERO, |acc, ib| acc ^ (w[ia | (ib << 4)] * db[ib]));
        inf ^= d * inner;
    }
    [side(&even), side(&odd), inf]
}

/// The four values a pair of rows of a leaf column folds to at `r`, by `bit(2 xp) | bit(2 xp + 1) << 1`:
/// `1 + (B + 1) phi`, `phi` one of `0, 1 + r, r, 1`.
fn fold_table<E: MulField>(cols: &[FixedCol<'_, E>], slot: usize, r: E) -> [E; 4] {
    let b = cols.get(slot).map_or(E::ONE, |c| c.constant);
    let p = b ^ E::ONE;
    [E::ONE, E::ONE ^ (p * (E::ONE ^ r)), E::ONE ^ (p * r), b]
}

/// The rounds of a public tree's layer whose children are unstored that are summed from buckets
/// before its halves are written ([`prove_batch`]): two at the leaf layer when the rows have two
/// variables or more (pairs of rows, then pairs of those pairs), else one.
pub(super) const fn pattern_rounds(cur: usize, n: usize) -> usize {
    if cur == 0 && n >= 2 { 2 } else { 1 }
}

/// The leaf layer's second round (the first fold at `r0` done in the tables): the quad of rows
/// `4 q .. 4 q + 3` of a column holds two folded values, one of four each ([`fold_table`]) by the
/// bits of its two pairs of rows, so the column pair's quads fall in 256 buckets.
pub(super) fn public_round1<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, point: &[E], r0: E) -> [E; 3] {
    let n = rows.trailing_zeros() as usize;
    let zeros = vec![0u64; rows];
    let e_row = eq_table(&point[2..n]);
    let e_slot = eq_table(&point[n..]);
    let half = e_slot.len();
    par::fold_range(
        half,
        1,
        || [E::ZERO; 3],
        |acc, s| {
            let (ta, tb) = (fold_table(cols, s, r0), fold_table(cols, s + half, r0));
            let ((wa, ba), (wb, bb)) = (col_bits(cols, s, &zeros), col_bits(cols, s + half, &zeros));
            let mut w = [E::ZERO; 256];
            for ((qa, qb), &e) in wa.chunks_exact(4).zip(wb.chunks_exact(4)).zip(&e_row) {
                let i = bit_at(qa[0], ba)
                    | (bit_at(qa[1], ba) << 1)
                    | (bit_at(qa[2], ba) << 2)
                    | (bit_at(qa[3], ba) << 3)
                    | (bit_at(qb[0], bb) << 4)
                    | (bit_at(qb[1], bb) << 5)
                    | (bit_at(qb[2], bb) << 6)
                    | (bit_at(qb[3], bb) << 7);
                w[i] ^= e;
            }
            add3(acc, scale3(e_slot[s], sums_256(&w, &ta, &tb)))
        },
        add3,
    )
}

/// The leaf layer's halves folded twice (at `r0`, then `r1`): the quad of rows of a column folds to
/// `F[p0] + r1 (F[p0] + F[p1])`, `F` its [`fold_table`] and `p0`, `p1` its two pairs' bits.
pub(super) fn prefold_public_twice<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, r0: E, r1: E, dst: &mut [E]) {
    let qr = rows / 4;
    let zeros = vec![0u64; rows];
    debug_assert_eq!(dst.len(), cols.len() * qr);
    par::for_each_aligned_chunk_mut(dst, qr, 1, |at, chunk| {
        for (k, out) in chunk.chunks_mut(qr).enumerate() {
            let s = at / qr + k;
            let f = fold_table(cols, s, r0);
            let g: [E; 16] = core::array::from_fn(|i| f[i & 3] ^ (r1 * (f[i & 3] ^ f[i >> 2])));
            let (wa, ba) = col_bits(cols, s, &zeros);
            for (v, qa) in out.iter_mut().zip(wa.chunks_exact(4)) {
                *v = g[bit_at(qa[0], ba) | (bit_at(qa[1], ba) << 1) | (bit_at(qa[2], ba) << 2) | (bit_at(qa[3], ba) << 3)];
            }
        }
    });
}

/// The level-1 layer's first round of a public tree (as [`public_round0`] for the leaf layer):
/// the halves pair level-1 node `s` with node `s + quarter`, each node's value one of four by its
/// two leaf bits, so a pair of rows falls in one of 256 buckets by its eight bits.
pub(super) fn public_round0_level1<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, point: &[E]) -> [E; 3] {
    let n = rows.trailing_zeros() as usize;
    let zeros = vec![0u64; rows];
    let e_row = eq_table(&point[1..n]);
    let e_slot = eq_table(&point[n..]);
    let quarter = e_slot.len();
    let half = 2 * quarter;
    par::fold_range(
        quarter,
        1,
        || [E::ZERO; 3],
        |acc, s| {
            let (ta, tb) = (level1_table(cols, s, half), level1_table(cols, s + quarter, half));
            let (alo, ahi) = (col_bits(cols, s, &zeros), col_bits(cols, s + half, &zeros));
            let (blo, bhi) = (col_bits(cols, s + quarter, &zeros), col_bits(cols, s + quarter + half, &zeros));
            let mut w = [E::ZERO; 256];
            for ((((pal, pah), pbl), pbh), &e) in alo
                .0
                .chunks_exact(2)
                .zip(ahi.0.chunks_exact(2))
                .zip(blo.0.chunks_exact(2))
                .zip(bhi.0.chunks_exact(2))
                .zip(&e_row)
            {
                let i = bit_at(pal[0], alo.1)
                    | (bit_at(pah[0], ahi.1) << 1)
                    | (bit_at(pal[1], alo.1) << 2)
                    | (bit_at(pah[1], ahi.1) << 3)
                    | (bit_at(pbl[0], blo.1) << 4)
                    | (bit_at(pbh[0], bhi.1) << 5)
                    | (bit_at(pbl[1], blo.1) << 6)
                    | (bit_at(pbh[1], bhi.1) << 7);
                w[i] ^= e;
            }
            add3(acc, scale3(e_slot[s], sums_256(&w, &ta, &tb)))
        },
        add3,
    )
}

/// The level-1 layer's halves folded once at `r` (as [`prefold_public`]): level-1 node `s`'s pair
/// of rows folds to `T[p0] + r (T[p0] + T[p1])`, sixteen values by its four bits.
pub(super) fn prefold_public_level1<E: MulField>(cols: &[FixedCol<'_, E>], rows: usize, half: usize, r: E, dst: &mut [E]) {
    let hr = rows / 2;
    let zeros = vec![0u64; rows];
    par::for_each_aligned_chunk_mut(dst, hr, 1, |at, chunk| {
        for (q, out) in chunk.chunks_mut(hr).enumerate() {
            let s = at / hr + q;
            let t = level1_table(cols, s, half);
            let f: [E; 16] = core::array::from_fn(|i| t[i & 3] ^ (r * (t[i & 3] ^ t[i >> 2])));
            let ((wl, bl), (wh, bh)) = (col_bits(cols, s, &zeros), col_bits(cols, s + half, &zeros));
            for ((v, pl), ph) in out.iter_mut().zip(wl.chunks_exact(2)).zip(wh.chunks_exact(2)) {
                *v = f[bit_at(pl[0], bl) | (bit_at(ph[0], bh) << 1) | (bit_at(pl[1], bl) << 2) | (bit_at(ph[1], bh) << 3)];
            }
        }
    });
}
