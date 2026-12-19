//! Prototype of the forest reduction for the multiplier's BitZ front: product trees over public
//! leaves `sel(bit, base)`, one tree per column, reduced from their roots with the tree's slot
//! variables bound BEFORE the column variables.
//!
//! [`prove_batch`] binds the batch (the rows there, the columns of a forest) first, so what a
//! round shares between elements halves with every challenge. Here a tree's bases depend on the
//! slot only, and a layer's sum-check binds the node variables first, lowest first: every column
//! reads the same per-block tables for as long as a child's value is a function of at most eight
//! of its column's bits. A node of height `h` (over `2^h` adjacent leaves) has `2^(2^h)` values;
//! a layer whose children have height `h` runs
//!
//! * rounds `r` with `r + h <= 2` from BUCKETS: the block's pair products are entries of tables
//!   of at most 256 values, so the round's two sums are sums of the columns' `eq` weights by bit
//!   pattern (one or four indexed additions a column and block, no field product), contracted
//!   with the tables once a block;
//! * round `r = 3 - h` from LOOKUPS: each of the four folded children of a block is one of 256
//!   values, gathered per column, two slice products and two inner products a block;
//! * then its halves are written, folded `4 - h` times, one fold of two looked-up values an
//!   element, `1/32` of the leaves, and the remaining rounds run on stored halves.
//!
//! The lowest stored level is height 4, built from 256-entry subset-product tables over each
//! byte of slots (one product a node). A stored table is `[node][column]`: a node's column block
//! is contiguous, a level multiplies adjacent blocks, and a node round folds block pairs.
//!
//! The tree pairs ADJACENT nodes (`2u`, `2u + 1`), so a layer's new variable is the lowest and
//! the next point is `lambda` followed by the round challenges (in Lean: a tree reduction whose
//! `lay` pairs `2y` and `2y + 1`; `Dsig.Spine.IntMulSound.Tree` pairs `y` and `y + 2^d`). Messages
//! are those of [`prove_batch`]: per layer `beta`, cubic rounds `[c0, c2, c3]` with the `eq`
//! factor taken out, two children a running tree, one line challenge.
//!
//! Not yet a protocol of the crate: the test checks every message against a prover that stores
//! every level, and the measurement runs it on the multi-level BitZ shapes of `bitz_proto`.
//!
//! Measured 2026-12-19 (persvati bench core, one thread, `2^16` WORD rows, `bitz_levels_prices`;
//! us a row, this reduction against [`prove_batch`] on the same forests): at `GF(2^192)` the
//! forests' reduction 2.49 against 4.23 and their build 0.24 against 0.46 at `k = 6` (the whole
//! multi-level run 3.20 against 5.15), 2.37 against 4.15 at `k = 4` (3.03 against 5.07); at
//! `GF(2^320)`, `k = 4`, 4.34 against 7.23 (5.19 against 8.54). Kept on that measurement; the
//! loops are scalar per block and single-threaded.

use super::*;

/// One forest: `2^n` columns of `64 words.len()` leaf slots (a power of two, at least 256). Slot
/// `64 w + s` of column `j` is `sel(bit s of words[w][j], bases[64 w + s])`.
pub(super) struct Forest<'a, E> {
    pub words: Vec<&'a [u64]>,
    pub bases: Vec<E>,
}

impl<E: MulField> Forest<'_, E> {
    fn depth(&self) -> usize {
        (64 * self.words.len()).trailing_zeros() as usize
    }

    /// Byte `z` of column `j`: slots `8 z ..`.
    #[inline(always)]
    fn byte(&self, z: usize, j: usize) -> usize {
        ((self.words[z / 8][j] >> (8 * (z % 8))) & 0xFF) as usize
    }
}

/// A forest's subset-product tables and stored levels.
pub(super) struct Built<E> {
    /// `sub[256 z + pi]`: the product of the bases of byte `z`'s slots selected by `pi`.
    sub: Vec<E>,
    /// `lv[i]`: the level of height `4 + i`, `[node][column]`; the last is the roots.
    lv: Vec<Vec<E>>,
}

impl<E: MulField> Built<E> {
    pub fn roots(&self) -> &[E] {
        self.lv.last().expect("a forest has its roots")
    }
}

pub(super) fn build_forest<E: MulField>(f: &Forest<'_, E>, n: usize) -> Built<E> {
    let c = 1usize << n;
    let d = f.depth();
    assert!(d >= 8 && f.words.iter().all(|w| w.len() == c) && f.bases.len() == 1 << d, "a forest of whole words, at least four");
    let bytes = 1usize << (d - 3);
    let mut sub = vec![E::ONE; 256 * bytes];
    par::for_each_aligned_chunk_mut(&mut sub, 256, 1, |off, chunk| {
        for (q, tab) in chunk.chunks_mut(256).enumerate() {
            let z = off / 256 + q;
            for i in 0..8 {
                let b = f.bases[8 * z + i];
                for pi in 0..1usize << i {
                    tab[pi | (1 << i)] = tab[pi] * b;
                }
            }
        }
    });
    // Height 4: node `u` is the product of bytes `2 u` and `2 u + 1`.
    let nodes = bytes / 2;
    let mut level = vec![E::ZERO; nodes * c];
    par::for_each_aligned_chunk_mut(&mut level, c, 1, |off, chunk| {
        let mut lo = vec![E::ZERO; c];
        let mut hi = vec![E::ZERO; c];
        for (q, block) in chunk.chunks_mut(c).enumerate() {
            let u = off / c + q;
            let (t0, t1) = (&sub[256 * 2 * u..][..256], &sub[256 * (2 * u + 1)..][..256]);
            for j in 0..c {
                lo[j] = t0[f.byte(2 * u, j)];
                hi[j] = t1[f.byte(2 * u + 1, j)];
            }
            mul_slice(&lo, &hi, block);
        }
    });
    let mut lv = vec![level];
    for _ in 4..d {
        let cur = lv.last().expect("a level");
        let mut next = vec![E::ZERO; cur.len() / 2];
        par::for_each_aligned_chunk_mut(&mut next, c, 1, |off, chunk| {
            for (q, block) in chunk.chunks_mut(c).enumerate() {
                let u = off / c + q;
                mul_slice(&cur[2 * u * c..][..c], &cur[(2 * u + 1) * c..][..c], block);
            }
        });
        lv.push(next);
    }
    Built { sub, lv }
}

/// `[pa | pb << 4]` of a byte of `8 / 2^h` children of `2^h` bits, the even children's bits to
/// `pa` and the odd ones' to `pb`, in order (`h <= 2`).
fn split_table(h: usize) -> [u8; 256] {
    let mut t = [0u8; 256];
    let w = 1usize << h;
    for (byte, slot) in t.iter_mut().enumerate() {
        let (mut pa, mut pb) = (0usize, 0usize);
        for child in 0..8 / w {
            let bits = (byte >> (child * w)) & ((1 << w) - 1);
            if child % 2 == 0 {
                pa |= bits << ((child / 2) * w);
            } else {
                pb |= bits << ((child / 2) * w);
            }
        }
        *slot = (pa | (pb << 4)) as u8;
    }
    t
}

/// A tree's children in a layer.
enum Kids<E> {
    /// Height at most 3, before its halves are written: the full side tables of the last round
    /// (`[block][a0, b0, a1, b1][2^m]`, `m` bits a side) for the next round's.
    Virtual { prev: Vec<E> },
    /// The halves `a`, `b`, `[block][column]`.
    Stored { a: Vec<E>, b: Vec<E> },
}

/// The four side tables of block `q` in round `r` of a layer whose children have height `h`
/// (`m = 2^(r + h)` bits a side, `m <= 8`), into `tab[side][..2^m]`: at `r = 0` the children's
/// own values (`sub`), else the last round's tables of the block's two halves folded at its
/// challenge `rho`: `A_x[pi0 | pi1 << m/2] = (1 + rho) A_(2q+x, a0)[pi0] + rho A_(2q+x, a1)[pi1]`.
fn side_tables<E: MulField>(sub: &[E], h: usize, r: usize, q: usize, prev: &[E], rho: E, tab: &mut [[E; 256]; 4]) {
    let m = 1usize << (r + h);
    if r == 0 {
        let w = 1usize << h;
        for (s, t) in tab.iter_mut().enumerate() {
            // Child `4 q + s`: slots `(4 q + s) 2^h ..`.
            let slot = (4 * q + s) * w;
            let (z, o) = (slot / 8, slot % 8);
            for (pi, v) in t[..1 << m].iter_mut().enumerate() {
                *v = sub[256 * z + (pi << o)];
            }
        }
    } else {
        let hm = m / 2;
        let size = 1usize << hm;
        let one_rho = E::ONE ^ rho;
        for x in 0..2 {
            let p = &prev[(2 * q + x) * 4 * size..][..4 * size];
            for side in 0..2 {
                // Side `a` (0) folds the half-block's `a0`, `a1`; side `b` its `b0`, `b1`.
                let (lo, hi) = (&p[side * size..][..size], &p[(2 + side) * size..][..size]);
                let mut slo = [E::ZERO; 16];
                let mut shi = [E::ZERO; 16];
                for i in 0..size {
                    slo[i] = one_rho * lo[i];
                    shi[i] = rho * hi[i];
                }
                let t = &mut tab[2 * x + side];
                for p1 in 0..size {
                    for p0 in 0..size {
                        t[p0 | (p1 << hm)] = slo[p0] ^ shi[p1];
                    }
                }
            }
        }
    }
}

/// The patterns `[pa0, pb0, pa1, pb1]` of a block's bits (`4 m` of them, `m` a side).
#[inline(always)]
fn patterns(bits: u64, h: usize, m: usize, split: &[u8; 256]) -> [usize; 4] {
    if m == 8 {
        if h == 3 {
            [(bits & 0xFF) as usize, ((bits >> 8) & 0xFF) as usize, ((bits >> 16) & 0xFF) as usize, ((bits >> 24) & 0xFF) as usize]
        } else {
            let s = [
                split[(bits & 0xFF) as usize] as usize,
                split[((bits >> 8) & 0xFF) as usize] as usize,
                split[((bits >> 16) & 0xFF) as usize] as usize,
                split[((bits >> 24) & 0xFF) as usize] as usize,
            ];
            [(s[0] & 15) | ((s[1] & 15) << 4), (s[0] >> 4) | ((s[1] >> 4) << 4), (s[2] & 15) | ((s[3] & 15) << 4), (s[2] >> 4) | ((s[3] >> 4) << 4)]
        }
    } else {
        // A half is `2 m <= 8` bits.
        let mask = (1u64 << (2 * m)) - 1;
        let (s0, s1) = (split[(bits & mask) as usize] as usize, split[((bits >> (2 * m)) & mask) as usize] as usize);
        [s0 & 15, s0 >> 4, s1 & 15, s1 >> 4]
    }
}

/// The bits of block `q` (`4 m` slots from `4 m q`) of column `j`.
#[inline(always)]
fn block_bits(word: &[u64], q: usize, m: usize, j: usize) -> u64 {
    (word[j] >> ((4 * m * q) % 64)) & ((1u64 << (4 * m)) - 1)
}

/// A virtual round `r` of one tree (`m = 2^(r + h) <= 8`): `[sum w a0 b0, sum w (a0 + a1)(b0 + b1)]`
/// over its blocks and columns, `w` the block's weight `eq_u[q]` times the column's `e[j]`; the
/// round's side tables are kept in `keep` when a later round folds them (`m <= 4`).
#[allow(clippy::too_many_arguments)]
fn virtual_round<E: MulField>(f: &Forest<'_, E>, sub: &[E], h: usize, r: usize, prev: &[E], rho: E, eq_u: &[E], e: &[E], keep: &mut Vec<E>) -> [E; 2] {
    let m = 1usize << (r + h);
    let c = e.len();
    let blocks = eq_u.len();
    let split = split_table(h.min(2));
    let size = 1usize << m;
    if m <= 4 {
        keep.clear();
        keep.resize(blocks * 4 * size, E::ZERO);
    }
    let run = |q: usize, kept: Option<&mut [E]>| -> [E; 2] {
        let mut tab = [[E::ZERO; 256]; 4];
        side_tables(sub, h, r, q, prev, rho, &mut tab);
        if let Some(kept) = kept {
            for s in 0..4 {
                kept[s * size..(s + 1) * size].copy_from_slice(&tab[s][..size]);
            }
        }
        let word = f.words[(4 * m * q) / 64];
        if m == 8 {
            // Lookups: gather the four children of every column.
            let mut g = vec![E::ZERO; 4 * c];
            let (g0, rest) = g.split_at_mut(c);
            let (g1, rest) = rest.split_at_mut(c);
            let (g2, g3) = rest.split_at_mut(c);
            for j in 0..c {
                let [pa0, pb0, pa1, pb1] = patterns(block_bits(word, q, m, j), h, m, &split);
                g0[j] = tab[0][pa0];
                g1[j] = tab[1][pb0];
                g2[j] = tab[2][pa1];
                g3[j] = tab[3][pb1];
            }
            let mut prod = vec![E::ZERO; c];
            mul_slice(g0, g1, &mut prod);
            let t0 = dot(e, &prod);
            for j in 0..c {
                g2[j] ^= g0[j];
                g3[j] ^= g1[j];
            }
            mul_slice(g2, g3, &mut prod);
            [t0, dot(e, &prod)]
        } else {
            // Buckets `mxy[x y][pb | pa << m]`: the columns' weights by the patterns of `a_x`, `b_y`.
            let mut mxy = [[E::ZERO; 256]; 4];
            if m <= 2 {
                let mut joint = [E::ZERO; 256];
                for j in 0..c {
                    let [pa0, pb0, pa1, pb1] = patterns(block_bits(word, q, m, j), h, m, &split);
                    joint[pa0 | (pb0 << m) | (pa1 << (2 * m)) | (pb1 << (3 * m))] ^= e[j];
                }
                let mask = size - 1;
                for (idx, &v) in joint[..1 << (4 * m)].iter().enumerate() {
                    let (pa0, pb0, pa1, pb1) = (idx & mask, (idx >> m) & mask, (idx >> (2 * m)) & mask, (idx >> (3 * m)) & mask);
                    mxy[0][pb0 | (pa0 << m)] ^= v;
                    mxy[1][pb1 | (pa0 << m)] ^= v;
                    mxy[2][pb0 | (pa1 << m)] ^= v;
                    mxy[3][pb1 | (pa1 << m)] ^= v;
                }
            } else {
                for j in 0..c {
                    let [pa0, pb0, pa1, pb1] = patterns(block_bits(word, q, m, j), h, m, &split);
                    let w = e[j];
                    mxy[0][pb0 | (pa0 << m)] ^= w;
                    mxy[1][pb1 | (pa0 << m)] ^= w;
                    mxy[2][pb0 | (pa1 << m)] ^= w;
                    mxy[3][pb1 | (pa1 << m)] ^= w;
                }
            }
            // `T_xy = sum_pa A_x[pa] sum_pb M_xy[pa, pb] B_y[pb]`.
            let mut t = [E::ZERO; 4];
            let mut inner = [E::ZERO; 16];
            for (xy, txy) in t.iter_mut().enumerate() {
                let (x, y) = (xy / 2, xy % 2);
                for (pa, slot) in inner[..size].iter_mut().enumerate() {
                    *slot = dot(&mxy[xy][pa << m..][..size], &tab[2 * y + 1][..size]);
                }
                *txy = dot(&inner[..size], &tab[2 * x][..size]);
            }
            [t[0], t[0] ^ t[1] ^ t[2] ^ t[3]]
        }
    };
    let mut out = [E::ZERO; 2];
    if m <= 4 {
        for (q, kept) in keep.chunks_mut(4 * size).enumerate() {
            let [t0, t2] = run(q, Some(kept));
            out[0] ^= eq_u[q] * t0;
            out[1] ^= eq_u[q] * t2;
        }
    } else {
        for (q, &w) in eq_u.iter().enumerate() {
            let [t0, t2] = run(q, None);
            out[0] ^= w * t0;
            out[1] ^= w * t2;
        }
    }
    out
}

/// A virtual tree's halves after its lookup round `r = 3 - h` at the challenge `rho`:
/// `a[q][j] = (1 + rho) A0[pa0] + rho A1[pa1]`, `b` likewise; `prev`, `rho_prev` as the round took them.
#[allow(clippy::too_many_arguments)]
fn write_halves<E: MulField>(f: &Forest<'_, E>, sub: &[E], h: usize, prev: &[E], rho_prev: E, rho: E, blocks: usize, c: usize) -> (Vec<E>, Vec<E>) {
    let r = 3 - h;
    let split = split_table(h.min(2));
    let mut a = vec![E::ZERO; blocks * c];
    let mut b = vec![E::ZERO; blocks * c];
    let mut pa = vec![E::ZERO; 2 * c];
    let mut pb = vec![E::ZERO; 2 * c];
    for q in 0..blocks {
        let mut tab = [[E::ZERO; 256]; 4];
        side_tables(sub, h, r, q, prev, rho_prev, &mut tab);
        let word = f.words[(32 * q) / 64];
        for j in 0..c {
            let [pa0, pb0, pa1, pb1] = patterns(block_bits(word, q, 8, j), h, 8, &split);
            pa[2 * j] = tab[0][pa0];
            pa[2 * j + 1] = tab[2][pa1];
            pb[2 * j] = tab[1][pb0];
            pb[2 * j + 1] = tab[3][pb1];
        }
        fold_slice(&pa, rho, &mut a[q * c..(q + 1) * c]);
        fold_slice(&pb, rho, &mut b[q * c..(q + 1) * c]);
    }
    (a, b)
}

/// A node round on stored halves of `2 pairs` blocks: `[sum w a0 b0, sum w (a0 + a1)(b0 + b1)]`.
fn stored_round<E: MulField>(a: &[E], b: &[E], eq_u: &[E], e: &[E]) -> [E; 2] {
    let c = e.len();
    let mut out = [E::ZERO; 2];
    let mut prod = vec![E::ZERO; c];
    let mut sa = vec![E::ZERO; c];
    let mut sb = vec![E::ZERO; c];
    for (q, &w) in eq_u.iter().enumerate() {
        let (a0, a1) = (&a[2 * q * c..][..c], &a[(2 * q + 1) * c..][..c]);
        let (b0, b1) = (&b[2 * q * c..][..c], &b[(2 * q + 1) * c..][..c]);
        mul_slice(a0, b0, &mut prod);
        let t0 = dot(e, &prod);
        for j in 0..c {
            sa[j] = a0[j] ^ a1[j];
            sb[j] = b0[j] ^ b1[j];
        }
        mul_slice(&sa, &sb, &mut prod);
        out[0] ^= w * t0;
        out[1] ^= w * dot(e, &prod);
    }
    out
}

/// Stored halves folded over their block pairs at `rho`.
fn fold_blocks<E: MulField>(v: &[E], rho: E, c: usize) -> Vec<E> {
    let mut out = vec![E::ZERO; v.len() / 2];
    for (q, block) in out.chunks_mut(c).enumerate() {
        fold_pair_slice(&v[2 * q * c..][..c], &v[(2 * q + 1) * c..][..c], rho, block);
    }
    out
}

/// Reduce claims on the roots of several forests over the same `2^n` columns, at one column
/// point, to a claim on each forest's leaves: its leaf point (the slot coordinates, lowest
/// first, then the columns') and its leaf table's value there.
pub(super) fn prove_forests<E: MulField>(
    forests: &[Forest<'_, E>],
    built: &[Built<E>],
    mut point: Vec<E>,
    claims: &[E],
    round_label: &[u8],
    children_label: &[u8],
    tx: &mut Tx<'_, E>,
) -> (BatchGkrProof<E>, Vec<(Vec<E>, E)>) {
    let n = point.len();
    let c = 1usize << n;
    let depths: Vec<usize> = forests.iter().map(Forest::depth).collect();
    let depth = depths.iter().copied().max().unwrap_or(0);
    let mut claims = claims.to_vec();
    let mut leaves: Vec<Option<(Vec<E>, E)>> = vec![None; forests.len()];
    let mut layers = Vec::with_capacity(depth);
    for l in 0..depth {
        let active: Vec<usize> = (0..forests.len()).filter(|&t| depths[t] > l).collect();
        let beta = tx.draw_challenge();
        let pows = powers(beta, forests.len());
        let d = l + n;
        debug_assert_eq!(point.len(), d);
        // The children of tree `t` have height `depths[t] - l - 1`.
        let height = |t: usize| depths[t] - l - 1;
        let e = eq_table(&point[l..]);
        let mut kids: Vec<Kids<E>> = active
            .iter()
            .map(|&t| {
                let h = height(t);
                if h <= 3 {
                    Kids::Virtual { prev: Vec::new() }
                } else {
                    // Parents `u < 2^l`: the even and the odd nodes of the level of height `h`.
                    let level = &built[t].lv[h - 4];
                    let mut a = vec![E::ZERO; c << l];
                    let mut b = vec![E::ZERO; c << l];
                    for u in 0..1usize << l {
                        a[u * c..(u + 1) * c].copy_from_slice(&level[2 * u * c..][..c]);
                        b[u * c..(u + 1) * c].copy_from_slice(&level[(2 * u + 1) * c..][..c]);
                    }
                    Kids::Stored { a, b }
                }
            })
            .collect();
        let mut scale = E::ONE;
        let mut reduced = active.iter().fold(E::ZERO, |acc, &t| acc ^ (pows[t] * claims[t]));
        let mut rounds = Vec::with_capacity(d);
        let mut y_star: Vec<E> = Vec::with_capacity(d);
        // The column rounds' weights, halved every round.
        let mut w_col: Vec<E> = Vec::new();
        for j in 0..d {
            assert!(point[j] != E::ZERO, "a zero coordinate");
            let (mut t0, mut t2) = (E::ZERO, E::ZERO);
            if j < l {
                // A node round: the blocks are the node bits above `j`.
                let eq_u = eq_table(&point[j + 1..l]);
                for (kid, &t) in kids.iter_mut().zip(&active) {
                    let h = height(t);
                    // A virtual tree's halves are written once its lookup round has its challenge.
                    if h <= 3 && j == 4 - h {
                        let written = match &*kid {
                            Kids::Virtual { prev } => {
                                let rho_prev = if j >= 2 { y_star[j - 2] } else { E::ZERO };
                                Some(write_halves(&forests[t], &built[t].sub, h, prev, rho_prev, y_star[j - 1], 2 * eq_u.len(), c))
                            }
                            Kids::Stored { .. } => None,
                        };
                        if let Some((a, b)) = written {
                            *kid = Kids::Stored { a, b };
                        }
                    }
                    let [x0, x2] = match kid {
                        Kids::Virtual { prev } => {
                            let rho = if j >= 1 { y_star[j - 1] } else { E::ZERO };
                            let mut keep = Vec::new();
                            let out = virtual_round(&forests[t], &built[t].sub, h, j, prev, rho, &eq_u, &e, &mut keep);
                            if !keep.is_empty() {
                                *prev = keep;
                            }
                            out
                        }
                        Kids::Stored { a, b } => {
                            if j >= 1 && a.len() > 2 * eq_u.len() * c {
                                *a = fold_blocks(a, y_star[j - 1], c);
                                *b = fold_blocks(b, y_star[j - 1], c);
                            }
                            stored_round(a, b, &eq_u, &e)
                        }
                    };
                    t0 ^= pows[t] * x0;
                    t2 ^= pows[t] * x2;
                }
            } else {
                // A column round: every tree's halves are one block.
                let i = j - l;
                w_col = if i == 0 { eq_table(&point[l + 1..]) } else { w_col.chunks_exact(2).map(|p| p[0] ^ p[1]).collect() };
                for (kid, &t) in kids.iter_mut().zip(&active) {
                    let h = height(t);
                    // A virtual tree whose lookup round was the last node round.
                    let written = match &*kid {
                        Kids::Virtual { prev } => {
                            debug_assert_eq!(l, 4 - h);
                            let rho_prev = if l >= 2 { y_star[l - 2] } else { E::ZERO };
                            Some(write_halves(&forests[t], &built[t].sub, h, prev, rho_prev, y_star[l - 1], 1, c))
                        }
                        Kids::Stored { .. } => None,
                    };
                    if let Some((a, b)) = written {
                        *kid = Kids::Stored { a, b };
                    }
                    let Kids::Stored { a, b } = kid else { unreachable!("written above") };
                    if j >= 1 && a.len() > 2 * w_col.len() {
                        let rho = y_star[j - 1];
                        if i == 0 {
                            *a = fold_blocks(a, rho, c);
                            *b = fold_blocks(b, rho, c);
                        } else {
                            let mut na = vec![E::ZERO; a.len() / 2];
                            let mut nb = vec![E::ZERO; b.len() / 2];
                            fold_slice(a, rho, &mut na);
                            fold_slice(b, rho, &mut nb);
                            (*a, *b) = (na, nb);
                        }
                    }
                    let [x0, x2] = weighted_pair_products(&w_col, a, b);
                    t0 ^= pows[t] * x0;
                    t2 ^= pows[t] * x2;
                }
            }
            let one_rho = E::ONE ^ point[j];
            let t_one = (reduced ^ (one_rho * t0)) * point[j].inverse();
            let t1 = t_one ^ t0 ^ t2;
            let msg = [scale * one_rho * t0, scale * ((one_rho * t2) ^ t1), scale * t2];
            let sent = tx.send(round_label, &msg);
            let r = tx.draw_challenge();
            rounds.push([sent[0], sent[1], sent[2]]);
            y_star.push(r);
            scale *= one_rho ^ r;
            reduced = t0 ^ (r * (t1 ^ (r * t2)));
        }
        // The children: the halves after the last round, folded at its challenge.
        let mut children = Vec::with_capacity(2 * active.len());
        for kid in &kids {
            let Kids::Stored { a, b } = kid else { unreachable!("a layer writes every tree's halves") };
            let fold = |v: &[E]| if d == 0 { v[0] } else { v[0] ^ (y_star[d - 1] * (v[0] ^ v[1])) };
            children.extend([fold(a), fold(b)]);
        }
        let sent = tx.send(children_label, &children);
        let lambda = tx.draw_challenge();
        point = core::iter::once(lambda).chain(y_star).collect();
        let mut pairs = Vec::with_capacity(active.len());
        for (i, &t) in active.iter().enumerate() {
            let (c0, c1) = (children[2 * i], children[2 * i + 1]);
            claims[t] = c0 ^ (lambda * (c0 ^ c1));
            pairs.push([sent[2 * i], sent[2 * i + 1]]);
            if depths[t] == l + 1 {
                leaves[t] = Some((point.clone(), claims[t]));
            }
        }
        layers.push(BatchLayer { rounds, children: pairs });
    }
    (BatchGkrProof { layers }, leaves.into_iter().map(|leaf| leaf.expect("every forest has a level")).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The same reduction from stored levels: every level `[node + nodes * column]`, plain rounds.
    fn prove_stored<E: MulField>(
        forests: &[Forest<'_, E>],
        mut point: Vec<E>,
        claims: &[E],
        round_label: &[u8],
        children_label: &[u8],
        tx: &mut Tx<'_, E>,
    ) -> (BatchGkrProof<E>, Vec<(Vec<E>, E)>, Vec<Vec<E>>) {
        let n = point.len();
        let c = 1usize << n;
        // `levels[t][k]`: the level of `2^k` nodes a column, node `u` of column `j` at `u + 2^k j`.
        let levels: Vec<Vec<Vec<E>>> = forests
            .iter()
            .map(|f| {
                let d = f.depth();
                let y = 1usize << d;
                let mut cur: Vec<E> = (0..y * c)
                    .map(|i| {
                        let (s, j) = (i % y, i / y);
                        if (f.words[s / 64][j] >> (s % 64)) & 1 == 1 { f.bases[s] } else { E::ONE }
                    })
                    .collect();
                let mut lv = vec![Vec::new(); d + 1];
                for k in (0..d).rev() {
                    let nodes = 1usize << k;
                    let next: Vec<E> = (0..nodes * c).map(|i| cur[2 * (i % nodes) + 2 * nodes * (i / nodes)] * cur[2 * (i % nodes) + 1 + 2 * nodes * (i / nodes)]).collect();
                    lv[k + 1] = cur;
                    cur = next;
                }
                lv[0] = cur;
                lv
            })
            .collect();
        let depths: Vec<usize> = forests.iter().map(Forest::depth).collect();
        let depth = depths.iter().copied().max().unwrap();
        let mut claims = claims.to_vec();
        let mut leaves: Vec<Option<(Vec<E>, E)>> = vec![None; forests.len()];
        let mut layers = Vec::new();
        for l in 0..depth {
            let active: Vec<usize> = (0..forests.len()).filter(|&t| depths[t] > l).collect();
            let beta = tx.draw_challenge();
            let pows = powers(beta, forests.len());
            let d = l + n;
            let nodes = 1usize << l;
            // `a[u + 2^l j]` is child `2 u` of column `j`.
            let mut halves: Vec<(Vec<E>, Vec<E>)> = active
                .iter()
                .map(|&t| {
                    let lv = &levels[t][l + 1];
                    let a = (0..nodes * c).map(|i| lv[2 * (i % nodes) + 2 * nodes * (i / nodes)]).collect();
                    let b = (0..nodes * c).map(|i| lv[2 * (i % nodes) + 1 + 2 * nodes * (i / nodes)]).collect();
                    (a, b)
                })
                .collect();
            let mut scale = E::ONE;
            let mut reduced = active.iter().fold(E::ZERO, |acc, &t| acc ^ (pows[t] * claims[t]));
            let mut rounds = Vec::new();
            let mut y_star = Vec::new();
            for j in 0..d {
                let w = eq_table(&point[j + 1..]);
                let (mut t0, mut t2) = (E::ZERO, E::ZERO);
                for ((a, b), &t) in halves.iter().zip(&active) {
                    for (p, &wp) in w.iter().enumerate() {
                        t0 ^= pows[t] * wp * a[2 * p] * b[2 * p];
                        t2 ^= pows[t] * wp * (a[2 * p] ^ a[2 * p + 1]) * (b[2 * p] ^ b[2 * p + 1]);
                    }
                }
                let one_rho = E::ONE ^ point[j];
                let t_one = (reduced ^ (one_rho * t0)) * point[j].inverse();
                let t1 = t_one ^ t0 ^ t2;
                let msg = [scale * one_rho * t0, scale * ((one_rho * t2) ^ t1), scale * t2];
                let sent = tx.send(round_label, &msg);
                let r = tx.draw_challenge();
                rounds.push([sent[0], sent[1], sent[2]]);
                y_star.push(r);
                scale *= one_rho ^ r;
                reduced = t0 ^ (r * (t1 ^ (r * t2)));
                for (a, b) in halves.iter_mut() {
                    *a = (0..a.len() / 2).map(|p| a[2 * p] ^ (r * (a[2 * p] ^ a[2 * p + 1]))).collect();
                    *b = (0..b.len() / 2).map(|p| b[2 * p] ^ (r * (b[2 * p] ^ b[2 * p + 1]))).collect();
                }
            }
            let children: Vec<E> = halves.iter().flat_map(|(a, b)| [a[0], b[0]]).collect();
            let sent = tx.send(children_label, &children);
            let lambda = tx.draw_challenge();
            point = core::iter::once(lambda).chain(y_star).collect();
            let mut pairs = Vec::new();
            for (i, &t) in active.iter().enumerate() {
                let (c0, c1) = (children[2 * i], children[2 * i + 1]);
                claims[t] = c0 ^ (lambda * (c0 ^ c1));
                pairs.push([sent[2 * i], sent[2 * i + 1]]);
                if depths[t] == l + 1 {
                    leaves[t] = Some((point.clone(), claims[t]));
                }
            }
            layers.push(BatchLayer { rounds, children: pairs });
        }
        let roots = levels.iter().map(|lv| lv[0].clone()).collect();
        (BatchGkrProof { layers }, leaves.into_iter().map(Option::unwrap).collect(), roots)
    }

    fn agrees<E: MulField>(n: usize, word_counts: &[usize], seed: u8) {
        let c = 1usize << n;
        let mut rng = XofRng::from_seed([seed; 32]);
        let data: Vec<Vec<Vec<u64>>> = word_counts.iter().map(|&w| (0..w).map(|_| (0..c).map(|_| rng.next_u64()).collect()).collect()).collect();
        let g2 = E::g_pow2();
        let forests: Vec<Forest<'_, E>> = data
            .iter()
            .map(|words| Forest {
                words: words.iter().map(Vec::as_slice).collect(),
                bases: (0..64 * words.len()).map(|s| if s % 7 == 3 { E::ONE } else { g2[(s * 5 + 1) % E::BITS] * g2[s % E::BITS] }).collect(),
            })
            .collect();
        let built: Vec<Built<E>> = forests.iter().map(|f| build_forest(f, n)).collect();
        let run = |stored: bool| {
            let mut t = BinTranscript::new(b"forest-test");
            let mut tx: Tx<'_, E> = Tx::plain(&mut t);
            let kappa = tx.draw_challenges(n);
            let ek = eq_table(&kappa);
            if stored {
                let (_, _, roots) = prove_stored(&forests, kappa.clone(), &vec![E::ZERO; forests.len()], LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, &mut Tx::plain(&mut BinTranscript::new(b"roots")));
                for (r, b) in roots.iter().zip(&built) {
                    assert_eq!(r.as_slice(), b.roots(), "the roots from the subset tables");
                }
                let claims: Vec<E> = roots.iter().map(|r| dot(&ek, r)).collect();
                let (proof, leaves, _) = prove_stored(&forests, kappa, &claims, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, &mut tx);
                (proof, leaves)
            } else {
                let claims: Vec<E> = built.iter().map(|b| dot(&ek, b.roots())).collect();
                prove_forests(&forests, &built, kappa, &claims, LABEL_TREES_ROUND, LABEL_TREES_CHILDREN, &mut tx)
            }
        };
        let (want, want_leaves) = run(true);
        let (got, got_leaves) = run(false);
        for (l, (g, w)) in got.layers.iter().zip(&want.layers).enumerate() {
            for (j, (gr, wr)) in g.rounds.iter().zip(&w.rounds).enumerate() {
                assert_eq!(gr, wr, "layer {l} round {j}");
            }
            assert_eq!(g.children, w.children, "layer {l} children");
        }
        assert_eq!(got.layers.len(), want.layers.len());
        assert!(got_leaves == want_leaves, "the leaf claims");
    }

    #[test]
    fn forest_messages_are_the_stored_levels() {
        agrees::<BinExt192>(3, &[4], 1);
        agrees::<BinExt192>(2, &[8, 4], 2);
        agrees::<BinExt>(1, &[4, 4], 3);
    }
}
