//! Fixed-coin diagnostic. The test derives masking shifts from public data only.
//! See docs/notes/p3-native-hiding.md for the exact conditioning and what is
//! outside the rank argument. This is not a proof verifier or a production
//! blinding test. It deliberately tests sufficient conditions that can fail.
//! The tests at the end run the real gate prover, wiring prover and stock
//! opening at a real packet's coins. They check that the opening sees the
//! table only through `high` and the first two fold groups, and that sampled
//! witness-free views are outputs of those code paths. One tape, no proof.
#[cfg(workshop_p3)]
use super::p3_native_trace;
#[cfg(not(workshop_p3))]
#[allow(dead_code)]
#[path = "p3_native_trace.rs"]
pub(super) mod p3_native_trace;
extern crate alloc;
use alloc::{vec, vec::Vec};
#[cfg(any(not(p3_salted), p3_privacy_test))]
use p3_keccak::Keccak256Hash;
#[cfg(any(not(p3_salted), p3_privacy_test))]
use p3_symmetric::CryptographicHasher;
#[path = "p3_native_hiding_tags.rs"]
mod tags;
use p3_binary_field::{Poly64 as K, Poly192 as F, TowerLevel};
use p3_native_trace::{Plan, Term};

const O: K = K::new(0);
const J: K = K::new(1);
const Z: F = F::new([O; 3]);
const I: F = F::new([J, O, O]);

fn eq(v: &[F]) -> Vec<F> {
    let mut t = vec![I];
    for &r in v {
        for i in 0..t.len() {
            let x = t[i] * r;
            t[i] += x;
            t.push(x);
        }
    }
    t
}

fn expand(v: &[F]) -> Vec<Vec<K>> {
    (0..3)
        .map(|j| v.iter().map(|f| f.coefficients()[j]).collect())
        .collect()
}

// Gauss–Jordan over Poly64; leaves the pivot-basis map for null vectors.
fn reduce(m: &mut [Vec<K>]) -> Vec<usize> {
    let end = m[0].len();
    reduce_upto(m, end)
}

// Gauss–Jordan with pivots in columns `0..end` only. The rows after the
// returned pivots are zero on those columns.
fn reduce_upto(m: &mut [Vec<K>], end: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    for h in 0..end {
        let k = pivots.len();
        let Some(sel) = (k..m.len()).find(|&i| m[i][h] != O) else {
            continue;
        };
        m.swap(k, sel);
        if m[k][h] != J {
            let inv = m[k][h].invert_or_zero();
            for x in &mut m[k][h..] {
                *x *= inv
            }
        }
        let col = m[k].clone();
        for (i, r) in m.iter_mut().enumerate() {
            if i == k || r[h] == O {
                continue;
            }
            let v = r[h];
            // The first 192 high rows are binary until mixed with field pivots.
            let pairs = r[h..].iter_mut().zip(&col[h..]);
            if v == J {
                for (a, &b) in pairs {
                    *a += b;
                }
            } else {
                for (a, &b) in pairs {
                    *a += b * v;
                }
            }
        }
        pivots.push(h);
        if k + 1 == m.len() {
            break;
        }
    }
    pivots
}

fn select(index: u32, vars: usize) -> Vec<K> {
    let x = (0..32)
        .filter(|j| index >> j & 1 != 0)
        .fold(O, |x, j| x + K::cantor_basis(j));
    let mut m = vec![J];
    let mut y = x;
    for _ in 0..vars {
        for i in 0..m.len() {
            m.push(m[i] * y)
        }
        y = y * y + y;
    }
    m
}

/// The sizes of one relation that the screen depends on. The committed
/// table is two shares of `table` words, of which the first `words` are the
/// logical words the wiring reads; the opening sees it as high positions
/// (the table word variables above the low block, then the share) times
/// blocks of `2^low` words, and the screen's low side is the WHIR folds over
/// a block.
pub(crate) struct Shape {
    /// Logical words of one share: the words the wiring reads.
    words: usize,
    /// Committed words of one share. Words from `words` on are read by no
    /// gate and opened at a claim point whose extra word coordinates are 0.
    table: usize,
    /// Word variables inside one low block.
    low: usize,
    /// Folds of the first WHIR group: one opened base row has `2^group` lanes.
    group: usize,
    /// Gate variables of the gate sumcheck.
    gates: usize,
    /// First word of the gate masks, three of every four words each.
    mask_at: usize,
    masks: usize,
    /// Kernel vectors D whose shifts D ⊗ E restore the wiring messages.
    vectors: usize,
}

/// S03: 2^16 words, two fold groups of 4 below the high positions.
pub(crate) const S03: Shape = Shape {
    words: 1 << 16,
    table: 1 << 16,
    low: 8,
    group: 4,
    gates: 22,
    mask_at: 65024,
    masks: 71,
    vectors: 1,
};

/// ExitP: 2^14 logical words in a committed table of 2^15 words per share,
/// one fold group of 6 below 1,024 high positions. The upper half of the
/// first share gives 256 free blocks. One kernel vector gives 57 × 64 =
/// 3,648 correction bits against 39 × 192 = 7,488 wiring bits; the screen
/// takes three, each one on the logical pairs (`upper_kernel`;
/// P3ExitGraph.lean, "Layout and the screen before release").
pub(crate) const EXIT: Shape = Shape {
    words: 1 << 14,
    table: 1 << 15,
    low: 6,
    group: 6,
    gates: 20,
    mask_at: 15872,
    masks: 65,
    vectors: 3,
};

impl Shape {
    /// Word variables of the wiring.
    fn word_vars(&self) -> usize {
        self.words.trailing_zeros() as usize
    }
    /// Wiring fields sent before the determined last pair: the selector
    /// coefficient, six bit pairs, then the word pairs except the last.
    fn fields(&self) -> usize {
        13 + 2 * (self.word_vars() - 1)
    }
    /// Word rounds of the wiring above the low block whose pairs are sent.
    fn tails(&self) -> usize {
        self.word_vars() - 1 - self.low
    }
    /// The opening's claim point, least significant coordinate first, from
    /// the wiring point `v`: the bit and word coordinates, a zero for each
    /// committed word variable the wiring does not read, then the share
    /// selector.
    fn claim(&self, v: &[F]) -> Vec<F> {
        let w = 6 + self.word_vars();
        let extra = (self.table / self.words).trailing_zeros() as usize;
        let mut p = v[..w].to_vec();
        p.extend(core::iter::repeat_n(Z, extra));
        p.push(v[w]);
        p
    }
    /// High variables: the table word variables above the low block and
    /// the share.
    fn high_vars(&self) -> usize {
        self.table.trailing_zeros() as usize + 1 - self.low
    }
    /// High positions of the first share; position `g + half` is block `g`
    /// of the second.
    fn half(&self) -> usize {
        1 << (self.high_vars() - 1)
    }
    /// The high coordinates of the claim point.
    fn high_point(&self, v: &[F]) -> Vec<F> {
        let p = self.claim(v)[6 + self.low..].to_vec();
        assert_eq!(p.len(), self.high_vars());
        p
    }
    fn width(&self) -> usize {
        3 * self.fields()
    }
    /// Lanes of one low block.
    fn block(&self) -> usize {
        1 << self.low
    }
}

/// The public coins of one packet the screen reads.
pub(crate) struct Tape {
    /// Gate coins u, gamma, eta, then the wiring point v with the share
    /// selector last.
    meta: Vec<F>,
    /// Each out-of-domain point the opening answers before the low side is
    /// folded, with the squarings that reach its first high variable.
    ood: Vec<(F, usize)>,
    /// High positions of the rows the opening returns before the low fold.
    selected: Vec<u32>,
    /// The low fold coins, least significant variable first.
    low: Vec<F>,
    /// Bits of the high Cantor domain the unopened rows sit on.
    depth: usize,
}

// The high positions times one low block. Each row is one high-coordinate
// factor of a public reading: the switching tensor, each out-of-domain
// reading and each row the opening returns before the low fold.
fn high(shape: &Shape, tape: &Tape) -> Vec<Vec<K>> {
    let v = &tape.meta[shape.gates + 2..];
    let h = eq(&shape.high_point(v));
    // Every K-coordinate of the switching tensor and of the bit opening.
    let mut m: Vec<Vec<K>> = (0..192)
        .map(|j| {
            h.iter()
                .map(|x| K::new(x.coefficients()[j / 64].to_bits() >> (j % 64) & 1))
                .collect()
        })
        .collect();
    for &(point, depth) in &tape.ood {
        let mut z = point;
        for _ in 0..depth {
            z = z * z;
        }
        let mut q = vec![];
        for _ in 0..shape.high_vars() {
            q.push(z);
            z = z * z;
        }
        m.extend(expand(&eq(&q)));
    }
    for &i in &tape.selected {
        m.push(select(i, shape.high_vars()))
    }
    m
}

// Direct pullback independent of the stencil reduction in p3_native_wire.
// No public constant occurs in a derivative.
// A stencil index and a gate-side address fit into four bytes.
// Only one low 64-bit tile is expanded at any time.
struct Sparse {
    offsets: Vec<usize>,
    terms: Vec<u32>,
    stencil: Vec<[F; 64]>,
    hi: Vec<F>,
    masks: Vec<[F; 64]>,
    mask_at: usize,
}
impl Sparse {
    fn mask(&self, i: usize) -> Option<&[F; 64]> {
        i.checked_sub(self.mask_at)
            .and_then(|j| self.masks.get(j))
    }
    fn cell(&self, i: usize) -> [F; 64] {
        if let Some(m) = self.mask(i) {
            return *m;
        }
        let mut out = [Z; 64];
        for &word in &self.terms[self.offsets[i]..self.offsets[i + 1]] {
            let st = &self.stencil[(word & 255) as usize];
            let m = self.hi[(word >> 8) as usize];
            for j in 0..64 {
                out[j] += m * st[j]
            }
        }
        out
    }
    // Adds cell `i` to a running sum: a mask word into `word`, gate terms
    // into `acc` by stencil. `finish` adds the stencil sums to `word`.
    fn accumulate(&self, i: usize, acc: &mut [F], word: &mut [F; 64]) {
        if let Some(m) = self.mask(i) {
            for (x, &y) in word.iter_mut().zip(m) {
                *x += y
            }
            return;
        }
        for &code in &self.terms[self.offsets[i]..self.offsets[i + 1]] {
            acc[(code & 255) as usize] += self.hi[(code >> 8) as usize];
        }
    }
    fn finish(&self, acc: &mut [F], word: &mut [F; 64]) {
        for (a, st) in acc.iter_mut().zip(&self.stencil) {
            if *a != Z {
                for (x, &y) in word.iter_mut().zip(st) {
                    *x += *a * y
                }
                *a = Z;
            }
        }
    }
    fn folded(&self, v: &[F]) -> Vec<F> {
        let low = eq(&v[..6]);
        let dot = |st: &[F; 64]| st.iter().zip(&low).fold(Z, |s, (&x, &y)| s + x * y);
        let first: Vec<_> = self.stencil.iter().map(dot).collect();
        (0..self.offsets.len() - 1)
            .map(|i| {
                if let Some(m) = self.mask(i) {
                    return dot(m);
                }
                self.terms[self.offsets[i]..self.offsets[i + 1]]
                    .iter()
                    .fold(Z, |s, &code| {
                        s + first[(code & 255) as usize] * self.hi[(code >> 8) as usize]
                    })
            })
            .collect()
    }
}

/// The gate sides of a relation, statement-free: `emit(gate, side, terms)`.
pub(crate) type Forms<'a> = &'a dyn Fn(&mut dyn FnMut(usize, usize, &[Term]));

fn wire_coefficients(shape: &Shape, forms: Forms, meta: &[F]) -> Sparse {
    let g = shape.gates;
    let (u, gamma, eta) = (&meta[..g], meta[g], meta[g + 1]);
    let lo = eq(&u[..6]);
    let hi = eq(&u[6..]);
    let mut offsets = vec![0usize; shape.words + 1];
    forms(&mut |_, _, terms| {
        for term in terms {
            offsets[term.word + 1] += 1
        }
    });
    for i in 1..offsets.len() {
        offsets[i] += offsets[i - 1]
    }
    let mut codes = vec![0u32; offsets[shape.words]];
    let mut pos = offsets.clone();
    let mut stencil = Vec::new();
    let mut table = [[255u8; 64]; 6];
    let powers = [I, gamma, gamma * gamma];

    forms(&mut |i, side, terms| {
        for &t in terms {
            let id = &mut table[t.tag as usize][t.arg as usize];
            if *id == 255 {
                *id = stencil.len() as u8;
                stencil.push(core::array::from_fn::<_, 64, _>(|b| {
                    // The term's shift applied to input bit b alone.
                    let x = Term { word: 0, ..t }.eval(&[1 << b]);
                    lo.iter()
                        .enumerate()
                        .filter(|(k, _)| x >> k & 1 == 1)
                        .fold(Z, |a, (_, &b)| a + b)
                }));
            }
            codes[pos[t.word]] = ((3 * i + side) as u32) << 8 | *id as u32;
            pos[t.word] += 1;
        }
    });
    let mut words = vec![[Z; 64]; 4 * shape.masks];
    let mut masks = vec![Z; shape.masks];
    masks[0] = u[0] * (I + u[0]);
    masks[1] = masks[0] * gamma;
    masks[2] = masks[1] * gamma;
    let mut suffix = eta;
    for i in (0..g).rev() {
        let start = if i == 0 { 3 } else { 5 + 3 * i };
        masks[start] = suffix;
        let mut p = u[i];
        for j in 1..if i == 0 { 5 } else { 3 } {
            p *= u[i];
            masks[start + j] = suffix * (p + u[i]);
        }
        suffix *= u[i];
    }
    for (i, x) in masks.into_iter().enumerate() {
        for j in 0..192 {
            let mut limb = [O; 3];
            limb[j / 64] = K::new(1 << (j % 64));
            words[4 * i + j / 64][j % 64] = F::new(limb) * x;
        }
    }
    Sparse {
        stencil,
        masks: words,
        terms: codes,
        offsets,
        hi: hi.into_iter().flat_map(|m| powers.map(|p| m * p)).collect(),
        mask_at: shape.mask_at,
    }
}

fn collapse(w: &[F], t: F) -> Vec<F> {
    w.chunks_exact(2)
        .map(|v| v[0] + (v[0] + v[1]) * t)
        .collect()
}

fn to_bits(x: F) -> [u64; 3] {
    x.coefficients().map(K::to_bits)
}

// The wiring coordinates transmitted before the final wire round (S03 43,
// ExitP 39), three Poly64 limbs each; a narrower relation leaves the tail
// zero. The 2 omitted coefficients follow from the preceding sum and the
// final witness reading as long as the 2 x 2 endpoint determinant is nonzero.
const NF: usize = 43;
const WIDTH: usize = 3 * NF;
type Col = [u64; WIDTH];

// S03's kernel vector: the last non-pivot column of the eliminated high
// system that is an entirely free block with an odd index. With h high
// variables and half = 2^(h-1), a vector supported on share pairs alone is
// P · (1 + W_(h-1)) on the high domain: zero at positions half..2·half
// whether or not they are opened. A free block g adds X_g, on those
// positions the product of W_k over the bits k of g, never zero; it repeats
// values when g is even (W_k is 2^k-to-one there for k > 0) and for odd g it
// is injective on every block of S03's 9 variables, Poly64 Cantor basis.
// The root check tests the vector it gets. `free` lists the free blocks in
// the order of the columns after the `half` pairs.
fn kernel_columns(
    piv: &[usize],
    free: &[usize],
    half: usize,
    width: usize,
    vectors: usize,
) -> Vec<usize> {
    (half..width)
        .rev()
        .filter(|&c| !piv.contains(&c) && free[c - half] % 2 == 1)
        .take(vectors)
        .collect()
}

fn kernel_row(a: &[Vec<K>], piv: &[usize], free: usize) -> Vec<K> {
    let mut d = vec![O; a[0].len()];
    d[free] = J;
    for (&p, row) in piv.iter().zip(a) {
        d[p] = row[free];
    }
    d
}

/// The kernel vectors the screen takes, over the high positions, and the
/// vector of their span whose evaluations over the high domain it checks.
pub(crate) struct Kernel {
    /// The tests that rebuild a packet's table from its corrections read the
    /// vectors themselves; the screen reads their parts.
    #[cfg_attr(not(test), allow(dead_code))]
    pub(crate) vectors: Vec<Vec<K>>,
    /// Each vector's parts on the logical blocks.
    pub(crate) parts: Vec<Vec<Part>>,
    pub(crate) entropy: Vec<K>,
    /// The column the report names.
    column: usize,
    /// The rank of the high rows on the share-pair and free-block columns.
    rank: usize,
}

// Public, fixed coefficients for the combinations the kernel takes.
fn constants(n: usize) -> Vec<K> {
    let mut s = 0x9e37_79b9_7f4a_7c15u64;
    (0..n)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            K::new(s)
        })
        .collect()
}

// Binary kernel vectors of `rows` (bit c of a row is its entry in column c
// of n): reduced echelon form with pivots taken from the last column down,
// then the vector of each of the `count` lowest non-pivot columns, with that
// column.
fn binary_kernel(mut rows: Vec<Vec<u64>>, n: usize, count: usize) -> Vec<(usize, Vec<bool>)> {
    let bit = |r: &[u64], c: usize| r[c / 64] >> (c % 64) & 1 == 1;
    let mut piv = Vec::new();
    for c in (0..n).rev() {
        let k = piv.len();
        let Some(s) = (k..rows.len()).find(|&i| bit(&rows[i], c)) else {
            continue;
        };
        rows.swap(k, s);
        let p = rows[k].clone();
        for (i, r) in rows.iter_mut().enumerate() {
            if i != k && bit(r, c) {
                for (x, y) in r.iter_mut().zip(&p) {
                    *x ^= y
                }
            }
        }
        piv.push(c);
    }
    (0..n)
        .filter(|c| !piv.contains(c))
        .take(count)
        .map(|f| {
            let mut w = vec![false; n];
            w[f] = true;
            for (&p, r) in piv.iter().zip(&rows) {
                w[p] = bit(r, f);
            }
            (f, w)
        })
        .collect()
}

/// The kernel vectors of a layout whose committed table has a word-free upper
/// half, as vectors over the columns of `restricted`, with their parts. The
/// switching rows vanish on that half, so its columns (the upper pairs and
/// the free blocks) absorb every high row they can; the rows left vanish
/// there and are binary or have their entries in small subfields, so their
/// binary coordinates on the logical pairs are a binary system. Kernel vector
/// `v` is `Σ_m c_vm w_m` on the logical pairs over `PER` binary kernel
/// vectors `w_m` of its own, with the upper columns solved from it: `PER`
/// parts, each the value `c_vm` on both shares of the blocks of `w_m`.
/// The wiring's word rounds above the low block see each part along one
/// field line. At the payment test's withdrawal (seed 198) three vectors of
/// 3 parts reach 6,336 of the 7,488 wiring bits, of 4 parts 6,912, and of 6
/// parts all of them.
/// The entropy vector combines all the binary vectors with fixed generic
/// coefficients and gives every upper column without a pivot a generic
/// value. Over the Cantor basis its evaluations at the first `2^k` domain
/// positions, `k ≤ 8`, read only the logical pairs below `2^k`. The binary
/// elimination takes its pivots from the last column down, so when they all
/// lie above `2^k` and the lowest free columns are `0, 1, 2, ...`, those
/// evaluations are `c₀ + c₁ x + c₂ W₁(x) + ...`: never zero and never
/// repeated. The root check tests the entropy vector at every position.
#[allow(clippy::type_complexity)]
fn upper_kernel(
    shape: &Shape,
    restricted: &[Vec<K>],
) -> Result<(Vec<Vec<K>>, Vec<Vec<Part>>, Vec<K>, usize), Error> {
    const PER: usize = 6;
    let logical = shape.words >> shape.low;
    let width = restricted[0].len();
    let upper = width - logical;
    let order: Vec<usize> = (logical..width).chain(0..logical).collect();
    let mut m: Vec<Vec<K>> = restricted
        .iter()
        .map(|r| order.iter().map(|&c| r[c]).collect())
        .collect();
    let piv = reduce_upto(&mut m, upper);
    let mut binary = Vec::new();
    for r in &m[piv.len()..] {
        for b in 0..64 {
            let mut row = vec![0u64; logical.div_ceil(64)];
            for (c, x) in r[upper..].iter().enumerate() {
                row[c / 64] |= (x.to_bits() >> b & 1) << (c % 64);
            }
            if row.iter().any(|&x| x != 0) {
                binary.push(row);
            }
        }
    }
    let ws = binary_kernel(binary, logical, PER * shape.vectors);
    if ws.len() != PER * shape.vectors {
        return Err(Error::HighRank);
    }
    // Solve the upper pivots from the logical values and the other upper
    // columns, then return to the column order of `restricted`.
    let solve = |low: &[K], rest: &[K]| {
        let mut x = rest.to_vec();
        x.extend_from_slice(low);
        for &p in &piv {
            x[p] = O;
        }
        for (row, &p) in m.iter().zip(&piv) {
            x[p] = row.iter().zip(&x).fold(O, |s, (&a, &b)| s + a * b);
        }
        let mut y = vec![O; width];
        for (&c, &v) in order.iter().zip(&x) {
            y[c] = v;
        }
        y
    };
    let c = constants(2 * ws.len() + upper);
    let combine = |coefficients: &[K], vectors: &[(usize, Vec<bool>)]| {
        let mut low = vec![O; logical];
        for ((_, w), &k) in vectors.iter().zip(coefficients) {
            for (x, &b) in low.iter_mut().zip(w) {
                if b {
                    *x += k
                }
            }
        }
        low
    };
    let zero = vec![O; upper];
    let mut vectors = Vec::new();
    let mut parts = Vec::new();
    for (w, k) in ws.chunks_exact(PER).zip(c.chunks_exact(PER)) {
        vectors.push(solve(&combine(k, w), &zero));
        parts.push(
            w.iter()
                .zip(k)
                .map(|((_, w), &a)| Part {
                    a,
                    b: a,
                    blocks: (0..logical).filter(|&g| w[g]).collect(),
                })
                .collect(),
        );
    }
    let entropy = solve(&combine(&c[ws.len()..], &ws), &c[2 * ws.len()..]);
    Ok((vectors, parts, entropy, ws[0].0))
}

// GF(2) reduced echelon form of `rows` (bit c of a row is column c), with
// pivots taken in the order `order` lists the columns. Returns the pivot
// column of each leading row.
fn binary_reduce(rows: &mut [Vec<u64>], order: &[usize]) -> Vec<usize> {
    let bit = |r: &[u64], c: usize| r[c / 64] >> (c % 64) & 1 == 1;
    let mut piv = Vec::new();
    for &c in order {
        let k = piv.len();
        let Some(s) = (k..rows.len()).find(|&i| bit(&rows[i], c)) else {
            continue;
        };
        rows.swap(k, s);
        let p = rows[k].clone();
        for (i, r) in rows.iter_mut().enumerate() {
            if i != k && bit(r, c) {
                for (x, y) in r.iter_mut().zip(&p) {
                    *x ^= y
                }
            }
        }
        piv.push(c);
    }
    piv
}

/// Kernel vectors for any layout, as vectors over the columns of
/// `restricted`, with their parts. A column is costly when it is the pair of
/// a logical block with a nonzero cell; the others (free blocks, the pairs of
/// free logical blocks, upper pairs) add nothing to a correction row. The
/// 192 switching rows are binary on every column: their binary kernel has a
/// generator for each non-pivot column (pivots taken on the costless columns
/// first, then on the costly ones from the last down). The generators with no
/// costly column are free; of the costly ones the screen takes the lowest
/// `k`. The other high rows (out-of-domain answers, query positions) are over
/// K: the kernel vectors are the K-combinations of the taken generators those
/// rows annihilate, solved on the free generators first. Every vector then
/// takes one part per costly generator, shared by all vectors: `k` is at least
/// `LINES`, the field lines the word rounds above the low block need, and at
/// least the rows the free generators leave plus the vectors. With a
/// word-free upper half the free generators are the upper columns and this is
/// `upper_kernel` with parts shared across the vectors; with free blocks
/// inside the logical table, as S03 has, the free generators may be none and
/// the costly ones answer every K-row.
#[allow(clippy::type_complexity)]
fn shared_kernel(
    shape: &Shape,
    restricted: &[Vec<K>],
    free: &[usize],
) -> Result<(Vec<Vec<K>>, Vec<Vec<Part>>, Vec<K>, usize), Error> {
    const SWITCHING: usize = 192;
    const LINES: usize = 18;
    let logical = shape.words >> shape.low;
    let width = restricted[0].len();
    let costly = |c: usize| c < logical && !free.contains(&c);
    let words = width.div_ceil(64);
    let mut rows: Vec<Vec<u64>> = restricted[..SWITCHING]
        .iter()
        .map(|r| {
            let mut b = vec![0u64; words];
            for (c, x) in r.iter().enumerate() {
                if *x == J {
                    b[c / 64] |= 1 << (c % 64);
                } else if *x != O {
                    return None;
                }
            }
            Some(b)
        })
        .collect::<Option<_>>()
        .ok_or(Error::HighRank)?;
    let order: Vec<usize> = (0..width)
        .filter(|&c| !costly(c))
        .chain((0..width).rev().filter(|&c| costly(c)))
        .collect();
    let piv = binary_reduce(&mut rows, &order);
    let bit = |r: &[u64], c: usize| r[c / 64] >> (c % 64) & 1 == 1;
    let generator = |f: usize| {
        let mut g = vec![false; width];
        g[f] = true;
        for (&p, r) in piv.iter().zip(&rows) {
            g[p] = bit(r, f);
        }
        g
    };
    let open: Vec<usize> = (0..width).filter(|c| !piv.contains(c)).collect();
    let mut gens: Vec<Vec<bool>> = Vec::new();
    let mut takes: Vec<Vec<bool>> = Vec::new();
    for &f in &open {
        let g = generator(f);
        if (0..width).any(|c| g[c] && costly(c)) {
            takes.push(g);
        } else {
            gens.push(g);
        }
    }
    let r = restricted.len() - SWITCHING;
    let k = LINES.max(r.saturating_sub(gens.len()) + shape.vectors) + 2;
    if takes.len() < k {
        return Err(Error::HighRank);
    }
    takes.truncate(k);
    let costless = gens.len();
    gens.extend(takes);
    // The K-rows on the generators, free generators first.
    let mut a: Vec<Vec<K>> = restricted[SWITCHING..]
        .iter()
        .map(|row| {
            gens.iter()
                .map(|g| row.iter().zip(g).fold(O, |s, (&x, &b)| if b { s + x } else { s }))
                .collect()
        })
        .collect();
    let apiv = if a.is_empty() { vec![] } else { reduce(&mut a) };
    let null = |j: usize| -> Vec<K> {
        if a.is_empty() {
            let mut e = vec![O; gens.len()];
            e[j] = J;
            e
        } else {
            kernel_row(&a, &apiv, j)
        }
    };
    let costly_open: Vec<usize> = (costless..gens.len()).filter(|j| !apiv.contains(j)).collect();
    if costly_open.len() < shape.vectors {
        return Err(Error::HighRank);
    }
    let c = constants(shape.vectors * costly_open.len() + gens.len());
    let flat = |t: &[K]| {
        let mut x = vec![O; width];
        for (g, &w) in gens.iter().zip(t) {
            if w != O {
                for (y, &b) in x.iter_mut().zip(g) {
                    if b {
                        *y += w
                    }
                }
            }
        }
        x
    };
    let mut columns = Vec::new();
    let mut parts = Vec::new();
    for v in 0..shape.vectors {
        let mut t = vec![O; gens.len()];
        for (&j, &w) in costly_open.iter().zip(&c[v * costly_open.len()..]) {
            for (x, y) in t.iter_mut().zip(null(j)) {
                *x += w * y;
            }
        }
        columns.push(flat(&t));
        parts.push(
            gens[costless..]
                .iter()
                .zip(&t[costless..])
                .filter(|(_, w)| **w != O)
                .map(|(g, &w)| Part {
                    a: w,
                    b: w,
                    blocks: (0..logical).filter(|&b| g[b] && costly(b)).collect(),
                })
                .collect(),
        );
    }
    let mut t = vec![O; gens.len()];
    let rest = &c[shape.vectors * costly_open.len()..];
    for (j, &w) in (0..gens.len()).filter(|j| !apiv.contains(j)).zip(rest) {
        for (x, y) in t.iter_mut().zip(null(j)) {
            *x += w * y;
        }
    }
    let entropy = flat(&t);
    let column = (0..width).find(|&c| gens[costless][c] && costly(c)).unwrap_or(0);
    Ok((columns, parts, entropy, column))
}

/// The kernel vectors the screen takes at one tape. `free` lists the free
/// blocks in the order of the columns after the `half` share pairs.
/// With `shared`, the construction `shared_kernel`, which a measurement runs
/// beside the deployed one at both relations' tapes.
pub(crate) fn kernel_with(
    shape: &Shape,
    high: &[Vec<K>],
    free: &[usize],
    shared: bool,
) -> Result<Kernel, Error> {
    let half = shape.half();
    // For the high recovery, arbitrary S blocks give columns
    // i XOR (i+half). X yields a further column i only for entirely
    // free blocks. Compare this map against all original columns.
    let restricted: Vec<Vec<K>> = high
        .iter()
        .map(|row| {
            (0..half)
                .map(|i| row[i] + row[half + i])
                .chain(free.iter().map(|&g| row[g]))
                .collect()
        })
        .collect();
    let mut matrix = restricted.clone();
    let piv = reduce(&mut matrix);
    if piv.len() != matrix.len() {
        return Err(Error::HighRank);
    }
    let (columns, parts, entropy, column) = if shared {
        shared_kernel(shape, &restricted, free)?
    } else if shape.table > shape.words {
        upper_kernel(shape, &restricted)?
    } else {
        let chosen = kernel_columns(&piv, free, half, matrix[0].len(), shape.vectors);
        if chosen.len() != shape.vectors {
            return Err(Error::HighRank);
        }
        let columns: Vec<_> = chosen.iter().map(|&f| kernel_row(&matrix, &piv, f)).collect();
        let entropy = columns[0].clone();
        (columns, vec![], entropy, chosen[0])
    };
    let positions = |x: &[K]| {
        let mut d = x[..half].to_vec();
        d.extend_from_slice(&x[..half]);
        for (&i, &t) in free.iter().zip(&x[half..]) {
            d[i] += t;
        }
        d
    };
    let vectors: Vec<_> = columns.iter().map(|x| positions(x)).collect();
    let entropy = positions(&entropy);
    let parts = if parts.is_empty() {
        vectors.iter().map(|d| self::parts(shape, d)).collect()
    } else {
        parts
    };
    for d in vectors.iter().chain([&entropy]) {
        if !high
            .iter()
            .all(|r| r.iter().zip(d).fold(O, |s, (&a, &b)| s + a * b) == O)
        {
            return Err(Error::HighRank);
        }
    }
    Ok(Kernel {
        vectors,
        parts,
        entropy,
        column,
        rank: piv.len(),
    })
}

/// One part of a kernel vector D on the logical blocks: the value `a` on
/// the first share and `b` on the second of each listed block. D on the
/// logical blocks is the sum of its parts. Every correction row is linear in
/// D and in the table, so a part's blocks are summed before anything that
/// depends on its value: the rows cost one cell sum per lane and part.
pub(crate) struct Part {
    a: K,
    b: K,
    blocks: Vec<usize>,
}

// D's parts by value: the logical blocks on which D is nonzero, grouped by
// its values on the two shares, in order of first appearance.
fn parts(shape: &Shape, d: &[K]) -> Vec<Part> {
    let mut out: Vec<Part> = Vec::new();
    for g in 0..shape.words >> shape.low {
        let (a, b) = (d[g], d[g + shape.half()]);
        if a == O && b == O {
            continue;
        }
        match out.iter_mut().find(|x| x.a == a && x.b == b) {
            Some(x) => x.blocks.push(g),
            None => out.push(Part {
                a,
                b,
                blocks: vec![g],
            }),
        }
    }
    out
}

// The word rounds are linear in the folded weights. For basis bit q,
// folding the two shares and six bit variables gives the same w[g,q]
// at all 256 low word positions in block g. Until word round eight
// the folds stay within a block, so sum over g before those folds.
// Later rounds share one high response times the low equality factor.
// Store one 256+128+...+2 triangle and 14 tail elements per basis bit.
struct WordResponses {
    triangles: Vec<Vec<Vec<F>>>,
    tails: Vec<Vec<[F; 2]>>,
    prefix: Vec<Vec<F>>,
    low: usize,
}

fn selected(mut bits: u64, weights: &[F]) -> F {
    let mut value = Z;
    while bits != 0 {
        value += weights[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    value
}

impl WordResponses {
    fn new(shape: &Shape, parts: &[Part], ws: &[Vec<F>], v: &[F], e: &[F]) -> Self {
        let low = shape.low;
        let tails = shape.tails();
        let share = v[6 + shape.word_vars()];
        let prefix = (0..=low).map(|i| eq(&v[6..6 + i])).collect();
        let high: Vec<_> = (0..tails).map(|i| eq(&v[6 + low..6 + low + i])).collect();
        // Each part's first-level weights and tail pairs, summed over its
        // blocks. Blocks past the wiring's words carry no weight.
        let sums: Vec<(Vec<F>, Vec<[F; 2]>)> = parts
            .iter()
            .map(|part| {
                let mut table = vec![Z; 1 << low];
                let mut tail = vec![[Z; 2]; tails];
                for &g in &part.blocks {
                    for (x, &y) in table.iter_mut().zip(&ws[0][g << low..]) {
                        *x += y
                    }
                    for k in 0..tails {
                        let bin = (g >> k) & !1;
                        let h = if k == 0 { I } else { high[k][g & ((1 << k) - 1)] };
                        let pair = &ws[low + k][bin..bin + 2];
                        if (g >> k) & 1 == 0 {
                            tail[k][0] += h * pair[0]
                        }
                        tail[k][1] += h * (pair[0] + pair[1]);
                    }
                }
                (table, tail)
            })
            .collect();
        let response = |q: usize| {
            let mut table = vec![Z; 1 << low];
            let mut tail = vec![[Z; 2]; tails];
            let shift = K::new(1 << q);
            for (part, (sum, pairs)) in parts.iter().zip(&sums) {
                let (a, b) = (part.a, part.b);
                let mut w = selected((a * shift).to_bits(), e);
                if a != b {
                    w += share * selected(((a + b) * shift).to_bits(), e);
                }
                for (x, &y) in table.iter_mut().zip(sum) {
                    if y != Z {
                        *x += w * y
                    }
                }
                for (t, p) in tail.iter_mut().zip(pairs) {
                    t[0] += w * p[0];
                    t[1] += w * p[1];
                }
            }
            let mut levels = vec![table];
            for k in 0..low - 1 {
                levels.push(collapse(&levels[k], v[6 + k]))
            }
            (levels, tail)
        };
        #[cfg(any(p3_cosets, all(workshop_p3, target_os = "wasi")))]
        let answers = dsig_field::par::map_range(64, 1, response).into_iter();
        #[cfg(not(any(p3_cosets, all(workshop_p3, target_os = "wasi"))))]
        let answers = (0..64).map(response);
        let (triangles, tails) = answers.unzip();
        Self {
            triangles,
            tails,
            prefix,
            low,
        }
    }

    fn write(&self, j: usize, q: usize, out: &mut Col) {
        let low = self.low;
        for k in 0..low + self.tails[q].len() {
            let terms = if k < low {
                let bin = (j >> k) & !1;
                let pair = &self.triangles[q][k][bin..bin + 2];
                [if j >> k & 1 == 0 { pair[0] } else { Z }, pair[0] + pair[1]]
            } else {
                self.tails[q][k - low]
            };
            let i = k.min(low);
            let scale = self.prefix[i][j & ((1 << i) - 1)];
            for (side, x) in terms.into_iter().enumerate() {
                let off = (13 + 2 * k + side) * 3;
                out[off..off + 3].copy_from_slice(&to_bits(if i == 0 { x } else { scale * x }));
            }
        }
    }
}

// The selector and six low rounds still read each sparse gate form.
fn make_rows(
    shape: &Shape,
    sparse: &Sparse,
    parts: &[Part],
    v: &[F],
    block: usize,
    prefix: &[Vec<F>],
    words: &WordResponses,
) -> Result<Vec<Col>, Error> {
    let lanes = 1 << shape.group;
    let mut rows = vec![[0; WIDTH]; lanes * 64];
    let mut acc = vec![Z; sparse.stencil.len()];
    for i in 4..lanes {
        let out = &mut rows[64 * i..][..64];
        for part in parts {
            let a = part.a;
            let mut word = [Z; 64];
            for &g in &part.blocks {
                let j = (g << shape.low) + block * lanes + i;
                if a != part.b {
                    if sparse.cell(j).iter().any(|&x| x != Z) {
                        return Err(Error::BadMaskColumn);
                    }
                    continue;
                }
                sparse.accumulate(j, &mut acc, &mut word);
            }
            sparse.finish(&mut acc, &mut word);
            if word.iter().all(|&x| x == Z) {
                continue;
            }
            let mut bits = [[Z; 13]; 64];
            for p in 0..64 {
                bits[p][0] = word[p]
            }
            for k in 0..6 {
                for p in 0..64 {
                    let bin = (p >> k) & !1;
                    let m = prefix[k][p & ((1 << k) - 1)];
                    if p >> k & 1 == 0 {
                        bits[p][1 + 2 * k] = m * word[bin];
                    }
                    bits[p][2 + 2 * k] = m * (word[bin] + word[bin + 1]);
                }
                for t in 0..(32 >> k) {
                    word[t] = word[2 * t] + v[k] * (word[2 * t] + word[2 * t + 1]);
                }
            }
            for (q, r) in out.iter_mut().enumerate() {
                let mut x = (a * K::new(1 << q)).to_bits();
                let mut u = [Z; 13];
                while x != 0 {
                    let k = x.trailing_zeros() as usize;
                    for h in 0..13 {
                        u[h] += bits[k][h];
                    }
                    x &= x - 1;
                }
                for h in 0..13 {
                    let w = to_bits(u[h]);
                    for k in 0..3 {
                        r[h * 3 + k] ^= w[k];
                    }
                }
            }
        }
        for (q, r) in out.iter_mut().enumerate() {
            words.write(lanes * block + i, q, r);
        }
    }
    Ok(rows)
}

fn add(a: &mut Col, b: &Col) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y
    }
}

fn filtered(
    shape: &Shape,
    parts: &[Part],
    ws: &[Vec<F>],
    v: &[F],
    first: &[Vec<K>],
    sparse: &Sparse,
) -> Result<Vec<Col>, Error> {
    // Omit four low lanes in each group to keep 256 independent
    // bits per unqueried base row. Leave the *whole* first fold fixed.
    let mut a: Vec<Vec<K>> = first.iter().map(|r| r[4..].to_vec()).collect();
    let piv = reduce(&mut a);
    if piv.len() != 3 {
        return Err(Error::FirstFold);
    }

    let prefix: Vec<_> = (0..7).map(|i| eq(&v[..i])).collect();
    let words = WordResponses::new(shape, parts, ws, v, &prefix[6]);
    crate::clock::mark("screen: word responses");
    let lanes = 1usize << shape.group;
    let groups = 1usize << (shape.low - shape.group);
    let block = |b: usize| -> Result<Vec<Col>, Error> {
        let mut out = Vec::with_capacity((lanes - 7) * 64);
        let raw = make_rows(shape, sparse, parts, v, b, &prefix, &words)?;
        crate::clock::mark("screen: make_rows");
        let off = 4;
        for i in 0..lanes - 4 {
            if piv.contains(&i) {
                continue;
            }
            for q in 0..64 {
                let mut r = raw[64 * (off + i) + q];
                for (k, &j) in piv.iter().enumerate() {
                    let mut x = (a[k][i] * K::new(1 << q)).to_bits();
                    while x != 0 {
                        add(&mut r, &raw[(off + j) * 64 + x.trailing_zeros() as usize]);
                        x &= x - 1;
                    }
                }
                out.push(r);
            }
        }
        Ok(out)
    };
    #[cfg(any(p3_cosets, all(workshop_p3, target_os = "wasi")))]
    let blocks = dsig_field::par::map_range(groups, 1, block).into_iter();
    #[cfg(not(any(p3_cosets, all(workshop_p3, target_os = "wasi"))))]
    let blocks = (0..groups).map(block);
    let mut out = Vec::with_capacity(groups * (lanes - 7) * 64);
    for part in blocks {
        out.extend(part?);
    }
    crate::clock::mark("screen: pivot lanes");
    Ok(out)
}
// 8 pivot bits at a time, table of all subsets of each pivot panel.
fn binary_rank(rows: &mut [Col], width: usize) -> usize {
    let mut rank = 0;
    let mut maps = vec![[0; WIDTH]; 256];
    for b in 0..width * 8 {
        let col = b / 8;
        let shift = (b % 8) * 8;
        let code = |a: &Col| ((a[col] >> shift) & 255) as usize;
        let mut found = [false; 256];
        let mut piv = [0usize; 8];
        let mut n = 0;
        for i in rank..rows.len() {
            let key = code(&rows[i]);
            if key == 0 || found[key] {
                continue;
            }
            for j in (1..256).filter(|&j| found[j]).collect::<Vec<_>>() {
                found[j ^ key] = true
            }
            found[key] = true;
            rows.swap(i, rank + n);
            piv[n] = key;
            n += 1;
            if n == 8 {
                break;
            }
        }
        let mut basis = vec![0usize];
        for k in 0..n {
            for j in 0..basis.len() {
                let old = basis[j];
                let new = old ^ piv[k];
                maps[new] = maps[old];
                add(&mut maps[new], &rows[rank + k]);
                basis.push(new);
            }
        }
        rank += n;
        for row in &mut rows[rank..] {
            let x = code(row);
            if x != 0 {
                for (b, &v) in row[col..].iter_mut().zip(&maps[x][col..]) {
                    *b ^= v
                }
            }
        }
    }
    rank
}

// The same D must leave enough room at unopened leaves. Relative
// to the conditioning used above, every unobserved high point has
// a nonzero and distinct evaluation of D on the Cantor domain.
// This checks individual row entropy, not a random-oracle reduction.
fn test_extra(d: &[K], selected: &[u32], depth: usize) -> Result<(), Error> {
    let n = 1usize << depth;
    let mut table = evaluations(d, depth);
    let mut known = vec![false; n];
    for &i in selected {
        known[i as usize] = true;
    }
    let mut n = 0;
    for (i, k) in known.iter().enumerate() {
        let x = table[i];
        if *k == (x != O) {
            return Err(Error::BadRoot {
                position: i,
                opened: *k,
            });
        }
        if !*k {
            table[n] = x;
            n += 1;
        }
    }
    table[..n].sort_unstable_by_key(|x| x.to_bits());
    if table[..n].windows(2).any(|w| w[0] == w[1]) {
        return Err(Error::RepeatedScale);
    }
    Ok(())
}

// D's evaluations at the first `2^depth` positions of the Cantor domain.
fn evaluations(d: &[K], depth: usize) -> Vec<K> {
    let n = 1usize << depth;
    #[cfg(p3_cosets)]
    {
        use p3_binary_dft::{AdditiveNtt, LchNtt};
        use p3_matrix::dense::RowMajorMatrix;
        let message = RowMajorMatrix::new_col(d.to_vec());
        assert!(d.len().is_power_of_two() && d.len() <= n);
        LchNtt::<K>::default()
            .ntt_batch_borrowed(message.as_view(), depth - d.len().ilog2() as usize)
            .values
    }
    #[cfg(not(p3_cosets))]
    {
        let mut table = vec![O; n];
        table[..d.len()].copy_from_slice(d);
        let mut x = vec![O; n];
        for i in 1..n {
            x[i] = x[i & (i - 1)] + K::cantor_basis(i.trailing_zeros() as usize);
        }
        for k in (0..depth).rev() {
            let step = 1usize << k;
            for j in (0..n).step_by(step * 2) {
                let r = x[j >> k];
                for i in j..j + step {
                    let b = table[i + step];
                    table[i] += b * r;
                    let a = table[i];
                    table[i + step] += a;
                }
            }
        }
        table
    }
}
#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Plan,
    Profile,
    Binding,
    Length,
    MaskOverlap,
    GateChallenge,
    FirstFold,
    LowRank,
    HighRank,
    Endpoint,
    /// D at a domain position of the opened tree: nonzero where the opening
    /// returned the row, or zero where it did not.
    BadRoot {
        position: usize,
        opened: bool,
    },
    RepeatedScale,
    BadMaskColumn,
    /// The correction rows span `rank` of the wiring's bits.
    WireRank {
        rank: usize,
    },
}

#[derive(Debug)]
pub struct Report {
    pub high_rank: usize,
    pub wire_rank: usize,
    pub vector: usize,
    pub high_positions: usize,
    /// Parts summed over the kernel vectors: one cell sum per lane each.
    pub parts: usize,
}

/// The screen at one tape: `forms` are the relation's gate sides and `used`
/// marks the logical words they read.
pub(crate) fn rank(
    shape: &Shape,
    forms: Forms,
    used: Vec<bool>,
    tape: &Tape,
) -> Result<Report, Error> {
    rank_with(shape, forms, used, tape, false)
}

/// `rank`, or with `shared` the same screen over `shared_kernel`'s vectors.
pub(crate) fn rank_with(
    shape: &Shape,
    forms: Forms,
    mut used: Vec<bool>,
    tape: &Tape,
    shared: bool,
) -> Result<Report, Error> {
    let block = shape.block();
    used.resize(shape.table, false);
    for i in 0..shape.masks {
        for j in 0..3 {
            let h = shape.mask_at + 4 * i + j;
            if used[h] {
                return Err(Error::MaskOverlap);
            }
            used[h] = true;
        }
    }
    let m = &tape.meta;
    let v = &m[shape.gates + 2..];
    if m[0] == Z || m[0] == I {
        return Err(Error::GateChallenge);
    }
    let high = high(shape, tape);
    crate::clock::mark("screen: high rows");
    let free: Vec<_> = used
        .chunks_exact(block)
        .enumerate()
        .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
        .collect();
    // For the low recovery, the projection must be onto in *every*
    // X block on the free words alone. Equivalently we can preserve the
    // complete folded polynomial after the low side.
    let low = expand(&eq(&tape.low));
    let mut min = 3;
    for b in used.chunks_exact(block) {
        let mut a: Vec<Vec<_>> = low
            .iter()
            .map(|w| {
                w.iter()
                    .enumerate()
                    .filter_map(|(j, &x)| (!b[j]).then_some(x))
                    .collect()
            })
            .collect();
        min = min.min(reduce(&mut a).len())
    }
    if min != 3 {
        return Err(Error::LowRank);
    }
    crate::clock::mark("screen: low side");
    let kernel = kernel_with(shape, &high, &free, shared)?;
    crate::clock::mark("screen: kernel vectors");
    let sparse = wire_coefficients(shape, forms, m);
    let words = shape.word_vars();
    let mut ws = vec![sparse.folded(v)];
    for i in 0..words {
        ws.push(collapse(&ws[i], v[6 + i]));
    }
    let last = v[5 + words];
    if last * ws[words - 1][0] + (I + last) * ws[words - 1][1] == Z {
        return Err(Error::Endpoint);
    }
    crate::clock::mark("screen: wiring weights");
    test_extra(&kernel.entropy, &tape.selected, tape.depth)?;
    crate::clock::mark("screen: roots on the domain");
    let first = expand(&eq(&tape.low[..shape.group]));
    let mut basis = Vec::new();
    for parts in &kernel.parts {
        basis.extend(filtered(shape, parts, &ws, v, &first, &sparse)?);
    }
    let wire_rank = binary_rank(&mut basis, shape.width());
    crate::clock::mark("screen: binary rank");
    if wire_rank != shape.width() * 64 {
        return Err(Error::WireRank { rank: wire_rank });
    }
    Ok(Report {
        high_rank: kernel.rank,
        wire_rank,
        vector: kernel.column,
        high_positions: 1 << tape.depth,
        parts: kernel.parts.iter().map(Vec::len).sum(),
    })
}

/// For each block of `2^low` words, the rank over K of a `low`-fold at
/// `coins` restricted to the block's words that `used` does not mark: the
/// screen's low side needs 3 in every block.
#[cfg(test)]
pub(crate) fn low_ranks(used: &[bool], low: usize, coins: &[F]) -> Vec<usize> {
    let rows = expand(&eq(&coins[..low]));
    used.chunks_exact(1 << low)
        .map(|b| {
            let mut a: Vec<Vec<K>> = rows
                .iter()
                .map(|w| w.iter().zip(b).filter(|(_, u)| !**u).map(|(&x, _)| x).collect())
                .collect();
            if a[0].is_empty() { 0 } else { reduce(&mut a).len() }
        })
        .collect()
}

/// The high side of the screen at one tape, row group by row group: for the
/// switching rows alone, then with the out-of-domain rows, then with the
/// opened positions, the number of rows and the rank on the share-pair and
/// free-block columns; and the number of free blocks.
#[cfg(test)]
pub(crate) fn high_ranks(shape: &Shape, mut used: Vec<bool>, tape: &Tape) -> String {
    used.resize(shape.table, false);
    for i in 0..shape.masks {
        for j in 0..3 {
            used[shape.mask_at + 4 * i + j] = true;
        }
    }
    let free: Vec<_> = used
        .chunks_exact(shape.block())
        .enumerate()
        .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
        .collect();
    let half = shape.half();
    let rows: Vec<Vec<K>> = high(shape, tape)
        .iter()
        .map(|row| {
            (0..half)
                .map(|i| row[i] + row[half + i])
                .chain(free.iter().map(|&g| row[g]))
                .collect()
        })
        .collect();
    let ends = [192, 192 + 3 * tape.ood.len(), rows.len()];
    let ranks: Vec<_> = ends
        .iter()
        .map(|&n| (n, reduce(&mut rows[..n].to_vec()).len()))
        .collect();
    format!(
        "free blocks {}, columns {}, (rows, rank) {ranks:?}, selected {}",
        free.len(),
        half + free.len(),
        tape.selected.len()
    )
}

fn field(b: &[u8]) -> F {
    F::new(core::array::from_fn(|j| {
        K::from_le_bytes(core::array::from_fn(|i| b[8 * j + i]))
    }))
}

#[cfg(any(not(p3_salted), p3_privacy_test))]
fn hash(b: &[u8]) -> [u8; 32] {
    Keccak256Hash.hash_slice(b)
}

fn squeeze(
    h: &mut Vec<u8>,
    data: &[&[u8]],
    count: usize,
    n: usize,
    width: usize,
    fields: &mut Vec<F>,
    indices: &mut Vec<u32>,
) {
    for chunk in data {
        h.extend_from_slice(chunk);
    }
    let mut stream = vec![];
    while stream.len() < 8 * n + 24 * count {
        #[cfg(not(p3_salted))]
        {
            *h = hash(h).to_vec();
        }
        #[cfg(p3_salted)]
        {
            *h = super::salted::digest::<2>(h).to_vec();
        }
        stream.extend(h.iter().rev().copied());
    }
    let words: Vec<u64> = stream[..8 * n]
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
        .collect();
    indices.extend(stratify(n, width, &words));
    let cursor = 8 * n;
    fields.extend(
        stream[cursor..cursor + count * 24]
            .chunks_exact(24)
            .map(field),
    );
}

pub(super) fn transcript(
    plan: &[u8],
    program: &[u8],
    statement: &[u8],
    proof: &[u8],
    rate: usize,
    folded: bool,
) -> Result<(Vec<F>, Vec<F>, Vec<u32>, usize, usize), Error> {
    let (sizes, whir) = match rate {
        5 => ([43, 31, 22], tags::WHIR5),
        8 => ([27, 22, 17], tags::WHIR8),
        _ => return Err(Error::Profile),
    };
    let heights = [13 + rate, 11 + rate, 10 + rate];
    let salt_bytes = if cfg!(p3_salted) {
        64 * sizes.iter().sum::<usize>()
    } else {
        0
    };
    let offset = salt_bytes
        + 6096
        + if folded { 3624 } else { 0 }
        + sizes[0] * 128
        + (sizes[1] + sizes[2]) * 384;
    if statement.len() != 352
        || program.len() != 32
        || proof.len() < offset
        || proof.len() > offset + 32 * 2048
        || !(proof.len() - offset).is_multiple_of(32)
    {
        return Err(Error::Length);
    }
    #[cfg(not(p3_salted))]
    let expected = {
        let mut key = [0u8; 65];
        let tag = b"DREGG/P3/NATIVE/v1";
        key[..tag.len()].copy_from_slice(tag);
        key[32..64].copy_from_slice(&hash(plan));
        key[64] = rate as u8 | if folded { 128 } else { 0 };
        hash(&key)
    };
    #[cfg(p3_salted)]
    let expected = super::salted::program(plan, rate);
    if expected != program {
        return Err(Error::Binding);
    }
    let init = [program, statement, &proof[..32]].concat();
    #[cfg(not(p3_salted))]
    let mut h = hash(&init);
    #[cfg(p3_salted)]
    let mut h = super::salted::digest::<4>(&init);
    let mut at = 32;
    let mut draw = |n: usize| {
        let end = at + n * 24;
        let bytes = [&h[..], &proof[at..end]].concat();
        #[cfg(not(p3_salted))]
        {
            h = hash(&bytes);
        }
        #[cfg(p3_salted)]
        {
            h = super::salted::digest::<5>(&bytes);
        }
        at = end;
        field(&h)
    };
    for _ in 0..22 {
        let _ = draw(0);
    }
    let mut m: Vec<_> = (0..22).map(|i| draw(if i == 0 { 5 } else { 3 })).collect();
    m.push(draw(3));
    m.push(draw(0));
    let selector = draw(1);
    for _ in 0..22 {
        m.push(draw(2));
    }
    m.push(selector);
    let bytes = |x: &F| {
        x.coefficients()
            .into_iter()
            .flat_map(|k| k.to_bits().to_le_bytes())
    };
    let point: Vec<_> = m[30..].iter().rev().flat_map(bytes).collect();
    let lo: Vec<_> = eq(&m[24..30]).iter().flat_map(bytes).collect();
    let wire = &proof[2840..6096];
    let mut draws = vec![];
    let mut indices = vec![];
    #[cfg(not(p3_salted))]
    let mut h = vec![];
    #[cfg(p3_salted)]
    let mut h = [program, statement].concat();
    let mut sample = |msg: &[&[u8]], count: usize, n: usize, width: usize| {
        squeeze(&mut h, msg, count, n, width, &mut draws, &mut indices)
    };
    sample(
        &[
            tags::COMMIT,
            &proof[..32],
            tags::CLAIMS,
            &point,
            &lo,
            &wire[..1536],
        ],
        9,
        0,
        0,
    );
    sample(&[tags::OOD], 1, 0, 0);
    sample(&[&wire[1536..1560], whir], 1, 0, 0);
    let mut at = 1560;
    for i in 0..4 {
        for j in 0..(if i == 3 { 5 } else { 4 }) {
            let tag = if j > 0 {
                &[][..]
            } else if i == 3 {
                tags::LAST
            } else {
                tags::QUAD
            };
            sample(&[tag, &wire[at..at + 48]], 1, 0, 0);
            at += 48;
        }
        if i < 2 {
            sample(&[&wire[at..at + 32]], 1, 0, 0);
            at += 32;
            sample(&[&wire[at..at + 24]], 1, sizes[i], heights[i]);
            at += 24;
        } else if i == 2 {
            sample(&[&wire[at..at + 768]], 0, sizes[i], heights[i]);
            at += 768;
        }
    }
    if at != wire.len() || draws.len() != 32 || indices.len() != sizes.iter().sum::<usize>() {
        return Err(Error::Length);
    }
    // Compute the exact frontier sizes. Rank testing alone does not
    // authenticate any row or sibling.
    let mut take = 0;
    let mut expected = offset;
    for (n, depth) in sizes.into_iter().zip(heights) {
        let mut x = indices[take..take + n].to_vec();
        take += n;
        x.sort_unstable();
        x.dedup();
        for _ in 0..depth {
            let count = x.len();
            for j in &mut x {
                *j >>= 1
            }
            x.dedup();
            expected += 32 * (2 * x.len() - count);
        }
    }
    if proof.len() != expected {
        return Err(Error::Length);
    }
    Ok((m, draws, indices, sizes[0], sizes[1]))
}

/// Before releasing an already self-verified packet, screen this
/// externally fixed challenge tape. This is not a proof verifier.
/// Feed the raw bytes before any transport marker. Discard a refusal.
pub fn prepublication(
    plan: &[u8],
    program: &[u8],
    statement: &[u8],
    proof: &[u8],
    rate: usize,
    folded: bool,
) -> Result<Report, Error> {
    let parsed = Plan::parse(plan).map_err(|_| Error::Plan)?;
    let (m, d, i, n0, n1) = transcript(plan, program, statement, proof, rate, folded)?;
    s03_rank(&parsed, &s03_tape(m, &d, &i, n0, n1))
}

/// Query positions from the challenger's index words, in WHIR's order:
/// groups of 2^k positions, largest first, the group number in the high bits.
fn stratify(n: usize, width: usize, words: &[u64]) -> Vec<u32> {
    let mut words = words.iter();
    let mut out = Vec::with_capacity(n);
    for k in (0..6).rev() {
        if n >> k & 1 == 0 {
            continue;
        }
        let bits = width - k;
        for i in 0..1u32 << k {
            let x = *words.next().expect("one index word per query");
            out.push((i << bits) | (x as u32 & ((1 << bits) - 1)));
        }
    }
    out
}

/// S03's coins: the two out-of-domain points, squared past the 8 low
/// variables and past the second group's 4; the first tree's positions
/// shifted past the second fold group and the second tree's positions; the
/// 8 low fold coins.
fn s03_tape(meta: Vec<F>, draws: &[F], indices: &[u32], n0: usize, n1: usize) -> Tape {
    let mut selected: Vec<u32> = indices[..n0]
        .iter()
        .map(|i| i >> 4)
        .chain(indices[n0..n0 + n1].iter().copied())
        .collect();
    selected.sort_unstable();
    selected.dedup();
    Tape {
        meta,
        ood: vec![(draws[9], 8), (draws[15], 4)],
        selected,
        low: draws[11..15].iter().chain(&draws[17..21]).copied().collect(),
        depth: if n0 == 43 { 16 } else { 19 },
    }
}

fn s03_rank(plan: &Plan, tape: &Tape) -> Result<Report, Error> {
    let forms = |emit: &mut dyn FnMut(usize, usize, &[Term])| {
        plan.forms(&[0; 44], |i, side, _, terms| emit(i, side, terms))
    };
    rank(&S03, &forms, plan.used_words(), tape)
}

/// ExitP's coins, read from the verifier's recorded challenger: `draws` are
/// its 29 field draws and `index_words` the raw words of the first tree's 27
/// queries (`p3_native_ring::extract`). The tree's index width is 18 bits
/// (16 packed variables, rate 8, 64-lane rows). One out-of-domain point,
/// squared past the 6 low variables; the 6 first-group fold coins.
pub(crate) fn exit_tape(meta: Vec<F>, draws: &[u8], index_words: &[u64]) -> Result<Tape, Error> {
    if draws.len() != 29 * 24 || index_words.len() < 27 || meta.len() != EXIT.gates + 23 {
        return Err(Error::Length);
    }
    let draws: Vec<F> = draws.chunks_exact(24).map(field).collect();
    let mut selected = stratify(27, 18, &index_words[..27]);
    selected.sort_unstable();
    selected.dedup();
    Ok(Tape {
        meta,
        ood: vec![(draws[9], EXIT.low)],
        selected,
        low: draws[11..11 + EXIT.group].to_vec(),
        depth: 18,
    })
}

/// The two measurements of the screen at one released packet, for any
/// relation with a `Shape`: the real gate prover, wiring prover and stock
/// opening run again at that packet's own coins. One tape, no proof.
#[cfg(all(test, workshop_p3, p3_salted, p3_folded, p3_rate8))]
pub(crate) mod measured {
    use super::super::{hash as keccak, round};
    use super::*;

    // A basis of the null space of the given rows.
    fn kernel(mut rows: Vec<Vec<K>>) -> Vec<Vec<K>> {
        let piv = reduce(&mut rows);
        (0..rows[0].len())
            .filter(|f| !piv.contains(f))
            .map(|f| kernel_row(&rows, &piv, f))
            .collect()
    }
    fn dot(x: &[K], y: &[K]) -> K {
        assert_eq!(x.len(), y.len());
        x.iter().zip(y).fold(O, |s, (&a, &b)| s + a * b)
    }
    // One high-coordinate factor applied to every block of a table.
    fn measure(row: &[K], z: &[K]) -> Vec<K> {
        let l = z.len() / row.len();
        assert_eq!(z.len(), row.len() * l);
        let mut out = vec![O; l];
        for (&f, b) in row.iter().zip(z.chunks_exact(l)) {
            if f != O {
                for (x, &y) in out.iter_mut().zip(b) {
                    *x += y * f;
                }
            }
        }
        out
    }
    // The bit reading of a table at a point, least significant coordinate first.
    fn read<T: Copy + Into<u64>>(table: &[T], v: &[F]) -> F {
        let low = eq(&v[..6]);
        table.iter().zip(eq(&v[6..])).fold(Z, |s, (&word, h)| {
            let word: u64 = word.into();
            let bits = (0..64).filter(|b| word >> b & 1 == 1);
            s + h * bits.fold(Z, |z, b| z + low[b])
        })
    }

    pub(crate) type Round<'a> = &'a mut dyn FnMut(&[F]) -> F;

    /// The real prover paths of one relation, each run at coins the caller
    /// supplies through `round`.
    pub(crate) trait Paths {
        /// The gate prover on a logical table with these gate masks; it sends
        /// the round coefficients through `round` and returns the three
        /// endpoint readings.
        fn gates(&self, logical: &[u64], r: &[F], masks: &[F], round: Round) -> [F; 3];
        /// The wiring prover on the committed shares; returns the reading.
        fn wire(&self, shares: &[u64], u: &[F], gamma: F, eta: F, round: Round) -> F;
        /// The wiring system's constant and weight at a point of the bit and
        /// word variables.
        fn terminal(&self, u: &[F], gamma: F, eta: F, point: &[F]) -> (F, F);
        /// The stock opening of other shares at the released packet's own
        /// coins: the field elements it sends and the rows it opens.
        fn open(&self, shares: &[u64], value: F, salts: u8) -> Vec<u8>;
        /// The relation's gate sides, statement-free.
        fn forms(&self, emit: &mut dyn FnMut(usize, usize, &[Term]));
    }

    /// One released packet of a relation, its complete public tape and the
    /// prover's own committed table, so its prover paths can run again at
    /// the same coins.
    pub(crate) struct Fixed<P> {
        pub(crate) shape: &'static Shape,
        pub(crate) paths: P,
        /// Gate coins u, gamma, eta, then the wiring point with the share
        /// selector last.
        pub(crate) meta: Vec<F>,
        /// The gate sumcheck's point.
        pub(crate) r: Vec<F>,
        pub(crate) tape: Tape,
        /// The committed shares of the released packet, `shape.table` words
        /// each.
        pub(crate) table: Vec<u64>,
        /// The witness's logical words, every other committed word and the
        /// second share zero.
        pub(crate) witness: Vec<u64>,
        /// The logical words the gate sides read.
        pub(crate) used: Vec<bool>,
        /// The packet's gate fields, wiring fields and reading, in order.
        pub(crate) fields: Vec<F>,
        pub(crate) value: F,
        /// The released opening's field elements and opened rows.
        pub(crate) algebra: Vec<u8>,
    }

    /// What a sampler with no witness emits at a tape: uniform gate fields,
    /// uniform free wiring fields, a uniform table, and what follows.
    struct View {
        gates: Vec<F>,
        wire: Vec<F>,
        table: Vec<u64>,
        value: F,
    }

    impl<P: Paths> Fixed<P> {
        fn v(&self) -> &[F] {
            &self.meta[self.shape.gates + 2..]
        }
        fn high(&self) -> Vec<Vec<K>> {
            high(self.shape, &self.tape)
        }
        fn folds(&self) -> &[F] {
            &self.tape.low
        }
        fn logical(&self, shares: &[u64]) -> Vec<u64> {
            let (n, t) = (self.shape.words, self.shape.table);
            (0..n).map(|i| shares[i] ^ shares[i + t]).collect()
        }
        /// The real wiring prover at this packet's coins.
        fn wire(&self, table: &[u64]) -> (Vec<F>, F) {
            let g = self.shape.gates;
            let v = self.v();
            let selector = 6 + self.shape.word_vars();
            let mut msgs = vec![];
            let mut coins = core::iter::once(v[selector]).chain(v[..selector].iter().copied());
            let (u, gamma, eta) = (&self.meta[..g], self.meta[g], self.meta[g + 1]);
            let reading = self.paths.wire(table, u, gamma, eta, &mut |msg| {
                msgs.extend_from_slice(msg);
                coins.next().unwrap()
            });
            assert_eq!(coins.next(), None);
            (msgs, reading)
        }
        /// The real gate prover at this packet's coins: the round
        /// coefficients, then the three endpoint readings.
        fn gates(&self, logical: &[u64], masks: &[F]) -> Vec<F> {
            let mut msgs = vec![];
            let mut coins = self.meta.iter();
            let abc = self.paths.gates(logical, &self.r, masks, &mut |msg| {
                msgs.extend_from_slice(msg);
                *coins.next().unwrap()
            });
            msgs.extend(abc);
            msgs
        }
        // The final wiring pair follows from the gate fields, the free
        // wiring fields and the reading by an invertible 2 x 2 system.
        fn last(&self, g: &[F], w: &[F], value: F) -> [F; 2] {
            let n = self.shape.gates;
            let (u, gamma, eta, v) = (&self.meta[..n], self.meta[n], self.meta[n + 1], self.v());
            let mut s = Z;
            let mut at = 0;
            for (i, &x) in u.iter().enumerate() {
                let end = at + if i == 0 { 5 } else { 3 };
                s = round(s, &g[at..end], x);
                at = end;
            }
            let (a, b, c) = (g[at], g[at + 1], g[at + 2]);
            let weight = self.r.iter().zip(u).fold(I, |z, (&x, &y)| z * (I + x + y));
            let projected = a + gamma * (b + gamma * c) + eta * (s + weight * (a * b + c));
            let selector = 6 + self.shape.word_vars();
            let mut sum = w[0] + v[selector] * projected;
            let mut scale = v[selector];
            for (i, msg) in w[1..].chunks_exact(2).enumerate() {
                sum = round(sum, msg, v[i]);
                scale *= v[i];
            }
            let at = |x| {
                let mut p = v[..selector].to_vec();
                p[selector - 1] = x;
                self.paths.terminal(u, gamma, eta, &p)
            };
            let (constant, w0) = at(Z);
            let (_, w1) = at(I);
            sum += scale * constant;
            let t = v[selector - 1];
            let inv = (t * w0 + (I + t) * w1).invert_or_zero();
            assert_ne!(inv, Z);
            let y0 = (sum * t + w1 * value) * inv;
            let y1 = (sum * (I + t) + w0 * value) * inv;
            [w0 * y0, (w0 + w1) * (y0 + y1)]
        }

        // Deterministic expansion only exercises the sampler. The
        // distribution theorem is about independent uniform coordinates.
        fn sampled(&self, coins: [u8; 32]) -> View {
            let mut block = 0u64;
            let mut random = || {
                block += 1;
                keccak(&[&coins[..], &block.to_le_bytes()].concat())
            };
            let gates: Vec<F> = (0..self.shape.masks).map(|_| field(&random())).collect();
            let mut wire: Vec<F> = (0..self.shape.fields()).map(|_| field(&random())).collect();
            let table: Vec<u64> = (0..self.shape.table / 2)
                .flat_map(|_| {
                    let h = random();
                    [0, 8, 16, 24].map(|i| u64::from_le_bytes(h[i..i + 8].try_into().unwrap()))
                })
                .collect();
            let value = read(&table, &self.shape.claim(self.v()));
            wire.extend(self.last(&gates, &wire, value));
            View {
                gates,
                wire,
                table,
                value,
            }
        }

        /// Prover coins for the real witness under which the gate, wiring
        /// and opening measurements equal the sampled view. Returns the
        /// committed shares and the gate masks. Every step is checked on its
        /// dense image, not on a pivot count.
        fn couple(&self, view: &View) -> (Vec<u64>, Vec<F>) {
            let s = self.shape;
            let (n, l, lanes) = (s.words, s.block(), 1usize << s.group);
            // Committed words of one share.
            let tw = s.table;
            let rounds = s.masks - 3;
            let v = self.v();
            let mut used = self.used.clone();
            used.resize(tw, false);
            for i in 0..s.masks {
                for j in 0..3 {
                    used[s.mask_at + 4 * i + j] = true;
                }
            }
            // The witness words alone, then gate masks solved in two steps.
            let mut trace = self.witness.clone();
            let mut masks = vec![Z; s.masks];
            let init = self.gates(&trace[..n], &masks);
            let t = self.meta[0];
            let inv = (t * (I + t)).invert_or_zero();
            for j in 0..3 {
                masks[j] = inv * (init[rounds + j] + view.gates[rounds + j]);
            }
            let shifted = self.gates(&trace[..n], &masks);
            for j in 0..rounds {
                masks[j + 3] = shifted[j] + view.gates[j];
            }
            for (i, &x) in masks.iter().enumerate() {
                trace[s.mask_at + 4 * i..][..3].copy_from_slice(&to_bits(x));
            }
            let base = trace.clone();
            let h = self.high();
            let folds = self.folds();
            let lows = expand(&eq(folds));
            let mut diff: Vec<K> = view
                .table
                .iter()
                .zip(&trace)
                .map(|(&x, &y)| K::new(x ^ y))
                .collect();
            // Take the sampler's second share and repair the low projection
            // on the spare logical words of each block.
            for i in 0..tw {
                diff[i] = diff[i] + diff[tw + i];
                diff[tw + i] = O;
            }
            for (block, flags) in diff[..tw].chunks_exact_mut(l).zip(used.chunks_exact(l)) {
                let free: Vec<_> = (0..l).filter(|&j| !flags[j]).collect();
                let mut a = Vec::new();
                for row in &lows {
                    let mut line: Vec<_> = free.iter().map(|&i| row[i]).collect();
                    line.push(dot(row, block));
                    a.push(line);
                }
                let piv = reduce(&mut a);
                assert_eq!(piv.len(), 3);
                for (i, j) in piv.into_iter().enumerate() {
                    block[free[j]] += a[i][free.len()];
                }
                assert!(lows.iter().all(|r| dot(r, block) == O));
            }
            // One right inverse of the high map for all low columns. The
            // high positions pair up as i and half + i.
            let half = s.half();
            let free: Vec<_> = used
                .chunks_exact(l)
                .enumerate()
                .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
                .collect();
            let width = half + free.len();
            let mut a = Vec::new();
            for row in &h {
                let mut line: Vec<_> = (0..half)
                    .map(|j| row[j] + row[half + j])
                    .chain(free.iter().map(|&i| row[i]))
                    .collect();
                line.extend(measure(row, &diff));
                a.push(line);
            }
            let piv = reduce(&mut a);
            assert_eq!(piv.len(), h.len());
            assert!(piv.iter().all(|&j| j < width));
            for (&p, row) in piv.iter().zip(&a) {
                for (i, &x) in row[width..].iter().enumerate() {
                    if p < half {
                        diff[p * l + i] += x;
                        diff[tw + p * l + i] += x;
                    } else {
                        diff[free[p - half] * l + i] += x;
                    }
                }
            }
            // A correction from the joint kernel sets the free wiring fields:
            // one D ⊗ E per kernel vector the screen takes.
            let rebuild = |trace: &mut [u64], diff: &[K]| {
                for ((x, &s), d) in trace.iter_mut().zip(&view.table).zip(diff) {
                    *x = s ^ d.to_bits();
                }
            };
            rebuild(&mut trace, &diff);
            let (current, reading) = self.wire(&trace);
            assert_eq!(reading, view.value);
            let mut target = [0u64; WIDTH];
            for j in 0..s.fields() {
                target[3 * j..3 * j + 3].copy_from_slice(&to_bits(current[j] + view.wire[j]));
            }
            let super::Kernel { vectors, parts, .. } = super::kernel_with(s, &h, &free, false).unwrap();
            assert_eq!(vectors.len(), s.vectors);
            let forms = |emit: &mut dyn FnMut(usize, usize, &[Term])| self.paths.forms(emit);
            let sparse = wire_coefficients(s, &forms, &self.meta);
            let mut ws = vec![sparse.folded(v)];
            for i in 0..s.word_vars() {
                ws.push(collapse(&ws[i], v[6 + i]));
            }
            let first = expand(&eq(&folds[..s.group]));
            let mut basis = Vec::new();
            for p in &parts {
                basis.extend(filtered(s, p, &ws, v, &first, &sparse).unwrap());
            }
            let coeffs = solve(basis, target, s.width());
            let mut low: Vec<Vec<_>> = first.iter().map(|r| r[4..].to_vec()).collect();
            let lp = reduce(&mut low);
            let mut k = 0;
            for d in &vectors {
                let mut e = vec![O; l];
                for block in e.chunks_exact_mut(lanes) {
                    for j in 0..lanes - 4 {
                        if lp.contains(&j) {
                            continue;
                        }
                        let w = K::new(coeffs[k]);
                        k += 1;
                        block[4 + j] = w;
                        for (i, &pivot) in lp.iter().enumerate() {
                            block[4 + pivot] += low[i][j] * w;
                        }
                    }
                    assert!(first.iter().all(|r| dot(r, block) == O));
                }
                for (row, &weight) in diff.chunks_exact_mut(l).zip(d) {
                    for (x, &y) in row.iter_mut().zip(&e) {
                        *x += weight * y;
                    }
                }
            }
            assert_eq!(k, coeffs.len());
            assert!(h.iter().all(|r| measure(r, &diff).iter().all(|&x| x == O)));
            for block in diff.chunks_exact(l) {
                assert!(lows.iter().all(|r| dot(r, block) == O));
            }
            rebuild(&mut trace, &diff);
            // The result is a table the prover could have committed for this
            // witness: every used logical word and gate mask is unchanged.
            for i in 0..n {
                if used[i] {
                    assert_eq!(trace[i] ^ trace[tw + i], base[i]);
                }
            }
            (trace, masks)
        }
    }

    // Retain the generator coefficients through panel elimination. The last
    // row is a target only. It may never be selected as a pivot. `width`
    // counts the target's nonzero limbs; one coefficient word per 64 rows.
    fn solve(basis: Vec<Col>, target: Col, width: usize) -> Vec<u64> {
        assert!(basis.len().is_multiple_of(64));
        let len = WIDTH + basis.len() / 64;
        let n = basis.len();
        let mut a = vec![vec![0u64; len]; n + 1];
        for (j, x) in basis.into_iter().enumerate() {
            a[j][..WIDTH].copy_from_slice(&x);
            a[j][WIDTH + j / 64] = 1u64 << (j % 64);
        }
        a[n][..WIDTH].copy_from_slice(&target);
        let mut map = vec![vec![0u64; len]; 256];
        for panel in 0..8 * width {
            let col = panel / 8;
            let at = panel * 8;
            let code = |x: &[u64]| ((x[col] >> (panel % 8 * 8)) & 255) as usize;
            let mut valid = [false; 256];
            valid[0] = true;
            let mut keys = vec![0];
            for j in at..n {
                let key = code(&a[j]);
                if valid[key] {
                    continue;
                }
                let pos = at + keys.len().ilog2() as usize;
                a.swap(pos, j);
                for q in 0..keys.len() {
                    let old = keys[q];
                    let new = old ^ key;
                    for k in col..len {
                        map[new][k] = map[old][k] ^ a[pos][k];
                    }
                    valid[new] = true;
                    keys.push(new);
                }
                if keys.len() == 256 {
                    break;
                }
            }
            assert_eq!(keys.len(), 256);
            for row in &mut a[at + 8..] {
                let k = code(row);
                if k != 0 {
                    for (x, &v) in row[col..].iter_mut().zip(&map[k][col..]) {
                        *x ^= v;
                    }
                }
            }
        }
        assert!(a[n][..WIDTH].iter().all(|&x| x == 0));
        a[n].split_off(WIDTH)
    }

    /// Does the released opening depend on the table only through the two
    /// measurements the rank screen models? For XOR-linear maps that is the
    /// inclusion of one kernel in another, so sample the modeled kernel
    /// uniformly and run the stock Plonky3 opening again at the real
    /// packet's own coins. A change in any opened field element or row would
    /// show the screen is not looking at the whole opening.
    pub(crate) fn opening_ignores_the_modeled_kernel<P: Paths>(fixed: &Fixed<P>, name: &str) {
        let (n, l) = (fixed.shape.table, fixed.shape.block());
        let across = kernel(fixed.high());
        let within = kernel(expand(&eq(fixed.folds())));
        assert_eq!((across[0].len(), within[0].len()), (2 * fixed.shape.half(), l));
        let mut state = 0x243f6a8885a308d3u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            K::new(state)
        };
        let rerun = |shift: &[K], salts: u8| {
            let moved: Vec<u64> = fixed
                .table
                .iter()
                .zip(shift)
                .map(|(&x, d)| x ^ d.to_bits())
                .collect();
            let bits: Vec<u64> = shift.iter().map(|d| d.to_bits()).collect();
            fixed
                .paths
                .open(&moved, fixed.value + read(&bits, &fixed.shape.claim(fixed.v())), salts)
        };
        for trial in 0..2 {
            // A uniform element of kernel(across) ⊗ kernel(within).
            let mut mixed = vec![vec![O; l]; across.len()];
            for row in &mut mixed {
                for e in &within {
                    let c = next();
                    for (x, &y) in row.iter_mut().zip(e) {
                        *x += c * y;
                    }
                }
            }
            let mut shift = vec![O; 2 * n];
            for (d, row) in across.iter().zip(&mixed) {
                for (g, &dg) in d.iter().enumerate() {
                    if dg != O {
                        for (x, &y) in shift[l * g..l * (g + 1)].iter_mut().zip(row) {
                            *x += dg * y;
                        }
                    }
                }
            }
            assert!(shift.iter().filter(|&&x| x != O).count() > n);
            assert_eq!(
                rerun(&shift, 10 + trial),
                fixed.algebra,
                "kernel sample {trial}"
            );
        }
        // Control: one word outside the kernel moves the opening, here
        // with the claimed reading corrected so the stock prover proceeds.
        let mut shift = vec![O; 2 * n];
        shift[12345] = next();
        assert_ne!(rerun(&shift, 20), fixed.algebra);
        eprintln!(
            "{name}: {} algebraic bytes unchanged on 2 uniform samples of a {} x {} kernel",
            fixed.algebra.len(),
            across.len(),
            within.len()
        );
    }

    /// The fixed-tape distribution theorem says a sampler that never reads
    /// the witness emits what the prover emits. Here is that statement on
    /// real bytes at one real tape: for sampled gate fields, wiring fields
    /// and a uniform table there are prover coins for the actual witness
    /// under which the real gate prover, the real wiring prover and the
    /// stock Plonky3 opening produce exactly the sampler's field elements
    /// and rows. The sampler's opening is the stock opening of its table.
    pub(crate) fn sampled_views_are_real_prover_outputs<P: Paths>(fixed: &Fixed<P>, name: &str) {
        let (g, w) = (fixed.shape.masks, fixed.shape.fields());
        // The released packet itself satisfies the same determined pair.
        let f = &fixed.fields;
        assert_eq!(f.len(), g + w + 3);
        assert_eq!(fixed.last(&f[..g], &f[g..g + w], f[g + w + 2]), f[g + w..g + w + 2]);
        assert_eq!(f[g + w + 2], fixed.value);
        for trial in 0..2u8 {
            let view = fixed.sampled([200 + trial; 32]);
            let (table, masks) = fixed.couple(&view);
            assert_eq!(
                fixed.gates(&fixed.logical(&table), &masks),
                view.gates,
                "gate fields"
            );
            let (wiring, reading) = fixed.wire(&table);
            assert_eq!(wiring, view.wire, "wiring fields");
            assert_eq!(reading, view.value);
            let real = fixed.paths.open(&table, reading, 30 + trial);
            let sampler = fixed.paths.open(&view.table, view.value, 40 + trial);
            assert_eq!(real, sampler, "opening fields and rows");
            assert_ne!(real, fixed.algebra);
        }
        eprintln!(
            "{name}: 2 sampled views reproduced by the real prover paths: {g} gate, {} wiring, {} opening bytes",
            w + 2,
            fixed.algebra.len()
        );
    }
}

#[cfg(all(test, workshop_p3, p3_salted, p3_folded, p3_rate8))]
mod tests {
    use super::super::{
        HALF, PLAN, RATE, decode, draw, hash as keccak, p3_native_gate as gate,
        p3_native_pcs as pcs, p3_native_wire as wire, program, salted, sample, seed,
    };
    use super::measured::{self, Fixed, Paths, Round};
    use super::*;

    const N: usize = HALF;

    /// The S03 prover paths at one released transfer.
    struct Transfer {
        plan: Plan,
        public: Vec<u64>,
        point: Vec<F>,
        context: Vec<u8>,
        root: [u8; 32],
        tape: Vec<[u8; 32]>,
    }
    fn algebra(wire: &[u8], trees: &[pcs::Tree; 3]) -> Vec<u8> {
        let mut out = [&wire[584..2336], &wire[2368..2584], &wire[2616..3840]].concat();
        for tree in trees {
            out.extend_from_slice(&tree.rows);
        }
        out
    }
    impl Paths for Transfer {
        fn gates(&self, logical: &[u64], r: &[F], masks: &[F], round: Round) -> [F; 3] {
            let gates = self.plan.gates(logical, &self.public).unwrap();
            gate::prove(&gates, r, masks, round).unwrap()
        }
        fn wire(&self, shares: &[u64], u: &[F], gamma: F, eta: F, round: Round) -> F {
            wire::prove(&self.plan, shares, &self.public, u, gamma, eta, round).unwrap()
        }
        fn terminal(&self, u: &[F], gamma: F, eta: F, point: &[F]) -> (F, F) {
            wire::evaluate(&self.plan, &self.public, u, gamma, eta, point)
        }
        fn open(&self, shares: &[u64], value: F, salts: u8) -> Vec<u8> {
            let c = pcs::commit(shares, RATE, [salts; 32], self.context.clone()).unwrap();
            assert_ne!(c.root(), self.root);
            c.fix_tape(&self.tape);
            let (wire, trees) = c.open_fixed(&self.point, value).unwrap();
            algebra(&wire, &trees)
        }
        fn forms(&self, emit: &mut dyn FnMut(usize, usize, &[Term])) {
            self.plan.forms(&[0; 44], |i, side, _, terms| emit(i, side, terms))
        }
    }

    /// One real S03 packet, its complete public tape and the stock
    /// opening's own digests.
    fn transfer(entropy: [u8; 32]) -> Fixed<Transfer> {
        let mut sample = sample(entropy);
        for i in 0..N {
            sample.table[i] ^= sample.table[i + N];
        }
        let (public, proof) = (&sample.public, &sample.proof);
        let (m, draws, indices, n0, n1) =
            transcript(PLAN, &program(), public, proof, RATE, true).unwrap();
        let mut state = salted::digest::<4>(&[program().as_slice(), public, &proof[..32]].concat());
        let r = (0..22).map(|_| draw(&mut state, &[])).collect();
        let point: Vec<F> = m[24..].iter().rev().copied().collect();
        let value = decode(&proof[2816..2840]);
        let context = [program().as_slice(), public.as_slice()].concat();
        // Reproduce the packet's own opening and read off its coins.
        let salts = seed(7, &sample.entropy, public, &sample.words);
        let real = pcs::commit(&sample.table, RATE, salts, context.clone()).unwrap();
        assert_eq!(real.root(), proof[..32]);
        let before = real.drawn();
        let opening = real.open(&point, value).unwrap();
        assert_eq!(opening.wire[584..], proof[2840..6096]);
        let plan = Plan::parse(PLAN).unwrap();
        Fixed {
            shape: &S03,
            tape: s03_tape(m.clone(), &draws, &indices, n0, n1),
            meta: m,
            r,
            witness: plan.build(&sample.words).unwrap(),
            used: plan.used_words(),
            fields: proof[32..2840].chunks_exact(24).map(field).collect(),
            value,
            algebra: algebra(&opening.wire, &opening.trees),
            paths: Transfer {
                public: public
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                    .collect(),
                plan,
                point,
                context,
                root: proof[..32].try_into().unwrap(),
                tape: pcs::coins(&opening.trace, before),
            },
            table: sample.table,
        }
    }

    /// The screen over `shared_kernel` beside the deployed one at S03 tapes
    /// (free blocks 196 to 253 inside the logical table): each one's report,
    /// with its parts, and its time.
    #[test]
    #[ignore = "a measurement over 8 S03 proofs"]
    fn s03_shared_kernel_beside_the_deployed_one() {
        let plan = Plan::parse(PLAN).unwrap();
        let forms = |emit: &mut dyn FnMut(usize, usize, &[Term])| {
            plan.forms(&[0; 44], |i, side, _, terms| emit(i, side, terms))
        };
        let (statement, _, words) = super::super::sample_transfer().build_quarter_trace().unwrap();
        let public: [u8; 352] = statement.fields().concat().try_into().unwrap();
        let mut passed = [0; 2];
        for seed in 0..8u8 {
            // The deployed prover runs the deployed screen and keeps no
            // packet it refuses.
            let proof = match super::super::prove(&words, &public, &[150 + seed; 32]) {
                Ok(proof) => proof,
                Err(why) => {
                    eprintln!("S03 seed {seed}: the prover refused: {why}");
                    continue;
                }
            };
            let (m, d, i, n0, n1) =
                transcript(PLAN, &program(), &public, &proof, RATE, true).unwrap();
            let tape = s03_tape(m, &d, &i, n0, n1);
            for shared in [false, true] {
                crate::clock::phases();
                crate::clock::mark("start");
                let report = rank_with(&S03, &forms, plan.used_words(), &tape, shared);
                crate::clock::mark("screen: done");
                let phases = crate::clock::phases();
                let total: f64 = phases.iter().map(|p| p.1).sum();
                let rows: f64 = phases
                    .iter()
                    .filter(|p| p.0.contains("make_rows") || p.0.contains("word responses"))
                    .map(|p| p.1)
                    .sum();
                eprintln!(
                    "S03 seed {seed} shared {shared}: {report:?}, screen {total:.1} ms, rows {rows:.1} ms"
                );
                passed[shared as usize] += report.is_ok() as usize;
            }
        }
        eprintln!("S03 screens passed over 8 seeds: deployed {}, shared {}", passed[0], passed[1]);
    }

    /// Where a share-pair part vanishes, `2^(h-1)` to `2^h` of the domain
    /// with `h` high variables, only free blocks reach. A free block `g`
    /// alone evaluates there to `X_g`: for ExitP over 2^14 words at first
    /// folds of 6 (9 high variables, 17-bit indices) and of 5 (10 and 18),
    /// count the blocks whose `X_g` is nonzero and never repeated there.
    #[test]
    fn free_blocks_on_the_coset_where_pairs_vanish() {
        for (h, depth, names) in [(9usize, 17usize, &[249usize, 251][..]), (10, 18, &[][..])] {
            let n = 1 << h;
            let fine = |g: usize| {
                let mut d = vec![O; n];
                d[g] = J;
                let mut v = evaluations(&d, depth)[n / 2..n].to_vec();
                if v.contains(&O) {
                    return false;
                }
                v.sort_unstable_by_key(|x| x.to_bits());
                v.windows(2).all(|w| w[0] != w[1])
            };
            let good: Vec<usize> = (0..n / 2).filter(|&g| fine(g)).collect();
            let odd = (0..n / 2).filter(|g| g % 2 == 1).count();
            eprintln!(
                "{h} high variables: {} of {} blocks below {} injective and nonzero there ({} of {odd} odd, none even: {}); {:?}",
                good.len(),
                n / 2,
                n / 2,
                good.iter().filter(|g| *g % 2 == 1).count(),
                good.iter().all(|g| g % 2 == 1),
                names.iter().map(|&g| (g, fine(g))).collect::<Vec<_>>()
            );
            assert!(names.iter().all(|&g| fine(g)));
        }
    }

    #[test]
    fn opening_ignores_the_modeled_kernel() {
        measured::opening_ignores_the_modeled_kernel(&transfer([73; 32]), "S03");
    }

    #[test]
    fn sampled_views_are_real_prover_outputs() {
        measured::sampled_views_are_real_prover_outputs(&transfer([73; 32]), "S03");
    }

    /// The S03 packet and the screen's report at one fixed seed. A change
    /// to the prover, the transcript or the screen that moves either shows
    /// here first. The values are those of the integrator runs of
    /// 2026-12-17 05:38 and 05:46, before any change to the screen.
    #[test]
    fn s03_packet_and_screen_report_at_a_fixed_seed() {
        let s = sample([97; 32]);
        let report = prepublication(PLAN, &program(), &s.public, &s.proof, RATE, true).unwrap();
        let digest: String = keccak(&s.proof).iter().map(|b| format!("{b:02x}")).collect();
        eprintln!("S03 packet {} bytes, keccak {digest}, {report:?}", s.proof.len());
        assert_eq!(
            (s.proof.len(), digest.as_str()),
            (
                63512,
                "577d91b641cc98f4d0f9e1b856d24b63754aae927cf0d8baf04ac071bb37b5c4"
            )
        );
        assert_eq!(
            (
                report.high_rank,
                report.wire_rank,
                report.vector,
                report.high_positions
            ),
            (247, 8256, 319, 1 << 19)
        );
    }

    /// The tape of the same packet as the Lean checker reads it
    /// (`lake exe s03-hiding-check <file>`, Dreggference/Evm/P3HidingRunMain.lean):
    /// one value per line, a field element as its three Poly64 coefficients
    /// in hex. `u` (22), `gamma`, `eta`, `v` (23, the share coin last as the
    /// screen orders it), each out-of-domain point with its squarings, the
    /// opened high positions, the 8 low fold coins, the domain depth and the
    /// 44 statement words. Written to `$S03_TAPE` when it is set.
    #[test]
    fn s03_tape_at_a_fixed_seed() {
        let s = sample([97; 32]);
        let (m, draws, indices, n0, n1) =
            transcript(PLAN, &program(), &s.public, &s.proof, RATE, true).unwrap();
        let tape = s03_tape(m, &draws, &indices, n0, n1);
        let hex = |x: F| {
            let [a, b, c] = to_bits(x);
            format!("{a:016x} {b:016x} {c:016x}")
        };
        let g = S03.gates;
        let mut out = String::from("s03-tape 1\n");
        for (i, &x) in tape.meta.iter().enumerate() {
            let name = match i {
                _ if i < g => "u",
                _ if i == g => "gamma",
                _ if i == g + 1 => "eta",
                _ => "v",
            };
            out += &format!("{name} {}\n", hex(x));
        }
        for &(x, n) in &tape.ood {
            out += &format!("ood {} {n}\n", hex(x));
        }
        for &i in &tape.selected {
            out += &format!("selected {i}\n");
        }
        for &x in &tape.low {
            out += &format!("low {}\n", hex(x));
        }
        out += &format!("depth {}\n", tape.depth);
        for w in s.public.chunks_exact(8) {
            out += &format!("pub {:016x}\n", u64::from_le_bytes(w.try_into().unwrap()));
        }
        assert_eq!(
            (tape.meta.len(), tape.ood.len(), tape.low.len(), s.public.len()),
            (g + 25, 2, 8, 352)
        );
        eprint!("{out}");
        if let Some(path) = std::env::var_os("S03_TAPE") {
            std::fs::write(path, &out).unwrap();
        }
    }

    /// Every word a gate side of the S03 plan reads is placed as
    /// `P3HidingSpare.read_placed` proves of the Lean graph: lane 0 to 24 of
    /// a 32-word row below 49,152, or one of the 908 words from 49,152. So
    /// the words that theorem's corollaries name spare (lanes 25 to 31 of
    /// each row, and 50,060 up to the masks) are free words of the screen.
    #[test]
    fn used_words_are_placed_as_the_lean_graph_proves() {
        let used = Plan::parse(PLAN).unwrap().used_words();
        assert_eq!(used.len(), 1 << 16);
        for (w, &read) in used.iter().enumerate() {
            let placed = (w < 49152 && w % 32 < 25) || (49152..50060).contains(&w);
            assert!(!read || placed, "word {w} is read and not placed");
        }
        for g in 196..254 {
            assert!(used[256 * g..256 * (g + 1)].iter().all(|&u| !u), "block {g}");
        }
    }
}
