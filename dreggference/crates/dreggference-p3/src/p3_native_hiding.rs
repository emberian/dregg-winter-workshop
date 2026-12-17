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
use p3_native_trace::Plan;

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
    let mut pivots = Vec::new();
    for h in 0..m[0].len() {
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

fn select(index: u32) -> Vec<K> {
    let x = (0..32)
        .filter(|j| index >> j & 1 != 0)
        .fold(O, |x, j| x + K::cantor_basis(j));
    let mut m = vec![J];
    let mut y = x;
    for _ in 0..9 {
        for i in 0..m.len() {
            m.push(m[i] * y)
        }
        y = y * y + y;
    }
    m
}

// 512 blocks of 256 packed words. Each row is one high-coordinate
// factor of a public reading. The first two groups of 4 folds reveal
// 2 OOD readings plus selections indexed by q0 >> 4 and q1.
fn high(v: &[F], draws: &[F], indices: &[u32], n0: usize, n1: usize) -> Vec<Vec<K>> {
    let h = eq(&v[14..]);
    // Every K-coordinate of the switching tensor and of the bit opening.
    let mut m: Vec<Vec<K>> = (0..192)
        .map(|j| {
            h.iter()
                .map(|x| K::new(x.coefficients()[j / 64].to_bits() >> (j % 64) & 1))
                .collect()
        })
        .collect();
    for (o, depth) in [(9, 8), (15, 4)] {
        let mut z = draws[o];
        for _ in 0..depth {
            z = z * z;
        }
        let mut q = vec![];
        for _ in 0..9 {
            q.push(z);
            z = z * z;
        }
        m.extend(expand(&eq(&q)));
    }
    let mut sel: Vec<u32> = indices[..n0]
        .iter()
        .map(|i| i >> 4)
        .chain(indices[n0..n0 + n1].iter().copied())
        .collect();
    sel.sort_unstable();
    sel.dedup();
    for i in sel {
        m.push(select(i))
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
}
impl Sparse {
    fn cell(&self, i: usize) -> [F; 64] {
        if i >= 65024 && i < 65024 + 284 {
            return self.masks[i - 65024];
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
    fn folded(&self, v: &[F]) -> Vec<F> {
        let low = eq(&v[..6]);
        let dot = |st: &[F; 64]| st.iter().zip(&low).fold(Z, |s, (&x, &y)| s + x * y);
        let first: Vec<_> = self.stencil.iter().map(dot).collect();
        (0..65536)
            .map(|i| {
                if i >= 65024 && i < 65024 + 284 {
                    return dot(&self.masks[i - 65024]);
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

fn wire_coefficients(plan: &Plan, meta: &[F]) -> Sparse {
    let (u, gamma, eta) = (&meta[..22], meta[22], meta[23]);
    let lo = eq(&u[..6]);
    let hi = eq(&u[6..]);
    let mut offsets = vec![0usize; 65537];
    plan.forms(&[0; 44], |_, _, _, terms| {
        for term in terms {
            offsets[term.word + 1] += 1
        }
    });
    for i in 1..offsets.len() {
        offsets[i] += offsets[i - 1]
    }
    let mut codes = vec![0u32; offsets[65536]];
    let mut pos = offsets.clone();
    let mut stencil = Vec::new();
    let mut table = [[255u8; 64]; 6];
    let powers = [I, gamma, gamma * gamma];

    plan.forms(&[0; 44], |i, side, _, terms| {
        for t in terms {
            let id = &mut table[t.tag as usize][t.arg as usize];
            if *id == 255 {
                *id = stencil.len() as u8;
                stencil.push(core::array::from_fn::<_, 64, _>(|b| {
                    let x = match t.tag {
                        0 => 1 << b,
                        1 => (1u64 << b) << t.arg,
                        2 => (1u64 << b) >> t.arg,
                        3 => {
                            if b == 63 {
                                !0
                            } else {
                                0
                            }
                        }
                        5 => (1u64 << b).rotate_right(t.arg as u32),
                        _ => 0, // Plan::parse rejects other tags.
                    };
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
    let mut words = vec![[Z; 64]; 284];
    let mut masks = [Z; 71];
    masks[0] = u[0] * (I + u[0]);
    masks[1] = masks[0] * gamma;
    masks[2] = masks[1] * gamma;
    let mut suffix = eta;
    for i in (0..22).rev() {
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

// These are the 43 coordinates transmitted before the final wire round.
// The 2 omitted coefficients follow from the preceding sum and the final
// witness reading as long as the 2 x 2 endpoint determinant is nonzero.
const NF: usize = 43;
const WIDTH: usize = 3 * NF;
type Col = [u64; WIDTH];

fn kernel_row(a: &[Vec<K>], piv: &[usize], free: usize) -> Vec<K> {
    let mut d = vec![O; a[0].len()];
    d[free] = J;
    for (&p, row) in piv.iter().zip(a) {
        d[p] = row[free];
    }
    d
}

// The word rounds are linear in the folded weights. For basis bit q,
// folding the two shares and six bit variables gives the same w[g,q]
// at all 256 low word positions in block g. Until word round eight
// the folds stay within a block, so sum over g before those folds.
// Later rounds share one high response times the low equality factor.
// Store one 256+128+...+2 triangle and 14 tail elements per basis bit.
struct WordResponses {
    triangles: Vec<Vec<Vec<F>>>,
    tails: Vec<[[F; 2]; 7]>,
    prefix: Vec<Vec<F>>,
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
    fn new(d: &[K], ws: &[Vec<F>], v: &[F], e: &[F]) -> Self {
        let prefix = (0..=8).map(|i| eq(&v[6..6 + i])).collect();
        let high: Vec<_> = (0..7).map(|i| eq(&v[14..14 + i])).collect();
        let response = |q: usize| {
            let mut table = vec![Z; 256];
            let mut tail = [[Z; 2]; 7];
            let shift = K::new(1 << q);
            for g in 0..256 {
                let a = d[g];
                let b = d[g + 256];
                if a == O && b == O {
                    continue;
                }
                let mut w = selected((a * shift).to_bits(), e);
                if a != b {
                    w += v[22] * selected(((a + b) * shift).to_bits(), e);
                }
                for (x, &y) in table.iter_mut().zip(&ws[0][256 * g..]) {
                    if y != Z {
                        *x += w * y
                    }
                }
                for k in 0..7 {
                    let bin = (g >> k) & !1;
                    let z = if k == 0 {
                        w
                    } else {
                        w * high[k][g & ((1 << k) - 1)]
                    };
                    let pair = &ws[8 + k][bin..bin + 2];
                    if (g >> k) & 1 == 0 {
                        tail[k][0] += z * pair[0]
                    }
                    tail[k][1] += z * (pair[0] + pair[1]);
                }
            }
            let mut levels = vec![table];
            for k in 0..7 {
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
        }
    }

    fn write(&self, j: usize, q: usize, out: &mut Col) {
        for k in 0..15 {
            let terms = if k < 8 {
                let bin = (j >> k) & !1;
                let pair = &self.triangles[q][k][bin..bin + 2];
                [if j >> k & 1 == 0 { pair[0] } else { Z }, pair[0] + pair[1]]
            } else {
                self.tails[q][k - 8]
            };
            let i = k.min(8);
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
    sparse: &Sparse,
    d: &[K],
    v: &[F],
    block: usize,
    prefix: &[Vec<F>],
    words: &WordResponses,
) -> Result<Vec<Col>, Error> {
    let mut rows = vec![[0; WIDTH]; 16 * 64];
    for i in 4..16 {
        let out = &mut rows[64 * i..][..64];
        for g in 0..256 {
            let a = d[g];
            let b = d[g + 256];
            if a == O && b == O {
                continue;
            }
            let j = 256 * g + block * 16 + i;
            let mut word = sparse.cell(j);
            if word.iter().all(|&x| x == Z) {
                continue;
            }
            if a != b {
                return Err(Error::BadMaskColumn);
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
            words.write(16 * block + i, q, r);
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
    d: &[K],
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
    let words = WordResponses::new(d, ws, v, &prefix[6]);
    let block = |b: usize| -> Result<Vec<Col>, Error> {
        let mut out = Vec::with_capacity(9 * 64);
        let raw = make_rows(sparse, d, v, b, &prefix, &words)?;
        let off = 4;
        for i in 0..12 {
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
    let blocks = dsig_field::par::map_range(16, 1, block).into_iter();
    #[cfg(not(any(p3_cosets, all(workshop_p3, target_os = "wasi"))))]
    let blocks = (0..16).map(block);
    let mut out = Vec::with_capacity(9216);
    for part in blocks {
        out.extend(part?);
    }
    Ok(out)
}
// 8 pivot bits at a time, table of all subsets of each pivot panel.
fn binary_rank(rows: &mut [Col]) -> usize {
    let mut rank = 0;
    let mut maps = vec![[0; WIDTH]; 256];
    for b in 0..WIDTH * 8 {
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
fn test_extra(
    d: &[K],
    indices: &[u32],
    count: usize,
    next: usize,
    depth: usize,
) -> Result<(), Error> {
    let n = 1usize << depth;
    #[cfg(p3_cosets)]
    let mut table = {
        use p3_binary_dft::{AdditiveNtt, LchNtt};
        use p3_matrix::dense::RowMajorMatrix;
        let message = RowMajorMatrix::new_col(d.to_vec());
        assert!(d.len().is_power_of_two() && d.len() <= n);
        LchNtt::<K>::default()
            .ntt_batch_borrowed(message.as_view(), depth - d.len().ilog2() as usize)
            .values
    };
    #[cfg(not(p3_cosets))]
    let mut table = {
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
    };
    let mut known = vec![false; n];
    for i in indices[..count]
        .iter()
        .map(|x| x >> 4)
        .chain(indices[count..count + next].iter().copied())
    {
        known[i as usize] = true;
    }
    let mut n = 0;
    for (i, k) in known.iter().enumerate() {
        let x = table[i];
        if *k {
            if x != O {
                return Err(Error::BadRoot);
            }
        } else {
            if x == O {
                return Err(Error::BadRoot);
            }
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
    BadRoot,
    RepeatedScale,
    BadMaskColumn,
    WireRank,
}

#[derive(Debug)]
pub struct Report {
    pub high_rank: usize,
    pub wire_rank: usize,
    pub vector: usize,
    pub high_positions: usize,
}

pub(super) fn rank(
    plan: &Plan,
    m: &[F],
    draws: &[F],
    indices: &[u32],
    n0: usize,
    n1: usize,
) -> Result<Report, Error> {
    let mut used = plan.used_words();
    for i in 0..71 {
        for j in 0..3 {
            let h = 65024 + 4 * i + j;
            if used[h] {
                return Err(Error::MaskOverlap);
            }
            used[h] = true;
        }
    }
    let v = &m[24..];
    if m[0] == Z || m[0] == I {
        return Err(Error::GateChallenge);
    }
    let high = high(v, &draws, &indices, n0, n1);
    // For the high recovery, arbitrary S blocks give columns
    // i XOR (i+256). X yields a further column i only for entirely
    // free blocks. Compare this map against all 512 original columns.
    let free: Vec<_> = used
        .chunks_exact(256)
        .enumerate()
        .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
        .collect();
    let restricted: Vec<Vec<_>> = high
        .iter()
        .map(|row| {
            (0..256)
                .map(|i| row[i] + row[256 + i])
                .chain(free.iter().map(|&g| row[g]))
                .collect()
        })
        .collect();
    let mut matrix = restricted;
    let piv = reduce(&mut matrix);
    let coins: Vec<_> = draws[11..15]
        .iter()
        .chain(&draws[17..21])
        .copied()
        .collect();
    // For the low recovery, the projection must be onto in *every*
    // 256-word X block on the free words alone. Equivalently we can
    // preserve the complete second folded polynomial.
    let low = expand(&eq(&coins));
    let mut min = 3;
    for b in used.chunks_exact(256) {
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
    if piv.len() != matrix.len() {
        return Err(Error::HighRank);
    }
    let sparse = wire_coefficients(plan, m);
    let mut ws = vec![sparse.folded(v)];
    for i in 0..16 {
        ws.push(collapse(&ws[i], v[6 + i]));
    }
    if v[21] * ws[15][0] + (I + v[21]) * ws[15][1] == Z {
        return Err(Error::Endpoint);
    }
    let f = (0..matrix[0].len())
        .rev()
        .find(|x| !piv.contains(x))
        .ok_or(Error::HighRank)?;
    let x = kernel_row(&matrix, &piv, f);
    let mut d = x[..256].to_vec();
    d.extend_from_slice(&x[..256]);
    for (&i, &t) in free.iter().zip(&x[256..]) {
        d[i] += t;
    }
    if !high
        .iter()
        .all(|r| r.iter().zip(&d).fold(O, |s, (&a, &b)| s + a * b) == O)
    {
        return Err(Error::HighRank);
    }
    let depth = if n0 == 43 { 16 } else { 19 };
    test_extra(&d, indices, n0, n1, depth)?;
    let mut basis = filtered(&d, &ws, v, &expand(&eq(&coins[..4])), &sparse)?;
    let wire_rank = binary_rank(&mut basis);
    if wire_rank != WIDTH * 64 {
        return Err(Error::WireRank);
    }
    Ok(Report {
        high_rank: piv.len(),
        wire_rank,
        vector: f,
        high_positions: 1 << depth,
    })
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
    let mut cursor = 0;
    for k in (0..6).rev() {
        if n >> k & 1 == 0 {
            continue;
        }
        let bits = width - k;
        for i in 0..1 << k {
            let x = u64::from_le_bytes(core::array::from_fn(|j| stream[cursor + j]));
            cursor += 8;
            indices.push((i << bits) | (x as u32 & ((1 << bits) - 1)));
        }
    }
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
    rank(&parsed, &m, &d, &i, n0, n1)
}

#[cfg(all(test, workshop_p3, p3_salted, p3_folded, p3_rate8))]
mod tests {
    use super::super::{
        HALF, PLAN, RATE, Sample, decode, draw, hash as keccak, p3_native_gate as gate,
        p3_native_pcs as pcs, p3_native_wire as wire, program, round, salted, sample, seed,
    };
    use super::*;

    const N: usize = HALF;
    const L: usize = 256;
    const EXTRA: usize = 144; // 9216 possible binary corrections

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
    fn measure(row: &[K], z: &[K]) -> [K; L] {
        assert_eq!(z.len(), row.len() * L);
        let mut out = [O; L];
        for (&f, b) in row.iter().zip(z.chunks_exact(L)) {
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

    /// One real packet, its complete public tape and the stock opening's
    /// own digests, so the same code paths can run again at fixed coins.
    struct Fixed {
        sample: Sample,
        plan: Plan,
        public: Vec<u64>,
        r: Vec<F>,
        m: Vec<F>,
        draws: Vec<F>,
        indices: Vec<u32>,
        sizes: (usize, usize),
        point: Vec<F>,
        value: F,
        context: Vec<u8>,
        tape: Vec<[u8; 32]>,
        algebra: Vec<u8>,
    }
    fn algebra(wire: &[u8], trees: &[pcs::Tree; 3]) -> Vec<u8> {
        let mut out = [&wire[584..2336], &wire[2368..2584], &wire[2616..3840]].concat();
        for tree in trees {
            out.extend_from_slice(&tree.rows);
        }
        out
    }
    impl Fixed {
        fn new(entropy: [u8; 32]) -> Self {
            let mut sample = sample(entropy);
            for i in 0..N {
                sample.table[i] ^= sample.table[i + N];
            }
            let (public, proof) = (&sample.public, &sample.proof);
            let (m, draws, indices, n0, n1) =
                transcript(PLAN, &program(), public, proof, RATE, true).unwrap();
            let mut state =
                salted::digest::<4>(&[program().as_slice(), public, &proof[..32]].concat());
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
            Self {
                plan: Plan::parse(PLAN).unwrap(),
                public: public
                    .chunks_exact(8)
                    .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                    .collect(),
                r,
                m,
                draws,
                indices,
                sizes: (n0, n1),
                point,
                value,
                context,
                tape: pcs::coins(&opening.trace, before),
                algebra: algebra(&opening.wire, &opening.trees),
                sample,
            }
        }
        fn v(&self) -> &[F] {
            &self.m[24..]
        }
        fn high(&self) -> Vec<Vec<K>> {
            high(
                self.v(),
                &self.draws,
                &self.indices,
                self.sizes.0,
                self.sizes.1,
            )
        }
        fn folds(&self) -> Vec<F> {
            let d = &self.draws;
            d[11..15].iter().chain(&d[17..21]).copied().collect()
        }
        /// The stock opening of another table at this packet's coins.
        fn open(&self, table: &[u64], value: F, salts: u8) -> Vec<u8> {
            let c = pcs::commit(table, RATE, [salts; 32], self.context.clone()).unwrap();
            assert_ne!(c.root(), self.sample.proof[..32]);
            c.fix_tape(&self.tape);
            let (wire, trees) = c.open_fixed(&self.point, value).unwrap();
            algebra(&wire, &trees)
        }
        /// The real wiring prover at this packet's coins.
        fn wire(&self, table: &[u64]) -> (Vec<F>, F) {
            let mut msgs = vec![];
            let mut coins = std::iter::once(self.m[46]).chain(self.m[24..46].iter().copied());
            let (u, gamma, eta) = (&self.m[..22], self.m[22], self.m[23]);
            let reading = wire::prove(&self.plan, table, &self.public, u, gamma, eta, |msg| {
                msgs.extend_from_slice(msg);
                coins.next().unwrap()
            })
            .unwrap();
            assert_eq!(coins.next(), None);
            (msgs, reading)
        }
        /// The real gate prover at this packet's coins: 68 round
        /// coefficients, then the three endpoint readings.
        fn gates(&self, table: &[u64], masks: &[F]) -> Vec<F> {
            let gates = self.plan.gates(&table[..N], &self.public).unwrap();
            let mut msgs = vec![];
            let mut coins = self.m.iter();
            let abc = gate::prove(&gates, &self.r, masks, |msg| {
                msgs.extend_from_slice(msg);
                *coins.next().unwrap()
            })
            .unwrap();
            msgs.extend(abc);
            msgs
        }
        // The final wiring pair follows from the gate fields, the first 43
        // wiring fields and the reading by an invertible 2 x 2 system.
        fn last(&self, g: &[F], w: &[F], value: F) -> [F; 2] {
            let (u, gamma, eta, v) = (&self.m[..22], self.m[22], self.m[23], self.v());
            let mut s = Z;
            let mut at = 0;
            for (i, &x) in u.iter().enumerate() {
                let end = at + if i == 0 { 5 } else { 3 };
                s = round(s, &g[at..end], x);
                at = end;
            }
            let (a, b, c) = (g[68], g[69], g[70]);
            let weight = self.r.iter().zip(u).fold(I, |z, (&x, &y)| z * (I + x + y));
            let projected = a + gamma * (b + gamma * c) + eta * (s + weight * (a * b + c));
            let mut sum = w[0] + v[22] * projected;
            let mut scale = v[22];
            for (i, msg) in w[1..].chunks_exact(2).enumerate() {
                sum = round(sum, msg, v[i]);
                scale *= v[i];
            }
            let at = |x| {
                let mut p = v.to_vec();
                p[21] = x;
                wire::evaluate(&self.plan, &self.public, u, gamma, eta, &p)
            };
            let (constant, w0) = at(Z);
            let (_, w1) = at(I);
            sum += scale * constant;
            let t = v[21];
            let inv = (t * w0 + (I + t) * w1).invert_or_zero();
            assert_ne!(inv, Z);
            let y0 = (sum * t + w1 * value) * inv;
            let y1 = (sum * (I + t) + w0 * value) * inv;
            [w0 * y0, (w0 + w1) * (y0 + y1)]
        }
    }

    /// What a sampler with no witness emits at a tape: 71 uniform gate
    /// fields, 43 uniform wiring fields, a uniform table, and what follows.
    struct View {
        gates: Vec<F>,
        wire: Vec<F>,
        table: Vec<u64>,
        value: F,
    }
    impl Fixed {
        // Deterministic expansion only exercises the sampler. The
        // distribution theorem is about independent uniform coordinates.
        fn sampled(&self, coins: [u8; 32]) -> View {
            let mut block = 0u64;
            let mut random = || {
                block += 1;
                keccak(&[&coins[..], &block.to_le_bytes()].concat())
            };
            let gates: Vec<F> = (0..71).map(|_| field(&random())).collect();
            let mut wire: Vec<F> = (0..43).map(|_| field(&random())).collect();
            let table: Vec<u64> = (0..N / 2)
                .flat_map(|_| {
                    let h = random();
                    [0, 8, 16, 24].map(|i| u64::from_le_bytes(h[i..i + 8].try_into().unwrap()))
                })
                .collect();
            let value = read(&table, self.v());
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
        /// committed shares and the 71 gate masks. Every step is checked on
        /// its dense image, not on a pivot count.
        fn couple(&self, view: &View) -> (Vec<u64>, Vec<F>) {
            let v = self.v();
            let mut used = self.plan.used_words();
            for i in 0..71 {
                for j in 0..3 {
                    used[65024 + 4 * i + j] = true;
                }
            }
            // The witness words alone, then gate masks solved in two steps.
            let mut trace = self.plan.build(&self.sample.words).unwrap();
            let mut masks = vec![Z; 71];
            let init = self.gates(&trace, &masks);
            let t = self.m[0];
            let inv = (t * (I + t)).invert_or_zero();
            for j in 0..3 {
                masks[j] = inv * (init[68 + j] + view.gates[68 + j]);
            }
            let shifted = self.gates(&trace, &masks);
            for j in 0..68 {
                masks[j + 3] = shifted[j] + view.gates[j];
            }
            for (i, &x) in masks.iter().enumerate() {
                trace[65024 + 4 * i..][..3].copy_from_slice(&to_bits(x));
            }
            let base = trace.clone();
            let h = self.high();
            let folds = self.folds();
            let l = expand(&eq(&folds));
            let mut diff: Vec<K> = view
                .table
                .iter()
                .zip(&trace)
                .map(|(&x, &y)| K::new(x ^ y))
                .collect();
            // Take the sampler's second share and repair the low projection
            // on the spare logical words of each block.
            for i in 0..N {
                diff[i] = diff[i] + diff[N + i];
                diff[N + i] = O;
            }
            for (block, flags) in diff[..N].chunks_exact_mut(L).zip(used.chunks_exact(L)) {
                let free: Vec<_> = (0..L).filter(|&j| !flags[j]).collect();
                let mut a = Vec::new();
                for row in &l {
                    let mut line: Vec<_> = free.iter().map(|&i| row[i]).collect();
                    line.push(dot(row, block));
                    a.push(line);
                }
                let piv = reduce(&mut a);
                assert_eq!(piv.len(), 3);
                for (i, j) in piv.into_iter().enumerate() {
                    block[free[j]] += a[i][free.len()];
                }
                assert!(l.iter().all(|r| dot(r, block) == O));
            }
            // One right inverse of the high map for all 256 low columns.
            let free: Vec<_> = used
                .chunks_exact(L)
                .enumerate()
                .filter_map(|(i, b)| (!b.contains(&true)).then_some(i))
                .collect();
            let width = L + free.len();
            let mut a = Vec::new();
            for row in &h {
                let mut line: Vec<_> = (0..L)
                    .map(|j| row[j] + row[L + j])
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
                    if p < L {
                        diff[p * L + i] += x;
                        diff[N + p * L + i] += x;
                    } else {
                        diff[free[p - L] * L + i] += x;
                    }
                }
            }
            // A correction from the joint kernel sets the 43 free wiring fields.
            let rebuild = |trace: &mut [u64], diff: &[K]| {
                for ((x, &s), d) in trace.iter_mut().zip(&view.table).zip(diff) {
                    *x = s ^ d.to_bits();
                }
            };
            rebuild(&mut trace, &diff);
            let (current, reading) = self.wire(&trace);
            assert_eq!(reading, view.value);
            let mut target = [0u64; WIDTH];
            for j in 0..NF {
                target[3 * j..3 * j + 3].copy_from_slice(&to_bits(current[j] + view.wire[j]));
            }
            let f = (0..width).rev().find(|i| !piv.contains(i)).unwrap();
            let x = kernel_row(&a, &piv, f);
            let mut d = x[..L].to_vec();
            d.extend_from_slice(&x[..L]);
            for (&i, &val) in free.iter().zip(&x[L..width]) {
                d[i] += val;
            }
            let sparse = wire_coefficients(&self.plan, &self.m);
            let mut ws = vec![sparse.folded(v)];
            for i in 0..16 {
                ws.push(collapse(&ws[i], v[6 + i]));
            }
            let first = expand(&eq(&folds[..4]));
            let coeffs = solve(filtered(&d, &ws, v, &first, &sparse).unwrap(), target);
            let mut low: Vec<Vec<_>> = first.iter().map(|r| r[4..].to_vec()).collect();
            let lp = reduce(&mut low);
            let mut e = vec![O; L];
            let mut k = 0;
            for block in e.chunks_exact_mut(16) {
                for j in 0..12 {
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
            assert_eq!(k, EXTRA);
            for (row, &weight) in diff.chunks_exact_mut(L).zip(&d) {
                for (x, &y) in row.iter_mut().zip(&e) {
                    *x += weight * y;
                }
            }
            assert!(h.iter().all(|r| measure(r, &diff).iter().all(|&x| x == O)));
            for block in diff.chunks_exact(L) {
                assert!(l.iter().all(|r| dot(r, block) == O));
            }
            rebuild(&mut trace, &diff);
            // The result is a table the wallet could have committed for this
            // witness: every used logical word and gate mask is unchanged.
            for i in 0..N {
                if used[i] {
                    assert_eq!(trace[i] ^ trace[N + i], base[i]);
                }
            }
            (trace, masks)
        }
    }

    // Retain the generator coefficients through panel elimination. The last
    // row is a target only. It may never be selected as a pivot.
    fn solve(basis: Vec<Col>, target: Col) -> [u64; EXTRA] {
        const LEN: usize = WIDTH + EXTRA;
        assert_eq!(basis.len(), 64 * EXTRA);
        let n = basis.len();
        let mut a = vec![[0u64; LEN]; n + 1];
        for (j, x) in basis.into_iter().enumerate() {
            a[j][..WIDTH].copy_from_slice(&x);
            a[j][WIDTH + j / 64] = 1u64 << (j % 64);
        }
        a[n][..WIDTH].copy_from_slice(&target);
        let mut map = vec![[0u64; LEN]; 256];
        for panel in 0..8 * WIDTH {
            let col = panel / 8;
            let at = panel * 8;
            let code = |x: &[u64; LEN]| ((x[col] >> (panel % 8 * 8)) & 255) as usize;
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
                    for k in col..LEN {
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
        assert_eq!(a[n][..WIDTH], [0; WIDTH]);
        a[n][WIDTH..].try_into().unwrap()
    }

    /// Does the released opening depend on the table only through the two
    /// measurements the rank screen models? For XOR-linear maps that is the
    /// inclusion of one kernel in another, so sample the modeled kernel
    /// uniformly and run the stock Plonky3 opening again at the real
    /// packet's own coins. A change in any opened field element or row would
    /// show the screen is not looking at the whole opening.
    #[test]
    fn opening_ignores_the_modeled_kernel() {
        let fixed = Fixed::new([73; 32]);
        let across = kernel(fixed.high());
        let within = kernel(expand(&eq(&fixed.folds())));
        assert_eq!((across[0].len(), within[0].len()), (512, 256));
        let mut state = 0x243f6a8885a308d3u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            K::new(state)
        };
        let rerun = |shift: &[K], salts: u8| {
            let table = &fixed.sample.table;
            let moved: Vec<u64> = table
                .iter()
                .zip(shift)
                .map(|(&x, d)| x ^ d.to_bits())
                .collect();
            let bits: Vec<u64> = shift.iter().map(|d| d.to_bits()).collect();
            fixed.open(&moved, fixed.value + read(&bits, fixed.v()), salts)
        };
        for trial in 0..2 {
            // A uniform element of kernel(across) ⊗ kernel(within).
            let mut mixed = vec![vec![O; 256]; across.len()];
            for row in &mut mixed {
                for e in &within {
                    let c = next();
                    for (x, &y) in row.iter_mut().zip(e) {
                        *x += c * y;
                    }
                }
            }
            let mut shift = vec![O; 2 * N];
            for (d, row) in across.iter().zip(&mixed) {
                for (g, &dg) in d.iter().enumerate() {
                    if dg != O {
                        for (x, &y) in shift[256 * g..256 * (g + 1)].iter_mut().zip(row) {
                            *x += dg * y;
                        }
                    }
                }
            }
            assert!(shift.iter().filter(|&&x| x != O).count() > N);
            assert_eq!(
                rerun(&shift, 10 + trial),
                fixed.algebra,
                "kernel sample {trial}"
            );
        }
        // Control: one word outside the kernel moves the opening, here
        // with the claimed reading corrected so the stock prover proceeds.
        let mut shift = vec![O; 2 * N];
        shift[12345] = next();
        assert_ne!(rerun(&shift, 20), fixed.algebra);
        eprintln!(
            "{} algebraic bytes unchanged on 2 uniform samples of a {} x {} kernel",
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
    #[test]
    fn sampled_views_are_real_prover_outputs() {
        let fixed = Fixed::new([73; 32]);
        // The released packet itself satisfies the same determined pair.
        let f: Vec<F> = fixed.sample.proof[32..2840]
            .chunks_exact(24)
            .map(field)
            .collect();
        assert_eq!(fixed.last(&f[..71], &f[71..114], f[116]), f[114..116]);
        assert_eq!(f[116], fixed.value);
        for trial in 0..2u8 {
            let view = fixed.sampled([200 + trial; 32]);
            let (table, masks) = fixed.couple(&view);
            assert_eq!(
                fixed.gates(&table_logical(&table), &masks),
                view.gates,
                "gate fields"
            );
            let (wiring, reading) = fixed.wire(&table);
            assert_eq!(wiring, view.wire, "45 wiring fields");
            assert_eq!(reading, view.value);
            let real = fixed.open(&table, reading, 30 + trial);
            let sampler = fixed.open(&view.table, view.value, 40 + trial);
            assert_eq!(real, sampler, "opening fields and rows");
            assert_ne!(real, fixed.algebra);
        }
        eprintln!(
            "2 sampled views reproduced by the real prover paths: 71 gate, 45 wiring, {} opening bytes",
            fixed.algebra.len()
        );
    }
    fn table_logical(shares: &[u64]) -> Vec<u64> {
        (0..N).map(|i| shares[i] ^ shares[i + N]).collect()
    }

    /// The S03 packet and the screen's report at one fixed seed. A change
    /// to the prover, the transcript or the screen that moves either shows
    /// here first. The packet length, its digest, the high rank and the
    /// vector count below are placeholders: the first run prints the real
    /// values, which are then written here and the test enabled.
    #[test]
    #[ignore = "awaiting the values its first run prints"]
    fn s03_packet_and_screen_report_at_a_fixed_seed() {
        let s = sample([97; 32]);
        let report = prepublication(PLAN, &program(), &s.public, &s.proof, RATE, true).unwrap();
        let digest: String = keccak(&s.proof).iter().map(|b| format!("{b:02x}")).collect();
        eprintln!("S03 packet {} bytes, keccak {digest}, {report:?}", s.proof.len());
        assert_eq!(
            (s.proof.len(), digest.as_str()),
            (0, "0000000000000000000000000000000000000000000000000000000000000000")
        );
        assert_eq!(
            (
                report.high_rank,
                report.wire_rank,
                report.vector,
                report.high_positions
            ),
            (0, WIDTH * 64, 0, 1 << 19)
        );
    }
}
