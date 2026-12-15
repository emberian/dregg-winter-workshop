//! Fixed-coin diagnostic. The test derives masking shifts from public data only.
//! See docs/notes/p3-native-hiding.md for the exact conditioning and what is
//! outside the rank argument. This is not a proof verifier or a production
//! blinding test. It deliberately tests sufficient conditions that can fail.
#[allow(dead_code)]
#[path = "p3_native_trace.rs"]
mod p3_native_trace;
#[allow(dead_code)]
#[path = "p3_native_wire.rs"]
mod p3_native_wire;
use p3_binary_field::{Poly64 as K, Poly192 as F, TowerLevel};
use p3_native_trace::{PLAN_BYTES, Plan};
use std::io::{self, Read};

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
        let inv = m[k][h].invert_or_zero();
        for x in &mut m[k][h..] {
            *x *= inv
        }
        let col = m[k].clone();
        for (i, r) in m.iter_mut().enumerate() {
            if i == k || r[h] == O {
                continue;
            }
            let v = r[h];
            for (a, &b) in r[h..].iter_mut().zip(&col[h..]) {
                *a += b * v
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
fn wire_coefficients(plan: &Plan, meta: &[F]) -> Vec<F> {
    let (u, gamma, eta) = (&meta[..22], meta[22], meta[23]);
    let lo = eq(&u[..6]);
    let hi = eq(&u[6..]);
    let mut words = vec![Z; 1 << 22];
    let powers = [I, gamma, gamma * gamma];
    let mut table = std::collections::HashMap::new();
    plan.forms(&[0; 44], |i, side, _, terms| {
        for t in terms {
            let l = table.entry((t.tag, t.arg)).or_insert_with(|| {
                std::array::from_fn::<_, 64, _>(|b| {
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
                        _ => unreachable!(),
                    };
                    lo.iter()
                        .enumerate()
                        .filter(|(k, _)| x >> k & 1 == 1)
                        .fold(Z, |a, (_, &b)| a + b)
                })
            });
            let x = hi[i] * powers[side];
            for j in 0..64 {
                words[64 * t.word + j] += x * l[j];
            }
        }
    });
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
            words[64 * (65024 + 4 * i) + j] = F::new(limb) * x;
        }
    }
    words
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

// For each low word and one of its 64 input bits, compute the
// response to d tensor (that bit). Fold share selector first. For
// each k the c0 coefficient uses the zero branch and c2 uses the
// sum of both branches. After six rounds use the folded word.
fn make_rows(d: &[K], ws: &[Vec<F>], v: &[F]) -> Vec<Col> {
    let mut rows = vec![[0; WIDTH]; 256 * 64];
    let prefix: Vec<_> = (0..7).map(|i| eq(&v[..i])).collect();
    let words: Vec<_> = (0..15).map(|i| eq(&v[6..6 + i])).collect();
    let e = &prefix[6];
    for i in 0..256 {
        let out = &mut rows[64 * i..][..64];
        for g in 0..256 {
            let a = d[g];
            let b = d[g + 256];
            if a == O && b == O {
                continue;
            }
            let j = 256 * g + i;
            let pos = 64 * j;
            let mut hi = [[Z; 2]; 15];
            for k in 6..21 {
                let bin = (pos >> k) & !1;
                let m = words[k - 6][j & ((1 << (k - 6)) - 1)];
                hi[k - 6] = [
                    if pos >> k & 1 == 0 { m * ws[k][bin] } else { Z },
                    m * (ws[k][bin] + ws[k][bin + 1]),
                ];
            }
            let relevant = ws[0][pos..pos + 64].iter().any(|&w| w != Z);
            let mut bits = [[Z; 13]; 64];
            if relevant {
                assert_eq!(a, b);
                for p in 0..64 {
                    bits[p][0] = ws[0][pos + p];
                    for k in 0..6 {
                        let bin = ((pos + p) >> k) & !1;
                        let m = prefix[k][p & ((1 << k) - 1)];
                        if p >> k & 1 == 0 {
                            bits[p][1 + 2 * k] = m * ws[k][bin];
                        }
                        bits[p][2 + 2 * k] = m * (ws[k][bin] + ws[k][bin + 1]);
                    }
                }
            }
            for (q, r) in out.iter_mut().enumerate() {
                let shift = K::new(1 << q);
                let mut x = (a * shift).to_bits();
                let mut y = ((a + b) * shift).to_bits();
                let mut w = Z;
                let mut z = Z;
                if relevant {
                    let mut u = [Z; 13];
                    while x != 0 {
                        let k = x.trailing_zeros() as usize;
                        for h in 0..13 {
                            u[h] += bits[k][h];
                        }
                        w += e[k];
                        x &= x - 1;
                    }
                    for h in 0..13 {
                        let v = to_bits(u[h]);
                        for k in 0..3 {
                            r[h * 3 + k] ^= v[k];
                        }
                    }
                } else {
                    while x != 0 {
                        w += e[x.trailing_zeros() as usize];
                        x &= x - 1;
                    }
                    while y != 0 {
                        z += e[y.trailing_zeros() as usize];
                        y &= y - 1;
                    }
                    w += v[22] * z;
                }
                for h in 0..15 {
                    for k in 0..2 {
                        let m = to_bits(w * hi[h][k]);
                        let idx = (13 + 2 * h + k) * 3;
                        for j in 0..3 {
                            r[idx + j] ^= m[j];
                        }
                    }
                }
            }
        }
    }
    rows
}

fn add(a: &mut Col, b: &Col) {
    for (x, y) in a.iter_mut().zip(b) {
        *x ^= y
    }
}

fn filtered(d: &[K], ws: &[Vec<F>], m: &[F], first: &[Vec<K>], plan: &Plan) -> Vec<Col> {
    let v = &m[24..];
    let raw = make_rows(d, ws, v);
    // Omit four low lanes in each group to keep 256 independent
    // bits per unqueried base row. Leave the *whole* first fold fixed.
    let mut a: Vec<Vec<K>> = first.iter().map(|r| r[4..].to_vec()).collect();
    let piv = reduce(&mut a);
    assert_eq!(piv.len(), 3);
    let mut out = Vec::new();
    let mut witness = vec![0u64; 1 << 17];
    let mut expected = [0u64; WIDTH];
    for b in 0..16 {
        let off = 16 * b + 4;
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
                if (q + 19 * b + i) % 31 == 0 {
                    let e = kernel_row(&a, &piv, i);
                    for (g, &coef) in d.iter().enumerate() {
                        for (k, &x) in e.iter().enumerate() {
                            witness[256 * g + off + k] ^= (coef * x * K::new(1 << q)).to_bits();
                        }
                    }
                    add(&mut expected, &r);
                }
                out.push(r);
            }
        }
    }
    for chunk in witness.chunks_exact(16) {
        for row in first {
            assert_eq!(
                row.iter()
                    .zip(chunk)
                    .fold(O, |p, (&a, &b)| p + a * K::new(b)),
                O
            );
        }
        assert_eq!(&chunk[..4], &[0; 4]);
    }
    let mut round = 0;
    // Exercise a superposition of these columns against the real wire prover.
    // The synthetic input is a mask shift, never a private wallet state.
    let mut messages = vec![];
    let reading = p3_native_wire::prove(plan, &witness, &[0; 44], &m[..22], m[22], m[23], |msg| {
        messages.extend(msg.iter().copied().flat_map(to_bits));
        let t = v[(22 + round) % 23];
        round += 1;
        t
    })
    .unwrap();
    assert_eq!(reading, Z);
    assert_eq!(round, 23);
    for j in 0..WIDTH {
        assert_eq!(messages[j], expected[j], "column {}", j / 3);
    }
    out
}
// 8 pivot bits at a time, table of all subsets of each pivot panel.
fn binary_rank(rows: &mut [Col]) -> usize {
    let mut rank = 0;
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
        let mut maps = vec![[0; WIDTH]; 256];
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
fn test_extra(d: &[K], indices: &[u32], count: usize, next: usize, depth: usize) {
    let n = 1usize << depth;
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
    for i in [0, 1, 2, 511, 512, n / 3, n - 1] {
        assert_eq!(
            table[i],
            select(i as u32)
                .into_iter()
                .zip(d)
                .fold(O, |s, (x, &y)| s + x * y)
        );
    }
    let mut known = vec![false; n];
    for i in indices[..count]
        .iter()
        .map(|x| x >> 4)
        .chain(indices[count..count + next].iter().copied())
    {
        known[i as usize] = true;
    }
    let mut distinct = std::collections::HashSet::new();
    let mut zeros = 0;
    let mut repeats = 0;
    for (i, x) in table.iter().enumerate() {
        if known[i] {
            assert_eq!(*x, O)
        } else if *x == O {
            zeros += 1;
        } else if !distinct.insert(x.to_bits()) {
            repeats += 1;
        }
    }
    println!(
        "high openings checked {n}, visible {}, excess roots {zeros}, excess repeats {repeats}",
        known.iter().filter(|x| **x).count()
    );
    assert_eq!((zeros, repeats), (0, 0));
}

fn main() {
    let mut raw = Vec::new();
    io::stdin().read_to_end(&mut raw).unwrap();
    let plan = Plan::parse(&raw[..PLAN_BYTES]).unwrap();
    let mut used = plan.used_words();
    for i in 0..71 {
        for j in 0..3 {
            let h = 65024 + 4 * i + j;
            assert!(!used[h]);
            used[h] = true;
        }
    }
    let raw = &raw[PLAN_BYTES..];
    let fields = |r: &[u8]| {
        r.chunks_exact(24)
            .map(|part| {
                F::new(std::array::from_fn(|j| {
                    K::from_le_bytes(part[8 * j..8 * j + 8].try_into().unwrap())
                }))
            })
            .collect::<Vec<_>>()
    };
    let m = fields(&raw[..47 * 24]);
    let v = &m[24..];
    let raw = &raw[47 * 24..];
    let (n0, n1, n2) = match u32::from_le_bytes(raw[..4].try_into().unwrap()) {
        5 => (43, 31, 22),
        8 => (27, 22, 17),
        _ => panic!(),
    };
    let draws = fields(&raw[4..772]);
    let indices: Vec<u32> = raw[772..]
        .chunks_exact(4)
        .map(|s| u32::from_be_bytes(s.try_into().unwrap()))
        .collect();
    assert_eq!(indices.len(), n0 + n1 + n2);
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
    let mut matrix = restricted.clone();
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
    let mut sub: Vec<Vec<K>> = restricted.iter().map(|r| r[..256].to_vec()).collect();
    let s = reduce(&mut sub).len();
    let mut full = high.clone();
    let rank = reduce(&mut full).len();
    println!(
        "low minimum {min}/3 high rank {}/{} across {} rows, full-free X blocks {}, S-only rank {s}",
        piv.len(),
        rank,
        matrix.len(),
        free.len()
    );

    assert_eq!(min, 3);
    assert_eq!(piv.len(), rank);
    assert!(m[0] != Z && m[0] != I);
    let mut ws = vec![wire_coefficients(&plan, &m)];
    for i in 0..22 {
        ws.push(collapse(&ws[i], v[i]));
    }
    let det = v[21] * ws[21][0] + (I + v[21]) * ws[21][1];
    assert_ne!(det, Z);
    // The old contiguous allocation had no room for this correction.
    let first = p3_native_trace::START;
    assert!(used[first..first + 256].iter().filter(|&&v| !v).count() >= 3);
    let mut all = Vec::new();
    for f in (0..matrix[0].len())
        .rev()
        .filter(|x| !piv.contains(x))
        .take(4)
    {
        let stage = std::time::Instant::now();
        let x = kernel_row(&matrix, &piv, f);
        let mut d = x[..256].to_vec();
        d.extend_from_slice(&x[..256]);
        for (&i, &t) in free.iter().zip(&x[256..]) {
            d[i] += t;
        }
        assert!(
            high.iter()
                .all(|r| r.iter().zip(&d).fold(O, |s, (&a, &b)| s + a * b) == O)
        );
        test_extra(&d, &indices, n0, n1, if n0 == 43 { 16 } else { 19 });
        all.extend(filtered(&d, &ws, &m, &expand(&eq(&coins[..4])), &plan));
        let mut basis = all.clone();
        let wire_rank = binary_rank(&mut basis);
        println!(
            "high vector {f} wire rank {wire_rank}/{} in {:?}",
            WIDTH * 64,
            stage.elapsed()
        );
        if wire_rank == WIDTH * 64 {
            return;
        }
    }
    panic!("wire projections not full rank");
}
