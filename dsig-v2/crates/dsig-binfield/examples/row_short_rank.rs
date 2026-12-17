//! Isolated GF192 fixed-coin rank diagnostic. No witness, key or payment.
//! Uses the actual JSP2 base field and the cubic Z^3=Z+1.
use dsig_binfield::GF2_64 as K;
use std::ops::{BitXor, Mul};

#[derive(Clone, Copy, PartialEq, Debug)]
struct E([K; 3]);
impl E {
    const ZERO: Self = Self([K(0); 3]);
    const ONE: Self = Self([K(1), K(0), K(0)]);
    fn base(k: K) -> Self {
        Self([k, K(0), K(0)])
    }
}
impl BitXor for E {
    type Output = Self;
    fn bitxor(self, y: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] ^ y.0[i]))
    }
}
impl Mul for E {
    type Output = Self;
    fn mul(self, y: Self) -> Self {
        let [a, b, c] = self.0;
        let [u, v, w] = y.0;
        let h = b * w ^ c * v;
        let t = c * w;
        Self([a * u ^ h, a * v ^ b * u ^ h ^ t, a * w ^ b * v ^ c * u ^ t])
    }
}

const N: usize = 3072;
const Q: usize = 162;
const R: usize = 32;
const C: usize = 512;
const PAD: usize = 176;
const FREE: usize = 128;
const OUT: usize = 192 + 30;

fn eq(x: &[E]) -> Vec<E> {
    let mut t = vec![E::ONE];
    for &a in x {
        for i in 0..t.len() {
            let p = t[i] * a;
            t[i] = t[i] ^ p;
            t.push(p);
        }
    }
    t
}

// First 3072 points of a 4096-point affine evaluation domain, with
// nested normalized additive polynomials as the monomial basis.
fn weights(i: usize) -> Vec<K> {
    let mut x = K((4096 + i) as u64);
    let mut basis: Vec<K> = (0..9).map(|j| K(1 << j)).collect();
    let mut row = vec![K(1)];
    for j in 0..9 {
        for k in 0..row.len() {
            row.push(row[k] * x)
        }
        if j < 8 {
            let p = basis[j + 1];
            let s = (p * p ^ p).inverse();
            x = (x * x ^ x) * s;
            for b in &mut basis[j + 1..] {
                *b = (*b * *b ^ *b) * s;
            }
            assert_eq!(basis[j + 1], K(1));
        }
    }
    row
}
fn reduce(rows: &mut [Vec<K>], cols: usize) -> Vec<usize> {
    let mut pivots = vec![];
    for i in 0..cols {
        let k = pivots.len();
        let Some(j) = (k..rows.len()).find(|&j| rows[j][i] != K(0)) else {
            continue;
        };
        rows.swap(k, j);
        let scale = rows[k][i].inverse();
        for x in &mut rows[k][i..] {
            *x *= scale
        }
        let pivot = rows[k].clone();
        for (h, r) in rows.iter_mut().enumerate() {
            if h == k || r[i] == K(0) {
                continue;
            }
            let v = r[i];
            for (x, &u) in r[i..].iter_mut().zip(&pivot[i..]) {
                *x ^= v * u
            }
        }
        pivots.push(i);
        if pivots.len() == rows.len() {
            break;
        }
    }
    pivots
}

fn image<const L: usize>(
    uniform: [usize; L],
    j: usize,
    shift: &[K],
    right: &[E],
    w: &[E],
    r: &[E],
) -> Vec<K> {
    let mut f = [E::ZERO; R];
    let mut g = [E::ZERO; R];
    let mut out = vec![K(0); OUT];
    for (&i, &s) in uniform.iter().zip(shift) {
        for (limb, k) in right[i * C + j].0.into_iter().enumerate() {
            let mut value = k.0;
            while value != 0 {
                out[64 * limb + value.trailing_zeros() as usize] ^= s;
                value &= value - 1;
            }
        }
        f[i] = E::base(s);
    }
    for i in 0..R {
        g[i] = w[i * C + j]
    }
    let mut size = R;
    for (round, &t) in r.iter().enumerate() {
        size /= 2;
        let (mut c0, mut c2) = (E::ZERO, E::ZERO);
        for i in 0..size {
            let (u, v) = (f[2 * i], g[2 * i]);
            let (df, dg) = (u ^ f[2 * i + 1], v ^ g[2 * i + 1]);
            c0 = c0 ^ u * v;
            c2 = c2 ^ df * dg;
            f[i] = u ^ df * t;
            g[i] = v ^ dg * t;
        }
        let p = 192 + round * 6;
        out[p..p + 3].copy_from_slice(&c0.0);
        out[p + 3..p + 6].copy_from_slice(&c2.0);
    }
    assert_eq!(f[0], E::ZERO);
    out
}

fn run<const L: usize>(seed: u64, uniform: [usize; L]) -> usize {
    let mut z = seed;
    let mut rng = || {
        z ^= z << 13;
        z ^= z >> 7;
        z ^= z << 17;
        z
    };
    let mut points: Vec<_> = (0..N).collect();
    for k in 0..Q {
        points.swap(k, k + rng() as usize % (N - k));
    }
    let indices = &points[..Q];
    let mut eval: Vec<_> = indices.iter().map(|&i| weights(i)).collect();
    let pivots = reduce(&mut eval, PAD);
    assert_eq!(pivots, (0..Q).collect::<Vec<_>>());
    let mut bad = vec![weights(0), weights(0)];
    assert_eq!(reduce(&mut bad, PAD).len(), 1);
    let mut draw = || E([K(rng()), K(rng()), K(rng())]);
    let r = [(); 5].map(|_| draw());
    let lambda = eq(&r);
    let mut map: Vec<Vec<K>> = (0..3)
        .map(|k| uniform.map(|i| lambda[i].0[k]).to_vec())
        .collect();
    let piv = reduce(&mut map, uniform.len());
    assert_eq!(piv.len(), 3);
    let table = eq(&[(); 14].map(|_| draw()));
    let alpha = draw();
    let mut power = E::ONE;
    let powers = [(); 192].map(|_| {
        let q = power;
        power = power * alpha;
        q
    });
    let mut right = vec![E::ZERO; R * C];
    let mut w = right.clone();
    // The bank is zero on the uniform rows. On every other row
    // the perturbation f is zero, so bank terms never enter the image.
    for i in uniform {
        for j in 0..C {
            let a = table[(i ^ ((i & 3) << 3)) * C + (j >> 1) + ((j & 1) << 8)];
            right[i * C + j] = a;
            let mut value = E::ZERO;
            for (l, x) in a.0.into_iter().enumerate() {
                for k in 0..64 {
                    if (x.0 >> k) & 1 != 0 {
                        value = value ^ powers[l * 64 + k];
                    }
                }
            }
            w[i * C + j] = value;
        }
    }
    let mut rows = Vec::new();
    for free in (0..uniform.len()).filter(|j| !piv.contains(j)) {
        let mut shift = [K(0); L];
        shift[free] = K(1);
        for (i, &p) in piv.iter().enumerate() {
            shift[p] = map[i][free]
        }
        let unit = |j| image(uniform, j, &shift, &right, &w, &r);
        let basis: Vec<_> = pivots.iter().map(|&j| unit(j)).collect();
        for j in Q..Q + FREE {
            let mut delta = unit(j);
            for (b, v) in basis.iter().zip(&eval) {
                for (out, &x) in delta.iter_mut().zip(b) {
                    *out ^= v[j] * x
                }
            }
            rows.push(delta);
        }
    }
    let rank = reduce(&mut rows, OUT).len();
    // A full Merkle tree on 4096 slots, paying even for padding siblings.
    let mut frontier = indices.to_vec();
    let mut hashes = 0;
    for _ in 0..12 {
        let n = frontier.len();
        for v in &mut frontier {
            *v >>= 1
        }
        frontier.sort_unstable();
        frontier.dedup();
        hashes += 2 * frontier.len() - n;
    }
    let opening =
        32 + Q * R * 8 + 32 * hashes + C * 24 + (C - Q) * 24 + 8 * Q + 64 * 24 + 10 * 24 + 8;
    if rank == 219 {
        println!(
            "uniform={uniform:?} seed={seed} samples={} fold={} joint={rank}/{OUT} siblings={hashes} opening={opening}",
            pivots.len(),
            piv.len()
        );
    }
    rank
}
fn main() {
    for seed in [23, 24, 25, 79, 80, 81] {
        assert_eq!(run(seed, [3, 7, 10, 14, 17, 21, 24, 28]), 213);
        assert_eq!(run(seed, [0, 4, 6, 7, 11, 13, 30]), 219);
    }
}
