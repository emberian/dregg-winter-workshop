//! Host algebra regression, see sbf-multipoint.md. Counts mixed-field products,
//! not ticks, memory traffic or base-field operations. No change to the proof.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct K(u64);
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct E([K; 5]);
impl K {
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    fn square(self) -> Self {
        self * self
    }
    fn inverse(self) -> Self {
        assert_ne!(self, K::ZERO);
        let mut a = self;
        for _ in 1..63 {
            a = a.square() * self;
        }
        a.square()
    }
}
impl std::ops::Mul for K {
    type Output = Self;
    fn mul(self, b: Self) -> Self {
        let mut x = self.0;
        let mut b = b.0;
        let mut o = 0;
        while b != 0 {
            if b & 1 != 0 {
                o ^= x;
            }
            b >>= 1;
            x = (x << 1) ^ ((x >> 63) * 0x1b);
        }
        Self(o)
    }
}
impl E {
    const ZERO: Self = Self([K::ZERO; 5]);
    fn mul_gf64(self, b: K) -> Self {
        Self(self.0.map(|x| x * b))
    }
}
impl std::ops::BitXor for K {
    type Output = Self;
    fn bitxor(self, x: Self) -> Self {
        Self(self.0 ^ x.0)
    }
}
impl std::ops::BitXor for E {
    type Output = Self;
    fn bitxor(self, x: Self) -> Self {
        Self(std::array::from_fn(|i| self.0[i] ^ x.0[i]))
    }
}
impl std::ops::BitXorAssign for K {
    fn bitxor_assign(&mut self, x: Self) {
        *self = *self ^ x
    }
}
impl std::ops::BitXorAssign for E {
    fn bitxor_assign(&mut self, x: Self) {
        *self = *self ^ x
    }
}
fn read_element(input: &[u8; 40]) -> E {
    E(std::array::from_fn(|i| {
        K(u64::from_le_bytes(
            input[i * 8..i * 8 + 8].try_into().unwrap(),
        ))
    }))
}
use std::path::Path;

#[derive(Default)]
struct Meter(usize);
impl Meter {
    fn scale(&mut self, a: E, b: K) -> E {
        if b == K::ONE {
            return a;
        }
        if b == K::ZERO {
            return E::ZERO;
        }
        self.0 += 1;
        a.mul_gf64(b)
    }
}

fn scales() -> [K; 13] {
    let mut s = [K::ZERO; 13];
    for j in 0..13 {
        let mut x = K(1 << (j + 1));
        for &r in &s[..j] {
            x = (x.square() ^ x) * r;
        }
        s[j] = (x.square() ^ x).inverse();
    }
    s
}
fn coordinates(i: u32, s: &[K; 13]) -> [K; 9] {
    let mut x = K((1 << 23) | (u64::from(i) << 5));
    for &r in &s[..5] {
        x = (x.square() ^ x) * r;
    }
    let mut p = [x; 9];
    for j in 1..9 {
        x = (x.square() ^ x) * s[4 + j];
        p[j] = x;
    }
    p
}

fn direct(m: &mut Meter, a: &[E], p: &[K]) -> E {
    if a.len() == 1 {
        return a[0];
    }
    let k = (a.len() - 1).ilog2() as usize;
    let (lo, hi) = a.split_at(1 << k);
    let u = direct(m, lo, p);
    let v = direct(m, hi, p);
    u ^ m.scale(v, p[k])
}

// Let b_j = lead_j * L_j, where L_j is monic and linearized.
// L_0 = X and L_(j+1) = L_j² + L_j/lead_j. First absorb products
// of leading coefficients into Y. Combining by a monic L_j makes
// its highest term a plain shift.
fn monomial(m: &mut Meter, a: &[E], s: &[K; 13], nested: bool) -> Vec<E> {
    let mut lead = [K::ONE; 9];
    let mut poly = vec![vec![K::ONE]];
    for j in 0..8 {
        lead[j + 1] = lead[j].square() * s[j + 5];
        let mut q = vec![K::ZERO; j + 2];
        let inv = lead[j].inverse();
        for (i, &v) in poly[j].iter().enumerate() {
            q[i] ^= v * inv;
            q[i + 1] ^= v.square();
        }
        poly.push(q);
    }
    let mut values = a.to_vec();
    for (d, x) in values.iter_mut().enumerate() {
        let mut scale = K::ONE;
        for j in 1..9 {
            if d & (1 << j) != 0 {
                scale = scale * lead[j];
            }
        }
        *x = m.scale(*x, scale);
    }
    if nested {
        // Replace powers of L_(j+1) with powers of L_j, one bit at a time.
        // (X² + c X)^(2^k) = X^(2^(k+1)) + c^(2^k) X^(2^k).
        for j in (0..8).rev() {
            let mut c = lead[j].inverse();
            let mut half = 2 << j;
            while half < values.len() {
                for group in values.chunks_mut(2 * half) {
                    for i in half..group.len() {
                        let v = group[i];
                        group[i - half / 2] ^= m.scale(v, c);
                    }
                }
                half *= 2;
                c = c.square();
            }
        }
        return values;
    }
    for (j, q) in poly.iter().enumerate() {
        let half = 1 << j;
        for group in values.chunks_mut(2 * half) {
            // Walk low to high so every lower shifted term lands on
            // a coefficient whose original value was already consumed.
            for i in half..group.len() {
                let v = group[i];
                for (bit, &c) in q[..j].iter().enumerate() {
                    group[i - half + (1 << bit)] ^= m.scale(v, c);
                }
            }
        }
    }
    values
}

fn vanishing(points: &[K]) -> Vec<K> {
    let mut z = vec![K::ONE];
    for &p in points {
        z.push(K::ZERO);
        for j in (1..z.len()).rev() {
            z[j] = z[j - 1] ^ z[j] * p;
        }
        z[0] = z[0] * p;
    }
    z
}

fn kara(m: &mut Meter, a: &[E], b: &[K]) -> Vec<E> {
    let n = a.len();
    assert_eq!(n, b.len());
    if n == 1 {
        return vec![m.scale(a[0], b[0])];
    }
    let h = n / 2;
    let (al, ah) = a.split_at(h);
    let (bl, bh) = b.split_at(h);
    let sa: Vec<_> = (0..h).map(|i| al[i] ^ ah[i]).collect();
    let sb: Vec<_> = (0..h).map(|i| bl[i] ^ bh[i]).collect();
    let l = kara(m, al, bl);
    let r = kara(m, ah, bh);
    let t = kara(m, &sa, &sb);
    let mut c = vec![E::ZERO; 2 * n - 1];
    for i in 0..n - 1 {
        c[i] ^= l[i];
        c[i + h] ^= t[i] ^ l[i] ^ r[i];
        c[i + n] ^= r[i];
    }
    c
}

// Online division in descending order. Partition the divisor offsets
// 1..=q into power-of-two blocks of size b <= first offset. Every b
// quotient coefficients are already known before this update can be
// needed. No reciprocal, padding of the committed Y or supplied hints.
fn rem(m: &mut Meter, a: &[E], points: &[K], cap: usize) -> Vec<E> {
    let q = points.len();
    if a.len() <= q {
        return a.to_vec();
    }
    let mut z = vanishing(points);
    z.reverse();
    let mut f = a.to_vec();
    f.reverse();
    let n = f.len() - q;
    let mut off = 1usize;
    let mut blocks = vec![];
    while off <= q {
        let b = 1 << cap.min(off).min(q + 1 - off).ilog2();
        blocks.push((off, b));
        off += b;
    }
    for end in 1..=n {
        for &(off, b) in &blocks {
            if end % b != 0 && end != n {
                continue;
            }
            let start = (end - 1) / b * b;
            let mut chunk = vec![E::ZERO; b];
            chunk[..end - start].copy_from_slice(&f[start..end]);
            let c = kara(m, &chunk, &z[off..off + b]);
            for (x, v) in f[start + off..].iter_mut().zip(c) {
                *x ^= v
            }
        }
    }
    f[n..].iter().rev().copied().collect()
}
fn eval(m: &mut Meter, a: &[E], points: &[K], cap: usize, leaf: usize) -> Vec<E> {
    let r = rem(m, a, points, cap);
    if points.len() <= leaf {
        return points
            .iter()
            .map(|&x| {
                r.iter()
                    .rev()
                    .copied()
                    .reduce(|v, c| m.scale(v, x) ^ c)
                    .unwrap()
            })
            .collect();
    }
    let (l, h) = points.split_at(points.len() / 2);
    let mut out = eval(m, &r, l, cap, leaf);
    out.extend(eval(m, &r, h, cap, leaf));
    out
}

fn check(path: &Path) {
    let file = |name: &str| std::fs::read(path.join(format!("row-{name}.bin"))).unwrap();
    let y: Vec<_> = file("y")
        .as_chunks::<40>()
        .0
        .iter()
        .map(read_element)
        .collect();
    assert_eq!(y.len(), 456);
    let claims: Vec<_> = file("claims")
        .as_chunks::<40>()
        .0
        .iter()
        .map(read_element)
        .collect();
    let tree = file("tree");
    let q = u32::from_be_bytes(tree[76..80].try_into().unwrap()) as usize;
    let s = scales();
    let mut m = Meter::default();
    let points: Vec<_> = tree[80..]
        .chunks_exact(288)
        .take(q)
        .enumerate()
        .map(|(i, c)| {
            let p = coordinates(u32::from_be_bytes(c[28..32].try_into().unwrap()), &s);
            assert_eq!(direct(&mut m, &y, &p), claims[i]);
            p[0]
        })
        .collect();
    let direct = m.0;
    m.0 = 0;
    let a = monomial(&mut m, &y, &s, false);
    let sparse = m.0;
    m.0 = 0;
    assert_eq!(a, monomial(&mut m, &y, &s, true));
    let conversion = m.0;
    println!("q={q} direct={direct} sparse={sparse} conversion={conversion}");
    for cap in [1, 8, 16, 32] {
        m.0 = 0;
        let r = rem(&mut m, &a, &points, cap);
        let root = m.0;
        for leaf in [q, 7] {
            m.0 = 0;
            assert_eq!(eval(&mut m, &r, &points, cap, leaf), claims);
            println!(
                "cap={cap} leaf={leaf} root={root} tail={} total={}",
                m.0,
                conversion + root + m.0
            );
        }
    }
}
fn main() {
    for path in std::env::args_os().skip(1) {
        check(Path::new(&path))
    }
}
