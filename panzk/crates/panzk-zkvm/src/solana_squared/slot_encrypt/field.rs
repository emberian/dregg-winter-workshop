// SPDX-License-Identifier: AGPL-3.0-or-later
//! Barycentric interpolation in GF(2^16) = GF(2)[X] / (X^16 + X^12 + X^3 + X + 1),
//! an element as a `u16` with bit `k` the coefficient of `X^k`, in time that
//! depends on the number of the values only. Each row contains one, eight or
//! sixteen independent evaluations at the same point. The first 16 input words
//! carry the key.

/// `X^16` reduced: `X^12 + X^3 + X + 1`.
const REDUCTION: u16 = 0x100b;

/// `X * a`.
#[inline(always)]
fn double(a: u16) -> u16 {
    (a << 1) ^ (REDUCTION & 0u16.wrapping_sub(a >> 15))
}

/// `a * b`, in constant time.
#[inline(always)]
fn mul(mut a: u16, mut b: u16) -> u16 {
    let mut z = 0;
    for _ in 0..16 {
        z ^= a & 0u16.wrapping_sub(b & 1);
        a = double(a);
        b >>= 1;
    }
    z
}

/// Sixteen elements in four words of four 16-bit lanes each, which gives a
/// product of two variables lane by lane without vector instructions, and
/// with them where the compiler finds them.
type Lanes = [u64; 4];
/// The lowest bit of every lane.
const LOW: u64 = 0x0001_0001_0001_0001;

fn splat(x: u16) -> Lanes {
    [u64::from(x) * LOW; 4]
}

fn lane(v: &Lanes, k: usize) -> u16 {
    (v[k / 4] >> (16 * (k % 4))) as u16
}

/// `a * b` in every lane, in constant time.
#[inline(always)]
fn mul_lanes(a: &Lanes, b: &Lanes) -> Lanes {
    let (mut a, mut b, mut z) = (*a, *b, [0; 4]);
    for _ in 0..16 {
        for i in 0..4 {
            let bit = b[i] & LOW;
            z[i] ^= a[i] & ((bit << 16).wrapping_sub(bit));
            // Doubling: the bit that leaves the lane comes back as
            // X^12 + X^3 + X + 1.
            let top = (a[i] >> 15) & LOW;
            a[i] = ((a[i] & !(LOW << 15)) << 1) ^ top ^ (top << 1) ^ (top << 3) ^ (top << 12);
            b[i] >>= 1;
        }
    }
    z
}

/// `a^(2^16 - 2)`: the inverse of a nonzero `a`, and zero for zero.
fn inv(a: u16) -> u16 {
    let mut r = a;
    for _ in 1..15 {
        r = mul(mul(r, r), a);
    }
    mul(r, r)
}

/// `sum_j weights[j] * rows[j]` for public weights and secret rows of `L`
/// elements. Each row is added to four of 64 sums, chosen by the four
/// nibbles of its weight; the sums are then folded by doubling. So the cost
/// per row is four additions, and memory is indexed by the weights only.
///
/// # Panics
/// If there are not as many weights as rows.
fn combine<'a, const L: usize>(
    weights: impl IntoIterator<Item = u16>,
    rows: impl IntoIterator<Item = &'a [u16; L]>,
) -> [u16; L] {
    let mut sums = [[[0u16; L]; 16]; 4];
    let mut rows = rows.into_iter();
    for w in weights {
        let row = rows.next().expect("a row for every weight");
        for (k, sums) in sums.iter_mut().enumerate() {
            add(&mut sums[usize::from(w >> (4 * k)) & 15], row);
        }
    }
    assert!(rows.next().is_none(), "a weight for every row");
    let mut out = [0u16; L];
    for bit in (0..16).rev() {
        out = out.map(double);
        for (nibble, sum) in sums[bit / 4].iter().enumerate() {
            if nibble >> (bit % 4) & 1 == 1 {
                add(&mut out, sum);
            }
        }
    }
    // Partial sums of secret rows do not stay on the stack.
    sums.as_flattened_mut().fill([0; L]);
    std::hint::black_box(&mut sums);
    out
}

#[inline(always)]
fn add<const L: usize>(dst: &mut [u16; L], src: &[u16; L]) {
    for (d, &s) in dst.iter_mut().zip(src) {
        *d ^= s;
    }
}

/// Interpolation from fixed distinct public points.
#[derive(Clone, Debug)]
struct Nodes {
    xs: Vec<u16>,
    /// `1 / prod_{j != i} (x_i - x_j)`.
    inverse_denominators: Vec<u16>,
}

impl Nodes {
    /// `None` if a point is repeated.
    fn new(xs: &[u16]) -> Option<Self> {
        let mut denominators = vec![1u16; xs.len()];
        for (j, &y) in xs.iter().enumerate() {
            // The factor of the point itself is replaced by one; a zero
            // factor anywhere else is a repeated point.
            for (i, (d, &x)) in denominators.iter_mut().zip(xs).enumerate() {
                *d = mul(*d, (x ^ y) | u16::from(i == j));
            }
        }
        // One inversion for all: running products forwards, then unwound.
        let mut running = Vec::with_capacity(xs.len());
        let mut product = 1;
        for &d in &denominators {
            running.push(product);
            product = mul(product, d);
        }
        if product == 0 {
            return None;
        }
        let mut inverse = inv(product);
        for (d, before) in denominators.iter_mut().zip(running).rev() {
            (*d, inverse) = (mul(inverse, before), mul(inverse, *d));
        }
        Some(Nodes {
            xs: xs.to_vec(),
            inverse_denominators: denominators,
        })
    }

    /// For each point `i`, the `w` with `p(at) = sum_i w[i] p(x_i)` for
    /// every polynomial `p` of degree below the number of points, at sixteen
    /// places `at` side by side. A place may be one of the points.
    fn weights16(&self, at: &Lanes) -> Vec<Lanes> {
        // w[i] = inverse_denominators[i] * prod_{j != i} (at - x_j).
        let minus = |x: u16| std::array::from_fn(|i| at[i] ^ splat(x)[i]);
        let mut weights: Vec<Lanes> = Vec::with_capacity(self.xs.len());
        let mut product = splat(1);
        for (&x, &d) in self.xs.iter().zip(&self.inverse_denominators) {
            weights.push(mul_lanes(&product, &splat(d)));
            product = mul_lanes(&product, &minus(x));
        }
        product = splat(1);
        for (w, &x) in weights.iter_mut().zip(&self.xs).rev() {
            *w = mul_lanes(w, &product);
            product = mul_lanes(&product, &minus(x));
        }
        weights
    }

    /// The values at the public `targets` of the `L` polynomials that take
    /// the secret values `rows[i]` at point `i`. A target may be a point.
    ///
    /// # Panics
    /// If there is not one row per point.
    fn evaluate<const L: usize>(&self, rows: &[[u16; L]], targets: &[u16]) -> Vec<[u16; L]> {
        let mut out = Vec::with_capacity(targets.len());
        for group in targets.chunks(16) {
            let mut at = [0; 4];
            for (k, &x) in group.iter().enumerate() {
                at[k / 4] |= u64::from(x) << (16 * (k % 4));
            }
            let weights = self.weights16(&at);
            for k in 0..group.len() {
                out.push(combine(weights.iter().map(|w| lane(w, k)), rows));
            }
        }
        out
    }
}

/// Disjoint, internally distinct point sets. The caller validates member
/// indices and uses points 1..=n for shares and n+1..=n+t for values.
pub fn interpolate(xs: &[u16], values: &[u16], targets: &[u16], width: usize) -> Vec<u16> {
    assert_eq!(values.len(), xs.len() * width);
    let nodes = Nodes::new(xs).expect("distinct points");
    match width {
        1 => at_targets::<1>(&nodes, values, targets),
        8 => at_targets::<8>(&nodes, values, targets),
        16 => at_targets::<16>(&nodes, values, targets),
        _ => panic!("a row holds one, eight or sixteen values"),
    }
}

fn at_targets<const W: usize>(nodes: &Nodes, values: &[u16], targets: &[u16]) -> Vec<u16> {
    let (rows, _) = values.as_chunks::<W>();
    nodes.evaluate(rows, targets).into_flattened()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn rank(mut rows: Vec<Vec<u16>>) -> usize {
        let mut r = 0;
        for c in 0..rows[0].len() {
            if let Some(i) = (r..rows.len()).find(|&i| rows[i][c] != 0) {
                rows.swap(i, r);
                for j in r + 1..rows.len() {
                    let (a, b) = (rows[r][c], rows[j][c]);
                    for k in c..rows[0].len() {
                        rows[j][k] = mul(a, rows[j][k]) ^ mul(b, rows[r][k]);
                    }
                }
                r += 1;
            }
        }
        r
    }
    #[test]
    fn privacy_rank() {
        for (width, t) in [(1, 21), (8, 7)] {
            let xs: Vec<_> = (33..33 + t as u16).collect();
            let shares = [2, 31, 14, 16, 21, 1, 3];
            let mut cols = vec![];
            for i in 16..t * width {
                let mut basis = vec![0; t * width];
                basis[i] = 1;
                cols.push(interpolate(&xs, &basis, &shares, width));
            }
            // Five shares have full rank on masks. Each extra share
            // reveals another width symbols of the key.
            for size in [4, 5, 6, 7] {
                let rows = (0..size * width)
                    .map(|i| cols.iter().map(|col| col[i]).collect())
                    .collect();
                assert_eq!(rank(rows), size.min(5) * width);
            }
        }
    }

    #[test]
    fn every_four_of_eight() {
        let xs = [9, 10, 11, 12];
        let input: Vec<_> = (0..32).map(|i| i * 1759).collect();
        let shares = interpolate(&xs, &input, &[1, 2, 3, 4, 5, 6, 7, 8], 8);
        for subset in (0u16..256).filter(|m| m.count_ones() == 4) {
            let pick: Vec<_> = (1..=8).filter(|i| subset & (1 << (i - 1)) != 0).collect();
            let vals: Vec<_> = pick
                .iter()
                .flat_map(|&i| &shares[i as usize * 8 - 8..i as usize * 8])
                .copied()
                .collect();
            assert_eq!(interpolate(&pick, &vals, &xs, 8), input);
        }
    }
}

#[cfg(test)]
#[test]
fn every_seventeen_of_nineteen() {
    let xs: Vec<u16> = (20..=36).collect();
    let input: Vec<u16> = (0..17).map(|i| i * 3607).collect();
    let targets: Vec<u16> = (1..=19).collect();
    let shares = interpolate(&xs, &input, &targets, 1);
    for i in 1..19 {
        for j in i + 1..=19 {
            let (pick, values): (Vec<_>, Vec<_>) = targets
                .iter()
                .copied()
                .zip(shares.iter().copied())
                .filter(|&(x, _)| x != i && x != j)
                .unzip();
            assert_eq!(interpolate(&pick, &values, &xs, 1), input);
        }
    }
}
