//! The slab verifier's receivers in Rust, on unboxed field elements.
//!
//! [`word_rows`], [`wiring`], [`intmul`], [`arx`] and [`flat`] (the claim batch, the hiding product
//! check and the bank fold) compute what `Dsig.Verifier.WordRowsC.receive`, `WiringC.receive`,
//! `IntMulC.receive`, `ArxC.receive`, `ClaimBatchC.receive`, `SealC.check` and `SealC.fold` compute:
//! the same draws, messages, products and checks in the same order, so transcripts, claims and the
//! hiding mode's queries are those of the compiled Lean. What differs is how the public values are
//! found. The compiled code evaluates a statement's weight one handle at a time through
//! `extern "C"` operations; here the word rows and the wiring are read once into a
//! [`bands::Bands`] program (runs of consecutive indices against consecutive positions), which is
//! then evaluated at the drawn point by the field's slice kernels, for all of the wiring's touched
//! blocks in one pass, across the pool, and the other receivers hold field elements and use the
//! closed forms their modules state.
//!
//! **Obligation.** No theorem covers this module: its specification is the Lean code, whose
//! meaning is proved (`Dsig.Verifier.WordRowsCEval`, `WiringCEval`, `WiringCRun.receive_model`,
//! `IntMulCReceiveSound`, `ArxCSound`, `ClaimBatchCSound`).
//! The compiled Lean stays linked and is the oracle of this crate's tests
//! ([`crate::flat_lean::Receivers::Lean`], `slab_circuit::verify_transparent_with`, `parity`): the
//! weights and targets must be equal field elements, and whole receives must leave equal
//! transcripts, claims and verdicts.
pub(crate) mod arx;
pub(crate) mod bands;
pub(crate) mod flat;
pub(crate) mod intmul;
#[cfg(test)]
mod parity;
pub(crate) mod wiring;
pub(crate) mod word_rows;

use dsig_binfield::ChallengeField;
use dsig_binfield::poly::eq_table;

use crate::hidden::Val;

/// `ceil(log2 x)`, `0` for `x <= 1` (Lean `clog`).
#[inline]
pub(crate) fn clog(x: u64) -> u32 {
    if x <= 1 { 0 } else { 64 - (x - 1).leading_zeros() }
}

/// The variables of one table of [`Eq`].
const EQ_PART: usize = 12;

/// `eq(point, .)`: a product of tables of at most `2^EQ_PART` entries, the low coordinates first.
pub(crate) struct Eq<E> {
    /// Each table with the shift of its index.
    pub(crate) parts: Vec<(u32, Vec<E>)>,
}

impl<E: ChallengeField> Eq<E> {
    pub(crate) fn new(point: &[E]) -> Self {
        let n = point.len();
        let count = n.div_ceil(EQ_PART);
        let mut parts = Vec::with_capacity(count);
        let mut at = 0;
        for k in 0..count {
            let len = (n - at).div_ceil(count - k);
            parts.push((at as u32, eq_table(&point[at..at + len])));
            at += len;
        }
        Self { parts }
    }

    /// `eq(point, i)`, reading the point's low bits of `i`.
    #[inline]
    pub(crate) fn at(&self, i: u64) -> E {
        let mut parts = self.parts.iter().map(|(shift, t)| t[(i >> shift) as usize & (t.len() - 1)]);
        let first = parts.next().unwrap_or(E::ONE);
        parts.fold(first, |v, x| v * x)
    }
}

/// `eq(point, i)` by its product, the point's bits of `i` only (`i`'s bits from 64 on are zero).
pub(crate) fn eq_at<E: ChallengeField>(point: &[E], i: u64) -> E {
    point.iter().enumerate().fold(E::ONE, |v, (u, &x)| v * if u < 64 && (i >> u) & 1 == 1 { x } else { E::ONE ^ x })
}

/// `prod_i (1 + a_i + b_i)`: `eq(a, b)` in characteristic two.
pub(crate) fn eq_points<E: ChallengeField>(a: &[E], b: &[E]) -> E {
    a.iter().zip(b).fold(E::ONE, |v, (&x, &y)| v * (E::ONE ^ x ^ y))
}

/// The claim after a round `[c0, c2]` of degree two at `r`, whose linear coefficient is
/// `claim + c2`.
pub(crate) fn quad_next<E: ChallengeField, V: Val<E>>(claim: V, msg: Vec<V>, r: E) -> V {
    let [c0, c2]: [V; 2] = msg.try_into().unwrap_or_else(|_| unreachable!("a round of two values"));
    c0 + (claim + c2.clone() + c2 * r) * r
}

/// `sum_{x < end} eq(point, x)` for `end <= 2^point.len()`: every bit of `end` that is set closes the
/// cube of the indices below it with the same higher bits.
pub(crate) fn eq_below<E: ChallengeField>(point: &[E], end: u64) -> E {
    if point.len() < 64 && end >> point.len() != 0 {
        return E::ONE;
    }
    let (mut acc, mut pre) = (E::ZERO, E::ONE);
    for (u, &z) in point.iter().enumerate().rev() {
        if u < 64 && (end >> u) & 1 == 1 {
            acc ^= pre * (E::ONE ^ z);
            pre *= z;
        } else {
            pre *= E::ONE ^ z;
        }
    }
    acc
}

/// `sum_{k < count} eq(z, k) eq(w, base + k s)` by the carry automaton (`WiringC.affine`): a row
/// holds, per comparison of the instance prefix with the count's, the sums by carry.
fn affine<E: ChallengeField>(z: &[E], w: &[E], base: u64, s: u64, count: u64) -> E {
    let bits = z.len();
    let full = count == 1 << bits;
    let l = s as usize + 2;
    // `past[c]`: prefixes at or past the count's; `below[c]`: those below it.
    let (mut past, mut below) = (vec![E::ZERO; l], vec![E::ZERO; l]);
    past[0] = E::ONE;
    let cnt = if full { 0 } else { count };
    for j in 0..bits {
        let (bb, cb) = ((base >> j & 1) as usize, cnt >> j & 1 == 1);
        let (zk, wk) = (z[j], w[j]);
        let p11 = zk * wk;
        // The weights of (instance bit, position bit).
        let p = [[E::ONE ^ zk ^ wk ^ p11, wk ^ p11], [zk ^ p11, p11]];
        let next = |ncmp: bool, nc: usize| {
            let mut v = E::ZERO;
            for (u, pu) in p.iter().enumerate() {
                for (e, &pue) in pu.iter().enumerate() {
                    let (tt, m) = (2 * nc + e, bb + if u == 1 { s as usize } else { 0 });
                    if m > tt || tt - m >= l {
                        continue;
                    }
                    let c = tt - m;
                    let cell = if (u == 1) == cb {
                        if ncmp { past[c] } else { below[c] }
                    } else if ncmp == (u == 1) {
                        past[c] ^ below[c]
                    } else {
                        E::ZERO
                    };
                    if cell != E::ZERO {
                        v ^= pue * cell;
                    }
                }
            }
            v
        };
        let np: Vec<E> = (0..l).map(|nc| next(true, nc)).collect();
        let nb: Vec<E> = if full { vec![E::ZERO; l] } else { (0..l).map(|nc| next(false, nc)).collect() };
        (past, below) = (np, nb);
    }
    let row = if full { &past } else { &below };
    let hi = &w[bits..];
    row.iter().enumerate().filter(|(_, x)| **x != E::ZERO).fold(E::ZERO, |v, (c, &x)| v ^ x * eq_at(hi, (base >> bits) + c as u64))
}

/// Whether [`stride_sum`] has its closed form for `z` of `zn` coordinates and `w` of `wn`.
pub(crate) fn stride_closed(zn: usize, wn: usize, base: u64, stride: u64, count: u64) -> bool {
    let tz = if stride == 0 { 0 } else { stride.trailing_zeros() as usize };
    let s = stride >> tz;
    zn < 64 && tz <= wn && zn <= wn - tz && count <= 1 << zn && base < 1 << 62 && s < 1 << 32 && (s <= 256 || s <= count / 4)
}

/// `sum_{k < count} eq(z, k) eq(w, base + k stride)` (`WiringC.strideSum`), `w` at most 64
/// coordinates: the stride's low zero bits factored out and the automaton on the rest, or term by
/// term where its conditions fail or the stride's odd part is wide and the count small.
pub(crate) fn stride_sum<E: ChallengeField>(z: &[E], w: &[E], base: u64, stride: u64, count: u64) -> E {
    let tz = if stride == 0 { 0 } else { stride.trailing_zeros() as usize };
    let s = stride >> tz;
    if stride_closed(z.len(), w.len(), base, stride, count) {
        return eq_at(&w[..tz], base) * affine(z, &w[tz..], base >> tz, s, count);
    }
    (0..count).fold(E::ZERO, |v, k| {
        let e = eq_at(w, base.wrapping_add(k.wrapping_mul(stride)));
        if e == E::ZERO { v } else { v ^ e * eq_at(z, k) }
    })
}

/// `sum_{k < count} sum_{b < width} eq(rk, k) eq(rb, b) eq(w, start + k stride + b)`
/// (`WiringC.stridedSide`), `w` at most 64 coordinates.
pub(crate) fn strided_side<E: ChallengeField>(rk: &[E], rb: &[E], w: &[E], start: u64, stride: u64, count: u64, width: u64) -> E {
    let (b, n) = (rb.len(), w.len());
    if b < 64 && b <= n && stride & ((1 << b) - 1) == 0 && 1 <= width && width <= 1 << b && start < 1 << 62 {
        // The run splits into its part in the block of `start` and its part in the next.
        let lo = start & ((1 << b) - 1);
        let (eb, ew) = (eq_table(rb), eq_table(&w[..b]));
        let split = width.min((1 << b) - lo) as usize;
        let d0 = E::dot(&eb[..split], &ew[lo as usize..lo as usize + split]);
        let mut v = d0 * stride_sum(rk, &w[b..], start >> b, stride >> b, count);
        if split < width as usize {
            let d1 = E::dot(&eb[split..width as usize], &ew[..width as usize - split]);
            v ^= d1 * stride_sum(rk, &w[b..], (start >> b) + 1, stride >> b, count);
        }
        return v;
    }
    (0..count).fold(E::ZERO, |v, k| {
        (0..width).fold(v, |v, x| {
            let e = eq_at(w, start.wrapping_add(k.wrapping_mul(stride)).wrapping_add(x));
            if e == E::ZERO { v } else { v ^ e * eq_at(rk, k) * eq_at(rb, x) }
        })
    })
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use dsig_binfield::{BinExt, GF2_64};
    use dsig_field::rng::XofRng;

    pub(crate) fn rand(rng: &mut XofRng, n: usize) -> Vec<BinExt> {
        (0..n).map(|_| BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))).collect()
    }

    /// The closed forms against the sums they are named for.
    #[test]
    fn scalar_sums_are_the_plain_sums() {
        let mut rng = XofRng::from_seed([0x31; 32]);
        for n in 0..7usize {
            let z = rand(&mut rng, n);
            let e = Eq::new(&z);
            let mut sum = BinExt::ZERO;
            for i in 0..1u64 << n {
                assert_eq!(eq_below(&z, i), sum);
                assert_eq!(e.at(i), eq_at(&z, i));
                sum ^= eq_at(&z, i);
            }
            assert_eq!(eq_below(&z, 1 << n), sum);
        }
        let z = rand(&mut rng, 27);
        let e = Eq::new(&z);
        for _ in 0..50 {
            let i = rng.next_u64() & ((1 << 27) - 1);
            assert_eq!(e.at(i), eq_at(&z, i));
        }
        for kv in 0..5usize {
            for count in 1..=1u64 << kv {
                for stride in [0u64, 1, 2, 3, 5, 8, 12, 64, 300, 1 << 9] {
                    for base in [0u64, 1, 7, 63, 100] {
                        let (z, w) = (rand(&mut rng, kv), rand(&mut rng, 15));
                        let want = (0..count).fold(BinExt::ZERO, |v, k| v ^ eq_at(&z, k) * eq_at(&w, base + k * stride));
                        assert_eq!(stride_sum(&z, &w, base, stride, count), want, "kv {kv} count {count} stride {stride} base {base}");
                    }
                }
            }
        }
        for width in [1u64, 2, 3, 13, 16, 64, 100] {
            for stride in [0u64, 1, 7, 16, 64, 128, 192] {
                for count in [1u64, 3, 4, 5] {
                    for start in [0u64, 1, 60, 63, 100] {
                        let (rk, rb) = (rand(&mut rng, clog(count) as usize), rand(&mut rng, clog(width) as usize));
                        let w = rand(&mut rng, 12);
                        let mut want = BinExt::ZERO;
                        for k in 0..count {
                            for b in 0..width {
                                want ^= eq_at(&rk, k) * eq_at(&rb, b) * eq_at(&w, start + k * stride + b);
                            }
                        }
                        assert_eq!(strided_side(&rk, &rb, &w, start, stride, count, width), want, "{width} {stride} {count} {start}");
                    }
                }
            }
        }
    }
}
