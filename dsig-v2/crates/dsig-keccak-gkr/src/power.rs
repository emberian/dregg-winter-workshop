//! A challenge field `E` (`GF(2^320)` or `GF(2^192)`) in the power basis of a challenge `s`: an
//! element is its `E::BITS` coefficients on `1, s, ..., s^(BITS - 1)`, so a product by a binary
//! polynomial of small degree is a carry-less product, and a sum of such products is reduced to a
//! field element once, by evaluating it at `s`. The coefficients are kept in five words at either
//! field (the words above `E::WORDS` are zero at `GF(2^192)`), so the row kernels of
//! [`crate::mixed`] are the same code at both.
//!
//! The basis exists when `s` generates the field over `F_2`, which fails exactly when `s` lies in
//! a proper subfield, all of which lie in a maximal one, `GF(2^(BITS / p))` for a prime `p` of
//! `BITS`: `GF(2^160)` and `GF(2^64)` at 320 bits, `GF(2^96)` and `GF(2^64)` at 192.
//! [`draw_generator`] is how both parties draw such an `s`: the probability of a redraw is below
//! `2^-159` at 320 bits and `2^-95` at 192.

use dsig_binfield::{BinExt, BinTranscript, ChallengeField};
#[cfg(test)]
use dsig_binfield::GF2_64;

/// Coefficients of a power-basis element, low word first.
pub(crate) type Poly5 = [u64; 5];
/// A sum of products of power-basis elements by polynomials of degree below 64 (degree below 383).
pub(crate) type Poly6 = [u64; 6];

/// Words of [`Poly5`]: the widest challenge field's.
const POLY_WORDS: usize = 5;

/// Bytes above word five a reduced product may have (degree below 344).
const FOLD_BYTES: usize = 3;

/// Words of an accumulated product, and bytes of its evaluation tables.
const EVAL_WORDS: usize = 6;
const EVAL_BYTES: usize = 8 * EVAL_WORDS;

/// Whether `s` lies outside every maximal proper subfield of `E`: `GF(2^(BITS / p))` for each
/// prime `p` of `BITS`.
pub fn generates<E: ChallengeField>(s: E) -> bool {
    let mut n = E::BITS;
    let mut p = 2;
    while n > 1 {
        if n % p == 0 {
            let mut t = s;
            for _ in 0..E::BITS / p {
                t = t.square();
            }
            if t == s {
                return false;
            }
            while n % p == 0 {
                n /= p;
            }
        }
        p += 1;
    }
    true
}

/// Draw `s` with `label`, again while it lies in a proper subfield.
pub(crate) fn draw_generator<E: ChallengeField>(t: &mut BinTranscript) -> E {
    loop {
        let s = t.challenge_field::<E>();
        if generates(s) {
            return s;
        }
    }
}

pub struct PowerBasis<E: ChallengeField = BinExt> {
    /// `to_poly` by bytes: entry `[d][v]` is the power-basis form of the standard-basis element
    /// whose byte `d` is `v` and whose other bytes are zero.
    to_poly: Vec<[Poly5; 256]>,
    /// Evaluation at `s` by bytes: entry `[d][v]` is `sum_b v_b s^(8 d + b)`.
    eval: Vec<[E; 256]>,
    /// Reduction of the bits `320..344` by bytes: entry `[d][v]` is the power-basis form of
    /// `sum_b v_b s^(320 + 8 d + b)`, so a polynomial of degree below 344 has the value at `s` of
    /// one of five words.
    fold: Vec<[Poly5; 256]>,
}

impl<E: ChallengeField> PowerBasis<E> {
    /// `None` when `s` does not generate the field.
    pub(crate) fn new(s: E) -> Option<Self> {
        const { assert!(E::WORDS <= POLY_WORDS) };
        let (bits, words) = (E::BITS, E::WORDS);
        // Row `b` is `(s^b | e_b)`; reducing the left halves to the identity leaves row `t` as
        // `(e_t | c)` with `sum_b c_b s^b = e_t`, since every row operation keeps
        // `left = sum_b right_b s^b`.
        let mut rows: Vec<[u64; 2 * POLY_WORDS]> = Vec::with_capacity(bits);
        let mut p = E::ONE;
        for b in 0..bits {
            let mut row = [0u64; 2 * POLY_WORDS];
            for (k, c) in p.words().iter().enumerate() {
                row[k] = c.0;
            }
            row[POLY_WORDS + b / 64] = 1 << (b % 64);
            rows.push(row);
            p *= s;
        }
        for t in 0..bits {
            let (w, bit) = (t / 64, t % 64);
            let pivot = (t..bits).find(|&r| rows[r][w] >> bit & 1 == 1)?;
            rows.swap(t, pivot);
            let piv = rows[t];
            for (r, row) in rows.iter_mut().enumerate() {
                // Branch-free: every other row with bit `t` set takes the pivot row.
                let m = 0u64.wrapping_sub((row[w] >> bit) & 1 & (r != t) as u64);
                for k in 0..2 * POLY_WORDS {
                    row[k] ^= piv[k] & m;
                }
            }
        }
        let mut to_poly = vec![[[0u64; POLY_WORDS]; 256]; 8 * words];
        for (d, table) in to_poly.iter_mut().enumerate() {
            for v in 1usize..256 {
                let low = v.trailing_zeros() as usize;
                let prev = table[v & (v - 1)];
                let unit: Poly5 = rows[8 * d + low][POLY_WORDS..].try_into().expect("five words");
                table[v] = core::array::from_fn(|k| prev[k] ^ unit[k]);
            }
        }
        let mut powers = Vec::with_capacity(8 * EVAL_BYTES);
        let mut p = E::ONE;
        for _ in 0..8 * EVAL_BYTES {
            powers.push(p);
            p *= s;
        }
        let mut eval = vec![[E::ZERO; 256]; EVAL_BYTES];
        for (d, table) in eval.iter_mut().enumerate() {
            for v in 1usize..256 {
                let low = v.trailing_zeros() as usize;
                table[v] = table[v & (v - 1)] ^ powers[8 * d + low];
            }
        }
        let mut basis = Self { to_poly, eval, fold: Vec::new() };
        let mut fold = vec![[[0u64; POLY_WORDS]; 256]; FOLD_BYTES];
        for (d, table) in fold.iter_mut().enumerate() {
            for v in 1usize..256 {
                let low = v.trailing_zeros() as usize;
                let unit = basis.to_poly(powers[64 * POLY_WORDS + 8 * d + low]);
                let prev = table[v & (v - 1)];
                table[v] = core::array::from_fn(|k| prev[k] ^ unit[k]);
            }
        }
        basis.fold = fold;
        Some(basis)
    }

    /// The power-basis form of `a`.
    pub(crate) fn to_poly(&self, a: E) -> Poly5 {
        let mut out = [0u64; POLY_WORDS];
        for (limb, c) in a.words().iter().enumerate() {
            for (byte, &v) in c.0.to_le_bytes().iter().enumerate() {
                let e = &self.to_poly[8 * limb + byte][v as usize];
                for k in 0..POLY_WORDS {
                    out[k] ^= e[k];
                }
            }
        }
        out
    }

    /// A polynomial of degree below 344 (six words) as one of five words with the same value at
    /// `s`: its bits from 320 up replaced by the power-basis forms of their powers of `s`.
    #[cfg_attr(not(target_arch = "x86_64"), allow(dead_code))]
    pub(crate) fn reduce(&self, p: &Poly6) -> Poly5 {
        debug_assert!(p[5] >> (8 * FOLD_BYTES) == 0);
        let mut out: Poly5 = core::array::from_fn(|k| p[k]);
        for (d, table) in self.fold.iter().enumerate() {
            let e = &table[(p[5] >> (8 * d)) as usize & 0xff];
            for k in 0..POLY_WORDS {
                out[k] ^= e[k];
            }
        }
        out
    }

    /// The value at `s` of a binary polynomial of degree below 384.
    pub(crate) fn eval(&self, p: &Poly6) -> E {
        let mut out = E::ZERO;
        for (w, &word) in p.iter().enumerate() {
            if word == 0 {
                continue;
            }
            for (byte, &v) in word.to_le_bytes().iter().enumerate() {
                out ^= self.eval[8 * w + byte][v as usize];
            }
        }
        out
    }
}

/// `acc += a * q` for a power-basis element `a` and a binary polynomial `q` of degree below 64.
#[cfg(test)]
pub(crate) fn add_mul(acc: &mut Poly6, a: &Poly5, q: u64) {
    for k in 0..5 {
        let p = dsig_binfield::clmul::clmul_u64(a[k], q);
        acc[k] ^= p as u64;
        acc[k + 1] ^= (p >> 64) as u64;
    }
}

/// The standard-basis element with the given limbs.
#[cfg(test)]
pub(crate) fn ext(limbs: [u64; 5]) -> BinExt {
    BinExt(limbs.map(GF2_64))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        ext(core::array::from_fn(|_| rng.next_u64()))
    }

    #[test]
    fn power_basis_round_trips_and_products_evaluate() {
        let mut rng = SplitMix64::new(11);
        let s = rand_ext(&mut rng);
        assert!(generates(s));
        let basis = PowerBasis::new(s).expect("a random element generates");
        for _ in 0..50 {
            let a = rand_ext(&mut rng);
            let poly = basis.to_poly(a);
            let mut acc = [0u64; 6];
            acc[..5].copy_from_slice(&poly);
            assert_eq!(basis.eval(&acc), a, "eval(to_poly(a)) = a");
            // A product by a binary polynomial `q` evaluates to `a * q(s)`.
            let q = rng.next_u64() >> 17;
            let mut acc = [0u64; 6];
            add_mul(&mut acc, &poly, q);
            let mut qs = BinExt::ZERO;
            let mut p = BinExt::ONE;
            for b in 0..64 {
                if q >> b & 1 == 1 {
                    qs ^= p;
                }
                p *= s;
            }
            assert_eq!(basis.eval(&acc), a * qs);
        }
    }

    /// The same at three words: the basis round-trips, a product by a binary polynomial evaluates to
    /// the field product, and a six-word sum reduces to five words of the same value.
    #[test]
    fn the_power_basis_of_the_192_bit_field() {
        use dsig_binfield::BinExt192;
        let mut rng = SplitMix64::new(12);
        let mut rand = || BinExt192(core::array::from_fn(|_| GF2_64(rng.next_u64())));
        let s = rand();
        assert!(generates(s));
        let basis = PowerBasis::new(s).expect("a random element generates");
        for _ in 0..50 {
            let a = rand();
            let poly = basis.to_poly(a);
            assert_eq!(poly[3..], [0, 0], "three words");
            let mut acc = [0u64; 6];
            acc[..5].copy_from_slice(&poly);
            assert_eq!(basis.eval(&acc), a, "eval(to_poly(a)) = a");
            let q = rand().0[0].0 >> 17;
            let mut acc = [0u64; 6];
            add_mul(&mut acc, &poly, q);
            let (mut qs, mut p) = (BinExt192::ZERO, BinExt192::ONE);
            for b in 0..64 {
                if q >> b & 1 == 1 {
                    qs ^= p;
                }
                p *= s;
            }
            assert_eq!(basis.eval(&acc), a * qs);
            let mut wide: Poly6 = core::array::from_fn(|_| rand().0[0].0);
            wide[5] &= (1 << 24) - 1;
            let r = basis.reduce(&wide);
            let mut q5 = [0u64; 6];
            q5[..5].copy_from_slice(&r);
            assert_eq!(basis.eval(&q5), basis.eval(&wide));
        }
        // `GF(2^64)` and `GF(2^96)` (the fixed points of `x -> x^(2^96)`) do not generate.
        let base = BinExt192::from_gf64(GF2_64(0x1234_5678_9abc_def1));
        assert!(!generates(base) && PowerBasis::new(base).is_none());
        let y = rand();
        let mut y96 = y;
        for _ in 0..96 {
            y96 = y96.square();
        }
        assert!(!generates(y ^ y96) && PowerBasis::new(y ^ y96).is_none());
    }

    #[test]
    fn reduction_keeps_the_value_at_s() {
        let mut rng = SplitMix64::new(13);
        let s = rand_ext(&mut rng);
        let basis = PowerBasis::new(s).unwrap();
        for _ in 0..50 {
            let mut p: Poly6 = core::array::from_fn(|_| rng.next_u64());
            p[5] &= (1 << 24) - 1;
            let r = basis.reduce(&p);
            let mut q = [0u64; 6];
            q[..5].copy_from_slice(&r);
            assert_eq!(basis.eval(&q), basis.eval(&p));
        }
    }

    #[test]
    fn subfield_elements_do_not_generate() {
        // `GF(2^64)` and `GF(2^160)` elements: a `GF(2^64)` scalar, and a norm-like fixed point
        // `x^(2^160) = x` built as `y + y^(2^160)` for a random `y`.
        let mut rng = SplitMix64::new(3);
        let base = ext([rng.next_u64(), 0, 0, 0, 0]);
        assert!(!generates(base));
        assert!(PowerBasis::new(base).is_none());
        let y = rand_ext(&mut rng);
        let mut y160 = y;
        for _ in 0..160 {
            y160 = y160.square();
        }
        let fixed = y ^ y160;
        assert!(!generates(fixed));
        assert!(PowerBasis::new(fixed).is_none());
    }
}
