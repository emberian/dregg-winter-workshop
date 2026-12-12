//! Unified finite-field and Fiat–Shamir challenge-squeezing traits shared across prime
//! (`Fp`, `Ext5`) and binary-characteristic (`GF2_64`, `BinExt`) protocols.

use core::fmt::Debug;
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::ext5::Ext5;
use crate::fp::Fp;
use crate::transcript::WordChannel;

/// A finite field supporting multilinear folding, univariate interpolation, and sumcheck.
pub trait Field:
    Copy
    + Clone
    + Default
    + PartialEq
    + Eq
    + Debug
    + Send
    + Sync
    + 'static
    + Add<Output = Self>
    + Sub<Output = Self>
    + Mul<Output = Self>
    + Neg<Output = Self>
    + AddAssign
    + SubAssign
    + MulAssign
    + Sum
    + Product
{
    const ZERO: Self;
    const ONE: Self;

    /// Multiplicative inverse (`0^-1 = 0`).
    fn inverse(self) -> Self;

    /// `self * self`.
    #[inline(always)]
    fn square(self) -> Self {
        self * self
    }

    /// Canonical pairwise-distinct evaluation node `i`, with `domain_node(0) == ZERO` and
    /// `domain_node(1) == ONE`. Prime fields map `i -> i mod p`; binary extensions map `i` to
    /// its polynomial-basis element in `GF(2^64)` so Lagrange interpolation over `0..=d` is
    /// well-defined in every characteristic.
    fn domain_node(i: u64) -> Self;

    /// `true` exactly when `domain_node(i + 1) == domain_node(i) + ONE` for every `i` (with
    /// `domain_node(0) == ZERO`, so `domain_node(k) = k * ONE`; the prover's kernels rely on it,
    /// the verifier's interpolation does not), so a
    /// multilinear line `lo + X (hi - lo)` is walked across the nodes by repeated addition of
    /// `hi - lo` rather than one multiplication per node. Prime fields of large characteristic
    /// set it; in characteristic two `domain_node(2) + ONE != domain_node(3)` fails at once.
    const INTEGER_NODES: bool = false;

    /// `self * domain_node(i)`. A field whose nodes lie in a subfield overrides it with the
    /// cheaper subfield product (`BinExt` multiplies by a `GF(2^64)` scalar).
    #[inline(always)]
    fn mul_node(self, i: u64) -> Self {
        self * Self::domain_node(i)
    }

    /// Bind the lowest variable of a multilinear table at `r`: `dst[j] = src[2j] + r (src[2j+1] -
    /// src[2j])` for every `j < dst.len()`, with `src.len() == 2 dst.len()`. A field with a
    /// whole-slice kernel overrides it.
    #[inline]
    fn fold_pairs(src: &[Self], r: Self, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        for (d, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
            *d = if p[0] == p[1] { p[0] } else { p[0] + r * (p[1] - p[0]) };
        }
    }

    /// The sums over the pairs `j` of two tables (equal, even lengths) that a degree-2 product
    /// round needs: `[sum a_{2j} b_{2j}, sum a_{2j+1} b_{2j+1}, sum (a_{2j+1} - a_{2j})
    /// (b_{2j+1} - b_{2j})]`, the values at 0 and 1 and the `X^2` coefficient of
    /// `sum_j (a_{2j} + X (a_{2j+1} - a_{2j})) (b_{2j} + X (b_{2j+1} - b_{2j}))`. A field that can
    /// add products before reducing them overrides it.
    #[inline]
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        let mut c = [Self::ZERO; 3];
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c[0] += p[0] * q[0];
            c[1] += p[1] * q[1];
            c[2] += (p[1] - p[0]) * (q[1] - q[0]);
        }
        c
    }

    /// `[sum a_{2j} b_{2j}, sum (a_{2j+1} - a_{2j}) (b_{2j+1} - b_{2j})]`, the two sums needed by
    /// a degree-2 sumcheck round when `c1 = claim - c0` (avoids computing the redundant `c1` sum).
    #[inline]
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        let mut c = [Self::ZERO; 2];
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c[0] += p[0] * q[0];
            c[1] += (p[1] - p[0]) * (q[1] - q[0]);
        }
        c
    }

    /// `dst[i] = s src[i]`.
    #[inline]
    fn scale_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        for (d, &x) in dst.iter_mut().zip(src) {
            *d = s * x;
        }
    }

    /// `dst[i] += s src[i]`.
    #[inline]
    fn mul_add_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        for (d, &x) in dst.iter_mut().zip(src) {
            *d += s * x;
        }
    }

    /// Append the canonical little-endian byte representation of `self` to `out`.
    #[cfg(feature = "alloc")]
    fn append_bytes(&self, out: &mut Vec<u8>);

    /// Absorb the canonical little-endian byte representation of `self` straight into a Keccak
    /// sponge without heap allocation.
    #[cfg(feature = "alloc")]
    #[inline]
    fn absorb_bytes(&self, sponge: &mut crate::keccak::Sponge) {
        let mut tmp = Vec::with_capacity(40);
        self.append_bytes(&mut tmp);
        sponge.absorb(&tmp);
    }

    /// Absorb the canonical little-endian byte representation of `self` straight into a Keccak
    /// sponge without heap allocation. Required (allocation-free) in zero-allocator builds.
    #[cfg(not(feature = "alloc"))]
    fn absorb_bytes(&self, sponge: &mut crate::keccak::Sponge);
}

/// A challenge value drawn uniformly from a Fiat–Shamir transcript, through the words it draws
/// ([`WordChannel::draw_word`]), so the same sampling serves both transcripts.
pub trait FromXof: Sized {
    fn from_channel<C: WordChannel + ?Sized>(channel: &mut C) -> Self;
}

impl Field for Fp {
    const ZERO: Self = Fp::ZERO;
    const ONE: Self = Fp::ONE;

    #[inline(always)]
    fn inverse(self) -> Self {
        Fp::inverse(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        Fp::new(i)
    }

    const INTEGER_NODES: bool = true;

    #[inline]
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        crate::fp::pair_products_fp(a, b)
    }

    #[inline]
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        crate::fp::pair_products_c02_fp(a, b)
    }

    #[cfg(feature = "alloc")]
    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    #[inline(always)]
    fn absorb_bytes(&self, sponge: &mut crate::keccak::Sponge) {
        sponge.absorb(&self.to_bytes());
    }
}

impl FromXof for Fp {
    /// Rejection sampling on 61-bit words.
    #[inline]
    fn from_channel<C: WordChannel + ?Sized>(channel: &mut C) -> Self {
        loop {
            let v = channel.draw_word() & ((1 << 61) - 1);
            if v < crate::fp::P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }
}

impl Field for Ext5 {
    const ZERO: Self = Ext5::ZERO;
    const ONE: Self = Ext5::ONE;

    #[inline]
    fn inverse(self) -> Self {
        Ext5::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        Ext5::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        Ext5::from_u64(i)
    }

    const INTEGER_NODES: bool = true;

    #[inline]
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        crate::ext5::pair_products_ext5(a, b)
    }

    #[inline]
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        crate::ext5::pair_products_c02_ext5(a, b)
    }

    #[cfg(feature = "alloc")]
    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    #[inline(always)]
    fn absorb_bytes(&self, sponge: &mut crate::keccak::Sponge) {
        sponge.absorb(&self.to_bytes());
    }
}

impl FromXof for Ext5 {
    #[inline]
    fn from_channel<C: WordChannel + ?Sized>(channel: &mut C) -> Self {
        Ext5([(); 5].map(|_| Fp::from_channel(channel)))
    }
}

/// Gauss–Jordan inverse of a row-major `n x n` square matrix `a` (overwritten in place) over any
/// finite field with operations `(zero, one, mul, sub_mul, inv)`, where `sub_mul(x, f, y)` computes
/// `x - f * y`. Returns the row-major `n x n` inverse, or `None` if `a` is singular or ill-sized.
///
/// Shared by systematic Cauchy Reed–Solomon decoders across `GF(2^8)` (`dregg-onion::coded`),
/// `F_{Q_STREAM}` (`dark-pouw::stream_reinspire::colshard`), and 31-bit CRT primes
/// (`bonsai-lora::public_bwd`).
#[cfg(feature = "alloc")]
pub fn invert_square_matrix<T: Copy + Eq>(
    n: usize,
    a: &mut [T],
    zero: T,
    one: T,
    mul: impl Fn(T, T) -> T,
    sub_mul: impl Fn(T, T, T) -> T,
    inv: impl Fn(T) -> T,
) -> Option<Vec<T>> {
    if a.len() != n.checked_mul(n)? {
        return None;
    }
    let mut out = alloc::vec![zero; n * n];
    for i in 0..n {
        out[i * n + i] = one;
    }
    for col in 0..n {
        let piv = (col..n).find(|&r| a[r * n + col] != zero)?;
        if piv != col {
            for c in col..n {
                a.swap(piv * n + c, col * n + c);
            }
            for c in 0..n {
                out.swap(piv * n + c, col * n + c);
            }
        }
        let p_inv = inv(a[col * n + col]);
        for c in col..n {
            a[col * n + c] = mul(a[col * n + c], p_inv);
        }
        for c in 0..n {
            out[col * n + c] = mul(out[col * n + c], p_inv);
        }
        for r in 0..n {
            let f = a[r * n + col];
            if r != col && f != zero {
                for c in col..n {
                    a[r * n + c] = sub_mul(a[r * n + c], f, a[col * n + c]);
                }
                for c in 0..n {
                    out[r * n + c] = sub_mul(out[r * n + c], f, out[col * n + c]);
                }
            }
        }
    }
    Some(out)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;

    #[test]
    fn invert_square_matrix_cauchy_over_fp() {
        let n = 4usize;
        let mut mat = alloc::vec![Fp::ZERO; n * n];
        for i in 0..n {
            for j in 0..n {
                mat[i * n + j] = (Fp::new((i + n) as u64) - Fp::new(j as u64)).inverse();
            }
        }
        let orig = mat.clone();
        let inv = invert_square_matrix(
            n,
            &mut mat,
            Fp::ZERO,
            Fp::ONE,
            |x, y| x * y,
            |x, f, y| x - f * y,
            Fp::inverse,
        )
        .expect("Cauchy matrix is invertible");
        for i in 0..n {
            for j in 0..n {
                let mut acc = Fp::ZERO;
                for k in 0..n {
                    acc += orig[i * n + k] * inv[k * n + j];
                }
                assert_eq!(acc, if i == j { Fp::ONE } else { Fp::ZERO });
            }
        }
        // Singular matrix returns None.
        let mut sing = alloc::vec![Fp::ONE, Fp::new(2), Fp::new(2), Fp::new(4)];
        assert!(
            invert_square_matrix(2, &mut sing, Fp::ZERO, Fp::ONE, |x, y| x * y, |x, f, y| x - f * y, Fp::inverse)
                .is_none()
        );
    }
}
