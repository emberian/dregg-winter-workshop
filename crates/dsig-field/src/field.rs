//! Unified finite-field and Fiat–Shamir challenge-squeezing traits shared across prime
//! (`Fp`, `Ext5`) and binary-characteristic (`GF2_64`, `BinExt`) protocols.

use core::fmt::Debug;
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

use crate::ext5::Ext5;
use crate::fp::Fp;
use crate::transcript::Transcript;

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

/// A challenge value squeezable uniformly from a Fiat–Shamir [`Transcript`].
pub trait FromXof: Sized {
    fn from_transcript(transcript: &mut Transcript) -> Self;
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
    #[inline]
    fn from_transcript(transcript: &mut Transcript) -> Self {
        transcript.challenge_fp()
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
    fn from_transcript(transcript: &mut Transcript) -> Self {
        transcript.challenge_ext()
    }
}
