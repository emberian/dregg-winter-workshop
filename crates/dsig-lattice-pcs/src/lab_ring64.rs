//! The shipped ring `R_{p61} = Z_p61[X] / (X^64 + 1)` behind the [`LabRing`] interface, with the
//! parameters of [`crate::labrador`]: arity 4, three uniform lanes, rank-12 commitments, fold
//! challenges of sixteen `+-1` coefficients, two balanced base-`2^13` digits.
//!
//! [`crate::labrador`] stays the engine the opening uses; this impl lets the ring-generic engines
//! ([`crate::lab`], [`crate::tail`]) run over the same ring, so the exact-l2 tail exists for both
//! rings without a second copy of the protocol.

use dsig_field::fp::Fp;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::challenge::{sample_fold_challenge, sample_uniform_ring};
use crate::lab::LabRing;
use crate::ring64::{RING_DIM, RING_WIRE_BYTES, Ring64Coeff, Ring64Ntt, dot_ring_ntt};

const RING64_RANK: usize = 12;
const RING64_LANES: usize = 3;
const RING64_ARITY: usize = 4;
const RING64_LIMBS: usize = 2;
const RING64_DIGIT_BITS: u32 = 13;
const RING64_FINAL_MAX_ABS: i64 = (1 + 16 + 256 + 4096) * (1 << 12);
const RING64_STOP_WIDTH: usize = 309;

/// An element of `R_{p61}` in its evaluation (NTT) representation. Every vector of 64 slots is
/// the evaluation of exactly one element (the ring splits completely), so no canonicity check is
/// needed on construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(transparent)]
pub struct Ring64(pub Ring64Ntt);

impl Ring64 {
    pub fn coeff(&self) -> Ring64Coeff {
        self.0.to_coeff()
    }
}

impl LabRing for Ring64 {
    const DEG: usize = RING_DIM;
    const WIRE_BYTES: usize = RING_WIRE_BYTES;
    const RANK: usize = RING64_RANK;
    const LANES: usize = RING64_LANES;
    const ARITY: usize = RING64_ARITY;
    const LIMBS: usize = RING64_LIMBS;
    const DIGIT_BITS: u32 = RING64_DIGIT_BITS;
    const FINAL_MAX_ABS: i64 = RING64_FINAL_MAX_ABS;
    const STOP_WIDTH: usize = RING64_STOP_WIDTH;

    fn zero() -> Self {
        Self(Ring64Ntt::ZERO)
    }
    fn one() -> Self {
        Self(Ring64Ntt::ONE)
    }
    fn add(&self, rhs: &Self) -> Self {
        Self(self.0.add(&rhs.0))
    }
    fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.sub(&rhs.0))
    }
    fn mul(&self, rhs: &Self) -> Self {
        Self(self.0.mul(&rhs.0))
    }
    fn scale_fp(&self, s: Fp) -> Self {
        Self(self.0.scale_fp(s))
    }
    fn dot(a: &[Self], b: &[Self]) -> Self {
        assert_eq!(a.len(), b.len());
        // SAFETY: `Ring64` is `repr(transparent)` over `Ring64Ntt`.
        let (a, b) = unsafe {
            (
                core::slice::from_raw_parts(a.as_ptr().cast::<Ring64Ntt>(), a.len()),
                core::slice::from_raw_parts(b.as_ptr().cast::<Ring64Ntt>(), b.len()),
            )
        };
        Self(dot_ring_ntt(a, b))
    }
    fn from_signed(c: &[i64]) -> Self {
        Self(Ring64Coeff::from_signed(c.try_into().expect("64 coefficients")).to_ntt())
    }
    fn centered(&self) -> Vec<i64> {
        self.0.to_coeff().centered_coeffs().to_vec()
    }
    fn fold_challenge(tr: &mut Transcript, label: &[u8]) -> Self {
        Self(sample_fold_challenge(tr, label).1)
    }
    fn uniform(tr: &mut Transcript, label: &[u8]) -> Self {
        Self(sample_uniform_ring(tr, label))
    }
    fn random(rng: &mut XofRng) -> Self {
        Self(Ring64Ntt(core::array::from_fn(|_| rng.fp())))
    }
    fn to_wire(&self) -> Vec<u8> {
        self.0.to_wire_bytes().to_vec()
    }
    fn from_wire(bytes: &[u8]) -> Option<Self> {
        Some(Self(Ring64Ntt::from_wire_bytes(bytes.try_into().ok()?)?))
    }
}
