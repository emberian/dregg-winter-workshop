//! The 320-bit binary challenge field `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`, `|E| = 2^320`.
//!
//! Irreducibility: `Y^5 + Y^2 + 1` is irreducible over `GF(2)`, and `gcd(5, 64) = 1`, so it
//! stays irreducible over `GF(2^64)` (verified directly via Rabin's test in unit tests).
//! Multiplication uses 15 carryless `u64 x u64 -> u128` products accumulated by XOR, folds
//! `Y^5 = Y^2 + 1` in `u128`, and reduces modulo `X^64 + X^4 + X^3 + X + 1` five times.

use core::fmt;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::OnceLock;

#[cfg(any(target_arch = "x86_64", target_arch = "aarch64"))]
use crate::clmul::{SimdLevel, simd_level};
use crate::clmul::{clmul_imul, clmul_u64};
use crate::gf64::{GF2_64, reduce128};

/// Encoded byte width of a [`BinExt`] element (`5 * 8 = 40` bytes).
pub const BIN_EXT_BYTES: usize = 40;

/// Exact `log2 |E|` in bits (`320.0`).
pub const BIN_FIELD_BITS: f64 = 320.0;

/// A challenge field of the binary proof system: `E = GF(2^64)[Y] / (f(Y))` for `f` in `GF(2)[Y]`
/// irreducible of degree [`ChallengeField::WORDS`] prime to 64, over the `GF(2^64)` of [`GF2_64`].
/// [`BinExt`] (`Y^5 + Y^2 + 1`, 320 bits) and [`BinExt192`] (`Z^3 + Z + 1`, 192 bits) implement it.
///
/// An element is its `WORDS` coefficients over `GF(2^64)`, lowest first, stored and encoded as
/// little-endian words; bit `k = 64 d + b` of the `F_2`-basis `X^b Y^d` is bit `b` of word `d`.
/// The slice kernels add products unreduced and reduce once, on the best backend of the CPU; the
/// ones [`dsig_field::Field`] already names (`fold_pairs`, `pair_products`, `pair_products_c02`,
/// `scale_into`, `mul_add_into`) are its.
pub trait ChallengeField:
    dsig_field::Field + dsig_field::FromXof + core::hash::Hash + BitXor<Output = Self> + BitXorAssign
{
    /// The degree of `f`: words an element.
    const WORDS: usize;
    /// `log2 |E| = 64 WORDS`.
    const BITS: usize;
    /// Encoded bytes an element, `8 WORDS`.
    const BYTES: usize;
    /// The generator `Y` of `E` over `GF(2^64)`.
    const Y: Self;
    /// A generator of `E^*`, of order `2^BITS - 1` (Lean `Dsig.BinField.ChallengeField.generator`
    /// with `generator_hasOrder`): the base of the multiplier's exponents.
    const GENERATOR: Self;
    /// The prime factorization of `2^BITS - 1` as `(prime, exponent)` (Lean `orderFactors`, each
    /// prime proved there), from which [`has_full_order`] certifies [`Self::GENERATOR`].
    const ORDER_FACTORS: &'static [(u128, u32)];
    /// An array of [`Self::BITS`] entries (an array cannot be sized by an associated constant).
    type Bits<T: Copy>: AsRef<[T]> + AsMut<[T]> + Copy;
    /// The encoding, [`Self::BYTES`] bytes.
    type Bytes: AsRef<[u8]> + AsMut<[u8]> + Copy;

    /// `[fill; BITS]`.
    fn bits_array<T: Copy>(fill: T) -> Self::Bits<T>;
    /// The words of `self`, little-endian, as bytes.
    fn to_bytes(self) -> Self::Bytes;
    /// The element of [`Self::BYTES`] bytes (panics on another length).
    fn from_bytes(bytes: &[u8]) -> Self;
    /// The coefficients over `GF(2^64)`, lowest first.
    fn words(&self) -> &[GF2_64];
    fn words_mut(&mut self) -> &mut [GF2_64];
    /// The element of [`Self::WORDS`] coefficients (panics on another length).
    fn from_words(words: &[GF2_64]) -> Self;
    /// `GF(2^64)` inside `E`.
    fn from_gf64(c: GF2_64) -> Self;
    /// `self * s`, `s` in `GF(2^64)`: one carryless product a word.
    fn mul_gf64(self, s: GF2_64) -> Self;
    /// The `k`-th `F_2`-basis element (`k = 64 d + b`, below [`Self::BITS`]).
    fn basis(k: usize) -> Self;
    /// Bit `k` of `self` in that basis.
    fn bit(self, k: usize) -> u64;
    /// `self * X`, `X` the generator of `GF(2^64)`, no carryless product.
    fn mul_x(self) -> Self;
    /// `self * Y`, no carryless product.
    fn mul_y(self) -> Self;
    /// `self^(2^(64 k))`, the Frobenius automorphism over `GF(2^64)`.
    fn frobenius(self, k: usize) -> Self;
    /// The norm to `GF(2^64)`.
    fn norm(self) -> GF2_64;

    /// `sum_i a_i b_i`.
    fn dot(a: &[Self], b: &[Self]) -> Self;
    /// `sum_i a_i b_i` with `GF(2^64)` scalars `b_i`.
    fn dot_gf64(a: &[Self], b: &[GF2_64]) -> Self;
    /// `[sum a_(2j) b_(2j), sum (a_(2j) + a_(2j+1)) (b_(2j) + b_(2j+1))]` for `GF(2^64)` `b`.
    fn pair_products_c02_gf64(a: &[Self], b: &[GF2_64]) -> [Self; 2];
    /// `[sum a0[i] b0[i], sum (a0[i] + a1[i]) (b0[i] + b1[i])]`.
    fn pair_dot_diff(a0: &[Self], a1: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2];
    /// [`Self::pair_dot_diff`] for `GF(2^64)` `b0, b1`.
    fn pair_dot_diff_gf64(a0: &[Self], a1: &[Self], b0: &[GF2_64], b1: &[GF2_64]) -> [Self; 2];
    /// `[sum w[j] a[2j] b[2j], sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]`.
    fn weighted_pair_products(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 2];
    /// `[sum w[j] a[2j] b[2j], sum w[j] a[2j+1] b[2j+1], sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]`.
    fn weighted_pair_products_01inf(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 3];
    /// `[sum w[j] (a[2j] b[2j] + c[2j]), sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]`.
    fn weighted_zerocheck_t0_tinf(w: &[Self], a: &[Self], b: &[Self], c: &[Self]) -> [Self; 2];
    /// `sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])`.
    fn weighted_diff_products(w: &[Self], a: &[Self], b: &[Self]) -> Self;
    /// `dst[i] += s src[i]`, `src` in `GF(2^64)`.
    fn mul_gf64_add_slice(s: Self, src: &[GF2_64], dst: &mut [Self]);
    /// `dst[j] = src[2j] + r (src[2j] + src[2j + 1])` for `GF(2^64)` `src`.
    fn fold_gf64_slice(src: &[GF2_64], r: Self, dst: &mut [Self]);
    /// `dst[i] = src0[i] + r (src0[i] + src1[i])`.
    fn fold_pair_slice(src0: &[Self], src1: &[Self], r: Self, dst: &mut [Self]);
    /// [`Self::fold_pair_slice`] of `GF(2^64)` rows.
    fn fold_pair_gf64_slice(src0: &[GF2_64], src1: &[GF2_64], r: Self, dst: &mut [Self]);
    /// `[sum a[i] b0[i], sum a[i] b1[i]]`.
    fn dot2_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2];
    /// `[sum a[i] b0[i], sum a[i] b1[i], sum a[i] b2[i]]`.
    fn dot3_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self], b2: &[Self]) -> [Self; 3];
    /// `dst[k] = src[2k] + (tw(j_start + k) + r) (src[2k] + src[2k+1])`, `tw` from the byte tables.
    fn coset_fold_ext_slice(src: &[Self], r: Self, lut: &[[GF2_64; 256]; 4], j_start: usize, dst: &mut [Self]);
    /// `dst[i] = s_a a[i] + s_b b[i]`, `a` in `GF(2^64)`.
    fn lerp_gf64_ext_slice(s_a: Self, a: &[GF2_64], s_b: Self, b: &[Self], dst: &mut [Self]);
    /// `dst[i] = a[i] b[i]`.
    fn mul_slice(a: &[Self], b: &[Self], dst: &mut [Self]);
    /// A degree-3 product round of three tables (equal, even lengths): with `A_j(n) = a[2j] + n
    /// (a[2j] + a[2j+1])` the line of pair `j` at the node `n` ([`dsig_field::Field::domain_node`]),
    /// `[sum_j A_j(n) B_j(n) C_j(n) for n in 0, 2, 3]`: the message of
    /// [`dsig_field::sumcheck::product_message`] of three factors. Two products a pair and node,
    /// the second added unreduced; the nodes `X` and `X + 1` cost one shift a line.
    fn product3_evals(a: &[Self], b: &[Self], c: &[Self]) -> [Self; 3];
    /// The folds of a [`FiberFold`] of a `GF(2^64)` codeword's fibers `first ..`.
    fn fold_fibers_gf64(plan: &FiberFold<Self>, first: usize, code: &[GF2_64], dst: &mut [Self]);
    /// [`Self::fold_fibers_gf64`] of a codeword over the field.
    fn fold_fibers(plan: &FiberFold<Self>, first: usize, code: &[Self], dst: &mut [Self]);

    /// An accelerator's committed table ([`crate::pcs::AcceleratedBinProverState`], which opens
    /// at every challenge field) opened at this one.
    fn accelerated(state: &dyn crate::pcs::AcceleratedBinProverState) -> &dyn crate::pcs::AcceleratedOpening<Self>;

    /// The verifier of an opening at this field under `binding` (bare, or inside a proof that
    /// bound a [`crate::pcs::BoundStatement`] before it), at the parameters `params`, with an
    /// optional claim on the committed words, in the fiber encoding `wire` ([`crate::pcs::verify`],
    /// `verify_with_words`, [`crate::pcs::verify_bound`], `verify_bound_with_words`): at [`BinExt`]
    /// the compiled Lean `Dsig.Verifier.BinPcsC`'s entry ([`crate::lean_arena::verify_opening`]);
    /// at a field `BinPcsC` has no width for yet, the Rust replay ([`crate::pcs::verify_replay`]).
    #[allow(clippy::too_many_arguments)]
    fn verify_opening(
        binding: crate::pcs::Binding<'_>,
        params: &crate::pcs::BinPcsParams,
        commitment: &crate::pcs::BinCommitment,
        claims: &[(Vec<Self>, Self)],
        words: Option<&crate::pcs::WordClaim<Self>>,
        proof: &crate::pcs::BinPcsProof<Self>,
        wire: crate::pcs::FiberWire,
        t: &mut crate::BinTranscript,
    ) -> Result<(), crate::pcs::BinPcsError>;
}

/// An element `c0 + c1 Y + c2 Y^2 + c3 Y^3 + c4 Y^4` of `GF(2^320)`.
#[repr(transparent)]
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct BinExt(pub [GF2_64; 5]);

const _: () = assert!(core::mem::size_of::<BinExt>() == BIN_EXT_BYTES && core::mem::align_of::<BinExt>() == 8);

impl fmt::Debug for BinExt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BinExt({:?})", self.0.map(|x| x.0))
    }
}

#[inline(always)]
fn fold_y5_unreduced(c: [u128; 9]) -> [u128; 5] {
    // Y^5 = Y^2 + 1; Y^6 = Y^3 + Y; Y^7 = Y^4 + Y^2; Y^8 = Y^3 + Y^2 + 1.
    [
        c[0] ^ c[5] ^ c[8],
        c[1] ^ c[6],
        c[2] ^ c[5] ^ c[7] ^ c[8],
        c[3] ^ c[6] ^ c[8],
        c[4] ^ c[7],
    ]
}

/// The 15-product Karatsuba over `GF(2^64)[Y]/(Y^5+Y^2+1)` on 64-bit words, folded, unreduced.
#[inline(always)]
fn karatsuba5(a: &[GF2_64; 5], b: &[GF2_64; 5], clmul: impl Fn(u64, u64) -> u128) -> [u128; 5] {
    let a = [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0];
    let b = [b[0].0, b[1].0, b[2].0, b[3].0, b[4].0];
    let d = [clmul(a[0], b[0]), clmul(a[1], b[1]), clmul(a[2], b[2]), clmul(a[3], b[3]), clmul(a[4], b[4])];
    let k = |i: usize, j: usize| clmul(a[i] ^ a[j], b[i] ^ b[j]) ^ d[i] ^ d[j];
    fold_y5_unreduced([
        d[0],
        k(0, 1),
        k(0, 2) ^ d[1],
        k(0, 3) ^ k(1, 2),
        k(0, 4) ^ k(1, 3) ^ d[2],
        k(1, 4) ^ k(2, 3),
        k(2, 4) ^ d[3],
        k(3, 4),
        d[4],
    ])
}

// ================================================================================================
// Carryless backends, and the element and slice kernels written once over them
// ================================================================================================

/// A carryless-multiply backend. `Acc` holds the five unreduced 128-bit coefficients of a product
/// after folding `Y^5 = Y^2 + 1`, or an XOR-sum of such products: products are added unreduced and
/// [`Backend::reduce`] reduces each coefficient once. The methods are `#[inline(always)]` and run
/// only inside the backend's `#[target_feature]` entry points (`kernels!`), which supply the ISA.
/// The backend's field is `E` ([`BinExt`] or [`BinExt192`]); the kernels below are written once
/// over it.
trait Backend {
    type E: ChallengeField + Limbs;
    type Acc: Copy;
    unsafe fn zero() -> Self::Acc;
    unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc;
    /// `a * b` (15 carryless products at 320 bits, 6 at 192).
    unsafe fn mul(a: &Self::E, b: &Self::E) -> Self::Acc;
    /// `a * s` for `s` in `GF(2^64)` (one carryless product a limb).
    unsafe fn mul_gf64(a: &Self::E, s: u64) -> Self::Acc;
    /// `a^2` (one carryless square a limb; the cross terms vanish in characteristic two).
    unsafe fn square(a: &Self::E) -> Self::Acc;
    /// Each coefficient modulo `X^64 + X^4 + X^3 + X + 1`.
    unsafe fn reduce(x: Self::Acc) -> Self::E;
}

/// The limb operations the kernels use besides the backend's products.
trait Limbs: Copy {
    /// `self + o`, limb by limb.
    fn xor(&self, o: &Self) -> Self;
    /// `self + w`, `w` in `GF(2^64)`: limb 0 only.
    fn xor_word0(&mut self, w: u64);
}

impl Limbs for BinExt {
    #[inline(always)]
    fn xor(&self, o: &Self) -> Self {
        BinExt(core::array::from_fn(|k| GF2_64(self.0[k].0 ^ o.0[k].0)))
    }
    #[inline(always)]
    fn xor_word0(&mut self, w: u64) {
        self.0[0].0 ^= w;
    }
}

#[inline(always)]
fn xor_limbs<E: Limbs>(a: &E, b: &E) -> E {
    a.xor(b)
}

#[inline(always)]
unsafe fn mul_with<K: Backend>(a: &K::E, b: &K::E) -> K::E {
    unsafe { K::reduce(K::mul(a, b)) }
}

#[inline(always)]
unsafe fn mul_gf64_with<K: Backend>(a: &K::E, s: GF2_64) -> K::E {
    unsafe { K::reduce(K::mul_gf64(a, s.0)) }
}

#[inline(always)]
unsafe fn square_with<K: Backend>(a: &K::E) -> K::E {
    unsafe { K::reduce(K::square(a)) }
}

#[inline(always)]
unsafe fn dot_with<K: Backend>(a: &[K::E], b: &[K::E]) -> K::E {
    unsafe {
        let mut acc = K::zero();
        for (x, y) in a.iter().zip(b) {
            acc = K::add(acc, K::mul(x, y));
        }
        K::reduce(acc)
    }
}

#[inline(always)]
unsafe fn dot_gf64_with<K: Backend>(a: &[K::E], b: &[GF2_64]) -> K::E {
    unsafe {
        let mut acc = K::zero();
        for (x, y) in a.iter().zip(b) {
            acc = K::add(acc, K::mul_gf64(x, y.0));
        }
        K::reduce(acc)
    }
}

#[inline(always)]
unsafe fn pair_products_with<K: Backend>(a: &[K::E], b: &[K::E]) -> [K::E; 3] {
    unsafe {
        let (mut c0, mut c1, mut c2) = (K::zero(), K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul(&p[0], &q[0]));
            c1 = K::add(c1, K::mul(&p[1], &q[1]));
            c2 = K::add(c2, K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
        }
        [K::reduce(c0), K::reduce(c1), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn fold_with<K: Backend>(src: &[K::E], r: K::E, dst: &mut [K::E]) {
    unsafe {
        for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
            *out = xor_limbs(&p[0], &K::reduce(K::mul(&r, &xor_limbs(&p[0], &p[1]))));
        }
    }
}

#[inline(always)]
unsafe fn scale_with<K: Backend>(s: K::E, src: &[K::E], dst: &mut [K::E]) {
    unsafe {
        for (out, x) in dst.iter_mut().zip(src) {
            *out = K::reduce(K::mul(&s, x));
        }
    }
}

#[inline(always)]
unsafe fn mul_add_with<K: Backend>(s: K::E, src: &[K::E], dst: &mut [K::E]) {
    unsafe {
        for (out, x) in dst.iter_mut().zip(src) {
            *out = xor_limbs(out, &K::reduce(K::mul(&s, x)));
        }
    }
}

#[inline(always)]
unsafe fn pair_products_c02_with<K: Backend>(a: &[K::E], b: &[K::E]) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul(&p[0], &q[0]));
            c2 = K::add(c2, K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_products_c02_gf64_with<K: Backend>(a: &[K::E], b: &[GF2_64]) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for (p, q) in a.chunks_exact(2).zip(b.chunks_exact(2)) {
            c0 = K::add(c0, K::mul_gf64(&p[0], q[0].0));
            c2 = K::add(c2, K::mul_gf64(&xor_limbs(&p[0], &p[1]), q[0].0 ^ q[1].0));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_dot_diff_with<K: Backend>(
    a0: &[K::E],
    a1: &[K::E],
    b0: &[K::E],
    b1: &[K::E],
) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for i in 0..a0.len() {
            c0 = K::add(c0, K::mul(&a0[i], &b0[i]));
            c2 = K::add(c2, K::mul(&xor_limbs(&a0[i], &a1[i]), &xor_limbs(&b0[i], &b1[i])));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn pair_dot_diff_gf64_with<K: Backend>(
    a0: &[K::E],
    a1: &[K::E],
    b0: &[GF2_64],
    b1: &[GF2_64],
) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for i in 0..a0.len() {
            c0 = K::add(c0, K::mul_gf64(&a0[i], b0[i].0));
            c2 = K::add(c2, K::mul_gf64(&xor_limbs(&a0[i], &a1[i]), b0[i].0 ^ b1[i].0));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn weighted_pair_products_with<K: Backend>(
    w: &[K::E],
    a: &[K::E],
    b: &[K::E],
) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for ((wj, p), q) in w.iter().zip(a.chunks_exact(2)).zip(b.chunks_exact(2)) {
            let v0 = K::reduce(K::mul(&p[0], &q[0]));
            let v2 = K::reduce(K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
            c0 = K::add(c0, K::mul(wj, &v0));
            c2 = K::add(c2, K::mul(wj, &v2));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn weighted_pair_products_01inf_with<K: Backend>(
    w: &[K::E],
    a: &[K::E],
    b: &[K::E],
) -> [K::E; 3] {
    unsafe {
        let (mut c0, mut c1, mut c2) = (K::zero(), K::zero(), K::zero());
        for ((wj, p), q) in w.iter().zip(a.chunks_exact(2)).zip(b.chunks_exact(2)) {
            let v0 = K::reduce(K::mul(&p[0], &q[0]));
            let v1 = K::reduce(K::mul(&p[1], &q[1]));
            let v2 = K::reduce(K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
            c0 = K::add(c0, K::mul(wj, &v0));
            c1 = K::add(c1, K::mul(wj, &v1));
            c2 = K::add(c2, K::mul(wj, &v2));
        }
        [K::reduce(c0), K::reduce(c1), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn weighted_zerocheck_t0_tinf_with<K: Backend>(
    w: &[K::E],
    a: &[K::E],
    b: &[K::E],
    c: &[K::E],
) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c2) = (K::zero(), K::zero());
        for (((wj, p), q), r) in w.iter().zip(a.chunks_exact(2)).zip(b.chunks_exact(2)).zip(c.chunks_exact(2)) {
            let v0 = xor_limbs(&K::reduce(K::mul(&p[0], &q[0])), &r[0]);
            let v2 = K::reduce(K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
            c0 = K::add(c0, K::mul(wj, &v0));
            c2 = K::add(c2, K::mul(wj, &v2));
        }
        [K::reduce(c0), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn weighted_diff_products_with<K: Backend>(
    w: &[K::E],
    a: &[K::E],
    b: &[K::E],
) -> K::E {
    unsafe {
        let mut c2 = K::zero();
        for ((wj, p), q) in w.iter().zip(a.chunks_exact(2)).zip(b.chunks_exact(2)) {
            let v2 = K::reduce(K::mul(&xor_limbs(&p[0], &p[1]), &xor_limbs(&q[0], &q[1])));
            c2 = K::add(c2, K::mul(wj, &v2));
        }
        K::reduce(c2)
    }
}

#[inline(always)]
unsafe fn mul_gf64_add_with<K: Backend>(s: K::E, src: &[GF2_64], dst: &mut [K::E]) {
    unsafe {
        for (d, g) in dst.iter_mut().zip(src) {
            *d = xor_limbs(d, &K::reduce(K::mul_gf64(&s, g.0)));
        }
    }
}

#[inline(always)]
unsafe fn fold_gf64_with<K: Backend>(src: &[GF2_64], r: K::E, dst: &mut [K::E]) {
    unsafe {
        for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
            let mut v = K::reduce(K::mul_gf64(&r, p[0].0 ^ p[1].0));
            v.xor_word0(p[0].0);
            *out = v;
        }
    }
}

#[inline(always)]
unsafe fn fold_pair_with<K: Backend>(src0: &[K::E], src1: &[K::E], r: K::E, dst: &mut [K::E]) {
    unsafe {
        for i in 0..dst.len() {
            dst[i] = xor_limbs(&src0[i], &K::reduce(K::mul(&r, &xor_limbs(&src0[i], &src1[i]))));
        }
    }
}

#[inline(always)]
unsafe fn fold_pair_gf64_with<K: Backend>(src0: &[GF2_64], src1: &[GF2_64], r: K::E, dst: &mut [K::E]) {
    unsafe {
        for i in 0..dst.len() {
            let mut v = K::reduce(K::mul_gf64(&r, src0[i].0 ^ src1[i].0));
            v.xor_word0(src0[i].0);
            dst[i] = v;
        }
    }
}

#[inline(always)]
unsafe fn dot2_shared_lhs_with<K: Backend>(a: &[K::E], b0: &[K::E], b1: &[K::E]) -> [K::E; 2] {
    unsafe {
        let (mut c0, mut c1) = (K::zero(), K::zero());
        for i in 0..a.len() {
            c0 = K::add(c0, K::mul(&a[i], &b0[i]));
            c1 = K::add(c1, K::mul(&a[i], &b1[i]));
        }
        [K::reduce(c0), K::reduce(c1)]
    }
}

#[inline(always)]
unsafe fn dot3_shared_lhs_with<K: Backend>(
    a: &[K::E],
    b0: &[K::E],
    b1: &[K::E],
    b2: &[K::E],
) -> [K::E; 3] {
    unsafe {
        let (mut c0, mut c1, mut c2) = (K::zero(), K::zero(), K::zero());
        for i in 0..a.len() {
            c0 = K::add(c0, K::mul(&a[i], &b0[i]));
            c1 = K::add(c1, K::mul(&a[i], &b1[i]));
            c2 = K::add(c2, K::mul(&a[i], &b2[i]));
        }
        [K::reduce(c0), K::reduce(c1), K::reduce(c2)]
    }
}

#[inline(always)]
unsafe fn coset_fold_ext_with<K: Backend>(
    src: &[K::E],
    r: K::E,
    lut: &[[GF2_64; 256]; 4],
    j_start: usize,
    dst: &mut [K::E],
) {
    unsafe {
        for (k, (out, p)) in dst.iter_mut().zip(src.chunks_exact(2)).enumerate() {
            let jb = ((j_start + k) as u32).to_le_bytes();
            let tw = lut[0][jb[0] as usize].0
                ^ lut[1][jb[1] as usize].0
                ^ lut[2][jb[2] as usize].0
                ^ lut[3][jb[3] as usize].0;
            let mut factor = r;
            factor.xor_word0(tw);
            *out = xor_limbs(&p[0], &K::reduce(K::mul(&factor, &xor_limbs(&p[0], &p[1]))));
        }
    }
}

#[inline(always)]
unsafe fn lerp_gf64_ext_with<K: Backend>(
    s_a: K::E,
    a: &[GF2_64],
    s_b: K::E,
    b: &[K::E],
    dst: &mut [K::E],
) {
    unsafe {
        for i in 0..dst.len() {
            let acc = K::add(K::mul_gf64(&s_a, a[i].0), K::mul(&s_b, &b[i]));
            dst[i] = K::reduce(acc);
        }
    }
}

#[inline(always)]
unsafe fn mul_slice_with<K: Backend>(a: &[K::E], b: &[K::E], dst: &mut [K::E]) {
    unsafe {
        for i in 0..dst.len() {
            dst[i] = K::reduce(K::mul(&a[i], &b[i]));
        }
    }
}

/// One pair's part of [`product3_with`]: the unreduced products of the three lines `p`, `q`, `r`
/// (two entries each) at the nodes 0, 2 and 3. With `d = lo + hi`, the line is `lo + X d` at node
/// 2 and `hi + X d` at node 3.
#[inline(always)]
unsafe fn product3_pair_with<K: Backend>(p: &[K::E], q: &[K::E], r: &[K::E]) -> [K::Acc; 3] {
    unsafe {
        let (xp, xq, xr) = (xor_limbs(&p[0], &p[1]).mul_x(), xor_limbs(&q[0], &q[1]).mul_x(), xor_limbs(&r[0], &r[1]).mul_x());
        let at0 = K::mul(&K::reduce(K::mul(&p[0], &q[0])), &r[0]);
        let at2 = K::mul(&K::reduce(K::mul(&xor_limbs(&p[0], &xp), &xor_limbs(&q[0], &xq))), &xor_limbs(&r[0], &xr));
        let at3 = K::mul(&K::reduce(K::mul(&xor_limbs(&p[1], &xp), &xor_limbs(&q[1], &xq))), &xor_limbs(&r[1], &xr));
        [at0, at2, at3]
    }
}

#[inline(always)]
unsafe fn product3_with<K: Backend>(a: &[K::E], b: &[K::E], c: &[K::E]) -> [K::E; 3] {
    unsafe {
        let (mut s0, mut s2, mut s3) = (K::zero(), K::zero(), K::zero());
        for ((p, q), r) in a.chunks_exact(2).zip(b.chunks_exact(2)).zip(c.chunks_exact(2)) {
            let [t0, t2, t3] = product3_pair_with::<K>(p, q, r);
            s0 = K::add(s0, t0);
            s2 = K::add(s2, t2);
            s3 = K::add(s3, t3);
        }
        [K::reduce(s0), K::reduce(s2), K::reduce(s3)]
    }
}

/// `k` consecutive pair folds of a codeword, taken fiber by fiber: a fiber is `2^k` consecutive
/// symbols and folds to one. Fold `t` takes pair `j` of its codeword, `(lo, hi)`, to
/// `lo + f_t(j) (lo + hi)`, where the factor is affine over `GF(2)` in the bits of the pair index:
/// `f_t(j) = c_t + sum_(i in j) b_(t, i)`. Pair `j` of fold `t` in fiber `o` is `j = o 2^(k-1-t) + q`
/// with `q < 2^(k-1-t)`, so its factor is the fiber's part plus an entry of a table of `2^(k-1-t)`
/// elements: no field multiplication builds a factor.
pub struct FiberFold<E = BinExt> {
    k: usize,
    /// Fibers are indexed below `2^fiber_bits`.
    fiber_bits: usize,
    /// `base[t] = c_t`.
    base: Vec<E>,
    /// `lo[t][q] = sum_(i in q) b_(t, i)` for `q < 2^(k-1-t)`.
    lo: Vec<Vec<E>>,
    /// `hi[t][i] = b_(t, k-1-t+i)`: bit `i` of the fiber index.
    hi: Vec<Vec<E>>,
    /// `run[t][r] = hi[t][0] + .. + hi[t][r]`: the factor's change from fiber `o` to `o + 1`, `r` the
    /// trailing ones of `o`.
    run: Vec<Vec<E>>,
}

impl<E: ChallengeField> FiberFold<E> {
    /// `factors[t] = (c_t, [b_(t, 0), b_(t, 1), ..])`, one entry per bit of fold `t`'s pair index:
    /// fold 0 has `fiber_bits + k - 1` of them and each later fold one fewer.
    pub fn new(factors: &[(E, Vec<E>)]) -> Self {
        let k = factors.len();
        assert!(k >= 1 && factors[0].1.len() + 1 >= k, "at least one whole fiber");
        let fiber_bits = factors[0].1.len() + 1 - k;
        let (mut lo, mut hi, mut run) = (Vec::with_capacity(k), Vec::with_capacity(k), Vec::with_capacity(k));
        for (t, (_, bits)) in factors.iter().enumerate() {
            let inner = k - 1 - t;
            assert_eq!(bits.len(), fiber_bits + inner, "fold {t}: one factor term per bit of its pair index");
            let mut table = vec![E::ZERO; 1 << inner];
            for q in 1..table.len() {
                table[q] = table[q & (q - 1)] ^ bits[q.trailing_zeros() as usize];
            }
            lo.push(table);
            let mut acc = E::ZERO;
            run.push(bits[inner..].iter().map(|b| { acc ^= *b; acc }).collect());
            hi.push(bits[inner..].to_vec());
        }
        Self { k, fiber_bits, base: factors.iter().map(|f| f.0).collect(), lo, hi, run }
    }

    /// The number of folds `k`.
    pub fn folds(&self) -> usize {
        self.k
    }

    /// Fold `t`'s factor at the first pair of fiber `o`.
    fn at_fiber(&self, t: usize, mut o: usize) -> E {
        assert!(o >> self.fiber_bits == 0, "fiber index in range");
        let mut f = self.base[t];
        while o != 0 {
            f ^= self.hi[t][o.trailing_zeros() as usize];
            o &= o - 1;
        }
        f
    }

    /// Which entry of `run` takes the factors of fiber `o` to those of fiber `o + 1`, if there is one.
    #[inline(always)]
    fn step(&self, o: usize) -> Option<usize> {
        let r = o.trailing_ones() as usize;
        (r < self.fiber_bits).then_some(r)
    }
}

/// Folds `1..k` of one fiber after fold 0 left its `2^(k-1)` symbols in `buf`; `g[t]` is fold
/// `t`'s factor at the fiber's first pair.
#[inline(always)]
unsafe fn fold_fiber_rest_with<K: Backend>(plan: &FiberFold<K::E>, g: &[K::E], buf: &mut [K::E]) -> K::E {
    unsafe {
        for t in 1..plan.k {
            let lo = &plan.lo[t];
            for q in 0..lo.len() {
                let d = xor_limbs(&buf[2 * q], &buf[2 * q + 1]);
                buf[q] = xor_limbs(&buf[2 * q], &K::reduce(K::mul(&xor_limbs(&g[t], &lo[q]), &d)));
            }
        }
        buf[0]
    }
}

#[inline(always)]
unsafe fn fold_fibers_gf64_with<K: Backend>(plan: &FiberFold<K::E>, first: usize, code: &[GF2_64], dst: &mut [K::E]) {
    unsafe {
        let k = plan.k;
        let mut g: Vec<K::E> = (0..k).map(|t| plan.at_fiber(t, first)).collect();
        let mut buf = vec![<K::E as dsig_field::Field>::ZERO; 1 << (k - 1)];
        let lo0 = &plan.lo[0];
        for (i, (out, fiber)) in dst.iter_mut().zip(code.chunks_exact(1 << k)).enumerate() {
            for q in 0..lo0.len() {
                let (lo, hi) = (fiber[2 * q].0, fiber[2 * q + 1].0);
                let mut v = K::reduce(K::mul_gf64(&xor_limbs(&g[0], &lo0[q]), lo ^ hi));
                v.xor_word0(lo);
                buf[q] = v;
            }
            *out = fold_fiber_rest_with::<K>(plan, &g, &mut buf);
            if let Some(r) = plan.step(first + i) {
                for t in 0..k {
                    g[t] = xor_limbs(&g[t], &plan.run[t][r]);
                }
            }
        }
    }
}

#[inline(always)]
unsafe fn fold_fibers_with<K: Backend>(plan: &FiberFold<K::E>, first: usize, code: &[K::E], dst: &mut [K::E]) {
    unsafe {
        let k = plan.k;
        let mut g: Vec<K::E> = (0..k).map(|t| plan.at_fiber(t, first)).collect();
        let mut buf = vec![<K::E as dsig_field::Field>::ZERO; 1 << (k - 1)];
        let lo0 = &plan.lo[0];
        for (i, (out, fiber)) in dst.iter_mut().zip(code.chunks_exact(1 << k)).enumerate() {
            for q in 0..lo0.len() {
                let d = xor_limbs(&fiber[2 * q], &fiber[2 * q + 1]);
                buf[q] = xor_limbs(&fiber[2 * q], &K::reduce(K::mul(&xor_limbs(&g[0], &lo0[q]), &d)));
            }
            *out = fold_fiber_rest_with::<K>(plan, &g, &mut buf);
            if let Some(r) = plan.step(first + i) {
                for t in 0..k {
                    g[t] = xor_limbs(&g[t], &plan.run[t][r]);
                }
            }
        }
    }
}

/// The entry points of one backend: every kernel instantiated under its `#[target_feature]`.
macro_rules! kernels {
    ($m:ident, $E:ty, $backend:ty $(, $feature:literal)?) => {
        kernels!(@module $m, $E, $backend $(, $feature)?; {
            // A build with the carryless multiply as a target feature takes single products inline
            // (`singles!`); this entry is then for the tests.
            #[allow(dead_code)]
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul(a: &$E, b: &$E) -> $E {
                unsafe { mul_with::<$backend>(a, b) }
            }
            #[allow(dead_code)]
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_gf64(a: &$E, s: GF2_64) -> $E {
                unsafe { mul_gf64_with::<$backend>(a, s) }
            }
            #[allow(dead_code)]
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn square(a: &$E) -> $E {
                unsafe { square_with::<$backend>(a) }
            }
        });
    };
    ($m:ident, $E:ty, $backend:ty, $feature:literal, singles $singles:ident) => {
        kernels!(@module $m, $E, $backend, $feature; {
            // For the tests, and for builds without the carryless multiply as a target feature.
            #[allow(unused_imports)]
            pub(super) use super::$singles::{mul, mul_gf64, square};
        });
    };
    (@module $m:ident, $E:ty, $backend:ty $(, $feature:literal)?; { $($singles:tt)* }) => {
        mod $m {
            use super::*;

            $($singles)*
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot(a: &[$E], b: &[$E]) -> $E {
                unsafe { dot_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot_gf64(a: &[$E], b: &[GF2_64]) -> $E {
                unsafe { dot_gf64_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products(a: &[$E], b: &[$E]) -> [$E; 3] {
                unsafe { pair_products_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold(src: &[$E], r: $E, dst: &mut [$E]) {
                unsafe { fold_with::<$backend>(src, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn scale(s: $E, src: &[$E], dst: &mut [$E]) {
                unsafe { scale_with::<$backend>(s, src, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_add(s: $E, src: &[$E], dst: &mut [$E]) {
                unsafe { mul_add_with::<$backend>(s, src, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products_c02(a: &[$E], b: &[$E]) -> [$E; 2] {
                unsafe { pair_products_c02_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_products_c02_gf64(a: &[$E], b: &[GF2_64]) -> [$E; 2] {
                unsafe { pair_products_c02_gf64_with::<$backend>(a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_dot_diff(a0: &[$E], a1: &[$E], b0: &[$E], b1: &[$E]) -> [$E; 2] {
                unsafe { pair_dot_diff_with::<$backend>(a0, a1, b0, b1) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn pair_dot_diff_gf64(a0: &[$E], a1: &[$E], b0: &[GF2_64], b1: &[GF2_64]) -> [$E; 2] {
                unsafe { pair_dot_diff_gf64_with::<$backend>(a0, a1, b0, b1) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn weighted_pair_products(w: &[$E], a: &[$E], b: &[$E]) -> [$E; 2] {
                unsafe { weighted_pair_products_with::<$backend>(w, a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn weighted_pair_products_01inf(w: &[$E], a: &[$E], b: &[$E]) -> [$E; 3] {
                unsafe { weighted_pair_products_01inf_with::<$backend>(w, a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn weighted_zerocheck_t0_tinf(
                w: &[$E],
                a: &[$E],
                b: &[$E],
                c: &[$E],
            ) -> [$E; 2] {
                unsafe { weighted_zerocheck_t0_tinf_with::<$backend>(w, a, b, c) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn weighted_diff_products(w: &[$E], a: &[$E], b: &[$E]) -> $E {
                unsafe { weighted_diff_products_with::<$backend>(w, a, b) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_gf64_add(s: $E, src: &[GF2_64], dst: &mut [$E]) {
                unsafe { mul_gf64_add_with::<$backend>(s, src, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: $E, dst: &mut [$E]) {
                unsafe { fold_gf64_with::<$backend>(src, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_pair(src0: &[$E], src1: &[$E], r: $E, dst: &mut [$E]) {
                unsafe { fold_pair_with::<$backend>(src0, src1, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: $E, dst: &mut [$E]) {
                unsafe { fold_pair_gf64_with::<$backend>(src0, src1, r, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot2_shared_lhs(a: &[$E], b0: &[$E], b1: &[$E]) -> [$E; 2] {
                unsafe { dot2_shared_lhs_with::<$backend>(a, b0, b1) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn dot3_shared_lhs(a: &[$E], b0: &[$E], b1: &[$E], b2: &[$E]) -> [$E; 3] {
                unsafe { dot3_shared_lhs_with::<$backend>(a, b0, b1, b2) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn coset_fold_ext(
                src: &[$E],
                r: $E,
                lut: &[[GF2_64; 256]; 4],
                j_start: usize,
                dst: &mut [$E],
            ) {
                unsafe { coset_fold_ext_with::<$backend>(src, r, lut, j_start, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn lerp_gf64_ext(
                s_a: $E,
                a: &[GF2_64],
                s_b: $E,
                b: &[$E],
                dst: &mut [$E],
            ) {
                unsafe { lerp_gf64_ext_with::<$backend>(s_a, a, s_b, b, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn mul_slice(a: &[$E], b: &[$E], dst: &mut [$E]) {
                unsafe { mul_slice_with::<$backend>(a, b, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn product3(a: &[$E], b: &[$E], c: &[$E]) -> [$E; 3] {
                unsafe { product3_with::<$backend>(a, b, c) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_fibers_gf64(plan: &FiberFold<$E>, first: usize, code: &[GF2_64], dst: &mut [$E]) {
                unsafe { fold_fibers_gf64_with::<$backend>(plan, first, code, dst) }
            }
            $(#[target_feature(enable = $feature)])?
            pub(super) unsafe fn fold_fibers(plan: &FiberFold<$E>, first: usize, code: &[$E], dst: &mut [$E]) {
                unsafe { fold_fibers_with::<$backend>(plan, first, code, dst) }
            }
        }
    };
}

/// Run a kernel on the best backend of this CPU (detected once, see [`simd_level`]).
macro_rules! dispatch {
    ($f:ident($($arg:expr),*)) => {{
        #[cfg(target_arch = "x86_64")]
        match simd_level() {
            // SAFETY: AVX-512F, AVX-512VL, and VPCLMULQDQ were detected.
            SimdLevel::Avx512Vpclmul => return unsafe { avx512_vpclmul::$f($($arg),*) },
            // SAFETY: VPCLMULQDQ and AVX2 were detected.
            SimdLevel::VpclmulAvx2 => return unsafe { vpclmul::$f($($arg),*) },
            // SAFETY: PCLMULQDQ and AVX2 were detected.
            SimdLevel::PclmulAvx2 => return unsafe { pclmul_avx2::$f($($arg),*) },
            // SAFETY: PCLMULQDQ was detected.
            SimdLevel::Pclmul => return unsafe { pclmul::$f($($arg),*) },
            SimdLevel::Portable => {}
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            // SAFETY: PMULL was detected.
            return unsafe { pmull::$f($($arg),*) };
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        return unsafe { wasm_simd128::$f($($arg),*) };
        #[allow(unreachable_code)]
        // SAFETY: the portable backend needs no CPU feature.
        unsafe { portable::$f($($arg),*) }
    }};
}

/// Software constant-time carryless products ([`clmul_imul`]) and reductions ([`reduce128`]).
struct Portable;

impl Backend for Portable {
    type E = BinExt;
    type Acc = [u128; 5];
    #[inline(always)]
    unsafe fn zero() -> Self::Acc {
        [0; 5]
    }
    #[inline(always)]
    unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
        core::array::from_fn(|k| x[k] ^ y[k])
    }
    #[inline(always)]
    unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
        karatsuba5(&a.0, &b.0, clmul_imul)
    }
    #[inline(always)]
    unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
        a.0.map(|c| clmul_imul(c.0, s))
    }
    #[inline(always)]
    unsafe fn square(a: &BinExt) -> Self::Acc {
        let s = a.0.map(|c| clmul_imul(c.0, c.0));
        [s[0] ^ s[4], s[3], s[1] ^ s[4], s[3] ^ s[4], s[2]]
    }
    #[inline(always)]
    unsafe fn reduce(x: Self::Acc) -> BinExt {
        BinExt(x.map(|v| GF2_64(reduce128(v))))
    }
}

kernels!(portable, BinExt, Portable);

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod wasm_simd {
    use core::arch::wasm32::*;

    use super::{Backend, BinExt, GF2_64};
    use crate::clmul::wasm_clmul::{
        PreparedGf64Wasm, clmul_square_v128, clmul64_pair_v128, clmul64_v128, nibbles_v128,
        reduce_pair_v128,
    };

    /// Delayed-shift plane-major accumulator: 5 limbs x 9 unshifted byte planes (`0` shifts inside
    /// `dot_prepared` / `dot2_prepared` / `dot4_prepared`; shifted and reduced ONCE at the end).
    pub(super) type Raw9Acc = [[v128; 9]; 5];

    #[inline(always)]
    pub(super) fn raw9_zero() -> Raw9Acc {
        [[u64x2_splat(0); 9]; 5]
    }

    #[inline(always)]
    pub(super) fn reduce5_v128(x: [v128; 5]) -> BinExt {
        let r01 = reduce_pair_v128(x[0], x[1]);
        let r23 = reduce_pair_v128(x[2], x[3]);
        let r4 = reduce_pair_v128(x[4], x[4]);
        BinExt([
            GF2_64(u64x2_extract_lane::<0>(r01)),
            GF2_64(u64x2_extract_lane::<1>(r01)),
            GF2_64(u64x2_extract_lane::<0>(r23)),
            GF2_64(u64x2_extract_lane::<1>(r23)),
            GF2_64(u64x2_extract_lane::<0>(r4)),
        ])
    }

    #[inline(always)]
    pub(super) fn reduce5_raw9(acc: Raw9Acc) -> BinExt {
        reduce5_v128([
            PreparedGf64Wasm::fold_raw9_to_v128(acc[0]),
            PreparedGf64Wasm::fold_raw9_to_v128(acc[1]),
            PreparedGf64Wasm::fold_raw9_to_v128(acc[2]),
            PreparedGf64Wasm::fold_raw9_to_v128(acc[3]),
            PreparedGf64Wasm::fold_raw9_to_v128(acc[4]),
        ])
    }

    /// Precomputed plane-major 15-table Karatsuba5 `i8x16_swizzle` multiplier for a fixed `BinExt`
    /// operand: stores `planes[k][0..15]` contiguously per byte plane `k in 0..9` (built from 5
    /// base `PreparedGf64Wasm` transposes + 10 XORs), delaying all 14 byte shifts per limb until
    /// final reduction.
    #[derive(Clone, Copy)]
    pub(super) struct PreparedBinExtWasm {
        planes: [[v128; 15]; 9],
    }

    impl PreparedBinExtWasm {
        #[inline]
        pub(super) fn new(a: &BinExt) -> Self {
            let p0 = PreparedGf64Wasm::new(a.0[0].0);
            let p1 = PreparedGf64Wasm::new(a.0[1].0);
            let p2 = PreparedGf64Wasm::new(a.0[2].0);
            let p3 = PreparedGf64Wasm::new(a.0[3].0);
            let p4 = PreparedGf64Wasm::new(a.0[4].0);
            let planes = core::array::from_fn(|k| {
                let l0 = p0.lut_plane(k);
                let l1 = p1.lut_plane(k);
                let l2 = p2.lut_plane(k);
                let l3 = p3.lut_plane(k);
                let l4 = p4.lut_plane(k);
                [
                    l0,
                    l1,
                    l2,
                    l3,
                    l4,
                    v128_xor(l0, l1),
                    v128_xor(l0, l2),
                    v128_xor(l0, l3),
                    v128_xor(l0, l4),
                    v128_xor(l1, l2),
                    v128_xor(l1, l3),
                    v128_xor(l1, l4),
                    v128_xor(l2, l3),
                    v128_xor(l2, l4),
                    v128_xor(l3, l4),
                ]
            });
            Self { planes }
        }

        /// Accumulate `self * b` into `acc` across all 9 byte planes with ZERO shifts!
        #[inline(always)]
        pub(super) fn mul_acc_raw9(&self, b: &BinExt, acc: &mut Raw9Acc) {
            let b0 = nibbles_v128(b.0[0].0);
            let b1 = nibbles_v128(b.0[1].0);
            let b2 = nibbles_v128(b.0[2].0);
            let b3 = nibbles_v128(b.0[3].0);
            let b4 = nibbles_v128(b.0[4].0);
            let bn = [
                b0,
                b1,
                b2,
                b3,
                b4,
                v128_xor(b0, b1),
                v128_xor(b0, b2),
                v128_xor(b0, b3),
                v128_xor(b0, b4),
                v128_xor(b1, b2),
                v128_xor(b1, b3),
                v128_xor(b1, b4),
                v128_xor(b2, b3),
                v128_xor(b2, b4),
                v128_xor(b3, b4),
            ];

            for k in 0..9 {
                let pl = &self.planes[k];
                let d0 = i8x16_swizzle(pl[0], bn[0]);
                let d1 = i8x16_swizzle(pl[1], bn[1]);
                let d2 = i8x16_swizzle(pl[2], bn[2]);
                let d3 = i8x16_swizzle(pl[3], bn[3]);
                let d4 = i8x16_swizzle(pl[4], bn[4]);
                let p01 = i8x16_swizzle(pl[5], bn[5]);
                let p02 = i8x16_swizzle(pl[6], bn[6]);
                let p03 = i8x16_swizzle(pl[7], bn[7]);
                let p04 = i8x16_swizzle(pl[8], bn[8]);
                let p12 = i8x16_swizzle(pl[9], bn[9]);
                let p13 = i8x16_swizzle(pl[10], bn[10]);
                let p14 = i8x16_swizzle(pl[11], bn[11]);
                let p23 = i8x16_swizzle(pl[12], bn[12]);
                let p24 = i8x16_swizzle(pl[13], bn[13]);
                let p34 = i8x16_swizzle(pl[14], bn[14]);

                let d01 = v128_xor(d0, d1);
                let d23 = v128_xor(d2, d3);
                let d0123 = v128_xor(d01, d23);
                let p14_23 = v128_xor(p14, p23);

                acc[0][k] = v128_xor(acc[0][k], v128_xor(p14_23, d0123));
                acc[1][k] = v128_xor(acc[1][k], v128_xor(v128_xor(p01, p24), v128_xor(d0123, d4)));
                acc[2][k] = v128_xor(
                    acc[2][k],
                    v128_xor(v128_xor(p02, p34), v128_xor(p14_23, v128_xor(d0, d4))),
                );
                acc[3][k] = v128_xor(acc[3][k], v128_xor(v128_xor(p03, p12), v128_xor(p24, d01)));
                acc[4][k] = v128_xor(
                    acc[4][k],
                    v128_xor(v128_xor(p04, p13), v128_xor(p34, v128_xor(d01, d2))),
                );
            }
        }

        /// Accumulate `self * s` (`s: GF2_64`) into `acc` with ZERO shifts!
        #[inline(always)]
        pub(super) fn mul_gf64_acc_raw9(&self, s: u64, acc: &mut Raw9Acc) {
            let sn = nibbles_v128(s);
            for k in 0..9 {
                let pl = &self.planes[k];
                acc[0][k] = v128_xor(acc[0][k], i8x16_swizzle(pl[0], sn));
                acc[1][k] = v128_xor(acc[1][k], i8x16_swizzle(pl[1], sn));
                acc[2][k] = v128_xor(acc[2][k], i8x16_swizzle(pl[2], sn));
                acc[3][k] = v128_xor(acc[3][k], i8x16_swizzle(pl[3], sn));
                acc[4][k] = v128_xor(acc[4][k], i8x16_swizzle(pl[4], sn));
            }
        }

        #[inline(always)]
        pub(super) fn mul(&self, b: &BinExt) -> BinExt {
            let mut acc = raw9_zero();
            self.mul_acc_raw9(b, &mut acc);
            reduce5_raw9(acc)
        }

        #[inline(always)]
        pub(super) fn mul_gf64(&self, s: u64) -> BinExt {
            let mut acc = raw9_zero();
            self.mul_gf64_acc_raw9(s, &mut acc);
            reduce5_raw9(acc)
        }
    }

    /// 15-product Karatsuba5 over `GF(2^64)[Y]/(Y^5+Y^2+1)` via 7 pairs of 2-wide
    /// `u64x2_extmul_{low,high}_u32x4` carryless multiplies (`clmul64_pair_v128`) + 1 tail `clmul64_v128`.
    #[inline]
    pub(super) fn mul_unreduced_v128(a: &BinExt, b: &BinExt) -> [v128; 5] {
        let (a0, a1, a2, a3, a4) = (a.0[0].0, a.0[1].0, a.0[2].0, a.0[3].0, a.0[4].0);
        let (b0, b1, b2, b3, b4) = (b.0[0].0, b.0[1].0, b.0[2].0, b.0[3].0, b.0[4].0);

        let (d0, d1) = clmul64_pair_v128(a0, b0, a1, b1);
        let (d2, d3) = clmul64_pair_v128(a2, b2, a3, b3);
        let (d4, p01) = clmul64_pair_v128(a4, b4, a0 ^ a1, b0 ^ b1);
        let (p02, p03) = clmul64_pair_v128(a0 ^ a2, b0 ^ b2, a0 ^ a3, b0 ^ b3);
        let (p04, p12) = clmul64_pair_v128(a0 ^ a4, b0 ^ b4, a1 ^ a2, b1 ^ b2);
        let (p13, p14) = clmul64_pair_v128(a1 ^ a3, b1 ^ b3, a1 ^ a4, b1 ^ b4);
        let (p23, p24) = clmul64_pair_v128(a2 ^ a3, b2 ^ b3, a2 ^ a4, b2 ^ b4);
        let p34 = clmul64_v128(a3 ^ a4, b3 ^ b4);

        let d01 = v128_xor(d0, d1);
        let d23 = v128_xor(d2, d3);
        let d0123 = v128_xor(d01, d23);
        let p14_23 = v128_xor(p14, p23);

        [
            v128_xor(p14_23, d0123),
            v128_xor(v128_xor(p01, p24), v128_xor(d0123, d4)),
            v128_xor(v128_xor(p02, p34), v128_xor(p14_23, v128_xor(d0, d4))),
            v128_xor(v128_xor(p03, p12), v128_xor(p24, d01)),
            v128_xor(v128_xor(p04, p13), v128_xor(p34, v128_xor(d01, d2))),
        ]
    }

    /// 4x4 limb multiply (`a.0[4] == 0 && b.0[4] == 0`) via 9-product 2-level Karatsuba using
    /// 4× `clmul64_pair_v128` + 1× `clmul64_v128` (zero shuffles, zero spills!).
    #[inline]
    pub(super) fn mul_limbs4_v128(a: &BinExt, b: &BinExt) -> [v128; 5] {
        let (a0, a1, a2, a3) = (a.0[0].0, a.0[1].0, a.0[2].0, a.0[3].0);
        let (b0, b1, b2, b3) = (b.0[0].0, b.0[1].0, b.0[2].0, b.0[3].0);
        let (am0, am1) = (a0 ^ a2, a1 ^ a3);
        let (bm0, bm1) = (b0 ^ b2, b1 ^ b3);

        let (l0, l2) = clmul64_pair_v128(a0, b0, a1, b1);
        let (lm, h0) = clmul64_pair_v128(a0 ^ a1, b0 ^ b1, a2, b2);
        let (h2, hm) = clmul64_pair_v128(a3, b3, a2 ^ a3, b2 ^ b3);
        let (m0, m2) = clmul64_pair_v128(am0, bm0, am1, bm1);
        let mm = clmul64_v128(am0 ^ am1, bm0 ^ bm1);

        let l1 = v128_xor(lm, v128_xor(l0, l2));
        let h1 = v128_xor(hm, v128_xor(h0, h2));
        let m1 = v128_xor(mm, v128_xor(m0, m2));

        let k0 = v128_xor(m0, v128_xor(l0, h0));
        let k1 = v128_xor(m1, v128_xor(l1, h1));
        let k2 = v128_xor(m2, v128_xor(l2, h2));

        [
            v128_xor(l0, h1),
            v128_xor(l1, h2),
            v128_xor(v128_xor(l2, k0), h1),
            v128_xor(k1, h2),
            v128_xor(k2, h0),
        ]
    }

    /// 2x2 limb multiply (`a.0[2..5] == 0 && b.0[2..5] == 0`) via 3-product Karatsuba.
    #[inline]
    pub(super) fn mul_limbs2_v128(a: &BinExt, b: &BinExt) -> [v128; 5] {
        let (a0, a1) = (a.0[0].0, a.0[1].0);
        let (b0, b1) = (b.0[0].0, b.0[1].0);
        let (l0, l2) = clmul64_pair_v128(a0, b0, a1, b1);
        let lm = clmul64_v128(a0 ^ a1, b0 ^ b1);
        let l1 = v128_xor(lm, v128_xor(l0, l2));
        let z = u64x2_splat(0);
        [l0, l1, l2, z, z]
    }

    pub(super) struct WasmSimd128;

    impl Backend for WasmSimd128 {
        type E = BinExt;
        type Acc = [v128; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            [u64x2_splat(0); 5]
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            [
                v128_xor(x[0], y[0]),
                v128_xor(x[1], y[1]),
                v128_xor(x[2], y[2]),
                v128_xor(x[3], y[3]),
                v128_xor(x[4], y[4]),
            ]
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            mul_unreduced_v128(a, b)
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            let (p0, p1) = clmul64_pair_v128(a.0[0].0, s, a.0[1].0, s);
            let (p2, p3) = clmul64_pair_v128(a.0[2].0, s, a.0[3].0, s);
            let p4 = clmul64_v128(a.0[4].0, s);
            [p0, p1, p2, p3, p4]
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            let s0 = clmul_square_v128(a.0[0].0);
            let s1 = clmul_square_v128(a.0[1].0);
            let s2 = clmul_square_v128(a.0[2].0);
            let s3 = clmul_square_v128(a.0[3].0);
            let s4 = clmul_square_v128(a.0[4].0);
            [v128_xor(s0, s4), s3, v128_xor(s1, s4), v128_xor(s3, s4), s2]
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            reduce5_v128(x)
        }
    }
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
mod wasm_simd128 {
    use super::wasm_simd::{PreparedBinExtWasm, WasmSimd128, raw9_zero, reduce5_raw9, reduce5_v128};
    use super::*;

    pub(super) unsafe fn mul(a: &BinExt, b: &BinExt) -> BinExt {
        unsafe { mul_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn mul_gf64(a: &BinExt, s: GF2_64) -> BinExt {
        unsafe { mul_gf64_with::<WasmSimd128>(a, s) }
    }
    pub(super) unsafe fn square(a: &BinExt) -> BinExt {
        unsafe { square_with::<WasmSimd128>(a) }
    }
    pub(super) unsafe fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
        unsafe { dot_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        unsafe { dot_gf64_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn pair_products(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        unsafe { pair_products_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn fold(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let pr = PreparedBinExtWasm::new(&r);
            for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
                let diff = xor_limbs(&p[0], &p[1]);
                *out = xor_limbs(&p[0], &pr.mul(&diff));
            }
        } else {
            unsafe { fold_with::<WasmSimd128>(src, r, dst) }
        }
    }
    pub(super) unsafe fn scale(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let ps = PreparedBinExtWasm::new(&s);
            for (out, x) in dst.iter_mut().zip(src) {
                *out = ps.mul(x);
            }
        } else {
            unsafe { scale_with::<WasmSimd128>(s, src, dst) }
        }
    }
    pub(super) unsafe fn mul_add(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let ps = PreparedBinExtWasm::new(&s);
            for (out, x) in dst.iter_mut().zip(src) {
                *out = xor_limbs(out, &ps.mul(x));
            }
        } else {
            unsafe { mul_add_with::<WasmSimd128>(s, src, dst) }
        }
    }
    pub(super) unsafe fn pair_products_c02(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        unsafe { pair_products_c02_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn pair_products_c02_gf64(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
        unsafe { pair_products_c02_gf64_with::<WasmSimd128>(a, b) }
    }
    pub(super) unsafe fn pair_dot_diff(a0: &[BinExt], a1: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
        unsafe { pair_dot_diff_with::<WasmSimd128>(a0, a1, b0, b1) }
    }
    pub(super) unsafe fn pair_dot_diff_gf64(
        a0: &[BinExt],
        a1: &[BinExt],
        b0: &[GF2_64],
        b1: &[GF2_64],
    ) -> [BinExt; 2] {
        unsafe { pair_dot_diff_gf64_with::<WasmSimd128>(a0, a1, b0, b1) }
    }
    pub(super) unsafe fn weighted_pair_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        unsafe { weighted_pair_products_with::<WasmSimd128>(w, a, b) }
    }
    pub(super) unsafe fn weighted_pair_products_01inf(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        unsafe { weighted_pair_products_01inf_with::<WasmSimd128>(w, a, b) }
    }
    pub(super) unsafe fn weighted_zerocheck_t0_tinf(
        w: &[BinExt],
        a: &[BinExt],
        b: &[BinExt],
        c: &[BinExt],
    ) -> [BinExt; 2] {
        unsafe { weighted_zerocheck_t0_tinf_with::<WasmSimd128>(w, a, b, c) }
    }
    pub(super) unsafe fn weighted_diff_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> BinExt {
        unsafe { weighted_diff_products_with::<WasmSimd128>(w, a, b) }
    }
    pub(super) unsafe fn mul_gf64_add(s: BinExt, src: &[GF2_64], dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let ps = PreparedBinExtWasm::new(&s);
            for (d, g) in dst.iter_mut().zip(src) {
                *d = xor_limbs(d, &ps.mul_gf64(g.0));
            }
        } else {
            unsafe { mul_gf64_add_with::<WasmSimd128>(s, src, dst) }
        }
    }
    pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let pr = PreparedBinExtWasm::new(&r);
            for (out, p) in dst.iter_mut().zip(src.chunks_exact(2)) {
                let mut v = pr.mul_gf64(p[0].0 ^ p[1].0);
                v.0[0].0 ^= p[0].0;
                *out = v;
            }
        } else {
            unsafe { fold_gf64_with::<WasmSimd128>(src, r, dst) }
        }
    }
    pub(super) unsafe fn fold_pair(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let pr = PreparedBinExtWasm::new(&r);
            for i in 0..dst.len() {
                let diff = xor_limbs(&src0[i], &src1[i]);
                dst[i] = xor_limbs(&src0[i], &pr.mul(&diff));
            }
        } else {
            unsafe { fold_pair_with::<WasmSimd128>(src0, src1, r, dst) }
        }
    }
    pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        if dst.len() >= 16 {
            let pr = PreparedBinExtWasm::new(&r);
            for i in 0..dst.len() {
                let mut v = pr.mul_gf64(src0[i].0 ^ src1[i].0);
                v.0[0].0 ^= src0[i].0;
                dst[i] = v;
            }
        } else {
            unsafe { fold_pair_gf64_with::<WasmSimd128>(src0, src1, r, dst) }
        }
    }
    pub(super) unsafe fn dot2_shared_lhs(a: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
        unsafe { dot2_shared_lhs_with::<WasmSimd128>(a, b0, b1) }
    }
    pub(super) unsafe fn dot3_shared_lhs(
        a: &[BinExt],
        b0: &[BinExt],
        b1: &[BinExt],
        b2: &[BinExt],
    ) -> [BinExt; 3] {
        unsafe { dot3_shared_lhs_with::<WasmSimd128>(a, b0, b1, b2) }
    }
    pub(super) unsafe fn coset_fold_ext(
        src: &[BinExt],
        r: BinExt,
        lut: &[[GF2_64; 256]; 4],
        j_start: usize,
        dst: &mut [BinExt],
    ) {
        if dst.len() >= 16 {
            let pr = PreparedBinExtWasm::new(&r);
            for (k, (out, p)) in dst.iter_mut().zip(src.chunks_exact(2)).enumerate() {
                let jb = ((j_start + k) as u32).to_le_bytes();
                let tw = lut[0][jb[0] as usize].0
                    ^ lut[1][jb[1] as usize].0
                    ^ lut[2][jb[2] as usize].0
                    ^ lut[3][jb[3] as usize].0;
                let diff = xor_limbs(&p[0], &p[1]);
                let pr_v = pr.mul(&diff);
                let tw_v = reduce5_v128(unsafe { WasmSimd128::mul_gf64(&diff, tw) });
                *out = xor_limbs(&p[0], &xor_limbs(&pr_v, &tw_v));
            }
        } else {
            unsafe { coset_fold_ext_with::<WasmSimd128>(src, r, lut, j_start, dst) }
        }
    }
    pub(super) unsafe fn lerp_gf64_ext(
        s_a: BinExt,
        a: &[GF2_64],
        s_b: BinExt,
        b: &[BinExt],
        dst: &mut [BinExt],
    ) {
        if dst.len() >= 16 {
            let psa = PreparedBinExtWasm::new(&s_a);
            let psb = PreparedBinExtWasm::new(&s_b);
            for i in 0..dst.len() {
                let mut acc = raw9_zero();
                psa.mul_gf64_acc_raw9(a[i].0, &mut acc);
                psb.mul_acc_raw9(&b[i], &mut acc);
                dst[i] = reduce5_raw9(acc);
            }
        } else {
            unsafe { lerp_gf64_ext_with::<WasmSimd128>(s_a, a, s_b, b, dst) }
        }
    }
    pub(super) unsafe fn mul_slice(a: &[BinExt], b: &[BinExt], dst: &mut [BinExt]) {
        unsafe { mul_slice_with::<WasmSimd128>(a, b, dst) }
    }
    pub(super) unsafe fn product3(a: &[BinExt], b: &[BinExt], c: &[BinExt]) -> [BinExt; 3] {
        unsafe { product3_with::<WasmSimd128>(a, b, c) }
    }
    pub(super) unsafe fn fold_fibers_gf64(plan: &FiberFold, first: usize, code: &[GF2_64], dst: &mut [BinExt]) {
        unsafe { fold_fibers_gf64_with::<WasmSimd128>(plan, first, code, dst) }
    }
    pub(super) unsafe fn fold_fibers(plan: &FiberFold, first: usize, code: &[BinExt], dst: &mut [BinExt]) {
        unsafe { fold_fibers_with::<WasmSimd128>(plan, first, code, dst) }
    }
}

#[cfg(target_arch = "x86_64")]
mod x86_simd {
    use core::arch::x86_64::*;

    use super::{Backend, BinExt, GF2_64};
    use crate::gf64::MOD_POLY_LOW;

    /// Two coefficients `a = (h_a X^64 + l_a)` and `b` reduced by shifts, with no carryless
    /// multiply: `h X^64 = g (X^4 + X^3 + X + 1)` with `g = h + (h >> 63) + (h >> 61) + (h >> 60)`
    /// (the bits `h (X^4 + X^3 + X)` pushes past `X^63`, folded once more; they stay below `X^8`).
    /// Returns `[r_a, r_b]`.
    #[inline]
    #[target_feature(enable = "sse2")]
    pub(super) fn reduce_pair_shifts(a: __m128i, b: __m128i) -> __m128i {
        let l = _mm_unpacklo_epi64(a, b);
        let h = _mm_unpackhi_epi64(a, b);
        let g = _mm_xor_si128(
            _mm_xor_si128(h, _mm_srli_epi64::<63>(h)),
            _mm_xor_si128(_mm_srli_epi64::<61>(h), _mm_srli_epi64::<60>(h)),
        );
        let lg = _mm_xor_si128(l, g);
        let g1 = _mm_xor_si128(_mm_slli_epi64::<1>(g), _mm_slli_epi64::<3>(g));
        _mm_xor_si128(_mm_xor_si128(lg, g1), _mm_slli_epi64::<4>(g))
    }

    /// The five coefficients of an `Acc` reduced by [`reduce_pair_shifts`].
    #[inline]
    #[target_feature(enable = "sse2")]
    fn reduce5_shifts(x: &[__m128i; 5]) -> BinExt {
        let r01 = reduce_pair_shifts(x[0], x[1]);
        let r23 = reduce_pair_shifts(x[2], x[3]);
        let r4 = reduce_pair_shifts(x[4], x[4]);
        let mut out = [0u64; 6];
        // SAFETY: three 16-byte stores at lanes 0, 2 and 4 of a 6-lane array.
        unsafe {
            _mm_storeu_si128(out.as_mut_ptr().cast(), r01);
            _mm_storeu_si128(out.as_mut_ptr().add(2).cast(), r23);
            _mm_storeu_si128(out.as_mut_ptr().add(4).cast(), r4);
        }
        BinExt([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2]), GF2_64(out[3]), GF2_64(out[4])])
    }

    #[inline]
    #[target_feature(enable = "pclmulqdq")]
    fn reduce_xmm(x: __m128i) -> GF2_64 {
        let poly = _mm_set_epi64x(0, MOD_POLY_LOW as i64);
        let t1 = _mm_clmulepi64_si128::<0x01>(x, poly);
        let t2 = _mm_clmulepi64_si128::<0x01>(t1, poly);
        GF2_64(_mm_cvtsi128_si64(_mm_xor_si128(_mm_xor_si128(x, t1), t2)) as u64)
    }

    /// Core 15-mul Karatsuba over `GF(2^64)[Y]/(Y^5+Y^2+1)` entirely in XMM registers:
    /// loads directly into XMM (zero GP->XMM transfers), forms all 10 sums with 5 vector XORs,
    /// and uses the GF(2)-cancelled 19-XOR recombination tree.
    ///
    /// A macro, expanded in `Backend::mul`: a `#[target_feature]` function of this size is not
    /// inlined into the kernels (`#[inline(always)]` cannot be combined with it), and as a call it
    /// returns its five registers through memory.
    macro_rules! mul_unreduced_xmm_body {
        ($a:expr, $b:expr) => {{
            // `a` and `b` are `&[GF2_64; 5]` (40 bytes), `GF2_64` is `#[repr(transparent)]` over `u64`.
            let (a01, a23, a4) = {
                let ptr = $a.as_ptr().cast::<u64>();
                (
                    _mm_loadu_si128(ptr.cast()),
                    _mm_loadu_si128(ptr.add(2).cast()),
                    _mm_loadl_epi64(ptr.add(4).cast()),
                )
            };
            let (b01, b23, b4) = {
                let ptr = $b.as_ptr().cast::<u64>();
                (
                    _mm_loadu_si128(ptr.cast()),
                    _mm_loadu_si128(ptr.add(2).cast()),
                    _mm_loadl_epi64(ptr.add(4).cast()),
                )
            };
            mul_unreduced_xmm_body!(a01, a23, a4, b01, b23, b4)
        }};
        // The operands as registers: limbs `(0, 1)`, `(2, 3)` and `4` of each.
        ($a01:expr, $a23:expr, $a4:expr, $b01:expr, $b23:expr, $b4:expr) => {{
            let (a01, a23, a4, b01, b23, b4) = ($a01, $a23, $a4, $b01, $b23, $b4);

            let d0 = _mm_clmulepi64_si128::<0x00>(a01, b01);
            let d1 = _mm_clmulepi64_si128::<0x11>(a01, b01);
            let d2 = _mm_clmulepi64_si128::<0x00>(a23, b23);
            let d3 = _mm_clmulepi64_si128::<0x11>(a23, b23);
            let d4 = _mm_clmulepi64_si128::<0x00>(a4, b4);

            let a32 = _mm_shuffle_epi32::<0x4E>(a23);
            let b32 = _mm_shuffle_epi32::<0x4E>(b23);
            let a44 = _mm_unpacklo_epi64(a4, a4);
            let b44 = _mm_unpacklo_epi64(b4, b4);

            let ax_01_23 = _mm_xor_si128(_mm_unpacklo_epi64(a01, a23), _mm_unpackhi_epi64(a01, a23));
            let bx_01_23 = _mm_xor_si128(_mm_unpacklo_epi64(b01, b23), _mm_unpackhi_epi64(b01, b23));
            let ax_02_13 = _mm_xor_si128(a01, a23);
            let bx_02_13 = _mm_xor_si128(b01, b23);
            let ax_03_12 = _mm_xor_si128(a01, a32);
            let bx_03_12 = _mm_xor_si128(b01, b32);
            let ax_04_14 = _mm_xor_si128(a01, a44);
            let bx_04_14 = _mm_xor_si128(b01, b44);
            let ax_24_34 = _mm_xor_si128(a23, a44);
            let bx_24_34 = _mm_xor_si128(b23, b44);

            let p01 = _mm_clmulepi64_si128::<0x00>(ax_01_23, bx_01_23);
            let p23 = _mm_clmulepi64_si128::<0x11>(ax_01_23, bx_01_23);
            let p02 = _mm_clmulepi64_si128::<0x00>(ax_02_13, bx_02_13);
            let p13 = _mm_clmulepi64_si128::<0x11>(ax_02_13, bx_02_13);
            let p03 = _mm_clmulepi64_si128::<0x00>(ax_03_12, bx_03_12);
            let p12 = _mm_clmulepi64_si128::<0x11>(ax_03_12, bx_03_12);
            let p04 = _mm_clmulepi64_si128::<0x00>(ax_04_14, bx_04_14);
            let p14 = _mm_clmulepi64_si128::<0x11>(ax_04_14, bx_04_14);
            let p24 = _mm_clmulepi64_si128::<0x00>(ax_24_34, bx_24_34);
            let p34 = _mm_clmulepi64_si128::<0x11>(ax_24_34, bx_24_34);

            let d01 = _mm_xor_si128(d0, d1);
            let d23 = _mm_xor_si128(d2, d3);
            let d0123 = _mm_xor_si128(d01, d23);
            let p14_23 = _mm_xor_si128(p14, p23);

            [
                _mm_xor_si128(p14_23, d0123),
                _mm_xor_si128(_mm_xor_si128(p01, p24), _mm_xor_si128(d0123, d4)),
                _mm_xor_si128(_mm_xor_si128(p02, p34), _mm_xor_si128(p14_23, _mm_xor_si128(d0, d4))),
                _mm_xor_si128(_mm_xor_si128(p03, p12), _mm_xor_si128(p24, d01)),
                _mm_xor_si128(_mm_xor_si128(p04, p13), _mm_xor_si128(p34, _mm_xor_si128(d01, d2))),
            ]
        }};
    }

    /// Reduce all five coefficients with VEX 128-bit shifts (no YMM transition / `vzeroupper`
    /// overhead and exact 16-byte store-to-load forwarding on Zen 3 / Skylake).
    #[inline]
    #[target_feature(enable = "avx2")]
    fn reduce5_shifts_avx2(x: &[__m128i; 5]) -> BinExt {
        #[inline]
        #[target_feature(enable = "avx2")]
        fn red2(a: __m128i, b: __m128i) -> __m128i {
            let l = _mm_unpacklo_epi64(a, b);
            let h = _mm_unpackhi_epi64(a, b);
            let g = _mm_xor_si128(
                _mm_xor_si128(h, _mm_srli_epi64::<63>(h)),
                _mm_xor_si128(_mm_srli_epi64::<61>(h), _mm_srli_epi64::<60>(h)),
            );
            let lg = _mm_xor_si128(l, g);
            let g1 = _mm_xor_si128(_mm_slli_epi64::<1>(g), _mm_slli_epi64::<3>(g));
            _mm_xor_si128(_mm_xor_si128(lg, g1), _mm_slli_epi64::<4>(g))
        }
        let mut out = [0u64; 5];
        // SAFETY: two 16-byte stores into `out[0..4]` and one 64-bit extract into `out[4]`.
        unsafe {
            let r01 = red2(x[0], x[1]);
            let r23 = red2(x[2], x[3]);
            let r4 = red2(x[4], x[4]);
            _mm_storeu_si128(out.as_mut_ptr().cast(), r01);
            _mm_storeu_si128(out.as_mut_ptr().add(2).cast(), r23);
            out[4] = _mm_cvtsi128_si64(r4) as u64;
        }
        BinExt([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2]), GF2_64(out[3]), GF2_64(out[4])])
    }

    /// `PCLMULQDQ` on 128-bit registers: one coefficient per register.
    pub(super) struct Pclmul;

    impl Backend for Pclmul {
        type E = BinExt;
        type Acc = [__m128i; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { [_mm_setzero_si128(); 5] }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe {
                [
                    _mm_xor_si128(x[0], y[0]),
                    _mm_xor_si128(x[1], y[1]),
                    _mm_xor_si128(x[2], y[2]),
                    _mm_xor_si128(x[3], y[3]),
                    _mm_xor_si128(x[4], y[4]),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_xmm_body!(&a.0, &b.0) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let vs = _mm_set1_epi64x(s as i64);
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x11>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(a23, vs),
                    _mm_clmulepi64_si128::<0x11>(a23, vs),
                    _mm_clmulepi64_si128::<0x00>(a4, vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let a01 = _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64);
                let a23 = _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a23, a23);
                let s3 = _mm_clmulepi64_si128::<0x11>(a23, a23);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                [_mm_xor_si128(s0, s4), s3, _mm_xor_si128(s1, s4), _mm_xor_si128(s3, s4), s2]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { reduce5_shifts(&x) }
        }
    }

    /// [`Pclmul`] for one product on its own, inline in its caller (`singles!`): an operand's limbs
    /// go to the registers word by word. A caller's operand is often a value just computed or
    /// copied, in memory as narrower stores than a 16-byte load: such a load waits for the stores
    /// to retire, a word load is forwarded.
    pub(super) struct PclmulSingle;

    impl Backend for PclmulSingle {
        type E = BinExt;
        type Acc = [__m128i; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { Pclmul::zero() }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe { Pclmul::add(x, y) }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe {
                mul_unreduced_xmm_body!(
                    _mm_set_epi64x(a.0[1].0 as i64, a.0[0].0 as i64),
                    _mm_set_epi64x(a.0[3].0 as i64, a.0[2].0 as i64),
                    _mm_set_epi64x(0, a.0[4].0 as i64),
                    _mm_set_epi64x(b.0[1].0 as i64, b.0[0].0 as i64),
                    _mm_set_epi64x(b.0[3].0 as i64, b.0[2].0 as i64),
                    _mm_set_epi64x(0, b.0[4].0 as i64)
                )
            }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe { Pclmul::mul_gf64(a, s) }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe { Pclmul::square(a) }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { Pclmul::reduce(x) }
        }
    }

    /// VEX 3-operand `PCLMULQDQ` + 256-bit `AVX2` shift reduction (optimal on Zen 2/3 & Haswell–Comet Lake).
    pub(super) struct PclmulAvx2;

    impl Backend for PclmulAvx2 {
        type E = BinExt;
        type Acc = [__m128i; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { [_mm_setzero_si128(); 5] }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe {
                [
                    _mm_xor_si128(x[0], y[0]),
                    _mm_xor_si128(x[1], y[1]),
                    _mm_xor_si128(x[2], y[2]),
                    _mm_xor_si128(x[3], y[3]),
                    _mm_xor_si128(x[4], y[4]),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_xmm_body!(&a.0, &b.0) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let ptr = a.0.as_ptr().cast::<u64>();
                let vs = _mm_set1_epi64x(s as i64);
                let a01 = _mm_loadu_si128(ptr.cast());
                let a23 = _mm_loadu_si128(ptr.add(2).cast());
                let a4 = _mm_loadl_epi64(ptr.add(4).cast());
                [
                    _mm_clmulepi64_si128::<0x00>(a01, vs),
                    _mm_clmulepi64_si128::<0x11>(a01, vs),
                    _mm_clmulepi64_si128::<0x00>(a23, vs),
                    _mm_clmulepi64_si128::<0x11>(a23, vs),
                    _mm_clmulepi64_si128::<0x00>(a4, vs),
                ]
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let ptr = a.0.as_ptr().cast::<u64>();
                let a01 = _mm_loadu_si128(ptr.cast());
                let a23 = _mm_loadu_si128(ptr.add(2).cast());
                let a4 = _mm_loadl_epi64(ptr.add(4).cast());
                let s0 = _mm_clmulepi64_si128::<0x00>(a01, a01);
                let s1 = _mm_clmulepi64_si128::<0x11>(a01, a01);
                let s2 = _mm_clmulepi64_si128::<0x00>(a23, a23);
                let s3 = _mm_clmulepi64_si128::<0x11>(a23, a23);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                [_mm_xor_si128(s0, s4), s3, _mm_xor_si128(s1, s4), _mm_xor_si128(s3, s4), s2]
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { reduce5_shifts_avx2(&x) }
        }
    }

    #[inline]
    #[target_feature(enable = "vpclmulqdq,avx2")]
    fn reduce_ymm(v: __m256i) -> (GF2_64, GF2_64) {
        let poly2 = _mm256_set_epi64x(0, MOD_POLY_LOW as i64, 0, MOD_POLY_LOW as i64);
        let t1 = _mm256_clmulepi64_epi128::<0x01>(v, poly2);
        let t2 = _mm256_clmulepi64_epi128::<0x01>(t1, poly2);
        let red = _mm256_xor_si256(_mm256_xor_si256(v, t1), t2);
        (GF2_64(_mm256_extract_epi64::<0>(red) as u64), GF2_64(_mm256_extract_epi64::<2>(red) as u64))
    }

    /// `VPCLMULQDQ` on 256-bit registers: coefficients `(0, 1)` and `(2, 3)` paired, 4 alone.
    pub(super) struct Vpclmul;

    impl Backend for Vpclmul {
        type E = BinExt;
        type Acc = (__m256i, __m256i, __m128i);
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            unsafe { (_mm256_setzero_si256(), _mm256_setzero_si256(), _mm_setzero_si128()) }
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            unsafe { (_mm256_xor_si256(x.0, y.0), _mm256_xor_si256(x.1, y.1), _mm_xor_si128(x.2, y.2)) }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe {
                let u = mul_unreduced_xmm_body!(&a.0, &b.0);
                (_mm256_set_m128i(u[1], u[0]), _mm256_set_m128i(u[3], u[2]), u[4])
            }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            unsafe {
                let sv = _mm256_set_epi64x(0, s as i64, 0, s as i64);
                let a01 = _mm256_set_epi64x(0, a.0[1].0 as i64, 0, a.0[0].0 as i64);
                let a23 = _mm256_set_epi64x(0, a.0[3].0 as i64, 0, a.0[2].0 as i64);
                (
                    _mm256_clmulepi64_epi128::<0x00>(a01, sv),
                    _mm256_clmulepi64_epi128::<0x00>(a23, sv),
                    _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a.0[4].0 as i64), _mm256_castsi256_si128(sv)),
                )
            }
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            unsafe {
                let v01 = _mm256_set_epi64x(0, a.0[1].0 as i64, 0, a.0[0].0 as i64);
                let v23 = _mm256_set_epi64x(0, a.0[3].0 as i64, 0, a.0[2].0 as i64);
                let s01 = _mm256_clmulepi64_epi128::<0x00>(v01, v01);
                let s23 = _mm256_clmulepi64_epi128::<0x00>(v23, v23);
                let a4 = _mm_set_epi64x(0, a.0[4].0 as i64);
                let s4 = _mm_clmulepi64_si128::<0x00>(a4, a4);
                let s0 = _mm256_castsi256_si128(s01);
                let s1 = _mm256_extracti128_si256::<1>(s01);
                let s2 = _mm256_castsi256_si128(s23);
                let s3 = _mm256_extracti128_si256::<1>(s23);
                (
                    _mm256_set_m128i(s3, _mm_xor_si128(s0, s4)),
                    _mm256_set_m128i(_mm_xor_si128(s3, s4), _mm_xor_si128(s1, s4)),
                    s2,
                )
            }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe {
                let (r0, r1) = reduce_ymm(x.0);
                let (r2, r3) = reduce_ymm(x.1);
                BinExt([r0, r1, r2, r3, reduce_xmm(x.2)])
            }
        }
    }
}

#[cfg(target_arch = "x86_64")]
kernels!(pclmul, BinExt, x86_simd::Pclmul, "pclmulqdq");
#[cfg(target_arch = "x86_64")]
kernels!(pclmul_avx2, BinExt, x86_simd::PclmulAvx2, "pclmulqdq,avx2");
// One element on its own is cheaper on 128-bit registers (see `avx512_vpclmul`'s single entries).
#[cfg(target_arch = "x86_64")]
kernels!(vpclmul, BinExt, x86_simd::Vpclmul, "vpclmulqdq,avx2", singles pclmul_avx2);

/// Four-wide SoA `AVX-512F + AVX-512VL + VPCLMULQDQ` kernels over `GF(2^320)`:
/// packs 4 `BinExt` elements into three `__m512i` registers `(v01, v23, v44)` so each
/// `_mm512_clmulepi64_epi128` executes 4 independent `64x64 -> 128` carryless products in
/// lockstep, with vectorized shift/`vpternlogq` reduction modulo `X^64 + X^4 + X^3 + X + 1`.
#[cfg(target_arch = "x86_64")]
mod avx512_vpclmul {
    use core::arch::x86_64::*;

    use super::{BinExt, FiberFold, GF2_64};

    /// Four `BinExt` elements packed across 4 x 128-bit slots:
    /// - `.0`: `[e0.0, e0.1 | e1.0, e1.1 | e2.0, e2.1 | e3.0, e3.1]`
    /// - `.1`: `[e0.2, e0.3 | e1.2, e1.3 | e2.2, e2.3 | e3.2, e3.3]`
    /// - `.2`: `[e0.4, e0.4 | e1.4, e1.4 | e2.4, e2.4 | e3.4, e3.4]`
    #[derive(Clone, Copy)]
    struct Ext4(__m512i, __m512i, __m512i);

    /// Four unreduced `BinExt` products after folding `Y^5 = Y^2 + 1`:
    /// each `__m512i` holds four 128-bit unreduced coefficients (one per element).
    type Acc4 = [__m512i; 5];

    /// Precomputed Karatsuba operand vectors for a broadcast scalar `BinExt` (hoisted out of loops).
    #[derive(Clone, Copy)]
    struct ScalarPre4 {
        b01: __m512i,
        b23: __m512i,
        b44: __m512i,
        bx_01_23: __m512i,
        bx_02_13: __m512i,
        bx_03_12: __m512i,
        bx_04_14: __m512i,
        bx_24_34: __m512i,
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn zero4() -> Acc4 {
        [_mm512_setzero_si512(); 5]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn add4(x: Acc4, y: Acc4) -> Acc4 {
        [
            _mm512_xor_si512(x[0], y[0]),
            _mm512_xor_si512(x[1], y[1]),
            _mm512_xor_si512(x[2], y[2]),
            _mm512_xor_si512(x[3], y[3]),
            _mm512_xor_si512(x[4], y[4]),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn xor_ext4(a: Ext4, b: Ext4) -> Ext4 {
        Ext4(_mm512_xor_si512(a.0, b.0), _mm512_xor_si512(a.1, b.1), _mm512_xor_si512(a.2, b.2))
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn broadcast_ext4(s: &BinExt) -> Ext4 {
        let p = s.0.as_ptr().cast::<u64>();
        // SAFETY: `s` has 5 contiguous `u64` limbs.
        let (s01, s23, s44) = unsafe {
            (
                _mm512_broadcast_i32x4(_mm_loadu_si128(p.cast())),
                _mm512_broadcast_i32x4(_mm_loadu_si128(p.add(2).cast())),
                _mm512_set1_epi64(*p.add(4) as i64),
            )
        };
        Ext4(s01, s23, s44)
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn precomp_scalar4(s: &BinExt) -> ScalarPre4 {
        let b = unsafe { broadcast_ext4(s) };
        let b32 = _mm512_shuffle_epi32::<0x4E>(b.1);
        ScalarPre4 {
            b01: b.0,
            b23: b.1,
            b44: b.2,
            bx_01_23: _mm512_xor_si512(_mm512_unpacklo_epi64(b.0, b.1), _mm512_unpackhi_epi64(b.0, b.1)),
            bx_02_13: _mm512_xor_si512(b.0, b.1),
            bx_03_12: _mm512_xor_si512(b.0, b32),
            bx_04_14: _mm512_xor_si512(b.0, b.2),
            bx_24_34: _mm512_xor_si512(b.1, b.2),
        }
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn precomp_ext4(b: Ext4) -> ScalarPre4 {
        let b32 = _mm512_shuffle_epi32::<0x4E>(b.1);
        ScalarPre4 {
            b01: b.0,
            b23: b.1,
            b44: b.2,
            bx_01_23: _mm512_xor_si512(_mm512_unpacklo_epi64(b.0, b.1), _mm512_unpackhi_epi64(b.0, b.1)),
            bx_02_13: _mm512_xor_si512(b.0, b.1),
            bx_03_12: _mm512_xor_si512(b.0, b32),
            bx_04_14: _mm512_xor_si512(b.0, b.2),
            bx_24_34: _mm512_xor_si512(b.1, b.2),
        }
    }

    /// Load 4 contiguous `BinExt` elements (160 bytes = 20 `u64`s) into `Ext4` via 3 ZMM loads.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn load4_contiguous(ptr: *const BinExt) -> Ext4 {
        let p = ptr.cast::<u64>();
        // SAFETY: caller guarantees at least 4 contiguous `BinExt` elements (20 `u64`s) at `ptr`.
        let (w0, w1, w2) = unsafe {
            (
                _mm512_loadu_si512(p.cast()),
                _mm512_loadu_si512(p.add(8).cast()),
                _mm512_loadu_si512(p.add(12).cast()),
            )
        };
        let idx_01 = _mm512_set_epi64(0, 15, 11, 10, 6, 5, 1, 0);
        let idx_23 = _mm512_set_epi64(14, 13, 9, 8, 0, 7, 3, 2);
        let idx_44 = _mm512_set_epi64(0, 0, 14, 14, 9, 9, 4, 4);
        let t01 = _mm512_permutex2var_epi64(w0, idx_01, w1);
        let v01 = _mm512_mask_permutexvar_epi64(t01, 0x80, _mm512_set1_epi64(4), w2);
        let t23 = _mm512_permutex2var_epi64(w0, idx_23, w2);
        let v23 = _mm512_mask_broadcastq_epi64(t23, 0x08, _mm512_castsi512_si128(w1));
        let t44 = _mm512_permutex2var_epi64(w0, idx_44, w1);
        let v44 = _mm512_mask_permutexvar_epi64(t44, 0xC0, _mm512_set1_epi64(7), w2);
        Ext4(v01, v23, v44)
    }

    /// Load 4 interleaved `(even, odd)` pairs (8 contiguous `BinExt`s) into `(even4, odd4)`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn load4_pairs(ptr: *const BinExt) -> (Ext4, Ext4) {
        let a = unsafe { load4_contiguous(ptr) };
        let b = unsafe { load4_contiguous(ptr.add(4)) };
        let even = Ext4(
            _mm512_shuffle_i64x2::<0x88>(a.0, b.0),
            _mm512_shuffle_i64x2::<0x88>(a.1, b.1),
            _mm512_shuffle_i64x2::<0x88>(a.2, b.2),
        );
        let odd = Ext4(
            _mm512_shuffle_i64x2::<0xDD>(a.0, b.0),
            _mm512_shuffle_i64x2::<0xDD>(a.1, b.1),
            _mm512_shuffle_i64x2::<0xDD>(a.2, b.2),
        );
        (even, odd)
    }

    /// Store `Ext4` back into 4 contiguous `BinExt` elements (exact 160 bytes, zero over-write).
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn store4_contiguous(ptr: *mut BinExt, v: Ext4) {
        let p = ptr.cast::<u64>();
        let idx_out0 = _mm512_set_epi64(10, 3, 2, 0, 9, 8, 1, 0);
        let idx_out1 = _mm512_set_epi64(6, 0, 13, 12, 5, 4, 0, 11);
        let idx_out2 = _mm512_set_epi64(0, 0, 0, 0, 0, 15, 14, 7);
        let idx_r4_1 = _mm512_set_epi64(0, 4, 0, 0, 0, 0, 2, 0);

        let t0 = _mm512_permutex2var_epi64(v.0, idx_out0, v.1);
        let out0 = _mm512_mask_broadcastq_epi64(t0, 0x10, _mm512_castsi512_si128(v.2));
        let t1 = _mm512_permutex2var_epi64(v.0, idx_out1, v.1);
        let out1 = _mm512_mask_permutexvar_epi64(t1, 0x42, idx_r4_1, v.2);
        let t2 = _mm512_permutex2var_epi64(v.0, idx_out2, v.1);
        let out2 = _mm512_mask_permutexvar_epi64(t2, 0x08, _mm512_set1_epi64(6), v.2);
        // SAFETY: caller guarantees 4 writable `BinExt` elements (20 `u64`s) at `ptr`.
        unsafe {
            _mm512_storeu_si512(p.cast(), out0);
            _mm512_storeu_si512(p.add(8).cast(), out1);
            _mm512_mask_storeu_epi64(p.add(16).cast(), 0x0F, out2);
        }
    }

    /// 4-wide Karatsuba-5 with precomputed right-hand operand (`15` ZMM `vpclmulqdq` for 4 products).
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn mul4_precomp(a: Ext4, b: &ScalarPre4) -> Acc4 {
        let d0 = _mm512_clmulepi64_epi128::<0x00>(a.0, b.b01);
        let d1 = _mm512_clmulepi64_epi128::<0x11>(a.0, b.b01);
        let d2 = _mm512_clmulepi64_epi128::<0x00>(a.1, b.b23);
        let d3 = _mm512_clmulepi64_epi128::<0x11>(a.1, b.b23);
        let d4 = _mm512_clmulepi64_epi128::<0x00>(a.2, b.b44);

        let a32 = _mm512_shuffle_epi32::<0x4E>(a.1);
        let ax_01_23 = _mm512_xor_si512(_mm512_unpacklo_epi64(a.0, a.1), _mm512_unpackhi_epi64(a.0, a.1));
        let ax_02_13 = _mm512_xor_si512(a.0, a.1);
        let ax_03_12 = _mm512_xor_si512(a.0, a32);
        let ax_04_14 = _mm512_xor_si512(a.0, a.2);
        let ax_24_34 = _mm512_xor_si512(a.1, a.2);

        let p01 = _mm512_clmulepi64_epi128::<0x00>(ax_01_23, b.bx_01_23);
        let p23 = _mm512_clmulepi64_epi128::<0x11>(ax_01_23, b.bx_01_23);
        let p02 = _mm512_clmulepi64_epi128::<0x00>(ax_02_13, b.bx_02_13);
        let p13 = _mm512_clmulepi64_epi128::<0x11>(ax_02_13, b.bx_02_13);
        let p03 = _mm512_clmulepi64_epi128::<0x00>(ax_03_12, b.bx_03_12);
        let p12 = _mm512_clmulepi64_epi128::<0x11>(ax_03_12, b.bx_03_12);
        let p04 = _mm512_clmulepi64_epi128::<0x00>(ax_04_14, b.bx_04_14);
        let p14 = _mm512_clmulepi64_epi128::<0x11>(ax_04_14, b.bx_04_14);
        let p24 = _mm512_clmulepi64_epi128::<0x00>(ax_24_34, b.bx_24_34);
        let p34 = _mm512_clmulepi64_epi128::<0x11>(ax_24_34, b.bx_24_34);

        let d01 = _mm512_xor_si512(d0, d1);
        let d23 = _mm512_xor_si512(d2, d3);
        let d0123 = _mm512_xor_si512(d01, d23);
        let p14_23 = _mm512_xor_si512(p14, p23);

        [
            _mm512_xor_si512(p14_23, d0123),
            _mm512_ternarylogic_epi64::<0x96>(p01, p24, _mm512_xor_si512(d0123, d4)),
            _mm512_ternarylogic_epi64::<0x96>(
                _mm512_xor_si512(p02, p34),
                p14_23,
                _mm512_xor_si512(d0, d4),
            ),
            _mm512_ternarylogic_epi64::<0x96>(_mm512_xor_si512(p03, p12), p24, d01),
            _mm512_ternarylogic_epi64::<0x96>(
                _mm512_xor_si512(p04, p13),
                p34,
                _mm512_xor_si512(d01, d2),
            ),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn mul4(a: Ext4, b: Ext4) -> Acc4 {
        let bp = unsafe { precomp_ext4(b) };
        unsafe { mul4_precomp(a, &bp) }
    }

    /// 4-wide `BinExt * GF2_64` where `s_dup = [s0, s0 | s1, s1 | s2, s2 | s3, s3]`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn mul_gf64_4(a: Ext4, s_dup: __m512i) -> Acc4 {
        [
            _mm512_clmulepi64_epi128::<0x00>(a.0, s_dup),
            _mm512_clmulepi64_epi128::<0x11>(a.0, s_dup),
            _mm512_clmulepi64_epi128::<0x00>(a.1, s_dup),
            _mm512_clmulepi64_epi128::<0x11>(a.1, s_dup),
            _mm512_clmulepi64_epi128::<0x00>(a.2, s_dup),
        ]
    }

    /// Vectorized 8-limb shift/`vpternlogq` reduction of paired 128-bit coefficients `(a, b)`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) fn reduce_pair_zmm(a: __m512i, b: __m512i) -> __m512i {
        let l = _mm512_unpacklo_epi64(a, b);
        let h = _mm512_unpackhi_epi64(a, b);
        crate::clmul::reduce_zmm(l, h)
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn reduce4(x: Acc4) -> Ext4 {
        Ext4(
            reduce_pair_zmm(x[0], x[1]),
            reduce_pair_zmm(x[2], x[3]),
            reduce_pair_zmm(x[4], x[4]),
        )
    }

    /// Horizontal XOR of the four 128-bit slots of a ZMM register into one XMM.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) fn hxor4_128(v: __m512i) -> __m128i {
        let lo256 = _mm512_castsi512_si256(v);
        let hi256 = _mm512_extracti64x4_epi64::<1>(v);
        let x256 = _mm256_xor_si256(lo256, hi256);
        _mm_xor_si128(_mm256_castsi256_si128(x256), _mm256_extracti128_si256::<1>(x256))
    }

    /// Reduce five 128-bit coefficients into one `BinExt` using a single ZMM shift-reduction.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn reduce5_single(x: [__m128i; 5]) -> BinExt {
        let even = _mm512_inserti32x4::<2>(
            _mm512_inserti32x4::<1>(_mm512_castsi128_si512(x[0]), x[2]),
            x[4],
        );
        let odd = _mm512_inserti32x4::<1>(_mm512_castsi128_si512(x[1]), x[3]);
        let red = reduce_pair_zmm(even, odd);
        let mut out = [GF2_64::ZERO; 5];
        // SAFETY: `out` is 5 writable `u64` entries (`mask = 0x1F`).
        unsafe { _mm512_mask_storeu_epi64(out.as_mut_ptr().cast(), 0x1F, red) };
        BinExt(out)
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn hxor_acc4(x: Acc4) -> [__m128i; 5] {
        [
            hxor4_128(x[0]),
            hxor4_128(x[1]),
            hxor4_128(x[2]),
            hxor4_128(x[3]),
            hxor4_128(x[4]),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn add_single(a: [__m128i; 5], b: [__m128i; 5]) -> [__m128i; 5] {
        [
            _mm_xor_si128(a[0], b[0]),
            _mm_xor_si128(a[1], b[1]),
            _mm_xor_si128(a[2], b[2]),
            _mm_xor_si128(a[3], b[3]),
            _mm_xor_si128(a[4], b[4]),
        ]
    }

    /// Single-element Karatsuba-5 using just FOUR 512-bit `vpclmulqdq` instructions.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn mul_unreduced_single(a: &BinExt, b: &BinExt) -> [__m128i; 5] {
        // SAFETY: `a` and `b` have 5 contiguous `u64` limbs (`mask = 0x1F`).
        let (a_raw, b_raw) = unsafe {
            (
                _mm512_maskz_loadu_epi64(0x1F, a.0.as_ptr().cast()),
                _mm512_maskz_loadu_epi64(0x1F, b.0.as_ptr().cast()),
            )
        };
        let idx_base = _mm512_set_epi64(7, 3, 2, 4, 3, 2, 1, 0);
        let idx_4 = _mm512_set1_epi64(4);
        let idx_l = _mm512_set_epi64(2, 1, 1, 1, 0, 0, 0, 0);
        let idx_r = _mm512_set_epi64(3, 4, 3, 2, 4, 3, 2, 1);

        let va_base = _mm512_permutexvar_epi64(idx_base, a_raw);
        let va0 = _mm512_mask_xor_epi64(va_base, 0x60, va_base, _mm512_permutexvar_epi64(idx_4, a_raw));
        let va1 = _mm512_xor_si512(
            _mm512_permutexvar_epi64(idx_l, a_raw),
            _mm512_permutexvar_epi64(idx_r, a_raw),
        );

        let vb_base = _mm512_permutexvar_epi64(idx_base, b_raw);
        let vb0 = _mm512_mask_xor_epi64(vb_base, 0x60, vb_base, _mm512_permutexvar_epi64(idx_4, b_raw));
        let vb1 = _mm512_xor_si512(
            _mm512_permutexvar_epi64(idx_l, b_raw),
            _mm512_permutexvar_epi64(idx_r, b_raw),
        );

        let r0 = _mm512_clmulepi64_epi128::<0x00>(va0, vb0); // [d0, d2, d4, p34]
        let r1 = _mm512_clmulepi64_epi128::<0x11>(va0, vb0); // [d1, d3, p24, 0]
        let r2 = _mm512_clmulepi64_epi128::<0x00>(va1, vb1); // [p01, p03, p12, p14]
        let r3 = _mm512_clmulepi64_epi128::<0x11>(va1, vb1); // [p02, p04, p13, p23]

        let r01 = _mm512_xor_si512(r0, r1);
        let r23 = _mm512_xor_si512(r2, r3);

        let d0 = _mm512_castsi512_si128(r0);
        let d2 = _mm512_extracti32x4_epi32::<1>(r0);
        let d4 = _mm512_extracti32x4_epi32::<2>(r0);
        let p34 = _mm512_extracti32x4_epi32::<3>(r0);
        let p24 = _mm512_extracti32x4_epi32::<2>(r1);

        let d01 = _mm512_castsi512_si128(r01);
        let d23 = _mm512_extracti32x4_epi32::<1>(r01);
        let d4_p24 = _mm512_extracti32x4_epi32::<2>(r01);
        let p14_23 = _mm512_extracti32x4_epi32::<3>(r23);

        let p01 = _mm512_castsi512_si128(r2);
        let p03 = _mm512_extracti32x4_epi32::<1>(r2);
        let p12 = _mm512_extracti32x4_epi32::<2>(r2);
        let p02 = _mm512_castsi512_si128(r3);
        let p04 = _mm512_extracti32x4_epi32::<1>(r3);
        let p13 = _mm512_extracti32x4_epi32::<2>(r3);

        let d0123 = _mm_xor_si128(d01, d23);
        [
            _mm_xor_si128(p14_23, d0123),
            _mm_ternarylogic_epi64::<0x96>(p01, d4_p24, d0123),
            _mm_ternarylogic_epi64::<0x96>(_mm_xor_si128(p02, p34), p14_23, _mm_xor_si128(d0, d4)),
            _mm_ternarylogic_epi64::<0x96>(_mm_xor_si128(p03, p12), p24, d01),
            _mm_ternarylogic_epi64::<0x96>(_mm_xor_si128(p04, p13), p34, _mm_xor_si128(d01, d2)),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn mul_gf64_unreduced_single(a: &BinExt, s: u64) -> [__m128i; 5] {
        // SAFETY: `a` has 5 contiguous `u64` limbs.
        let va = unsafe { _mm512_maskz_loadu_epi64(0x1F, a.0.as_ptr().cast()) };
        let vs = _mm512_set1_epi64(s as i64);
        let pe = _mm512_clmulepi64_epi128::<0x00>(va, vs);
        let po = _mm512_clmulepi64_epi128::<0x11>(va, vs);
        [
            _mm512_castsi512_si128(pe),
            _mm512_castsi512_si128(po),
            _mm512_extracti32x4_epi32::<1>(pe),
            _mm512_extracti32x4_epi32::<1>(po),
            _mm512_extracti32x4_epi32::<2>(pe),
        ]
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn load_gf64_dup4(ptr: *const GF2_64) -> __m512i {
        // SAFETY: caller guarantees at least 4 contiguous `GF2_64` elements.
        let raw = unsafe { _mm512_castsi256_si512(_mm256_loadu_si256(ptr.cast())) };
        _mm512_permutexvar_epi64(_mm512_set_epi64(3, 3, 2, 2, 1, 1, 0, 0), raw)
    }

    // One product on its own gains nothing from 512-bit registers: its masked 40-byte load waits
    // on whatever narrower stores wrote the operand, and its masked store blocks the caller's
    // reload. Measured on Zen 5 (`kernel_bench`, "each" rows): 22 ns that way against 10 ns for
    // the 128-bit product, 14 against 5 for a `GF(2^64)` scalar, 17 against 5 for a square.
    // For the tests, and for builds without the carryless multiply as a target feature.
    #[allow(unused_imports)]
    pub(super) use super::pclmul_avx2::{mul, mul_gf64, square};

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
        let n = a.len();
        let mut acc4 = unsafe { zero4() };
        let mut i = 0usize;
        while i + 4 <= n {
            let va = unsafe { load4_contiguous(a.as_ptr().add(i)) };
            let vb = unsafe { load4_contiguous(b.as_ptr().add(i)) };
            acc4 = unsafe { add4(acc4, mul4(va, vb)) };
            i += 4;
        }
        let mut acc = hxor_acc4(acc4);
        while i < n {
            acc = add_single(acc, mul_unreduced_single(&a[i], &b[i]));
            i += 1;
        }
        reduce5_single(acc)
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        let n = a.len();
        let mut acc4 = unsafe { zero4() };
        let mut i = 0usize;
        while i + 4 <= n {
            let va = unsafe { load4_contiguous(a.as_ptr().add(i)) };
            let vs = unsafe { load_gf64_dup4(b.as_ptr().add(i)) };
            acc4 = unsafe { add4(acc4, mul_gf64_4(va, vs)) };
            i += 4;
        }
        let mut acc = hxor_acc4(acc4);
        while i < n {
            acc = add_single(acc, mul_gf64_unreduced_single(&a[i], b[i].0));
            i += 1;
        }
        reduce5_single(acc)
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_products(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        let pairs = a.len() / 2;
        let (mut c0_4, mut c1_4, mut c2_4) = unsafe { (zero4(), zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let ad = unsafe { xor_ext4(ae, ao) };
            let bd = unsafe { xor_ext4(be, bo) };
            c0_4 = unsafe { add4(c0_4, mul4(ae, be)) };
            c1_4 = unsafe { add4(c1_4, mul4(ao, bo)) };
            c2_4 = unsafe { add4(c2_4, mul4(ad, bd)) };
            j += 4;
        }
        let (mut c0, mut c1, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c1_4), hxor_acc4(c2_4));
        while j < pairs {
            let (a0, a1) = (&a[2 * j], &a[2 * j + 1]);
            let (b0, b1) = (&b[2 * j], &b[2 * j + 1]);
            c0 = add_single(c0, mul_unreduced_single(a0, b0));
            c1 = add_single(c1, mul_unreduced_single(a1, b1));
            c2 = add_single(c2, mul_unreduced_single(&super::xor_limbs(a0, a1), &super::xor_limbs(b0, b1)));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c1), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_products_c02(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        let pairs = a.len() / 2;
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let ad = unsafe { xor_ext4(ae, ao) };
            let bd = unsafe { xor_ext4(be, bo) };
            c0_4 = unsafe { add4(c0_4, mul4(ae, be)) };
            c2_4 = unsafe { add4(c2_4, mul4(ad, bd)) };
            j += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while j < pairs {
            let (a0, a1) = (&a[2 * j], &a[2 * j + 1]);
            let (b0, b1) = (&b[2 * j], &b[2 * j + 1]);
            c0 = add_single(c0, mul_unreduced_single(a0, b0));
            c2 = add_single(c2, mul_unreduced_single(&super::xor_limbs(a0, a1), &super::xor_limbs(b0, b1)));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_products_c02_gf64(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
        let pairs = a.len() / 2;
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let idx_e = _mm512_set_epi64(6, 6, 4, 4, 2, 2, 0, 0);
        let idx_o = _mm512_set_epi64(7, 7, 5, 5, 3, 3, 1, 1);
        let mut j = 0usize;
        while j + 4 <= pairs {
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            // SAFETY: `2 * j + 8 <= b.len()`.
            let b_raw = unsafe { _mm512_loadu_si512(b.as_ptr().add(2 * j).cast()) };
            let be = _mm512_permutexvar_epi64(idx_e, b_raw);
            let bo = _mm512_permutexvar_epi64(idx_o, b_raw);
            let ad = unsafe { xor_ext4(ae, ao) };
            let bd = _mm512_xor_si512(be, bo);
            c0_4 = unsafe { add4(c0_4, mul_gf64_4(ae, be)) };
            c2_4 = unsafe { add4(c2_4, mul_gf64_4(ad, bd)) };
            j += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while j < pairs {
            let (a0, a1) = (&a[2 * j], &a[2 * j + 1]);
            let (b0, b1) = (b[2 * j].0, b[2 * j + 1].0);
            c0 = add_single(c0, mul_gf64_unreduced_single(a0, b0));
            c2 = add_single(c2, mul_gf64_unreduced_single(&super::xor_limbs(a0, a1), b0 ^ b1));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_dot_diff(
        a0: &[BinExt],
        a1: &[BinExt],
        b0: &[BinExt],
        b1: &[BinExt],
    ) -> [BinExt; 2] {
        let n = a0.len();
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let mut i = 0usize;
        while i + 4 <= n {
            let va0 = unsafe { load4_contiguous(a0.as_ptr().add(i)) };
            let va1 = unsafe { load4_contiguous(a1.as_ptr().add(i)) };
            let vb0 = unsafe { load4_contiguous(b0.as_ptr().add(i)) };
            let vb1 = unsafe { load4_contiguous(b1.as_ptr().add(i)) };
            c0_4 = unsafe { add4(c0_4, mul4(va0, vb0)) };
            c2_4 = unsafe { add4(c2_4, mul4(xor_ext4(va0, va1), xor_ext4(vb0, vb1))) };
            i += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while i < n {
            c0 = add_single(c0, mul_unreduced_single(&a0[i], &b0[i]));
            c2 = add_single(
                c2,
                mul_unreduced_single(&super::xor_limbs(&a0[i], &a1[i]), &super::xor_limbs(&b0[i], &b1[i])),
            );
            i += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn pair_dot_diff_gf64(
        a0: &[BinExt],
        a1: &[BinExt],
        b0: &[GF2_64],
        b1: &[GF2_64],
    ) -> [BinExt; 2] {
        let n = a0.len();
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let mut i = 0usize;
        while i + 4 <= n {
            let va0 = unsafe { load4_contiguous(a0.as_ptr().add(i)) };
            let va1 = unsafe { load4_contiguous(a1.as_ptr().add(i)) };
            let vb0 = unsafe { load_gf64_dup4(b0.as_ptr().add(i)) };
            let vb1 = unsafe { load_gf64_dup4(b1.as_ptr().add(i)) };
            c0_4 = unsafe { add4(c0_4, mul_gf64_4(va0, vb0)) };
            c2_4 = unsafe { add4(c2_4, mul_gf64_4(xor_ext4(va0, va1), _mm512_xor_si512(vb0, vb1))) };
            i += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while i < n {
            c0 = add_single(c0, mul_gf64_unreduced_single(&a0[i], b0[i].0));
            c2 = add_single(c2, mul_gf64_unreduced_single(&super::xor_limbs(&a0[i], &a1[i]), b0[i].0 ^ b1[i].0));
            i += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn weighted_pair_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        let pairs = w.len();
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let w4 = unsafe { load4_contiguous(w.as_ptr().add(j)) };
            let wp = unsafe { precomp_ext4(w4) };
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let v0 = reduce4(unsafe { mul4(ae, be) });
            let v2 = reduce4(unsafe { mul4(xor_ext4(ae, ao), xor_ext4(be, bo)) });
            c0_4 = unsafe { add4(c0_4, mul4_precomp(v0, &wp)) };
            c2_4 = unsafe { add4(c2_4, mul4_precomp(v2, &wp)) };
            j += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while j < pairs {
            let v0 = reduce5_single(mul_unreduced_single(&a[2 * j], &b[2 * j]));
            let v2 = reduce5_single(mul_unreduced_single(
                &super::xor_limbs(&a[2 * j], &a[2 * j + 1]),
                &super::xor_limbs(&b[2 * j], &b[2 * j + 1]),
            ));
            c0 = add_single(c0, mul_unreduced_single(&w[j], &v0));
            c2 = add_single(c2, mul_unreduced_single(&w[j], &v2));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn weighted_pair_products_01inf(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        let pairs = w.len();
        let (mut c0_4, mut c1_4, mut c2_4) = unsafe { (zero4(), zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let w4 = unsafe { load4_contiguous(w.as_ptr().add(j)) };
            let wp = unsafe { precomp_ext4(w4) };
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let v0 = reduce4(unsafe { mul4(ae, be) });
            let v1 = reduce4(unsafe { mul4(ao, bo) });
            let v2 = reduce4(unsafe { mul4(xor_ext4(ae, ao), xor_ext4(be, bo)) });
            c0_4 = unsafe { add4(c0_4, mul4_precomp(v0, &wp)) };
            c1_4 = unsafe { add4(c1_4, mul4_precomp(v1, &wp)) };
            c2_4 = unsafe { add4(c2_4, mul4_precomp(v2, &wp)) };
            j += 4;
        }
        let (mut c0, mut c1, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c1_4), hxor_acc4(c2_4));
        while j < pairs {
            let v0 = reduce5_single(mul_unreduced_single(&a[2 * j], &b[2 * j]));
            let v1 = reduce5_single(mul_unreduced_single(&a[2 * j + 1], &b[2 * j + 1]));
            let v2 = reduce5_single(mul_unreduced_single(
                &super::xor_limbs(&a[2 * j], &a[2 * j + 1]),
                &super::xor_limbs(&b[2 * j], &b[2 * j + 1]),
            ));
            c0 = add_single(c0, mul_unreduced_single(&w[j], &v0));
            c1 = add_single(c1, mul_unreduced_single(&w[j], &v1));
            c2 = add_single(c2, mul_unreduced_single(&w[j], &v2));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c1), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn weighted_zerocheck_t0_tinf(
        w: &[BinExt],
        a: &[BinExt],
        b: &[BinExt],
        c: &[BinExt],
    ) -> [BinExt; 2] {
        let pairs = w.len();
        let (mut c0_4, mut c2_4) = unsafe { (zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let w4 = unsafe { load4_contiguous(w.as_ptr().add(j)) };
            let wp = unsafe { precomp_ext4(w4) };
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let (ce, _) = unsafe { load4_pairs(c.as_ptr().add(2 * j)) };
            let v0 = unsafe { xor_ext4(reduce4(mul4(ae, be)), ce) };
            let v2 = reduce4(unsafe { mul4(xor_ext4(ae, ao), xor_ext4(be, bo)) });
            c0_4 = unsafe { add4(c0_4, mul4_precomp(v0, &wp)) };
            c2_4 = unsafe { add4(c2_4, mul4_precomp(v2, &wp)) };
            j += 4;
        }
        let (mut c0, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c2_4));
        while j < pairs {
            let v0 = super::xor_limbs(&reduce5_single(mul_unreduced_single(&a[2 * j], &b[2 * j])), &c[2 * j]);
            let v2 = reduce5_single(mul_unreduced_single(
                &super::xor_limbs(&a[2 * j], &a[2 * j + 1]),
                &super::xor_limbs(&b[2 * j], &b[2 * j + 1]),
            ));
            c0 = add_single(c0, mul_unreduced_single(&w[j], &v0));
            c2 = add_single(c2, mul_unreduced_single(&w[j], &v2));
            j += 1;
        }
        [reduce5_single(c0), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn weighted_diff_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> BinExt {
        let pairs = w.len();
        let mut c2_4 = unsafe { zero4() };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let w4 = unsafe { load4_contiguous(w.as_ptr().add(j)) };
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let v2 = reduce4(unsafe { mul4(xor_ext4(ae, ao), xor_ext4(be, bo)) });
            c2_4 = unsafe { add4(c2_4, mul4(v2, w4)) };
            j += 4;
        }
        let mut c2 = hxor_acc4(c2_4);
        while j < pairs {
            let v2 = reduce5_single(mul_unreduced_single(
                &super::xor_limbs(&a[2 * j], &a[2 * j + 1]),
                &super::xor_limbs(&b[2 * j], &b[2 * j + 1]),
            ));
            c2 = add_single(c2, mul_unreduced_single(&w[j], &v2));
            j += 1;
        }
        reduce5_single(c2)
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn mul_gf64_add(s: BinExt, src: &[GF2_64], dst: &mut [BinExt]) {
        let n = dst.len();
        let s4 = unsafe { broadcast_ext4(&s) };
        let mut i = 0usize;
        while i + 4 <= n {
            let vg = unsafe { load_gf64_dup4(src.as_ptr().add(i)) };
            let cur = unsafe { load4_contiguous(dst.as_ptr().add(i)) };
            let prod = reduce4(unsafe { mul_gf64_4(s4, vg) });
            let out = unsafe { xor_ext4(cur, prod) };
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            let prod = reduce5_single(mul_gf64_unreduced_single(&s, src[i].0));
            dst[i] = super::xor_limbs(&dst[i], &prod);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        let n = dst.len();
        let rp = unsafe { precomp_scalar4(&r) };
        let mut j = 0usize;
        while j + 4 <= n {
            let (even, odd) = unsafe { load4_pairs(src.as_ptr().add(2 * j)) };
            let diff = unsafe { xor_ext4(even, odd) };
            let prod = reduce4(unsafe { mul4_precomp(diff, &rp) });
            let out = unsafe { xor_ext4(even, prod) };
            unsafe { store4_contiguous(dst.as_mut_ptr().add(j), out) };
            j += 4;
        }
        while j < n {
            let diff = super::xor_limbs(&src[2 * j], &src[2 * j + 1]);
            dst[j] = super::xor_limbs(&src[2 * j], &reduce5_single(mul_unreduced_single(&r, &diff)));
            j += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        let n = dst.len();
        let r4 = unsafe { broadcast_ext4(&r) };
        let idx_e = _mm512_set_epi64(6, 6, 4, 4, 2, 2, 0, 0);
        let idx_o = _mm512_set_epi64(7, 7, 5, 5, 3, 3, 1, 1);
        let mut j = 0usize;
        while j + 4 <= n {
            // SAFETY: `2 * j + 8 <= src.len()`.
            let raw = unsafe { _mm512_loadu_si512(src.as_ptr().add(2 * j).cast()) };
            let even = _mm512_permutexvar_epi64(idx_e, raw);
            let odd = _mm512_permutexvar_epi64(idx_o, raw);
            let diff = _mm512_xor_si512(even, odd);
            let mut out = reduce4(unsafe { mul_gf64_4(r4, diff) });
            out.0 = _mm512_mask_xor_epi64(out.0, 0x55, out.0, even);
            unsafe { store4_contiguous(dst.as_mut_ptr().add(j), out) };
            j += 4;
        }
        while j < n {
            let mut v = unsafe { mul_gf64(&r, GF2_64(src[2 * j].0 ^ src[2 * j + 1].0)) };
            v.0[0].0 ^= src[2 * j].0;
            dst[j] = v;
            j += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_pair(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        let n = dst.len();
        let rp = unsafe { precomp_scalar4(&r) };
        let mut i = 0usize;
        while i + 4 <= n {
            let v0 = unsafe { load4_contiguous(src0.as_ptr().add(i)) };
            let v1 = unsafe { load4_contiguous(src1.as_ptr().add(i)) };
            let diff = unsafe { xor_ext4(v0, v1) };
            let prod = reduce4(unsafe { mul4_precomp(diff, &rp) });
            let out = unsafe { xor_ext4(v0, prod) };
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            let diff = super::xor_limbs(&src0[i], &src1[i]);
            dst[i] = super::xor_limbs(&src0[i], &reduce5_single(mul_unreduced_single(&r, &diff)));
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        let n = dst.len();
        let r4 = unsafe { broadcast_ext4(&r) };
        let mut i = 0usize;
        while i + 4 <= n {
            let v0 = unsafe { load_gf64_dup4(src0.as_ptr().add(i)) };
            let v1 = unsafe { load_gf64_dup4(src1.as_ptr().add(i)) };
            let diff = _mm512_xor_si512(v0, v1);
            let mut out = reduce4(unsafe { mul_gf64_4(r4, diff) });
            out.0 = _mm512_mask_xor_epi64(out.0, 0x55, out.0, v0);
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            let mut v = unsafe { mul_gf64(&r, GF2_64(src0[i].0 ^ src1[i].0)) };
            v.0[0].0 ^= src0[i].0;
            dst[i] = v;
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn scale(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let sp = unsafe { precomp_scalar4(&s) };
        let mut i = 0usize;
        while i + 4 <= n {
            let vx = unsafe { load4_contiguous(src.as_ptr().add(i)) };
            let out = reduce4(unsafe { mul4_precomp(vx, &sp) });
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            dst[i] = reduce5_single(mul_unreduced_single(&s, &src[i]));
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn mul_add(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let sp = unsafe { precomp_scalar4(&s) };
        let mut i = 0usize;
        while i + 4 <= n {
            let vx = unsafe { load4_contiguous(src.as_ptr().add(i)) };
            let vd = unsafe { load4_contiguous(dst.as_ptr().add(i)) };
            let prod = reduce4(unsafe { mul4_precomp(vx, &sp) });
            let out = unsafe { xor_ext4(vd, prod) };
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            let prod = reduce5_single(mul_unreduced_single(&s, &src[i]));
            dst[i] = super::xor_limbs(&dst[i], &prod);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn dot2_shared_lhs(a: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
        let n = a.len();
        let (mut c0_4, mut c1_4) = unsafe { (zero4(), zero4()) };
        let mut i = 0usize;
        while i + 4 <= n {
            let ap = unsafe { precomp_ext4(load4_contiguous(a.as_ptr().add(i))) };
            let vb0 = unsafe { load4_contiguous(b0.as_ptr().add(i)) };
            let vb1 = unsafe { load4_contiguous(b1.as_ptr().add(i)) };
            c0_4 = unsafe { add4(c0_4, mul4_precomp(vb0, &ap)) };
            c1_4 = unsafe { add4(c1_4, mul4_precomp(vb1, &ap)) };
            i += 4;
        }
        let (mut c0, mut c1) = (hxor_acc4(c0_4), hxor_acc4(c1_4));
        while i < n {
            c0 = add_single(c0, mul_unreduced_single(&a[i], &b0[i]));
            c1 = add_single(c1, mul_unreduced_single(&a[i], &b1[i]));
            i += 1;
        }
        [reduce5_single(c0), reduce5_single(c1)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn dot3_shared_lhs(
        a: &[BinExt],
        b0: &[BinExt],
        b1: &[BinExt],
        b2: &[BinExt],
    ) -> [BinExt; 3] {
        let n = a.len();
        let (mut c0_4, mut c1_4, mut c2_4) = unsafe { (zero4(), zero4(), zero4()) };
        let mut i = 0usize;
        while i + 4 <= n {
            let ap = unsafe { precomp_ext4(load4_contiguous(a.as_ptr().add(i))) };
            let vb0 = unsafe { load4_contiguous(b0.as_ptr().add(i)) };
            let vb1 = unsafe { load4_contiguous(b1.as_ptr().add(i)) };
            let vb2 = unsafe { load4_contiguous(b2.as_ptr().add(i)) };
            c0_4 = unsafe { add4(c0_4, mul4_precomp(vb0, &ap)) };
            c1_4 = unsafe { add4(c1_4, mul4_precomp(vb1, &ap)) };
            c2_4 = unsafe { add4(c2_4, mul4_precomp(vb2, &ap)) };
            i += 4;
        }
        let (mut c0, mut c1, mut c2) = (hxor_acc4(c0_4), hxor_acc4(c1_4), hxor_acc4(c2_4));
        while i < n {
            c0 = add_single(c0, mul_unreduced_single(&a[i], &b0[i]));
            c1 = add_single(c1, mul_unreduced_single(&a[i], &b1[i]));
            c2 = add_single(c2, mul_unreduced_single(&a[i], &b2[i]));
            i += 1;
        }
        [reduce5_single(c0), reduce5_single(c1), reduce5_single(c2)]
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn coset_fold_ext(
        src: &[BinExt],
        r: BinExt,
        lut: &[[GF2_64; 256]; 4],
        j_start: usize,
        dst: &mut [BinExt],
    ) {
        let n = dst.len();
        let r4 = unsafe { broadcast_ext4(&r) };
        let r32 = _mm512_shuffle_epi32::<0x4E>(r4.1);
        let rx_24_34 = _mm512_xor_si512(r4.1, r4.2);
        let mut k = 0usize;
        while k + 4 <= n {
            let j0 = j_start + k;
            let tw = |j: usize| -> i64 {
                let jb = (j as u32).to_le_bytes();
                (lut[0][jb[0] as usize].0
                    ^ lut[1][jb[1] as usize].0
                    ^ lut[2][jb[2] as usize].0
                    ^ lut[3][jb[3] as usize].0) as i64
            };
            let tw4 = _mm512_set_epi64(0, tw(j0 + 3), 0, tw(j0 + 2), 0, tw(j0 + 1), 0, tw(j0));
            let f01 = _mm512_xor_si512(r4.0, tw4);
            let fp = ScalarPre4 {
                b01: f01,
                b23: r4.1,
                b44: r4.2,
                bx_01_23: _mm512_xor_si512(_mm512_unpacklo_epi64(f01, r4.1), _mm512_unpackhi_epi64(f01, r4.1)),
                bx_02_13: _mm512_xor_si512(f01, r4.1),
                bx_03_12: _mm512_xor_si512(f01, r32),
                bx_04_14: _mm512_xor_si512(f01, r4.2),
                bx_24_34: rx_24_34,
            };
            let (even, odd) = unsafe { load4_pairs(src.as_ptr().add(2 * k)) };
            let diff = unsafe { xor_ext4(even, odd) };
            let prod = reduce4(unsafe { mul4_precomp(diff, &fp) });
            let out = unsafe { xor_ext4(even, prod) };
            unsafe { store4_contiguous(dst.as_mut_ptr().add(k), out) };
            k += 4;
        }
        while k < n {
            let jb = ((j_start + k) as u32).to_le_bytes();
            let tw = lut[0][jb[0] as usize].0
                ^ lut[1][jb[1] as usize].0
                ^ lut[2][jb[2] as usize].0
                ^ lut[3][jb[3] as usize].0;
            let mut factor = r;
            factor.0[0].0 ^= tw;
            let diff = super::xor_limbs(&src[2 * k], &src[2 * k + 1]);
            dst[k] = super::xor_limbs(&src[2 * k], &reduce5_single(mul_unreduced_single(&factor, &diff)));
            k += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn lerp_gf64_ext(
        s_a: BinExt,
        a: &[GF2_64],
        s_b: BinExt,
        b: &[BinExt],
        dst: &mut [BinExt],
    ) {
        let n = dst.len();
        let sa4 = unsafe { broadcast_ext4(&s_a) };
        let sb_pre = unsafe { precomp_scalar4(&s_b) };
        let mut i = 0usize;
        while i + 4 <= n {
            let va = unsafe { load_gf64_dup4(a.as_ptr().add(i)) };
            let vb = unsafe { load4_contiguous(b.as_ptr().add(i)) };
            let acc = unsafe { add4(mul_gf64_4(sa4, va), mul4_precomp(vb, &sb_pre)) };
            let out = reduce4(acc);
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            let acc = add_single(mul_gf64_unreduced_single(&s_a, a[i].0), mul_unreduced_single(&s_b, &b[i]));
            dst[i] = reduce5_single(acc);
            i += 1;
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn mul_slice(a: &[BinExt], b: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let mut i = 0usize;
        while i + 4 <= n {
            let va = unsafe { load4_contiguous(a.as_ptr().add(i)) };
            let vb = unsafe { load4_contiguous(b.as_ptr().add(i)) };
            let out = reduce4(unsafe { mul4(va, vb) });
            unsafe { store4_contiguous(dst.as_mut_ptr().add(i), out) };
            i += 4;
        }
        while i < n {
            dst[i] = reduce5_single(mul_unreduced_single(&a[i], &b[i]));
            i += 1;
        }
    }

    /// Four elements times `X` of `GF(2^64)`, limb by limb.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn mul_x4(a: Ext4) -> Ext4 {
        #[inline]
        #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
        fn mx(v: __m512i) -> __m512i {
            let carry = _mm512_and_si512(_mm512_srai_epi64::<63>(v), _mm512_set1_epi64(crate::gf64::MOD_POLY_LOW as i64));
            _mm512_xor_si512(_mm512_slli_epi64::<1>(v), carry)
        }
        Ext4(mx(a.0), mx(a.1), mx(a.2))
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn product3(a: &[BinExt], b: &[BinExt], c: &[BinExt]) -> [BinExt; 3] {
        let pairs = a.len() / 2;
        let (mut c0, mut c2, mut c3) = unsafe { (zero4(), zero4(), zero4()) };
        let mut j = 0usize;
        while j + 4 <= pairs {
            let (ae, ao) = unsafe { load4_pairs(a.as_ptr().add(2 * j)) };
            let (be, bo) = unsafe { load4_pairs(b.as_ptr().add(2 * j)) };
            let (ce, co) = unsafe { load4_pairs(c.as_ptr().add(2 * j)) };
            let (xa, xb, xc) = unsafe { (mul_x4(xor_ext4(ae, ao)), mul_x4(xor_ext4(be, bo)), mul_x4(xor_ext4(ce, co))) };
            c0 = unsafe { add4(c0, mul4(reduce4(mul4(ae, be)), ce)) };
            c2 = unsafe { add4(c2, mul4(reduce4(mul4(xor_ext4(ae, xa), xor_ext4(be, xb))), xor_ext4(ce, xc))) };
            c3 = unsafe { add4(c3, mul4(reduce4(mul4(xor_ext4(ao, xa), xor_ext4(bo, xb))), xor_ext4(co, xc))) };
            j += 4;
        }
        let (mut t0, mut t2, mut t3) = (hxor_acc4(c0), hxor_acc4(c2), hxor_acc4(c3));
        while j < pairs {
            let r = 2 * j..2 * j + 2;
            let t = unsafe { super::product3_pair_with::<super::x86_simd::PclmulAvx2>(&a[r.clone()], &b[r.clone()], &c[r]) };
            t0 = add_single(t0, t[0]);
            t2 = add_single(t2, t[1]);
            t3 = add_single(t3, t[2]);
            j += 1;
        }
        [reduce5_single(t0), reduce5_single(t2), reduce5_single(t3)]
    }

    /// One element as `(limbs 0 and 1, limbs 2 and 3, limb 4)`.
    type Limbs3 = [__m128i; 3];

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn load_limbs3(e: &BinExt) -> Limbs3 {
        let p = e.0.as_ptr().cast::<u64>();
        // SAFETY: `e` has 5 contiguous `u64` limbs.
        unsafe { [_mm_loadu_si128(p.cast()), _mm_loadu_si128(p.add(2).cast()), _mm_loadl_epi64(p.add(4).cast())] }
    }

    /// One element in all four slots.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn broadcast_limbs3(e: Limbs3) -> Ext4 {
        Ext4(_mm512_broadcast_i32x4(e[0]), _mm512_broadcast_i32x4(e[1]), _mm512_broadcastq_epi64(e[2]))
    }

    /// Of the eight elements `(a, b)`, those at the even places and those at the odd places.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn split_pairs(a: Ext4, b: Ext4) -> (Ext4, Ext4) {
        (
            Ext4(
                _mm512_shuffle_i64x2::<0x88>(a.0, b.0),
                _mm512_shuffle_i64x2::<0x88>(a.1, b.1),
                _mm512_shuffle_i64x2::<0x88>(a.2, b.2),
            ),
            Ext4(
                _mm512_shuffle_i64x2::<0xDD>(a.0, b.0),
                _mm512_shuffle_i64x2::<0xDD>(a.1, b.1),
                _mm512_shuffle_i64x2::<0xDD>(a.2, b.2),
            ),
        )
    }

    /// The tables of a [`FiberFold`] in register form (`lo` four entries to a group, zero-padded),
    /// its factors at fiber `first`, and scratch for one fiber of `2^(k-1)` symbols.
    struct FiberFold4 {
        lo: Vec<Vec<Ext4>>,
        run: Vec<Vec<Limbs3>>,
        at: Vec<Limbs3>,
        g: Vec<Ext4>,
        s: Vec<Ext4>,
    }

    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    fn fiber_fold4(plan: &FiberFold, first: usize) -> FiberFold4 {
        let zero = Ext4(_mm512_setzero_si512(), _mm512_setzero_si512(), _mm512_setzero_si512());
        let mut lo = Vec::with_capacity(plan.k);
        for table in &plan.lo {
            let mut groups = Vec::with_capacity(table.len().div_ceil(4));
            for c in table.chunks(4) {
                let mut four = [BinExt::ZERO; 4];
                four[..c.len()].copy_from_slice(c);
                // SAFETY: `four` is four contiguous elements.
                groups.push(unsafe { load4_contiguous(four.as_ptr()) });
            }
            lo.push(groups);
        }
        let mut run = Vec::with_capacity(plan.k);
        for table in &plan.run {
            let mut steps = Vec::with_capacity(table.len());
            for e in table {
                steps.push(load_limbs3(e));
            }
            run.push(steps);
        }
        let mut at = Vec::with_capacity(plan.k);
        for t in 0..plan.k {
            at.push(load_limbs3(&plan.at_fiber(t, first)));
        }
        FiberFold4 { lo, run, at, g: vec![zero; plan.k], s: vec![zero; (1usize << (plan.k - 1)).div_ceil(4)] }
    }

    /// Folds `1..k` of the fiber whose symbols after fold 0 are in `f.s` (four to a group, `k >= 3`),
    /// its value written to `out`, and the factors moved from fiber `o` to fiber `o + 1`.
    #[inline]
    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    unsafe fn finish_fiber4(plan: &FiberFold, f: &mut FiberFold4, o: usize, out: *mut BinExt) {
        for t in 1..plan.k {
            let pairs = 1usize << (plan.k - 1 - t);
            for i in 0..pairs.div_ceil(4) {
                // Fewer than eight symbols are in the first group alone.
                let (a, b) = if pairs >= 4 { (f.s[2 * i], f.s[2 * i + 1]) } else { (f.s[0], f.s[0]) };
                let (even, odd) = split_pairs(a, b);
                let r = reduce4(unsafe { mul4(xor_ext4(even, odd), xor_ext4(f.g[t], f.lo[t][i])) });
                f.s[i] = unsafe { xor_ext4(even, r) };
            }
        }
        let p = out.cast::<u64>();
        // SAFETY: the caller's `out` is one writable element, 5 `u64` limbs.
        unsafe {
            _mm_storeu_si128(p.cast(), _mm512_castsi512_si128(f.s[0].0));
            _mm_storeu_si128(p.add(2).cast(), _mm512_castsi512_si128(f.s[0].1));
            _mm_storel_epi64(p.add(4).cast(), _mm512_castsi512_si128(f.s[0].2));
        }
        if let Some(r) = plan.step(o) {
            for t in 0..plan.k {
                for c in 0..3 {
                    f.at[t][c] = _mm_xor_si128(f.at[t][c], f.run[t][r][c]);
                }
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_fibers_gf64(plan: &FiberFold, first: usize, code: &[GF2_64], dst: &mut [BinExt]) {
        let k = plan.k;
        if k < 3 {
            // A fiber of fewer than four pairs does not fill a group.
            return unsafe { super::pclmul_avx2::fold_fibers_gf64(plan, first, code, dst) };
        }
        assert_eq!(code.len(), dst.len() << k);
        let mut f = fiber_fold4(plan, first);
        for i in 0..dst.len() {
            for t in 0..k {
                f.g[t] = broadcast_limbs3(f.at[t]);
            }
            for grp in 0..1usize << (k - 3) {
                // SAFETY: symbols `8 grp .. 8 grp + 8` of fiber `i`, inside `code`.
                let v = unsafe { _mm512_loadu_si512(code.as_ptr().add((i << k) + 8 * grp).cast()) };
                // Each 128-bit slot holds a pair `(lo, hi)`: its difference in both halves.
                let d = _mm512_xor_si512(v, _mm512_shuffle_epi32::<0x4E>(v));
                let r = reduce4(unsafe { mul_gf64_4(xor_ext4(f.g[0], f.lo[0][grp]), d) });
                f.s[grp] = Ext4(_mm512_xor_si512(r.0, _mm512_maskz_mov_epi64(0x55, v)), r.1, r.2);
            }
            // SAFETY: `i < dst.len()`.
            unsafe { finish_fiber4(plan, &mut f, first + i, dst.as_mut_ptr().add(i)) };
        }
    }

    #[target_feature(enable = "avx512f,avx512vl,avx512bw,vpclmulqdq")]
    pub(super) unsafe fn fold_fibers(plan: &FiberFold, first: usize, code: &[BinExt], dst: &mut [BinExt]) {
        let k = plan.k;
        if k < 3 {
            // A fiber of fewer than four pairs does not fill a group.
            return unsafe { super::pclmul_avx2::fold_fibers(plan, first, code, dst) };
        }
        assert_eq!(code.len(), dst.len() << k);
        let mut f = fiber_fold4(plan, first);
        for i in 0..dst.len() {
            for t in 0..k {
                f.g[t] = broadcast_limbs3(f.at[t]);
            }
            for grp in 0..1usize << (k - 3) {
                // SAFETY: symbols `8 grp .. 8 grp + 8` of fiber `i`, inside `code`.
                let (even, odd) = unsafe { load4_pairs(code.as_ptr().add((i << k) + 8 * grp)) };
                let r = reduce4(unsafe { mul4(xor_ext4(even, odd), xor_ext4(f.g[0], f.lo[0][grp])) });
                f.s[grp] = unsafe { xor_ext4(even, r) };
            }
            // SAFETY: `i < dst.len()`.
            unsafe { finish_fiber4(plan, &mut f, first + i, dst.as_mut_ptr().add(i)) };
        }
    }
}

#[cfg(target_arch = "aarch64")]
mod arm_simd {
    use core::arch::aarch64::*;

    use super::{Backend, BinExt, GF2_64};

    #[inline(always)]
    unsafe fn u128_to_v(x: u128) -> uint64x2_t {
        // SAFETY: little-endian `u128` has identical bit layout to `uint64x2_t` (`(lo, hi)`).
        unsafe { core::mem::transmute(x) }
    }

    /// Vectorized `GF(2^64)` reduction of two 128-bit coefficients in ARM64 SIMD registers (zero GP moves).
    #[inline]
    #[target_feature(enable = "neon,aes")]
    pub(super) unsafe fn reduce_pair_arm(a: uint64x2_t, b: uint64x2_t) -> uint64x2_t {
        let l = vuzp1q_u64(a, b);
        let h = vuzp2q_u64(a, b);
        let g = veorq_u64(
            veorq_u64(h, vshrq_n_u64::<63>(h)),
            veorq_u64(vshrq_n_u64::<61>(h), vshrq_n_u64::<60>(h)),
        );
        let lg = veorq_u64(l, g);
        let g13 = veorq_u64(vshlq_n_u64::<1>(g), vshlq_n_u64::<3>(g));
        veorq_u64(veorq_u64(lg, g13), vshlq_n_u64::<4>(g))
    }

    #[inline]
    #[target_feature(enable = "neon,aes")]
    unsafe fn mul_unreduced_arm(a: &BinExt, b: &BinExt) -> [uint64x2_t; 5] {
        let (a0, a1, a2, a3, a4) = (a.0[0].0, a.0[1].0, a.0[2].0, a.0[3].0, a.0[4].0);
        let (b0, b1, b2, b3, b4) = (b.0[0].0, b.0[1].0, b.0[2].0, b.0[3].0, b.0[4].0);

        let d0 = unsafe { u128_to_v(vmull_p64(a0, b0)) };
        let d1 = unsafe { u128_to_v(vmull_p64(a1, b1)) };
        let d2 = unsafe { u128_to_v(vmull_p64(a2, b2)) };
        let d3 = unsafe { u128_to_v(vmull_p64(a3, b3)) };
        let d4 = unsafe { u128_to_v(vmull_p64(a4, b4)) };

        let p01 = unsafe { u128_to_v(vmull_p64(a0 ^ a1, b0 ^ b1)) };
        let p02 = unsafe { u128_to_v(vmull_p64(a0 ^ a2, b0 ^ b2)) };
        let p03 = unsafe { u128_to_v(vmull_p64(a0 ^ a3, b0 ^ b3)) };
        let p04 = unsafe { u128_to_v(vmull_p64(a0 ^ a4, b0 ^ b4)) };
        let p12 = unsafe { u128_to_v(vmull_p64(a1 ^ a2, b1 ^ b2)) };
        let p13 = unsafe { u128_to_v(vmull_p64(a1 ^ a3, b1 ^ b3)) };
        let p14 = unsafe { u128_to_v(vmull_p64(a1 ^ a4, b1 ^ b4)) };
        let p23 = unsafe { u128_to_v(vmull_p64(a2 ^ a3, b2 ^ b3)) };
        let p24 = unsafe { u128_to_v(vmull_p64(a2 ^ a4, b2 ^ b4)) };
        let p34 = unsafe { u128_to_v(vmull_p64(a3 ^ a4, b3 ^ b4)) };

        let d01 = veorq_u64(d0, d1);
        let d23 = veorq_u64(d2, d3);
        let d0123 = veorq_u64(d01, d23);
        let p14_23 = veorq_u64(p14, p23);
        [
            veorq_u64(p14_23, d0123),
            veorq_u64(veorq_u64(p01, p24), veorq_u64(d0123, d4)),
            veorq_u64(veorq_u64(p02, p34), veorq_u64(p14_23, veorq_u64(d0, d4))),
            veorq_u64(veorq_u64(p03, p12), veorq_u64(p24, d01)),
            veorq_u64(veorq_u64(p04, p13), veorq_u64(p34, veorq_u64(d01, d2))),
        ]
    }

    #[inline(always)]
    unsafe fn reduce5_arm(x: [uint64x2_t; 5]) -> BinExt {
        let r01 = unsafe { reduce_pair_arm(x[0], x[1]) };
        let r23 = unsafe { reduce_pair_arm(x[2], x[3]) };
        let r4 = unsafe { reduce_pair_arm(x[4], x[4]) };
        let mut out = [0u64; 6];
        // SAFETY: three 16-byte stores into a 6-element stack array.
        unsafe {
            vst1q_u64(out.as_mut_ptr(), r01);
            vst1q_u64(out.as_mut_ptr().add(2), r23);
            vst1q_u64(out.as_mut_ptr().add(4), r4);
        }
        BinExt([GF2_64(out[0]), GF2_64(out[1]), GF2_64(out[2]), GF2_64(out[3]), GF2_64(out[4])])
    }

    /// Pipelined `PMULL` (`vmull_p64`) with in-register 128-bit vector accumulators and shift reductions.
    pub(super) struct Pmull;

    impl Backend for Pmull {
        type E = BinExt;
        type Acc = [uint64x2_t; 5];
        #[inline(always)]
        unsafe fn zero() -> Self::Acc {
            // SAFETY: every `Pmull` entry point has enabled NEON and PMULL.
            [unsafe { vdupq_n_u64(0) }; 5]
        }
        #[inline(always)]
        unsafe fn add(x: Self::Acc, y: Self::Acc) -> Self::Acc {
            // SAFETY: every `Pmull` entry point has enabled NEON and PMULL.
            unsafe {
                [
                    veorq_u64(x[0], y[0]),
                    veorq_u64(x[1], y[1]),
                    veorq_u64(x[2], y[2]),
                    veorq_u64(x[3], y[3]),
                    veorq_u64(x[4], y[4]),
                ]
            }
        }
        #[inline(always)]
        unsafe fn mul(a: &BinExt, b: &BinExt) -> Self::Acc {
            unsafe { mul_unreduced_arm(a, b) }
        }
        #[inline(always)]
        unsafe fn mul_gf64(a: &BinExt, s: u64) -> Self::Acc {
            [
                unsafe { u128_to_v(vmull_p64(a.0[0].0, s)) },
                unsafe { u128_to_v(vmull_p64(a.0[1].0, s)) },
                unsafe { u128_to_v(vmull_p64(a.0[2].0, s)) },
                unsafe { u128_to_v(vmull_p64(a.0[3].0, s)) },
                unsafe { u128_to_v(vmull_p64(a.0[4].0, s)) },
            ]
        }
        #[inline(always)]
        unsafe fn square(a: &BinExt) -> Self::Acc {
            let s0 = unsafe { u128_to_v(vmull_p64(a.0[0].0, a.0[0].0)) };
            let s1 = unsafe { u128_to_v(vmull_p64(a.0[1].0, a.0[1].0)) };
            let s2 = unsafe { u128_to_v(vmull_p64(a.0[2].0, a.0[2].0)) };
            let s3 = unsafe { u128_to_v(vmull_p64(a.0[3].0, a.0[3].0)) };
            let s4 = unsafe { u128_to_v(vmull_p64(a.0[4].0, a.0[4].0)) };
            // SAFETY: every `Pmull` entry point has enabled NEON and PMULL.
            unsafe { [veorq_u64(s0, s4), s3, veorq_u64(s1, s4), veorq_u64(s3, s4), s2] }
        }
        #[inline(always)]
        unsafe fn reduce(x: Self::Acc) -> BinExt {
            unsafe { reduce5_arm(x) }
        }
    }
}

/// 2-wide pipelined `aarch64` `PMULL` kernels hiding 3-cycle `pmull` latency across execution pipes.
#[cfg(target_arch = "aarch64")]
mod pmull {
    use super::arm_simd::Pmull;
    use super::*;

    // Single products are inline where `aes` is a target feature (`singles!`); these entries are
    // then for the tests.
    #[allow(dead_code)]
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn mul(a: &BinExt, b: &BinExt) -> BinExt {
        unsafe { mul_with::<Pmull>(a, b) }
    }
    #[allow(dead_code)]
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn mul_gf64(a: &BinExt, s: GF2_64) -> BinExt {
        unsafe { mul_gf64_with::<Pmull>(a, s) }
    }
    #[allow(dead_code)]
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn square(a: &BinExt) -> BinExt {
        unsafe { square_with::<Pmull>(a) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
        let n = a.len();
        let (mut acc0, mut acc1) = unsafe { (Pmull::zero(), Pmull::zero()) };
        let mut i = 0usize;
        while i + 2 <= n {
            let p0 = unsafe { Pmull::mul(&a[i], &b[i]) };
            let p1 = unsafe { Pmull::mul(&a[i + 1], &b[i + 1]) };
            acc0 = unsafe { Pmull::add(acc0, p0) };
            acc1 = unsafe { Pmull::add(acc1, p1) };
            i += 2;
        }
        if i < n {
            acc0 = unsafe { Pmull::add(acc0, Pmull::mul(&a[i], &b[i])) };
        }
        unsafe { Pmull::reduce(Pmull::add(acc0, acc1)) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
        let n = a.len();
        let (mut acc0, mut acc1) = unsafe { (Pmull::zero(), Pmull::zero()) };
        let mut i = 0usize;
        while i + 2 <= n {
            let p0 = unsafe { Pmull::mul_gf64(&a[i], b[i].0) };
            let p1 = unsafe { Pmull::mul_gf64(&a[i + 1], b[i + 1].0) };
            acc0 = unsafe { Pmull::add(acc0, p0) };
            acc1 = unsafe { Pmull::add(acc1, p1) };
            i += 2;
        }
        if i < n {
            acc0 = unsafe { Pmull::add(acc0, Pmull::mul_gf64(&a[i], b[i].0)) };
        }
        unsafe { Pmull::reduce(Pmull::add(acc0, acc1)) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn pair_products(a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        unsafe { pair_products_with::<Pmull>(a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold(src: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        let n = dst.len();
        let mut j = 0usize;
        while j + 2 <= n {
            let d0 = xor_limbs(&src[2 * j], &src[2 * j + 1]);
            let d1 = xor_limbs(&src[2 * j + 2], &src[2 * j + 3]);
            let p0 = unsafe { Pmull::mul(&r, &d0) };
            let p1 = unsafe { Pmull::mul(&r, &d1) };
            dst[j] = xor_limbs(&src[2 * j], &unsafe { Pmull::reduce(p0) });
            dst[j + 1] = xor_limbs(&src[2 * j + 2], &unsafe { Pmull::reduce(p1) });
            j += 2;
        }
        if j < n {
            let d0 = xor_limbs(&src[2 * j], &src[2 * j + 1]);
            dst[j] = xor_limbs(&src[2 * j], &unsafe { Pmull::reduce(Pmull::mul(&r, &d0)) });
        }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn scale(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let mut i = 0usize;
        while i + 2 <= n {
            let p0 = unsafe { Pmull::mul(&s, &src[i]) };
            let p1 = unsafe { Pmull::mul(&s, &src[i + 1]) };
            dst[i] = unsafe { Pmull::reduce(p0) };
            dst[i + 1] = unsafe { Pmull::reduce(p1) };
            i += 2;
        }
        if i < n {
            dst[i] = unsafe { Pmull::reduce(Pmull::mul(&s, &src[i])) };
        }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn mul_add(s: BinExt, src: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let mut i = 0usize;
        while i + 2 <= n {
            let p0 = unsafe { Pmull::mul(&s, &src[i]) };
            let p1 = unsafe { Pmull::mul(&s, &src[i + 1]) };
            dst[i] = xor_limbs(&dst[i], &unsafe { Pmull::reduce(p0) });
            dst[i + 1] = xor_limbs(&dst[i + 1], &unsafe { Pmull::reduce(p1) });
            i += 2;
        }
        if i < n {
            dst[i] = xor_limbs(&dst[i], &unsafe { Pmull::reduce(Pmull::mul(&s, &src[i])) });
        }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn pair_products_c02(a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        unsafe { pair_products_c02_with::<Pmull>(a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn pair_products_c02_gf64(a: &[BinExt], b: &[GF2_64]) -> [BinExt; 2] {
        unsafe { pair_products_c02_gf64_with::<Pmull>(a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn pair_dot_diff(a0: &[BinExt], a1: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
        unsafe { pair_dot_diff_with::<Pmull>(a0, a1, b0, b1) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn pair_dot_diff_gf64(a0: &[BinExt], a1: &[BinExt], b0: &[GF2_64], b1: &[GF2_64]) -> [BinExt; 2] {
        unsafe { pair_dot_diff_gf64_with::<Pmull>(a0, a1, b0, b1) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn weighted_pair_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 2] {
        unsafe { weighted_pair_products_with::<Pmull>(w, a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn weighted_pair_products_01inf(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> [BinExt; 3] {
        unsafe { weighted_pair_products_01inf_with::<Pmull>(w, a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn weighted_zerocheck_t0_tinf(
        w: &[BinExt],
        a: &[BinExt],
        b: &[BinExt],
        c: &[BinExt],
    ) -> [BinExt; 2] {
        unsafe { weighted_zerocheck_t0_tinf_with::<Pmull>(w, a, b, c) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn weighted_diff_products(w: &[BinExt], a: &[BinExt], b: &[BinExt]) -> BinExt {
        unsafe { weighted_diff_products_with::<Pmull>(w, a, b) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn mul_gf64_add(s: BinExt, src: &[GF2_64], dst: &mut [BinExt]) {
        unsafe { mul_gf64_add_with::<Pmull>(s, src, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold_gf64(src: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        unsafe { fold_gf64_with::<Pmull>(src, r, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold_pair(src0: &[BinExt], src1: &[BinExt], r: BinExt, dst: &mut [BinExt]) {
        unsafe { fold_pair_with::<Pmull>(src0, src1, r, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold_pair_gf64(src0: &[GF2_64], src1: &[GF2_64], r: BinExt, dst: &mut [BinExt]) {
        unsafe { fold_pair_gf64_with::<Pmull>(src0, src1, r, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn dot2_shared_lhs(a: &[BinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
        unsafe { dot2_shared_lhs_with::<Pmull>(a, b0, b1) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn dot3_shared_lhs(a: &[BinExt], b0: &[BinExt], b1: &[BinExt], b2: &[BinExt]) -> [BinExt; 3] {
        unsafe { dot3_shared_lhs_with::<Pmull>(a, b0, b1, b2) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn coset_fold_ext(
        src: &[BinExt],
        r: BinExt,
        lut: &[[GF2_64; 256]; 4],
        j_start: usize,
        dst: &mut [BinExt],
    ) {
        unsafe { coset_fold_ext_with::<Pmull>(src, r, lut, j_start, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn lerp_gf64_ext(
        s_a: BinExt,
        a: &[GF2_64],
        s_b: BinExt,
        b: &[BinExt],
        dst: &mut [BinExt],
    ) {
        unsafe { lerp_gf64_ext_with::<Pmull>(s_a, a, s_b, b, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn mul_slice(a: &[BinExt], b: &[BinExt], dst: &mut [BinExt]) {
        let n = dst.len();
        let mut i = 0usize;
        while i + 2 <= n {
            let p0 = unsafe { Pmull::mul(&a[i], &b[i]) };
            let p1 = unsafe { Pmull::mul(&a[i + 1], &b[i + 1]) };
            dst[i] = unsafe { Pmull::reduce(p0) };
            dst[i + 1] = unsafe { Pmull::reduce(p1) };
            i += 2;
        }
        if i < n {
            dst[i] = unsafe { Pmull::reduce(Pmull::mul(&a[i], &b[i])) };
        }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn product3(a: &[BinExt], b: &[BinExt], c: &[BinExt]) -> [BinExt; 3] {
        unsafe { product3_with::<Pmull>(a, b, c) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold_fibers_gf64(plan: &FiberFold, first: usize, code: &[GF2_64], dst: &mut [BinExt]) {
        unsafe { fold_fibers_gf64_with::<Pmull>(plan, first, code, dst) }
    }
    #[target_feature(enable = "aes")]
    pub(super) unsafe fn fold_fibers(plan: &FiberFold, first: usize, code: &[BinExt], dst: &mut [BinExt]) {
        unsafe { fold_fibers_with::<Pmull>(plan, first, code, dst) }
    }
}

/// One product on its own (`mul1`, `mul_gf64_1`, `square1` of field `$E`). Where the carryless
/// multiply is a target feature of the build (x86-64 `pclmulqdq`, which `.cargo/config.toml` sets;
/// aarch64 `aes`), it is the 128-bit backend inline at the call site: no read of the CPU's tier
/// and no call, so a loop of `a * b` over a generic field is its 15 (or 6) carryless products and
/// a reduction. A build without the feature chooses at run time, a call a product.
macro_rules! singles {
    ($E:ty, $x86:ty, $arm:ty, $dispatch:ident) => {
        #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
        type Single = $x86;
        #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
        type Single = $arm;

        #[cfg(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes")))]
        #[inline(always)]
        fn mul1(a: &$E, b: &$E) -> $E {
            // SAFETY: the backend's CPU feature is a target feature of this build.
            unsafe { mul_with::<Single>(a, b) }
        }
        #[cfg(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes")))]
        #[inline(always)]
        fn mul_gf64_1(a: &$E, s: GF2_64) -> $E {
            // SAFETY: as `mul1`.
            unsafe { mul_gf64_with::<Single>(a, s) }
        }
        #[cfg(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes")))]
        #[inline(always)]
        fn square1(a: &$E) -> $E {
            // SAFETY: as `mul1`.
            unsafe { square_with::<Single>(a) }
        }

        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes"))))]
        #[inline(always)]
        fn mul1(a: &$E, b: &$E) -> $E {
            $dispatch!(mul(a, b))
        }
        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes"))))]
        #[inline(always)]
        fn mul_gf64_1(a: &$E, s: GF2_64) -> $E {
            $dispatch!(mul_gf64(a, s))
        }
        #[cfg(not(any(all(target_arch = "x86_64", target_feature = "pclmulqdq"), all(target_arch = "aarch64", target_feature = "aes"))))]
        #[inline(always)]
        fn square1(a: &$E) -> $E {
            $dispatch!(square(a))
        }
    };
}

#[cfg(target_arch = "x86_64")]
singles!(BinExt, x86_simd::PclmulSingle, (), dispatch);
#[cfg(target_arch = "aarch64")]
singles!(BinExt, (), arm_simd::Pmull, dispatch);
#[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
singles!(BinExt, (), (), dispatch);

impl BinExt {
    pub const ZERO: Self = Self([GF2_64::ZERO; 5]);
    pub const ONE: Self = Self([
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);
    pub const Y: Self = Self([
        GF2_64::ZERO,
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);

    #[inline(always)]
    pub const fn from_gf64(c: GF2_64) -> Self {
        Self([c, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO])
    }

    #[inline(always)]
    pub const fn from_bit(bit: bool) -> Self {
        if bit { Self::ONE } else { Self::ZERO }
    }

    /// Multiply by a `GF(2^64)` scalar (5 carryless muls).
    #[inline(always)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        mul_gf64_1(&self, s)
    }

    /// `self * c` for a polynomial `c` in `GF(2)[X]` of degree below 8 (a small evaluation node):
    /// shifted copies of each limb, with the at most seven bits above `X^63` folded back by
    /// `X^64 = X^4 + X^3 + X + 1`. No carryless multiply.
    #[inline(always)]
    fn mul_small(self, c: u64) -> Self {
        debug_assert!(c < 1 << 8);
        let (mut lo, mut hi) = ([0u64; 5], [0u64; 5]);
        let mut m = c;
        while m != 0 {
            let k = m.trailing_zeros();
            for l in 0..5 {
                lo[l] ^= self.0[l].0 << k;
                if k != 0 {
                    hi[l] ^= self.0[l].0 >> (64 - k);
                }
            }
            m &= m - 1;
        }
        Self(core::array::from_fn(|l| GF2_64(lo[l] ^ hi[l] ^ (hi[l] << 1) ^ (hi[l] << 3) ^ (hi[l] << 4))))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtSquare, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5);
        square1(&self)
    }

    /// `self^(2^(64 * k))`, the Frobenius automorphism over `GF(2^64)`.
    pub fn frobenius(self, k: usize) -> Self {
        let m = &frobenius_matrices()[k % 5];
        let mut out = [0u128; 5];
        for (i, ci) in self.0.iter().enumerate() {
            for (o, mij) in out.iter_mut().zip(&m[i]) {
                *o ^= clmul_u64(ci.0, mij.0);
            }
        }
        Self(out.map(|v| GF2_64(reduce128(v))))
    }

    fn conjugate_product(self) -> Self {
        let a1 = self.frobenius(1);
        let a12 = a1 * a1.frobenius(1);
        a12 * a12.frobenius(2)
    }

    pub fn norm(self) -> GF2_64 {
        (self * self.conjugate_product()).0[0]
    }

    /// Multiplicative inverse (`0^-1 = 0`) via Itoh–Tsujii over `GF(2^64)`.
    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        let conj = self.conjugate_product();
        let n = (self * conj).0[0];
        conj.mul_gf64(n.inverse())
    }

    /// Extract bit `k` (`0..320`) in the canonical `F_2`-basis `X^b * Y^d` (`k = 64*d + b`).
    #[inline(always)]
    pub const fn bit(self, k: usize) -> u64 {
        (self.0[k / 64].0 >> (k % 64)) & 1
    }

    /// Multiply by `X` in `GF(2^64)` on every limb (`X^64 = X^4 + X^3 + X + 1`), zero clmuls.
    #[inline(always)]
    pub const fn mul_x(self) -> Self {
        #[inline(always)]
        const fn mx(v: u64) -> u64 {
            let mask = ((v as i64) >> 63) as u64;
            (v << 1) ^ (mask & crate::gf64::MOD_POLY_LOW)
        }
        Self([
            GF2_64(mx(self.0[0].0)),
            GF2_64(mx(self.0[1].0)),
            GF2_64(mx(self.0[2].0)),
            GF2_64(mx(self.0[3].0)),
            GF2_64(mx(self.0[4].0)),
        ])
    }

    /// Multiply by `Y` modulo `Y^5 + Y^2 + 1`, zero clmuls.
    #[inline(always)]
    pub const fn mul_y(self) -> Self {
        Self([
            self.0[4],
            self.0[0],
            GF2_64(self.0[1].0 ^ self.0[4].0),
            self.0[2],
            self.0[3],
        ])
    }

    /// Construct the `k`-th `F_2`-basis element (`k = 64*d + b`).
    #[inline(always)]
    pub const fn basis(k: usize) -> Self {
        let mut limbs = [GF2_64::ZERO; 5];
        limbs[k / 64] = GF2_64(1u64 << (k % 64));
        Self(limbs)
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; BIN_EXT_BYTES] {
        let mut out = [0u8; BIN_EXT_BYTES];
        for (chunk, c) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&c.to_bytes());
        }
        out
    }

    #[inline(always)]
    pub fn from_bytes(bytes: &[u8; BIN_EXT_BYTES]) -> Self {
        let mut out = [GF2_64::ZERO; 5];
        for (o, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
            *o = GF2_64::from_bytes(chunk.try_into().unwrap());
        }
        Self(out)
    }
}

fn frobenius_matrices() -> &'static [[[GF2_64; 5]; 5]; 5] {
    static TAB: OnceLock<[[[GF2_64; 5]; 5]; 5]> = OnceLock::new();
    TAB.get_or_init(|| {
        let pow_q = |mut a: BinExt| {
            for _ in 0..64 {
                a = a.square();
            }
            a
        };
        let mut table = [[[GF2_64::ZERO; 5]; 5]; 5];
        let mut yqk = BinExt::Y;
        for row in &mut table {
            let mut power = BinExt::ONE;
            for entry in row.iter_mut() {
                *entry = power.0;
                power *= yqk;
            }
            yqk = pow_q(yqk);
        }
        table
    })
}

impl Add for BinExt {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
            self.0[4] ^ rhs.0[4],
        ])
    }
}

impl Sub for BinExt {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl BitXor for BinExt {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl Neg for BinExt {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self
    }
}

impl Mul for BinExt {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 1);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15);
        mul1(&self, &rhs)
    }
}

impl AddAssign for BinExt {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(rhs.0) {
            *a ^= b;
        }
    }
}

impl SubAssign for BinExt {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl BitXorAssign for BinExt {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl MulAssign for BinExt {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for BinExt {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for BinExt {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl dsig_field::Field for BinExt {
    const ZERO: Self = BinExt::ZERO;
    const ONE: Self = BinExt::ONE;

    #[inline]
    fn inverse(self) -> Self {
        BinExt::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        BinExt::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        BinExt::from_gf64(GF2_64(i))
    }

    #[inline(always)]
    fn mul_node(self, i: u64) -> Self {
        if i < 1 << 8 { self.mul_small(i) } else { self.mul_gf64(GF2_64(i)) }
    }

    /// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])`.
    fn fold_pairs(src: &[Self], r: Self, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(fold(src, r, dst))
    }

    /// `[sum a_{2j} b_{2j}, sum a_{2j+1} b_{2j+1}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one
    /// pass, each sum reduced once ([`dsig_field::Field::pair_products`]).
    fn pair_products(a: &[Self], b: &[Self]) -> [Self; 3] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 3 * (a.len() / 2) as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 45 * (a.len() / 2) as u64);
        dispatch!(pair_products(a, b))
    }

    /// `[sum a_{2j} b_{2j}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one pass (2 muls/pair).
    fn pair_products_c02(a: &[Self], b: &[Self]) -> [Self; 2] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * (a.len() / 2) as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * (a.len() / 2) as u64);
        dispatch!(pair_products_c02(a, b))
    }

    /// `dst[i] = s src[i]`.
    fn scale_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(scale(s, src, dst))
    }

    /// `dst[i] += s src[i]`.
    fn mul_add_into(s: Self, src: &[Self], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(mul_add(s, src, dst))
    }

    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }

    #[inline(always)]
    fn absorb_bytes(&self, sponge: &mut dsig_field::keccak::Sponge) {
        sponge.absorb(&self.to_bytes());
    }
}

impl dsig_field::FromXof for BinExt {
    #[inline]
    fn from_channel<C: dsig_field::WordChannel + ?Sized>(channel: &mut C) -> Self {
        BinExt([(); 5].map(|_| GF2_64(channel.draw_word())))
    }
}

impl ChallengeField for BinExt {
    const WORDS: usize = 5;
    const BITS: usize = 320;
    const BYTES: usize = BIN_EXT_BYTES;
    const Y: Self = BinExt::Y;
    /// `1 + X Y` (Lean `Dsig.Spine.IntMulOrder.generator`, `ofWords 1 2 0 0 0`).
    const GENERATOR: Self = BinExt([GF2_64(1), GF2_64(2), GF2_64(0), GF2_64(0), GF2_64(0)]);
    /// `2^320 - 1` (Lean `Dsig.Spine.IntMulOrder.orderFactors`).
    const ORDER_FACTORS: &'static [(u128, u32)] = &[
        (3, 1),
        (5, 2),
        (11, 1),
        (17, 1),
        (31, 1),
        (41, 1),
        (257, 1),
        (641, 1),
        (61681, 1),
        (65537, 1),
        (414721, 1),
        (3602561, 1),
        (6700417, 1),
        (4278255361, 1),
        (44479210368001, 1),
        (94455684953484563055991838558081, 1),
    ];
    type Bits<T: Copy> = [T; 320];
    type Bytes = [u8; BIN_EXT_BYTES];

    #[inline(always)]
    fn bits_array<T: Copy>(fill: T) -> [T; 320] {
        [fill; 320]
    }

    #[inline(always)]
    fn to_bytes(self) -> [u8; BIN_EXT_BYTES] {
        BinExt::to_bytes(self)
    }

    #[inline(always)]
    fn from_bytes(bytes: &[u8]) -> Self {
        BinExt::from_bytes(bytes.try_into().expect("40 bytes"))
    }

    #[inline(always)]
    fn words(&self) -> &[GF2_64] {
        &self.0
    }

    #[inline(always)]
    fn words_mut(&mut self) -> &mut [GF2_64] {
        &mut self.0
    }

    #[inline(always)]
    fn from_words(words: &[GF2_64]) -> Self {
        BinExt(words.try_into().expect("5 words"))
    }

    #[inline(always)]
    fn from_gf64(c: GF2_64) -> Self {
        BinExt::from_gf64(c)
    }

    #[inline(always)]
    fn mul_gf64(self, s: GF2_64) -> Self {
        BinExt::mul_gf64(self, s)
    }

    #[inline(always)]
    fn basis(k: usize) -> Self {
        BinExt::basis(k)
    }

    #[inline(always)]
    fn bit(self, k: usize) -> u64 {
        BinExt::bit(self, k)
    }

    #[inline(always)]
    fn mul_x(self) -> Self {
        BinExt::mul_x(self)
    }

    #[inline(always)]
    fn mul_y(self) -> Self {
        BinExt::mul_y(self)
    }

    #[inline]
    fn frobenius(self, k: usize) -> Self {
        BinExt::frobenius(self, k)
    }

    #[inline]
    fn norm(self) -> GF2_64 {
        BinExt::norm(self)
    }


    /// `sum_i a_i b_i`, products added unreduced and reduced once at the end.
    fn dot(a: &[Self], b: &[Self]) -> Self {
        assert_eq!(a.len(), b.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * a.len() as u64);
        dispatch!(dot(a, b))
    }

    /// `sum_i a_i b_i` with `GF(2^64)` scalars `b_i`: 5 carryless products per element, reduced once.
    fn dot_gf64(a: &[Self], b: &[GF2_64]) -> Self {
        assert_eq!(a.len(), b.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * a.len() as u64);
        dispatch!(dot_gf64(a, b))
    }

    /// `[sum a_{2j} b_{2j}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` for `GF(2^64)` right operands.
    fn pair_products_c02_gf64(a: &[Self], b: &[GF2_64]) -> [Self; 2] {
        assert!(a.len() == b.len() && a.len().is_multiple_of(2));
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 2 * (a.len() / 2) as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 10 * (a.len() / 2) as u64);
        dispatch!(pair_products_c02_gf64(a, b))
    }

    /// `[sum a0[i] b0[i], sum (a0[i] + a1[i]) (b0[i] + b1[i])]` in one allocation-free SIMD pass.
    fn pair_dot_diff(a0: &[Self], a1: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2] {
        assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * a0.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * a0.len() as u64);
        dispatch!(pair_dot_diff(a0, a1, b0, b1))
    }

    /// `[sum a0[i] b0[i], sum (a0[i] + a1[i]) (b0[i] + b1[i])]` for `GF(2^64)` `b0, b1`.
    fn pair_dot_diff_gf64(a0: &[Self], a1: &[Self], b0: &[GF2_64], b1: &[GF2_64]) -> [Self; 2] {
        assert!(a0.len() == a1.len() && a0.len() == b0.len() && a0.len() == b1.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 2 * a0.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 10 * a0.len() as u64);
        dispatch!(pair_dot_diff_gf64(a0, a1, b0, b1))
    }

    /// `[sum w[j] a[2j] b[2j], sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]` with lazy outer accumulation.
    fn weighted_pair_products(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 2] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 4 * w.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 60 * w.len() as u64);
        dispatch!(weighted_pair_products(w, a, b))
    }

    /// `[sum w[j] a[2j] b[2j], sum w[j] a[2j+1] b[2j+1], sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]`
    /// in one SIMD pass with shared weight precomputation (`90` clmuls/pair).
    fn weighted_pair_products_01inf(w: &[Self], a: &[Self], b: &[Self]) -> [Self; 3] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 6 * w.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 90 * w.len() as u64);
        dispatch!(weighted_pair_products_01inf(w, a, b))
    }

    /// `[sum w[j] (a[2j] b[2j] + c[2j]), sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])]` with lazy outer
    /// accumulation (`60` clmuls/pair; `T_0` and `T_inf` of a Gruen degree-3 zerocheck round).
    fn weighted_zerocheck_t0_tinf(w: &[Self], a: &[Self], b: &[Self], c: &[Self]) -> [Self; 2] {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len() && c.len() == 2 * w.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 4 * w.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 60 * w.len() as u64);
        dispatch!(weighted_zerocheck_t0_tinf(w, a, b, c))
    }

    /// `sum w[j] (a[2j]+a[2j+1]) (b[2j]+b[2j+1])` with lazy outer accumulation (`30` clmuls/pair;
    /// round-0 `T_inf` of a Gruen degree-3 zerocheck where `q_0 = q_1 = 0`).
    fn weighted_diff_products(w: &[Self], a: &[Self], b: &[Self]) -> Self {
        assert!(a.len() == 2 * w.len() && b.len() == 2 * w.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * w.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * w.len() as u64);
        dispatch!(weighted_diff_products(w, a, b))
    }

    /// `dst[i] ^= s.mul_gf64(src[i])` (`5` clmuls/element, vectorized across all SIMD tiers).
    fn mul_gf64_add_slice(s: Self, src: &[GF2_64], dst: &mut [Self]) {
        assert_eq!(src.len(), dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * dst.len() as u64);
        dispatch!(mul_gf64_add(s, src, dst))
    }

    /// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])` for `GF(2^64)` inputs.
    fn fold_gf64_slice(src: &[GF2_64], r: Self, dst: &mut [Self]) {
        assert_eq!(src.len(), 2 * dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * dst.len() as u64);
        dispatch!(fold_gf64(src, r, dst))
    }

    /// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])`.
    fn fold_pair_slice(src0: &[Self], src1: &[Self], r: Self, dst: &mut [Self]) {
        assert!(src0.len() == dst.len() && src1.len() == dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(fold_pair(src0, src1, r, dst))
    }

    /// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])` for `GF(2^64)` rows.
    fn fold_pair_gf64_slice(src0: &[GF2_64], src1: &[GF2_64], r: Self, dst: &mut [Self]) {
        assert!(src0.len() == dst.len() && src1.len() == dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * dst.len() as u64);
        dispatch!(fold_pair_gf64(src0, src1, r, dst))
    }

    /// `[sum_i a[i] * b0[i], sum_i a[i] * b1[i]]` with shared `a` Karatsuba setup and single reduction.
    fn dot2_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self]) -> [Self; 2] {
        assert!(a.len() == b0.len() && a.len() == b1.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * a.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * a.len() as u64);
        dispatch!(dot2_shared_lhs(a, b0, b1))
    }

    /// `[sum_i a[i] * b0[i], sum_i a[i] * b1[i], sum_i a[i] * b2[i]]` with shared `a` setup and single reduction.
    fn dot3_shared_lhs(a: &[Self], b0: &[Self], b1: &[Self], b2: &[Self]) -> [Self; 3] {
        assert!(a.len() == b0.len() && a.len() == b1.len() && a.len() == b2.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 3 * a.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 45 * a.len() as u64);
        dispatch!(dot3_shared_lhs(a, b0, b1, b2))
    }

    /// Coset BaseFold codeword fold: `dst[k] = src[2k] ^ ((Self::from_gf64(tw(j_start + k)) ^ r) * (src[2k] ^ src[2k+1]))`.
    fn coset_fold_ext_slice(
        src: &[Self],
        r: Self,
        lut: &[[GF2_64; 256]; 4],
        j_start: usize,
        dst: &mut [Self],
    ) {
        assert_eq!(src.len(), 2 * dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(coset_fold_ext(src, r, lut, j_start, dst))
    }

    /// Fused characteristic-2 linear blend `dst[i] = s_a.mul_gf64(a[i]) ^ (s_b * b[i])`.
    fn lerp_gf64_ext_slice(s_a: Self, a: &[GF2_64], s_b: Self, b: &[Self], dst: &mut [Self]) {
        assert!(a.len() == dst.len() && b.len() == dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 20 * dst.len() as u64);
        dispatch!(lerp_gf64_ext(s_a, a, s_b, b, dst))
    }

    /// Elementwise `dst[i] = a[i] * b[i]`.
    fn mul_slice(a: &[Self], b: &[Self], dst: &mut [Self]) {
        assert!(a.len() == dst.len() && b.len() == dst.len());
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * dst.len() as u64);
        dispatch!(mul_slice(a, b, dst))
    }

    fn product3_evals(a: &[Self], b: &[Self], c: &[Self]) -> [Self; 3] {
        assert!(a.len() == b.len() && a.len() == c.len() && a.len().is_multiple_of(2));
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 6 * (a.len() / 2) as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 90 * (a.len() / 2) as u64);
        dispatch!(product3(a, b, c))
    }

    /// The `k = plan.folds()` folds of the fibers `first ..` of a `GF(2^64)` codeword ([`FiberFold`]):
    /// `dst[i]` from the symbols `code[i 2^k .. (i + 1) 2^k]` of fiber `first + i`.
    fn fold_fibers_gf64(plan: &FiberFold<Self>, first: usize, code: &[GF2_64], dst: &mut [Self]) {
        assert_eq!(code.len(), dst.len() << plan.k);
        let pairs = (dst.len() << (plan.k - 1)) as u64;
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, pairs);
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, pairs - dst.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 5 * pairs + 15 * (pairs - dst.len() as u64));
        dispatch!(fold_fibers_gf64(plan, first, code, dst))
    }

    /// [`fold_fibers_gf64`] of a codeword over the field.
    fn fold_fibers(plan: &FiberFold<Self>, first: usize, code: &[Self], dst: &mut [Self]) {
        assert_eq!(code.len(), dst.len() << plan.k);
        let products = ((dst.len() << plan.k) - dst.len()) as u64;
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, products);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * products);
        dispatch!(fold_fibers(plan, first, code, dst))
    }


    fn accelerated(state: &dyn crate::pcs::AcceleratedBinProverState) -> &dyn crate::pcs::AcceleratedOpening<Self> {
        state
    }

    fn verify_opening(
        binding: crate::pcs::Binding<'_>,
        params: &crate::pcs::BinPcsParams,
        commitment: &crate::pcs::BinCommitment,
        claims: &[(Vec<Self>, Self)],
        words: Option<&crate::pcs::WordClaim<Self>>,
        proof: &crate::pcs::BinPcsProof<Self>,
        wire: crate::pcs::FiberWire,
        t: &mut crate::BinTranscript,
    ) -> Result<(), crate::pcs::BinPcsError> {
        crate::lean_arena::verify_opening(binding, params, commitment, claims, words, proof, wire, t)
    }
}

/// `x^e` by squaring and multiplying.
pub fn pow_u128<E: ChallengeField>(mut x: E, mut e: u128) -> E {
    let mut acc = E::ONE;
    while e > 0 {
        if e & 1 == 1 {
            acc *= x;
        }
        x = x.square();
        e >>= 1;
    }
    acc
}

/// Whether `x` has order `2^BITS - 1` in `E^*`, by [`ChallengeField::ORDER_FACTORS`]: `x^(2^BITS - 1)
/// = 1` and `x^((2^BITS - 1) / q) != 1` for every prime `q` of the list. The product of the list
/// being `2^BITS - 1` is checked too, so a wrong list cannot certify.
pub fn has_full_order<E: ChallengeField>(x: E) -> bool {
    // The product of the factors as little-endian words: `prod * q = prod * q0 + (prod * q1) 2^64`.
    let mul_word = |a: &[u64], m: u64, shift: usize| -> Vec<u64> {
        let mut out = vec![0u64; shift + a.len() + 1];
        let mut carry = 0u128;
        for (i, &w) in a.iter().enumerate() {
            let v = u128::from(w) * u128::from(m) + carry;
            out[shift + i] = v as u64;
            carry = v >> 64;
        }
        out[shift + a.len()] = carry as u64;
        out
    };
    let mut prod = vec![1u64];
    for &(q, e) in E::ORDER_FACTORS {
        for _ in 0..e {
            let (lo, hi) = (mul_word(&prod, q as u64, 0), mul_word(&prod, (q >> 64) as u64, 1));
            let mut sum = vec![0u64; hi.len() + 1];
            let mut carry = 0u64;
            for (i, slot) in sum.iter_mut().enumerate() {
                let (s1, c1) = lo.get(i).copied().unwrap_or(0).overflowing_add(hi.get(i).copied().unwrap_or(0));
                let (s2, c2) = s1.overflowing_add(carry);
                *slot = s2;
                carry = u64::from(c1) + u64::from(c2);
            }
            while sum.last() == Some(&0) {
                sum.pop();
            }
            prod = sum;
        }
    }
    if prod.len() != E::WORDS || prod.iter().any(|&w| w != u64::MAX) {
        return false;
    }
    let cofactor = |skip: usize| {
        let mut y = x;
        for (i, &(q, e)) in E::ORDER_FACTORS.iter().enumerate() {
            for _ in 0..if i == skip { e - 1 } else { e } {
                y = pow_u128(y, q);
            }
        }
        y
    };
    cofactor(usize::MAX) == E::ONE && (0..E::ORDER_FACTORS.len()).all(|i| cofactor(i) != E::ONE)
}

/// `sum_i a_i b_i`, products added unreduced and reduced once at the end.
pub fn dot<E: ChallengeField>(a: &[E], b: &[E]) -> E {
    E::dot(a, b)
}

/// `sum_i a_i b_i` with `GF(2^64)` scalars `b_i`: one carryless product a word, reduced once.
pub fn dot_gf64<E: ChallengeField>(a: &[E], b: &[GF2_64]) -> E {
    E::dot_gf64(a, b)
}

/// `[sum a_{2j} b_{2j}, sum a_{2j+1} b_{2j+1}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one
/// pass, each sum reduced once ([`dsig_field::Field::pair_products`]).
pub fn pair_products<E: ChallengeField>(a: &[E], b: &[E]) -> [E; 3] {
    E::pair_products(a, b)
}

/// `[sum a_{2j} b_{2j}, sum (a_{2j} + a_{2j+1}) (b_{2j} + b_{2j+1})]` in one pass (2 products a pair).
pub fn pair_products_c02<E: ChallengeField>(a: &[E], b: &[E]) -> [E; 2] {
    E::pair_products_c02(a, b)
}

/// [`ChallengeField::pair_products_c02_gf64`].
pub fn pair_products_c02_gf64<E: ChallengeField>(a: &[E], b: &[GF2_64]) -> [E; 2] {
    E::pair_products_c02_gf64(a, b)
}

/// [`ChallengeField::pair_dot_diff`].
pub fn pair_dot_diff<E: ChallengeField>(a0: &[E], a1: &[E], b0: &[E], b1: &[E]) -> [E; 2] {
    E::pair_dot_diff(a0, a1, b0, b1)
}

/// [`ChallengeField::pair_dot_diff_gf64`].
pub fn pair_dot_diff_gf64<E: ChallengeField>(a0: &[E], a1: &[E], b0: &[GF2_64], b1: &[GF2_64]) -> [E; 2] {
    E::pair_dot_diff_gf64(a0, a1, b0, b1)
}

/// [`ChallengeField::weighted_pair_products`].
pub fn weighted_pair_products<E: ChallengeField>(w: &[E], a: &[E], b: &[E]) -> [E; 2] {
    E::weighted_pair_products(w, a, b)
}

/// [`ChallengeField::weighted_pair_products_01inf`].
pub fn weighted_pair_products_01inf<E: ChallengeField>(w: &[E], a: &[E], b: &[E]) -> [E; 3] {
    E::weighted_pair_products_01inf(w, a, b)
}

/// [`ChallengeField::weighted_zerocheck_t0_tinf`]: `T_0` and `T_inf` of a Gruen degree-3 zerocheck round.
pub fn weighted_zerocheck_t0_tinf<E: ChallengeField>(w: &[E], a: &[E], b: &[E], c: &[E]) -> [E; 2] {
    E::weighted_zerocheck_t0_tinf(w, a, b, c)
}

/// [`ChallengeField::weighted_diff_products`].
pub fn weighted_diff_products<E: ChallengeField>(w: &[E], a: &[E], b: &[E]) -> E {
    E::weighted_diff_products(w, a, b)
}

/// `dst[i] += s src[i]` for `GF(2^64)` `src`.
pub fn mul_gf64_add_slice<E: ChallengeField>(s: E, src: &[GF2_64], dst: &mut [E]) {
    E::mul_gf64_add_slice(s, src, dst)
}

/// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])` for `GF(2^64)` inputs.
pub fn fold_gf64_slice<E: ChallengeField>(src: &[GF2_64], r: E, dst: &mut [E]) {
    E::fold_gf64_slice(src, r, dst)
}

/// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])`.
pub fn fold_pair_slice<E: ChallengeField>(src0: &[E], src1: &[E], r: E, dst: &mut [E]) {
    E::fold_pair_slice(src0, src1, r, dst)
}

/// Row-pair fold `dst[i] = src0[i] + r (src0[i] + src1[i])` for `GF(2^64)` rows.
pub fn fold_pair_gf64_slice<E: ChallengeField>(src0: &[GF2_64], src1: &[GF2_64], r: E, dst: &mut [E]) {
    E::fold_pair_gf64_slice(src0, src1, r, dst)
}

/// Multilinear fold `dst[j] = src[2j] + r (src[2j] + src[2j + 1])`.
pub fn fold_slice<E: ChallengeField>(src: &[E], r: E, dst: &mut [E]) {
    E::fold_pairs(src, r, dst)
}

/// `dst[i] = s src[i]`.
pub fn scale_slice<E: ChallengeField>(s: E, src: &[E], dst: &mut [E]) {
    E::scale_into(s, src, dst)
}

/// `dst[i] += s src[i]`.
pub fn mul_add_slice<E: ChallengeField>(s: E, src: &[E], dst: &mut [E]) {
    E::mul_add_into(s, src, dst)
}

/// `[sum_i a[i] b0[i], sum_i a[i] b1[i]]` with shared `a` setup and one reduction each.
pub fn dot2_shared_lhs<E: ChallengeField>(a: &[E], b0: &[E], b1: &[E]) -> [E; 2] {
    E::dot2_shared_lhs(a, b0, b1)
}

/// `[sum_i a[i] b0[i], sum_i a[i] b1[i], sum_i a[i] b2[i]]` with shared `a` setup and one reduction each.
pub fn dot3_shared_lhs<E: ChallengeField>(a: &[E], b0: &[E], b1: &[E], b2: &[E]) -> [E; 3] {
    E::dot3_shared_lhs(a, b0, b1, b2)
}

/// Coset BaseFold codeword fold: `dst[k] = src[2k] + (tw(j_start + k) + r) (src[2k] + src[2k+1])`.
pub fn coset_fold_ext_slice<E: ChallengeField>(src: &[E], r: E, lut: &[[GF2_64; 256]; 4], j_start: usize, dst: &mut [E]) {
    E::coset_fold_ext_slice(src, r, lut, j_start, dst)
}

/// `dst[i] = s_a a[i] + s_b b[i]`, `a` in `GF(2^64)`.
pub fn lerp_gf64_ext_slice<E: ChallengeField>(s_a: E, a: &[GF2_64], s_b: E, b: &[E], dst: &mut [E]) {
    E::lerp_gf64_ext_slice(s_a, a, s_b, b, dst)
}

/// Elementwise `dst[i] = a[i] b[i]`.
pub fn mul_slice<E: ChallengeField>(a: &[E], b: &[E], dst: &mut [E]) {
    E::mul_slice(a, b, dst)
}

/// [`ChallengeField::product3_evals`]: a degree-3 product round's sums at the nodes 0, 2 and 3.
pub fn product3_evals<E: ChallengeField>(a: &[E], b: &[E], c: &[E]) -> [E; 3] {
    E::product3_evals(a, b, c)
}

/// The `k = plan.folds()` folds of the fibers `first ..` of a `GF(2^64)` codeword ([`FiberFold`]):
/// `dst[i]` from the symbols `code[i 2^k .. (i + 1) 2^k]` of fiber `first + i`.
pub fn fold_fibers_gf64<E: ChallengeField>(plan: &FiberFold<E>, first: usize, code: &[GF2_64], dst: &mut [E]) {
    E::fold_fibers_gf64(plan, first, code, dst)
}

/// [`fold_fibers_gf64`] of a codeword over the field.
pub fn fold_fibers<E: ChallengeField>(plan: &FiberFold<E>, first: usize, code: &[E], dst: &mut [E]) {
    E::fold_fibers(plan, first, code, dst)
}

/// Elementwise `dst[i] = a[i] * b[i]` where the caller publicly guarantees `a[i].0[active_limbs..]`
/// and `b[i].0[active_limbs..]` are identically zero (`active_limbs` is public, e.g., `2` for
/// 128-bit VOLE or `4` for 256-bit QROM VOLE).
pub fn mul_slice_narrow(a: &[BinExt], b: &[BinExt], dst: &mut [BinExt], active_limbs: usize) {
    assert!(a.len() == dst.len() && b.len() == dst.len());
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        match active_limbs {
            0..=2 => {
                dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
                dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 3 * dst.len() as u64);
                for i in 0..dst.len() {
                    dst[i] = wasm_simd::reduce5_v128(wasm_simd::mul_limbs2_v128(&a[i], &b[i]));
                }
                return;
            }
            3..=4 => {
                dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, dst.len() as u64);
                dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 9 * dst.len() as u64);
                for i in 0..dst.len() {
                    dst[i] = wasm_simd::reduce5_v128(wasm_simd::mul_limbs4_v128(&a[i], &b[i]));
                }
                return;
            }
            _ => {}
        }
    }
    let _ = active_limbs;
    mul_slice(a, b, dst);
}

/// Precomputed [`BinExt`] left-hand operand optimized for repeated multiplications against varying
/// right-hand operands (e.g., QuickSilver `chi^b` vectors and universal-hash keys).
///
/// On `wasm32 +simd128`, caches the 15 byte-transposed 4-bit nibble `i8x16_swizzle` lookup tables
/// (built once via 5 transposes + 10 XORs), turning every subsequent `BinExt` multiply into pure
/// register-only `i8x16_swizzle` lookups with zero table reconstruction. On native ISAs with
/// hardware `PCLMULQDQ` / `PMULL`, wraps [`BinExt`] directly with zero overhead.
#[derive(Clone, Copy)]
#[cfg_attr(not(all(target_arch = "wasm32", target_feature = "simd128")), repr(transparent))]
pub struct PreparedBinExt {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    inner: wasm_simd::PreparedBinExtWasm,
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    raw: BinExt,
}

impl PreparedBinExt {
    #[inline]
    pub fn new(a: &BinExt) -> Self {
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        {
            Self {
                inner: wasm_simd::PreparedBinExtWasm::new(a),
            }
        }
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            Self { raw: *a }
        }
    }

    #[inline(always)]
    pub fn mul(&self, b: &BinExt) -> BinExt {
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        {
            dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 1);
            dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15);
            self.inner.mul(b)
        }
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        {
            self.raw * *b
        }
    }
}

/// `sum_i a[i] * b[i]` with precomputed left-hand operands `a`.
pub fn dot_prepared(a: &[PreparedBinExt], b: &[BinExt]) -> BinExt {
    assert_eq!(a.len(), b.len());
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 15 * a.len() as u64);
        let mut acc = wasm_simd::raw9_zero();
        for (pa, y) in a.iter().zip(b) {
            pa.inner.mul_acc_raw9(y, &mut acc);
        }
        wasm_simd::reduce5_raw9(acc)
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        // SAFETY: `PreparedBinExt` is a single `BinExt` field on non-`wasm32+simd128`.
        let raw_a: &[BinExt] = unsafe { core::slice::from_raw_parts(a.as_ptr().cast::<BinExt>(), a.len()) };
        dot(raw_a, b)
    }
}

/// `[sum_i a[i] * b0[i], sum_i a[i] * b1[i]]` with precomputed shared left-hand operands `a`.
pub fn dot2_prepared(a: &[PreparedBinExt], b0: &[BinExt], b1: &[BinExt]) -> [BinExt; 2] {
    assert!(a.len() == b0.len() && a.len() == b1.len());
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 2 * a.len() as u64);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 30 * a.len() as u64);
        let (mut c0, mut c1) = (wasm_simd::raw9_zero(), wasm_simd::raw9_zero());
        for i in 0..a.len() {
            let pa = &a[i].inner;
            pa.mul_acc_raw9(&b0[i], &mut c0);
            pa.mul_acc_raw9(&b1[i], &mut c1);
        }
        [wasm_simd::reduce5_raw9(c0), wasm_simd::reduce5_raw9(c1)]
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        let raw_a: &[BinExt] = unsafe { core::slice::from_raw_parts(a.as_ptr().cast::<BinExt>(), a.len()) };
        dot2_shared_lhs(raw_a, b0, b1)
    }
}

/// Evaluate `sum_{j=0}^{3} b[j] * s_pows4[j]` with a single final shift-fold and reduction.
#[inline(always)]
pub fn dot4_prepared(s_pows4: &[PreparedBinExt; 4], b: &[BinExt; 4]) -> BinExt {
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 4);
        dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 60);
        let mut acc = wasm_simd::raw9_zero();
        s_pows4[0].inner.mul_acc_raw9(&b[0], &mut acc);
        s_pows4[1].inner.mul_acc_raw9(&b[1], &mut acc);
        s_pows4[2].inner.mul_acc_raw9(&b[2], &mut acc);
        s_pows4[3].inner.mul_acc_raw9(&b[3], &mut acc);
        wasm_simd::reduce5_raw9(acc)
    }
    #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
    {
        dot_prepared(s_pows4, b)
    }
}

/// Bit-exact runtime self-check verifying `wasm32 +simd128` carryless multiply (`clmul64_wasm_simd128`
/// and `clmul64_nibble_swizzle_wasm_simd128`) and `WasmSimd128` / `PreparedBinExt` / `mul_slice_narrow`
/// kernels against scalar [`clmul_imul`] and `Portable` `BinExt` arithmetic.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
pub fn wasm_simd128_parity_selfcheck() -> bool {
    use crate::clmul::{clmul_portable, clmul64_nibble_swizzle_wasm_simd128, clmul64_wasm_simd128};
    use dsig_field::rng::SplitMix64;

    let edges = [0u64, 1, 2, 3, 7, 15, 0xFFFF_FFFF, 1u64 << 61, 1u64 << 62, 1u64 << 63, u64::MAX];
    for &a in &edges {
        for &b in &edges {
            let want = clmul_imul(a, b);
            if want != clmul_portable(a, b)
                || clmul64_wasm_simd128(a, b) != want
                || clmul64_nibble_swizzle_wasm_simd128(a, b) != want
            {
                return false;
            }
        }
    }
    let mut rng = SplitMix64::new(0x51D1_2800);
    for _ in 0..2_048 {
        let (a, b) = (rng.next_u64(), rng.next_u64());
        let want = clmul_imul(a, b);
        if clmul64_wasm_simd128(a, b) != want || clmul64_nibble_swizzle_wasm_simd128(a, b) != want {
            return false;
        }
    }
    let rand_ext = |rng: &mut SplitMix64| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
    let n = 36usize;
    let a: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
    let b: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
    let c: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
    let g: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
    let s = rand_ext(&mut rng);

    // Verify dynamic `WasmSimd128` vs `Portable` on `mul`, `mul_gf64`, `square`, `dot`, `scale`, `fold`, `mul_add`.
    unsafe {
        for i in 0..n {
            if wasm_simd128::mul(&a[i], &b[i]) != portable::mul(&a[i], &b[i])
                || wasm_simd128::mul_gf64(&a[i], g[i]) != portable::mul_gf64(&a[i], g[i])
                || wasm_simd128::square(&a[i]) != portable::square(&a[i])
            {
                return false;
            }
        }
        if wasm_simd128::dot(&a, &b) != portable::dot(&a, &b) {
            return false;
        }
        let mut out_w = vec![BinExt::ZERO; n];
        let mut out_p = vec![BinExt::ZERO; n];
        wasm_simd128::scale(s, &b, &mut out_w);
        portable::scale(s, &b, &mut out_p);
        if out_w != out_p {
            return false;
        }
        let mut add_w = a.clone();
        let mut add_p = a.clone();
        wasm_simd128::mul_add(s, &b, &mut add_w);
        portable::mul_add(s, &b, &mut add_p);
        if add_w != add_p {
            return false;
        }
        let mut fold_w = vec![BinExt::ZERO; n / 2];
        let mut fold_p = vec![BinExt::ZERO; n / 2];
        wasm_simd128::fold(&a, s, &mut fold_w);
        portable::fold(&a, s, &mut fold_p);
        if fold_w != fold_p {
            return false;
        }
        // Verify plane-major delayed-shift `PreparedBinExt`: `mul`, `dot_prepared`, `dot2_prepared`, `dot4_prepared`.
        let pa: Vec<PreparedBinExt> = a.iter().map(PreparedBinExt::new).collect();
        if dot_prepared(&pa, &b) != portable::dot(&a, &b) {
            return false;
        }
        let [d0, d1] = dot2_prepared(&pa, &b, &c);
        if d0 != portable::dot(&a, &b) || d1 != portable::dot(&a, &c) {
            return false;
        }
        let p4 = [pa[0], pa[1], pa[2], pa[3]];
        let b4 = [b[0], b[1], b[2], b[3]];
        if dot4_prepared(&p4, &b4) != portable::dot(&a[..4], &b[..4]) {
            return false;
        }
        // Verify narrow-limb `mul_slice_narrow` at 2 limbs (Fast128) and 4 limbs (Qrom128).
        for active in [2usize, 4usize] {
            let mut a_nar = a.clone();
            let mut b_nar = b.clone();
            for x in a_nar.iter_mut().chain(b_nar.iter_mut()) {
                for l in active..5 {
                    x.0[l] = GF2_64::ZERO;
                }
            }
            let mut got = vec![BinExt::ZERO; n];
            let mut want = vec![BinExt::ZERO; n];
            mul_slice_narrow(&a_nar, &b_nar, &mut got, active);
            portable::mul_slice(&a_nar, &b_nar, &mut want);
            if got != want {
                return false;
            }
        }
    }
    true
}

#[path = "ext192.rs"]
mod k192;
pub use k192::{BIN_EXT192_BYTES, BinExt192};

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    fn schoolbook_mul(a: BinExt, b: BinExt) -> BinExt {
        let mut c = [GF2_64::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (5..9).rev() {
            let t = c[k];
            c[k] = GF2_64::ZERO;
            c[k - 3] += t;
            c[k - 5] += t;
        }
        BinExt([c[0], c[1], c[2], c[3], c[4]])
    }

    /// The generator of each field has order `2^BITS - 1` by its factor list, and elements of
    /// smaller order (in `GF(2^64)`, or the generator's cube, of order `(2^BITS - 1) / 3`) do not.
    #[test]
    fn generators_have_full_order() {
        fn check<E: ChallengeField>() {
            assert!(has_full_order(E::GENERATOR));
            assert!(!has_full_order(E::from_gf64(GF2_64(2))));
            assert!(!has_full_order(E::GENERATOR * E::GENERATOR * E::GENERATOR));
            assert!(has_full_order(E::GENERATOR.square()));
            assert!(!has_full_order(E::ONE));
        }
        check::<BinExt>();
        check::<BinExt192>();
    }

    #[test]
    fn defining_polynomial_is_irreducible_and_laws_hold() {
        // Rabin irreducibility of Y^5 + Y^2 + 1 over GF(2^64): Y^(q^5) = Y and gcd(Y^q + Y, f) = 1.
        let y = BinExt::Y;
        assert_eq!(y.frobenius(1).frobenius(1).frobenius(1).frobenius(1).frobenius(1), y);
        let d = y.frobenius(1) + y;
        assert_ne!(d, BinExt::ZERO);
        assert_ne!(d.norm(), GF2_64::ZERO);
        assert_eq!(d * d.inverse(), BinExt::ONE);

        let mut rng = SplitMix64::new(404);
        for _ in 0..5_000 {
            let (a, b, c) = (rand_ext(&mut rng), rand_ext(&mut rng), rand_ext(&mut rng));
            assert_eq!(a * b, schoolbook_mul(a, b));
            assert_eq!(a.square(), a * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a * a.inverse(), BinExt::ONE);
            assert_eq!(BinExt::from_bytes(&a.to_bytes()), a);
        }
        let xs: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let ys: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let gs: Vec<GF2_64> = (0..129).map(|_| GF2_64(rng.next_u64())).collect();
        assert_eq!(dot(&xs, &ys), xs.iter().zip(&ys).map(|(x, y)| *x * *y).sum());
        assert_eq!(dot_gf64(&xs, &gs), xs.iter().zip(&gs).map(|(x, g)| x.mul_gf64(*g)).sum());
        let src: Vec<BinExt> = (0..128).map(|_| rand_ext(&mut rng)).collect();
        let r = rand_ext(&mut rng);
        let mut folded = vec![BinExt::ZERO; 64];
        fold_slice(&src, r, &mut folded);
        for j in 0..64 {
            assert_eq!(folded[j], src[2 * j] + r * (src[2 * j] + src[2 * j + 1]));
        }
    }

    /// Every kernel of every backend this CPU runs, against schoolbook products.
    #[test]
    fn every_backend_kernel_matches_schoolbook() {
        let mut rng = SplitMix64::new(4242);
        let n = 66;
        let a: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let b: Vec<BinExt> = (0..n).map(|_| rand_ext(&mut rng)).collect();
        let g: Vec<GF2_64> = (0..n).map(|_| GF2_64(rng.next_u64())).collect();
        let s = rand_ext(&mut rng);
        let sum = |it: &mut dyn Iterator<Item = BinExt>| it.fold(BinExt::ZERO, |x, y| x + y);
        let want_dot = sum(&mut a.iter().zip(&b).map(|(x, y)| schoolbook_mul(*x, *y)));
        let want_dot_gf64 = sum(&mut a.iter().zip(&g).map(|(x, y)| schoolbook_mul(*x, BinExt::from_gf64(*y))));
        let want_pairs = [
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j], b[2 * j]))),
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j + 1], b[2 * j + 1]))),
            sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1]))),
        ];
        let want_fold: Vec<BinExt> = (0..n / 2).map(|j| a[2 * j] + schoolbook_mul(s, a[2 * j] + a[2 * j + 1])).collect();
        let want_scale: Vec<BinExt> = b.iter().map(|x| schoolbook_mul(s, *x)).collect();
        let want_mul_add: Vec<BinExt> = a.iter().zip(&want_scale).map(|(x, y)| *x + *y).collect();
        // Fiber folds of every arity up to 64 symbols, from the first fiber and across the carries
        // of the fiber index, against one schoolbook product per pair with the factor summed bit by
        // bit of the pair's index.
        let mut fiber_cases = Vec::new();
        for k in 1..=6usize {
            let fiber_bits = 5usize;
            let factors: Vec<(BinExt, Vec<BinExt>)> =
                (0..k).map(|t| (rand_ext(&mut rng), (0..fiber_bits + k - 1 - t).map(|_| rand_ext(&mut rng)).collect())).collect();
            let base: Vec<GF2_64> = (0..1usize << (fiber_bits + k)).map(|_| GF2_64(rng.next_u64())).collect();
            let ext: Vec<BinExt> = (0..1usize << (fiber_bits + k)).map(|_| rand_ext(&mut rng)).collect();
            let reference = |code: Vec<BinExt>| {
                let mut cur = code;
                for (c, bits) in &factors {
                    cur = (0..cur.len() / 2)
                        .map(|j| {
                            let f = (0..bits.len()).filter(|i| j >> i & 1 == 1).fold(*c, |f, i| f ^ bits[i]);
                            cur[2 * j] ^ schoolbook_mul(f, cur[2 * j] ^ cur[2 * j + 1])
                        })
                        .collect();
                }
                cur
            };
            let want_base = reference(base.iter().map(|x| BinExt::from_gf64(*x)).collect());
            let want_ext = reference(ext.clone());
            for (first, count) in [(0usize, 1usize << fiber_bits), (5, 22), (31, 1)] {
                fiber_cases.push((
                    FiberFold::new(&factors),
                    first,
                    base[first << k..(first + count) << k].to_vec(),
                    ext[first << k..(first + count) << k].to_vec(),
                    want_base[first..first + count].to_vec(),
                    want_ext[first..first + count].to_vec(),
                ));
            }
        }
        macro_rules! check {
            ($m:ident) => {{
                let name = stringify!($m);
                unsafe {
                    for k in 0..n {
                        assert_eq!($m::mul(&a[k], &b[k]), schoolbook_mul(a[k], b[k]), "{name} mul");
                        assert_eq!($m::mul_gf64(&a[k], g[k]), schoolbook_mul(a[k], BinExt::from_gf64(g[k])), "{name} mul_gf64");
                        assert_eq!($m::square(&a[k]), schoolbook_mul(a[k], a[k]), "{name} square");
                    }
                    assert_eq!($m::dot(&a, &b), want_dot, "{name} dot");
                    assert_eq!($m::dot_gf64(&a, &g), want_dot_gf64, "{name} dot_gf64");
                    assert_eq!($m::pair_products(&a, &b), want_pairs, "{name} pair_products");
                    let mut out = vec![BinExt::ZERO; n / 2];
                    $m::fold(&a, s, &mut out);
                    assert_eq!(out, want_fold, "{name} fold");
                    let mut out = vec![BinExt::ZERO; n];
                    $m::scale(s, &b, &mut out);
                    assert_eq!(out, want_scale, "{name} scale");
                    let mut out = a.clone();
                    $m::mul_add(s, &b, &mut out);
                    assert_eq!(out, want_mul_add, "{name} mul_add");
                    assert_eq!($m::pair_products_c02(&a, &b), [want_pairs[0], want_pairs[2]], "{name} pair_products_c02");
                    let want_c02_gf64 = [
                        sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j], BinExt::from_gf64(g[2 * j])))),
                        sum(&mut (0..n / 2).map(|j| schoolbook_mul(a[2 * j] + a[2 * j + 1], BinExt::from_gf64(g[2 * j] + g[2 * j + 1])))),
                    ];
                    assert_eq!($m::pair_products_c02_gf64(&a, &g), want_c02_gf64, "{name} pair_products_c02_gf64");
                    let half = n / 2;
                    let want_pdd = [
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[i]))),
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], b[i] + b[half + i]))),
                    ];
                    assert_eq!($m::pair_dot_diff(&a[..half], &a[half..], &b[..half], &b[half..]), want_pdd, "{name} pair_dot_diff");
                    let want_pdd_gf64 = [
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], BinExt::from_gf64(g[i])))),
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i] + a[half + i], BinExt::from_gf64(g[i] + g[half + i])))),
                    ];
                    assert_eq!($m::pair_dot_diff_gf64(&a[..half], &a[half..], &g[..half], &g[half..]), want_pdd_gf64, "{name} pair_dot_diff_gf64");
                    let want_wpp = [
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j], b[2 * j])))),
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j] + a[2 * j + 1], b[2 * j] + b[2 * j + 1])))),
                    ];
                    assert_eq!($m::weighted_pair_products(&b[..half], &a, &b), want_wpp, "{name} weighted_pair_products");
                    let want_wpp01 = [
                        want_wpp[0],
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j + 1], b[2 * j + 1])))),
                        want_wpp[1],
                    ];
                    assert_eq!(
                        $m::weighted_pair_products_01inf(&b[..half], &a, &b),
                        want_wpp01,
                        "{name} weighted_pair_products_01inf"
                    );
                    let want_wzc = [
                        sum(&mut (0..half).map(|j| schoolbook_mul(b[j], schoolbook_mul(a[2 * j], b[2 * j]) ^ a[2 * j]))),
                        want_wpp[1],
                    ];
                    assert_eq!(
                        $m::weighted_zerocheck_t0_tinf(&b[..half], &a, &b, &a),
                        want_wzc,
                        "{name} weighted_zerocheck_t0_tinf"
                    );
                    assert_eq!(
                        $m::weighted_diff_products(&b[..half], &a, &b),
                        want_wpp[1],
                        "{name} weighted_diff_products"
                    );
                    let mut out_mga = a.clone();
                    $m::mul_gf64_add(s, &g, &mut out_mga);
                    let want_mga: Vec<BinExt> = a
                        .iter()
                        .zip(&g)
                        .map(|(&ai, &gi)| ai ^ schoolbook_mul(s, BinExt::from_gf64(gi)))
                        .collect();
                    assert_eq!(out_mga, want_mga, "{name} mul_gf64_add");
                    let want_fg64: Vec<BinExt> = (0..half).map(|j| BinExt::from_gf64(g[2 * j]) + schoolbook_mul(s, BinExt::from_gf64(g[2 * j] + g[2 * j + 1]))).collect();
                    let mut out_fg64 = vec![BinExt::ZERO; half];
                    $m::fold_gf64(&g, s, &mut out_fg64);
                    assert_eq!(out_fg64, want_fg64, "{name} fold_gf64");
                    let want_fp: Vec<BinExt> = (0..half).map(|i| a[i] + schoolbook_mul(s, a[i] + a[half + i])).collect();
                    let mut out_fp = vec![BinExt::ZERO; half];
                    $m::fold_pair(&a[..half], &a[half..], s, &mut out_fp);
                    assert_eq!(out_fp, want_fp, "{name} fold_pair");
                    let want_fpg: Vec<BinExt> = (0..half).map(|i| BinExt::from_gf64(g[i]) + schoolbook_mul(s, BinExt::from_gf64(g[i] + g[half + i]))).collect();
                    let mut out_fpg = vec![BinExt::ZERO; half];
                    $m::fold_pair_gf64(&g[..half], &g[half..], s, &mut out_fpg);
                    assert_eq!(out_fpg, want_fpg, "{name} fold_pair_gf64");
                    let want_dot2 = [
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[i]))),
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], a[half + i]))),
                    ];
                    assert_eq!($m::dot2_shared_lhs(&a[..half], &b[..half], &a[half..]), want_dot2, "{name} dot2_shared_lhs");
                    let want_dot3 = [
                        want_dot2[0],
                        want_dot2[1],
                        sum(&mut (0..half).map(|i| schoolbook_mul(a[i], b[half + i]))),
                    ];
                    assert_eq!(
                        $m::dot3_shared_lhs(&a[..half], &b[..half], &a[half..], &b[half..]),
                        want_dot3,
                        "{name} dot3_shared_lhs"
                    );
                    let mut lut = [[GF2_64::ZERO; 256]; 4];
                    for row in 0..4 {
                        for idx in 0..256 {
                            lut[row][idx] = GF2_64(g[(row * 13 + idx) % n].0 ^ ((row as u64) << 56) ^ (idx as u64));
                        }
                    }
                    let j_start = 7usize;
                    let want_cf: Vec<BinExt> = (0..half)
                        .map(|k| {
                            let jb = ((j_start + k) as u32).to_le_bytes();
                            let tw = lut[0][jb[0] as usize]
                                ^ lut[1][jb[1] as usize]
                                ^ lut[2][jb[2] as usize]
                                ^ lut[3][jb[3] as usize];
                            a[2 * k] ^ schoolbook_mul(BinExt::from_gf64(tw) ^ s, a[2 * k] ^ a[2 * k + 1])
                        })
                        .collect();
                    let mut out_cf = vec![BinExt::ZERO; half];
                    $m::coset_fold_ext(&a, s, &lut, j_start, &mut out_cf);
                    assert_eq!(out_cf, want_cf, "{name} coset_fold_ext");
                    let s_b = a[0];
                    let want_lerp: Vec<BinExt> = (0..n)
                        .map(|i| schoolbook_mul(s, BinExt::from_gf64(g[i])) ^ schoolbook_mul(s_b, b[i]))
                        .collect();
                    let mut out_lerp = vec![BinExt::ZERO; n];
                    $m::lerp_gf64_ext(s, &g, s_b, &b, &mut out_lerp);
                    assert_eq!(out_lerp, want_lerp, "{name} lerp_gf64_ext");
                    let want_ms: Vec<BinExt> = a.iter().zip(&b).map(|(x, y)| schoolbook_mul(*x, *y)).collect();
                    let mut out_ms = vec![BinExt::ZERO; n];
                    $m::mul_slice(&a, &b, &mut out_ms);
                    assert_eq!(out_ms, want_ms, "{name} mul_slice");
                    // Tables of every even length up to `n`, so each backend's tail runs at every remainder.
                    for len in (0..=n).step_by(2) {
                        let at = |t: &[BinExt], j: usize, node: u64| t[2 * j] + schoolbook_mul(BinExt::from_gf64(GF2_64(node)), t[2 * j] + t[2 * j + 1]);
                        let want3 = [0u64, 2, 3].map(|node| {
                            sum(&mut (0..len / 2).map(|j| schoolbook_mul(schoolbook_mul(at(&a, j, node), at(&b, j, node)), at(&want_scale, j, node))))
                        });
                        assert_eq!($m::product3(&a[..len], &b[..len], &want_scale[..len]), want3, "{name} product3 of {len}");
                    }
                    for (plan, first, base, ext, want_base, want_ext) in &fiber_cases {
                        let mut out = vec![BinExt::ZERO; want_base.len()];
                        $m::fold_fibers_gf64(plan, *first, base, &mut out);
                        assert_eq!(&out, want_base, "{name} fold_fibers_gf64, k {} from fiber {first}", plan.folds());
                        $m::fold_fibers(plan, *first, ext, &mut out);
                        assert_eq!(&out, want_ext, "{name} fold_fibers, k {} from fiber {first}", plan.folds());
                    }
                }
            }};
        }
        check!(portable);
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("pclmulqdq") {
                check!(pclmul);
            }
            if std::arch::is_x86_feature_detected!("pclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                check!(pclmul_avx2);
            }
            if std::arch::is_x86_feature_detected!("vpclmulqdq") && std::arch::is_x86_feature_detected!("avx2") {
                check!(vpclmul);
            }
            if std::arch::is_x86_feature_detected!("avx512f")
                && std::arch::is_x86_feature_detected!("avx512vl")
                && std::arch::is_x86_feature_detected!("vpclmulqdq")
            {
                check!(avx512_vpclmul);
            }
        }
        #[cfg(target_arch = "aarch64")]
        if simd_level() == SimdLevel::ArmPmull {
            check!(pmull);
        }
        // The dispatched public functions and the field's slice methods.
        assert_eq!(pair_products(&a, &b), want_pairs);
        assert_eq!(<BinExt as dsig_field::Field>::pair_products(&a, &b), want_pairs);
        let mut out = a.clone();
        mul_add_slice(s, &b, &mut out);
        assert_eq!(out, want_mul_add);
        for (plan, first, base, ext, want_base, want_ext) in &fiber_cases {
            let mut out = vec![BinExt::ZERO; want_base.len()];
            fold_fibers_gf64(plan, *first, base, &mut out);
            assert_eq!(&out, want_base);
            fold_fibers(plan, *first, ext, &mut out);
            assert_eq!(&out, want_ext);
        }
    }

    #[test]
    fn small_nodes_multiply_by_shifts() {
        use dsig_field::Field;
        let mut rng = SplitMix64::new(77);
        for _ in 0..200 {
            let v = rand_ext(&mut rng);
            for i in (0u64..256).chain([256, 257, 1 << 40, u64::MAX]) {
                assert_eq!(v.mul_node(i), schoolbook_mul(v, BinExt::domain_node(i)), "node {i}");
            }
        }
        let top = BinExt([GF2_64(u64::MAX); 5]);
        for i in 0u64..256 {
            assert_eq!(top.mul_node(i), schoolbook_mul(top, BinExt::domain_node(i)), "node {i}");
        }
    }

    /// The generic sumcheck engine walks a line by repeated addition only when
    /// `INTEGER_NODES` holds. In characteristic two it must not: adding `hi - lo` again
    /// returns to `lo`, so the engine's multiplication path is the one under test here.
    #[test]
    fn binary_nodes_are_not_integer_steps_and_the_engine_still_matches() {
        use dsig_field::Field;
        use dsig_field::sumcheck::{multivariate_message, product_message};
        const { assert!(!<BinExt as Field>::INTEGER_NODES && !<GF2_64 as Field>::INTEGER_NODES); }
        assert_ne!(BinExt::domain_node(3) + BinExt::ONE, BinExt::domain_node(4));
        let mut rng = SplitMix64::new(90);
        for i in [0u64, 1, 2, 3, 7, 31] {
            let v = rand_ext(&mut rng);
            assert_eq!(v.mul_node(i), v * BinExt::domain_node(i), "mul_node({i})");
        }
        let mut rng = SplitMix64::new(91);
        let tables: Vec<Vec<BinExt>> = (0..3).map(|_| (0..32).map(|_| rand_ext(&mut rng)).collect()).collect();
        let at = |x: u64, f: &dyn Fn(&[BinExt]) -> BinExt| -> BinExt {
            let n = BinExt::domain_node(x);
            (0..16)
                .map(|j| {
                    let v: Vec<BinExt> = tables.iter().map(|t| t[2 * j] + n * (t[2 * j + 1] - t[2 * j])).collect();
                    f(&v)
                })
                .sum()
        };
        let prod = |v: &[BinExt]| v[0] * v[1] * v[2];
        let want: Vec<BinExt> = [0, 2, 3, 4, 5].iter().map(|&x| at(x, &prod)).collect();
        assert_eq!(product_message(&tables, 5), want);
        let rel = |v: &[BinExt]| v[0] * v[1] + v[2];
        let want: Vec<BinExt> = [0, 2].iter().map(|&x| at(x, &rel)).collect();
        assert_eq!(multivariate_message(&tables, 2, &rel), want);
        // The coefficient-form quadratic round in characteristic two (`c1 = claim + c2`).
        let (a, b) = (&tables[0], &tables[1]);
        let claim: BinExt = a.iter().zip(b).map(|(x, y)| *x * *y).sum();
        let msg = dsig_field::sumcheck::quadratic_message(a, b);
        let r = rand_ext(&mut rng);
        let h_r: BinExt = (0..16).map(|j| (a[2 * j] + r * (a[2 * j + 1] - a[2 * j])) * (b[2 * j] + r * (b[2 * j + 1] - b[2 * j]))).sum();
        assert_eq!(dsig_field::sumcheck::quadratic_step(claim, msg, r), h_r);
    }

    /// Libra's powers of two vanish in characteristic two, so a mask over `BinExt` would hide
    /// nothing; the shared module refuses it instead of producing a zero mask sum.
    #[test]
    #[should_panic(expected = "odd characteristic")]
    fn libra_masking_refuses_characteristic_two() {
        struct Constant(BinExt);
        impl dsig_field::libra::LibraMask<BinExt> for Constant {
            fn rounds(&self) -> usize {
                3
            }
            fn eval(&self, _round: usize, y: BinExt) -> BinExt {
                self.0 * y + self.0
            }
        }
        dsig_field::libra::mask_sum(&Constant(BinExt::ONE));
    }
}
