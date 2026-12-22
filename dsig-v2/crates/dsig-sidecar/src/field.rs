//! The field interface the prover is written against, and generic prime fields over 64-bit limbs.
//!
//! * [`PrimeField`]: a base field `F_p` the circuit's committed input lives in. `F_{p_256}`
//!   ([`crate::fp256::Fp256`]) keeps its hand-scheduled CIOS kernels; every other prime is a
//!   [`MontFp`] over `N` 64-bit limbs, held in Montgomery form (CIOS products) or, for a prime
//!   `2^k - e` with small `e`, as the value itself ([`Form`]).
//! * [`Scalar`]: the field the protocol's challenges, sumchecks and folded codewords live in, a
//!   base field itself or its quadratic extension ([`Ext2`]); `Base` names the base field.
//! * Each base field names its folding domain ([`PrimeField::domain`]): the circle group for
//!   `p_256` (`2^96 | p_256 + 1`), an elliptic-curve FFT tree ([`crate::ecfft`]) for primes without
//!   two-adic structure.

use core::fmt;
use core::marker::PhantomData;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use dsig_field::Transcript;
use dsig_field::rng::XofRng;

use crate::accel::{DeviceField, EcfftWords};
use crate::domain::{FoldDomain, PathTwiddles};

/// A prime field the committed input vector lives in.
pub trait PrimeField:
    Copy
    + Default
    + PartialEq
    + Eq
    + fmt::Debug
    + Send
    + Sync
    + Add<Output = Self>
    + Sub<Output = Self>
    + Neg<Output = Self>
    + Mul<Output = Self>
    + AddAssign
    + SubAssign
    + MulAssign
    + 'static
{
    const ZERO: Self;
    const ONE: Self;
    const NEG_ONE: Self;
    const INV2: Self;
    /// `6^-1`.
    const INV6: Self;
    /// `INV_FACT[k] = (k!)^-1` for `k <= 15`.
    const INV_FACT: [Self; 16];
    /// Length of the canonical little-endian encoding.
    const BYTES: usize;
    /// Bit length of the modulus.
    const MODULUS_BITS: u32;
    /// Lazy unreduced accumulator for inner products.
    type WideAcc: Copy + Default + Send;

    fn from_u64(v: u64) -> Self;
    fn is_zero(self) -> bool;
    fn square(self) -> Self;
    fn double(self) -> Self;
    /// `self^-1`, with `0^-1 = 0`.
    fn inverse(self) -> Self;
    fn batch_inverse(vals: &mut [Self]) {
        if vals.is_empty() {
            return;
        }
        let mut prefix = Vec::with_capacity(vals.len());
        let mut acc = Self::ONE;
        for &v in vals.iter() {
            prefix.push(acc);
            if !v.is_zero() {
                acc *= v;
            }
        }
        let mut inv_acc = acc.inverse();
        for i in (0..vals.len()).rev() {
            let v = vals[i];
            if !v.is_zero() {
                vals[i] = inv_acc * prefix[i];
                inv_acc *= v;
            }
        }
    }
    /// Write the canonical little-endian encoding into `out[..BYTES]`.
    fn write_le(self, out: &mut [u8]);
    /// Parse a canonical little-endian encoding (`None` if not below the modulus).
    fn read_le(bytes: &[u8]) -> Option<Self>;
    fn sample_transcript(t: &mut Transcript) -> Self;
    fn sample_rng(rng: &mut XofRng) -> Self;

    fn wide_zero() -> Self::WideAcc;
    fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self);
    fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc);
    fn wide_reduce(acc: Self::WideAcc) -> Self;

    /// The cached folding domain of size `2^log_size`.
    fn domain(log_size: usize) -> &'static FoldDomain<Self>;
    /// The twiddles a verifier reads on its query paths (each query: a layer-0 position on its
    /// path and the pairs `(layer, pair)` it reads). By default read from [`Self::domain`]; the
    /// elliptic-curve fields compute them from the tree without building the domain.
    /// Layers of [`Self::domain`]`(log_size)` that carry twiddles, without building it when the
    /// field knows (codewords of up to `2^fold_depth` coefficients encode and fold).
    fn fold_depth(log_size: usize) -> usize {
        Self::domain(log_size).tw0.len()
    }
    fn path_twiddles(log_size: usize, queries: &[(usize, Vec<(usize, usize)>)]) -> PathTwiddles<Self>
    where
        Self: Scalar<Base = Self>,
    {
        let needs: Vec<(usize, usize)> = queries.iter().flat_map(|q| q.1.iter().copied()).collect();
        PathTwiddles::from_domain(Self::domain(log_size), &needs)
    }

    /// The eight-lane kernels over this field's elements ([`crate::lanes`]), when elements are held
    /// as their values in four words and the CPU runs them.
    #[cfg(target_arch = "x86_64")]
    #[inline]
    fn lanes() -> Option<&'static crate::lanes::Lanes> {
        None
    }

    /// The field as a BaseFold device computes it ([`crate::accel`]); `None` for a representation
    /// no device reads.
    fn device_field() -> Option<DeviceField> {
        None
    }
    /// The elements' words, little-endian limbs (when [`Self::device_field`] is `Some`).
    fn device_words(_vals: &[Self]) -> Option<&[u64]> {
        None
    }
    /// The elements whose words are `words` (`None` if one is not below the modulus).
    fn from_device_words(_words: &[u64]) -> Option<Vec<Self>> {
        None
    }
    /// How a device builds [`Self::domain`]`(log_size)` itself, for fields whose domain is an
    /// elliptic-curve FFT tree.
    fn device_domain(_log_size: usize) -> Option<&'static EcfftWords> {
        None
    }
}

/// The field challenges, sumcheck messages and folded codewords live in.
pub trait Scalar:
    Copy
    + Default
    + PartialEq
    + Eq
    + fmt::Debug
    + Send
    + Sync
    + Add<Output = Self>
    + Sub<Output = Self>
    + Neg<Output = Self>
    + Mul<Output = Self>
    + AddAssign
    + SubAssign
    + MulAssign
    + 'static
{
    type Base: PrimeField + Scalar<Base = Self::Base>;
    const ZERO: Self;
    const ONE: Self;
    const BYTES: usize;
    /// Number of base-field slots one scalar occupies (`1` or `2`).
    const BASE_SLOTS: usize;
    type WideAcc: Copy + Default + Send;

    fn from_base(x: Self::Base) -> Self;
    fn mul_base(self, x: Self::Base) -> Self;
    fn square(self) -> Self;
    fn inverse(self) -> Self;
    fn is_zero(self) -> bool;
    fn double(self) -> Self;
    fn wide_zero() -> Self::WideAcc;
    fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self);
    fn wide_add_prod_base(acc: &mut Self::WideAcc, a: Self, b: Self::Base);
    fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc);
    fn wide_reduce(acc: Self::WideAcc) -> Self;
    /// Symmetric DIF butterfly over a block: `(lo + tw hi, lo - tw hi)`.
    fn butterfly_block(lo: &mut [Self], hi: &mut [Self], tw: Self::Base) {
        for (l, h) in lo.iter_mut().zip(hi.iter_mut()) {
            let u = *l;
            let t = h.mul_base(tw);
            *l = u + t;
            *h = u - t;
        }
    }
    /// The bottom `block_twiddles.len()` symmetric DIF layers of one tile.
    fn fft_tile(tile: &mut [Self], block_twiddles: &[&[Self::Base]], tile_idx: usize) {
        let num_layers = block_twiddles.len();
        for s in (0..num_layers).rev() {
            let half = 1usize << s;
            let sub_blocks = 1usize << (num_layers - 1 - s);
            let tws = block_twiddles[s];
            for (local, block) in tile.chunks_exact_mut(2 * half).enumerate() {
                let (lo, hi) = block.split_at_mut(half);
                Self::butterfly_block(lo, hi, tws[tile_idx * sub_blocks + local]);
            }
        }
    }
    fn write_base_slots(self, dst: &mut [Self::Base]);
    /// The scalar whose base slots are `slots[..BASE_SLOTS]` (inverse of [`Self::write_base_slots`]).
    fn from_base_slots(slots: &[Self::Base]) -> Self;
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]);
    fn append_bytes(&self, out: &mut Vec<u8>);
    fn read_bytes(input: &mut &[u8]) -> Option<Self>;
    fn sample_transcript(t: &mut Transcript) -> Self;
    fn sample_rng(rng: &mut XofRng) -> Self;
    fn absorb_slice(t: &mut Transcript, label: &[u8], vals: &[Self]) {
        let mut buf = Vec::with_capacity(vals.len() * Self::BYTES);
        for v in vals {
            v.append_bytes(&mut buf);
        }
        t.absorb(label, &buf);
    }
}

// ------------------------------------------------------------------------------------------------
// Generic prime fields: Montgomery or value form
// ------------------------------------------------------------------------------------------------

#[inline(always)]
const fn adc(a: u64, b: u64, carry: u64) -> (u64, u64) {
    let t = (a as u128) + (b as u128) + (carry as u128);
    (t as u64, (t >> 64) as u64)
}

#[inline(always)]
const fn sbb(a: u64, b: u64, borrow: u64) -> (u64, u64) {
    let t = (a as u128).wrapping_sub((b as u128) + ((borrow >> 63) as u128));
    (t as u64, (t >> 64) as u64)
}

#[inline(always)]
const fn mac(a: u64, b: u64, c: u64, carry: u64) -> (u64, u64) {
    let t = (a as u128) + (b as u128) * (c as u128) + (carry as u128);
    (t as u64, (t >> 64) as u64)
}

/// `a >= b` on little-endian limbs.
pub const fn limbs_ge_n<const N: usize>(a: &[u64; N], b: &[u64; N]) -> bool {
    let mut i = N;
    while i > 0 {
        i -= 1;
        if a[i] > b[i] {
            return true;
        }
        if a[i] < b[i] {
            return false;
        }
    }
    true
}

/// `a - b` (wrapping) on little-endian limbs, with the final borrow.
const fn sub_limbs<const N: usize>(a: &[u64; N], b: &[u64; N]) -> ([u64; N], u64) {
    let mut out = [0u64; N];
    let mut borrow = 0u64;
    let mut i = 0;
    while i < N {
        let (d, bw) = sbb(a[i], b[i], borrow);
        out[i] = d;
        borrow = bw;
        i += 1;
    }
    (out, borrow)
}

/// The six-limb Montgomery product on BMI2 and ADX (`mulx`, `adcx`, `adox`), for moduli below
/// `2^382` (BLS12-381's base field): the CIOS loop of [`MontFp::mont_mul`] with each row's
/// low and high product words added along two independent carry chains, and the accumulator
/// in seven registers renamed per row (the reduced low word is zero and becomes the next row's
/// top word). On persvati's 4.0 GHz bench core an independent product takes 29.2 ns instead of
/// 34.7, a `2^18 -> 2^22` encoding 2.69 s instead of 3.34 and the BLS12-381 epoch proof over 512
/// keys at rate `1/4` 5.04 s warm instead of 6.20, its bytes unchanged.
#[cfg(target_arch = "x86_64")]
mod adx6 {
    use core::arch::asm;

    /// `t[0..7] += (pointer)[0..6] * rdx` along the OF (low words) and CF (high words) chains.
    macro_rules! row {
        ($ptr:literal, $t0:literal, $t1:literal, $t2:literal, $t3:literal, $t4:literal, $t5:literal, $t6:literal) => {
            concat!(
                "xor eax, eax\n",
                "mulx rcx, rax, qword ptr [", $ptr, "]\n", "adox ", $t0, ", rax\n", "adcx ", $t1, ", rcx\n",
                "mulx rcx, rax, qword ptr [", $ptr, " + 8]\n", "adox ", $t1, ", rax\n", "adcx ", $t2, ", rcx\n",
                "mulx rcx, rax, qword ptr [", $ptr, " + 16]\n", "adox ", $t2, ", rax\n", "adcx ", $t3, ", rcx\n",
                "mulx rcx, rax, qword ptr [", $ptr, " + 24]\n", "adox ", $t3, ", rax\n", "adcx ", $t4, ", rcx\n",
                "mulx rcx, rax, qword ptr [", $ptr, " + 32]\n", "adox ", $t4, ", rax\n", "adcx ", $t5, ", rcx\n",
                "mulx rcx, rax, qword ptr [", $ptr, " + 40]\n", "adox ", $t5, ", rax\n", "adcx ", $t6, ", rcx\n",
                "mov eax, 0\n", "adox ", $t6, ", rax\n",
            )
        };
    }

    /// One CIOS row: `t += a b[i]`, then `t += m p` with `m = t0 (-p^-1)`, leaving `t0 = 0`.
    macro_rules! iter {
        ($bi:literal, $t0:literal, $t1:literal, $t2:literal, $t3:literal, $t4:literal, $t5:literal, $t6:literal) => {
            concat!(
                "mov rdx, qword ptr [rdi + ", $bi, "]\n",
                row!("rsi", $t0, $t1, $t2, $t3, $t4, $t5, $t6),
                "mov rdx, ", $t0, "\n",
                "imul rdx, qword ptr [r15 + 48]\n",
                row!("r15", $t0, $t1, $t2, $t3, $t4, $t5, $t6),
            )
        };
    }

    /// `a b 2^-384 mod p` for six-limb `a, b < p < 2^382`; `pinv` is `p` then `-p^-1 mod 2^64`.
    /// The caller has checked that the CPU has BMI2 and ADX.
    #[inline(always)]
    pub(super) fn mont_mul(a: *const u64, b: *const u64, pinv: &[u64; 7]) -> [u64; 6] {
        let (r8, r9, r10, r11, r12, r14): (u64, u64, u64, u64, u64, u64);
        // SAFETY: `a` and `b` point at six limbs each, `pinv` at seven; the instructions are
        // available (checked by the caller); only the named registers and flags are written.
        unsafe {
            asm!(
                iter!("0", "r8", "r9", "r10", "r11", "r12", "r13", "r14"),
                iter!("8", "r9", "r10", "r11", "r12", "r13", "r14", "r8"),
                iter!("16", "r10", "r11", "r12", "r13", "r14", "r8", "r9"),
                iter!("24", "r11", "r12", "r13", "r14", "r8", "r9", "r10"),
                iter!("32", "r12", "r13", "r14", "r8", "r9", "r10", "r11"),
                iter!("40", "r13", "r14", "r8", "r9", "r10", "r11", "r12"),
                in("rsi") a,
                in("rdi") b,
                in("r15") pinv.as_ptr(),
                inout("r8") 0u64 => r8,
                inout("r9") 0u64 => r9,
                inout("r10") 0u64 => r10,
                inout("r11") 0u64 => r11,
                inout("r12") 0u64 => r12,
                inout("r13") 0u64 => _,
                inout("r14") 0u64 => r14,
                out("rax") _,
                out("rcx") _,
                out("rdx") _,
                options(pure, readonly, nostack),
            );
        }
        // `t < 2p`: subtract `p` unless that borrows.
        let t = [r14, r8, r9, r10, r11, r12];
        let p: &[u64; 6] = pinv[..6].try_into().unwrap();
        let (d, borrow) = super::sub_limbs(&t, p);
        let keep = 0u64.wrapping_sub(borrow >> 63);
        core::array::from_fn(|i| (t[i] & keep) | (d[i] & !keep))
    }
}

/// `2 x mod m` for `x < m`.
const fn double_mod<const N: usize>(x: &[u64; N], m: &[u64; N]) -> [u64; N] {
    let mut out = [0u64; N];
    let mut carry = 0u64;
    let mut i = 0;
    while i < N {
        out[i] = (x[i] << 1) | carry;
        carry = x[i] >> 63;
        i += 1;
    }
    if carry == 1 || limbs_ge_n(&out, m) {
        sub_limbs(&out, m).0
    } else {
        out
    }
}

/// `2^k mod m` (`m` odd, `m > 1`).
pub const fn pow2_mod<const N: usize>(k: usize, m: &[u64; N]) -> [u64; N] {
    let mut x = [0u64; N];
    x[0] = 1;
    let mut i = 0;
    while i < k {
        x = double_mod(&x, m);
        i += 1;
    }
    x
}

/// The canonical integer `d^-1 mod m` for a small `d` coprime to the prime `m`:
/// `(k m + 1) / d` for the `k < d` that makes it integral.
pub const fn inv_small<const N: usize>(m: &[u64; N], d: u64) -> [u64; N] {
    let mut k = 1u64;
    while k < d {
        // r = (k m + 1) mod d, limb by limb from the top.
        let mut r = 0u128;
        let mut i = N;
        while i > 0 {
            i -= 1;
            r = ((r << 64) | (m[i] as u128)) % (d as u128);
        }
        if ((k as u128) * r + 1) % (d as u128) == 0 {
            break;
        }
        k += 1;
    }
    // q = (k m + 1) / d with limbwise long division (k m + 1 < 2^(64 N) d).
    let mut prod = [0u64; N];
    let mut carry = 1u128;
    let mut i = 0;
    while i < N {
        let t = (m[i] as u128) * (k as u128) + carry;
        prod[i] = t as u64;
        carry = t >> 64;
        i += 1;
    }
    let mut out = [0u64; N];
    let mut rem = carry;
    let mut i = N;
    while i > 0 {
        i -= 1;
        let cur = (rem << 64) | (prod[i] as u128);
        out[i] = (cur / (d as u128)) as u64;
        rem = cur % (d as u128);
    }
    out
}

/// `-m^-1 mod 2^64` for odd `m0`.
pub const fn neg_inv_u64(m0: u64) -> u64 {
    let mut inv = 1u64;
    let mut i = 0;
    while i < 6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
        i += 1;
    }
    inv.wrapping_neg()
}

/// How a [`MontFp`] holds its elements.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    /// Montgomery form `a 2^(64 N) mod p`, products by CIOS.
    Montgomery,
    /// The canonical value `a` itself, for a prime `p = 2^k - e` with a small `e` (`2^255 - 19`,
    /// secp256k1's `2^256 - 2^32 - 977`): a product is the double-width integer product with its
    /// high half folded down by `2^(64 N) = e 2^(64 N - k) mod p`, then the bits at and above
    /// `k` by `e`.
    Value,
}

/// The constants of one Montgomery prime field over `N` limbs.
pub trait MontParams<const N: usize>:
    'static + Copy + Default + PartialEq + Eq + fmt::Debug + Send + Sync
{
    const MODULUS: [u64; N];
    const MODULUS_BITS: u32;
    /// How elements are held; [`Form::Value`] needs `p = 2^MODULUS_BITS - e` with `e < 2^34`
    /// and `64 N - MODULUS_BITS < 2` (checked when the field is used).
    const FORM: Form = Form::Montgomery;
    /// A quadratic non-residue `nr` (a small signed integer), so `F_p[i] / (i^2 - nr)` is a field.
    const EXT2_NR: i64;
    /// The pinned elliptic-curve FFT tree ([`crate::ecfft`]); `None` until one is pinned.
    const ECFFT: Option<EcfftRaw<N>>;
    const NAME: &'static str;
    const R: [u64; N] = pow2_mod(64 * N, &Self::MODULUS);
    const R2: [u64; N] = pow2_mod(128 * N, &Self::MODULUS);
    const INV: u64 = neg_inv_u64(Self::MODULUS[0]);
    /// [`Self::MODULUS`] as a slice.
    const MODULUS_SLICE: &'static [u64] = &Self::MODULUS;
}

/// An ECFFT tree as canonical little-endian integers: the curve `y^2 = x^3 + a2 x^2 + a4 x + a6`,
/// a point `g` of order `2^log_order`, a coset offset `p`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EcfftRaw<const N: usize> {
    pub a2: [u64; N],
    pub a4: [u64; N],
    pub a6: [u64; N],
    pub gx: [u64; N],
    pub gy: [u64; N],
    pub px: [u64; N],
    pub py: [u64; N],
    pub log_order: usize,
}

impl<const N: usize, P: MontParams<N>> MontFp<N, P> {
    /// The pinned ECFFT tree in field form.
    pub fn ecfft_params() -> crate::ecfft::EcfftParams<Self> {
        let raw = P::ECFFT.unwrap_or_else(|| panic!("no ECFFT tree is pinned for {}", P::NAME));
        let f = |l: [u64; N]| Self::from_canonical(l).expect("pinned ECFFT constant below the modulus");
        crate::ecfft::EcfftParams {
            curve: crate::ecfft::Curve { a2: f(raw.a2), a4: f(raw.a4), a6: f(raw.a6) },
            g: (f(raw.gx), f(raw.gy)),
            p: (f(raw.px), f(raw.py)),
            log_order: raw.log_order,
        }
    }
}

/// Domains built from pinned ECFFT trees, cached per (field, size).
fn cached_ecfft_domain<const N: usize, P: MontParams<N>>(log_size: usize) -> &'static FoldDomain<MontFp<N, P>> {
    use std::any::{Any, TypeId};
    use std::collections::HashMap;
    use std::sync::{Mutex, OnceLock};
    type Cache = Mutex<HashMap<(TypeId, usize), &'static (dyn Any + Send + Sync)>>;
    static CACHE: OnceLock<Cache> = OnceLock::new();
    let key = (TypeId::of::<P>(), log_size);
    let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
    if let Some(&d) = cache.lock().unwrap().get(&key) {
        return d.downcast_ref::<FoldDomain<MontFp<N, P>>>().expect("cache entry type");
    }
    // A larger domain of the tree holds this one.
    let larger = cache.lock().unwrap().iter().find_map(|(k, d)| {
        let d = (k.0 == key.0 && k.1 > log_size).then(|| d.downcast_ref::<FoldDomain<MontFp<N, P>>>())??;
        d.smaller(log_size)
    });
    let dom = larger.unwrap_or_else(|| crate::ecfft::ecfft_domain(&MontFp::<N, P>::ecfft_params(), log_size));
    let leaked: &'static FoldDomain<MontFp<N, P>> = Box::leak(Box::new(dom));
    cache.lock().unwrap().entry(key).or_insert(leaked);
    leaked
}

/// An element of `F_p` in its field's [`Form`] (`a R mod p` or `a`, fully reduced). Transparent over its
/// limbs, so a slice of elements is a slice of `N`-limb words ([`PrimeField::device_words`]).
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[repr(transparent)]
pub struct MontFp<const N: usize, P: MontParams<N>>(pub [u64; N], PhantomData<P>);

impl<const N: usize, P: MontParams<N>> Default for MontFp<N, P> {
    fn default() -> Self {
        Self::ZERO
    }
}

impl<const N: usize, P: MontParams<N>> MontFp<N, P> {
    pub const ZERO: Self = Self([0; N], PhantomData);
    pub const ONE: Self = Self(
        if Self::VALUE {
            let mut one = [0u64; N];
            one[0] = 1;
            one
        } else {
            P::R
        },
        PhantomData,
    );

    /// Whether elements are held as their values ([`Form::Value`]).
    const VALUE: bool = matches!(P::FORM, Form::Value);

    /// `e = 2^k - p` of a [`Form::Value`] prime (`k` the modulus' bit length); the field's use
    /// fails to compile when `p` is not of that form with `e < 2^34`, `64 N - k < 2`.
    const VALUE_E: u64 = if !Self::VALUE {
        0
    } else {
        let k = P::MODULUS_BITS as usize;
        assert!(64 * N - k < 2 && N >= 2);
        // 2^k - p, limb by limb: the complement of p - 1 below bit k.
        let mut e = [0u64; N];
        let mut borrow = 1u64;
        let mut i = 0;
        while i < N {
            let (d, b) = sbb(P::MODULUS[i], 0, borrow << 63);
            let top_mask = if i == N - 1 && k < 64 * N { u64::MAX >> (64 * N - k) } else { u64::MAX };
            e[i] = !d & top_mask;
            borrow = b & 1;
            i += 1;
        }
        let mut i = 1;
        while i < N {
            assert!(e[i] == 0);
            i += 1;
        }
        assert!(e[0] < 1 << 34);
        e[0]
    };

    #[inline(always)]
    const fn raw(limbs: [u64; N]) -> Self {
        Self(limbs, PhantomData)
    }

    /// The product of two elements' words in this field's form: [`Self::mont_mul`] or
    /// [`Self::value_mul`].
    #[inline(always)]
    const fn mul_words(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        if Self::VALUE { Self::value_mul(a, b) } else { Self::mont_mul(a, b) }
    }

    /// `a b mod p` on canonical values for `p = 2^k - e` ([`Form::Value`]): the `2N`-limb
    /// product `lo + 2^(64 N) hi`, then `r + h 2^(64 N) = lo + c hi` with `c = e 2^(64 N - k)`,
    /// then the bits of that at and above `k`, `top`, folded as `top e`, then one conditional
    /// subtraction of `p`.
    ///
    /// Bounds: `h <= c`; for `k = 64 N - 1` (`2^255 - 19`: `c = 38`, `top <= 77`) the sum
    /// `(r mod 2^k) + 19 top < 2^k + 1463 < 2p`; for `k = 64 N` (secp256k1: `c = e < 2^33`)
    /// `r + h e < 2^256 + 2^66`, whose carry out of `2^256` is folded once more by `e` into a
    /// remainder below `2^66`, leaving a sum below `2^256 < 2p`.
    #[inline(always)]
    const fn value_mul(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        let e = Self::VALUE_E;
        let s = 64 * N - P::MODULUS_BITS as usize;
        let c = e << s;
        let mut w = [0u64; 16];
        let mut i = 0;
        while i < N {
            let mut carry = 0u64;
            let mut j = 0;
            while j < N {
                let (lo, hi) = mac(w[i + j], a[j], b[i], carry);
                w[i + j] = lo;
                carry = hi;
                j += 1;
            }
            w[i + N] = carry;
            i += 1;
        }
        let mut r = [0u64; N];
        let mut h = 0u64;
        let mut i = 0;
        while i < N {
            let (lo, hi) = mac(w[i], w[i + N], c, h);
            r[i] = lo;
            h = hi;
            i += 1;
        }
        // `s` is 0 or 1.
        let top = if s == 0 { h as u128 } else { ((h as u128) << 1) | ((r[N - 1] >> 63) as u128) };
        if s > 0 {
            r[N - 1] &= u64::MAX >> 1;
        }
        let t = top * (e as u128);
        let (x, k0) = adc(r[0], t as u64, 0);
        r[0] = x;
        let (x, mut carry) = adc(r[1], (t >> 64) as u64, k0);
        r[1] = x;
        let mut i = 2;
        while i < N {
            let (x, k) = adc(r[i], 0, carry);
            r[i] = x;
            carry = k;
            i += 1;
        }
        if s == 0 {
            let (x, k0) = adc(r[0], carry * e, 0);
            r[0] = x;
            let mut carry = k0;
            let mut i = 1;
            while i < N {
                let (x, k) = adc(r[i], 0, carry);
                r[i] = x;
                carry = k;
                i += 1;
            }
        }
        let (d, borrow) = sub_limbs(&r, &P::MODULUS);
        let keep = 0u64.wrapping_sub(borrow >> 63);
        let mut out = [0u64; N];
        let mut i = 0;
        while i < N {
            out[i] = (r[i] & keep) | (d[i] & !keep);
            i += 1;
        }
        out
    }

    /// CIOS Montgomery product `a b R^-1 mod p`.
    #[inline(always)]
    const fn mont_mul(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        let p = &P::MODULUS;
        let mut t = [0u64; N];
        let mut t_n = 0u64;
        let mut i = 0;
        while i < N {
            let mut c = 0u64;
            let mut j = 0;
            while j < N {
                let (lo, hi) = mac(t[j], a[j], b[i], c);
                t[j] = lo;
                c = hi;
                j += 1;
            }
            let (s, t_n1) = adc(t_n, c, 0);
            t_n = s;
            let m = t[0].wrapping_mul(P::INV);
            let (_, mut c2) = mac(t[0], m, p[0], 0);
            let mut j = 1;
            while j < N {
                let (lo, hi) = mac(t[j], m, p[j], c2);
                t[j - 1] = lo;
                c2 = hi;
                j += 1;
            }
            let (s, c3) = adc(t_n, c2, 0);
            t[N - 1] = s;
            t_n = t_n1 + c3;
            i += 1;
        }
        let (d, borrow) = sub_limbs(&t, p);
        let keep = 0u64.wrapping_sub((borrow >> 63) & (1 - t_n));
        let mut i = 0;
        while i < N {
            t[i] = (t[i] & keep) | (d[i] & !keep);
            i += 1;
        }
        t
    }

    /// Whether [`adx6::mont_mul`] computes this field's product: six limbs and `p < 2^382`, so
    /// the CIOS accumulator stays below `2p < 2^383` and needs no carry word.
    #[cfg(target_arch = "x86_64")]
    const ADX6: bool = N == 6 && P::MODULUS[N - 1] < (1 << 62);

    /// The modulus followed by `-p^-1 mod 2^64`, as [`adx6::mont_mul`] reads them.
    #[cfg(target_arch = "x86_64")]
    const ADX6_PINV: [u64; 7] = {
        let mut x = [0u64; 7];
        let mut i = 0;
        while i < N && i < 6 {
            x[i] = P::MODULUS[i];
            i += 1;
        }
        x[6] = P::INV;
        x
    };

    /// [`Self::mul_words`] at run time: the BMI2+ADX kernel where it applies, the same value.
    #[inline(always)]
    fn mul_words_rt(a: &[u64; N], b: &[u64; N]) -> [u64; N] {
        if Self::VALUE {
            return Self::value_mul(a, b);
        }
        #[cfg(target_arch = "x86_64")]
        if Self::ADX6 && crate::fp256::x86::has_bmi2_adx() {
            let r = adx6::mont_mul(a.as_ptr(), b.as_ptr(), &Self::ADX6_PINV);
            let mut out = [0u64; N];
            out.iter_mut().zip(r).for_each(|(o, v)| *o = v);
            return out;
        }
        Self::mont_mul(a, b)
    }

    /// The element with canonical integer value `limbs` (`None` if `>= p`).
    pub const fn from_canonical(limbs: [u64; N]) -> Option<Self> {
        if limbs_ge_n(&limbs, &P::MODULUS) {
            return None;
        }
        if Self::VALUE {
            return Some(Self::raw(limbs));
        }
        Some(Self::raw(Self::mont_mul(&limbs, &P::R2)))
    }

    /// The canonical integer value, little-endian limbs.
    pub const fn to_canonical(self) -> [u64; N] {
        if Self::VALUE {
            return self.0;
        }
        let mut one = [0u64; N];
        one[0] = 1;
        Self::mont_mul(&self.0, &one)
    }

    pub const fn from_u64_const(v: u64) -> Self {
        let mut limbs = [0u64; N];
        limbs[0] = v;
        match Self::from_canonical(limbs) {
            Some(x) => x,
            None => Self::ZERO,
        }
    }

    pub const fn mul_const(self, rhs: Self) -> Self {
        Self::raw(Self::mul_words(&self.0, &rhs.0))
    }

    #[inline(always)]
    fn mul_rt(self, rhs: Self) -> Self {
        Self::raw(Self::mul_words_rt(&self.0, &rhs.0))
    }

    #[inline(always)]
    pub const fn add_const(self, rhs: Self) -> Self {
        let mut out = [0u64; N];
        let mut carry = 0u64;
        let mut i = 0;
        while i < N {
            let (s, c) = adc(self.0[i], rhs.0[i], carry);
            out[i] = s;
            carry = c;
            i += 1;
        }
        // Subtract `p` unless that borrows past the sum's carry; selected by a mask, since a branch
        // on random elements is mispredicted half the time.
        let (d, borrow) = sub_limbs(&out, &P::MODULUS);
        let keep = 0u64.wrapping_sub((borrow >> 63) & (1 - carry));
        let mut i = 0;
        while i < N {
            out[i] = (out[i] & keep) | (d[i] & !keep);
            i += 1;
        }
        Self::raw(out)
    }

    #[inline(always)]
    pub const fn sub_const(self, rhs: Self) -> Self {
        let (d, borrow) = sub_limbs(&self.0, &rhs.0);
        // Add `p` masked by the borrow (no branch, as in `add_const`).
        let mask = 0u64.wrapping_sub(borrow >> 63);
        let mut out = [0u64; N];
        let mut carry = 0u64;
        let mut i = 0;
        while i < N {
            let (s, c) = adc(d[i], P::MODULUS[i] & mask, carry);
            out[i] = s;
            carry = c;
            i += 1;
        }
        Self::raw(out)
    }

    pub const fn is_zero_const(self) -> bool {
        let mut i = 0;
        while i < N {
            if self.0[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    /// `self^e` for an `N`-limb little-endian exponent, in const context.
    pub const fn pow_const(self, exp: &[u64; N]) -> Self {
        let mut acc = Self::ONE;
        let mut i = 64 * N;
        while i > 0 {
            i -= 1;
            acc = acc.mul_const(acc);
            if (exp[i / 64] >> (i % 64)) & 1 == 1 {
                acc = acc.mul_const(self);
            }
        }
        acc
    }

    /// `self^e` for a little-endian exponent.
    pub fn pow_limbs(self, exp: &[u64]) -> Self {
        let mut acc = Self::ONE;
        for i in (0..exp.len() * 64).rev() {
            acc = acc.mul_rt(acc);
            if (exp[i / 64] >> (i % 64)) & 1 == 1 {
                acc = acc.mul_rt(self);
            }
        }
        acc
    }

    /// `p - 2`, `(p - 1) / 2`.
    fn modulus_minus(k: u64) -> [u64; N] {
        let mut kk = [0u64; N];
        kk[0] = k;
        sub_limbs(&P::MODULUS, &kk).0
    }

    /// `1` if a nonzero square, `-1` if a non-square, `0` for zero: the Jacobi symbol by the binary
    /// algorithm (shifts and subtractions, no exponentiation).
    pub fn legendre(self) -> i32 {
        let mut a = self.to_canonical();
        let mut n = P::MODULUS;
        let mut t = 1i32;
        let is_zero = |x: &[u64; N]| x.iter().all(|&l| l == 0);
        while !is_zero(&a) {
            while a[0] & 1 == 0 {
                shr1(&mut a);
                if matches!(n[0] & 7, 3 | 5) {
                    t = -t;
                }
            }
            if !limbs_ge_n(&a, &n) {
                core::mem::swap(&mut a, &mut n);
                if a[0] & 3 == 3 && n[0] & 3 == 3 {
                    t = -t;
                }
            }
            a = sub_limbs(&a, &n).0;
        }
        let mut one = [0u64; N];
        one[0] = 1;
        if n == one { t } else { 0 }
    }

    /// A square root (Tonelli–Shanks), `None` for non-squares.
    pub fn sqrt(self) -> Option<Self> {
        if self.is_zero_const() {
            return Some(Self::ZERO);
        }
        if self.legendre() != 1 {
            return None;
        }
        // p - 1 = q 2^s, q odd.
        let mut q = Self::modulus_minus(1);
        let mut s = 0u32;
        while q[0] & 1 == 0 {
            shr1(&mut q);
            s += 1;
        }
        let mut z = Self::from_u64_const(2);
        while z.legendre() != -1 {
            z = z.add_const(Self::ONE);
        }
        let mut c = z.pow_limbs(&q);
        let mut q1 = q;
        add_small(&mut q1, 1);
        shr1(&mut q1);
        let mut x = self.pow_limbs(&q1);
        let mut t = self.pow_limbs(&q);
        let mut m = s;
        while t != Self::ONE {
            let mut i = 0u32;
            let mut tt = t;
            while tt != Self::ONE {
                tt = tt.mul_const(tt);
                i += 1;
            }
            let mut b = c;
            for _ in 0..(m - i - 1) {
                b = b.mul_const(b);
            }
            x = x.mul_const(b);
            c = b.mul_const(b);
            t = t.mul_const(c);
            m = i;
        }
        Some(x)
    }

    /// Whether the canonical integer value is odd.
    pub fn is_odd(self) -> bool {
        self.to_canonical()[0] & 1 == 1
    }
}

fn shr1<const N: usize>(x: &mut [u64; N]) {
    for i in 0..N {
        let hi = if i + 1 < N { x[i + 1] & 1 } else { 0 };
        x[i] = (x[i] >> 1) | (hi << 63);
    }
}

fn add_small<const N: usize>(x: &mut [u64; N], v: u64) {
    let mut carry = v;
    for limb in x.iter_mut() {
        let (s, c) = adc(*limb, carry, 0);
        *limb = s;
        carry = c;
        if carry == 0 {
            break;
        }
    }
}

impl<const N: usize, P: MontParams<N>> fmt::Debug for MontFp<N, P> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let c = self.to_canonical();
        write!(f, "0x")?;
        for limb in c.iter().rev() {
            write!(f, "{limb:016x}")?;
        }
        Ok(())
    }
}

impl<const N: usize, P: MontParams<N>> Add for MontFp<N, P> {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_const(rhs)
    }
}
impl<const N: usize, P: MontParams<N>> Sub for MontFp<N, P> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_const(rhs)
    }
}
impl<const N: usize, P: MontParams<N>> Neg for MontFp<N, P> {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self::ZERO.sub_const(self)
    }
}
impl<const N: usize, P: MontParams<N>> Mul for MontFp<N, P> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        crate::op_count::mul();
        self.mul_rt(rhs)
    }
}
impl<const N: usize, P: MontParams<N>> AddAssign for MontFp<N, P> {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl<const N: usize, P: MontParams<N>> SubAssign for MontFp<N, P> {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl<const N: usize, P: MontParams<N>> MulAssign for MontFp<N, P> {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl<const N: usize, P: MontParams<N>> MontFp<N, P> {
    fn sample_limbs(mut next: impl FnMut() -> u64) -> Self {
        let top_bits = P::MODULUS_BITS as usize - 64 * (N - 1);
        let mask = if top_bits >= 64 { u64::MAX } else { (1u64 << top_bits) - 1 };
        loop {
            let mut limbs = [0u64; N];
            for limb in limbs.iter_mut() {
                *limb = next();
            }
            limbs[N - 1] &= mask;
            if let Some(x) = Self::from_canonical(limbs) {
                return x;
            }
        }
    }
}

impl<const N: usize, P: MontParams<N>> PrimeField for MontFp<N, P> {
    const ZERO: Self = Self::ZERO;
    const ONE: Self = Self::ONE;
    const NEG_ONE: Self = Self::ZERO.sub_const(Self::ONE);
    const INV2: Self = {
        // (p + 1) / 2 as a canonical integer, then into Montgomery form.
        let mut h = [0u64; N];
        let mut carry = 1u64;
        let mut i = 0;
        while i < N {
            let (s, c) = adc(P::MODULUS[i], carry, 0);
            h[i] = s;
            carry = c;
            i += 1;
        }
        let mut out = [0u64; N];
        let mut i = 0;
        while i < N {
            let hi = if i + 1 < N { h[i + 1] & 1 } else { carry };
            out[i] = (h[i] >> 1) | (hi << 63);
            i += 1;
        }
        match Self::from_canonical(out) {
            Some(x) => x,
            None => Self::ZERO,
        }
    };
    const INV6: Self = match Self::from_canonical(inv_small(&P::MODULUS, 6)) {
        Some(x) => x,
        None => Self::ZERO,
    };
    const INV_FACT: [Self; 16] = {
        let mut fact = Self::ONE;
        let mut k = 1;
        while k <= 15 {
            fact = fact.mul_const(Self::from_u64_const(k as u64));
            k += 1;
        }
        let mut out = [Self::ZERO; 16];
        out[15] = fact.pow_const(&sub_limbs(&P::MODULUS, &{
            let mut two = [0u64; N];
            two[0] = 2;
            two
        }).0);
        let mut k = 15;
        while k > 0 {
            out[k - 1] = out[k].mul_const(Self::from_u64_const(k as u64));
            k -= 1;
        }
        out
    };
    const BYTES: usize = (P::MODULUS_BITS as usize).div_ceil(8);
    const MODULUS_BITS: u32 = P::MODULUS_BITS;
    type WideAcc = Self;

    #[inline(always)]
    fn from_u64(v: u64) -> Self {
        Self::from_u64_const(v)
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        self.is_zero_const()
    }
    #[inline(always)]
    fn square(self) -> Self {
        crate::op_count::mul();
        self.mul_rt(self)
    }
    #[inline(always)]
    fn double(self) -> Self {
        self.add_const(self)
    }
    fn inverse(self) -> Self {
        if self.is_zero_const() {
            return Self::ZERO;
        }
        crate::op_count::mul();
        self.pow_limbs(&Self::modulus_minus(2))
    }
    fn write_le(self, out: &mut [u8]) {
        let c = if Self::VALUE {
            self.0
        } else {
            let mut one = [0u64; N];
            one[0] = 1;
            Self::mul_words_rt(&self.0, &one)
        };
        for (w, dst) in c.iter().zip(out[..<Self as PrimeField>::BYTES].chunks_mut(8)) {
            dst.copy_from_slice(&w.to_le_bytes()[..dst.len()]);
        }
    }
    fn read_le(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < <Self as PrimeField>::BYTES {
            return None;
        }
        let mut limbs = [0u64; N];
        for (i, &b) in bytes[..<Self as PrimeField>::BYTES].iter().enumerate() {
            limbs[i / 8] |= (b as u64) << (8 * (i % 8));
        }
        Self::from_canonical(limbs)
    }
    fn sample_transcript(t: &mut Transcript) -> Self {
        let _purpose = crate::op_count::enter(crate::op_count::Purpose::Challenge);
        crate::op_count::challenge();
        Self::sample_limbs(|| t.next_u64())
    }
    fn sample_rng(rng: &mut XofRng) -> Self {
        Self::sample_limbs(|| rng.next_u64())
    }
    #[inline(always)]
    fn wide_zero() -> Self {
        Self::ZERO
    }
    #[inline(always)]
    fn wide_add_prod(acc: &mut Self, a: Self, b: Self) {
        *acc += a * b;
    }
    #[inline(always)]
    fn wide_merge(dst: &mut Self, src: &Self) {
        *dst += *src;
    }
    #[inline(always)]
    fn wide_reduce(acc: Self) -> Self {
        acc
    }
    fn domain(log_size: usize) -> &'static FoldDomain<Self> {
        cached_ecfft_domain::<N, P>(log_size)
    }
    fn fold_depth(log_size: usize) -> usize {
        log_size.min(P::ECFFT.map_or(0, |raw| raw.log_order))
    }
    fn path_twiddles(log_size: usize, queries: &[(usize, Vec<(usize, usize)>)]) -> PathTwiddles<Self> {
        crate::ecfft::path_twiddles(&Self::ecfft_params(), log_size, queries)
    }
    #[cfg(target_arch = "x86_64")]
    #[inline]
    fn lanes() -> Option<&'static crate::lanes::Lanes> {
        if Self::VALUE && N == 4 { crate::lanes::kernels(P::MODULUS_SLICE) } else { None }
    }
    fn device_field() -> Option<DeviceField> {
        Some(DeviceField { name: P::NAME, modulus: P::MODULUS_SLICE })
    }
    fn device_words(vals: &[Self]) -> Option<&[u64]> {
        // SAFETY: `MontFp` is `repr(transparent)` over `[u64; N]` (its other field is a ZST).
        Some(unsafe { core::slice::from_raw_parts(vals.as_ptr().cast::<u64>(), vals.len() * N) })
    }
    fn device_domain(log_size: usize) -> Option<&'static EcfftWords> {
        use std::any::TypeId;
        use std::collections::HashMap;
        use std::sync::{Mutex, OnceLock};
        static CACHE: OnceLock<Mutex<HashMap<(TypeId, usize), &'static EcfftWords>>> = OnceLock::new();
        P::ECFFT?;
        let cache = CACHE.get_or_init(|| Mutex::new(HashMap::new()));
        let key = (TypeId::of::<P>(), log_size);
        if let Some(&w) = cache.lock().unwrap().get(&key) {
            return Some(w);
        }
        let plan = crate::ecfft::device_plan(&Self::ecfft_params(), log_size);
        let words = |v: Vec<Self>| -> Vec<u64> { v.iter().flat_map(|x| x.0).collect() };
        let w: &'static EcfftWords = Box::leak(Box::new(EcfftWords {
            layers: plan.layers,
            a2: words(vec![plan.a2]),
            steps: words(plan.steps.iter().flat_map(|&(x, y)| [x, y]).collect()),
            offsets: words(plan.offsets.iter().flat_map(|&(x, y)| [x, y]).collect()),
            isos: words(plan.isos.iter().flat_map(|&(a, b, c)| [a, b, c]).collect()),
        }));
        Some(*cache.lock().unwrap().entry(key).or_insert(w))
    }
    fn from_device_words(words: &[u64]) -> Option<Vec<Self>> {
        if !words.len().is_multiple_of(N) {
            return None;
        }
        words
            .chunks_exact(N)
            .map(|c| {
                let limbs: [u64; N] = c.try_into().expect("N limbs");
                (!limbs_ge_n(&limbs, &P::MODULUS)).then_some(Self::raw(limbs))
            })
            .collect()
    }
}

/// A base field used as its own scalar field.
macro_rules! base_scalar_body {
    () => {
        type Base = Self;
        const ZERO: Self = <Self as PrimeField>::ZERO;
        const ONE: Self = <Self as PrimeField>::ONE;
        const BYTES: usize = <Self as PrimeField>::BYTES;
        const BASE_SLOTS: usize = 1;
        type WideAcc = <Self as PrimeField>::WideAcc;

        #[inline(always)]
        fn from_base(x: Self) -> Self {
            x
        }
        #[inline(always)]
        fn mul_base(self, x: Self) -> Self {
            self * x
        }
        #[inline(always)]
        fn square(self) -> Self {
            <Self as PrimeField>::square(self)
        }
        #[inline]
        fn inverse(self) -> Self {
            <Self as PrimeField>::inverse(self)
        }
        #[inline(always)]
        fn is_zero(self) -> bool {
            <Self as PrimeField>::is_zero(self)
        }
        #[inline(always)]
        fn double(self) -> Self {
            <Self as PrimeField>::double(self)
        }
        #[inline(always)]
        fn wide_zero() -> Self::WideAcc {
            <Self as PrimeField>::wide_zero()
        }
        #[inline(always)]
        fn wide_add_prod(acc: &mut Self::WideAcc, a: Self, b: Self) {
            <Self as PrimeField>::wide_add_prod(acc, a, b)
        }
        #[inline(always)]
        fn wide_add_prod_base(acc: &mut Self::WideAcc, a: Self, b: Self) {
            <Self as PrimeField>::wide_add_prod(acc, a, b)
        }
        #[inline(always)]
        fn wide_merge(dst: &mut Self::WideAcc, src: &Self::WideAcc) {
            <Self as PrimeField>::wide_merge(dst, src)
        }
        #[inline(always)]
        fn wide_reduce(acc: Self::WideAcc) -> Self {
            <Self as PrimeField>::wide_reduce(acc)
        }
        #[inline(always)]
        fn write_base_slots(self, dst: &mut [Self]) {
            dst[0] = self;
        }
        #[inline(always)]
        fn from_base_slots(slots: &[Self]) -> Self {
            slots[0]
        }
        #[inline(always)]
        fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
            weights[slot] += weight;
        }
        fn append_bytes(&self, out: &mut Vec<u8>) {
            let at = out.len();
            out.resize(at + <Self as PrimeField>::BYTES, 0);
            self.write_le(&mut out[at..]);
        }
        fn read_bytes(input: &mut &[u8]) -> Option<Self> {
            let n = <Self as PrimeField>::BYTES;
            if input.len() < n {
                return None;
            }
            let v = Self::read_le(&input[..n])?;
            *input = &input[n..];
            Some(v)
        }
        fn sample_transcript(t: &mut Transcript) -> Self {
            <Self as PrimeField>::sample_transcript(t)
        }
        fn sample_rng(rng: &mut XofRng) -> Self {
            <Self as PrimeField>::sample_rng(rng)
        }
    };
}

impl<const N: usize, P: MontParams<N>> Scalar for MontFp<N, P> {
    base_scalar_body!();
}

// ------------------------------------------------------------------------------------------------
// Quadratic extensions `F_p[i] / (i^2 - nr)`
// ------------------------------------------------------------------------------------------------

/// A base field with a fixed quadratic non-residue.
pub trait HasExt2: PrimeField + Scalar<Base = Self> {
    /// The non-residue `nr` with `i^2 = nr`.
    const NR: Self;
}

impl<const N: usize, P: MontParams<N>> HasExt2 for MontFp<N, P> {
    const NR: Self = if P::EXT2_NR >= 0 {
        Self::from_u64_const(P::EXT2_NR as u64)
    } else {
        Self::ZERO.sub_const(Self::from_u64_const(P::EXT2_NR.unsigned_abs()))
    };
}

/// `c0 + c1 i` with `i^2 = B::NR`; in memory `c0` then `c1` ([`crate::slices`] reads them so).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
#[repr(C)]
pub struct Ext2<B: HasExt2> {
    pub c0: B,
    pub c1: B,
}

impl<B: HasExt2> fmt::Debug for Ext2<B> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "({:?} + {:?} i)", self.c0, self.c1)
    }
}

impl<B: HasExt2> Add for Ext2<B> {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self { c0: self.c0 + rhs.c0, c1: self.c1 + rhs.c1 }
    }
}
impl<B: HasExt2> Sub for Ext2<B> {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        Self { c0: self.c0 - rhs.c0, c1: self.c1 - rhs.c1 }
    }
}
impl<B: HasExt2> Neg for Ext2<B> {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        Self { c0: -self.c0, c1: -self.c1 }
    }
}
impl<B: HasExt2> Mul for Ext2<B> {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let a = self.c0 * rhs.c0;
        let b = self.c1 * rhs.c1;
        let c = (self.c0 + self.c1) * (rhs.c0 + rhs.c1);
        Self { c0: a + B::NR * b, c1: c - a - b }
    }
}
impl<B: HasExt2> AddAssign for Ext2<B> {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}
impl<B: HasExt2> SubAssign for Ext2<B> {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}
impl<B: HasExt2> MulAssign for Ext2<B> {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl<B: HasExt2> Scalar for Ext2<B> {
    type Base = B;
    const ZERO: Self = Self { c0: <B as PrimeField>::ZERO, c1: <B as PrimeField>::ZERO };
    const ONE: Self = Self { c0: <B as PrimeField>::ONE, c1: <B as PrimeField>::ZERO };
    const BYTES: usize = 2 * <B as PrimeField>::BYTES;
    const BASE_SLOTS: usize = 2;
    type WideAcc = Self;

    #[inline(always)]
    fn from_base(x: B) -> Self {
        Self { c0: x, c1: <B as PrimeField>::ZERO }
    }
    #[inline(always)]
    fn mul_base(self, x: B) -> Self {
        Self { c0: self.c0 * x, c1: self.c1 * x }
    }
    #[inline(always)]
    fn square(self) -> Self {
        self * self
    }
    fn inverse(self) -> Self {
        // (c0 - c1 i) / (c0^2 - nr c1^2)
        let norm = PrimeField::square(self.c0) - B::NR * PrimeField::square(self.c1);
        let inv = PrimeField::inverse(norm);
        Self { c0: self.c0 * inv, c1: -(self.c1 * inv) }
    }
    #[inline(always)]
    fn is_zero(self) -> bool {
        PrimeField::is_zero(self.c0) && PrimeField::is_zero(self.c1)
    }
    #[inline(always)]
    fn double(self) -> Self {
        self + self
    }
    #[inline(always)]
    fn wide_zero() -> Self {
        <Self as Scalar>::ZERO
    }
    #[inline(always)]
    fn wide_add_prod(acc: &mut Self, a: Self, b: Self) {
        *acc += a * b;
    }
    #[inline(always)]
    fn wide_add_prod_base(acc: &mut Self, a: Self, b: B) {
        *acc += a.mul_base(b);
    }
    #[inline(always)]
    fn wide_merge(dst: &mut Self, src: &Self) {
        *dst += *src;
    }
    #[inline(always)]
    fn wide_reduce(acc: Self) -> Self {
        acc
    }
    #[inline(always)]
    fn write_base_slots(self, dst: &mut [B]) {
        dst[0] = self.c0;
        dst[1] = self.c1;
    }
    #[inline(always)]
    fn from_base_slots(slots: &[B]) -> Self {
        Self { c0: slots[0], c1: slots[1] }
    }
    #[inline(always)]
    fn add_slot_weight(weight: Self, slot: usize, weights: &mut [Self]) {
        // A scalar stored as two base slots `(c0, c1)` contributes `w c0 + (w i) c1`.
        weights[slot] += weight;
        weights[slot + 1] += weight * Self { c0: <B as PrimeField>::ZERO, c1: <B as PrimeField>::ONE };
    }
    fn append_bytes(&self, out: &mut Vec<u8>) {
        let at = out.len();
        out.resize(at + 2 * <B as PrimeField>::BYTES, 0);
        self.c0.write_le(&mut out[at..]);
        self.c1.write_le(&mut out[at + <B as PrimeField>::BYTES..]);
    }
    fn read_bytes(input: &mut &[u8]) -> Option<Self> {
        let n = <B as PrimeField>::BYTES;
        if input.len() < 2 * n {
            return None;
        }
        let c0 = <B as PrimeField>::read_le(&input[..n])?;
        let c1 = <B as PrimeField>::read_le(&input[n..2 * n])?;
        *input = &input[2 * n..];
        Some(Self { c0, c1 })
    }
    fn sample_transcript(t: &mut Transcript) -> Self {
        let c0 = <B as PrimeField>::sample_transcript(t);
        let c1 = <B as PrimeField>::sample_transcript(t);
        Self { c0, c1 }
    }
    fn sample_rng(rng: &mut XofRng) -> Self {
        let c0 = <B as PrimeField>::sample_rng(rng);
        let c1 = <B as PrimeField>::sample_rng(rng);
        Self { c0, c1 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fields::{PBls381, P25519, PSecp256k1};

    /// `x y mod p` on canonical limbs by double-and-add, from modular addition alone.
    fn mul_by_addition<const N: usize, P: MontParams<N>>(x: [u64; N], y: [u64; N]) -> [u64; N] {
        let (x, mut r) = (MontFp::<N, P>::raw(x), MontFp::<N, P>::ZERO);
        for k in (0..64 * N).rev() {
            r = r + r;
            if (y[k / 64] >> (k % 64)) & 1 == 1 {
                r = r + x;
            }
        }
        r.0
    }

    /// The Montgomery product agrees with the integer product modulo `p` (computed by modular
    /// addition only) at `0`, `1`, `p - 1`, `p - 2`, powers of two and random elements.
    fn mont_mul_is_the_product_mod_p<const N: usize, P: MontParams<N>>() {
        let p = P::MODULUS;
        let mut one = [0u64; N];
        one[0] = 1;
        let less = |k: u64| sub_limbs(&p, &one.map(|l| l * k)).0;
        let mut vals: Vec<[u64; N]> = vec![[0; N], one, less(1), less(2)];
        for k in [1, 63, 64, 64 * N as u32 - 65, P::MODULUS_BITS - 1] {
            let mut v = [0u64; N];
            v[(k / 64) as usize] = 1 << (k % 64);
            if !limbs_ge_n(&v, &p) {
                vals.push(v);
            }
        }
        let mut rng = dsig_field::rng::XofRng::from_seed([0x6d; 32]);
        vals.extend((0..48).map(|_| <MontFp<N, P> as PrimeField>::sample_rng(&mut rng).to_canonical()));
        for &x in &vals {
            for &y in &vals {
                let got = (MontFp::<N, P>::from_canonical(x).unwrap() * MontFp::<N, P>::from_canonical(y).unwrap()).to_canonical();
                assert_eq!(got, mul_by_addition::<N, P>(x, y), "{} {x:x?} {y:x?}", P::NAME);
            }
        }
    }

    /// The run-time product (BMI2+ADX for BLS12-381 where the CPU has them) equals the generic
    /// CIOS loop on the extremes and on 2^17 random pairs.
    #[test]
    fn run_time_product_is_the_generic_product() {
        type F = MontFp<6, PBls381>;
        let mut rng = dsig_field::rng::XofRng::from_seed([0x5a; 32]);
        let p = PBls381::MODULUS;
        let less = |k: u64| F::raw(sub_limbs(&p, &[k, 0, 0, 0, 0, 0]).0);
        let mut vals = vec![F::ZERO, F::raw([1, 0, 0, 0, 0, 0]), less(1), less(2), F::ONE];
        vals.extend((0..1 << 9).map(|_| <F as PrimeField>::sample_rng(&mut rng)));
        for &x in &vals {
            for &y in &vals {
                assert_eq!(F::mul_words_rt(&x.0, &y.0), F::mont_mul(&x.0, &y.0), "{x:?} {y:?}");
            }
        }
    }

    /// The value-form product of `2^255 - 19` and secp256k1's prime equals the generic CIOS
    /// product taken back to values (`mont(mont(a, b), R^2) = a b`) on every pair of the
    /// extremes (`0`, `1`, `2`, `p - 1`, `p - 2`, `p - 2^33`, words with all low limbs set, a lone
    /// top limb) and on 2^18 random pairs, and its output is canonical.
    fn value_product_is_the_generic_product<P: MontParams<4>>() {
        type F<P> = MontFp<4, P>;
        assert_eq!(P::FORM, Form::Value);
        let p = P::MODULUS;
        let less = |k: u64| sub_limbs(&p, &[k, 0, 0, 0]).0;
        let top = p[3];
        let mut vals: Vec<[u64; 4]> = vec![
            [0; 4],
            [1, 0, 0, 0],
            [2, 0, 0, 0],
            less(1),
            less(2),
            less(1 << 33),
            [u64::MAX, u64::MAX, u64::MAX, top >> 1],
            [0, 0, 0, top],
            [u64::MAX, 0, 0, 0],
            [0, u64::MAX, u64::MAX, top - 1],
        ];
        let mut rng = dsig_field::rng::XofRng::from_seed([0x4c; 32]);
        vals.extend((0..64).map(|_| <F<P> as PrimeField>::sample_rng(&mut rng).0));
        let check = |a: &[u64; 4], b: &[u64; 4]| {
            let got = F::<P>::value_mul(a, b);
            assert!(!limbs_ge_n(&got, &p), "{} {a:x?} {b:x?}: not canonical", P::NAME);
            assert_eq!(got, F::<P>::mont_mul(&F::<P>::mont_mul(a, b), &P::R2), "{} {a:x?} {b:x?}", P::NAME);
            assert_eq!(F::<P>::mul_words_rt(a, b), got);
        };
        for a in &vals {
            for b in &vals {
                check(a, b);
            }
        }
        for _ in 0..1 << 18 {
            let (a, b) = (<F<P> as PrimeField>::sample_rng(&mut rng).0, <F<P> as PrimeField>::sample_rng(&mut rng).0);
            check(&a, &b);
        }
    }

    #[test]
    fn value_products_are_the_generic_product() {
        assert_eq!(MontFp::<4, P25519>::VALUE_E, 19);
        assert_eq!(MontFp::<4, PSecp256k1>::VALUE_E, (1 << 32) + 977);
        value_product_is_the_generic_product::<P25519>();
        value_product_is_the_generic_product::<PSecp256k1>();
    }

    #[test]
    fn montgomery_product_is_the_integer_product_mod_p() {
        mont_mul_is_the_product_mod_p::<6, PBls381>();
        mont_mul_is_the_product_mod_p::<4, P25519>();
        mont_mul_is_the_product_mod_p::<4, PSecp256k1>();
    }
}
