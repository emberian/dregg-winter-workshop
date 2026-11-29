//! Carryless 64x64 -> 128-bit multiplication over `GF(2)[X]`.

/// Branch-free portable carryless multiplication over `GF(2)[X]`, processing 4-bit slices
/// (`b` bits `k, k+4, ..., k+60` have non-overlapping 64-bit products when `a` is masked
/// or accumulated across the 4 residue classes modulo 4).
#[inline(always)]
pub const fn clmul_portable(a: u64, b: u64) -> u128 {
    let a128 = a as u128;
    let mut acc = 0u128;
    let mut i = 0u32;
    while i < 64 {
        let bit = (b >> i) & 1;
        let mask = 0u128.wrapping_sub(bit as u128);
        acc ^= (a128 & mask) << i;
        i += 1;
    }
    acc
}

/// Portable carryless multiplication with a 4-bit window: a table of `a * u` for the sixteen
/// polynomials `u` of degree below 4, then one table lookup, shift and XOR per nibble of `b`.
/// About eight times fewer operations than [`clmul_portable`], and still branch-free in `b`.
#[inline]
pub fn clmul_window(a: u64, b: u64) -> u128 {
    let a = a as u128;
    let mut tab = [0u128; 16];
    tab[1] = a;
    tab[2] = a << 1;
    tab[3] = tab[2] ^ a;
    tab[4] = a << 2;
    tab[5] = tab[4] ^ a;
    tab[6] = tab[4] ^ tab[2];
    tab[7] = tab[6] ^ a;
    tab[8] = a << 3;
    for u in 9..16 {
        tab[u] = tab[8] ^ tab[u - 8];
    }
    let mut acc = 0u128;
    for i in 0..16 {
        acc ^= tab[((b >> (4 * i)) & 15) as usize] << (4 * i);
    }
    acc
}

/// Which implementation [`clmul_u64`] uses in this process.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Backend {
    /// The instruction is enabled at compile time and inlined.
    Inline,
    /// The instruction was found at run time; each product is a call into a function compiled
    /// with the feature enabled. Building with `-C target-feature=+pclmulqdq` (x86) or `+aes`
    /// (aarch64), or `-C target-cpu=native`, gives [`Backend::Inline`].
    Detected,
    /// No instruction: [`clmul_window`].
    Portable,
}

#[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
#[inline(always)]
fn clmul_hw_inline(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x, _mm_storeu_si128};
    // SAFETY: `target_feature = "pclmulqdq"` (which implies SSE2) is enabled for this build, and
    // `out` is 16 writable bytes (`_mm_storeu_si128` has no alignment requirement).
    unsafe {
        let prod = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64));
        let mut out = 0u128;
        _mm_storeu_si128((&raw mut out).cast(), prod);
        out
    }
}

#[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
#[inline(always)]
fn clmul_hw_inline(a: u64, b: u64) -> u128 {
    // SAFETY: `target_feature = "aes"` enables `PMULL` (`vmull_p64`) for this build.
    unsafe { core::arch::aarch64::vmull_p64(a, b) }
}

/// # Safety
/// The CPU must support `PCLMULQDQ`.
#[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
#[target_feature(enable = "pclmulqdq")]
unsafe fn clmul_x86(a: u64, b: u64) -> u128 {
    use core::arch::x86_64::{_mm_clmulepi64_si128, _mm_set_epi64x, _mm_storeu_si128};
    let prod = _mm_clmulepi64_si128::<0x00>(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64));
    let mut out = 0u128;
    // SAFETY: `out` is 16 writable bytes; `_mm_storeu_si128` has no alignment requirement.
    unsafe { _mm_storeu_si128((&raw mut out).cast(), prod) };
    out
}

/// # Safety
/// The CPU must support `PMULL` (the `aes` feature).
#[cfg(all(target_arch = "aarch64", not(target_feature = "aes")))]
#[target_feature(enable = "aes")]
unsafe fn clmul_arm(a: u64, b: u64) -> u128 {
    core::arch::aarch64::vmull_p64(a, b)
}

#[cfg(any(
    all(target_arch = "x86_64", not(target_feature = "pclmulqdq")),
    all(target_arch = "aarch64", not(target_feature = "aes"))
))]
#[inline(always)]
fn detected() -> bool {
    #[cfg(target_arch = "x86_64")]
    return std::arch::is_x86_feature_detected!("pclmulqdq");
    // `vmull_p64` is `PMULL`, which Linux reports separately from `AES` (`HWCAP_PMULL`).
    #[cfg(target_arch = "aarch64")]
    return std::arch::is_aarch64_feature_detected!("aes") && std::arch::is_aarch64_feature_detected!("pmull");
}

/// The implementation [`clmul_u64`] uses.
pub fn backend() -> Backend {
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    ))]
    return Backend::Inline;
    #[cfg(any(
        all(target_arch = "x86_64", not(target_feature = "pclmulqdq")),
        all(target_arch = "aarch64", not(target_feature = "aes"))
    ))]
    return if detected() { Backend::Detected } else { Backend::Portable };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return Backend::Portable;
}

/// Carryless `64 x 64 -> 128` multiplication: `PCLMULQDQ` on `x86_64`, `PMULL` on `aarch64`.
///
/// The instruction is used inline when the build enables it, and otherwise found at run time
/// ([`backend`]). Without run-time detection, a default `x86_64` build (whose baseline lacks
/// `pclmulqdq`) would use the software product for every field multiplication, about two orders
/// of magnitude slower.
#[inline(always)]
pub fn clmul_u64(a: u64, b: u64) -> u128 {
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 1);
    #[cfg(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    ))]
    return clmul_hw_inline(a, b);
    #[cfg(all(target_arch = "x86_64", not(target_feature = "pclmulqdq")))]
    return if detected() {
        // SAFETY: `detected` checked that the CPU supports `PCLMULQDQ`.
        unsafe { clmul_x86(a, b) }
    } else {
        clmul_window(a, b)
    };
    #[cfg(all(target_arch = "aarch64", not(target_feature = "aes")))]
    return if detected() {
        // SAFETY: `detected` checked that the CPU supports `PMULL`.
        unsafe { clmul_arm(a, b) }
    } else {
        clmul_window(a, b)
    };
    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    return clmul_window(a, b);
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn hardware_matches_portable_clmul() {
        let edges = [0u64, 1, 2, 3, u64::MAX, 1 << 63, 0x8000_0000_0000_0001];
        for &a in &edges {
            for &b in &edges {
                assert_eq!(clmul_u64(a, b), clmul_portable(a, b));
                assert_eq!(clmul_window(a, b), clmul_portable(a, b));
            }
        }
        let mut rng = SplitMix64::new(101);
        for _ in 0..50_000 {
            let (a, b) = (rng.next_u64(), rng.next_u64());
            assert_eq!(clmul_u64(a, b), clmul_portable(a, b));
            assert_eq!(clmul_u64(a, b), clmul_u64(b, a));
            assert_eq!(clmul_window(a, b), clmul_portable(a, b));
        }
    }
}
