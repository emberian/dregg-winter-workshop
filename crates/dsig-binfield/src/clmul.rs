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

/// Hardware-accelerated carryless multiplication (`PCLMULQDQ` on `x86_64`, `PMULL` on `aarch64`),
/// falling back to [`clmul_portable`] when target features are unavailable.
#[inline(always)]
pub fn clmul_u64(a: u64, b: u64) -> u128 {
    dsig_field::opcount::count(dsig_field::opcount::Op::Clmul, 1);
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        // SAFETY: `target_feature = "pclmulqdq"` guarantees `_mm_clmulepi64_si128` and SSE2/SSE4.1
        // lane extraction are supported by the target CPU.
        unsafe {
            use core::arch::x86_64::{
                _mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_extract_epi64, _mm_set_epi64x,
            };
            let va = _mm_set_epi64x(0, a as i64);
            let vb = _mm_set_epi64x(0, b as i64);
            let prod = _mm_clmulepi64_si128::<0x00>(va, vb);
            let lo = _mm_cvtsi128_si64(prod) as u64;
            let hi = _mm_extract_epi64::<1>(prod) as u64;
            (lo as u128) | ((hi as u128) << 64)
        }
    }
    #[cfg(all(target_arch = "aarch64", target_feature = "aes"))]
    {
        // SAFETY: `target_feature = "aes"` enables `PMULL` polynomial `vmull_p64` on aarch64.
        unsafe { core::arch::aarch64::vmull_p64(a, b) }
    }
    #[cfg(not(any(
        all(target_arch = "x86_64", target_feature = "pclmulqdq"),
        all(target_arch = "aarch64", target_feature = "aes")
    )))]
    {
        clmul_portable(a, b)
    }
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
            }
        }
        let mut rng = SplitMix64::new(101);
        for _ in 0..50_000 {
            let (a, b) = (rng.next_u64(), rng.next_u64());
            assert_eq!(clmul_u64(a, b), clmul_portable(a, b));
            assert_eq!(clmul_u64(a, b), clmul_u64(b, a));
        }
    }
}
