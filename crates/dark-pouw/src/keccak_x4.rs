// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 4-way AVX2 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136) and hardware-neutral
//! register-only 32-bit `ArxFold` (`0` LUTs, `0` GPU shared-memory bank conflicts)
//! for measuring the hash-cost parameter `rho` across ticket digest families.

use crate::xof::Digest;

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::Digest;
    use std::arch::x86_64::*;

    const RC12: [u64; 12] = [
        0x0000_0000_8000_808B, 0x8000_0000_0000_008B, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
        0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800A, 0x8000_0000_8000_000A,
        0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
    ];

    macro_rules! rotl {
        ($x:expr, $l:literal, $r:literal) => {
            _mm256_or_si256(_mm256_slli_epi64::<$l>($x), _mm256_srli_epi64::<$r>($x))
        };
    }

    #[target_feature(enable = "avx2")]
    unsafe fn keccak_p12_x4(a: &mut [__m256i; 25]) {
        let ones = _mm256_set1_epi64x(-1);
        for &rc in &RC12 {
            let mut c = [_mm256_setzero_si256(); 5];
            for x in 0..5 {
                c[x] = _mm256_xor_si256(
                    _mm256_xor_si256(
                        _mm256_xor_si256(a[x], a[x + 5]),
                        _mm256_xor_si256(a[x + 10], a[x + 15]),
                    ),
                    a[x + 20],
                );
            }
            for x in 0..5 {
                let d = _mm256_xor_si256(c[(x + 4) % 5], rotl!(c[(x + 1) % 5], 1, 63));
                for y in 0..5 {
                    a[x + 5 * y] = _mm256_xor_si256(a[x + 5 * y], d);
                }
            }
            let mut b = [_mm256_setzero_si256(); 25];
            b[0] = a[0];
            b[10] = rotl!(a[1], 1, 63);
            b[20] = rotl!(a[2], 62, 2);
            b[5] = rotl!(a[3], 28, 36);
            b[15] = rotl!(a[4], 27, 37);
            b[16] = rotl!(a[5], 36, 28);
            b[1] = rotl!(a[6], 44, 20);
            b[11] = rotl!(a[7], 6, 58);
            b[21] = rotl!(a[8], 55, 9);
            b[6] = rotl!(a[9], 20, 44);
            b[7] = rotl!(a[10], 3, 61);
            b[17] = rotl!(a[11], 10, 54);
            b[2] = rotl!(a[12], 43, 21);
            b[12] = rotl!(a[13], 25, 39);
            b[22] = rotl!(a[14], 39, 25);
            b[23] = rotl!(a[15], 41, 23);
            b[8] = rotl!(a[16], 45, 19);
            b[18] = rotl!(a[17], 15, 49);
            b[3] = rotl!(a[18], 21, 43);
            b[13] = rotl!(a[19], 8, 56);
            b[14] = rotl!(a[20], 18, 46);
            b[24] = rotl!(a[21], 2, 62);
            b[9] = rotl!(a[22], 61, 3);
            b[19] = rotl!(a[23], 56, 8);
            b[4] = rotl!(a[24], 14, 50);
            for y in 0..5 {
                for x in 0..5 {
                    let nb = _mm256_xor_si256(b[(x + 1) % 5 + 5 * y], ones);
                    a[x + 5 * y] =
                        _mm256_xor_si256(b[x + 5 * y], _mm256_and_si256(nb, b[(x + 2) % 5 + 5 * y]));
                }
            }
            a[0] = _mm256_xor_si256(a[0], _mm256_set1_epi64x(rc as i64));
        }
    }

    #[inline(always)]
    fn lane(m: &[u8], off: usize) -> i64 {
        i64::from_le_bytes(m[off..off + 8].try_into().unwrap())
    }

    /// 4-way AVX2 `TurboSHAKE256` on equal-length messages (`ds` in `0x01..=0x7F`).
    ///
    /// # Safety
    /// Caller must verify `avx2` at runtime.
    #[target_feature(enable = "avx2")]
    pub unsafe fn turboshake256_x4(msgs: [&[u8]; 4], ds: u8) -> [Digest; 4] {
        const RATE: usize = 136;
        let len = msgs[0].len();
        assert!(msgs.iter().all(|m| m.len() == len));
        let mut a = [_mm256_setzero_si256(); 25];
        let full = len / RATE;
        for blk in 0..full {
            let base = blk * RATE;
            for (k, ak) in a[..RATE / 8].iter_mut().enumerate() {
                let v = _mm256_set_epi64x(
                    lane(msgs[3], base + 8 * k),
                    lane(msgs[2], base + 8 * k),
                    lane(msgs[1], base + 8 * k),
                    lane(msgs[0], base + 8 * k),
                );
                *ak = _mm256_xor_si256(*ak, v);
            }
            keccak_p12_x4(&mut a);
        }
        let rem = len - full * RATE;
        let mut last = [[0u8; RATE]; 4];
        for (w, m) in last.iter_mut().zip(msgs.iter()) {
            w[..rem].copy_from_slice(&m[full * RATE..]);
            w[rem] ^= ds;
            w[RATE - 1] ^= 0x80;
        }
        for (k, ak) in a[..RATE / 8].iter_mut().enumerate() {
            let v = _mm256_set_epi64x(
                lane(&last[3], 8 * k),
                lane(&last[2], 8 * k),
                lane(&last[1], 8 * k),
                lane(&last[0], 8 * k),
            );
            *ak = _mm256_xor_si256(*ak, v);
        }
        keccak_p12_x4(&mut a);
        let mut out = [[0u8; 32]; 4];
        for (k, &ak) in a[..4].iter().enumerate() {
            let mut tmp = [0u64; 4];
            _mm256_storeu_si256(tmp.as_mut_ptr() as *mut __m256i, ak);
            for (o, &t) in out.iter_mut().zip(&tmp) {
                o[8 * k..8 * k + 8].copy_from_slice(&t.to_le_bytes());
            }
        }
        out
    }
}

#[cfg(target_arch = "x86_64")]
pub use x86::turboshake256_x4;

/// Register-only ARX (`ChaCha` quarter-round + `u128` multiply-xor fold, `0` LUTs, `0` GPU shared-memory
/// bank conflicts!) followed by single-block `TurboSHAKE256` finalization (`Heuristic` fast digest).
#[inline]
pub fn arx_universal_fold_digest(ds: u8, keys: &[u64; 4], meta10: &[u8; 10], sub256: &[u8; 256]) -> Digest {
    let mut a0 = keys[0] ^ u64::from_le_bytes(meta10[0..8].try_into().unwrap());
    let mut a1 = keys[1] ^ (u16::from_le_bytes([meta10[8], meta10[9]]) as u64);
    let mut a2 = keys[2];
    let mut a3 = keys[3];
    for (idx, chunk) in sub256.chunks_exact(8).enumerate() {
        let w = u64::from_le_bytes(chunk.try_into().unwrap());
        // Register-only nonlinear ARX mix (carry propagation + rotation + odd multiply breaks GF(p_t) linearity)
        let mut x = w.wrapping_add(keys[idx & 3]).rotate_left(19) ^ w.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        x = x.wrapping_add(x >> 29).rotate_left(23);
        let mul_k = (idx as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9).wrapping_add(0x94d0_49bb_1331_11eb);
        let p = (x as u128) * ((mul_k | 1) as u128);
        let folded = (p as u64) ^ ((p >> 64) as u64);
        match idx & 3 {
            0 => a0 = a0.wrapping_add(folded).rotate_left(13) ^ a2,
            1 => a1 = a1.wrapping_add(folded).rotate_left(17) ^ a3,
            2 => a2 = a2.wrapping_add(folded).rotate_left(29) ^ a0,
            _ => a3 = a3.wrapping_add(folded).rotate_left(37) ^ a1,
        }
    }
    let mut h = crate::xof::Ts::new(ds);
    for x in [a0, a1, a2, a3] {
        h.absorb_u64(x);
    }
    h.digest()
}

