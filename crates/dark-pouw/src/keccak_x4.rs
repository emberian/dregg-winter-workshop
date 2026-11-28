// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 4-way AVX2 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136, permutation shared with `dark-nonlin`) and hardware-neutral
//! register-only 32-bit `ArxFold` (`0` LUTs, `0` GPU shared-memory bank conflicts)
//! for measuring the hash-cost parameter `rho` across ticket digest families.

use crate::xof::Digest;

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::Digest;
    use dark_nonlin::turboshake::keccak_p1600_12_x4_avx2;

    #[inline(always)]
    fn lane(m: &[u8], off: usize) -> u64 {
        u64::from_le_bytes(m[off..off + 8].try_into().unwrap())
    }

    /// 4-way AVX2 `TurboSHAKE256` on equal-length messages (`ds` in `0x01..=0x7F`), on the 4-way
    /// `Keccak-p[1600, 12]` shared with the `dark-nonlin` DPF expanders.
    ///
    /// # Safety
    /// Caller must verify `avx2` at runtime.
    #[target_feature(enable = "avx2")]
    pub unsafe fn turboshake256_x4(msgs: [&[u8]; 4], ds: u8) -> [Digest; 4] {
        const RATE: usize = 136;
        let len = msgs[0].len();
        assert!(msgs.iter().all(|m| m.len() == len));
        let mut st = [[0u64; 4]; 25];
        let full = len / RATE;
        for blk in 0..full {
            let base = blk * RATE;
            for (k, lane_k) in st[..RATE / 8].iter_mut().enumerate() {
                for (inst, v) in lane_k.iter_mut().enumerate() {
                    *v ^= lane(msgs[inst], base + 8 * k);
                }
            }
            keccak_p1600_12_x4_avx2(&mut st);
        }
        let rem = len - full * RATE;
        let mut last = [[0u8; RATE]; 4];
        for (w, m) in last.iter_mut().zip(msgs.iter()) {
            w[..rem].copy_from_slice(&m[full * RATE..]);
            w[rem] ^= ds;
            w[RATE - 1] ^= 0x80;
        }
        for (k, lane_k) in st[..RATE / 8].iter_mut().enumerate() {
            for (inst, v) in lane_k.iter_mut().enumerate() {
                *v ^= lane(&last[inst], 8 * k);
            }
        }
        keccak_p1600_12_x4_avx2(&mut st);
        let mut out = [[0u8; 32]; 4];
        for (k, lane_k) in st[..4].iter().enumerate() {
            for (o, &t) in out.iter_mut().zip(lane_k) {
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


#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    #[test]
    fn turboshake256_x4_matches_scalar_ts() {
        if !std::is_x86_feature_detected!("avx2") {
            return;
        }
        for len in [0usize, 1, 135, 136, 137, 266, 272, 409] {
            let msgs: Vec<Vec<u8>> = (0..4).map(|k| (0..len).map(|i| (i * 31 + k * 7) as u8).collect()).collect();
            // SAFETY: `avx2` detected above.
            let d4 = unsafe { super::turboshake256_x4([&msgs[0], &msgs[1], &msgs[2], &msgs[3]], crate::xof::ds::TICKET) };
            for (m, d) in msgs.iter().zip(&d4) {
                let mut h = crate::xof::Ts::new(crate::xof::ds::TICKET);
                h.absorb(m);
                assert_eq!(&h.digest(), d, "len {len}");
            }
        }
    }
}
