//! Runtime-dispatched multi-way SIMD `Keccak-p[1600, 12]`:
//! - `x86_64` AVX-512F: 8-way (`__m512i` with `vpternlogq` and native `_mm512_rol_epi64`)
//! - `x86_64` AVX2: 4-way (`__m256i`)
//! - `aarch64` SHA3 (ARMv8.2-SHA3): 2-way (`uint64x2_t` with `veor3q_u64`/`vrax1q_u64`/`vxarq_u64`/`vbcaxq_u64`)
//! - `aarch64` NEON: 2-way (`uint64x2_t`)
//! - Portable fallback: scalar `keccak_p(&mut s, 12)`.
//!
//! Under `std` the best backend is detected at runtime and cached; without it the backend is
//! chosen at compile time from `target_feature`s (NEON is baseline on `aarch64`, everything
//! else falls to scalar).

#[cfg(feature = "std")]
use std::sync::OnceLock;

use super::{DIGEST_BYTES, DOMAIN_NODE, DOMAIN_SALTED_NODE, Digest, Digest32, RATE, RC, State, keccak_p, round};

/// Active multi-way `Keccak-p[1600, 12]` SIMD backend.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeccakBackend {
    Avx512x8,
    Avx2x4,
    ArmSha3x2,
    ArmNeonx2,
    /// `wasm32` `simd128`: two states per `v128`.
    WasmSimdx2,
    Scalar,
}

/// Detect and cache the best SIMD backend on this CPU.
#[cfg(feature = "std")]
#[inline]
pub fn backend() -> KeccakBackend {
    static B: OnceLock<KeccakBackend> = OnceLock::new();
    *B.get_or_init(|| {
        #[cfg(target_arch = "x86_64")]
        {
            if std::arch::is_x86_feature_detected!("avx512f") {
                return KeccakBackend::Avx512x8;
            }
            if std::arch::is_x86_feature_detected!("avx2") {
                return KeccakBackend::Avx2x4;
            }
        }
        #[cfg(target_arch = "aarch64")]
        {
            if std::arch::is_aarch64_feature_detected!("sha3") {
                return KeccakBackend::ArmSha3x2;
            }
            return KeccakBackend::ArmNeonx2;
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        return KeccakBackend::WasmSimdx2;
        #[allow(unreachable_code)]
        KeccakBackend::Scalar
    })
}

/// Compile-time SIMD backend for no-`std` builds: `target_feature`s only, no runtime probing.
#[cfg(not(feature = "std"))]
#[inline]
pub const fn backend() -> KeccakBackend {
    #[cfg(all(target_arch = "x86_64", target_feature = "avx512f"))]
    return KeccakBackend::Avx512x8;
    #[cfg(all(target_arch = "x86_64", not(target_feature = "avx512f"), target_feature = "avx2"))]
    return KeccakBackend::Avx2x4;
    #[cfg(all(target_arch = "aarch64", target_feature = "sha3"))]
    return KeccakBackend::ArmSha3x2;
    #[cfg(all(target_arch = "aarch64", not(target_feature = "sha3")))]
    return KeccakBackend::ArmNeonx2;
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    return KeccakBackend::WasmSimdx2;
    #[allow(unreachable_code)]
    KeccakBackend::Scalar
}

/// AVX2 availability for the 4-way tail of an 8-way batch (AVX-512F implies it on real silicon,
/// but probe rather than assume).
#[cfg(target_arch = "x86_64")]
#[inline(always)]
fn has_avx2() -> bool {
    #[cfg(feature = "std")]
    {
        std::arch::is_x86_feature_detected!("avx2")
    }
    #[cfg(not(feature = "std"))]
    {
        cfg!(target_feature = "avx2")
    }
}

/// Native SIMD batch width (8, 4, 2, or 1).
#[inline]
pub fn width() -> usize {
    match backend() {
        KeccakBackend::Avx512x8 => 8,
        KeccakBackend::Avx2x4 => 4,
        KeccakBackend::ArmSha3x2 | KeccakBackend::ArmNeonx2 | KeccakBackend::WasmSimdx2 => 2,
        KeccakBackend::Scalar => 1,
    }
}

/// Permute an arbitrary slice of `Keccak-p[1600, 12]` states using the widest SIMD backend.
pub fn keccak_p12_batch(states: &mut [State]) {
    if states.is_empty() {
        return;
    }
    crate::opcount::count(crate::opcount::Op::Permutation12, states.len() as u64);
    // `n` feeds only the SIMD dispatch blocks; `i` is mutated only there (the scalar tail just
    // reads it), so bare-metal targets see neither.
    #[cfg(any(target_arch = "x86_64", target_arch = "aarch64", all(target_arch = "wasm32", target_feature = "simd128")))]
    let n = states.len();
    #[allow(unused_mut)]
    let mut i = 0;
    #[cfg(target_arch = "x86_64")]
    match backend() {
        KeccakBackend::Avx512x8 => {
            while i + 8 <= n {
                // SAFETY: AVX-512F was detected above.
                unsafe { keccak_p12_x8_avx512(&mut states[i..i + 8]) };
                i += 8;
            }
            if i + 4 <= n {
                // SAFETY: AVX-512F implies AVX2 on x86_64 CPUs; check avx2 to be certain.
                if has_avx2() {
                    unsafe { keccak_p12_x4_avx2(&mut states[i..i + 4]) };
                    i += 4;
                }
            }
        }
        KeccakBackend::Avx2x4 => {
            while i + 4 <= n {
                // SAFETY: AVX2 was detected above.
                unsafe { keccak_p12_x4_avx2(&mut states[i..i + 4]) };
                i += 4;
            }
        }
        _ => {}
    }
    #[cfg(target_arch = "aarch64")]
    match backend() {
        KeccakBackend::ArmSha3x2 => {
            while i + 2 <= n {
                // SAFETY: ARMv8.2-SHA3 was detected above.
                unsafe { keccak_p12_x2_sha3(&mut states[i..i + 2]) };
                i += 2;
            }
        }
        KeccakBackend::ArmNeonx2 => {
            while i + 2 <= n {
                // SAFETY: NEON is baseline on aarch64.
                unsafe { keccak_p12_x2_neon(&mut states[i..i + 2]) };
                i += 2;
            }
        }
        _ => {}
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    while i + 2 <= n {
        keccak_p12_x2_wasm(&mut states[i..i + 2]);
        i += 2;
    }
    for s in &mut states[i..] {
        for &rc in &RC[12..] {
            round(s, rc);
        }
    }
}

#[inline(always)]
fn load_node_state(left: &Digest, right: &Digest) -> State {
    let mut s = [0u64; 25];
    // 50 bytes left (6 full u64 + 2 bytes) + 50 bytes right = 100 bytes (12 full u64 + 4 bytes).
    // Copy into stack block (136 bytes) and read 17 u64 lanes.
    let mut block = [0u8; RATE];
    block[..DIGEST_BYTES].copy_from_slice(left);
    block[DIGEST_BYTES..2 * DIGEST_BYTES].copy_from_slice(right);
    block[2 * DIGEST_BYTES] = DOMAIN_NODE;
    block[RATE - 1] |= 0x80;
    for (lane, chunk) in s[..17].iter_mut().zip(block.chunks_exact(8)) {
        *lane = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    s
}

#[inline(always)]
fn store_digest(s: &State, out: &mut Digest) {
    // 50 bytes = 6 full u64 (48 bytes) + 2 bytes from s[6].
    for i in 0..6 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
    let tail = s[6].to_le_bytes();
    out[48] = tail[0];
    out[49] = tail[1];
}

/// Hash `parents.len()` pairs of adjacent 50-byte `children` (`children.len() >= 2 * parents.len()`)
/// into `parents` using multi-way SIMD `Keccak-p[1600, 12]`.
pub fn hash_nodes_batch(children: &[Digest], parents: &mut [Digest]) {
    debug_assert!(children.len() >= 2 * parents.len());
    let n = parents.len();
    let mut j = 0;
    let mut states = [[0u64; 25]; 8];
    let w = width();
    while j + w <= n && w > 1 {
        for k in 0..w {
            states[k] = load_node_state(&children[2 * (j + k)], &children[2 * (j + k) + 1]);
        }
        keccak_p12_batch(&mut states[..w]);
        for k in 0..w {
            store_digest(&states[k], &mut parents[j + k]);
        }
        j += w;
    }
    while j < n {
        let mut s = load_node_state(&children[2 * j], &children[2 * j + 1]);
        keccak_p(&mut s, 12);
        store_digest(&s, &mut parents[j]);
        j += 1;
    }
}

#[inline(always)]
fn load_salted_node_state(salt_lanes: &[u64; 4], node_idx: u64, left: &Digest32, right: &Digest32) -> State {
    let mut s = [0u64; 25];
    s[0] = salt_lanes[0];
    s[1] = salt_lanes[1];
    s[2] = salt_lanes[2];
    s[3] = salt_lanes[3];
    s[4] = node_idx;
    for i in 0..4 {
        s[5 + i] = u64::from_le_bytes(left[8 * i..8 * i + 8].try_into().unwrap());
    }
    for i in 0..4 {
        s[9 + i] = u64::from_le_bytes(right[8 * i..8 * i + 8].try_into().unwrap());
    }
    s[13] = DOMAIN_SALTED_NODE as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

#[inline(always)]
fn store_digest32(s: &State, out: &mut Digest32) {
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
}

/// Hash `parents.len()` pairs of adjacent 32-byte `children` (`children.len() >= 2 * parents.len()`)
/// with `tree_salt` and per-node heap index `first_parent_idx + j` using multi-way SIMD `Keccak-p[1600, 12]`.
pub fn hash_salted_nodes_batch(tree_salt: &[u8; 32], first_parent_idx: u64, children: &[Digest32], parents: &mut [Digest32]) {
    debug_assert!(children.len() >= 2 * parents.len());
    let salt_lanes: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(tree_salt[8 * i..8 * i + 8].try_into().unwrap()));
    let n = parents.len();
    let mut j = 0;
    let mut states = [[0u64; 25]; 8];
    let w = width();
    while j + w <= n && w > 1 {
        for k in 0..w {
            let idx = first_parent_idx + (j + k) as u64;
            states[k] = load_salted_node_state(&salt_lanes, idx, &children[2 * (j + k)], &children[2 * (j + k) + 1]);
        }
        keccak_p12_batch(&mut states[..w]);
        for k in 0..w {
            store_digest32(&states[k], &mut parents[j + k]);
        }
        j += w;
    }
    while j < n {
        let idx = first_parent_idx + j as u64;
        let mut s = load_salted_node_state(&salt_lanes, idx, &children[2 * j], &children[2 * j + 1]);
        keccak_p(&mut s, 12);
        store_digest32(&s, &mut parents[j]);
        j += 1;
    }
}

// ================================================================================================
// x86_64 AVX-512F 8-way Keccak-p[1600, 12]
// ================================================================================================

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn keccak_p12_x8_avx512(states: &mut [State]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(states.len(), 8);

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor3(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0x96>(a, b, c)
    }
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn chi(a: __m512i, b: __m512i, c: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0xD2>(a, b, c)
    }

    let mut a = [_mm512_setzero_si512(); 25];
    for lane in 0..25 {
        a[lane] = _mm512_set_epi64(
            states[7][lane] as i64,
            states[6][lane] as i64,
            states[5][lane] as i64,
            states[4][lane] as i64,
            states[3][lane] as i64,
            states[2][lane] as i64,
            states[1][lane] as i64,
            states[0][lane] as i64,
        );
    }

    for &rc in &RC[12..] {
        let c0 = xor3(xor3(a[0], a[5], a[10]), a[15], a[20]);
        let c1 = xor3(xor3(a[1], a[6], a[11]), a[16], a[21]);
        let c2 = xor3(xor3(a[2], a[7], a[12]), a[17], a[22]);
        let c3 = xor3(xor3(a[3], a[8], a[13]), a[18], a[23]);
        let c4 = xor3(xor3(a[4], a[9], a[14]), a[19], a[24]);

        let d0 = _mm512_xor_si512(c4, _mm512_rol_epi64::<1>(c1));
        let d1 = _mm512_xor_si512(c0, _mm512_rol_epi64::<1>(c2));
        let d2 = _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3));
        let d3 = _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4));
        let d4 = _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0));

        // Theta + Rho + Pi (unrolled with immediate rotation constants)
        let b00 = _mm512_xor_si512(a[0], d0);
        let b01 = _mm512_rol_epi64::<44>(_mm512_xor_si512(a[6], d1));
        let b02 = _mm512_rol_epi64::<43>(_mm512_xor_si512(a[12], d2));
        let b03 = _mm512_rol_epi64::<21>(_mm512_xor_si512(a[18], d3));
        let b04 = _mm512_rol_epi64::<14>(_mm512_xor_si512(a[24], d4));

        let b05 = _mm512_rol_epi64::<28>(_mm512_xor_si512(a[3], d3));
        let b06 = _mm512_rol_epi64::<20>(_mm512_xor_si512(a[9], d4));
        let b07 = _mm512_rol_epi64::<3>(_mm512_xor_si512(a[10], d0));
        let b08 = _mm512_rol_epi64::<45>(_mm512_xor_si512(a[16], d1));
        let b09 = _mm512_rol_epi64::<61>(_mm512_xor_si512(a[22], d2));

        let b10 = _mm512_rol_epi64::<1>(_mm512_xor_si512(a[1], d1));
        let b11 = _mm512_rol_epi64::<6>(_mm512_xor_si512(a[7], d2));
        let b12 = _mm512_rol_epi64::<25>(_mm512_xor_si512(a[13], d3));
        let b13 = _mm512_rol_epi64::<8>(_mm512_xor_si512(a[19], d4));
        let b14 = _mm512_rol_epi64::<18>(_mm512_xor_si512(a[20], d0));

        let b15 = _mm512_rol_epi64::<27>(_mm512_xor_si512(a[4], d4));
        let b16 = _mm512_rol_epi64::<36>(_mm512_xor_si512(a[5], d0));
        let b17 = _mm512_rol_epi64::<10>(_mm512_xor_si512(a[11], d1));
        let b18 = _mm512_rol_epi64::<15>(_mm512_xor_si512(a[17], d2));
        let b19 = _mm512_rol_epi64::<56>(_mm512_xor_si512(a[23], d3));

        let b20 = _mm512_rol_epi64::<62>(_mm512_xor_si512(a[2], d2));
        let b21 = _mm512_rol_epi64::<55>(_mm512_xor_si512(a[8], d3));
        let b22 = _mm512_rol_epi64::<39>(_mm512_xor_si512(a[14], d4));
        let b23 = _mm512_rol_epi64::<41>(_mm512_xor_si512(a[15], d0));
        let b24 = _mm512_rol_epi64::<2>(_mm512_xor_si512(a[21], d1));

        // Chi + Iota
        a[0] = _mm512_xor_si512(chi(b00, b01, b02), _mm512_set1_epi64(rc as i64));
        a[1] = chi(b01, b02, b03);
        a[2] = chi(b02, b03, b04);
        a[3] = chi(b03, b04, b00);
        a[4] = chi(b04, b00, b01);

        a[5] = chi(b05, b06, b07);
        a[6] = chi(b06, b07, b08);
        a[7] = chi(b07, b08, b09);
        a[8] = chi(b08, b09, b05);
        a[9] = chi(b09, b05, b06);

        a[10] = chi(b10, b11, b12);
        a[11] = chi(b11, b12, b13);
        a[12] = chi(b12, b13, b14);
        a[13] = chi(b13, b14, b10);
        a[14] = chi(b14, b10, b11);

        a[15] = chi(b15, b16, b17);
        a[16] = chi(b16, b17, b18);
        a[17] = chi(b17, b18, b19);
        a[18] = chi(b18, b19, b15);
        a[19] = chi(b19, b15, b16);

        a[20] = chi(b20, b21, b22);
        a[21] = chi(b21, b22, b23);
        a[22] = chi(b22, b23, b24);
        a[23] = chi(b23, b24, b20);
        a[24] = chi(b24, b20, b21);
    }

    let mut tmp = [0u64; 8];
    for lane in 0..25 {
        unsafe { _mm512_storeu_si512(tmp.as_mut_ptr().cast(), a[lane]) };
        for k in 0..8 {
            states[k][lane] = tmp[k];
        }
    }
}

// ================================================================================================
// x86_64 AVX2 4-way Keccak-p[1600, 12]
// ================================================================================================

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn keccak_p12_x4_avx2(states: &mut [State]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(states.len(), 4);

    #[inline]
    #[target_feature(enable = "avx2")]
    fn rol<const R: i32, const NR: i32>(v: __m256i) -> __m256i {
        _mm256_or_si256(_mm256_slli_epi64::<R>(v), _mm256_srli_epi64::<NR>(v))
    }
    #[inline]
    #[target_feature(enable = "avx2")]
    fn chi(a: __m256i, b: __m256i, c: __m256i) -> __m256i {
        _mm256_xor_si256(a, _mm256_andnot_si256(b, c))
    }

    let mut a = [_mm256_setzero_si256(); 25];
    for lane in 0..25 {
        a[lane] = _mm256_set_epi64x(
            states[3][lane] as i64,
            states[2][lane] as i64,
            states[1][lane] as i64,
            states[0][lane] as i64,
        );
    }

    for &rc in &RC[12..] {
        let c0 = _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(a[0], a[5]), _mm256_xor_si256(a[10], a[15])), a[20]);
        let c1 = _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(a[1], a[6]), _mm256_xor_si256(a[11], a[16])), a[21]);
        let c2 = _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(a[2], a[7]), _mm256_xor_si256(a[12], a[17])), a[22]);
        let c3 = _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(a[3], a[8]), _mm256_xor_si256(a[13], a[18])), a[23]);
        let c4 = _mm256_xor_si256(_mm256_xor_si256(_mm256_xor_si256(a[4], a[9]), _mm256_xor_si256(a[14], a[19])), a[24]);

        let d0 = _mm256_xor_si256(c4, rol::<1, 63>(c1));
        let d1 = _mm256_xor_si256(c0, rol::<1, 63>(c2));
        let d2 = _mm256_xor_si256(c1, rol::<1, 63>(c3));
        let d3 = _mm256_xor_si256(c2, rol::<1, 63>(c4));
        let d4 = _mm256_xor_si256(c3, rol::<1, 63>(c0));

        let b00 = _mm256_xor_si256(a[0], d0);
        let b01 = rol::<44, 20>(_mm256_xor_si256(a[6], d1));
        let b02 = rol::<43, 21>(_mm256_xor_si256(a[12], d2));
        let b03 = rol::<21, 43>(_mm256_xor_si256(a[18], d3));
        let b04 = rol::<14, 50>(_mm256_xor_si256(a[24], d4));

        let b05 = rol::<28, 36>(_mm256_xor_si256(a[3], d3));
        let b06 = rol::<20, 44>(_mm256_xor_si256(a[9], d4));
        let b07 = rol::<3, 61>(_mm256_xor_si256(a[10], d0));
        let b08 = rol::<45, 19>(_mm256_xor_si256(a[16], d1));
        let b09 = rol::<61, 3>(_mm256_xor_si256(a[22], d2));

        let b10 = rol::<1, 63>(_mm256_xor_si256(a[1], d1));
        let b11 = rol::<6, 58>(_mm256_xor_si256(a[7], d2));
        let b12 = rol::<25, 39>(_mm256_xor_si256(a[13], d3));
        let b13 = rol::<8, 56>(_mm256_xor_si256(a[19], d4));
        let b14 = rol::<18, 46>(_mm256_xor_si256(a[20], d0));

        let b15 = rol::<27, 37>(_mm256_xor_si256(a[4], d4));
        let b16 = rol::<36, 28>(_mm256_xor_si256(a[5], d0));
        let b17 = rol::<10, 54>(_mm256_xor_si256(a[11], d1));
        let b18 = rol::<15, 49>(_mm256_xor_si256(a[17], d2));
        let b19 = rol::<56, 8>(_mm256_xor_si256(a[23], d3));

        let b20 = rol::<62, 2>(_mm256_xor_si256(a[2], d2));
        let b21 = rol::<55, 9>(_mm256_xor_si256(a[8], d3));
        let b22 = rol::<39, 25>(_mm256_xor_si256(a[14], d4));
        let b23 = rol::<41, 23>(_mm256_xor_si256(a[15], d0));
        let b24 = rol::<2, 62>(_mm256_xor_si256(a[21], d1));

        a[0] = _mm256_xor_si256(chi(b00, b01, b02), _mm256_set1_epi64x(rc as i64));
        a[1] = chi(b01, b02, b03);
        a[2] = chi(b02, b03, b04);
        a[3] = chi(b03, b04, b00);
        a[4] = chi(b04, b00, b01);

        a[5] = chi(b05, b06, b07);
        a[6] = chi(b06, b07, b08);
        a[7] = chi(b07, b08, b09);
        a[8] = chi(b08, b09, b05);
        a[9] = chi(b09, b05, b06);

        a[10] = chi(b10, b11, b12);
        a[11] = chi(b11, b12, b13);
        a[12] = chi(b12, b13, b14);
        a[13] = chi(b13, b14, b10);
        a[14] = chi(b14, b10, b11);

        a[15] = chi(b15, b16, b17);
        a[16] = chi(b16, b17, b18);
        a[17] = chi(b17, b18, b19);
        a[18] = chi(b18, b19, b15);
        a[19] = chi(b19, b15, b16);

        a[20] = chi(b20, b21, b22);
        a[21] = chi(b21, b22, b23);
        a[22] = chi(b22, b23, b24);
        a[23] = chi(b23, b24, b20);
        a[24] = chi(b24, b20, b21);
    }

    let mut tmp = [0u64; 4];
    for lane in 0..25 {
        unsafe { _mm256_storeu_si256(tmp.as_mut_ptr().cast(), a[lane]) };
        for k in 0..4 {
            states[k][lane] = tmp[k];
        }
    }
}

// ================================================================================================
// aarch64 ARMv8.2-SHA3 2-way Keccak-p[1600, 12]
// ================================================================================================

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
unsafe fn keccak_p12_x2_sha3(states: &mut [State]) {
    use core::arch::aarch64::*;
    debug_assert_eq!(states.len(), 2);

    let mut a = [vdupq_n_u64(0); 25];
    for lane in 0..25 {
        let pair = [states[0][lane], states[1][lane]];
        a[lane] = unsafe { vld1q_u64(pair.as_ptr()) };
    }

    for &rc in &RC[12..] {
        let c0 = veor3q_u64(veor3q_u64(a[0], a[5], a[10]), a[15], a[20]);
        let c1 = veor3q_u64(veor3q_u64(a[1], a[6], a[11]), a[16], a[21]);
        let c2 = veor3q_u64(veor3q_u64(a[2], a[7], a[12]), a[17], a[22]);
        let c3 = veor3q_u64(veor3q_u64(a[3], a[8], a[13]), a[18], a[23]);
        let c4 = veor3q_u64(veor3q_u64(a[4], a[9], a[14]), a[19], a[24]);

        let d0 = vrax1q_u64(c4, c1);
        let d1 = vrax1q_u64(c0, c2);
        let d2 = vrax1q_u64(c1, c3);
        let d3 = vrax1q_u64(c2, c4);
        let d4 = vrax1q_u64(c3, c0);

        // `vxarq_u64::<IMM>(x, y) = (x ^ y).rotate_right(IMM)` => rol(R) is ror(64 - R).
        let b00 = veorq_u64(a[0], d0);
        let b01 = vxarq_u64::<20>(a[6], d1);
        let b02 = vxarq_u64::<21>(a[12], d2);
        let b03 = vxarq_u64::<43>(a[18], d3);
        let b04 = vxarq_u64::<50>(a[24], d4);

        let b05 = vxarq_u64::<36>(a[3], d3);
        let b06 = vxarq_u64::<44>(a[9], d4);
        let b07 = vxarq_u64::<61>(a[10], d0);
        let b08 = vxarq_u64::<19>(a[16], d1);
        let b09 = vxarq_u64::<3>(a[22], d2);

        let b10 = vxarq_u64::<63>(a[1], d1);
        let b11 = vxarq_u64::<58>(a[7], d2);
        let b12 = vxarq_u64::<39>(a[13], d3);
        let b13 = vxarq_u64::<56>(a[19], d4);
        let b14 = vxarq_u64::<46>(a[20], d0);

        let b15 = vxarq_u64::<37>(a[4], d4);
        let b16 = vxarq_u64::<28>(a[5], d0);
        let b17 = vxarq_u64::<54>(a[11], d1);
        let b18 = vxarq_u64::<49>(a[17], d2);
        let b19 = vxarq_u64::<8>(a[23], d3);

        let b20 = vxarq_u64::<2>(a[2], d2);
        let b21 = vxarq_u64::<9>(a[8], d3);
        let b22 = vxarq_u64::<25>(a[14], d4);
        let b23 = vxarq_u64::<23>(a[15], d0);
        let b24 = vxarq_u64::<62>(a[21], d1);

        // `vbcaxq_u64(x, y, z) = x ^ (y & !z)` => chi(p, q, r) = p ^ (r & !q) = vbcaxq_u64(p, r, q).
        a[0] = veorq_u64(vbcaxq_u64(b00, b02, b01), vdupq_n_u64(rc));
        a[1] = vbcaxq_u64(b01, b03, b02);
        a[2] = vbcaxq_u64(b02, b04, b03);
        a[3] = vbcaxq_u64(b03, b00, b04);
        a[4] = vbcaxq_u64(b04, b01, b00);

        a[5] = vbcaxq_u64(b05, b07, b06);
        a[6] = vbcaxq_u64(b06, b08, b07);
        a[7] = vbcaxq_u64(b07, b09, b08);
        a[8] = vbcaxq_u64(b08, b05, b09);
        a[9] = vbcaxq_u64(b09, b06, b05);

        a[10] = vbcaxq_u64(b10, b12, b11);
        a[11] = vbcaxq_u64(b11, b13, b12);
        a[12] = vbcaxq_u64(b12, b14, b13);
        a[13] = vbcaxq_u64(b13, b10, b14);
        a[14] = vbcaxq_u64(b14, b11, b10);

        a[15] = vbcaxq_u64(b15, b17, b16);
        a[16] = vbcaxq_u64(b16, b18, b17);
        a[17] = vbcaxq_u64(b17, b19, b18);
        a[18] = vbcaxq_u64(b18, b15, b19);
        a[19] = vbcaxq_u64(b19, b16, b15);

        a[20] = vbcaxq_u64(b20, b22, b21);
        a[21] = vbcaxq_u64(b21, b23, b22);
        a[22] = vbcaxq_u64(b22, b24, b23);
        a[23] = vbcaxq_u64(b23, b20, b24);
        a[24] = vbcaxq_u64(b24, b21, b20);
    }

    let mut tmp = [0u64; 2];
    for lane in 0..25 {
        unsafe { vst1q_u64(tmp.as_mut_ptr(), a[lane]) };
        states[0][lane] = tmp[0];
        states[1][lane] = tmp[1];
    }
}

// ================================================================================================
// aarch64 baseline NEON 2-way Keccak-p[1600, 12]
// ================================================================================================

#[cfg(target_arch = "aarch64")]
unsafe fn keccak_p12_x2_neon(states: &mut [State]) {
    use core::arch::aarch64::*;
    debug_assert_eq!(states.len(), 2);

    #[inline(always)]
    unsafe fn rol<const R: i32, const NR: i32>(v: uint64x2_t) -> uint64x2_t {
        unsafe { vsliq_n_u64::<R>(vshrq_n_u64::<NR>(v), v) }
    }
    #[inline(always)]
    unsafe fn chi(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
        unsafe { veorq_u64(a, vbicq_u64(c, b)) }
    }

    let mut a = [unsafe { vdupq_n_u64(0) }; 25];
    for lane in 0..25 {
        let pair = [states[0][lane], states[1][lane]];
        a[lane] = unsafe { vld1q_u64(pair.as_ptr()) };
    }

    for &rc in &RC[12..] {
        unsafe {
            let c0 = veorq_u64(veorq_u64(veorq_u64(a[0], a[5]), veorq_u64(a[10], a[15])), a[20]);
            let c1 = veorq_u64(veorq_u64(veorq_u64(a[1], a[6]), veorq_u64(a[11], a[16])), a[21]);
            let c2 = veorq_u64(veorq_u64(veorq_u64(a[2], a[7]), veorq_u64(a[12], a[17])), a[22]);
            let c3 = veorq_u64(veorq_u64(veorq_u64(a[3], a[8]), veorq_u64(a[13], a[18])), a[23]);
            let c4 = veorq_u64(veorq_u64(veorq_u64(a[4], a[9]), veorq_u64(a[14], a[19])), a[24]);

            let d0 = veorq_u64(c4, rol::<1, 63>(c1));
            let d1 = veorq_u64(c0, rol::<1, 63>(c2));
            let d2 = veorq_u64(c1, rol::<1, 63>(c3));
            let d3 = veorq_u64(c2, rol::<1, 63>(c4));
            let d4 = veorq_u64(c3, rol::<1, 63>(c0));

            let b00 = veorq_u64(a[0], d0);
            let b01 = rol::<44, 20>(veorq_u64(a[6], d1));
            let b02 = rol::<43, 21>(veorq_u64(a[12], d2));
            let b03 = rol::<21, 43>(veorq_u64(a[18], d3));
            let b04 = rol::<14, 50>(veorq_u64(a[24], d4));

            let b05 = rol::<28, 36>(veorq_u64(a[3], d3));
            let b06 = rol::<20, 44>(veorq_u64(a[9], d4));
            let b07 = rol::<3, 61>(veorq_u64(a[10], d0));
            let b08 = rol::<45, 19>(veorq_u64(a[16], d1));
            let b09 = rol::<61, 3>(veorq_u64(a[22], d2));

            let b10 = rol::<1, 63>(veorq_u64(a[1], d1));
            let b11 = rol::<6, 58>(veorq_u64(a[7], d2));
            let b12 = rol::<25, 39>(veorq_u64(a[13], d3));
            let b13 = rol::<8, 56>(veorq_u64(a[19], d4));
            let b14 = rol::<18, 46>(veorq_u64(a[20], d0));

            let b15 = rol::<27, 37>(veorq_u64(a[4], d4));
            let b16 = rol::<36, 28>(veorq_u64(a[5], d0));
            let b17 = rol::<10, 54>(veorq_u64(a[11], d1));
            let b18 = rol::<15, 49>(veorq_u64(a[17], d2));
            let b19 = rol::<56, 8>(veorq_u64(a[23], d3));

            let b20 = rol::<62, 2>(veorq_u64(a[2], d2));
            let b21 = rol::<55, 9>(veorq_u64(a[8], d3));
            let b22 = rol::<39, 25>(veorq_u64(a[14], d4));
            let b23 = rol::<41, 23>(veorq_u64(a[15], d0));
            let b24 = rol::<2, 62>(veorq_u64(a[21], d1));

            a[0] = veorq_u64(chi(b00, b01, b02), vdupq_n_u64(rc));
            a[1] = chi(b01, b02, b03);
            a[2] = chi(b02, b03, b04);
            a[3] = chi(b03, b04, b00);
            a[4] = chi(b04, b00, b01);

            a[5] = chi(b05, b06, b07);
            a[6] = chi(b06, b07, b08);
            a[7] = chi(b07, b08, b09);
            a[8] = chi(b08, b09, b05);
            a[9] = chi(b09, b05, b06);

            a[10] = chi(b10, b11, b12);
            a[11] = chi(b11, b12, b13);
            a[12] = chi(b12, b13, b14);
            a[13] = chi(b13, b14, b10);
            a[14] = chi(b14, b10, b11);

            a[15] = chi(b15, b16, b17);
            a[16] = chi(b16, b17, b18);
            a[17] = chi(b17, b18, b19);
            a[18] = chi(b18, b19, b15);
            a[19] = chi(b19, b15, b16);

            a[20] = chi(b20, b21, b22);
            a[21] = chi(b21, b22, b23);
            a[22] = chi(b22, b23, b24);
            a[23] = chi(b23, b24, b20);
            a[24] = chi(b24, b20, b21);
        }
    }

    let mut tmp = [0u64; 2];
    for lane in 0..25 {
        unsafe { vst1q_u64(tmp.as_mut_ptr(), a[lane]) };
        states[0][lane] = tmp[0];
        states[1][lane] = tmp[1];
    }
}

/// Two `Keccak-p[1600, 12]` states per `v128` (`i64x2`), the `wasm32` `simd128` counterpart of the NEON kernel.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn keccak_p12_x2_wasm(states: &mut [State]) {
    use core::arch::wasm32::*;
    debug_assert_eq!(states.len(), 2);

    #[inline(always)]
    fn rol<const R: u32, const NR: u32>(v: v128) -> v128 {
        v128_or(i64x2_shl(v, R), u64x2_shr(v, NR))
    }
    #[inline(always)]
    fn chi(a: v128, b: v128, c: v128) -> v128 {
        v128_xor(a, v128_andnot(c, b))
    }

    let mut a = [u64x2_splat(0); 25];
    for lane in 0..25 {
        a[lane] = u64x2(states[0][lane], states[1][lane]);
    }

    for &rc in &RC[12..] {
        {
            let c0 = v128_xor(v128_xor(v128_xor(a[0], a[5]), v128_xor(a[10], a[15])), a[20]);
            let c1 = v128_xor(v128_xor(v128_xor(a[1], a[6]), v128_xor(a[11], a[16])), a[21]);
            let c2 = v128_xor(v128_xor(v128_xor(a[2], a[7]), v128_xor(a[12], a[17])), a[22]);
            let c3 = v128_xor(v128_xor(v128_xor(a[3], a[8]), v128_xor(a[13], a[18])), a[23]);
            let c4 = v128_xor(v128_xor(v128_xor(a[4], a[9]), v128_xor(a[14], a[19])), a[24]);

            let d0 = v128_xor(c4, rol::<1, 63>(c1));
            let d1 = v128_xor(c0, rol::<1, 63>(c2));
            let d2 = v128_xor(c1, rol::<1, 63>(c3));
            let d3 = v128_xor(c2, rol::<1, 63>(c4));
            let d4 = v128_xor(c3, rol::<1, 63>(c0));

            let b00 = v128_xor(a[0], d0);
            let b01 = rol::<44, 20>(v128_xor(a[6], d1));
            let b02 = rol::<43, 21>(v128_xor(a[12], d2));
            let b03 = rol::<21, 43>(v128_xor(a[18], d3));
            let b04 = rol::<14, 50>(v128_xor(a[24], d4));

            let b05 = rol::<28, 36>(v128_xor(a[3], d3));
            let b06 = rol::<20, 44>(v128_xor(a[9], d4));
            let b07 = rol::<3, 61>(v128_xor(a[10], d0));
            let b08 = rol::<45, 19>(v128_xor(a[16], d1));
            let b09 = rol::<61, 3>(v128_xor(a[22], d2));

            let b10 = rol::<1, 63>(v128_xor(a[1], d1));
            let b11 = rol::<6, 58>(v128_xor(a[7], d2));
            let b12 = rol::<25, 39>(v128_xor(a[13], d3));
            let b13 = rol::<8, 56>(v128_xor(a[19], d4));
            let b14 = rol::<18, 46>(v128_xor(a[20], d0));

            let b15 = rol::<27, 37>(v128_xor(a[4], d4));
            let b16 = rol::<36, 28>(v128_xor(a[5], d0));
            let b17 = rol::<10, 54>(v128_xor(a[11], d1));
            let b18 = rol::<15, 49>(v128_xor(a[17], d2));
            let b19 = rol::<56, 8>(v128_xor(a[23], d3));

            let b20 = rol::<62, 2>(v128_xor(a[2], d2));
            let b21 = rol::<55, 9>(v128_xor(a[8], d3));
            let b22 = rol::<39, 25>(v128_xor(a[14], d4));
            let b23 = rol::<41, 23>(v128_xor(a[15], d0));
            let b24 = rol::<2, 62>(v128_xor(a[21], d1));

            a[0] = v128_xor(chi(b00, b01, b02), u64x2_splat(rc));
            a[1] = chi(b01, b02, b03);
            a[2] = chi(b02, b03, b04);
            a[3] = chi(b03, b04, b00);
            a[4] = chi(b04, b00, b01);

            a[5] = chi(b05, b06, b07);
            a[6] = chi(b06, b07, b08);
            a[7] = chi(b07, b08, b09);
            a[8] = chi(b08, b09, b05);
            a[9] = chi(b09, b05, b06);

            a[10] = chi(b10, b11, b12);
            a[11] = chi(b11, b12, b13);
            a[12] = chi(b12, b13, b14);
            a[13] = chi(b13, b14, b10);
            a[14] = chi(b14, b10, b11);

            a[15] = chi(b15, b16, b17);
            a[16] = chi(b16, b17, b18);
            a[17] = chi(b17, b18, b19);
            a[18] = chi(b18, b19, b15);
            a[19] = chi(b19, b15, b16);

            a[20] = chi(b20, b21, b22);
            a[21] = chi(b21, b22, b23);
            a[22] = chi(b22, b23, b24);
            a[23] = chi(b23, b24, b20);
            a[24] = chi(b24, b20, b21);
        }
    }

    for lane in 0..25 {
        states[0][lane] = u64x2_extract_lane::<0>(a[lane]);
        states[1][lane] = u64x2_extract_lane::<1>(a[lane]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::hash_node;
    use crate::rng::SplitMix64;

    #[test]
    fn simd_keccak_p12_matches_scalar_on_all_widths() {
        let mut rng = SplitMix64::new(0x51ED_1234);
        for len in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17] {
            let mut got: Vec<State> = (0..len).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mut expect = got.clone();
            keccak_p12_batch(&mut got);
            for s in &mut expect {
                keccak_p(s, 12);
            }
            assert_eq!(got, expect, "mismatch at batch len {len} ({:?})", backend());
        }
    }

    #[test]
    fn simd_hash_nodes_batch_matches_scalar() {
        let mut rng = SplitMix64::new(0xBEEF_9999);
        for pairs in [0usize, 1, 2, 3, 4, 7, 8, 13, 32] {
            let children: Vec<Digest> = (0..2 * pairs)
                .map(|_| {
                    let mut d = [0u8; DIGEST_BYTES];
                    for chunk in d.chunks_mut(8) {
                        let w = rng.next_u64().to_le_bytes();
                        chunk.copy_from_slice(&w[..chunk.len()]);
                    }
                    d
                })
                .collect();
            let mut got = vec![[0u8; DIGEST_BYTES]; pairs];
            hash_nodes_batch(&children, &mut got);
            for j in 0..pairs {
                assert_eq!(got[j], hash_node(&children[2 * j], &children[2 * j + 1]), "pair {j}/{pairs}");
            }
        }
    }
}
