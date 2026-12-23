//! Runtime-dispatched multi-way SIMD Keccak-p[1600, 12] and Keccak-f[1600]:
//! - `x86_64` AVX-512F: 8-way (`__m512i` with `vpternlogq` and native `_mm512_rol_epi64`)
//! - `x86_64` AVX2: 4-way (`__m256i`)
//! - `aarch64` SHA3 (ARMv8.2-SHA3): 2-way (`uint64x2_t` with `veor3q_u64`/`vrax1q_u64`/`vxarq_u64`/`vbcaxq_u64`)
//! - `aarch64` NEON: 2-way (`uint64x2_t`)
//! - Portable fallback: scalar Keccak-p.
//!
//! Under `std` the best backend is detected at runtime and cached; without it the backend is
//! chosen at compile time from `target_feature`s (NEON is baseline on `aarch64`, everything
//! else falls to scalar).

#[cfg(feature = "std")]
use std::sync::OnceLock;

use crate::binmerkle::DigestWidth;
use super::{DIGEST_BYTES, DOMAIN_NODE, DOMAIN_SALTED_NODE, Digest, Digest32, Digest48, RATE, RC, State, keccak_p, round};

/// Active multi-way Keccak SIMD backend.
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
    permute_batch::<12>(states);
}

/// Apply all 24 rounds of Keccak-f[1600] independently to each state.
pub fn keccak_f_batch(states: &mut [State]) {
    permute_batch::<24>(states);
}

/// The first four words of the Keccak-256 state of each of up to eight messages, which lie one after another in `padded`, each of `size`
/// bytes, a multiple of the rate, its padding in it: eight digests, as little-endian words.
///
/// With AVX-512 the eight states stay a lane each from a message's first block to its last, where [`keccak_f_batch`] would turn them to
/// lanes and back at every block.
pub fn keccak256_padded_batch(padded: &[u8], size: usize) -> [[u64; 4]; 8] {
    const RATE: usize = 136;
    let n = padded.len() / size;
    assert!(size > 0 && size.is_multiple_of(RATE) && padded.len() == n * size && n <= 8, "up to eight messages of whole blocks");
    #[cfg(target_arch = "x86_64")]
    if n == 8 && matches!(backend(), KeccakBackend::Avx512x8) {
        super::count_permutations(24, (8 * size / RATE) as u64);
        // SAFETY: AVX-512F was detected by `backend`, and `padded` holds eight messages of `size` bytes.
        return unsafe { keccak256_padded_x8_avx512(padded.as_ptr(), size) };
    }
    let mut states = [[0u64; 25]; 8];
    let states = &mut states[..n];
    for block in (0..size).step_by(RATE) {
        for (state, m) in states.iter_mut().zip(padded.chunks_exact(size)) {
            for (word, bytes) in state.iter_mut().zip(m[block..block + RATE].as_chunks::<8>().0) {
                *word ^= u64::from_le_bytes(*bytes);
            }
        }
        keccak_f_batch(states);
    }
    let mut out = [[0; 4]; 8];
    for (out, state) in out.iter_mut().zip(states) {
        out.copy_from_slice(&state[..4]);
    }
    out
}

/// # Safety
/// The processor has AVX-512F; `padded` is eight messages of `size` bytes, a multiple of 136.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn keccak256_padded_x8_avx512(padded: *const u8, size: usize) -> [[u64; 4]; 8] {
    use core::arch::x86_64::*;
    let mut a = [_mm512_setzero_si512(); 25];
    for block in (0..size).step_by(136) {
        let at = |k: usize, word: usize| padded.wrapping_add(k * size + block + 8 * word);
        for part in 0..2 {
            // SAFETY: words 0 to 15 of a block, eight at a time, are inside message `k`.
            let rows = core::array::from_fn(|k| unsafe { _mm512_loadu_si512(at(k, 8 * part).cast()) });
            for (i, w) in transpose8x8_u64_avx512(rows).into_iter().enumerate() {
                a[8 * part + i] = _mm512_xor_si512(a[8 * part + i], w);
            }
        }
        // SAFETY: word 16 is the block's last.
        let last: [i64; 8] = core::array::from_fn(|k| unsafe { at(k, 16).cast::<i64>().read_unaligned() });
        a[16] = _mm512_xor_si512(a[16], _mm512_set_epi64(last[7], last[6], last[5], last[4], last[3], last[2], last[1], last[0]));
        keccak_p_x8_avx512_core::<24>(&mut a);
    }
    let mut words = [[0u64; 8]; 4];
    for (to, w) in words.iter_mut().zip(a) {
        // SAFETY: `to` is 64 writable bytes.
        unsafe { _mm512_storeu_si512(to.as_mut_ptr().cast(), w) };
    }
    core::array::from_fn(|k| core::array::from_fn(|i| words[i][k]))
}

fn permute_batch<const ROUNDS: usize>(states: &mut [State]) {
    if states.is_empty() {
        return;
    }
    super::count_permutations(ROUNDS, states.len() as u64);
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
                unsafe { keccak_p_x8_avx512::<ROUNDS>(&mut states[i..i + 8]) };
                i += 8;
            }
            if i + 4 <= n {
                // SAFETY: AVX-512F implies AVX2 on x86_64 CPUs; check avx2 to be certain.
                if has_avx2() {
                    unsafe { keccak_p_x4_avx2::<ROUNDS>(&mut states[i..i + 4]) };
                    i += 4;
                }
            }
        }
        KeccakBackend::Avx2x4 => {
            while i + 4 <= n {
                // SAFETY: AVX2 was detected above.
                unsafe { keccak_p_x4_avx2::<ROUNDS>(&mut states[i..i + 4]) };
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
                unsafe { keccak_p_x2_sha3::<ROUNDS>(&mut states[i..i + 2]) };
                i += 2;
            }
        }
        KeccakBackend::ArmNeonx2 => {
            while i + 2 <= n {
                // SAFETY: NEON is baseline on aarch64.
                unsafe { keccak_p_x2_neon::<ROUNDS>(&mut states[i..i + 2]) };
                i += 2;
            }
        }
        _ => {}
    }
    #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
    while i + 2 <= n {
        keccak_p_x2_wasm::<ROUNDS>(&mut states[i..i + 2]);
        i += 2;
    }
    for s in &mut states[i..] {
        for &rc in &RC[24 - ROUNDS..] {
            round(s, rc);
        }
    }
}

/// The padded state of a Merkle node over two `N`-byte children:
/// `TurboSHAKE256(left || right, DOMAIN_NODE, N)` before its one permutation (`2N` bytes, the
/// node byte at byte `2N`, `0x80` at byte 135).
#[inline(always)]
pub(crate) fn load_node_state<const N: usize>(left: &[u8; N], right: &[u8; N]) -> State {
    const { assert!(N >= 1 && 2 * N < 128, "two children and the node byte fit in 16 words") };
    let mut block = [0u8; RATE];
    block[..N].copy_from_slice(left);
    block[N..2 * N].copy_from_slice(right);
    block[2 * N] = DOMAIN_NODE;
    block[RATE - 1] |= 0x80;
    let mut s = [0u64; 25];
    for (lane, chunk) in s[..17].iter_mut().zip(block.chunks_exact(8)) {
        *lane = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    s
}

/// The first `N` bytes of the state's rate (`words` holds at least `ceil(N / 8)` words).
#[inline(always)]
pub(crate) fn store_digest<const N: usize>(words: &[u64], out: &mut [u8; N]) {
    for i in 0..N / 8 {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    if N % 8 != 0 {
        let tail = words[N / 8].to_le_bytes();
        out[8 * (N / 8)..].copy_from_slice(&tail[..N % 8]);
    }
}

/// Structured validation error for batch Merkle node hashing APIs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NodeBatchError {
    /// `children.len()` is smaller than `2 * parents.len()` (or `2 * parents.len()` overflows `usize`).
    InsufficientChildren { needed: usize, got: usize },
    /// `first_index + (parents.len() - 1)` overflows `u64`, which would wrap node domain addresses.
    IndexOverflow { first_index: u64, count: usize },
}

#[inline]
fn validate_children_len(children_len: usize, parents_len: usize) -> Result<(), NodeBatchError> {
    let Some(needed) = parents_len.checked_mul(2) else {
        return Err(NodeBatchError::InsufficientChildren {
            needed: usize::MAX,
            got: children_len,
        });
    };
    if children_len < needed {
        return Err(NodeBatchError::InsufficientChildren { needed, got: children_len });
    }
    Ok(())
}

#[inline]
fn validate_index_range(first_index: u64, count: usize) -> Result<(), NodeBatchError> {
    if count > 0 {
        let last_off = (count - 1) as u64;
        if first_index.checked_add(last_off).is_none() {
            return Err(NodeBatchError::IndexOverflow { first_index, count });
        }
    }
    Ok(())
}

/// Checked variant of [`hash_nodes_batch_n`]: validates `children.len() >= 2 * parents.len()` in
/// every build profile before invoking SIMD or scalar Keccak lanes.
pub fn try_hash_nodes_batch_n<const N: usize>(
    children: &[[u8; N]],
    parents: &mut [[u8; N]],
) -> Result<(), NodeBatchError> {
    let n = parents.len();
    validate_children_len(children.len(), n)?;
    let mut j = 0;
    #[cfg(target_arch = "x86_64")]
    if backend() == KeccakBackend::Avx512x8 && n >= 8 {
        crate::opcount::count(crate::opcount::Op::Permutation12, ((n / 8) * 8) as u64);
        while j + 8 <= n {
            // SAFETY: AVX-512F was verified by `backend()`, and slice bounds are checked above.
            unsafe { hash_nodes_x8_avx512::<N>(&children[2 * j..2 * (j + 8)], &mut parents[j..j + 8]) };
            j += 8;
        }
    }
    // Dedicated x8 hashing above leaves at most seven nodes on AVX-512.
    // permute_batch can still dispatch a group of four to AVX2.
    let mut states = [[0u64; 25]; 4];
    let w = width().min(4);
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
    Ok(())
}

/// Hash `parents.len()` pairs of adjacent `N`-byte `children` (`children.len() >= 2 * parents.len()`)
/// into `parents`, `TurboSHAKE256(left || right, DOMAIN_NODE, N)` each, using multi-way SIMD
/// `Keccak-p[1600, 12]`.
pub fn hash_nodes_batch_n<const N: usize>(children: &[[u8; N]], parents: &mut [[u8; N]]) {
    try_hash_nodes_batch_n(children, parents)
        .expect("hash_nodes_batch_n requires children.len() >= 2 * parents.len()");
}

/// [`hash_nodes_batch_n`] over 50-byte digests.
pub fn hash_nodes_batch(children: &[Digest], parents: &mut [Digest]) {
    hash_nodes_batch_n::<DIGEST_BYTES>(children, parents);
}

/// [`hash_nodes_batch_n`] over 32-byte digests (`TurboSHAKE256(left || right, DOMAIN_NODE, 32)`).
pub fn hash_nodes32_batch(children: &[Digest32], parents: &mut [Digest32]) {
    hash_nodes_batch_n(children, parents);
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

/// Checked variant of [`hash_salted_nodes_batch`]: validates `children.len() >= 2 * parents.len()`
/// and checks that `first_parent_idx + (parents.len() - 1)` does not overflow `u64`.
pub fn try_hash_salted_nodes_batch(
    tree_salt: &[u8; 32],
    first_parent_idx: u64,
    children: &[Digest32],
    parents: &mut [Digest32],
) -> Result<(), NodeBatchError> {
    let n = parents.len();
    validate_children_len(children.len(), n)?;
    validate_index_range(first_parent_idx, n)?;
    let salt_lanes: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(tree_salt[8 * i..8 * i + 8].try_into().unwrap()));
    let mut j = 0;
    #[cfg(target_arch = "x86_64")]
    if backend() == KeccakBackend::Avx512x8 && n >= 8 {
        crate::opcount::count(crate::opcount::Op::Permutation12, ((n / 8) * 8) as u64);
        while j + 8 <= n {
            // SAFETY: AVX-512F was verified by `backend()`, and slice/index bounds are checked above.
            unsafe {
                hash_salted_nodes_x8_avx512(
                    &salt_lanes,
                    first_parent_idx + j as u64,
                    &children[2 * j..2 * (j + 8)],
                    &mut parents[j..j + 8],
                );
            }
            j += 8;
        }
    }
    // Dedicated x8 hashing above leaves at most seven nodes on AVX-512.
    // permute_batch can still dispatch a group of four to AVX2.
    let mut states = [[0u64; 25]; 4];
    let w = width().min(4);
    while j + w <= n && w > 1 {
        for k in 0..w {
            let idx = first_parent_idx + (j + k) as u64;
            states[k] = load_salted_node_state(&salt_lanes, idx, &children[2 * (j + k)], &children[2 * (j + k) + 1]);
        }
        keccak_p12_batch(&mut states[..w]);
        for k in 0..w {
            store_digest(&states[k], &mut parents[j + k]);
        }
        j += w;
    }
    while j < n {
        let idx = first_parent_idx + j as u64;
        let mut s = load_salted_node_state(&salt_lanes, idx, &children[2 * j], &children[2 * j + 1]);
        keccak_p(&mut s, 12);
        store_digest(&s, &mut parents[j]);
        j += 1;
    }
    Ok(())
}

/// Hash `parents.len()` pairs of adjacent 32-byte `children` (`children.len() >= 2 * parents.len()`)
/// with `tree_salt` and per-node heap index `first_parent_idx + j` using multi-way SIMD `Keccak-p[1600, 12]`.
pub fn hash_salted_nodes_batch(tree_salt: &[u8; 32], first_parent_idx: u64, children: &[Digest32], parents: &mut [Digest32]) {
    try_hash_salted_nodes_batch(tree_salt, first_parent_idx, children, parents)
        .expect("hash_salted_nodes_batch requires valid child slice and non-overflowing node indices");
}

/// Padded state of an addressed Merkle node of `w`-word digests (`notes/wire.md` 3.1):
/// `TurboSHAKE256(left[..w] || right[..w] || le64(tree) || le64(level) || le64(index), DOMAIN_NODE)`:
/// words `0..w` and `w..2w` the children, `2w..2w + 3` the address, `2w + 3` the domain byte and
/// word 16 the pad bit (`2w + 24 <= 120` of the 136 rate bytes).
#[inline(always)]
pub(crate) fn load_addressed_node_state(
    width: DigestWidth,
    tree: u64,
    level: u32,
    index: u64,
    left: &Digest48,
    right: &Digest48,
) -> State {
    let w = width.words();
    let mut s = [0u64; 25];
    for i in 0..w {
        s[i] = u64::from_le_bytes(left[8 * i..8 * i + 8].try_into().unwrap());
        s[w + i] = u64::from_le_bytes(right[8 * i..8 * i + 8].try_into().unwrap());
    }
    s[2 * w] = tree;
    s[2 * w + 1] = level as u64;
    s[2 * w + 2] = index;
    s[2 * w + 3] = DOMAIN_NODE as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

/// The first `width` bytes of a permuted state, zero-padded to 48.
#[inline(always)]
pub(crate) fn store_digest_width(words: &[u64], width: DigestWidth) -> Digest48 {
    let mut out = [0u8; 48];
    for i in 0..width.words() {
        out[8 * i..8 * i + 8].copy_from_slice(&words[i].to_le_bytes());
    }
    out
}

/// Checked variant of [`hash_addressed_nodes_batch`]: validates `children.len() >= 2 * parents.len()`
/// and checks that `first_index + (parents.len() - 1)` does not overflow `u64`.
pub fn try_hash_addressed_nodes_batch(
    digest: DigestWidth,
    tree: u64,
    level: u32,
    first_index: u64,
    children: &[Digest48],
    parents: &mut [Digest48],
) -> Result<(), NodeBatchError> {
    let n = parents.len();
    validate_children_len(children.len(), n)?;
    validate_index_range(first_index, n)?;
    let mut j = 0;
    #[cfg(target_arch = "x86_64")]
    if backend() == KeccakBackend::Avx512x8 && n >= 8 {
        crate::opcount::count(crate::opcount::Op::Permutation12, ((n / 8) * 8) as u64);
        while j + 8 <= n {
            // SAFETY: AVX-512F was verified by `backend()`, and slice/index bounds are checked above.
            unsafe {
                hash_addressed_nodes_x8_avx512(
                    digest,
                    tree,
                    level,
                    first_index + j as u64,
                    &children[2 * j..2 * (j + 8)],
                    &mut parents[j..j + 8],
                );
            }
            j += 8;
        }
    }
    // Dedicated x8 hashing above leaves at most seven nodes on AVX-512.
    // permute_batch can still dispatch a group of four to AVX2.
    let mut states = [[0u64; 25]; 4];
    let w = width().min(4);
    while j + w <= n && w > 1 {
        for k in 0..w {
            let idx = first_index + (j + k) as u64;
            states[k] = load_addressed_node_state(
                digest,
                tree,
                level,
                idx,
                &children[2 * (j + k)],
                &children[2 * (j + k) + 1],
            );
        }
        keccak_p12_batch(&mut states[..w]);
        for k in 0..w {
            parents[j + k] = store_digest_width(&states[k], digest);
        }
        j += w;
    }
    while j < n {
        let idx = first_index + j as u64;
        let mut s = load_addressed_node_state(digest, tree, level, idx, &children[2 * j], &children[2 * j + 1]);
        keccak_p(&mut s, 12);
        parents[j] = store_digest_width(&s, digest);
        j += 1;
    }
    Ok(())
}

/// Hash `parents.len()` pairs of adjacent `children` digests of `width` (`children.len() >= 2 *
/// parents.len()`) at `(tree, level, first_index + j)` using multi-way SIMD `Keccak-p[1600, 12]`.
pub fn hash_addressed_nodes_batch(
    digest: DigestWidth,
    tree: u64,
    level: u32,
    first_index: u64,
    children: &[Digest48],
    parents: &mut [Digest48],
) {
    try_hash_addressed_nodes_batch(digest, tree, level, first_index, children, parents)
        .expect("hash_addressed_nodes_batch requires valid child slice and non-overflowing node indices");
}

// ================================================================================================
// x86_64 AVX-512F 8-way Keccak-p[1600]
// ================================================================================================

/// In-register 8x8 `u64` matrix transpose across eight `__m512i` registers.
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f")]
fn transpose8x8_u64_avx512(r: [core::arch::x86_64::__m512i; 8]) -> [core::arch::x86_64::__m512i; 8] {
    use core::arch::x86_64::*;
    let t0 = _mm512_unpacklo_epi64(r[0], r[1]);
    let t1 = _mm512_unpackhi_epi64(r[0], r[1]);
    let t2 = _mm512_unpacklo_epi64(r[2], r[3]);
    let t3 = _mm512_unpackhi_epi64(r[2], r[3]);
    let t4 = _mm512_unpacklo_epi64(r[4], r[5]);
    let t5 = _mm512_unpackhi_epi64(r[4], r[5]);
    let t6 = _mm512_unpacklo_epi64(r[6], r[7]);
    let t7 = _mm512_unpackhi_epi64(r[6], r[7]);

    let s0 = _mm512_shuffle_i64x2::<0x88>(t0, t2);
    let s1 = _mm512_shuffle_i64x2::<0xDD>(t0, t2);
    let s2 = _mm512_shuffle_i64x2::<0x88>(t1, t3);
    let s3 = _mm512_shuffle_i64x2::<0xDD>(t1, t3);
    let s4 = _mm512_shuffle_i64x2::<0x88>(t4, t6);
    let s5 = _mm512_shuffle_i64x2::<0xDD>(t4, t6);
    let s6 = _mm512_shuffle_i64x2::<0x88>(t5, t7);
    let s7 = _mm512_shuffle_i64x2::<0xDD>(t5, t7);

    [
        _mm512_shuffle_i64x2::<0x88>(s0, s4),
        _mm512_shuffle_i64x2::<0x88>(s2, s6),
        _mm512_shuffle_i64x2::<0x88>(s1, s5),
        _mm512_shuffle_i64x2::<0x88>(s3, s7),
        _mm512_shuffle_i64x2::<0xDD>(s0, s4),
        _mm512_shuffle_i64x2::<0xDD>(s2, s6),
        _mm512_shuffle_i64x2::<0xDD>(s1, s5),
        _mm512_shuffle_i64x2::<0xDD>(s3, s7),
    ]
}

/// Zero-spill row-interleaved 8-way AVX-512F `Keccak-p[1600]` core:
/// keeps all 25 state vectors resident in `zmm0..zmm24` and consumes each row's inputs before
/// materializing the next row's `rho`/`pi`/`chi` temporaries (peak live <= 30 ZMM registers).
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f")]
fn keccak_p_x8_avx512_core<const ROUNDS: usize>(a: &mut [core::arch::x86_64::__m512i; 25]) {
    use core::arch::x86_64::*;

    #[inline]
    #[target_feature(enable = "avx512f")]
    fn xor3(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0x96>(x, y, z)
    }
    #[inline]
    #[target_feature(enable = "avx512f")]
    fn chi(x: __m512i, y: __m512i, z: __m512i) -> __m512i {
        _mm512_ternarylogic_epi64::<0xD2>(x, y, z)
    }

    let (
        mut a00, mut a01, mut a02, mut a03, mut a04,
        mut a05, mut a06, mut a07, mut a08, mut a09,
        mut a10, mut a11, mut a12, mut a13, mut a14,
        mut a15, mut a16, mut a17, mut a18, mut a19,
        mut a20, mut a21, mut a22, mut a23, mut a24,
    ) = (
        a[0], a[1], a[2], a[3], a[4],
        a[5], a[6], a[7], a[8], a[9],
        a[10], a[11], a[12], a[13], a[14],
        a[15], a[16], a[17], a[18], a[19],
        a[20], a[21], a[22], a[23], a[24],
    );

    for &rc in &RC[24 - ROUNDS..] {
        let c0 = xor3(xor3(a00, a05, a10), a15, a20);
        let c1 = xor3(xor3(a01, a06, a11), a16, a21);
        let c2 = xor3(xor3(a02, a07, a12), a17, a22);
        let c3 = xor3(xor3(a03, a08, a13), a18, a23);
        let c4 = xor3(xor3(a04, a09, a14), a19, a24);

        let d0 = _mm512_xor_si512(c4, _mm512_rol_epi64::<1>(c1));
        let d1 = _mm512_xor_si512(c0, _mm512_rol_epi64::<1>(c2));
        let d2 = _mm512_xor_si512(c1, _mm512_rol_epi64::<1>(c3));
        let d3 = _mm512_xor_si512(c2, _mm512_rol_epi64::<1>(c4));
        let d4 = _mm512_xor_si512(c3, _mm512_rol_epi64::<1>(c0));

        a00 = _mm512_xor_si512(a00, d0);
        a05 = _mm512_xor_si512(a05, d0);
        a10 = _mm512_xor_si512(a10, d0);
        a15 = _mm512_xor_si512(a15, d0);
        a20 = _mm512_xor_si512(a20, d0);

        a01 = _mm512_xor_si512(a01, d1);
        a06 = _mm512_xor_si512(a06, d1);
        a11 = _mm512_xor_si512(a11, d1);
        a16 = _mm512_xor_si512(a16, d1);
        a21 = _mm512_xor_si512(a21, d1);

        a02 = _mm512_xor_si512(a02, d2);
        a07 = _mm512_xor_si512(a07, d2);
        a12 = _mm512_xor_si512(a12, d2);
        a17 = _mm512_xor_si512(a17, d2);
        a22 = _mm512_xor_si512(a22, d2);

        a03 = _mm512_xor_si512(a03, d3);
        a08 = _mm512_xor_si512(a08, d3);
        a13 = _mm512_xor_si512(a13, d3);
        a18 = _mm512_xor_si512(a18, d3);
        a23 = _mm512_xor_si512(a23, d3);

        a04 = _mm512_xor_si512(a04, d4);
        a09 = _mm512_xor_si512(a09, d4);
        a14 = _mm512_xor_si512(a14, d4);
        a19 = _mm512_xor_si512(a19, d4);
        a24 = _mm512_xor_si512(a24, d4);

        // Row 0 consumes (a00, a06, a12, a18, a24).
        let b0 = a00;
        let b1 = _mm512_rol_epi64::<44>(a06);
        let b2 = _mm512_rol_epi64::<43>(a12);
        let b3 = _mm512_rol_epi64::<21>(a18);
        let b4 = _mm512_rol_epi64::<14>(a24);
        let n00 = _mm512_xor_si512(chi(b0, b1, b2), _mm512_set1_epi64(rc as i64));
        let n01 = chi(b1, b2, b3);
        let n02 = chi(b2, b3, b4);
        let n03 = chi(b3, b4, b0);
        let n04 = chi(b4, b0, b1);

        // Row 1 consumes (a03, a09, a10, a16, a22).
        let b0 = _mm512_rol_epi64::<28>(a03);
        let b1 = _mm512_rol_epi64::<20>(a09);
        let b2 = _mm512_rol_epi64::<3>(a10);
        let b3 = _mm512_rol_epi64::<45>(a16);
        let b4 = _mm512_rol_epi64::<61>(a22);
        let n05 = chi(b0, b1, b2);
        let n06 = chi(b1, b2, b3);
        let n07 = chi(b2, b3, b4);
        let n08 = chi(b3, b4, b0);
        let n09 = chi(b4, b0, b1);

        // Row 2 consumes (a01, a07, a13, a19, a20).
        let b0 = _mm512_rol_epi64::<1>(a01);
        let b1 = _mm512_rol_epi64::<6>(a07);
        let b2 = _mm512_rol_epi64::<25>(a13);
        let b3 = _mm512_rol_epi64::<8>(a19);
        let b4 = _mm512_rol_epi64::<18>(a20);
        let n10 = chi(b0, b1, b2);
        let n11 = chi(b1, b2, b3);
        let n12 = chi(b2, b3, b4);
        let n13 = chi(b3, b4, b0);
        let n14 = chi(b4, b0, b1);

        // Row 3 consumes (a04, a05, a11, a17, a23).
        let b0 = _mm512_rol_epi64::<27>(a04);
        let b1 = _mm512_rol_epi64::<36>(a05);
        let b2 = _mm512_rol_epi64::<10>(a11);
        let b3 = _mm512_rol_epi64::<15>(a17);
        let b4 = _mm512_rol_epi64::<56>(a23);
        let n15 = chi(b0, b1, b2);
        let n16 = chi(b1, b2, b3);
        let n17 = chi(b2, b3, b4);
        let n18 = chi(b3, b4, b0);
        let n19 = chi(b4, b0, b1);

        // Row 4 consumes (a02, a08, a14, a15, a21).
        let b0 = _mm512_rol_epi64::<62>(a02);
        let b1 = _mm512_rol_epi64::<55>(a08);
        let b2 = _mm512_rol_epi64::<39>(a14);
        let b3 = _mm512_rol_epi64::<41>(a15);
        let b4 = _mm512_rol_epi64::<2>(a21);
        let n20 = chi(b0, b1, b2);
        let n21 = chi(b1, b2, b3);
        let n22 = chi(b2, b3, b4);
        let n23 = chi(b3, b4, b0);
        let n24 = chi(b4, b0, b1);

        (
            a00, a01, a02, a03, a04, a05, a06, a07, a08, a09, a10, a11, a12,
            a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
        ) = (
            n00, n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12,
            n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24,
        );
    }

    *a = [
        a00, a01, a02, a03, a04, a05, a06, a07, a08, a09, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    ];
}

/// Store 8 32-byte digests directly from `(a0, a1, a2, a3)` into `parents[0..8]` via 4 ZMM stores.
#[cfg(target_arch = "x86_64")]
#[inline]
#[target_feature(enable = "avx512f")]
unsafe fn store_digest32_x8_avx512(
    a0: core::arch::x86_64::__m512i,
    a1: core::arch::x86_64::__m512i,
    a2: core::arch::x86_64::__m512i,
    a3: core::arch::x86_64::__m512i,
    parents: &mut [Digest32],
) {
    use core::arch::x86_64::*;
    let t0 = _mm512_unpacklo_epi64(a0, a1);
    let t1 = _mm512_unpackhi_epi64(a0, a1);
    let t2 = _mm512_unpacklo_epi64(a2, a3);
    let t3 = _mm512_unpackhi_epi64(a2, a3);

    let q0 = _mm512_shuffle_i64x2::<0x44>(t0, t1);
    let q1 = _mm512_shuffle_i64x2::<0xEE>(t0, t1);
    let q2 = _mm512_shuffle_i64x2::<0x44>(t2, t3);
    let q3 = _mm512_shuffle_i64x2::<0xEE>(t2, t3);

    let idx_ev = _mm512_set_epi64(13, 12, 5, 4, 9, 8, 1, 0);
    let idx_od = _mm512_set_epi64(15, 14, 7, 6, 11, 10, 3, 2);

    let out01 = _mm512_permutex2var_epi64(q0, idx_ev, q2);
    let out23 = _mm512_permutex2var_epi64(q0, idx_od, q2);
    let out45 = _mm512_permutex2var_epi64(q1, idx_ev, q3);
    let out67 = _mm512_permutex2var_epi64(q1, idx_od, q3);

    let ptr = parents.as_mut_ptr().cast::<u64>();
    // SAFETY: `parents.len() == 8`, so 32 writable `u64` entries (256 bytes).
    unsafe {
        _mm512_storeu_si512(ptr.cast(), out01);
        _mm512_storeu_si512(ptr.add(8).cast(), out23);
        _mm512_storeu_si512(ptr.add(16).cast(), out45);
        _mm512_storeu_si512(ptr.add(24).cast(), out67);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn hash_salted_nodes_x8_avx512(
    salt_lanes: &[u64; 4],
    first_idx: u64,
    children: &[Digest32],
    parents: &mut [Digest32],
) {
    use core::arch::x86_64::*;
    debug_assert_eq!(children.len(), 16);
    debug_assert_eq!(parents.len(), 8);

    let ptr = children.as_ptr().cast::<u64>();
    // SAFETY: `children` holds 16 * 32 = 512 bytes = 8 ZMM vectors.
    let rows: [__m512i; 8] = unsafe {
        [
            _mm512_loadu_si512(ptr.cast()),
            _mm512_loadu_si512(ptr.add(8).cast()),
            _mm512_loadu_si512(ptr.add(16).cast()),
            _mm512_loadu_si512(ptr.add(24).cast()),
            _mm512_loadu_si512(ptr.add(32).cast()),
            _mm512_loadu_si512(ptr.add(40).cast()),
            _mm512_loadu_si512(ptr.add(48).cast()),
            _mm512_loadu_si512(ptr.add(56).cast()),
        ]
    };
    let cols = transpose8x8_u64_avx512(rows);
    let zero = _mm512_setzero_si512();
    let mut a = [zero; 25];
    a[0] = _mm512_set1_epi64(salt_lanes[0] as i64);
    a[1] = _mm512_set1_epi64(salt_lanes[1] as i64);
    a[2] = _mm512_set1_epi64(salt_lanes[2] as i64);
    a[3] = _mm512_set1_epi64(salt_lanes[3] as i64);
    a[4] = _mm512_add_epi64(
        _mm512_set1_epi64(first_idx as i64),
        _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0),
    );
    a[5..13].copy_from_slice(&cols);
    a[13] = _mm512_set1_epi64(DOMAIN_SALTED_NODE as i64);
    a[16] = _mm512_set1_epi64(0x8000_0000_0000_0000u64 as i64);
    keccak_p_x8_avx512_core::<12>(&mut a);
    unsafe { store_digest32_x8_avx512(a[0], a[1], a[2], a[3], parents) };
}

/// Eight Merkle nodes over `N`-byte children in one 8-way permutation. When `2N` is a multiple
/// of 8 the children's words are loaded straight from the slice (a pair is `2N / 8` contiguous
/// words) and the node byte is a word of its own; otherwise each pair goes through
/// [`load_node_state`].
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn hash_nodes_x8_avx512<const N: usize>(children: &[[u8; N]], parents: &mut [[u8; N]]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(children.len(), 16);
    debug_assert_eq!(parents.len(), 8);
    // Words of a pair, and the words that hold data or the node byte (at most 16: `2N < 128`).
    let pair_words = 2 * N / 8;
    let live = pair_words + 1;
    let zero = _mm512_setzero_si512();
    let mut rows = [[0u64; 16]; 8];
    if 2 * N % 8 == 0 {
        let ptr = children.as_ptr().cast::<u8>();
        for (k, row) in rows.iter_mut().enumerate() {
            for (i, w) in row[..pair_words].iter_mut().enumerate() {
                // SAFETY: pair `k` is bytes `2Nk .. 2N(k + 1)` of the 16 contiguous children.
                *w = u64::from_le(unsafe { ptr.add(8 * (pair_words * k + i)).cast::<u64>().read_unaligned() });
            }
            row[pair_words] = DOMAIN_NODE as u64;
        }
    } else {
        for (k, row) in rows.iter_mut().enumerate() {
            row.copy_from_slice(&load_node_state(&children[2 * k], &children[2 * k + 1])[..16]);
        }
    }
    let mut a = [zero; 25];
    // SAFETY: each row is 16 `u64`s (loads of 8 words at offsets 0 and 8).
    let lo_rows: [__m512i; 8] = core::array::from_fn(|k| unsafe { _mm512_loadu_si512(rows[k].as_ptr().cast()) });
    a[..8].copy_from_slice(&transpose8x8_u64_avx512(lo_rows));
    if live > 8 {
        let hi_rows: [__m512i; 8] =
            core::array::from_fn(|k| unsafe { _mm512_loadu_si512(rows[k].as_ptr().add(8).cast()) });
        a[8..16].copy_from_slice(&transpose8x8_u64_avx512(hi_rows));
    }
    a[16] = _mm512_set1_epi64(0x8000_0000_0000_0000u64 as i64);

    keccak_p_x8_avx512_core::<12>(&mut a);

    if N == 32 {
        // SAFETY: `N == 32`, so `parents` is 8 `Digest32`s.
        let p32 = unsafe { core::slice::from_raw_parts_mut(parents.as_mut_ptr().cast::<Digest32>(), 8) };
        unsafe { store_digest32_x8_avx512(a[0], a[1], a[2], a[3], p32) };
        return;
    }
    // The digest's `ceil(N / 8) <= 8` words, transposed back to one row per node.
    let out_rows = transpose8x8_u64_avx512([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]);
    let mut tmp = [0u64; 8];
    for k in 0..8 {
        // SAFETY: `tmp` is 64 writable bytes.
        unsafe { _mm512_storeu_si512(tmp.as_mut_ptr().cast(), out_rows[k]) };
        store_digest(&tmp, &mut parents[k]);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn hash_addressed_nodes_x8_avx512(
    digest: DigestWidth,
    tree: u64,
    level: u32,
    first_index: u64,
    children: &[Digest48],
    parents: &mut [Digest48],
) {
    use core::arch::x86_64::*;
    debug_assert_eq!(children.len(), 16);
    debug_assert_eq!(parents.len(), 8);
    let zero = _mm512_setzero_si512();
    let dw = digest.words();
    let mut rows = [[0u64; 16]; 8];
    let ptr = children.as_ptr().cast::<u8>();
    for (k, row) in rows.iter_mut().enumerate() {
        for i in 0..dw {
            // SAFETY: pair `k` is bytes `96k .. 96(k + 1)` of the 16 contiguous 48-byte children,
            // and word `i < dw <= 6` of each child lies inside it.
            row[i] = u64::from_le(unsafe { ptr.add(96 * k + 8 * i).cast::<u64>().read_unaligned() });
            row[dw + i] = u64::from_le(unsafe { ptr.add(96 * k + 48 + 8 * i).cast::<u64>().read_unaligned() });
        }
    }
    let mut a = [zero; 25];
    let lo_rows: [__m512i; 8] = core::array::from_fn(|k| unsafe { _mm512_loadu_si512(rows[k].as_ptr().cast()) });
    let hi_rows: [__m512i; 8] = core::array::from_fn(|k| unsafe { _mm512_loadu_si512(rows[k].as_ptr().add(8).cast()) });
    a[..8].copy_from_slice(&transpose8x8_u64_avx512(lo_rows));
    let hi_cols = transpose8x8_u64_avx512(hi_rows);
    a[8..2 * dw].copy_from_slice(&hi_cols[..2 * dw - 8]);
    a[2 * dw] = _mm512_set1_epi64(tree as i64);
    a[2 * dw + 1] = _mm512_set1_epi64((level as u64) as i64);
    a[2 * dw + 2] = _mm512_add_epi64(
        _mm512_set1_epi64(first_index as i64),
        _mm512_set_epi64(7, 6, 5, 4, 3, 2, 1, 0),
    );
    a[2 * dw + 3] = _mm512_set1_epi64(DOMAIN_NODE as i64);
    a[16] = _mm512_set1_epi64(0x8000_0000_0000_0000u64 as i64);

    keccak_p_x8_avx512_core::<12>(&mut a);

    let out_rows = transpose8x8_u64_avx512([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]);
    let mut tmp = [0u64; 8];
    for k in 0..8 {
        // SAFETY: `tmp` is 64 writable bytes.
        unsafe { _mm512_storeu_si512(tmp.as_mut_ptr().cast(), out_rows[k]) };
        parents[k] = store_digest_width(&tmp, digest);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f")]
unsafe fn keccak_p_x8_avx512<const ROUNDS: usize>(states: &mut [State]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(states.len(), 8);

    // Three 8x8 SIMD transposes cover words 0..24; word 24 loads directly.
    // SAFETY: each `states[k]` has 25 contiguous `u64` entries.
    let r0 = unsafe { core::array::from_fn(|k| _mm512_loadu_si512(states[k].as_ptr().cast())) };
    let r1 = unsafe { core::array::from_fn(|k| _mm512_loadu_si512(states[k].as_ptr().add(8).cast())) };
    let r2 = unsafe { core::array::from_fn(|k| _mm512_loadu_si512(states[k].as_ptr().add(16).cast())) };
    let c0 = transpose8x8_u64_avx512(r0);
    let c1 = transpose8x8_u64_avx512(r1);
    let c2 = transpose8x8_u64_avx512(r2);
    let c24 = _mm512_set_epi64(
        states[7][24] as i64,
        states[6][24] as i64,
        states[5][24] as i64,
        states[4][24] as i64,
        states[3][24] as i64,
        states[2][24] as i64,
        states[1][24] as i64,
        states[0][24] as i64,
    );

    let mut a = [
        c0[0], c0[1], c0[2], c0[3], c0[4], c0[5], c0[6], c0[7],
        c1[0], c1[1], c1[2], c1[3], c1[4], c1[5], c1[6], c1[7],
        c2[0], c2[1], c2[2], c2[3], c2[4], c2[5], c2[6], c2[7],
        c24,
    ];
    keccak_p_x8_avx512_core::<ROUNDS>(&mut a);

    let o0 = transpose8x8_u64_avx512([a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7]]);
    let o1 = transpose8x8_u64_avx512([a[8], a[9], a[10], a[11], a[12], a[13], a[14], a[15]]);
    let o2 = transpose8x8_u64_avx512([a[16], a[17], a[18], a[19], a[20], a[21], a[22], a[23]]);
    let mut last = [0u64; 8];
    // SAFETY: `last` is 64 writable bytes and each `states[k]` is 25 writable `u64` entries.
    unsafe {
        _mm512_storeu_si512(last.as_mut_ptr().cast(), a[24]);
        for k in 0..8 {
            _mm512_storeu_si512(states[k].as_mut_ptr().cast(), o0[k]);
            _mm512_storeu_si512(states[k].as_mut_ptr().add(8).cast(), o1[k]);
            _mm512_storeu_si512(states[k].as_mut_ptr().add(16).cast(), o2[k]);
            states[k][24] = last[k];
        }
    }
}

// ================================================================================================
// x86_64 AVX2 4-way Keccak-p[1600]
// ================================================================================================

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
fn keccak_p_x4_avx2_core<const ROUNDS: usize>(a: &mut [core::arch::x86_64::__m256i; 25]) {
    use core::arch::x86_64::*;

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

    for &rc in &RC[24 - ROUNDS..] {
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
}

/// 4-way AVX2 `Keccak-p[1600, 12]` directly over a lane-transposed `[[u64; 4]; 25]` state.
///
/// # Safety
/// The CPU must support `avx2`.
#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
pub unsafe fn keccak_p12_x4_avx2_transposed(st: &mut [[u64; 4]; 25]) {
    use core::arch::x86_64::*;
    let mut a = [_mm256_setzero_si256(); 25];
    for lane in 0..25 {
        a[lane] = unsafe { _mm256_loadu_si256(st[lane].as_ptr().cast()) };
    }
    keccak_p_x4_avx2_core::<12>(&mut a);
    for (dst, v) in st.iter_mut().zip(a) {
        unsafe { _mm256_storeu_si256(dst.as_mut_ptr().cast(), v) };
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn keccak_p_x4_avx2<const ROUNDS: usize>(states: &mut [State]) {
    use core::arch::x86_64::*;
    debug_assert_eq!(states.len(), 4);

    let mut a = [_mm256_setzero_si256(); 25];
    for lane in 0..25 {
        a[lane] = _mm256_set_epi64x(
            states[3][lane] as i64,
            states[2][lane] as i64,
            states[1][lane] as i64,
            states[0][lane] as i64,
        );
    }

    keccak_p_x4_avx2_core::<ROUNDS>(&mut a);

    let mut tmp = [0u64; 4];
    for lane in 0..25 {
        unsafe { _mm256_storeu_si256(tmp.as_mut_ptr().cast(), a[lane]) };
        for k in 0..4 {
            states[k][lane] = tmp[k];
        }
    }
}

/// Portable scalar reference for 4-way lane-transposed `Keccak-p[1600, 12]`.
#[inline]
pub fn keccak_p12_x4_portable(st: &mut [[u64; 4]; 25]) {
    for k in 0..4 {
        let mut s: State = core::array::from_fn(|lane| st[lane][k]);
        keccak_p(&mut s, 12);
        for lane in 0..25 {
            st[lane][k] = s[lane];
        }
    }
}

/// Runtime-dispatched 4-way `Keccak-p[1600, 12]` over a lane-transposed `[[u64; 4]; 25]` state
/// (in-place AVX2 on `x86_64`, ARMv8.2-SHA3/NEON/WASM SIMD via [`keccak_p12_batch`] elsewhere).
#[inline]
pub fn keccak_p12_x4_transposed(st: &mut [[u64; 4]; 25]) {
    #[cfg(target_arch = "x86_64")]
    if has_avx2() {
        // SAFETY: `avx2` was verified by `has_avx2()`.
        unsafe { keccak_p12_x4_avx2_transposed(st) };
        return;
    }
    let mut states: [State; 4] = core::array::from_fn(|k| core::array::from_fn(|lane| st[lane][k]));
    keccak_p12_batch(&mut states);
    for lane in 0..25 {
        for k in 0..4 {
            st[lane][k] = states[k][lane];
        }
    }
}

// ================================================================================================
// aarch64 ARMv8.2-SHA3 2-way Keccak-p[1600]
// ================================================================================================

#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
unsafe fn keccak_p_x2_sha3<const ROUNDS: usize>(states: &mut [State]) {
    use core::arch::aarch64::*;
    debug_assert_eq!(states.len(), 2);

    let mut a = [vdupq_n_u64(0); 25];
    for lane in 0..25 {
        let pair = [states[0][lane], states[1][lane]];
        a[lane] = unsafe { vld1q_u64(pair.as_ptr()) };
    }

    for &rc in &RC[24 - ROUNDS..] {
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
// aarch64 baseline NEON 2-way Keccak-p[1600]
// ================================================================================================

#[cfg(target_arch = "aarch64")]
unsafe fn keccak_p_x2_neon<const ROUNDS: usize>(states: &mut [State]) {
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

    for &rc in &RC[24 - ROUNDS..] {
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

/// Zero-spill row-interleaved 2-way `wasm32 +simd128` `Keccak-p[1600, 12]` core operating
/// directly on 25 `v128` (`i64x2`) lane vectors. Consumes each row's inputs before materializing
/// the next row's `rho`/`pi`/`chi` temporaries (peak live <= 30 `v128` registers), avoiding
/// NEON/XMM register spills inside V8/Wasmtime JITs and allowing streaming PRGs to run multiple
/// squeeze permutations without transposing back to scalar `[u64; 25]` between blocks.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
pub fn keccak_p12_x2_wasm_core(a: &mut [core::arch::wasm32::v128; 25]) {
    keccak_p_x2_wasm_core::<12>(a);
}

#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
#[inline]
fn keccak_p_x2_wasm_core<const ROUNDS: usize>(a: &mut [core::arch::wasm32::v128; 25]) {
    use core::arch::wasm32::*;

    #[inline(always)]
    fn rol<const R: u32, const NR: u32>(v: v128) -> v128 {
        v128_or(i64x2_shl(v, R), u64x2_shr(v, NR))
    }
    #[inline(always)]
    fn chi(x: v128, y: v128, z: v128) -> v128 {
        v128_xor(x, v128_andnot(z, y))
    }

    let (
        mut a00, mut a01, mut a02, mut a03, mut a04,
        mut a05, mut a06, mut a07, mut a08, mut a09,
        mut a10, mut a11, mut a12, mut a13, mut a14,
        mut a15, mut a16, mut a17, mut a18, mut a19,
        mut a20, mut a21, mut a22, mut a23, mut a24,
    ) = (
        a[0], a[1], a[2], a[3], a[4],
        a[5], a[6], a[7], a[8], a[9],
        a[10], a[11], a[12], a[13], a[14],
        a[15], a[16], a[17], a[18], a[19],
        a[20], a[21], a[22], a[23], a[24],
    );

    for &rc in &RC[24 - ROUNDS..] {
        let c0 = v128_xor(v128_xor(v128_xor(a00, a05), v128_xor(a10, a15)), a20);
        let c1 = v128_xor(v128_xor(v128_xor(a01, a06), v128_xor(a11, a16)), a21);
        let c2 = v128_xor(v128_xor(v128_xor(a02, a07), v128_xor(a12, a17)), a22);
        let c3 = v128_xor(v128_xor(v128_xor(a03, a08), v128_xor(a13, a18)), a23);
        let c4 = v128_xor(v128_xor(v128_xor(a04, a09), v128_xor(a14, a19)), a24);

        let d0 = v128_xor(c4, rol::<1, 63>(c1));
        let d1 = v128_xor(c0, rol::<1, 63>(c2));
        let d2 = v128_xor(c1, rol::<1, 63>(c3));
        let d3 = v128_xor(c2, rol::<1, 63>(c4));
        let d4 = v128_xor(c3, rol::<1, 63>(c0));

        a00 = v128_xor(a00, d0);
        a05 = v128_xor(a05, d0);
        a10 = v128_xor(a10, d0);
        a15 = v128_xor(a15, d0);
        a20 = v128_xor(a20, d0);

        a01 = v128_xor(a01, d1);
        a06 = v128_xor(a06, d1);
        a11 = v128_xor(a11, d1);
        a16 = v128_xor(a16, d1);
        a21 = v128_xor(a21, d1);

        a02 = v128_xor(a02, d2);
        a07 = v128_xor(a07, d2);
        a12 = v128_xor(a12, d2);
        a17 = v128_xor(a17, d2);
        a22 = v128_xor(a22, d2);

        a03 = v128_xor(a03, d3);
        a08 = v128_xor(a08, d3);
        a13 = v128_xor(a13, d3);
        a18 = v128_xor(a18, d3);
        a23 = v128_xor(a23, d3);

        a04 = v128_xor(a04, d4);
        a09 = v128_xor(a09, d4);
        a14 = v128_xor(a14, d4);
        a19 = v128_xor(a19, d4);
        a24 = v128_xor(a24, d4);

        // Row 0 consumes (a00, a06, a12, a18, a24).
        let b0 = a00;
        let b1 = rol::<44, 20>(a06);
        let b2 = rol::<43, 21>(a12);
        let b3 = rol::<21, 43>(a18);
        let b4 = rol::<14, 50>(a24);
        let n00 = v128_xor(chi(b0, b1, b2), u64x2_splat(rc));
        let n01 = chi(b1, b2, b3);
        let n02 = chi(b2, b3, b4);
        let n03 = chi(b3, b4, b0);
        let n04 = chi(b4, b0, b1);

        // Row 1 consumes (a03, a09, a10, a16, a22).
        let b0 = rol::<28, 36>(a03);
        let b1 = rol::<20, 44>(a09);
        let b2 = rol::<3, 61>(a10);
        let b3 = rol::<45, 19>(a16);
        let b4 = rol::<61, 3>(a22);
        let n05 = chi(b0, b1, b2);
        let n06 = chi(b1, b2, b3);
        let n07 = chi(b2, b3, b4);
        let n08 = chi(b3, b4, b0);
        let n09 = chi(b4, b0, b1);

        // Row 2 consumes (a01, a07, a13, a19, a20).
        let b0 = rol::<1, 63>(a01);
        let b1 = rol::<6, 58>(a07);
        let b2 = rol::<25, 39>(a13);
        let b3 = rol::<8, 56>(a19);
        let b4 = rol::<18, 46>(a20);
        let n10 = chi(b0, b1, b2);
        let n11 = chi(b1, b2, b3);
        let n12 = chi(b2, b3, b4);
        let n13 = chi(b3, b4, b0);
        let n14 = chi(b4, b0, b1);

        // Row 3 consumes (a04, a05, a11, a17, a23).
        let b0 = rol::<27, 37>(a04);
        let b1 = rol::<36, 28>(a05);
        let b2 = rol::<10, 54>(a11);
        let b3 = rol::<15, 49>(a17);
        let b4 = rol::<56, 8>(a23);
        let n15 = chi(b0, b1, b2);
        let n16 = chi(b1, b2, b3);
        let n17 = chi(b2, b3, b4);
        let n18 = chi(b3, b4, b0);
        let n19 = chi(b4, b0, b1);

        // Row 4 consumes (a02, a08, a14, a15, a21).
        let b0 = rol::<62, 2>(a02);
        let b1 = rol::<55, 9>(a08);
        let b2 = rol::<39, 25>(a14);
        let b3 = rol::<41, 23>(a15);
        let b4 = rol::<2, 62>(a21);
        let n20 = chi(b0, b1, b2);
        let n21 = chi(b1, b2, b3);
        let n22 = chi(b2, b3, b4);
        let n23 = chi(b3, b4, b0);
        let n24 = chi(b4, b0, b1);

        (
            a00, a01, a02, a03, a04, a05, a06, a07, a08, a09, a10, a11, a12,
            a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
        ) = (
            n00, n01, n02, n03, n04, n05, n06, n07, n08, n09, n10, n11, n12,
            n13, n14, n15, n16, n17, n18, n19, n20, n21, n22, n23, n24,
        );
    }

    *a = [
        a00, a01, a02, a03, a04, a05, a06, a07, a08, a09, a10, a11, a12,
        a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24,
    ];
}

/// Two Keccak states per `v128` (`i64x2`), the `wasm32` `simd128` counterpart of the NEON kernel.
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
fn keccak_p_x2_wasm<const ROUNDS: usize>(states: &mut [State]) {
    use core::arch::wasm32::*;
    debug_assert_eq!(states.len(), 2);

    let mut a = [u64x2_splat(0); 25];
    for lane in 0..25 {
        a[lane] = u64x2(states[0][lane], states[1][lane]);
    }
    keccak_p_x2_wasm_core::<ROUNDS>(&mut a);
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
    fn store_digest_accepts_exact_word_count() {
        fn check<const N: usize>() {
            let words = [0x0706050403020100, 0x0f0e0d0c0b0a0908];
            let mut out = [0; N];
            store_digest(&words[..N.div_ceil(8)], &mut out);
            assert_eq!(out, core::array::from_fn(|i| i as u8));
        }
        check::<0>();
        check::<7>();
        check::<8>();
        check::<9>();
        check::<16>();
    }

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
    fn simd_keccak_f_matches_scalar_on_all_widths() {
        let mut rng = SplitMix64::new(0xFEED_2468);
        for len in 0..=33 {
            let mut got: Vec<State> = (0..len).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mut expect = got.clone();
            keccak_f_batch(&mut got);
            for s in &mut expect {
                crate::keccak::keccak_f(s);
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

    #[test]
    fn simd_hash_nodes32_and_salted_match_scalar() {
        use crate::keccak::{DIGEST32_BYTES, hash_salted_node, turboshake256};
        let mut rng = SplitMix64::new(0xCAFE_1234);
        let salt = [0x3Cu8; 32];
        for pairs in [0usize, 1, 2, 3, 4, 7, 8, 9, 15, 16, 25] {
            let children: Vec<Digest32> = (0..2 * pairs)
                .map(|_| {
                    let mut d = [0u8; DIGEST32_BYTES];
                    for chunk in d.chunks_exact_mut(8) {
                        chunk.copy_from_slice(&rng.next_u64().to_le_bytes());
                    }
                    d
                })
                .collect();
            let mut got32 = vec![[0u8; DIGEST32_BYTES]; pairs];
            hash_nodes32_batch(&children, &mut got32);
            for j in 0..pairs {
                let mut cat = [0u8; 64];
                cat[..32].copy_from_slice(&children[2 * j]);
                cat[32..].copy_from_slice(&children[2 * j + 1]);
                let mut want = [0u8; DIGEST32_BYTES];
                turboshake256(&cat, DOMAIN_NODE, &mut want);
                assert_eq!(got32[j], want, "nodes32 pair {j}/{pairs}");
            }

            let mut got_salted = vec![[0u8; DIGEST32_BYTES]; pairs];
            hash_salted_nodes_batch(&salt, 1024, &children, &mut got_salted);
            for j in 0..pairs {
                assert_eq!(
                    got_salted[j],
                    hash_salted_node(&salt, 1024 + j as u64, &children[2 * j], &children[2 * j + 1]),
                    "salted pair {j}/{pairs}"
                );
            }
        }
        #[cfg(target_arch = "x86_64")]
        if std::arch::is_x86_feature_detected!("avx512f") && std::arch::is_x86_feature_detected!("avx2") {
            let orig: Vec<State> = (0..8).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
            let mut avx512_s = orig.clone();
            let mut avx2_s = orig.clone();
            let mut scalar_s = orig;
            unsafe {
                keccak_p_x8_avx512::<12>(&mut avx512_s);
                keccak_p_x4_avx2::<12>(&mut avx2_s[..4]);
                keccak_p_x4_avx2::<12>(&mut avx2_s[4..]);
            }
            for s in &mut scalar_s {
                keccak_p(s, 12);
            }
            assert_eq!(avx512_s, scalar_s, "avx512x8 vs scalar");
            assert_eq!(avx2_s, scalar_s, "avx2x4 vs scalar");
        }
    }

    fn random_digests<const N: usize>(rng: &mut SplitMix64, count: usize) -> Vec<[u8; N]> {
        (0..count)
            .map(|_| {
                let mut d = [0u8; N];
                for chunk in d.chunks_mut(8) {
                    let w = rng.next_u64().to_le_bytes();
                    chunk.copy_from_slice(&w[..chunk.len()]);
                }
                d
            })
            .collect()
    }

    /// Every pair of a batch, against `TurboSHAKE256(left || right, DOMAIN_NODE, N)` computed by
    /// the byte sponge, at batch sizes that leave every tail of the 8-, 4- and 2-way paths.
    fn nodes_batch_is_turboshake<const N: usize>(seed: u64) {
        use crate::keccak::{hash_node_n, turboshake256};
        let mut rng = SplitMix64::new(seed);
        for pairs in [0usize, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 17, 23, 24, 25, 33] {
            let children = random_digests::<N>(&mut rng, 2 * pairs);
            let mut got = vec![[0u8; N]; pairs];
            hash_nodes_batch_n(&children, &mut got);
            for j in 0..pairs {
                let mut cat = vec![0u8; 2 * N];
                cat[..N].copy_from_slice(&children[2 * j]);
                cat[N..].copy_from_slice(&children[2 * j + 1]);
                let mut want = [0u8; N];
                turboshake256(&cat, DOMAIN_NODE, &mut want);
                assert_eq!(got[j], want, "N {N}, pair {j} of {pairs} ({:?})", backend());
                assert_eq!(hash_node_n(&children[2 * j], &children[2 * j + 1]), want, "N {N} scalar");
            }
        }
    }

    #[test]
    fn nodes_batch_at_every_width_is_turboshake() {
        nodes_batch_is_turboshake::<48>(0x4848);
        nodes_batch_is_turboshake::<50>(0x5050);
        nodes_batch_is_turboshake::<32>(0x3232);
        nodes_batch_is_turboshake::<20>(0x2020);
        nodes_batch_is_turboshake::<63>(0x6363);
    }

    #[test]
    fn simd_hash_addressed_nodes_batch_matches_turboshake_at_every_width() {
        use crate::keccak::{hash_addressed_node, turboshake256};
        let mut rng = SplitMix64::new(0xADD4_0048);
        for width in DigestWidth::ALL {
            let dw = width.bytes();
            for pairs in [0usize, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 25] {
                let mut children = random_digests::<48>(&mut rng, 2 * pairs);
                children.iter_mut().for_each(|c| c[dw..].fill(0));
                let mut got = vec![[0u8; 48]; pairs];
                let tree = 3u64;
                let level = 7u32;
                let first_idx = 100u64;
                hash_addressed_nodes_batch(width, tree, level, first_idx, &children, &mut got);
                for j in 0..pairs {
                    let idx = first_idx + j as u64;
                    let mut cat = [0u8; 120];
                    cat[..dw].copy_from_slice(&children[2 * j][..dw]);
                    cat[dw..2 * dw].copy_from_slice(&children[2 * j + 1][..dw]);
                    cat[2 * dw..2 * dw + 8].copy_from_slice(&tree.to_le_bytes());
                    cat[2 * dw + 8..2 * dw + 16].copy_from_slice(&(level as u64).to_le_bytes());
                    cat[2 * dw + 16..2 * dw + 24].copy_from_slice(&idx.to_le_bytes());
                    let mut want = [0u8; 48];
                    turboshake256(&cat[..2 * dw + 24], DOMAIN_NODE, &mut want[..dw]);
                    assert_eq!(got[j], want, "{width:?} pair {j}/{pairs}");
                    assert_eq!(hash_addressed_node(width, tree, level, idx, &children[2 * j], &children[2 * j + 1]), want);
                }
            }
        }
    }

    /// The 8-way AVX-512 node hasher against the scalar one, where the CPU has it (the dispatch
    /// test above only reaches it on such a CPU too).
    #[cfg(target_arch = "x86_64")]
    #[test]
    fn avx512_nodes_match_scalar_at_every_width() {
        fn at<const N: usize>(rng: &mut SplitMix64) {
            let children = random_digests::<N>(rng, 16);
            let mut got = vec![[0u8; N]; 8];
            // SAFETY: AVX-512F was detected by the caller.
            unsafe { hash_nodes_x8_avx512::<N>(&children, &mut got) };
            for k in 0..8 {
                let mut s = load_node_state(&children[2 * k], &children[2 * k + 1]);
                keccak_p(&mut s, 12);
                let mut want = [0u8; N];
                store_digest(&s, &mut want);
                assert_eq!(got[k], want, "N {N}, node {k}");
            }
        }
        if !std::arch::is_x86_feature_detected!("avx512f") {
            return;
        }
        let mut rng = SplitMix64::new(0xA5A5_0512);
        at::<48>(&mut rng);
        at::<50>(&mut rng);
        at::<32>(&mut rng);
        at::<20>(&mut rng);
        at::<63>(&mut rng);
    }

    #[test]
    fn node_batch_bounds_and_u64_max_overflow_rejected() {
        let salt = [0x5Au8; 32];
        let mut empty_p32: Vec<Digest32> = Vec::new();
        let mut empty_p48: Vec<Digest48> = Vec::new();
        // Empty batches succeed even at `first_index = u64::MAX`.
        assert_eq!(try_hash_nodes_batch_n::<32>(&[], &mut empty_p32), Ok(()));
        assert_eq!(try_hash_salted_nodes_batch(&salt, u64::MAX, &[], &mut empty_p32), Ok(()));
        assert_eq!(try_hash_addressed_nodes_batch(DigestWidth::W48, 1, 2, u64::MAX, &[], &mut empty_p48), Ok(()));

        // Single-element batch at `first_index = u64::MAX` succeeds (max index is `u64::MAX`).
        let ch32 = [[1u8; 32]; 2];
        let mut p32_one = [[0u8; 32]; 1];
        assert_eq!(try_hash_salted_nodes_batch(&salt, u64::MAX, &ch32, &mut p32_one), Ok(()));
        let ch48 = [[2u8; 48]; 2];
        let mut p48_one = [[0u8; 48]; 1];
        assert_eq!(try_hash_addressed_nodes_batch(DigestWidth::W48, 1, 2, u64::MAX, &ch48, &mut p48_one), Ok(()));

        // Two-element batch at `first_index = u64::MAX` overflows `u64` and must return IndexOverflow!
        let ch32_4 = [[1u8; 32]; 4];
        let mut p32_two = [[0u8; 32]; 2];
        assert_eq!(
            try_hash_salted_nodes_batch(&salt, u64::MAX, &ch32_4, &mut p32_two),
            Err(NodeBatchError::IndexOverflow { first_index: u64::MAX, count: 2 })
        );
        let ch48_4 = [[2u8; 48]; 4];
        let mut p48_two = [[0u8; 48]; 2];
        assert_eq!(
            try_hash_addressed_nodes_batch(DigestWidth::W48, 1, 2, u64::MAX, &ch48_4, &mut p48_two),
            Err(NodeBatchError::IndexOverflow { first_index: u64::MAX, count: 2 })
        );

        // Short children rejected in every build profile!
        assert_eq!(
            try_hash_nodes_batch_n::<32>(&ch32[..1], &mut p32_one),
            Err(NodeBatchError::InsufficientChildren { needed: 2, got: 1 })
        );
        assert_eq!(
            try_hash_salted_nodes_batch(&salt, 0, &ch32[..1], &mut p32_one),
            Err(NodeBatchError::InsufficientChildren { needed: 2, got: 1 })
        );
        assert_eq!(
            try_hash_addressed_nodes_batch(DigestWidth::W48, 1, 2, 0, &ch48[..1], &mut p48_one),
            Err(NodeBatchError::InsufficientChildren { needed: 2, got: 1 })
        );
    }
}
