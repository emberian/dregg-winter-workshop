//! Hashing of zk-Hem v2: 400-bit digests, the Fiat-Shamir transcript with a 400-bit chain
//! value, Merkle trees with Steiner-pruned multiproofs, and Stage-0 salts.
//!
//! Both profiles use the Keccak sponge of v1 with capacity 512 (cSHAKE256 or TurboSHAKE256)
//! and squeeze 50 bytes. Every use has its own customization string, distinct from all v1
//! strings, so no v2 hash input is a v1 hash input. Frames are unambiguous: a tree input starts
//! with a tag byte and has a length fixed by the tag and the public geometry; a transcript
//! input is a sequence of length-prefixed fields.

use alloc::vec;
use alloc::vec::Vec;

use super::field5::Fp5;
use super::params::{DIGEST_BYTES, EXT_BYTES, Profile, SALT_BYTES, TREE_NONCE_BYTES};
use crate::field::{Goldilocks, GoldilocksOps as _};
use crate::sponge::{
    cshake256_from_midstate_32_x4_wipe, cshake256_from_midstate_32_x8_wipe,
    cshake256_from_midstate_50_x4, cshake256_from_midstate_50_x4_wipe,
    cshake256_from_midstate_50_x8, cshake256_from_midstate_50_x8_wipe,
    cshake256_from_midstate_into, cshake256_static_midstate,
    turboshake256_from_midstate_32_x4_wipe, turboshake256_from_midstate_32_x8_wipe,
    turboshake256_from_midstate_50_x4, turboshake256_from_midstate_50_x4_wipe,
    turboshake256_from_midstate_50_x8, turboshake256_from_midstate_50_x8_wipe,
    turboshake256_from_midstate_into, turboshake256_static_midstate,
};

/// A Merkle digest or a transcript chain value.
pub type Digest = [u8; DIGEST_BYTES];

const TREE_CUSTOM: &[u8] = b"QSAG.ZKHEM2.TREE/v1";
const FS_CUSTOM: &[u8] = b"QSAG.ZKHEM2.FS/v1";
const TREE_MIDSTATE: [u64; 25] = cshake256_static_midstate(TREE_CUSTOM);
const FS_MIDSTATE: [u64; 25] = cshake256_static_midstate(FS_CUSTOM);
const TURBO_TREE_MIDSTATE: [u64; 25] = turboshake256_static_midstate(TREE_CUSTOM);
const TURBO_FS_MIDSTATE: [u64; 25] = turboshake256_static_midstate(FS_CUSTOM);

const TAG_NODE: u8 = 0x00;
const TAG_ROOT: u8 = 0x01;
const TAG_SALT: u8 = 0x02;
const TAG_LEAF_STAGE0: u8 = 0x10;
const TAG_LEAF_EXT: u8 = 0x12;

/// Largest tree depth a v2 verifier accepts.
pub const MAX_LOG_LEAVES: usize = 28;

/// The hash of a profile, in its two domains.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Hasher {
    turbo: bool,
    turbo_fs_domain: &'static [u64; 25],
}

impl Hasher {
    pub const fn new(profile: Profile) -> Self {
        Self {
            turbo: profile.uses_turboshake(),
            turbo_fs_domain: &TURBO_FS_MIDSTATE,
        }
    }

    #[inline]
    fn tree_into(self, input: &[u8], out: &mut [u8]) {
        if self.turbo {
            turboshake256_from_midstate_into(&TURBO_TREE_MIDSTATE, input, out);
        } else {
            cshake256_from_midstate_into(&TREE_MIDSTATE, input, out);
        }
    }

    #[inline]
    #[cfg(feature = "vulkan")]
    pub(crate) fn tree_midstate(self) -> &'static [u64; 25] {
        if self.turbo {
            &TURBO_TREE_MIDSTATE
        } else {
            &TREE_MIDSTATE
        }
    }
    fn tree(self, input: &[u8]) -> Digest {
        let mut out = [0u8; DIGEST_BYTES];
        self.tree_into(input, &mut out);
        out
    }

    #[inline]
    fn tree_32_x4_wipe(self, inputs: [&[u8]; 4]) -> [[u8; SALT_BYTES]; 4] {
        if self.turbo {
            turboshake256_from_midstate_32_x4_wipe(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_32_x4_wipe(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn tree_32_x8_wipe(self, inputs: [&[u8]; 8]) -> [[u8; SALT_BYTES]; 8] {
        if self.turbo {
            turboshake256_from_midstate_32_x8_wipe(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_32_x8_wipe(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn tree_50_x4(self, inputs: [&[u8]; 4]) -> [Digest; 4] {
        if self.turbo {
            turboshake256_from_midstate_50_x4(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_50_x4(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn tree_50_x8(self, inputs: [&[u8]; 8]) -> [Digest; 8] {
        if self.turbo {
            turboshake256_from_midstate_50_x8(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_50_x8(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn tree_50_x4_wipe(self, inputs: [&[u8]; 4]) -> [Digest; 4] {
        if self.turbo {
            turboshake256_from_midstate_50_x4_wipe(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_50_x4_wipe(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn tree_50_x8_wipe(self, inputs: [&[u8]; 8]) -> [Digest; 8] {
        if self.turbo {
            turboshake256_from_midstate_50_x8_wipe(&TURBO_TREE_MIDSTATE, inputs)
        } else {
            cshake256_from_midstate_50_x8_wipe(&TREE_MIDSTATE, inputs)
        }
    }

    #[inline]
    fn fs_into(self, input: &[u8], out: &mut [u8]) {
        if self.turbo {
            turboshake256_from_midstate_into(self.turbo_fs_domain, input, out);
        } else {
            cshake256_from_midstate_into(&FS_MIDSTATE, input, out);
        }
    }

    /// Internal node `node_idx` (heap numbering, the top node is 1): 105 bytes.
    #[inline]
    pub fn node(self, node_idx: u32, left: &Digest, right: &Digest) -> Digest {
        let mut buf = [0u8; 5 + 2 * DIGEST_BYTES];
        buf[0] = TAG_NODE;
        buf[1..5].copy_from_slice(&node_idx.to_le_bytes());
        buf[5..5 + DIGEST_BYTES].copy_from_slice(left);
        buf[5 + DIGEST_BYTES..].copy_from_slice(right);
        self.tree(&buf)
    }

    /// The commitment: the top node bound to the stage and the depth of its tree.
    #[inline]
    pub fn root(self, stage: u8, log_leaves: u8, top: &Digest) -> Digest {
        let mut buf = [0u8; 3 + DIGEST_BYTES];
        buf[0] = TAG_ROOT;
        buf[1] = stage;
        buf[2] = log_leaves;
        buf[3..].copy_from_slice(top);
        self.tree(&buf)
    }

    /// Salt of Stage-0 leaf `leaf_idx` from the prover's secret salt seed.
    #[inline]
    pub fn salt(self, salt_seed: &[u8; 32], leaf_idx: u32) -> [u8; SALT_BYTES] {
        let mut buf = [0u8; 37];
        buf[0] = TAG_SALT;
        buf[1..33].copy_from_slice(salt_seed);
        buf[33..].copy_from_slice(&leaf_idx.to_le_bytes());
        let mut out = [0u8; SALT_BYTES];
        self.tree_into(&buf, &mut out);
        qsag_asm::volatile_fill(&mut buf, 0u8);
        out
    }

    /// Stage-0 leaf: the per-tree 256-bit nonce, the per-leaf salt, the symbols of the table
    /// codeword on one fiber and the symbol of the mask codeword at the point below the fiber.
    ///
    /// Binding `tree_nonce` into every Stage-0 leaf domain-separates Stage-0 trees across
    /// proofs and split-share committers, eliminating the `|D'|` multi-proof salt birthday
    /// factor (cross-proof collision probability drops to `binom(P, 2) / 2^256`).
    pub fn leaf_stage0(
        self,
        tree_nonce: &[u8; TREE_NONCE_BYTES],
        leaf_idx: u32,
        salt: &[u8; SALT_BYTES],
        z: &[Goldilocks],
        r: Fp5,
    ) -> Digest {
        debug_assert!(z.len().is_power_of_two() && z.len() <= 64);
        let mut buf = [0u8; 6 + TREE_NONCE_BYTES + SALT_BYTES + 8 * 64 + EXT_BYTES];
        let header = 6 + TREE_NONCE_BYTES + SALT_BYTES;
        let used = header + 8 * z.len() + EXT_BYTES;
        buf[0] = TAG_LEAF_STAGE0;
        buf[1] = z.len().trailing_zeros() as u8;
        buf[2..6].copy_from_slice(&leaf_idx.to_le_bytes());
        buf[6..6 + TREE_NONCE_BYTES].copy_from_slice(tree_nonce);
        buf[6 + TREE_NONCE_BYTES..header].copy_from_slice(salt);
        let (zs, rs) = buf[header..used].split_at_mut(8 * z.len());
        for (dst, v) in zs.as_chunks_mut::<8>().0.iter_mut().zip(z) {
            *dst = v.to_le_bytes();
        }
        rs.copy_from_slice(&r.to_le_bytes());
        let out = self.tree(&buf[..used]);
        qsag_asm::volatile_fill(&mut buf, 0u8);
        out
    }

    /// Batched 4x/8x SIMD Stage-0 salt derivation (bit-identical to [`Self::salt`], wiping secrets).
    pub fn salts_batch(self, salt_seed: &[u8; 32], indices: &[u32], out: &mut [[u8; SALT_BYTES]]) {
        debug_assert_eq!(indices.len(), out.len());
        let pack = |leaf_idx: u32| -> [u8; 37] {
            let mut buf = [0u8; 37];
            buf[0] = TAG_SALT;
            buf[1..33].copy_from_slice(salt_seed);
            buf[33..].copy_from_slice(&leaf_idx.to_le_bytes());
            buf
        };
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= indices.len() {
                let mut bufs: [[u8; 37]; 8] = core::array::from_fn(|k| pack(indices[i + k]));
                let refs: [&[u8]; 8] = core::array::from_fn(|k| bufs[k].as_slice());
                let salts = self.tree_32_x8_wipe(refs);
                out[i..i + 8].copy_from_slice(&salts);
                for b in &mut bufs {
                    qsag_asm::volatile_fill(b, 0u8);
                }
                i += 8;
            }
        }
        while i + 4 <= indices.len() {
            let mut bufs: [[u8; 37]; 4] = core::array::from_fn(|k| pack(indices[i + k]));
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let salts = self.tree_32_x4_wipe(refs);
            out[i..i + 4].copy_from_slice(&salts);
            for b in &mut bufs {
                qsag_asm::volatile_fill(b, 0u8);
            }
            i += 4;
        }
        let rem = indices.len() - i;
        if rem >= 2 {
            let mut bufs: [[u8; 37]; 4] =
                core::array::from_fn(|k| pack(indices[i + k.min(rem - 1)]));
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let salts = self.tree_32_x4_wipe(refs);
            out[i..i + rem].copy_from_slice(&salts[..rem]);
            for b in &mut bufs {
                qsag_asm::volatile_fill(b, 0u8);
            }
        } else if rem == 1 {
            out[i] = self.salt(salt_seed, indices[i]);
        }
    }

    /// Hash a contiguous range of Stage-0 leaves `[start_idx .. start_idx + out.len()]` directly
    /// from `(z_code, r_code)` via 4x/8x SIMD Keccak (zero per-leaf heap allocations, full secret wipe).
    #[allow(clippy::too_many_arguments)]
    pub fn leaves_stage0_from_code(
        self,
        tree_nonce: &[u8; TREE_NONCE_BYTES],
        salt_seed: &[u8; 32],
        start_idx: usize,
        z_code: &[Goldilocks],
        fibers: usize,
        arity: usize,
        r_code: &[Fp5],
        out: &mut [Digest],
    ) {
        debug_assert!(arity.is_power_of_two() && arity <= 64);
        let log_arity = arity.trailing_zeros() as u8;
        let header = 6 + TREE_NONCE_BYTES + SALT_BYTES;
        let used = header + 8 * arity + EXT_BYTES;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = qsag_core::wipe::SecretBuffer::new(vec![0u8; lanes * used]);
        let fill_leaf = |dst: &mut [u8], j: usize, salt: &[u8; SALT_BYTES]| {
            dst[0] = TAG_LEAF_STAGE0;
            dst[1] = log_arity;
            dst[2..6].copy_from_slice(&(j as u32).to_le_bytes());
            dst[6..6 + TREE_NONCE_BYTES].copy_from_slice(tree_nonce);
            dst[6 + TREE_NONCE_BYTES..header].copy_from_slice(salt);
            let (zs, rs) = dst[header..used].split_at_mut(8 * arity);
            for (t, chunk) in zs.as_chunks_mut::<8>().0.iter_mut().enumerate() {
                *chunk = z_code[j + t * fibers].to_le_bytes();
            }
            rs.copy_from_slice(&r_code[j].to_le_bytes());
        };
        let mut pos = 0usize;
        if avx512 {
            let mut salts = [[0u8; SALT_BYTES]; 8];
            while pos + 8 <= out.len() {
                let idxs: [u32; 8] = core::array::from_fn(|k| (start_idx + pos + k) as u32);
                self.salts_batch(salt_seed, &idxs, &mut salts);
                for k in 0..8 {
                    fill_leaf(
                        &mut frame_buf[k * used..(k + 1) * used],
                        start_idx + pos + k,
                        &salts[k],
                    );
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8_wipe(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                for s in &mut salts {
                    qsag_asm::volatile_fill(s, 0u8);
                }
                pos += 8;
            }
        }
        let mut salts4 = [[0u8; SALT_BYTES]; 4];
        while pos + 4 <= out.len() {
            let idxs: [u32; 4] = core::array::from_fn(|k| (start_idx + pos + k) as u32);
            self.salts_batch(salt_seed, &idxs, &mut salts4);
            for k in 0..4 {
                fill_leaf(
                    &mut frame_buf[k * used..(k + 1) * used],
                    start_idx + pos + k,
                    &salts4[k],
                );
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4_wipe(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            for s in &mut salts4 {
                qsag_asm::volatile_fill(s, 0u8);
            }
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            let idxs: [u32; 4] =
                core::array::from_fn(|k| (start_idx + pos + k.min(rem - 1)) as u32);
            self.salts_batch(salt_seed, &idxs, &mut salts4);
            for k in 0..4 {
                let j = start_idx + pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], j, &salts4[k]);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4_wipe(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
            for s in &mut salts4 {
                qsag_asm::volatile_fill(s, 0u8);
            }
        } else if rem == 1 {
            let j = start_idx + pos;
            let mut salt = self.salt(salt_seed, j as u32);
            fill_leaf(&mut frame_buf[..used], j, &salt);
            out[pos] = self.tree(&frame_buf[..used]);
            qsag_asm::volatile_fill(&mut salt, 0u8);
        }
    }

    /// Batched 4x/8x SIMD Stage-0 leaf hashing for opened verifier queries.
    pub fn leaves_stage0_batch(
        self,
        tree_nonce: &[u8; TREE_NONCE_BYTES],
        indices: &[usize],
        leaves: &[super::pcs::Stage0Leaf],
        out: &mut [Digest],
    ) {
        debug_assert_eq!(indices.len(), leaves.len());
        debug_assert_eq!(indices.len(), out.len());
        if leaves.is_empty() {
            return;
        }
        let arity = leaves[0].z.len();
        debug_assert!(arity.is_power_of_two() && arity <= 64);
        let log_arity = arity.trailing_zeros() as u8;
        let header = 6 + TREE_NONCE_BYTES + SALT_BYTES;
        let used = header + 8 * arity + EXT_BYTES;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = vec![0u8; lanes * used];
        let fill_leaf = |dst: &mut [u8], j: usize, leaf: &super::pcs::Stage0Leaf| {
            debug_assert_eq!(leaf.z.len(), arity);
            dst[0] = TAG_LEAF_STAGE0;
            dst[1] = log_arity;
            dst[2..6].copy_from_slice(&(j as u32).to_le_bytes());
            dst[6..6 + TREE_NONCE_BYTES].copy_from_slice(tree_nonce);
            dst[6 + TREE_NONCE_BYTES..header].copy_from_slice(&leaf.salt);
            let (zs, rs) = dst[header..used].split_at_mut(8 * arity);
            for (chunk, v) in zs.as_chunks_mut::<8>().0.iter_mut().zip(&leaf.z) {
                *chunk = v.to_le_bytes();
            }
            rs.copy_from_slice(&leaf.r.to_le_bytes());
        };
        let mut pos = 0usize;
        if avx512 {
            while pos + 8 <= out.len() {
                for k in 0..8 {
                    fill_leaf(
                        &mut frame_buf[k * used..(k + 1) * used],
                        indices[pos + k],
                        &leaves[pos + k],
                    );
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                pos += 8;
            }
        }
        while pos + 4 <= out.len() {
            for k in 0..4 {
                fill_leaf(
                    &mut frame_buf[k * used..(k + 1) * used],
                    indices[pos + k],
                    &leaves[pos + k],
                );
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            for k in 0..4 {
                let idx = pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], indices[idx], &leaves[idx]);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[pos] = self.leaf_stage0(
                tree_nonce,
                indices[pos] as u32,
                &leaves[pos].salt,
                &leaves[pos].z,
                leaves[pos].r,
            );
        }
    }

    /// One fiber from every table in an interleaved IVC commitment. The
    /// little-endian width-minus-one bounds the encoded symbols per leaf.
    pub(in crate::zk_hem) fn leaf_interleaved(
        self,
        nonce: &[u8; 32],
        index: u32,
        salt: &[u8; 32],
        arity: usize,
        z: &[Goldilocks],
        mask: Fp5,
    ) -> Option<Digest> {
        let width = u16::try_from(z.len().checked_sub(1)?).ok()?;
        let mut bytes = qsag_core::wipe::SecretBuffer::new(Vec::with_capacity(112 + 8 * z.len()));
        bytes.extend_from_slice(&[0x13, arity.ilog2() as u8]);
        bytes.extend_from_slice(&width.to_le_bytes());
        bytes.extend_from_slice(&index.to_le_bytes());
        bytes.extend_from_slice(nonce);
        bytes.extend_from_slice(salt);
        for x in z {
            bytes.extend_from_slice(&x.to_le_bytes());
        }
        bytes.extend_from_slice(&mask.to_le_bytes());
        Some(self.tree(&bytes))
    }

    /// Batched 4x/8x SIMD interleaved Stage-0 leaf hashing directly from `codes` (zero per-leaf
    /// heap allocation, full secret zeroization).
    #[allow(clippy::too_many_arguments)]
    pub(in crate::zk_hem) fn leaves_interleaved_from_codes(
        self,
        nonce: &[u8; 32],
        salt_seed: &[u8; 32],
        start_idx: usize,
        codes: &[Vec<Goldilocks>],
        fibers: usize,
        arity: usize,
        mask_code: &[Fp5],
        out: &mut [Digest],
    ) -> Option<()> {
        let words = codes.len().checked_mul(arity)?;
        let width = u16::try_from(words.checked_sub(1)?).ok()?;
        let log_arity = arity.ilog2() as u8;
        let header = 72usize; // 2 + 2 + 4 + 32 + 32
        let used = header + 8 * words + EXT_BYTES;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = qsag_core::wipe::SecretBuffer::new(vec![0u8; lanes * used]);
        let fill_leaf = |dst: &mut [u8], j: usize, salt: &[u8; 32]| {
            dst[0] = 0x13;
            dst[1] = log_arity;
            dst[2..4].copy_from_slice(&width.to_le_bytes());
            dst[4..8].copy_from_slice(&(j as u32).to_le_bytes());
            dst[8..40].copy_from_slice(nonce);
            dst[40..72].copy_from_slice(salt);
            let mut off = header;
            for code in codes {
                for t in 0..arity {
                    dst[off..off + 8].copy_from_slice(&code[j + t * fibers].to_le_bytes());
                    off += 8;
                }
            }
            dst[off..used].copy_from_slice(&mask_code[j].to_le_bytes());
        };
        let mut pos = 0usize;
        if avx512 {
            let mut salts = [[0u8; SALT_BYTES]; 8];
            while pos + 8 <= out.len() {
                let idxs: [u32; 8] = core::array::from_fn(|k| (start_idx + pos + k) as u32);
                self.salts_batch(salt_seed, &idxs, &mut salts);
                for k in 0..8 {
                    fill_leaf(
                        &mut frame_buf[k * used..(k + 1) * used],
                        start_idx + pos + k,
                        &salts[k],
                    );
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8_wipe(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                for s in &mut salts {
                    qsag_asm::volatile_fill(s, 0u8);
                }
                pos += 8;
            }
        }
        let mut salts4 = [[0u8; SALT_BYTES]; 4];
        while pos + 4 <= out.len() {
            let idxs: [u32; 4] = core::array::from_fn(|k| (start_idx + pos + k) as u32);
            self.salts_batch(salt_seed, &idxs, &mut salts4);
            for k in 0..4 {
                fill_leaf(
                    &mut frame_buf[k * used..(k + 1) * used],
                    start_idx + pos + k,
                    &salts4[k],
                );
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4_wipe(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            for s in &mut salts4 {
                qsag_asm::volatile_fill(s, 0u8);
            }
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            let idxs: [u32; 4] =
                core::array::from_fn(|k| (start_idx + pos + k.min(rem - 1)) as u32);
            self.salts_batch(salt_seed, &idxs, &mut salts4);
            for k in 0..4 {
                let j = start_idx + pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], j, &salts4[k]);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4_wipe(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
            for s in &mut salts4 {
                qsag_asm::volatile_fill(s, 0u8);
            }
        } else if rem == 1 {
            let j = start_idx + pos;
            let mut salt = self.salt(salt_seed, j as u32);
            fill_leaf(&mut frame_buf[..used], j, &salt);
            out[pos] = self.tree(&frame_buf[..used]);
            qsag_asm::volatile_fill(&mut salt, 0u8);
        }
        Some(())
    }

    /// Batched 4x/8x SIMD interleaved leaf hashing for verifier queries.
    pub(in crate::zk_hem) fn leaves_interleaved_batch(
        self,
        nonce: &[u8; 32],
        arity: usize,
        words: usize,
        indices: &[usize],
        leaves: &[super::pcs::Stage0Leaf],
        out: &mut [Digest],
    ) -> Option<()> {
        debug_assert_eq!(indices.len(), leaves.len());
        debug_assert_eq!(indices.len(), out.len());
        let width = u16::try_from(words.checked_sub(1)?).ok()?;
        if leaves.is_empty() {
            return Some(());
        }
        let log_arity = arity.ilog2() as u8;
        let header = 72usize;
        let used = header + 8 * words + EXT_BYTES;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = vec![0u8; lanes * used];
        let fill_leaf = |dst: &mut [u8], j: usize, leaf: &super::pcs::Stage0Leaf| -> Option<()> {
            if leaf.z.len() != words {
                return None;
            }
            dst[0] = 0x13;
            dst[1] = log_arity;
            dst[2..4].copy_from_slice(&width.to_le_bytes());
            dst[4..8].copy_from_slice(&(j as u32).to_le_bytes());
            dst[8..40].copy_from_slice(nonce);
            dst[40..72].copy_from_slice(&leaf.salt);
            let (zs, rs) = dst[header..used].split_at_mut(8 * words);
            for (chunk, v) in zs.as_chunks_mut::<8>().0.iter_mut().zip(&leaf.z) {
                *chunk = v.to_le_bytes();
            }
            rs.copy_from_slice(&leaf.r.to_le_bytes());
            Some(())
        };
        let mut pos = 0usize;
        if avx512 {
            while pos + 8 <= out.len() {
                for k in 0..8 {
                    fill_leaf(
                        &mut frame_buf[k * used..(k + 1) * used],
                        indices[pos + k],
                        &leaves[pos + k],
                    )?;
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                pos += 8;
            }
        }
        while pos + 4 <= out.len() {
            for k in 0..4 {
                fill_leaf(
                    &mut frame_buf[k * used..(k + 1) * used],
                    indices[pos + k],
                    &leaves[pos + k],
                )?;
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            for k in 0..4 {
                let idx = pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], indices[idx], &leaves[idx])?;
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            let leaf = &leaves[pos];
            if leaf.z.len() != words {
                return None;
            }
            out[pos] = self.leaf_interleaved(
                nonce,
                indices[pos] as u32,
                &leaf.salt,
                arity,
                &leaf.z,
                leaf.r,
            )?;
        }
        Some(())
    }

    /// Leaf of a later stage: the symbols of a challenge-field codeword on one fiber.
    pub fn leaf_ext(self, stage: u8, leaf_idx: u32, vals: &[Fp5]) -> Digest {
        debug_assert!(vals.len().is_power_of_two() && vals.len() <= 64);
        let mut buf = [0u8; 7 + EXT_BYTES * 64];
        let used = 7 + EXT_BYTES * vals.len();
        buf[0] = TAG_LEAF_EXT;
        buf[1] = stage;
        buf[2] = vals.len().trailing_zeros() as u8;
        buf[3..7].copy_from_slice(&leaf_idx.to_le_bytes());
        for (dst, v) in buf[7..used]
            .as_chunks_mut::<EXT_BYTES>()
            .0
            .iter_mut()
            .zip(vals)
        {
            *dst = v.to_le_bytes();
        }
        self.tree(&buf[..used])
    }

    /// Hash a contiguous range of Stage `1..` extension leaves `[start_idx .. start_idx + out.len()]`
    /// directly from `code` via 4x/8x SIMD Keccak (zero per-leaf heap allocations).
    pub fn leaves_ext_from_code(
        self,
        stage: u8,
        start_idx: usize,
        code: &[Fp5],
        fibers: usize,
        arity: usize,
        out: &mut [Digest],
    ) {
        debug_assert!(arity.is_power_of_two() && arity <= 64);
        let log_arity = arity.trailing_zeros() as u8;
        let used = 7 + EXT_BYTES * arity;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = vec![0u8; lanes * used];
        let fill_leaf = |dst: &mut [u8], j: usize| {
            dst[0] = TAG_LEAF_EXT;
            dst[1] = stage;
            dst[2] = log_arity;
            dst[3..7].copy_from_slice(&(j as u32).to_le_bytes());
            for (t, chunk) in dst[7..used].as_chunks_mut::<EXT_BYTES>().0.iter_mut().enumerate() {
                *chunk = code[j + t * fibers].to_le_bytes();
            }
        };
        let mut pos = 0usize;
        if avx512 {
            while pos + 8 <= out.len() {
                for k in 0..8 {
                    fill_leaf(&mut frame_buf[k * used..(k + 1) * used], start_idx + pos + k);
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                pos += 8;
            }
        }
        while pos + 4 <= out.len() {
            for k in 0..4 {
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], start_idx + pos + k);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            for k in 0..4 {
                let j = start_idx + pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], j);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            fill_leaf(&mut frame_buf[..used], start_idx + pos);
            out[pos] = self.tree(&frame_buf[..used]);
        }
    }

    /// Batched 4x/8x SIMD extension leaf hashing for opened verifier queries.
    pub fn leaves_ext_batch(
        self,
        stage: u8,
        indices: &[usize],
        leaves: &[Vec<Fp5>],
        out: &mut [Digest],
    ) {
        debug_assert_eq!(indices.len(), leaves.len());
        debug_assert_eq!(indices.len(), out.len());
        if leaves.is_empty() {
            return;
        }
        let arity = leaves[0].len();
        debug_assert!(arity.is_power_of_two() && arity <= 64);
        let log_arity = arity.trailing_zeros() as u8;
        let used = 7 + EXT_BYTES * arity;
        let avx512 = qsag_asm::cpuid::probe_capabilities().avx512;
        let lanes = if avx512 { 8 } else { 4 };
        let mut frame_buf = vec![0u8; lanes * used];
        let fill_leaf = |dst: &mut [u8], j: usize, vals: &[Fp5]| {
            debug_assert_eq!(vals.len(), arity);
            dst[0] = TAG_LEAF_EXT;
            dst[1] = stage;
            dst[2] = log_arity;
            dst[3..7].copy_from_slice(&(j as u32).to_le_bytes());
            for (chunk, v) in dst[7..used].as_chunks_mut::<EXT_BYTES>().0.iter_mut().zip(vals) {
                *chunk = v.to_le_bytes();
            }
        };
        let mut pos = 0usize;
        if avx512 {
            while pos + 8 <= out.len() {
                for k in 0..8 {
                    fill_leaf(
                        &mut frame_buf[k * used..(k + 1) * used],
                        indices[pos + k],
                        &leaves[pos + k],
                    );
                }
                let refs: [&[u8]; 8] =
                    core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
                let digests = self.tree_50_x8(refs);
                out[pos..pos + 8].copy_from_slice(&digests);
                pos += 8;
            }
        }
        while pos + 4 <= out.len() {
            for k in 0..4 {
                fill_leaf(
                    &mut frame_buf[k * used..(k + 1) * used],
                    indices[pos + k],
                    &leaves[pos + k],
                );
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + 4].copy_from_slice(&digests);
            pos += 4;
        }
        let rem = out.len() - pos;
        if rem >= 2 {
            for k in 0..4 {
                let idx = pos + k.min(rem - 1);
                fill_leaf(&mut frame_buf[k * used..(k + 1) * used], indices[idx], &leaves[idx]);
            }
            let refs: [&[u8]; 4] = core::array::from_fn(|k| &frame_buf[k * used..(k + 1) * used]);
            let digests = self.tree_50_x4(refs);
            out[pos..pos + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[pos] = self.leaf_ext(stage, indices[pos] as u32, &leaves[pos]);
        }
    }
}

/// Hash operations used by the binary Canopy multiproof traversal.
pub trait CanopyHash<const N: usize>: Copy + Sync {
    fn node(self, index: u32, left: &[u8; N], right: &[u8; N]) -> [u8; N];
    fn nodes_batch(self, indices: &[u32], pairs: &[([u8; N], [u8; N])], out: &mut [[u8; N]]) {
        debug_assert_eq!(indices.len(), pairs.len());
        debug_assert_eq!(indices.len(), out.len());
        for ((dst, &idx), (left, right)) in out.iter_mut().zip(indices).zip(pairs) {
            *dst = self.node(idx, left, right);
        }
    }
    /// Hash contiguous parent slice `[start_idx .. start_idx + out.len()]` directly from packed
    /// `children` (`len == 2 * out.len()`), avoiding intermediate pair copies in [`CanopyTree::build`].
    fn nodes_from_children(self, start_idx: u32, children: &[[u8; N]], out: &mut [[u8; N]]) {
        debug_assert_eq!(children.len(), 2 * out.len());
        for (i, dst) in out.iter_mut().enumerate() {
            *dst = self.node(start_idx + i as u32, &children[2 * i], &children[2 * i + 1]);
        }
    }
    fn root(self, stage: u8, depth: u8, top: &[u8; N]) -> [u8; N];
    fn pair_order(self, u: u64, hu: [u8; N], hs: [u8; N]) -> Option<([u8; N], [u8; N])>;
}

#[inline(always)]
fn pack_zkhem_node(node_idx: u32, left: &Digest, right: &Digest) -> [u8; 5 + 2 * DIGEST_BYTES] {
    let mut buf = [0u8; 5 + 2 * DIGEST_BYTES];
    buf[0] = TAG_NODE;
    buf[1..5].copy_from_slice(&node_idx.to_le_bytes());
    buf[5..5 + DIGEST_BYTES].copy_from_slice(left);
    buf[5 + DIGEST_BYTES..].copy_from_slice(right);
    buf
}

impl CanopyHash<DIGEST_BYTES> for Hasher {
    fn node(self, index: u32, left: &Digest, right: &Digest) -> Digest {
        self.node(index, left, right)
    }
    fn nodes_batch(self, indices: &[u32], pairs: &[(Digest, Digest)], out: &mut [Digest]) {
        debug_assert_eq!(indices.len(), pairs.len());
        debug_assert_eq!(indices.len(), out.len());
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= indices.len() {
                let bufs: [[u8; 105]; 8] = core::array::from_fn(|k| {
                    pack_zkhem_node(indices[i + k], &pairs[i + k].0, &pairs[i + k].1)
                });
                let refs: [&[u8]; 8] = core::array::from_fn(|k| bufs[k].as_slice());
                let digests = if self.turbo {
                    turboshake256_from_midstate_50_x8(&TURBO_TREE_MIDSTATE, refs)
                } else {
                    cshake256_from_midstate_50_x8(&TREE_MIDSTATE, refs)
                };
                out[i..i + 8].copy_from_slice(&digests);
                i += 8;
            }
        }
        while i + 4 <= indices.len() {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                pack_zkhem_node(indices[i + k], &pairs[i + k].0, &pairs[i + k].1)
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = if self.turbo {
                turboshake256_from_midstate_50_x4(&TURBO_TREE_MIDSTATE, refs)
            } else {
                cshake256_from_midstate_50_x4(&TREE_MIDSTATE, refs)
            };
            out[i..i + 4].copy_from_slice(&digests);
            i += 4;
        }
        let rem = indices.len() - i;
        if rem >= 2 {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let idx = i + k.min(rem - 1);
                pack_zkhem_node(indices[idx], &pairs[idx].0, &pairs[idx].1)
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = if self.turbo {
                turboshake256_from_midstate_50_x4(&TURBO_TREE_MIDSTATE, refs)
            } else {
                cshake256_from_midstate_50_x4(&TREE_MIDSTATE, refs)
            };
            out[i..i + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[i] = self.node(indices[i], &pairs[i].0, &pairs[i].1);
        }
    }
    fn nodes_from_children(self, start_idx: u32, children: &[Digest], out: &mut [Digest]) {
        debug_assert_eq!(children.len(), 2 * out.len());
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= out.len() {
                let bufs: [[u8; 105]; 8] = core::array::from_fn(|k| {
                    let c = 2 * (i + k);
                    pack_zkhem_node(start_idx + (i + k) as u32, &children[c], &children[c + 1])
                });
                let refs: [&[u8]; 8] = core::array::from_fn(|k| bufs[k].as_slice());
                let digests = self.tree_50_x8(refs);
                out[i..i + 8].copy_from_slice(&digests);
                i += 8;
            }
        }
        while i + 4 <= out.len() {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let c = 2 * (i + k);
                pack_zkhem_node(start_idx + (i + k) as u32, &children[c], &children[c + 1])
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = self.tree_50_x4(refs);
            out[i..i + 4].copy_from_slice(&digests);
            i += 4;
        }
        let rem = out.len() - i;
        if rem >= 2 {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let idx = i + k.min(rem - 1);
                let c = 2 * idx;
                pack_zkhem_node(start_idx + idx as u32, &children[c], &children[c + 1])
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = self.tree_50_x4(refs);
            out[i..i + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[i] = self.node(start_idx + i as u32, &children[2 * i], &children[2 * i + 1]);
        }
    }
    fn root(self, stage: u8, depth: u8, top: &Digest) -> Digest {
        self.root(stage, depth, top)
    }
    fn pair_order(self, u: u64, hu: Digest, hs: Digest) -> Option<(Digest, Digest)> {
        qsag_whir_verified::step_merkle_pair_order_400(u, 0, hu, hs).map(|p| (p.left, p.right))
    }
}

pub type MerkleTree = CanopyTree<DIGEST_BYTES>;

pub fn verify_multiproof(
    hasher: Hasher,
    stage: u8,
    depth: usize,
    root: &Digest,
    leaves: &[(usize, Digest)],
    siblings: &[Digest],
) -> bool {
    verify_canopy(hasher, stage, depth, root, leaves, siblings)
}

/// A Merkle tree over `2^log_leaves` leaf digests, all nodes kept (`nodes[1]` is the top node,
/// leaf `i` is `nodes[2^log_leaves + i]`).
pub struct CanopyTree<const N: usize> {
    log_leaves: usize,
    nodes: Vec<[u8; N]>,
    root: [u8; N],
}

impl<const N: usize> CanopyTree<N> {
    /// Build the tree of `stage` over `leaves`, whose number is a power of two.
    pub fn build(hasher: impl CanopyHash<N>, stage: u8, leaves: Vec<[u8; N]>) -> Self {
        let n = leaves.len();
        assert!(n.is_power_of_two() && n <= 1 << MAX_LOG_LEAVES);
        let log_leaves = n.trailing_zeros() as usize;
        let mut nodes = vec![[0u8; N]; n];
        nodes.extend(leaves);
        let mut width = n / 2;
        while width >= 1 {
            let (upper, lower) = nodes.split_at_mut(2 * width);
            let children = &lower[..2 * width];
            super::pcs::par_chunks_mut(&mut upper[width..], |off, part| {
                hasher.nodes_from_children(
                    (width + off) as u32,
                    &children[2 * off..2 * (off + part.len())],
                    part,
                );
            });
            width /= 2;
        }
        let root = hasher.root(stage, log_leaves as u8, &nodes[1.min(nodes.len() - 1)]);
        Self {
            log_leaves,
            nodes,
            root,
        }
    }

    #[cfg(feature = "vulkan")]
    pub(crate) fn from_heap(hasher: impl CanopyHash<N>, stage: u8, nodes: Vec<[u8; N]>) -> Self {
        let log_leaves = (nodes.len() / 2).trailing_zeros() as usize;
        let root = hasher.root(stage, log_leaves as u8, &nodes[1]);
        Self {
            log_leaves,
            nodes,
            root,
        }
    }
    pub fn root(&self) -> [u8; N] {
        self.root
    }

    pub fn log_leaves(&self) -> usize {
        self.log_leaves
    }

    /// Sibling digests outside the subtree spanned by `sorted_leaves` (strictly increasing),
    /// bottom-up and left to right: the order [`verify_multiproof`] consumes.
    pub fn open(&self, sorted_leaves: &[usize]) -> Vec<[u8; N]> {
        let n = 1usize << self.log_leaves;
        assert!(sorted_leaves.windows(2).all(|w| w[0] < w[1]));
        assert!(sorted_leaves.last().is_some_and(|&i| i < n));
        let mut active: Vec<usize> = sorted_leaves.iter().map(|&i| n + i).collect();
        let mut out = Vec::new();
        for _ in 0..self.log_leaves {
            let mut next = Vec::with_capacity(active.len());
            let mut k = 0;
            while k < active.len() {
                let u = active[k];
                if k + 1 < active.len() && active[k + 1] == (u ^ 1) {
                    k += 2;
                } else {
                    out.push(self.nodes[u ^ 1]);
                    k += 1;
                }
                next.push(u >> 1);
            }
            active = next;
        }
        out
    }
}

/// Check that `sorted_leaves` (strictly increasing indices with their leaf digests) are leaves
/// of the tree of `stage` and depth `log_leaves` committed to by `root`, consuming `siblings`
/// exactly.
pub(crate) fn verify_canopy<const N: usize>(
    hasher: impl CanopyHash<N>,
    stage: u8,
    log_leaves: usize,
    root: &[u8; N],
    sorted_leaves: &[(usize, [u8; N])],
    siblings: &[[u8; N]],
) -> bool {
    if log_leaves > MAX_LOG_LEAVES || sorted_leaves.is_empty() {
        return false;
    }
    let n = 1usize << log_leaves;
    if sorted_leaves.windows(2).any(|w| w[0].0 >= w[1].0)
        || sorted_leaves.last().is_some_and(|leaf| leaf.0 >= n)
    {
        return false;
    }
    let mut active: Vec<(usize, [u8; N])> =
        sorted_leaves.iter().map(|&(i, h)| (n + i, h)).collect();
    let mut parent_indices: Vec<u32> = Vec::with_capacity(active.len());
    let mut pairs: Vec<([u8; N], [u8; N])> = Vec::with_capacity(active.len());
    let mut hashed: Vec<[u8; N]> = Vec::with_capacity(active.len());
    let mut cursor = 0usize;
    for _ in 0..log_leaves {
        parent_indices.clear();
        pairs.clear();
        let mut k = 0usize;
        while k < active.len() {
            let (u, hu) = active[k];
            let hs = if k + 1 < active.len() && active[k + 1].0 == (u ^ 1) {
                k += 2;
                active[k - 1].1
            } else {
                let Some(&supplied) = siblings.get(cursor) else {
                    return false;
                };
                cursor += 1;
                k += 1;
                supplied
            };
            let Some((left, right)) = hasher.pair_order(u as u64, hu, hs) else {
                return false;
            };
            parent_indices.push((u >> 1) as u32);
            pairs.push((left, right));
        }
        let count = parent_indices.len();
        hashed.resize(count, [0u8; N]);
        hasher.nodes_batch(&parent_indices, &pairs, &mut hashed);
        for i in 0..count {
            active[i] = (parent_indices[i] as usize, hashed[i]);
        }
        active.truncate(count);
    }
    cursor == siblings.len()
        && matches!(active.as_slice(), [(1, top)] if hasher.root(stage, log_leaves as u8, top) == *root)
}

/// Sharp maximum for a nonempty opening. At depth i from the root at most
/// min(2^i, q) nodes can be active, attained simultaneously by spread leaves.
pub(super) fn max_siblings(q: usize, depth: usize) -> usize {
    let split = q.next_power_of_two().ilog2() as usize;
    (1 << split) - q + q * (depth - split)
}

/// Number of siblings [`MerkleTree::open`] emits for `sorted_leaves`.
pub fn multiproof_len(log_leaves: usize, sorted_leaves: &[usize]) -> usize {
    let n = 1usize << log_leaves;
    let mut active: Vec<usize> = sorted_leaves.iter().map(|&i| n + i).collect();
    let mut count = 0;
    for _ in 0..log_leaves {
        let mut next = Vec::with_capacity(active.len());
        let mut k = 0;
        while k < active.len() {
            let u = active[k];
            if k + 1 < active.len() && active[k + 1] == (u ^ 1) {
                k += 2;
            } else {
                count += 1;
                k += 1;
            }
            next.push(u >> 1);
        }
        active = next;
    }
    count
}

fn push_field(frame: &mut Vec<u8>, field: &[u8]) {
    frame.extend_from_slice(&(field.len() as u64).to_le_bytes());
    frame.extend_from_slice(field);
}

fn frame(fields: &[&[u8]]) -> Vec<u8> {
    let mut out = Vec::with_capacity(fields.iter().map(|f| 8 + f.len()).sum());
    for f in fields {
        push_field(&mut out, f);
    }
    out
}

/// Fiat-Shamir transcript: a hash chain with a 400-bit chain value. Absorbing replaces the
/// chain value by the hash of (old value, label, payload); challenges are hashes of (chain
/// value, label, counter), the counter restarting at every absorb.
#[derive(Clone)]
pub struct Transcript {
    hasher: Hasher,
    chain: Digest,
    counter: u64,
    // Unlimited for the existing v2 channel. Public Hem charges every draw, including retries.
    remaining: Option<u16>,
}

impl Transcript {
    /// A transcript bound to the profile and to `binding`, the fields round 0 of the protocol
    /// lists.
    pub fn new(profile: Profile, binding: &[&[u8]]) -> Self {
        Self::init(Hasher::new(profile), profile.wire_tag(), binding)
    }

    pub(crate) fn turbo_domain(
        domain: &'static [u64; 25],
        tag: u8,
        binding: &[&[u8]],
        calls: u16,
    ) -> Self {
        let mut transcript = Self::init(
            Hasher {
                turbo: true,
                turbo_fs_domain: domain,
            },
            tag,
            binding,
        );
        transcript.limit_calls(calls);
        transcript
    }

    /// Cap the oracle calls of this transcript at `total`, which includes the INIT hash
    /// already performed by the constructor.
    pub(in crate::zk_hem) fn limit_calls(&mut self, total: u16) {
        self.remaining = Some(total.saturating_sub(1));
    }

    pub(crate) fn exhausted(&self) -> bool {
        self.remaining == Some(0)
    }

    fn charge(&mut self) -> bool {
        if let Some(left) = &mut self.remaining {
            if *left == 0 {
                return false;
            }
            *left -= 1;
        }
        true
    }

    fn init(hasher: Hasher, tag: u8, binding: &[&[u8]]) -> Self {
        let inner = frame(binding);
        let input = frame(&[b"INIT", &[tag], &inner]);
        let mut chain = [0u8; DIGEST_BYTES];
        hasher.fs_into(&input, &mut chain);
        Self {
            hasher,
            chain,
            counter: 0,
            remaining: None,
        }
    }

    pub fn hasher(&self) -> Hasher {
        self.hasher
    }

    pub fn absorb(&mut self, label: &[u8], payload: &[u8]) {
        if !self.charge() {
            return;
        }
        let total = 32 + 6 + self.chain.len() + label.len() + payload.len();
        if total <= 512 {
            let mut buf = [0u8; 512];
            let mut p = 0usize;
            for f in [b"ABSORB".as_slice(), &self.chain, label, payload] {
                buf[p..p + 8].copy_from_slice(&(f.len() as u64).to_le_bytes());
                p += 8;
                buf[p..p + f.len()].copy_from_slice(f);
                p += f.len();
            }
            self.hasher.fs_into(&buf[..p], &mut self.chain);
        } else {
            let input = frame(&[b"ABSORB", &self.chain, label, payload]);
            self.hasher.fs_into(&input, &mut self.chain);
        }
        self.counter = 0;
    }

    pub fn absorb_fp5(&mut self, label: &[u8], val: Fp5) {
        self.absorb(label, &val.to_le_bytes());
    }

    pub fn absorb_fp5_slice(&mut self, label: &[u8], vals: &[Fp5]) {
        let byte_len = EXT_BYTES * vals.len();
        if byte_len <= 400 {
            let mut bytes = [0u8; 400];
            for (dst, v) in bytes[..byte_len].as_chunks_mut::<EXT_BYTES>().0.iter_mut().zip(vals) {
                *dst = v.to_le_bytes();
            }
            self.absorb(label, &bytes[..byte_len]);
            return;
        }
        let mut bytes = Vec::with_capacity(byte_len);
        for v in vals {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        self.absorb(label, &bytes);
    }

    fn squeeze_into(&mut self, kind: &[u8], label: &[u8], attempt: u64, out: &mut [u8]) -> bool {
        if !self.charge() {
            return false;
        }
        let ctr_le = self.counter.to_le_bytes();
        let att_le = attempt.to_le_bytes();
        let total = 40 + kind.len() + self.chain.len() + label.len() + 16;
        if total <= 256 {
            let mut buf = [0u8; 256];
            let mut p = 0usize;
            for f in [
                kind,
                self.chain.as_slice(),
                label,
                ctr_le.as_slice(),
                att_le.as_slice(),
            ] {
                buf[p..p + 8].copy_from_slice(&(f.len() as u64).to_le_bytes());
                p += 8;
                buf[p..p + f.len()].copy_from_slice(f);
                p += f.len();
            }
            self.hasher.fs_into(&buf[..p], out);
        } else {
            let input = frame(&[kind, &self.chain, label, &ctr_le, &att_le]);
            self.hasher.fs_into(&input, out);
        }
        true
    }

    /// A uniform base-field challenge: eight bytes, redrawn while they encode a value `>= p`.
    pub fn squeeze_base(&mut self, label: &[u8]) -> Goldilocks {
        let mut attempt = 0u64;
        loop {
            let mut raw = [0u8; 8];
            if !self.squeeze_into(b"SQUEEZE_F", label, attempt, &mut raw) {
                return Goldilocks::ONE;
            }
            if let Some(x) = Goldilocks::from_canonical_u64(u64::from_le_bytes(raw)) {
                self.counter += 1;
                return x;
            }
            attempt += 1;
        }
    }

    /// A uniform challenge in `F_{p^5}`: forty bytes, redrawn while any limb is `>= p`
    /// (probability below `2^-29.6` per draw), so an accepted value is exactly uniform.
    pub fn squeeze_fp5(&mut self, label: &[u8]) -> Fp5 {
        let mut attempt = 0u64;
        loop {
            let mut raw = [0u8; EXT_BYTES];
            if !self.squeeze_into(b"SQUEEZE_E", label, attempt, &mut raw) {
                return Fp5::ONE;
            }
            if let Some(x) = Fp5::from_le_bytes_canonical(raw) {
                self.counter += 1;
                return x;
            }
            attempt += 1;
        }
    }

    /// A uniform nonzero challenge.
    pub fn squeeze_fp5_nonzero(&mut self, label: &[u8]) -> Fp5 {
        loop {
            let x = self.squeeze_fp5(label);
            if !x.is_zero() {
                return x;
            }
        }
    }

    /// `min(count, num_groups)` distinct indices below `num_groups` (a power of two), sorted:
    /// uniform draws, repeated until enough distinct values have appeared.
    pub fn squeeze_distinct_indices(
        &mut self,
        label: &[u8],
        num_groups: usize,
        count: usize,
    ) -> Vec<usize> {
        assert!(num_groups.is_power_of_two());
        let target = count.min(num_groups);
        let groups_u64 = num_groups as u64;
        let mut out = Vec::with_capacity(target.saturating_add(16));
        let mut stack_raw = [0u8; 512];
        while out.len() < target {
            let need_bytes = 8 * (target - out.len());
            if need_bytes <= stack_raw.len() {
                let buf = &mut stack_raw[..need_bytes];
                buf.fill(0);
                if !self.squeeze_into(b"SQUEEZE_IDX", label, 0, buf) {
                    return (0..target).collect();
                }
                self.counter += 1;
                for word in buf.as_chunks::<8>().0 {
                    let idx = qsag_whir_verified::canonical_query_group_idx(
                        u64::from_le_bytes(*word),
                        groups_u64,
                    )
                    .expect("power-of-two num_groups is non-zero") as usize;
                    out.push(idx);
                }
            } else {
                let mut heap_raw = vec![0u8; need_bytes];
                if !self.squeeze_into(b"SQUEEZE_IDX", label, 0, &mut heap_raw) {
                    return (0..target).collect();
                }
                self.counter += 1;
                for word in heap_raw.as_chunks::<8>().0 {
                    let idx = qsag_whir_verified::canonical_query_group_idx(
                        u64::from_le_bytes(*word),
                        groups_u64,
                    )
                    .expect("power-of-two num_groups is non-zero") as usize;
                    out.push(idx);
                }
            }
            out.sort_unstable();
            out.dedup();
        }
        out
    }

    /// The chain value.
    pub fn digest(&self) -> Digest {
        self.chain
    }
}

/// The verifier's side of the interaction as the prover and the verifier code see it: absorb
/// a prover message, draw a challenge. [`Transcript`] is the Fiat-Shamir instance; tests use
/// fixed coins to study the prover's messages as functions of the witness.
pub trait Channel {
    fn absorb(&mut self, label: &[u8], payload: &[u8]);
    fn squeeze_fp5(&mut self, label: &[u8]) -> Fp5;
    fn squeeze_distinct_indices(
        &mut self,
        label: &[u8],
        num_groups: usize,
        count: usize,
    ) -> Vec<usize>;

    fn absorb_fp5_slice(&mut self, label: &[u8], vals: &[Fp5]) {
        let mut bytes = Vec::with_capacity(EXT_BYTES * vals.len());
        for v in vals {
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        self.absorb(label, &bytes);
    }

    fn squeeze_fp5_nonzero(&mut self, label: &[u8]) -> Fp5 {
        loop {
            let x = self.squeeze_fp5(label);
            if !x.is_zero() {
                return x;
            }
        }
    }

    fn ok(&self) -> bool {
        true
    }
}

impl Channel for Transcript {
    fn absorb(&mut self, label: &[u8], payload: &[u8]) {
        Transcript::absorb(self, label, payload);
    }

    fn squeeze_fp5(&mut self, label: &[u8]) -> Fp5 {
        Transcript::squeeze_fp5(self, label)
    }

    fn squeeze_distinct_indices(
        &mut self,
        label: &[u8],
        num_groups: usize,
        count: usize,
    ) -> Vec<usize> {
        Transcript::squeeze_distinct_indices(self, label, num_groups, count)
    }

    fn ok(&self) -> bool {
        !self.exhausted()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaves(hasher: Hasher, n: usize) -> Vec<Digest> {
        (0..n)
            .map(|i| hasher.leaf_ext(1, i as u32, &[Fp5::from_u64(i as u64 + 1); 4]))
            .collect()
    }

    fn flip(d: &Digest, byte: usize) -> Digest {
        let mut out = *d;
        out[byte] ^= 1;
        out
    }

    #[test]
    fn profiles_and_domains_are_separated() {
        let c = Hasher::new(Profile::CshakeJohnson400);
        let t = Hasher::new(Profile::TurboShakeJohnson400);
        let (a, b) = ([1u8; DIGEST_BYTES], [2u8; DIGEST_BYTES]);
        assert_ne!(c.node(1, &a, &b), t.node(1, &a, &b));
        assert_ne!(c.node(1, &a, &b), c.node(2, &a, &b));
        assert_ne!(c.node(1, &a, &b), c.node(1, &b, &a));
        assert_ne!(c.root(0, 3, &a), c.root(1, 3, &a));
        assert_ne!(c.root(0, 3, &a), c.root(0, 4, &a));
        // A tree hash is not a transcript hash of the same bytes.
        let mut fs = [0u8; DIGEST_BYTES];
        let input = [7u8; 105];
        c.fs_into(&input, &mut fs);
        assert_ne!(c.tree(&input), fs);
        // The first 32 bytes are not a v1 canopy digest of the same input.
        let v1 = crate::sponge::cshake256_from_midstate_32(&crate::sponge::CANOPY_MIDSTATE, &input);
        assert_ne!(&c.tree(&input)[..32], &v1[..]);
    }

    #[test]
    fn leaf_digests_bind_every_field() {
        let h = Hasher::new(Profile::CshakeJohnson400);
        let z: Vec<Goldilocks> = (0..8).map(Goldilocks::from_u64_reduced).collect();
        let nonce = [0x42u8; TREE_NONCE_BYTES];
        let salt = [9u8; SALT_BYTES];
        let r = Fp5::from_u64(5);
        let base = h.leaf_stage0(&nonce, 3, &salt, &z, r);
        let mut nonce2 = nonce;
        nonce2[31] ^= 0x01;
        assert_ne!(base, h.leaf_stage0(&nonce2, 3, &salt, &z, r));
        assert_ne!(base, h.leaf_stage0(&nonce, 4, &salt, &z, r));
        let mut salt2 = salt;
        salt2[31] ^= 0x80;
        assert_ne!(base, h.leaf_stage0(&nonce, 3, &salt2, &z, r));
        for i in 0..8 {
            let mut z2 = z.clone();
            z2[i] += Goldilocks::ONE;
            assert_ne!(base, h.leaf_stage0(&nonce, 3, &salt, &z2, r));
        }
        assert_ne!(base, h.leaf_stage0(&nonce, 3, &salt, &z, r + Fp5::X.pow(4)));
        assert_ne!(base, h.leaf_stage0(&nonce, 3, &salt, &z[..4], r));

        let vals = [Fp5::from_u64(1), Fp5::X];
        let e = h.leaf_ext(1, 3, &vals);
        assert_ne!(e, h.leaf_ext(2, 3, &vals));
        assert_ne!(e, h.leaf_ext(1, 2, &vals));
        assert_ne!(e, h.leaf_ext(1, 3, &[Fp5::X, Fp5::from_u64(1)]));

        let seed = [3u8; 32];
        assert_ne!(h.salt(&seed, 0), h.salt(&seed, 1));
        assert_ne!(h.salt(&seed, 0), h.salt(&[4u8; 32], 0));
    }

    #[test]
    fn multiproof_roundtrip_and_tampering() {
        for profile in Profile::ALL {
            let h = Hasher::new(profile);
            for log_n in [0usize, 1, 3, 6] {
                let n = 1 << log_n;
                let lv = leaves(h, n);
                let tree = MerkleTree::build(h, 1, lv.clone());
                let sets: Vec<Vec<usize>> = vec![
                    vec![0],
                    vec![n - 1],
                    (0..n).collect(),
                    (0..n).step_by(3).collect(),
                    (0..n).filter(|i| i % 5 == 1 || i % 7 == 6).collect(),
                ];
                for set in sets.into_iter().filter(|s| !s.is_empty()) {
                    let sib = tree.open(&set);
                    assert_eq!(sib.len(), multiproof_len(log_n, &set));
                    let opened: Vec<(usize, Digest)> = set.iter().map(|&i| (i, lv[i])).collect();
                    assert!(verify_multiproof(h, 1, log_n, &tree.root(), &opened, &sib));
                    // Wrong stage, depth, root.
                    assert!(!verify_multiproof(h, 2, log_n, &tree.root(), &opened, &sib));
                    assert!(!verify_multiproof(
                        h,
                        1,
                        log_n + 1,
                        &tree.root(),
                        &opened,
                        &sib
                    ));
                    assert!(!verify_multiproof(
                        h,
                        1,
                        log_n,
                        &flip(&tree.root(), 49),
                        &opened,
                        &sib
                    ));
                    // A changed leaf digest.
                    let mut bad = opened.clone();
                    bad[0].1 = flip(&bad[0].1, 0);
                    assert!(!verify_multiproof(h, 1, log_n, &tree.root(), &bad, &sib));
                    // A leaf claimed at another index.
                    if n > 1 && set.len() == 1 {
                        let moved = [((set[0] + 1) % n, opened[0].1)];
                        assert!(!verify_multiproof(h, 1, log_n, &tree.root(), &moved, &sib));
                    }
                    // Each sibling changed, one missing, one extra.
                    for k in 0..sib.len() {
                        let mut s2 = sib.clone();
                        s2[k] = flip(&s2[k], 17);
                        assert!(!verify_multiproof(h, 1, log_n, &tree.root(), &opened, &s2));
                    }
                    if !sib.is_empty() {
                        assert!(!verify_multiproof(
                            h,
                            1,
                            log_n,
                            &tree.root(),
                            &opened,
                            &sib[..sib.len() - 1]
                        ));
                    }
                    let mut extra = sib.clone();
                    extra.push([0u8; DIGEST_BYTES]);
                    assert!(!verify_multiproof(
                        h,
                        1,
                        log_n,
                        &tree.root(),
                        &opened,
                        &extra
                    ));
                }
                // Unsorted or repeated indices are refused.
                if n >= 2 {
                    let two = [(1usize, lv[1]), (0usize, lv[0])];
                    assert!(!verify_multiproof(h, 1, log_n, &tree.root(), &two, &[]));
                    let rep = [(0usize, lv[0]), (0usize, lv[0])];
                    assert!(!verify_multiproof(h, 1, log_n, &tree.root(), &rep, &[]));
                }
            }
        }
    }

    #[test]
    fn full_opening_needs_no_siblings_and_root_depends_on_every_leaf() {
        let h = Hasher::new(Profile::TurboShakeJohnson400);
        let lv = leaves(h, 16);
        let tree = MerkleTree::build(h, 1, lv.clone());
        assert!(tree.open(&(0..16).collect::<Vec<_>>()).is_empty());
        assert_eq!(tree.open(&[5]).len(), 4);
        for i in 0..16 {
            let mut lv2 = lv.clone();
            lv2[i] = flip(&lv2[i], 3);
            assert_ne!(MerkleTree::build(h, 1, lv2).root(), tree.root());
        }
    }

    #[test]
    fn transcript_binds_order_labels_and_profile() {
        let bind: [&[u8]; 2] = [b"relation", b"statement"];
        let mut a = Transcript::new(Profile::CshakeJohnson400, &bind);
        let mut b = Transcript::new(Profile::TurboShakeJohnson400, &bind);
        assert_ne!(a.digest(), b.digest());
        // Field boundaries of the binding matter.
        let moved: [&[u8]; 2] = [b"relations", b"tatement"];
        assert_ne!(
            a.digest(),
            Transcript::new(Profile::CshakeJohnson400, &moved).digest()
        );
        b = a.clone();
        assert_eq!(a.squeeze_fp5(b"c"), b.squeeze_fp5(b"c"));
        // Successive challenges differ; labels separate.
        let x = a.squeeze_fp5(b"c");
        assert_ne!(x, a.squeeze_fp5(b"c"));
        let mut c = b.clone();
        assert_ne!(b.squeeze_fp5(b"c"), c.squeeze_fp5(b"d"));
        // Absorbing changes later challenges; label/payload boundaries matter.
        let (mut u, mut v) = (a.clone(), a.clone());
        u.absorb(b"ab", b"c");
        v.absorb(b"a", b"bc");
        assert_ne!(u.digest(), v.digest());
        assert_ne!(u.squeeze_base(b"x"), v.squeeze_base(b"x"));
        let (mut u, mut v) = (a.clone(), a.clone());
        u.absorb_fp5(b"m", Fp5::ONE);
        v.absorb_fp5(b"m", Fp5::X);
        assert_ne!(u.squeeze_fp5(b"x"), v.squeeze_fp5(b"x"));
        let (mut u, mut v) = (a.clone(), a.clone());
        u.absorb_fp5_slice(b"m", &[Fp5::ONE, Fp5::X]);
        v.absorb_fp5_slice(b"m", &[Fp5::X, Fp5::ONE]);
        assert_ne!(u.digest(), v.digest());
    }

    #[test]
    fn distinct_indices_are_sorted_distinct_and_in_range() {
        let mut t = Transcript::new(Profile::CshakeJohnson400, &[b"x"]);
        let idx = t.squeeze_distinct_indices(b"q", 1 << 10, 300);
        assert_eq!(idx.len(), 300);
        assert!(idx.windows(2).all(|w| w[0] < w[1]));
        assert!(idx.iter().all(|&i| i < 1 << 10));
        // More queries than fibers: every fiber.
        let all = t.squeeze_distinct_indices(b"q", 16, 300);
        assert_eq!(all, (0..16).collect::<Vec<_>>());
        // A different chain value gives a different set.
        let mut t2 = Transcript::new(Profile::CshakeJohnson400, &[b"y"]);
        assert_ne!(idx, t2.squeeze_distinct_indices(b"q", 1 << 10, 300));
        assert_ne!(t.squeeze_fp5_nonzero(b"n"), Fp5::ZERO);
    }

    #[test]
    fn squeezed_field_elements_spread_over_all_limbs() {
        let mut t = Transcript::new(Profile::TurboShakeJohnson400, &[b"x"]);
        let mut seen_high = [false; 5];
        for _ in 0..64 {
            let x = t.squeeze_fp5(b"c");
            for (k, limb) in x.to_limbs().iter().enumerate() {
                seen_high[k] |= limb.to_canonical_u64() >> 63 == 1;
            }
        }
        assert!(seen_high.iter().all(|&b| b));
        let b = t.squeeze_base(b"b");
        assert_ne!(b, t.squeeze_base(b"b"));
    }

    #[test]
    fn batched_simd_salts_leaves_and_nodes_match_scalar_bit_for_bit() {
        let salt_seed = [0x3Au8; 32];
        let nonce = [0x7Cu8; TREE_NONCE_BYTES];
        let arity = 8usize;
        for profile in Profile::ALL {
            let h = Hasher::new(profile);
            for count in [1usize, 2, 3, 4, 5, 7, 8, 9, 13, 17] {
                let fibers = count;
                let idxs_u32: Vec<u32> = (0..count).map(|i| (i * 3 + 5) as u32).collect();
                let idxs_usize: Vec<usize> = idxs_u32.iter().map(|&i| i as usize).collect();

                // 1. salts_batch
                let mut got_salts = vec![[0u8; SALT_BYTES]; count];
                h.salts_batch(&salt_seed, &idxs_u32, &mut got_salts);
                for (k, &idx) in idxs_u32.iter().enumerate() {
                    assert_eq!(got_salts[k], h.salt(&salt_seed, idx));
                }

                // 2. Stage-0 leaves (from_code + batch)
                let z_code: Vec<Goldilocks> = (0..fibers * arity)
                    .map(|i| Goldilocks::from_u64_reduced((i as u64 + 1) * 17))
                    .collect();
                let r_code: Vec<Fp5> = (0..fibers)
                    .map(|i| Fp5::from_u64((i as u64 + 1) * 31))
                    .collect();
                let mut got_s0 = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_stage0_from_code(
                    &nonce,
                    &salt_seed,
                    0,
                    &z_code,
                    fibers,
                    arity,
                    &r_code,
                    &mut got_s0,
                );
                let mut stage0_leaves = Vec::with_capacity(count);
                for j in 0..count {
                    let salt = h.salt(&salt_seed, j as u32);
                    let z: Vec<Goldilocks> = (0..arity).map(|t| z_code[j + t * fibers]).collect();
                    let want = h.leaf_stage0(&nonce, j as u32, &salt, &z, r_code[j]);
                    assert_eq!(got_s0[j], want);
                    stage0_leaves.push(super::super::pcs::Stage0Leaf {
                        salt,
                        z,
                        r: r_code[j],
                    });
                }
                let seq_idx: Vec<usize> = (0..count).collect();
                let mut got_s0_batch = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_stage0_batch(&nonce, &seq_idx, &stage0_leaves, &mut got_s0_batch);
                assert_eq!(got_s0_batch, got_s0);

                // 3. Extension leaves (from_code + batch)
                let ext_code: Vec<Fp5> = (0..fibers * arity)
                    .map(|i| Fp5::from_u64((i as u64 + 3) * 19))
                    .collect();
                let mut got_ext = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_ext_from_code(2, 0, &ext_code, fibers, arity, &mut got_ext);
                let mut ext_leaves = Vec::with_capacity(count);
                for j in 0..count {
                    let vals: Vec<Fp5> = (0..arity).map(|t| ext_code[j + t * fibers]).collect();
                    assert_eq!(got_ext[j], h.leaf_ext(2, j as u32, &vals));
                    ext_leaves.push(vals);
                }
                let mut got_ext_batch = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_ext_batch(2, &seq_idx, &ext_leaves, &mut got_ext_batch);
                assert_eq!(got_ext_batch, got_ext);

                // 4. Interleaved leaves (from_codes + batch)
                let codes = vec![z_code.clone(), z_code.iter().map(|&v| v + Goldilocks::ONE).collect()];
                let mut got_iv = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_interleaved_from_codes(
                    &nonce,
                    &salt_seed,
                    0,
                    &codes,
                    fibers,
                    arity,
                    &r_code,
                    &mut got_iv,
                )
                .unwrap();
                let mut iv_leaves = Vec::with_capacity(count);
                for j in 0..count {
                    let salt = h.salt(&salt_seed, j as u32);
                    let mut words = Vec::with_capacity(2 * arity);
                    for code in &codes {
                        for t in 0..arity {
                            words.push(code[j + t * fibers]);
                        }
                    }
                    let want = h
                        .leaf_interleaved(&nonce, j as u32, &salt, arity, &words, r_code[j])
                        .unwrap();
                    assert_eq!(got_iv[j], want);
                    iv_leaves.push(super::super::pcs::Stage0Leaf {
                        salt,
                        z: words,
                        r: r_code[j],
                    });
                }
                let mut got_iv_batch = vec![[0u8; DIGEST_BYTES]; count];
                h.leaves_interleaved_batch(&nonce, arity, 2 * arity, &seq_idx, &iv_leaves, &mut got_iv_batch)
                    .unwrap();
                assert_eq!(got_iv_batch, got_iv);

                // 5. Internal nodes_from_children
                let children: Vec<Digest> = (0..2 * count)
                    .map(|k| [k as u8; DIGEST_BYTES])
                    .collect();
                let mut got_nodes = vec![[0u8; DIGEST_BYTES]; count];
                h.nodes_from_children(100, &children, &mut got_nodes);
                for j in 0..count {
                    assert_eq!(
                        got_nodes[j],
                        h.node(100 + j as u32, &children[2 * j], &children[2 * j + 1])
                    );
                }
                let _ = idxs_usize;
            }
        }
    }

    #[cfg(feature = "std")]
    #[test]
    #[ignore = "canopy SIMD vs scalar microbench"]
    fn bench_canopy_simd_vs_scalar() {
        let fibers = 16_384usize;
        let arity = 16usize;
        let nonce = [0x11u8; TREE_NONCE_BYTES];
        let salt_seed = [0x22u8; 32];
        let z_code: Vec<Goldilocks> = (0..fibers * arity)
            .map(|i| Goldilocks::from_u64_reduced((i as u64).wrapping_mul(17) + 1))
            .collect();
        let r_code: Vec<Fp5> = (0..fibers)
            .map(|i| Fp5::from_u64((i as u64).wrapping_mul(31) + 5))
            .collect();
        let ext_code: Vec<Fp5> = (0..fibers * arity)
            .map(|i| Fp5::from_u64((i as u64).wrapping_mul(19) + 3))
            .collect();
        let caps = qsag_asm::cpuid::probe_capabilities();
        std::println!("CAPS avx2={} avx512={}", caps.avx2, caps.avx512);
        for (name, h) in [
            ("cshake", Hasher::new(Profile::CshakeJohnson400)),
            ("turboshake", Hasher::new(Profile::TurboShakeJohnson400)),
        ] {
            // Stage-0 leaves + Canopy build: scalar vs SIMD
            let t0 = std::time::Instant::now();
            let mut s0_scalar = vec![[0u8; DIGEST_BYTES]; fibers];
            let mut fiber = vec![Goldilocks::ZERO; arity];
            for j in 0..fibers {
                for t in 0..arity {
                    fiber[t] = z_code[j + t * fibers];
                }
                let salt = h.salt(&salt_seed, j as u32);
                s0_scalar[j] = h.leaf_stage0(&nonce, j as u32, &salt, &fiber, r_code[j]);
            }
            let s0_leaf_scalar_ms = t0.elapsed().as_secs_f64() * 1e3;

            let t1 = std::time::Instant::now();
            let mut s0_simd = vec![[0u8; DIGEST_BYTES]; fibers];
            h.leaves_stage0_from_code(&nonce, &salt_seed, 0, &z_code, fibers, arity, &r_code, &mut s0_simd);
            let s0_leaf_simd_ms = t1.elapsed().as_secs_f64() * 1e3;
            assert_eq!(s0_scalar, s0_simd);

            // Ext leaves: scalar vs SIMD
            let t2 = std::time::Instant::now();
            let mut ext_scalar = vec![[0u8; DIGEST_BYTES]; fibers];
            let mut efiber = vec![Fp5::ZERO; arity];
            for j in 0..fibers {
                for t in 0..arity {
                    efiber[t] = ext_code[j + t * fibers];
                }
                ext_scalar[j] = h.leaf_ext(1, j as u32, &efiber);
            }
            let ext_leaf_scalar_ms = t2.elapsed().as_secs_f64() * 1e3;

            let t3 = std::time::Instant::now();
            let mut ext_simd = vec![[0u8; DIGEST_BYTES]; fibers];
            h.leaves_ext_from_code(1, 0, &ext_code, fibers, arity, &mut ext_simd);
            let ext_leaf_simd_ms = t3.elapsed().as_secs_f64() * 1e3;
            assert_eq!(ext_scalar, ext_simd);

            // Canopy internal tree (scalar node vs SIMD nodes_from_children)
            let t4 = std::time::Instant::now();
            let mut cur = s0_scalar.clone();
            let mut base = fibers as u32;
            while cur.len() > 1 {
                let half = cur.len() / 2;
                let mut next = vec![[0u8; DIGEST_BYTES]; half];
                for i in 0..half {
                    next[i] = h.node(base + i as u32, &cur[2 * i], &cur[2 * i + 1]);
                }
                cur = next;
                base += half as u32;
            }
            let tree_scalar_ms = t4.elapsed().as_secs_f64() * 1e3;

            let t5 = std::time::Instant::now();
            let mut cur_s = s0_simd.clone();
            let mut base_s = fibers as u32;
            while cur_s.len() > 1 {
                let half = cur_s.len() / 2;
                let mut next = vec![[0u8; DIGEST_BYTES]; half];
                h.nodes_from_children(base_s, &cur_s, &mut next);
                cur_s = next;
                base_s += half as u32;
            }
            let tree_simd_ms = t5.elapsed().as_secs_f64() * 1e3;
            assert_eq!(cur[0], cur_s[0]);

            std::println!(
                "CANOPY_BENCH proto={name} fibers={fibers} arity={arity} | s0_leaves: {s0_leaf_scalar_ms:.2}ms -> {s0_leaf_simd_ms:.2}ms ({:.2}x) | ext_leaves: {ext_leaf_scalar_ms:.2}ms -> {ext_leaf_simd_ms:.2}ms ({:.2}x) | internal_tree: {tree_scalar_ms:.2}ms -> {tree_simd_ms:.2}ms ({:.2}x)",
                s0_leaf_scalar_ms / s0_leaf_simd_ms,
                ext_leaf_scalar_ms / ext_leaf_simd_ms,
                tree_scalar_ms / tree_simd_ms,
            );
        }
    }
}
