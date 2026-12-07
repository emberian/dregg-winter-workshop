//! Public Canopy leaves contain only the symbols on one RS fiber.
use super::*;
use crate::sponge::{
    poseidon2_gl24_compress_merkle, poseidon2_gl24_hash56, turboshake256_from_midstate_50_two_part_x4,
    turboshake256_from_midstate_50_two_part_x8, turboshake256_from_midstate_50_x4,
    turboshake256_from_midstate_50_x8, turboshake256_from_midstate_into,
    turboshake256_static_midstate,
};
use crate::zk_hem::v2::hash::CanopyHash;

const TREE: &[u8] = b"QSAG.HEM.QUINTIC.TREE/v2";
const TURBO: [u64; 25] = turboshake256_static_midstate(TREE);
const GL_DOMAIN: u64 = u64::from_le_bytes(*b"HQM2TREE");

pub(super) trait Hash<const N: usize>: CanopyHash<N> {
    fn hash(self, input: &[u8]) -> [u8; N];
    #[cfg(feature = "vulkan")]
    fn gpu_profile(self) -> qsag_accel::vulkan::CanopyProfile<'static>;
    fn canonical(digest: &[u8; N]) -> bool;
    fn leaf(self, stage: usize, index: usize, symbols: &[u8]) -> [u8; N] {
        let len = 6 + symbols.len();
        if len <= 2600 {
            let mut frame = [0u8; 2600];
            frame[0] = 0;
            frame[1] = stage as u8;
            frame[2..6].copy_from_slice(&(index as u32).to_le_bytes());
            frame[6..len].copy_from_slice(symbols);
            return self.hash(&frame[..len]);
        }
        let mut frame = Vec::with_capacity(len);
        frame.extend_from_slice(&[0, stage as u8]);
        frame.extend_from_slice(&(index as u32).to_le_bytes());
        frame.extend_from_slice(symbols);
        self.hash(&frame)
    }

    fn leaves_batch(self, stage: usize, items: &[(usize, &[u8])], out: &mut [[u8; N]]) {
        debug_assert_eq!(items.len(), out.len());
        for (dst, &(index, symbols)) in out.iter_mut().zip(items) {
            *dst = self.leaf(stage, index, symbols);
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Turbo;

#[inline(always)]
fn leaf_header(stage: usize, index: usize) -> [u8; 6] {
    let idx = (index as u32).to_le_bytes();
    [0, stage as u8, idx[0], idx[1], idx[2], idx[3]]
}

#[inline(always)]
fn pack_turbo_node(index: u32, left: &[u8; 50], right: &[u8; 50]) -> [u8; 105] {
    let mut buf = [0u8; 105];
    buf[0] = 1;
    buf[1..5].copy_from_slice(&index.to_le_bytes());
    buf[5..55].copy_from_slice(left);
    buf[55..].copy_from_slice(right);
    buf
}

impl Hash<50> for Turbo {
    fn hash(self, input: &[u8]) -> [u8; 50] {
        let mut out = [0; 50];
        turboshake256_from_midstate_into(&TURBO, input, &mut out);
        out
    }
    #[cfg(feature = "vulkan")]
    fn gpu_profile(self) -> qsag_accel::vulkan::CanopyProfile<'static> {
        qsag_accel::vulkan::CanopyProfile::HemTurbo(&TURBO)
    }
    fn canonical(_: &[u8; 50]) -> bool {
        true
    }
    fn leaves_batch(self, stage: usize, items: &[(usize, &[u8])], out: &mut [[u8; 50]]) {
        debug_assert_eq!(items.len(), out.len());
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= items.len() {
                let hdrs: [[u8; 6]; 8] =
                    core::array::from_fn(|k| leaf_header(stage, items[i + k].0));
                let streams: [(&[u8], &[u8]); 8] =
                    core::array::from_fn(|k| (hdrs[k].as_slice(), items[i + k].1));
                let digests = turboshake256_from_midstate_50_two_part_x8(&TURBO, streams);
                out[i..i + 8].copy_from_slice(&digests);
                i += 8;
            }
        }
        while i + 4 <= items.len() {
            let hdrs: [[u8; 6]; 4] = core::array::from_fn(|k| leaf_header(stage, items[i + k].0));
            let streams: [(&[u8], &[u8]); 4] =
                core::array::from_fn(|k| (hdrs[k].as_slice(), items[i + k].1));
            let digests = turboshake256_from_midstate_50_two_part_x4(&TURBO, streams);
            out[i..i + 4].copy_from_slice(&digests);
            i += 4;
        }
        let rem = items.len() - i;
        if rem >= 2 {
            let hdrs: [[u8; 6]; 4] = core::array::from_fn(|k| {
                let src = items[i + k.min(rem - 1)];
                leaf_header(stage, src.0)
            });
            let streams: [(&[u8], &[u8]); 4] = core::array::from_fn(|k| {
                let src = items[i + k.min(rem - 1)];
                (hdrs[k].as_slice(), src.1)
            });
            let digests = turboshake256_from_midstate_50_two_part_x4(&TURBO, streams);
            out[i..i + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[i] = self.leaf(stage, items[i].0, items[i].1);
        }
    }
}

impl CanopyHash<50> for Turbo {
    fn node(self, index: u32, left: &[u8; 50], right: &[u8; 50]) -> [u8; 50] {
        let buf = pack_turbo_node(index, left, right);
        self.hash(&buf)
    }
    fn nodes_batch(self, indices: &[u32], pairs: &[([u8; 50], [u8; 50])], out: &mut [[u8; 50]]) {
        debug_assert_eq!(indices.len(), pairs.len());
        debug_assert_eq!(indices.len(), out.len());
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= indices.len() {
                let bufs: [[u8; 105]; 8] = core::array::from_fn(|k| {
                    pack_turbo_node(indices[i + k], &pairs[i + k].0, &pairs[i + k].1)
                });
                let refs: [&[u8]; 8] = core::array::from_fn(|k| bufs[k].as_slice());
                let digests = turboshake256_from_midstate_50_x8(&TURBO, refs);
                out[i..i + 8].copy_from_slice(&digests);
                i += 8;
            }
        }
        while i + 4 <= indices.len() {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                pack_turbo_node(indices[i + k], &pairs[i + k].0, &pairs[i + k].1)
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = turboshake256_from_midstate_50_x4(&TURBO, refs);
            out[i..i + 4].copy_from_slice(&digests);
            i += 4;
        }
        let rem = indices.len() - i;
        if rem >= 2 {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let idx = i + k.min(rem - 1);
                pack_turbo_node(indices[idx], &pairs[idx].0, &pairs[idx].1)
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = turboshake256_from_midstate_50_x4(&TURBO, refs);
            out[i..i + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[i] = self.node(indices[i], &pairs[i].0, &pairs[i].1);
        }
    }
    fn nodes_from_children(self, start_idx: u32, children: &[[u8; 50]], out: &mut [[u8; 50]]) {
        debug_assert_eq!(children.len(), 2 * out.len());
        let mut i = 0usize;
        if qsag_asm::cpuid::probe_capabilities().avx512 {
            while i + 8 <= out.len() {
                let bufs: [[u8; 105]; 8] = core::array::from_fn(|k| {
                    let c = 2 * (i + k);
                    pack_turbo_node(start_idx + (i + k) as u32, &children[c], &children[c + 1])
                });
                let refs: [&[u8]; 8] = core::array::from_fn(|k| bufs[k].as_slice());
                let digests = turboshake256_from_midstate_50_x8(&TURBO, refs);
                out[i..i + 8].copy_from_slice(&digests);
                i += 8;
            }
        }
        while i + 4 <= out.len() {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let c = 2 * (i + k);
                pack_turbo_node(start_idx + (i + k) as u32, &children[c], &children[c + 1])
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = turboshake256_from_midstate_50_x4(&TURBO, refs);
            out[i..i + 4].copy_from_slice(&digests);
            i += 4;
        }
        let rem = out.len() - i;
        if rem >= 2 {
            let bufs: [[u8; 105]; 4] = core::array::from_fn(|k| {
                let idx = i + k.min(rem - 1);
                let c = 2 * idx;
                pack_turbo_node(start_idx + idx as u32, &children[c], &children[c + 1])
            });
            let refs: [&[u8]; 4] = core::array::from_fn(|k| bufs[k].as_slice());
            let digests = turboshake256_from_midstate_50_x4(&TURBO, refs);
            out[i..i + rem].copy_from_slice(&digests[..rem]);
        } else if rem == 1 {
            out[i] = self.node(start_idx + i as u32, &children[2 * i], &children[2 * i + 1]);
        }
    }
    fn root(self, stage: u8, depth: u8, top: &[u8; 50]) -> [u8; 50] {
        let mut buf = [0u8; 53];
        buf[0] = 2;
        buf[1] = stage;
        buf[2] = depth;
        buf[3..].copy_from_slice(top);
        self.hash(&buf)
    }
    fn pair_order(self, u: u64, hu: [u8; 50], hs: [u8; 50]) -> Option<([u8; 50], [u8; 50])> {
        qsag_whir_verified::step_merkle_pair_order_400(u, 0, hu, hs).map(|p| (p.left, p.right))
    }
}

#[derive(Clone, Copy)]
pub(super) struct Gl24;

fn encode_gl24_digest(d: qsag_whir_verified::Gl24Digest) -> [u8; 56] {
    let limbs = [d.l0, d.l1, d.l2, d.l3, d.l4, d.l5, d.l6];
    let mut bytes = [0u8; 56];
    for (dst, limb) in bytes.as_chunks_mut::<8>().0.iter_mut().zip(limbs) {
        *dst = limb.to_le_bytes();
    }
    bytes
}

impl Hash<56> for Gl24 {
    fn hash(self, input: &[u8]) -> [u8; 56] {
        let total = TREE.len() + input.len();
        if total <= 2624 {
            let mut buf = [0u8; 2624];
            buf[..TREE.len()].copy_from_slice(TREE);
            buf[TREE.len()..total].copy_from_slice(input);
            return poseidon2_gl24_hash56(GL_DOMAIN, &buf[..total]);
        }
        poseidon2_gl24_hash56(GL_DOMAIN, &[TREE, input].concat())
    }
    #[cfg(feature = "vulkan")]
    fn gpu_profile(self) -> qsag_accel::vulkan::CanopyProfile<'static> {
        qsag_accel::vulkan::CanopyProfile::HemGl24
    }
    fn canonical(digest: &[u8; 56]) -> bool {
        qsag_whir_verified::decode_canonical_gl24_at(digest, 0).is_some()
    }
}

impl CanopyHash<56> for Gl24 {
    fn node(self, index: u32, left: &[u8; 56], right: &[u8; 56]) -> [u8; 56] {
        let limbs = |d: &[u8; 56]| {
            core::array::from_fn(|i| {
                F::from_u64_reduced(u64::from_le_bytes(d.as_chunks::<8>().0[i]))
            })
        };
        let out = poseidon2_gl24_compress_merkle(
            &limbs(left),
            &limbs(right),
            &[
                F::from_u64_reduced(GL_DOMAIN),
                F::from_u64_reduced(index.into()),
            ],
        );
        encode_gl24_digest(qsag_whir_verified::Gl24Digest {
            l0: out[0].to_canonical_u64(),
            l1: out[1].to_canonical_u64(),
            l2: out[2].to_canonical_u64(),
            l3: out[3].to_canonical_u64(),
            l4: out[4].to_canonical_u64(),
            l5: out[5].to_canonical_u64(),
            l6: out[6].to_canonical_u64(),
        })
    }
    fn root(self, stage: u8, depth: u8, top: &[u8; 56]) -> [u8; 56] {
        let mut buf = [0u8; 59];
        buf[0] = 2;
        buf[1] = stage;
        buf[2] = depth;
        buf[3..].copy_from_slice(top);
        self.hash(&buf)
    }
    fn pair_order(self, u: u64, hu: [u8; 56], hs: [u8; 56]) -> Option<([u8; 56], [u8; 56])> {
        let hu_limbs = qsag_whir_verified::decode_canonical_gl24_digest(&hu)?;
        let hs_limbs = qsag_whir_verified::decode_canonical_gl24_digest(&hs)?;
        let ordered = qsag_whir_verified::step_merkle_pair_order_gl24(u, 0, hu_limbs, hs_limbs)?;
        Some((
            encode_gl24_digest(ordered.left),
            encode_gl24_digest(ordered.right),
        ))
    }
}
