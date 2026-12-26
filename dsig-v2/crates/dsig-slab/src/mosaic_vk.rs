// SPDX-License-Identifier: AGPL-3.0-or-later
//! Universal `(Mosaic/SLBC, SLRN)` verification key derivation (`SSQMOSVK1`) and `.mosvk` binary
//! artifact codec, matching Lean `Dsig.Compiler.MosaicVk` bit-for-bit.
//!
//! Any `(SLBC/SLCL, SLRN)` program (a venue clearing circuit, a `.zolean` supercompiler bounty,
//! a `SovereignAgent` word membrane, or a `SolanaLift.Surface` program) derives:
//! - its aligned power-of-two [`MosaicSubcubeDesc`] (`"MOSDESC1"`),
//! - its `32`-byte `Pi_GBF2` holographic structure root:
//!   `gbf_structure_root = TurboSHAKE256("SSQGBF2ST1" || canonical_circuit_bytes, 0x1F, 32)`,
//! - its `32`-byte verification key:
//!   `vk = TurboSHAKE256("SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root, 0x1F, 32)`.

use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};

use crate::slab_circuit::LoadedSlabCircuit;

/// 9-byte ASCII domain tag `"SSQMOSVK1"` (`Dsig.Compiler.MosaicVk.ssqMosVkTag`).
pub const SSQ_MOSVK_TAG: &[u8; 9] = b"SSQMOSVK1";

/// 10-byte ASCII domain tag `"SSQGBF2ST1"` (`Dsig.Compiler.MosaicVk.ssqGbfStructTag`).
pub const SSQ_GBF_STRUCT_TAG: &[u8; 10] = b"SSQGBF2ST1";

fn ceil_log2_u64(n: u64) -> u32 {
    let m = n.max(1);
    for acc in 0..=32u32 {
        if m <= (1u64 << acc) {
            return acc;
        }
    }
    32
}

/// Subcube bit-variable exponent for `items` 64-bit items (`>= 8`, matching Lean `subcubeLogBits`).
pub fn subcube_log_bits(items: usize) -> u32 {
    let bits = 64u64.saturating_mul(items.max(1) as u64);
    ceil_log2_u64(bits).max(8)
}

/// Canonical `(table_id, log_size)` Mosaic subcube specification list from circuit cost counts
/// `(words, and_rows, mul_rows, reads, call_instances)` (Lean `mosaicSpecsOfCounts`).
pub fn mosaic_specs_of_counts(
    words: usize,
    and_rows: usize,
    mul_rows: usize,
    reads: usize,
    call_instances: usize,
) -> Vec<(u32, u32)> {
    let mut specs = vec![(0, subcube_log_bits(words))];
    if and_rows > 0 {
        specs.push((1, subcube_log_bits(and_rows)));
    }
    if mul_rows > 0 {
        specs.push((2, subcube_log_bits(mul_rows)));
    }
    let ports = reads.saturating_add(call_instances);
    if ports > 0 {
        specs.push((3, subcube_log_bits(ports)));
    }
    specs
}

/// Derive the canonical [`MosaicSubcubeDesc`] of a [`LoadedSlabCircuit`]
/// (Lean `deriveCircuitMosaicDesc`).
pub fn derive_circuit_mosaic_desc(circuit: &LoadedSlabCircuit) -> MosaicSubcubeDesc {
    let (words, and_rows, mul_rows, reads, call_instances) = circuit.mosaic_cost_counts();
    MosaicSubcubeDesc::pack_layout(&mosaic_specs_of_counts(
        words,
        and_rows,
        mul_rows,
        reads,
        call_instances,
    ))
}

/// Derive the `32`-byte `Pi_GBF2` holographic structure root from canonical `SLBC` / `SLCL` bytes:
/// `TurboSHAKE256("SSQGBF2ST1" || canonical_bytes, 0x1F, 32)` (Lean `deriveCircuitGbfRoot`).
pub fn derive_gbf_root_from_bytes(canonical_bytes: &[u8]) -> [u8; 32] {
    let mut msg = Vec::with_capacity(SSQ_GBF_STRUCT_TAG.len() + canonical_bytes.len());
    msg.extend_from_slice(SSQ_GBF_STRUCT_TAG);
    msg.extend_from_slice(canonical_bytes);
    let mut out = [0u8; 32];
    turboshake256(&msg, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}

/// Derive the `32`-byte `Pi_GBF2` holographic structure root of a [`LoadedSlabCircuit`].
pub fn derive_circuit_gbf_root(circuit: &LoadedSlabCircuit) -> [u8; 32] {
    derive_gbf_root_from_bytes(circuit.source_bytes())
}

/// Canonical `"SSQMOSVK1"` preimage bytes:
/// `"SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root` (Lean `mosaicVkPreimage`).
pub fn mosaic_vk_preimage(desc: &MosaicSubcubeDesc, gbf_structure_root: &[u8; 32]) -> Vec<u8> {
    let desc_bytes = desc.encode_bytes();
    let mut pre = Vec::with_capacity(SSQ_MOSVK_TAG.len() + desc_bytes.len() + 32);
    pre.extend_from_slice(SSQ_MOSVK_TAG);
    pre.extend_from_slice(&desc_bytes);
    pre.extend_from_slice(gbf_structure_root);
    pre
}

/// Derive the canonical `32`-byte `SSQMOSVK1` verification key:
/// `vk = TurboSHAKE256("SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root, 0x1F, 32)`
/// (Lean `deriveMosaicVk`).
pub fn derive_mosaic_vk(desc: &MosaicSubcubeDesc, gbf_structure_root: &[u8; 32]) -> [u8; 32] {
    let pre = mosaic_vk_preimage(desc, gbf_structure_root);
    let mut vk = [0u8; 32];
    turboshake256(&pre, DOMAIN_IDEAL_ORACLE, &mut vk);
    vk
}

/// Self-verifying `.mosvk` registration artifact emitted alongside `.slbc` and `.slrn`
/// (Lean `Dsig.Compiler.MosaicVk.MosaicVkArtifact`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MosaicVkArtifact {
    pub desc: MosaicSubcubeDesc,
    pub gbf_structure_root: [u8; 32],
    pub vk: [u8; 32],
}

impl MosaicVkArtifact {
    /// Derive the [`MosaicVkArtifact`] for a [`LoadedSlabCircuit`] (Lean `MosaicVkArtifact.ofCircuit`).
    pub fn from_circuit(circuit: &LoadedSlabCircuit) -> Self {
        let desc = derive_circuit_mosaic_desc(circuit);
        let gbf_structure_root = derive_circuit_gbf_root(circuit);
        let vk = derive_mosaic_vk(&desc, &gbf_structure_root);
        Self {
            desc,
            gbf_structure_root,
            vk,
        }
    }

    /// Encode to `.mosvk` binary bytes:
    /// `"SSQMOSVK1" || mosaic_subcube_desc_bytes || gbf_structure_root (32B) || vk (32B)`
    /// (Lean `encodeMosVkArtifact`).
    pub fn to_mosvk_bytes(&self) -> Vec<u8> {
        let mut out = mosaic_vk_preimage(&self.desc, &self.gbf_structure_root);
        out.extend_from_slice(&self.vk);
        out
    }

    /// Decode and cryptographically self-verify `.mosvk` bytes (Lean `decodeMosVkArtifact`).
    pub fn from_mosvk_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() < SSQ_MOSVK_TAG.len() + 16 + 64
            || &bytes[..SSQ_MOSVK_TAG.len()] != SSQ_MOSVK_TAG
        {
            return None;
        }
        let (desc, rest) = MosaicSubcubeDesc::decode_prefix(&bytes[SSQ_MOSVK_TAG.len()..])?;
        if rest.len() != 64 || !desc.valid() {
            return None;
        }
        let gbf_structure_root: [u8; 32] = rest[..32].try_into().ok()?;
        let vk: [u8; 32] = rest[32..64].try_into().ok()?;
        if derive_mosaic_vk(&desc, &gbf_structure_root) != vk {
            return None;
        }
        Some(Self {
            desc,
            gbf_structure_root,
            vk,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mosaic_vk_artifact_roundtrip_and_tamper_rejection() {
        let desc = MosaicSubcubeDesc::pack_layout(&[(0, 10), (1, 12)]);
        let root = derive_gbf_root_from_bytes(b"SLBC-test-payload");
        let vk = derive_mosaic_vk(&desc, &root);
        let art = MosaicVkArtifact {
            desc,
            gbf_structure_root: root,
            vk,
        };
        let bytes = art.to_mosvk_bytes();
        assert_eq!(&bytes[..9], b"SSQMOSVK1");
        let decoded = MosaicVkArtifact::from_mosvk_bytes(&bytes).unwrap();
        assert_eq!(decoded, art);

        // Tampering any byte of gbf_structure_root or vk is rejected
        for idx in [bytes.len() - 40, bytes.len() - 1] {
            let mut bad = bytes.clone();
            bad[idx] ^= 1;
            assert!(MosaicVkArtifact::from_mosvk_bytes(&bad).is_none());
        }
    }
}
