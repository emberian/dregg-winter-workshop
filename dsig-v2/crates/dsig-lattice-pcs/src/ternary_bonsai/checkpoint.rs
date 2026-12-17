//! Reusable public weight preprocessing. Cache only the row commitments.
//! Opening still uses the signed bitplanes from the worker's local model.

use super::{OuterLab71Params, CompactTernaryState, PackedTernaryTile, validate_tile};
use crate::commit::{PackedWitness, finish_root};
use crate::params::ColumnKind;
use crate::ring71::{RING71_WIRE_BYTES, Ring71Coeff};
use alloc::vec::Vec;
use dsig_field::fp::Fp;

impl CompactTernaryState {
    /// Fixed length from the local parameters. No sizes come from disk.
    pub fn checkpoint_len(params: &OuterLab71Params) -> usize {
        params.shape.m_rows * params.shape.kappa_1 * RING71_WIRE_BYTES
    }

    /// Recover tier one from its little-endian balanced digits, one ring
    /// at a time. The compact state never needs to retain both forms.
    pub fn rows_bytes(&self, params: &OuterLab71Params) -> Vec<u8> {
        let shape = &params.shape;
        assert_eq!(self.0.g_t.len(), shape.len_gt());
        let radix = Fp::new(1 << shape.b_t);
        let mut out = Vec::with_capacity(Self::checkpoint_len(params));
        for digits in self.0.g_t.chunks_exact(shape.d_t) {
            let mut ring = Ring71Coeff::ZERO;
            for digit in digits.iter().rev() {
                for (value, &d) in ring.0.iter_mut().zip(&digit.0) {
                    *value = *value * radix + d;
                }
            }
            out.extend_from_slice(&ring.to_wire_bytes());
        }
        out
    }

    /// Parse a candidate checkpoint and recompute the root using the local
    /// blinder, parameters and canonical decomposition. The caller must
    /// authenticate this root (or the ordered model commitment containing
    /// it) against an independent pin before using the candidate. Decoding
    /// alone does not prove the rows correspond to the supplied tile.
    pub fn restore_from_rows(
        params: &OuterLab71Params,
        tile: PackedTernaryTile,
        blinder_seed: [u8; 32],
        rows: &[u8],
    ) -> Option<Self> {
        if rows.len() != Self::checkpoint_len(params) || !validate_tile(params, &tile) {
            return None;
        }
        let stride = params.shape.kappa_1 * RING71_WIRE_BYTES;
        let mut tier1 = Vec::with_capacity(params.shape.m_rows);
        for row in rows.chunks_exact(stride) {
            let mut rings = Vec::with_capacity(params.shape.kappa_1);
            for chunk in row.chunks_exact(RING71_WIRE_BYTES) {
                rings.push(Ring71Coeff::from_wire_bytes(chunk.try_into().ok()?)?);
            }
            tier1.push(rings);
        }
        let mut state = finish_root(
            params,
            ColumnKind::Ternary,
            Vec::new(),
            PackedWitness::Ternary {
                pos: tile.pos_words,
                neg: tile.neg_words,
            },
            Vec::new(),
            tier1,
            Vec::new(),
            blinder_seed,
            0,
            0,
        );
        state.tier1 = Vec::new();
        Some(Self(state))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ring71::SecurityTier;
    use crate::ternary_bonsai::commit_ternary_packed;

    #[test]
    fn compact_rows_roundtrip_and_reject_malformed() {
        let params =
            OuterLab71Params::setup_norm1_for_tier(12, SecurityTier::Standard128, [41; 32]).unwrap();
        let tile = PackedTernaryTile::sample_bonsai_tile(37, 103, 12, 44);
        let seed = [43; 32];
        let (dense, _) = commit_ternary_packed(&params, &tile, seed);
        let cold = CompactTernaryState::commit(&params, tile.clone(), seed).unwrap();
        let bytes = cold.rows_bytes(&params);
        assert_eq!(bytes.len(), CompactTernaryState::checkpoint_len(&params));
        // Independent check of digit order and the exact public row codec.
        let expected: Vec<_> = dense
            .tier1
            .iter()
            .flatten()
            .flat_map(Ring71Coeff::to_wire_bytes)
            .collect();
        assert_eq!(bytes, expected);
        let decode =
            |data: &[u8]| CompactTernaryState::restore_from_rows(&params, tile.clone(), seed, data);
        let warm = decode(&bytes).unwrap();
        assert_eq!(warm.root(), cold.root());
        assert_eq!(warm.0.g_t, cold.0.g_t);
        assert_eq!(warm.0.packed, cold.0.packed);
        assert_eq!(warm.rows_bytes(&params), bytes);
        assert_eq!(warm.payload_bytes(), cold.payload_bytes());
        assert!(decode(&bytes[..bytes.len() - 1]).is_none());
        let mut bad = bytes.clone();
        bad.push(0);
        assert!(decode(&bad).is_none());
        bad = bytes.clone();
        bad[RING71_WIRE_BYTES - 1] |= 0x80;
        assert!(decode(&bad).is_none());
        bad = bytes.clone();
        bad[..8].copy_from_slice(&dsig_field::fp::P.to_le_bytes());
        assert!(decode(&bad).is_none());
        // A different but canonical row must fail the independent root check.
        bad = bytes.clone();
        bad[..RING71_WIRE_BYTES].fill(0);
        assert_ne!(decode(&bad).unwrap().root(), cold.root());
        let mut overlap = tile;
        overlap.pos_words[0] |= 1;
        overlap.neg_words[0] |= 1;
        assert!(CompactTernaryState::restore_from_rows(&params, overlap, seed, &bytes).is_none());
    }
}
