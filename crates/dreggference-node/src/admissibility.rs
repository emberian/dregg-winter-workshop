// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pre-response model admissibility verification gate for bonded custodians and pool workers.
//!
//! Because `RegisterModel` on Solana is permissionless, a malicious actor could register a
//! `ModelRecord` committing an inadmissible `PTQ1_0` weight block (such as stacked Walsh-Hadamard
//! `H_128`) to bait unguarded custodians into signing `PostResponse` and then slashing them via
//! `DisputeWinningTile`. [`ModelAdmissibilityGate`] enforces structural `block_admissible` checks
//! (full rank `>= r - 1`, all 12 off-diagonal `(r/4)x(r/4)` sub-blocks, and `16x16` Kronecker
//! unfolding rank `>= 12`) and root pinning BEFORE any worker computes or any custodian signs.

use std::collections::{BTreeMap, BTreeSet};

use dreggference_wire::pouw::{
    block_admissible, decode_ptq1_block_mod_p, merkle_verify, ptq1_block_leaf_hash, Prime,
    Ptq1WeightOpening, PRIMES18, PTQ1_BLOCK_BYTES, TILE,
};
use dreggference_wire::protocol::ModelRecord;
use thiserror::Error;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum AdmissibilityError {
    #[error("model {0} does not declare block_admissible_flag == 1")]
    FlagNotSet(u64),
    #[error("model {0} has zero ptq1_merkle_root")]
    ZeroMerkleRoot(u64),
    #[error("model {model_id} has invalid dimensions (k={k}, n={n}, r={r})")]
    InvalidDimensions {
        model_id: u64,
        k: u32,
        n: u32,
        r: u32,
    },
    #[error("model {0} is not in the operator's verified-admissible allowlist")]
    UnverifiedModel(u64),
    #[error("model {0} on-chain ptq1_merkle_root does not match verified allowlist root")]
    MerkleRootMismatch(u64),
    #[error("PTQ1_0 block opening failed Merkle verification against model {0}")]
    InvalidMerkleOpening(u64),
    #[error("PTQ1_0 block ({bl}, {bj}) for model {model_id} failed block_admissible rank/Kronecker check")]
    InadmissiblePtq1Block { model_id: u64, bl: usize, bj: usize },
    #[error("PTQ1_0 opening shape mismatch (expected blocks={}, q={})", TILE * PTQ1_BLOCK_BYTES, TILE)]
    MalformedOpening,
}

/// Operator-side pre-response admissibility verifier & verified-model registry.
#[derive(Clone, Debug)]
pub struct ModelAdmissibilityGate {
    /// Require `model_id` and its `ptq1_merkle_root` to be explicitly admitted via
    /// [`Self::verify_and_admit_ptq1_block`] or [`Self::admit_verified_root`] before responding.
    verified_models: BTreeMap<u64, [u8; 32]>,
    audited_models: BTreeSet<(u64, [u8; 32], u32, u32)>,
    verified_tiles: BTreeMap<(u64, [u8; 32], u32, u32), BTreeSet<usize>>,
}

impl Default for ModelAdmissibilityGate {
    fn default() -> Self {
        Self::strict()
    }
}

impl ModelAdmissibilityGate {
    /// Strict default: rejects any model not verified and admitted into `verified_models`.
    pub fn strict() -> Self {
        Self {
            verified_models: BTreeMap::new(),
            verified_tiles: BTreeMap::new(),
            audited_models: BTreeSet::new(),
        }
    }

    /// Pin an operator-audited `(model_id, ptq1_merkle_root)` pair into the verified allowlist.
    pub fn admit_verified_root(&mut self, model_id: u64, ptq1_merkle_root: [u8; 32]) {
        self.verified_models.insert(model_id, ptq1_merkle_root);
    }

    /// Cryptographically verify a `128 x 128` `PTQ1_0` weight block opening against
    /// `model.ptq1_merkle_root` AND check full `block_admissible` (full rank `>= 127`, all 12
    /// off-diagonal `32 x 32` sub-blocks `>= 24`, and `16 x 16` Kronecker unfolding rank `>= 12`)
    /// over every protocol prime. Admit the root once every tile has passed.
    pub fn verify_and_admit_ptq1_block(
        &mut self,
        model: &ModelRecord,
        bl: usize,
        bj: usize,
        opening: &Ptq1WeightOpening,
    ) -> Result<(), AdmissibilityError> {
        self.check_header(model)?;
        if model.dim_r as usize != TILE
            || opening.blocks.len() != TILE * PTQ1_BLOCK_BYTES
            || opening.q.len() != TILE
        {
            return Err(AdmissibilityError::MalformedOpening);
        }
        let n_tiles = (model.dim_n as usize) / TILE;
        let k_tiles = (model.dim_k as usize) / TILE;
        if bl >= k_tiles || bj >= n_tiles {
            return Err(AdmissibilityError::MalformedOpening);
        }
        let leaf = ptq1_block_leaf_hash(bl, bj, &opening.blocks, &opening.q);
        let idx = bl * n_tiles + bj;
        if opening.path.len() != (k_tiles * n_tiles).next_power_of_two().trailing_zeros() as usize
            || !merkle_verify(&model.ptq1_merkle_root, leaf, idx, &opening.path)
        {
            return Err(AdmissibilityError::InvalidMerkleOpening(model.model_id));
        }
        for modulus in PRIMES18 {
            let prime = Prime::new(modulus);
            let mat = decode_ptq1_block_mod_p(&opening.blocks, &opening.q, &prime);
            if !block_admissible(&mat, TILE, &prime) {
                return Err(AdmissibilityError::InadmissiblePtq1Block {
                    model_id: model.model_id,
                    bl,
                    bj,
                });
            }
        }
        let key = (
            model.model_id,
            model.ptq1_merkle_root,
            model.dim_k,
            model.dim_n,
        );
        let verified = self.verified_tiles.entry(key).or_default();
        verified.insert(idx);
        if verified.len() == k_tiles * n_tiles {
            self.verified_tiles.remove(&key);
            self.audited_models.insert(key);
            self.verified_models
                .insert(model.model_id, model.ptq1_merkle_root);
        }
        Ok(())
    }

    fn check_header(&self, model: &ModelRecord) -> Result<(), AdmissibilityError> {
        if model.block_admissible_flag != 1 {
            return Err(AdmissibilityError::FlagNotSet(model.model_id));
        }
        if model.ptq1_merkle_root == [0u8; 32] {
            return Err(AdmissibilityError::ZeroMerkleRoot(model.model_id));
        }
        if model.dim_r < 16
            || model.dim_r % 16 != 0
            || model.dim_k == 0
            || model.dim_n == 0
            || model.dim_k % model.dim_r != 0
            || model.dim_n % model.dim_r != 0
        {
            return Err(AdmissibilityError::InvalidDimensions {
                model_id: model.model_id,
                k: model.dim_k,
                n: model.dim_n,
                r: model.dim_r,
            });
        }
        Ok(())
    }

    /// Resolve a registered root from an operator pin or audit its complete local weight file.
    pub fn check_with_weights(
        &mut self,
        model: &ModelRecord,
        weights: Option<&crate::inference::Ptq1MatrixWorker>,
    ) -> Result<(), AdmissibilityError> {
        let status = self.check_model(model);
        let Some(weights) = weights else {
            return status;
        };
        match status {
            Ok(())
                if self.audited_models.contains(&(
                    model.model_id,
                    model.ptq1_merkle_root,
                    model.dim_k,
                    model.dim_n,
                )) =>
            {
                Ok(())
            }
            Ok(()) | Err(AdmissibilityError::UnverifiedModel(_)) => {
                weights.verify_registered_weights(model, self)
            }
            Err(e) => Err(e),
        }
    }

    /// Gate called before executing inference or signing `PostResponse` for `model`.
    pub fn check_model(&self, model: &ModelRecord) -> Result<(), AdmissibilityError> {
        self.check_header(model)?;
        {
            let expected = self
                .verified_models
                .get(&model.model_id)
                .ok_or(AdmissibilityError::UnverifiedModel(model.model_id))?;
            if expected != &model.ptq1_merkle_root {
                return Err(AdmissibilityError::MerkleRootMismatch(model.model_id));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pouw::{TileDisputeBundle, TileOpeningKind};

    const FIXTURE_HONEST_PTQ1: &[u8] =
        include_bytes!("../../../tests/fixtures/winning_tile_ptq1_r128.bin");
    const FIXTURE_BAD_H128: &[u8] =
        include_bytes!("../../../tests/fixtures/inadmissible_ptq1_stacked_h_r128.bin");

    fn dummy_model(model_id: u64, root: [u8; 32]) -> ModelRecord {
        ModelRecord {
            model_id,
            registrar: [1; 32],
            ptq1_merkle_root: root,
            batch_sumcheck_weight_root: [0; 32],
            dim_m: 128,
            dim_k: 256,
            dim_n: 256,
            dim_r: 128,
            block_admissible_flag: 1,
            creator_royalty_pubkey: [0; 32],
            royalty_bps: 0,
            bump: 255,
        }
    }

    #[test]
    fn gate_admits_honest_ptq1_and_rejects_stacked_h128_and_unverified_models() {
        let mut gate = ModelAdmissibilityGate::strict();

        let honest_root: [u8; 32] = FIXTURE_HONEST_PTQ1[..32].try_into().unwrap();
        let honest_bundle = TileDisputeBundle::from_bytes(&FIXTURE_HONEST_PTQ1[32..]).unwrap();
        let honest_pf = honest_bundle.proof.unwrap();
        let TileOpeningKind::Ptq1(honest_open) = honest_bundle.opening else {
            panic!("expected Ptq1 opening");
        };
        let honest_model = dummy_model(1, honest_root);

        // Before verification, strict gate refuses the unverified model.
        assert_eq!(
            gate.check_model(&honest_model),
            Err(AdmissibilityError::UnverifiedModel(1))
        );

        // One verified tile cannot admit a four-tile model.
        gate.verify_and_admit_ptq1_block(
            &honest_model,
            honest_pf.l as usize,
            honest_pf.j as usize,
            &honest_open,
        )
        .unwrap();
        assert_eq!(
            gate.check_model(&honest_model),
            Err(AdmissibilityError::UnverifiedModel(1))
        );

        let leaves =
            [0, 1].map(|j| ptq1_block_leaf_hash(0, j, &honest_open.blocks, &honest_open.q));
        let mut two = dummy_model(
            3,
            dreggference_wire::pouw::node_hash(&leaves[0], &leaves[1]),
        );
        two.dim_k = 128;
        let mut tile = honest_open;
        tile.path = vec![leaves[1]];
        gate.verify_and_admit_ptq1_block(&two, 0, 0, &tile).unwrap();
        gate.verify_and_admit_ptq1_block(&two, 0, 0, &tile).unwrap();
        assert_eq!(
            gate.check_model(&two),
            Err(AdmissibilityError::UnverifiedModel(3))
        );
        tile.path = vec![leaves[0]];
        gate.verify_and_admit_ptq1_block(&two, 0, 1, &tile).unwrap();
        gate.check_model(&two).unwrap();

        // Inadmissible stacked Walsh-Hadamard H_128 block MUST be rejected!
        let bad_root: [u8; 32] = FIXTURE_BAD_H128[..32].try_into().unwrap();
        let bad_bundle = TileDisputeBundle::from_bytes(&FIXTURE_BAD_H128[32..]).unwrap();
        let TileOpeningKind::InadmissiblePtq1Block {
            bl, bj, opening, ..
        } = bad_bundle.opening
        else {
            panic!("expected InadmissiblePtq1Block");
        };
        let bad_model = dummy_model(2, bad_root);
        assert_eq!(
            gate.verify_and_admit_ptq1_block(&bad_model, bl as usize, bj as usize, &opening),
            Err(AdmissibilityError::InadmissiblePtq1Block {
                model_id: 2,
                bl: bl as usize,
                bj: bj as usize
            })
        );
        assert_eq!(
            gate.check_model(&bad_model),
            Err(AdmissibilityError::UnverifiedModel(2))
        );
    }
}
