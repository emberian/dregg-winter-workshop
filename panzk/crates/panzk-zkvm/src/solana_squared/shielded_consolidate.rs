// SPDX-License-Identifier: AGPL-3.0-or-later
//! An `8-to-1` dust consolidation of shielded notes, proved by their owner and checked by a receiver:
//! a hiding proof of Lean `PoolBanked.pool5ConsolidateBanked 12` (`Pool5Consolidate.pool5ConsolidateCircuit 12`).
//!
//! The browser wallet's `prover.wasm` (`dreggference/web/wallet-ext/prover-wasm`) includes this file.

use std::sync::OnceLock;

use dreggference_wire::pool5::{
    POOL5_CONSOLIDATE_INPUTS, POOL5_QUAD_DEPTH, Pool5ConsolidateInput, Pool5ConsolidatePublic,
    Pool5ConsolidateWitness,
};
use dreggference_wire::pool5_banked::{pool5_consolidate_bank_map, pool5_consolidate_banked_slbc};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::laps::Laps;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit};
use zeroize::Zeroizing;

use crate::checked;

use super::shielded_note::{Consolidating, Hash, bytes, owner_of, words};
use super::shielded_spend::Proven;

/// Lean `PoolBanked.pool5ConsolidateBanked 12`, its Keccak calls in one bank.
pub fn consolidate_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = pool5_consolidate_banked_slbc(POOL5_QUAD_DEPTH)
            .expect("the consolidate circuit is emitted at this depth");
        let mut laps = Laps::start("consolidate");
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the consolidate circuit loads");
        laps.lap("the circuit read");
        circuit
    })
}

/// An `8-to-1` dust consolidation as a receiver sees it: up to 8 active nullifiers (zeros in
/// unused padding slots), one consolidated output commitment, and the hiding proof.
#[derive(Clone, Debug)]
pub struct Consolidation {
    pub anchor: Hash,
    pub nullifiers: [Hash; POOL5_CONSOLIDATE_INPUTS],
    pub out_cm: Hash,
    pub proof: Proven,
}

impl Consolidation {
    /// Fixed header length: `anchor (32) || nullifiers[0..8] (256) || out_cm (32) = 320` bytes.
    pub const HEAD_BYTES: usize = 32 * (2 + POOL5_CONSOLIDATE_INPUTS);

    pub fn to_bytes(&self) -> Vec<u8> {
        [
            &self.anchor[..],
            self.nullifiers.as_flattened(),
            &self.out_cm[..],
            &self.proof.to_bytes(),
        ]
        .concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, proof) = b.split_first_chunk::<{ Self::HEAD_BYTES }>()?;
        let at = |i: usize| <Hash>::try_from(&head[32 * i..32 * i + 32]).expect("32 bytes");
        let nullifiers = std::array::from_fn(|i| at(1 + i));
        Some(Consolidation {
            anchor: at(0),
            nullifiers,
            out_cm: at(1 + POOL5_CONSOLIDATE_INPUTS),
            proof: Proven::from_bytes(proof)?,
        })
    }

    /// Active (non-zero) nullifiers burned by this consolidation.
    /// Inactive padding slots emit `[0; 32]` in `Pool5Consolidate` and do not burn any nullifier.
    pub fn active_nullifiers(&self) -> Vec<Hash> {
        self.nullifiers.iter().copied().filter(|nf| *nf != [0u8; 32]).collect()
    }

    /// The `48` public words of `Pool5ConsolidatePublic`.
    pub fn words(&self, scope: &Hash, binding: &Hash) -> Vec<u64> {
        let public = Pool5ConsolidatePublic {
            pool_root: self.anchor,
            pool_scope: *scope,
            nfs: self.nullifiers,
            cm_out: self.out_cm,
            binding: *binding,
        };
        public.public_words().to_vec()
    }

    /// Verify that this consolidation belongs to `scope`, is bound to `binding`, burns at least
    /// two distinct active nullifiers, and satisfies `PoolBanked.pool5ConsolidateBanked 12`.
    pub fn check(&self, scope: &Hash, binding: &Hash, profile: BinZkProfile) -> Result<(), String> {
        let active = self.active_nullifiers();
        if active.len() < 2 {
            return Err("a consolidation must merge at least two notes".into());
        }
        for i in 0..active.len() {
            if active[i + 1..].contains(&active[i]) {
                return Err("a consolidation with a duplicate nullifier".into());
            }
        }
        let words = self.words(scope, binding);
        let mut laps = Laps::start("consolidate");
        let checked = match &self.proof {
            Proven::Here(p) => checked::slab(consolidate_circuit(), &words, binding, profile, p)
                .map_err(|e| format!("a consolidation: {e}")),
            Proven::OnL1(_) => Err("a consolidation proof must be offchain slab format".into()),
        };
        laps.lap("the proof checked as a receiver does");
        checked
    }
}

impl Consolidating {
    /// Prove this consolidation for receivers that check it at once.
    pub fn prove(&self, profile: BinZkProfile, seed: [u8; 32]) -> Result<Consolidation, String> {
        if !(2..=POOL5_CONSOLIDATE_INPUTS).contains(&self.inputs.len()) {
            return Err("a consolidation requires 2 to 8 active notes".into());
        }
        let mut laps = Laps::start("consolidate");
        let out_note = self.out_note().ok_or("consolidation input amounts overflow")?;
        let out_cm = out_note.commitment();
        let mut rng = XofRng::bound(
            seed,
            b"solana-squared/shielded-consolidate/v1",
            &[&self.binding, &self.root, &out_cm],
            &[&words(&self.sk_spend)],
        );
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        let dummy_owner = owner_of(&self.sk_spend, &[0u8; 32]);
        let inputs: [Pool5ConsolidateInput; POOL5_CONSOLIDATE_INPUTS] =
            std::array::from_fn(|i| match self.inputs.get(i) {
                Some(inp) => Pool5ConsolidateInput {
                    active: true,
                    guardian_policy_root: inp.guard,
                    note: inp.note,
                    leaf_idx: inp.at.into(),
                    path: inp.path.clone(),
                },
                None => Pool5ConsolidateInput::dummy(
                    POOL5_QUAD_DEPTH,
                    dummy_owner,
                    fresh()[..24].try_into().expect("24 bytes"),
                ),
            });
        let w = Pool5ConsolidateWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: self.root,
            pool_scope: self.scope,
            tx_asset_id: self.tx_asset_id,
            sk_spend: self.sk_spend,
            out_guardian_policy_root: self.out_guard,
            inputs,
            out_salt: self.out_salt,
            binding: self.binding,
        };
        let (st, _, flat) = w.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let flat = Zeroizing::new(flat);
        if st.nfs[..self.inputs.len()].contains(&[0u8; 32]) {
            return Err("an active consolidation nullifier collided with zero".into());
        }
        laps.lap("the statement and the witness");
        let trace = pool5_consolidate_bank_map(POOL5_QUAD_DEPTH)
            .and_then(|m| m.bank(&flat))
            .ok_or("the consolidation's trace")?;
        drop(flat);
        laps.lap("the witness in the circuit's form");
        let proof = prove_slab_circuit(
            consolidate_circuit(),
            &st.public_words(),
            &trace,
            &self.binding,
            profile,
            Destination::Offchain,
            &mut rng,
        )
        .map_err(|e| format!("a consolidation: {e:?}"))?;
        laps.lap("the proof");
        Ok(Consolidation {
            anchor: self.root,
            nullifiers: st.nfs,
            out_cm: st.cm_out,
            proof: Proven::Here(proof),
        })
    }
}
