// SPDX-License-Identifier: AGPL-3.0-or-later
//! A spend of a shielded note, proved by its owner and checked by a receiver: a hiding proof of Lean `Pool5Spend.pool5SpendCircuit 12`.
//!
//! The browser wallet's `prover.wasm` (`dreggference/web/wallet-ext/prover-wasm`) is this file.

use std::sync::OnceLock;

use dreggference_wire::pool_spend::QuadStep;
use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, Pool5InputWitness, Pool5SpendPublic, Pool5SpendWitness};
use dreggference_wire::pool5_banked::{BankedCircuit, bank_map, banked_slbc};
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use zeroize::Zeroizing;

use super::shielded_note::{Hash, Spending, bytes, owner_of, words};

/// Lean `Pool5Spend.pool5SpendCircuit 12`, its Keccak calls in one bank.
pub fn spend_circuit() -> &'static LoadedSlabCircuit {
    static C: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    C.get_or_init(|| {
        let slbc = banked_slbc(BankedCircuit::Spend, POOL5_QUAD_DEPTH).expect("the spend circuit is emitted at this depth");
        LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the spend circuit loads")
    })
}

/// A spend as a receiver sees it: which note, it does not learn.
#[derive(Clone, Debug)]
pub struct Spend {
    pub anchor: Hash,
    pub nullifiers: [Hash; 2],
    /// The notes it makes. The first of an intent is the intent note.
    pub made: [Hash; 3],
    pub proof: SlabCircuitProof,
}

impl Spend {
    /// The root, the two nullifiers, the three commitments, and the proof in its own form.
    pub fn to_bytes(&self) -> Vec<u8> {
        [&self.anchor[..], self.nullifiers.as_flattened(), self.made.as_flattened(), &self.proof.to_bytes()].concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, proof) = b.split_first_chunk::<192>()?;
        let at = |i: usize| <Hash>::try_from(&head[32 * i..32 * i + 32]).expect("32 bytes");
        Some(Spend { anchor: at(0), nullifiers: [at(1), at(2)], made: [at(3), at(4), at(5)], proof: SlabCircuitProof::from_bytes(proof)? })
    }

    /// The statement of a spend that takes `out` lamports out of the notes.
    fn words(&self, scope: &Hash, out: u64, binding: &Hash) -> Vec<u64> {
        let public = Pool5SpendPublic {
            pool_root: self.anchor,
            pool_scope: *scope,
            nf0: self.nullifiers[0],
            nf1: self.nullifiers[1],
            cm_out: self.made,
            pub_asset: [0; 32],
            pub_out: out,
            binding: *binding,
        };
        public.public_words().to_vec()
    }

    pub fn check(&self, scope: &Hash, out: u64, binding: &Hash, profile: BinZkProfile) -> Result<(), String> {
        verify_slab_circuit(spend_circuit(), &self.words(scope, out, binding), binding, profile, Destination::Offchain, &self.proof)
            .map_err(|e| format!("a spend: {e:?}"))
    }
}

impl Spending {
    /// What a proof of this spend from `seed` is made with: its randomness, and the second input, which is of nothing: its key,
    /// its guard and its note.
    fn made_with(&self, seed: [u8; 32]) -> (XofRng, Hash, Hash, DrgPool5Note) {
        let made = self.made.map(|n| n.commitment());
        let mut rng =
            XofRng::bound(seed, b"solana-squared/shielded-spend/v1", &[&self.binding, &self.root, made.as_flattened()], &[&words(&self.owned.key)]);
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        let (key, guard) = (fresh(), fresh());
        let dummy = DrgPool5Note::standard(self.owned.note.asset_id, 0, owner_of(&key, &guard), fresh()[..24].try_into().expect("24 bytes"));
        (rng, key, guard, dummy)
    }

    /// The second input of the spend proved from `seed`: its key, its guard and its note. Another proof about the same spend has the
    /// same second nullifier by it (`super::credentials::Innocence`).
    pub fn second_input(&self, seed: [u8; 32]) -> (Hash, Hash, DrgPool5Note) {
        let (_, key, guard, dummy) = self.made_with(seed);
        (key, guard, dummy)
    }

    /// Prove it.
    pub fn prove(&self, profile: BinZkProfile, seed: [u8; 32]) -> Result<Spend, String> {
        let (owned, asset) = (&self.owned, self.owned.note.asset_id);
        let (mut rng, key, guard, dummy) = self.made_with(seed);
        let empty = QuadStep { position: 0, siblings: [[0; 32]; 3] };
        let w = Pool5SpendWitness {
            depth: POOL5_QUAD_DEPTH,
            pool_root: self.root,
            pool_scope: self.scope,
            tx_asset_id: asset,
            in_notes: [
                Pool5InputWitness {
                    note: owned.note, is_dummy: false, leaf_idx: self.at.into(), sk_spend: owned.key, guardian_policy_root: owned.guard, path: self.path.clone(),
                },
                Pool5InputWitness { note: dummy, is_dummy: true, leaf_idx: 0, sk_spend: key, guardian_policy_root: guard, path: vec![empty; POOL5_QUAD_DEPTH] },
            ],
            out_notes: self.made,
            pub_out: self.out,
            binding: self.binding,
        };
        let (st, flat) = w.build_statement_and_trace().map_err(|e| format!("{e:?}"))?;
        let flat = Zeroizing::new(flat);
        let trace = bank_map(BankedCircuit::Spend, POOL5_QUAD_DEPTH).and_then(|m| m.bank(&flat)).ok_or("the spend's trace")?;
        let proof = prove_slab_circuit(spend_circuit(), &st.public_words(), &trace, &self.binding, profile, Destination::Offchain, &mut rng)
            .map_err(|e| format!("a spend: {e:?}"))?;
        Ok(Spend { anchor: self.root, nullifiers: [st.nf0, st.nf1], made: st.cm_out, proof })
    }
}
