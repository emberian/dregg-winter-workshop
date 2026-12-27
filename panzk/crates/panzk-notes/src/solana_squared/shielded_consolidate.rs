// SPDX-License-Identifier: AGPL-3.0-or-later
//! A `2/4/8-to-1` dust consolidation of shielded notes, proved by their owner and checked by a receiver:
//! a hiding proof of Lean `PoolBanked.pool5ConsolidateBanked 12 width`.
//!
//! The browser wallet's `prover.wasm` (`dreggference/web/wallet-ext/prover-wasm`) includes this file.

use std::sync::OnceLock;

use dreggference_wire::pool5::{
    ConsolidateWidth, POOL5_CONSOLIDATE_INPUTS, POOL5_QUAD_DEPTH, Pool5ConsolidateInput,
    Pool5ConsolidatePublic, Pool5ConsolidateWitness,
};
use dreggference_wire::pool5_banked::consolidate_artifacts;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::laps::Laps;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit};
use zeroize::Zeroizing;

use crate::checked;

use super::shielded_note::{Consolidating, Hash, bytes, owner_of, words};
use super::shielded_spend::{Proven, tier};
use dsig_solana_wire::claim_run::shielded::consolidate_key;
use dsig_solana_wire::prover::{encode_slbc_vk_payload_for_sbf, prove_slbc_for_sbf_with_tier};

/// The original eight-input key, including for historical proofs.
pub fn consolidate_circuit() -> &'static LoadedSlabCircuit {
    consolidate_circuit_for(ConsolidateWidth::Eight)
}

/// Each emitted depth-12 key is loaded once, only when requested.
pub fn consolidate_circuit_for(width: ConsolidateWidth) -> &'static LoadedSlabCircuit {
    static TWO: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    static FOUR: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    static EIGHT: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    let key = match width {
        ConsolidateWidth::Two => &TWO,
        ConsolidateWidth::Four => &FOUR,
        ConsolidateWidth::Eight => &EIGHT,
    };
    key.get_or_init(|| {
        let (slbc, _) = consolidate_artifacts(POOL5_QUAD_DEPTH, width)
            .expect("the consolidate circuit is emitted at this depth");
        let mut laps = Laps::start("consolidate");
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).expect("the consolidate circuit loads");
        laps.lap("the circuit read");
        circuit
    })
}

/// Solana seals the SLBC together with its checked SLIR lowering. Load only
/// the requested width, and compare it with the claim program's pin.
pub fn l1_consolidate_key(width: ConsolidateWidth) -> (&'static [u8], Hash) {
    type Key = OnceLock<(Vec<u8>, Hash)>;
    static TWO: Key = OnceLock::new();
    static FOUR: Key = OnceLock::new();
    static EIGHT: Key = OnceLock::new();
    let key = match width {
        ConsolidateWidth::Two => &TWO,
        ConsolidateWidth::Four => &FOUR,
        ConsolidateWidth::Eight => &EIGHT,
    };
    let (payload, digest) = key.get_or_init(|| {
        let (slbc, _) = consolidate_artifacts(POOL5_QUAD_DEPTH, width).expect("depth-12 consolidation");
        let vk = encode_slbc_vk_payload_for_sbf(slbc).expect("the banked key lowers to SLIR");
        assert_eq!(consolidate_key(width.capacity() as u8), Some(&vk.1));
        vk
    });
    (payload, *digest)
}

/// A dust consolidation as a receiver sees it: up to eight active nullifiers (zeros in
/// unused padding slots), one consolidated output commitment, and the hiding proof.
#[derive(Clone, Debug)]
pub struct Consolidation {
    pub anchor: Hash,
    pub nullifiers: [Hash; POOL5_CONSOLIDATE_INPUTS],
    pub out_cm: Hash,
    pub proof: Proven,
    pub width: ConsolidateWidth,
}

impl Consolidation {
    /// Fixed header length: `anchor (32) || nullifiers[0..8] (256) || out_cm (32) = 320` bytes.
    pub const HEAD_BYTES: usize = 32 * (2 + POOL5_CONSOLIDATE_INPUTS);

    pub fn to_bytes(&self) -> Vec<u8> {
        // Existing proofs start with the slab tag after the fixed header. A
        // leading 2 or 4 selects a smaller key unambiguously. The circuit digest
        // in the proof statement authenticates that choice.
        let tag: &[u8] = match self.width {
            ConsolidateWidth::Two => &[2],
            ConsolidateWidth::Four => &[4],
            ConsolidateWidth::Eight => &[],
        };
        [
            &self.anchor[..],
            self.nullifiers.as_flattened(),
            &self.out_cm[..],
            tag,
            &self.proof.to_bytes(),
        ]
        .concat()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (head, proof) = b.split_first_chunk::<{ Self::HEAD_BYTES }>()?;
        let at = |i: usize| <Hash>::try_from(&head[32 * i..32 * i + 32]).expect("32 bytes");
        let nullifiers = std::array::from_fn(|i| at(1 + i));
        let (width, proof) = match proof {
            [2, rest @ ..] => (ConsolidateWidth::Two, rest),
            [4, rest @ ..] => (ConsolidateWidth::Four, rest),
            _ => (ConsolidateWidth::Eight, proof),
        };
        Some(Consolidation {
            width,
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
    /// two distinct active nullifiers, and satisfies its selected banked key.
    pub fn check(&self, scope: &Hash, binding: &Hash, profile: BinZkProfile) -> Result<(), String> {
        self.check_for(scope, binding, profile, false)
    }

    /// The account fixes the proof destination. Both receivers see the same 48 words.
    pub fn check_for(&self, scope: &Hash, binding: &Hash, profile: BinZkProfile, l1: bool) -> Result<(), String> {
        let active = self.active_nullifiers();
        if active.len() < 2 {
            return Err("a consolidation must merge at least two notes".into());
        }
        if self.nullifiers[self.width.capacity()..].iter().any(|nf| *nf != [0; 32]) {
            return Err("a consolidation with an active nullifier outside its key's width".into());
        }
        for i in 0..active.len() {
            if active[i + 1..].contains(&active[i]) {
                return Err("a consolidation with a duplicate nullifier".into());
            }
        }
        let words = self.words(scope, binding);
        let mut laps = Laps::start("consolidate");
        let checked = match (&self.proof, l1) {
            (Proven::Here(p), false) => checked::slab(consolidate_circuit_for(self.width), &words, binding, profile, p)
                .map_err(|e| format!("a consolidation: {e}")),
            (p @ Proven::OnL1(_), true) => p.check_l1(l1_consolidate_key(self.width), &words, profile),
            _ => Err("a consolidation in another form than the account's key asks for".into()),
        };
        laps.lap("the proof checked as a receiver does");
        checked
    }
}

impl Consolidating {
    /// Prove this consolidation for receivers that check it at once.
    pub fn prove(&self, profile: BinZkProfile, seed: [u8; 32]) -> Result<Consolidation, String> {
        self.prove_for(profile, seed, false)
    }

    /// Prove for the verifier the account selected, using its smallest fitting key.
    pub fn prove_for(&self, profile: BinZkProfile, seed: [u8; 32], l1: bool) -> Result<Consolidation, String> {
        let width = ConsolidateWidth::for_inputs(self.inputs.len())
            .ok_or("a consolidation requires 2 to 8 active notes")?;
        self.prove_for_width(profile, seed, width, l1)
    }

    /// A queued wallet job can still request the original eight-slot key.
    pub(crate) fn prove_for_width(
        &self,
        profile: BinZkProfile,
        seed: [u8; 32],
        width: ConsolidateWidth,
        l1: bool,
    ) -> Result<Consolidation, String> {
        if !(2..=width.capacity()).contains(&self.inputs.len()) {
            return Err("the consolidation does not fit its requested key".into());
        }
        let mut laps = Laps::start("consolidate");
        let out_note = self.out_note().ok_or("consolidation input amounts overflow")?;
        let out_cm = out_note.commitment();
        // Reproving a queued job under a narrower key may reuse its seed.
        // Separate those streams and keep the original stream for old jobs.
        let domain: &[u8] = match (l1, width) {
            (true, ConsolidateWidth::Two) => b"solana-squared/shielded-consolidate/l1/2/v1",
            (true, ConsolidateWidth::Four) => b"solana-squared/shielded-consolidate/l1/4/v1",
            (true, ConsolidateWidth::Eight) => b"solana-squared/shielded-consolidate/l1/8/v1",
            (false, ConsolidateWidth::Two) => b"solana-squared/shielded-consolidate/2/v1",
            (false, ConsolidateWidth::Four) => b"solana-squared/shielded-consolidate/4/v1",
            (false, ConsolidateWidth::Eight) => b"solana-squared/shielded-consolidate/v1",
        };
        let mut rng = XofRng::bound(
            seed,
            domain,
            &[&self.binding, &self.root, &out_cm],
            &[&words(&self.sk_spend)],
        );
        let mut fresh = || bytes(&std::array::from_fn(|_| rng.next_u64()));
        // Only the masked slots *inside* the selected circuit need dummy paths.
        let dummy_owner = (self.inputs.len() < width.capacity())
            .then(|| owner_of(&self.sk_spend, &[0u8; 32]));
        let inputs: [Pool5ConsolidateInput; POOL5_CONSOLIDATE_INPUTS] =
            std::array::from_fn(|i| match self.inputs.get(i) {
                Some(inp) => Pool5ConsolidateInput {
                    active: true,
                    guardian_policy_root: inp.guard,
                    note: inp.note,
                    leaf_idx: inp.at.into(),
                    path: inp.path.clone(),
                },
                None if i >= width.capacity() => Pool5ConsolidateInput::dummy(0, [0; 32], [0; 24]),
                None => Pool5ConsolidateInput::dummy(
                    POOL5_QUAD_DEPTH,
                    dummy_owner.expect("masked slot inside the chosen width"),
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
        let (st, _, flat) = w.build_for_width(width).map_err(|e| format!("{e:?}"))?;
        let flat = Zeroizing::new(flat);
        if st.nfs[..self.inputs.len()].contains(&[0u8; 32]) {
            return Err("an active consolidation nullifier collided with zero".into());
        }
        laps.lap("the statement and the witness");
        let (slbc, map) = consolidate_artifacts(POOL5_QUAD_DEPTH, width).ok_or("the consolidation's key")?;
        let trace = map.bank(&flat).ok_or("the consolidation's trace")?;
        drop(flat);
        laps.lap("the witness in the circuit's form");
        let proof = if l1 {
            let entropy = fresh();
            let p = prove_slbc_for_sbf_with_tier(slbc, &[&trace], tier(profile), &entropy)
                .map_err(|e| format!("a consolidation on Solana: {e:?}"))?;
            if Some(&p.proved.vk_digest) != consolidate_key(width.capacity() as u8) {
                return Err("the consolidation circuit differs from the vault's".into());
            }
            Proven::OnL1(p.proved.proof_bytes)
        } else {
            let p = prove_slab_circuit(
                consolidate_circuit_for(width), &st.public_words(), &trace, &self.binding,
                profile, Destination::Offchain, &mut rng,
            ).map_err(|e| format!("a consolidation: {e:?}"))?;
            Proven::Here(p)
        };
        laps.lap("the proof");
        Ok(Consolidation {
            width,
            anchor: self.root,
            nullifiers: st.nfs,
            out_cm: st.cm_out,
            proof,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{DrgPool5Note, SparsePool5Tree};

    #[test]
    fn all_widths_preserve_the_statement_and_reject_mutations() {
        use ConsolidateWidth::*;
        assert_eq!(ConsolidateWidth::for_inputs(1), None);
        assert_eq!(ConsolidateWidth::for_inputs(9), None);
        for depth in [2, POOL5_QUAD_DEPTH] {
            let sk = [17; 32];
            let asset = [31; 32];
            let mut tree = SparsePool5Tree::new(depth).unwrap();
            let notes = std::array::from_fn::<_, 8, _>(|i| {
                let guard = [40 + i as u8; 32];
                let note = DrgPool5Note::standard(
                    asset,
                    10 + i as u64,
                    owner_of(&sk, &guard),
                    [70 + i as u8; 24],
                );
                let (at, _) = tree.insert(note.commitment()).unwrap();
                (note, guard, at)
            });
            for (n, width) in (2..=8).zip([Two, Four, Four, Eight, Eight, Eight, Eight]) {
                assert_eq!(ConsolidateWidth::for_inputs(n), Some(width));
                let inputs = std::array::from_fn(|i| {
                    if i >= n {
                        return Pool5ConsolidateInput::dummy(depth, [0; 32], [0; 24]);
                    }
                    let (note, guardian_policy_root, at) = notes[i];
                    Pool5ConsolidateInput {
                        active: true,
                        note,
                        guardian_policy_root,
                        leaf_idx: at.into(),
                        path: tree.opening(at).unwrap().0,
                    }
                });
                let wit = Pool5ConsolidateWitness {
                    depth,
                    pool_root: tree.root(),
                    pool_scope: [9; 32],
                    tx_asset_id: asset,
                    sk_spend: sk,
                    out_guardian_policy_root: [13; 32],
                    inputs,
                    out_salt: [7; 24],
                    binding: [3; 32],
                };
                let (legacy, note, _) = wit.build_statement_and_trace().unwrap();
                let (st, output, flat) = wit.build_for_width(width).unwrap();
                assert_eq!((st, output), (legacy, note));
                assert_eq!(st.cm_out, output.commitment());
                assert_eq!(output.amount, (10..(10 + n as u64)).sum::<u64>());
                assert!(st.nfs[..n].iter().all(|nf| *nf != [0; 32]));
                assert!(st.nfs[n..].iter().all(|nf| *nf == [0; 32]));
                let (slbc, map) = consolidate_artifacts(depth, width).unwrap();
                let c = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
                assert_eq!(map.bases.len(), 3 + width.capacity() * (3 + depth));
                assert_eq!(c.pub_io_words(), &(0..48).collect::<Vec<_>>());
                let bank = map.bank(&flat).unwrap();
                let public = st.public_words();
                c.check_witness(&public, &bank).unwrap();
                if depth == POOL5_QUAD_DEPTH {
                    assert_eq!(c.digest50(), consolidate_circuit_for(width).digest50());
                    let key = super::super::shielded_note::ShieldedKey {
                        asset: 1,
                        pool: [0; 50],
                        slack: [0; 2],
                        floor: 1,
                        epoch_slots: 1,
                        out: None,
                    };
                    assert_eq!(key.consolidate_circuit_for(n), Some(*c.digest50()));
                }
                // Mutate both the statement and the matching trace word. The
                // constraint rows must reject it even when public I/O agrees.
                for idx in [8, 40].into_iter().chain((n < 8).then_some(8 + 4 * n)) {
                    let mut changed = public;
                    changed[idx] ^= 1;
                    let mut corrupt = bank.clone();
                    corrupt[idx] ^= 1;
                    assert!(c.check_witness(&changed, &corrupt).is_err());
                }
                if width != Eight {
                    let mut oversized = wit.clone();
                    let (note, guardian_policy_root, at) = notes[width.capacity()];
                    oversized.inputs[width.capacity()] = Pool5ConsolidateInput {
                        active: true,
                        note,
                        guardian_policy_root,
                        leaf_idx: at.into(),
                        path: tree.opening(at).unwrap().0,
                    };
                    assert!(oversized.build_for_width(Eight).is_ok());
                    assert_eq!(
                        oversized.build_for_width(width),
                        Err(dreggference_wire::pool5::Pool5Error::ConservationViolation),
                    );
                    // Force the first padding mask on without changing any
                    // public words, or opening the note it would spend.
                    let mut corrupt = bank.clone();
                    let pad = 48 + 333 + width.capacity() * (994 + 345 * depth);
                    corrupt[map.pos(pad)] = u64::MAX;
                    assert!(c.check_witness(&public, &corrupt).is_err());
                }
            }
        }
    }

    #[test]
    fn consolidation_key_sizes() {
        use ConsolidateWidth::*;
        for width in [Two, Four, Eight] {
            let (payload, digest) = l1_consolidate_key(width);
            assert_eq!(consolidate_key(width.capacity() as u8), Some(&digest));
            let vk = dsig_solana_wire::wprg::VkView::parse(payload).expect("lowered consolidation VK parses");
            assert!(vk.wprg.word_vars() <= dsig_solana_wire::wprg::MAX_WORD_VARS);
            assert!(vk.row_vars() <= dsig_solana_wire::wprg::MAX_ROW_VARS);
            println!(
                "consolidate {width:?}: payload={} B, words={} (wv={}), rows={} (rv={}), blocks={}",
                payload.len(),
                vk.wprg.num_words,
                vk.wprg.word_vars(),
                vk.row_span(),
                vk.row_vars(),
                vk.n_blocks(),
            );
        }
    }
}
