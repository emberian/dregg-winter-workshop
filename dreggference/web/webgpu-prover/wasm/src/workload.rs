// SPDX-License-Identifier: AGPL-3.0-or-later
//! The measured statements: a swap intent of the shielded pool, and a table of words.

use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
use dsig_binfield::pcs::{commit, lane_evals, open, verify};
use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinCommitment, BinExt, BinPcsParams, BinProverState, BinTarget, BinTranscript, BinZkProfile, Destination, GF2_64};
use dsig_field::rng::XofRng;
use solana2_prover::shielded_note::{Job, Offer, Owned, Spending, intent_notes, note_asset, owner_of, swap_binding, wide_circuit};
use solana2_prover::shielded_spend::{Spend, l1_spend_key, spend_circuit};

pub const PROFILES: [BinZkProfile; 2] = [BinZkProfile::Everyday80, BinZkProfile::Standard128];
const SCOPE: [u8; 32] = [7; 32];

/// The owner of a note of 5 SOL among 21 others offers 2 of them for at least 300 of another asset.
pub fn intent() -> Spending {
    let (key, guard) = ([11; 32], [12; 32]);
    let owner = owner_of(&key, &guard);
    let owned = Owned { note: DrgPool5Note::standard(note_asset(0), 5_000_000_000, owner, [13; 24]), key, guard };
    let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).expect("the pool's depth");
    let mut at = 0;
    for i in 0..22u8 {
        let cm = if i == 9 { owned.note.commitment() } else { DrgPool5Note::standard(note_asset(0), i.into(), [i; 32], [i; 24]).commitment() };
        let (leaf, _) = tree.insert(cm).expect("room for a leaf");
        if i == 9 {
            at = leaf;
        }
    }
    let offer = Offer { sell: false, amount: 2_000_000_000, least: 300, owner, salt_in: [14; 24], salt_out: [15; 24] };
    let made = intent_notes(42, &owned, &offer, (owner, [16; 24])).expect("the note covers the offer");
    let binding = swap_binding(&SCOPE, &[17; 50], 1_000);
    Spending::new(SCOPE, binding, &owned, at, &tree, made, 0).expect("the note is in the tree")
}

/// The spend of [`intent`] as the wallet hands it to `prover.wasm`: for whoever checks it here, or with `l1` for the program on Solana that does.
pub fn job(profile: BinZkProfile, l1: bool) -> Vec<u8> {
    let circuit = if l1 { wide_circuit(&l1_spend_key().1) } else { *spend_circuit().digest50() };
    let j = Job { profile, seed: [7; 32], circuit, spending: intent() };
    j.to_bytes().expect("a profile of the wallet's").to_vec()
}

pub fn prove(s: &Spending, profile: BinZkProfile, seed: [u8; 32]) -> Result<Vec<u8>, String> {
    s.prove(profile, seed).map(|p| p.to_bytes())
}

/// Check a proof as a receiver of `s`'s statement does.
pub fn check(s: &Spending, profile: BinZkProfile, proof: &[u8]) -> Result<(), String> {
    Spend::from_bytes(proof).ok_or("not a spend")?.check(&s.scope, s.out, &s.binding, profile)
}

/// A table of words with the parameters an off-chain proof commits to one of its size with.
pub struct Table {
    params: BinPcsParams,
    words: Vec<u64>,
    state: Option<(BinCommitment, BinProverState)>,
}

impl Table {
    pub fn new(word_vars: usize) -> Self {
        let params = BinPcsParams::for_destination(word_vars + 6, BinTarget::Everyday80, Destination::Offchain).expect("parameters of this size");
        let mut words = vec![0; 1 << word_vars];
        XofRng::from_seed([21; 32]).fill_words(&mut words);
        Self { params, words, state: None }
    }

    pub fn commit(&mut self) -> Vec<u8> {
        self.state = None;
        let state = commit(&self.params, &self.words);
        let root = state.0.root.to_vec();
        self.state = Some(state);
        root
    }

    pub fn open(&self) -> Result<Vec<u8>, String> {
        let (commitment, state) = self.state.as_ref().ok_or("no commitment")?;
        let mut rng = XofRng::from_seed([22; 32]);
        let z: Vec<BinExt> = (0..self.params.bit_vars).map(|_| BinExt(std::array::from_fn(|_| GF2_64(rng.next_u64())))).collect();
        // A value the point does not have makes a proof its verifier refuses, so the lanes give it.
        let lanes = lane_evals(self.words.len(), |i| self.words[i], &z[6..]);
        let value = lanes.iter().zip(eq_table(&z[..6])).fold(BinExt::ZERO, |acc, (&l, e)| acc ^ l * e);
        let claims = [(z, value)];
        let transcript = || BinTranscript::new(b"dregg/webgpu-prover/table");
        let proof = open(&self.params, state, &claims, &mut transcript()).map_err(|e| format!("{e:?}"))?;
        verify(&self.params, commitment, &claims, &proof, &mut transcript()).map_err(|e| format!("{e:?}"))?;
        Ok(proof.to_bytes())
    }
}
