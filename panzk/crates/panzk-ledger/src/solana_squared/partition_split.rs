// SPDX-License-Identifier: AGPL-3.0-or-later
//! The notes of a split, which say nothing of whose they are (Lean `PanZk.Zkvm.PartitionSplit`).
//!
//! Whoever pays for `sets` sets of a [`super::partition_market`] makes a `DRGPOOL5` note of as many of each leg, for an address each. The ledger sees a
//! [`NoteRecord`](super::shielded_note::NoteRecord) of each: its commitment, and the encapsulation by which its owner finds it. The payer proves that commitment `i` is of a note of leg
//! `i` and of `sets` (Lean `splitCircuit_sound`); the owners and the salts are in the proof's witness alone. That a record tells its owner the truth is not
//! proved: an owner checks the note that it reads against the commitment.
//!
//! The browser wallet's prover (`dreggference/web/wallet-ext/prover-wasm`) includes this file.

use std::sync::OnceLock;

use dreggference_wire::pool5::DrgPool5Note;
use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::turboshake12_commit_trace;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit};
use zeroize::Zeroizing;

use super::partition_key::{SIZES, Splitting, leg_asset};
use super::shielded_note::{Hash, words};
use crate::bushel_host::digest50;

/// Load only the size this split needs, including in the wallet.
fn split_circuit(at: usize) -> &'static LoadedSlabCircuit {
    static CIRCUITS: [OnceLock<LoadedSlabCircuit>; SIZES.len()] = [const { OnceLock::new() }; SIZES.len()];
    // Only the standalone browser prover packs these tables in its build script.
    #[cfg(any(feature = "full", not(target_arch = "wasm32")))]
    const BYTES: [&[u8]; SIZES.len()] = [
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/split_3.slbc"),
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/split_6.slbc"),
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/split_12.slbc"),
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/split_32.slbc"),
        include_bytes!("../../../panzk-zkvm/artifacts/private_defi/split_64.slbc"),
    ];
    #[cfg(all(not(feature = "full"), target_arch = "wasm32"))]
    const BYTES: [&[u8]; SIZES.len()] = [
        include_bytes!(concat!(env!("OUT_DIR"), "/split_3.slbc")),
        include_bytes!(concat!(env!("OUT_DIR"), "/split_6.slbc")),
        include_bytes!(concat!(env!("OUT_DIR"), "/split_12.slbc")),
        include_bytes!(concat!(env!("OUT_DIR"), "/split_32.slbc")),
        include_bytes!(concat!(env!("OUT_DIR"), "/split_64.slbc")),
    ];
    CIRCUITS[at].get_or_init(|| {
        let bytes = BYTES[at];
        #[cfg(all(not(feature = "full"), target_arch = "wasm32"))]
        let bytes = &crate::split_bytes::unpack(bytes);
        LoadedSlabCircuit::from_slbc_bytes(bytes).expect("a split's circuit loads")
    })
}

/// Lean `Split.splitCircuit` of each of [`SIZES`].
pub fn split_circuits() -> [&'static LoadedSlabCircuit; SIZES.len()] {
    std::array::from_fn(split_circuit)
}

fn filler() -> DrgPool5Note {
    DrgPool5Note::standard([0; 32], 0, [0; 32], [0; 24])
}

fn binding(scope: &Hash) -> Hash {
    digest50(b"solana-squared.partition-split-proof/v1", &[scope])[..32].try_into().expect("32 bytes")
}

/// A leg, and as much of it.
pub type Of = (usize, u64);

/// `sets` of each of `legs` legs (Lean `evenly`).
pub fn evenly(legs: usize, sets: u64) -> Vec<Of> {
    (0..legs).map(|i| (i, sets)).collect()
}

/// The least circuit that has room for notes `of` these legs, its places, and its public words (Lean `Split.statement`).
fn statement(scope: &Hash, of: &[Of], cms: &[Hash]) -> Option<(&'static LoadedSlabCircuit, usize, Vec<u64>)> {
    let at = SIZES.iter().position(|n| of.len() <= *n)?;
    if cms.len() != of.len() || of.is_empty() {
        return None;
    }
    let (n, none) = (SIZES[at], filler().commitment());
    let assets = (0..n).flat_map(|i| words(&of.get(i).map_or([0; 32], |x| leg_asset(scope, x.0))));
    let amounts = (0..n).map(|i| of.get(i).map_or(0, |x| x.1));
    let cms = (0..n).flat_map(|i| words(cms.get(i).unwrap_or(&none)));
    Some((split_circuit(at), n, assets.chain(amounts).chain(cms).collect()))
}

/// Check that `cms` are of notes `of` these legs of the market at `scope`, in order (Lean `accepted_notes`, `accepted_split`).
pub fn check(scope: &Hash, of: &[Of], cms: &[Hash], proof: &SlabCircuitProof, profile: BinZkProfile) -> Result<(), String> {
    let (circuit, _, public) = statement(scope, of, cms).ok_or("not a note of every leg")?;
    crate::checked::slab(circuit, &public, &binding(scope), profile, proof).map_err(|e| format!("notes of legs: {e}"))
}

impl Splitting {
    /// Prove that the notes' commitments are of notes of the legs and amounts of [`Self::of`].
    pub fn prove(&self, profile: BinZkProfile, seed: [u8; 32]) -> Result<SlabCircuitProof, String> {
        let good = |(n, (leg, amount)): (&DrgPool5Note, &Of)| n.is_standard() && n.amount == *amount && n.asset_id == leg_asset(&self.scope, *leg);
        if self.notes.len() != self.of.len() || !self.notes.iter().zip(&self.of).all(good) {
            return Err("notes of other legs or amounts".into());
        }
        let cms: Vec<Hash> = self.notes.iter().map(DrgPool5Note::commitment).collect();
        self.proof(&cms, profile, seed)
    }

    /// A proof of whatever the notes are: a receiver takes it when they are those.
    pub(super) fn proof(&self, cms: &[Hash], profile: BinZkProfile, seed: [u8; 32]) -> Result<SlabCircuitProof, String> {
        let (circuit, places, public) = statement(&self.scope, &self.of, cms).ok_or("not a note of every leg")?;
        // The words of the circuit, in the order Lean `splitBody` allocates them.
        let mut w = Zeroizing::new(Vec::with_capacity(public.len() + 4 + places * (4 + 3 + 325)));
        w.extend(&public);
        w.extend([0; 4]);
        let none = filler();
        for n in (0..places).map(|i| self.notes.get(i).unwrap_or(&none)) {
            w.extend(words(&n.owner_root));
            w.extend(n.salt.as_chunks::<8>().0.iter().map(|c| u64::from_le_bytes(*c)));
            w.extend(&turboshake12_commit_trace(&n.preimage(), 0x1f).ok_or("one block")?[..325]);
        }
        let binding = binding(&self.scope);
        let secret: Vec<u64> = self.notes.iter().flat_map(|n| words(&n.owner_root)).collect();
        let mut rng = XofRng::bound(seed, b"solana-squared/partition-split/v1", &[&binding, cms.as_flattened()], &[&secret]);
        prove_slab_circuit(circuit, &public, &w, &binding, profile, Destination::Offchain, &mut rng).map_err(|e| format!("notes of legs: {e:?}"))
    }
}
