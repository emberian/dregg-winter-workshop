// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private funding proof for the two raw genesis keys. This is an isolated
//! step and its receiver. Neither proof is a V3 settlement or a replacement
//! for the installed custody book. There is no submission or state-install API.

use crate::book::*;
use crate::wire::{decode_claim_proof, encode_claim_proof};
use dsig_binfield::Destination;
use dsig_field::keccak::digest50_to_words;
use panzk_zkvm::sem_vm::{
    HashSpongeKind, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmProgram,
    SemVmZkProof, StateAbi, StateRootMode,
};
use panzk_zkvm::solana_squared::{
    shielded_note::{pending_leaf, pending_root},
    step::{BatchZk, claims::{self, ClaimBundle}, closing::Place as LegPlace},
};

/// The receiver constructs this independently from the last state and the
/// signed item. The note bodies, openings and signature stay local.
pub struct Funding {
    batch: Batch,
    bundle: ClaimBundle,
    heap: Vec<u64>,
    records: [ShieldedRecordWire; 2],
    before: Root,
    after: Root,
    vk: Root,
    outs: [u64; 17],
    #[cfg(test)]
    next: (Arc<Shielded>, DraftHistory),
}

/// A step proof and the corresponding positive two-note transition. There
/// is no sender-provided program, note body or authorization in this pair.
pub struct FundingProof {
    pub step: BatchZk,
    pub shield: SemVmZkProof,
}

impl Funding {
    /// One tick and exactly this transfer, without deposits or exits. Use
    /// the same transaction builder as /faucet on a disposable draft.
    pub fn prepare(env: &mut Env, pre: &DeskState, item: &PublicItem) -> Result<Self, String> {
        let MempoolAction::ShieldedFaucet { payment_address_hex } = &item.action else {
            return Err("expected a private faucet payment".into());
        };
        if !env.custody_room || !env.proved || !env.claimless || env.inst != env.of.instance() {
            return Err("expected the custody instance".into());
        }
        if env.draws(&pre.ledger) != 0 {
            return Err("a fee draw would add another action".into());
        }
        let mut draft = Draft::new(env, pre, &[])?;
        draft.may_take(env, &item.action)?;
        let beside = Beside {
            seed: item.seed_hex.as_deref().map(|s| decode_hex_exact("a seed", s)).transpose()?,
            paid: item.paid_hex.as_deref().map(|s| decode_hex_exact("a signature", s)).transpose()?,
            ..Beside::default()
        };
        draft.w.faucet(env, payment_address_hex, beside)?;
        let mut w = draft.w;
        // This is only the step budget. A settlement still requires an
        // installed closing program and a fitting complete custody run.
        let room = env.room.as_ref().ok_or("missing custody step room")?;
        if !w.batch.tile_counts().map_err(why)?.fits(room) {
            return Err("funding exceeds the custody step room".into());
        }
        let proofs = w.proofs.iter().map(|p| {
            let bytes = encode_claim_proof(p.as_ref().ok_or("missing faucet proof")?)?;
            decode_claim_proof(&bytes).ok_or_else(|| "unreadable faucet proof".to_owned())
        }).collect::<Result<Vec<_>, _>>()?;
        let bundle = ClaimBundle { proofs, pq: None };
        let pool = env.pool.as_ref().ok_or("missing pool")?;
        let new_notes = w.state.notes.as_ref().ok_or("missing notes")?;
        let after = new_notes.view();
        let [pay, receive] = w.batch.claims() else { return Err("expected two funding claims".into()) };
        let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = pay else {
            return Err("missing payer leg".into());
        };
        let Claim::Leg { tx: other, key: account, commitment: post, moves: gain, before: prior,
            vk: notes_vk, nonce: notes_nonce, slot: at } = receive else {
            return Err("missing notes leg".into());
        };
        let [Proof::Signed { desc: VkDesc::Signer(pk), signature }, Proof::Shielded(shield)] = &bundle.proofs[..] else {
            return Err("expected a signer and a shield".into());
        };
        let amm::Op::Shield { notes, nonce: paid, opening } = &shield.op else {
            return Err("expected a shield".into());
        };
        let [sol, tokens] = &notes[..] else { return Err("expected two notes".into()) };
        let asset = pool.shielded.asset;
        let [a, b] = pool.pays;
        let (d0, d1) = (signed(a)?, signed(b)?);
        let want = Moves { lamports: d0, asset, amount: d1 };
        let debit = Moves { lamports: -d0, asset, amount: -d1 };
        if asset == NATIVE || a == 0 || b == 0 || pool.shielded.is_masp() || pool.shielded.on_l1()
            || *pk != pool.faucet || *key != key_of(pk) || *vk != vk_of(&VkDesc::Signer(*pk))
            || commitment != before || *moves != debit || *gain != want
            || *account != pool.notes || *key == *account || shield.key != pool.shielded
            || *notes_vk != vk_of(&VkDesc::Shielded(pool.shielded))
            || *post != after.commitment() || tx != other || nonce != paid || slot != at
            || !shield.routed.is_empty() || !opening.exits.is_empty() || opening.keys != [*key, *account]
            || sol.asset_id != amm::note_asset(NATIVE) || tokens.asset_id != amm::note_asset(asset)
            || [sol.amount, tokens.amount] != pool.pays || !sol.is_standard() || !tokens.is_standard()
        {
            return Err("funding does not match the two registered accounts".into());
        }
        // Includes the exact signed leg digest and the transaction opening
        // over the ordered commitments, and replays Shield on the old View.
        claims::discharge(&env.world, &env.of, w.batch.claims(), &bundle)?;
        checked::none_waits()?;
        let mut outs = [0; 17];
        outs[..3].copy_from_slice(&[3, a, b]);
        outs[3..].copy_from_slice(&LegPlace::of(&env.inst, receive).ok_or("not a leg")?.outs());

        // Pool5Shield reads two words per cell. The payer and the receiver
        // share this heap, including the two distinct account nonces.
        let view = &shield.before;
        let mut heap = vec![0; 2 * 841];
        let next = frontier(&mut heap, 40, view)?;
        if frontier(&mut heap, 166, after)? != next + 2 || next + 2 >= 1 << 24 {
            return Err("outside the depth-12 funding frontier".into());
        }
        let records: [ShieldedRecordWire; 2] = w.state.records.pool.try_into().map_err(|_| "missing funding records")?;
        for (i, (record, note)) in records.iter().zip(notes).enumerate() {
            if record.leaf_index != next + i as u64 || record.commitment_hex != hex::encode(note.commitment())
                || record.sealed_hex.is_some()
            {
                return Err("another funding record".into());
            }
        }
        let anchors = &view.anchors;
        if anchors.len() > amm::ANCHORS { return Err("too many anchors".into()); }
        for (i, cm) in anchors.iter().chain(std::iter::once(&after.notes.root())).enumerate() {
            put(&mut heap, 292 + 2 * i, &amm::words(cm));
        }
        put(&mut heap, 0, tx);
        put(&mut heap, 2, account);
        put(&mut heap, 4, &env.inst);
        put(&mut heap, 6, &[*notes_nonce, *slot, *nonce, asset]);
        put(&mut heap, 8, notes_vk);
        put(&mut heap, 10, key);
        put(&mut heap, 12, vk);
        put(&mut heap, 14, before);
        put(&mut heap, 16, post);
        put(&mut heap, 18, &[next, anchors.len() as u64, view.nullifiers.depth() as u64, view.nullifiers.next()]);
        put(&mut heap, 20, &digest50_to_words(view.nullifiers.root()));
        put(&mut heap, 24, &view.reserve);
        let pending = view.pending.iter().map(|(cm, c)| pending_leaf(cm, &c.to_bytes())).collect::<Vec<_>>();
        if let Some(root) = pending_root(&pending) {
            put(&mut heap, 25, &[1]);
            put(&mut heap, 26, &digest50_to_words(&root));
        }
        put_bytes(&mut heap, 30, signature);
        put(&mut heap, 34, prior);
        put_bytes(&mut heap, 806, &sol.body_bytes());
        put_bytes(&mut heap, 814, &tokens.body_bytes());
        let k = &shield.key;
        let way = k.out.ok_or("missing registered way out")?;
        for (at, d) in [(822, &amm::CIRCUITS[0]), (826, &amm::CIRCUITS[1]), (830, &k.pool)] {
            put(&mut heap, at, &digest50_to_words(d));
        }
        put(&mut heap, 834, &k.slack);
        put(&mut heap, 835, &[k.floor, k.epoch_slots]);
        put_bytes(&mut heap, 836, &way.verifier);
        put_bytes(&mut heap, 838, &way.key);
        put(&mut heap, 840, &[way.tier.into(), 1]);
        Ok(Self {
            heap, records, before: *prior, after: *post, vk: *notes_vk, outs, batch: w.batch, bundle,
            #[cfg(test)]
            next: (new_notes.clone(), w.history),
        })
    }

    /// The two encrypted records in append order. They are regenerated by
    /// both participants and are not an extra input to the proof verifier.
    pub fn records(&self) -> &[ShieldedRecordWire; 2] {
        &self.records
    }

    fn execute(&self, book: &SemVmProgram) -> Result<SemExecution, String> {
        // Catch a locally misconfigured book. The name and ABI do not
        // authenticate code. The peer never selects this program.
        if book.name() != "pool5_shield_leg" || book.hash_kind() != HashSpongeKind::TurboShake12
            || book.root_mode() != StateRootMode::ArenaHashPtr
            || book.state_abi() != Some(StateAbi { nargs: 4, nouts: 17 })
        {
            return Err("wrong shield program interface".into());
        }
        // Same limit as panzk_orders::solana_squared::step::FUEL.
        const FUEL: u64 = 1 << 32;
        let run = book.execute_with_args(0, 0, 0, &self.vk, FUEL, self.before, self.heap.clone()).map_err(why)?;
        let s = &run.statement;
        if s.outcome != SemOutcome::Ok || s.settled_root != self.after || s.outs != self.outs {
            return Err("the shield program did not establish this credit".into());
        }
        Ok(run)
    }

    /// The caller supplies its local Pool5Shield book. No shape or key is
    /// registered by this operation.
    pub fn prove(&self, env: &Env, book: &SemVmProgram, entropy: [u8; 32]) -> Result<FundingProof, String> {
        let run = self.execute(book)?;
        let seed = blake3::derive_key("solana-squared.faucet-shield/v1", &entropy);
        let policy = SemHidingPolicy::new(env.profile(), Destination::Offchain);
        let shield = book.prove(&run, &SemProveOptions::new(policy, seed)).map_err(why)?;
        Ok(FundingProof { step: self.prove_step(env, entropy)?, shield })
    }

    /// Reproduce the complete credit statement with the receiver's own
    /// program, then verify the batch, its two claims and that statement.
    pub fn verify(&self, env: &Env, pre: &DeskState, book: &SemVmProgram, proof: &FundingProof) -> Result<(), String> {
        let run = self.execute(book)?;
        self.verify_step(env, pre, &proof.step)?;
        let policy = SemHidingPolicy::new(env.profile(), Destination::Offchain);
        book.verify(&run.statement, &proof.shield, &policy).map_err(why)?;
        checked::none_waits()
    }

    /// The standalone emitter supplies this book to tests only.
    #[cfg(test)]
    pub(crate) fn test_book() -> Result<SemVmProgram, String> {
        let path = crate::core::sem_vm_dir()?.join("pool5_shield_leg.semstate");
        SemVmProgram::from_lean_state_book_bytes(&std::fs::read(path).map_err(why)?).map_err(why)
    }

    /// Advance an isolated test ledger for the next payment or order. The
    /// signed batch history and custody trail stay at the last real header.
    #[cfg(test)]
    pub(crate) fn verified_after(
        &self, env: &Env, pre: &DeskState, book: &SemVmProgram, proof: &FundingProof,
    ) -> Result<DeskState, String> {
        self.verify(env, pre, book, proof)?;
        let notes = pre.notes.as_ref().ok_or("missing prior notes")?;
        if notes.commitment() != self.before || pre.leaves.len() as u64 != self.records[0].leaf_index {
            return Err("different note history".into());
        }
        let mut state = pre.clone();
        state.ledger = self.batch.ledger().clone();
        state.notes = Some(self.next.0.clone());
        state.records = BatchNotes { pool: self.records.to_vec(), ..BatchNotes::default() };
        self.next.1.clone().finish(&mut state);
        state.seq = pre.seq.checked_add(1).ok_or("no next sequence")?;
        let slot = pre.tip.slot.checked_add(1).ok_or("no next slot")?;
        state.tip = pre.place(env, slot).ok_or("no next place")?.tip;
        Ok(state)
    }

    fn prove_step(&self, env: &Env, entropy: [u8; 32]) -> Result<BatchZk, String> {
        self.batch.clone().prove(env.profile(), entropy).map(|(proof, _)| proof).map_err(why)
    }

    /// Check both claims in the step proof against our own assembly, then
    /// hand the proof and the locally reconstructed evidence to StepChain.
    fn verify_step(&self, env: &Env, pre: &DeskState, step: &BatchZk) -> Result<(), String> {
        if step.acts != 2 || step.claims != self.batch.claims() || self.batch.instance() != &env.inst {
            return Err("another funding transaction".into());
        }
        env.of.verify(&env.world, &wide(&pre.ledger.root()), &wide(&self.batch.ledger().root()),
            &[], &[], step, &self.bundle)?;
        checked::none_waits()
    }
}

fn put(heap: &mut [u64], cell: usize, words: &[u64]) {
    heap[2 * cell..2 * cell + words.len()].copy_from_slice(words);
}

fn put_bytes(heap: &mut [u64], cell: usize, bytes: &[u8]) {
    for (i, word) in bytes.chunks_exact(8).enumerate() {
        heap[2 * cell + i] = u64::from_le_bytes(word.try_into().unwrap());
    }
}

fn frontier(heap: &mut [u64], cell: usize, view: &amm::View) -> Result<u64, String> {
    // View's canonical D12 prefix contains next and one hash per occupied
    // sibling, in increasing level order.
    let bytes = view.to_bytes();
    let next = u32::from_le_bytes(bytes[..4].try_into().unwrap());
    if next >= 1 << 24 { return Err("not a depth-12 frontier".into()); }
    let count: usize = (0..12).map(|i| ((next >> (2*i)) & 3) as usize).sum();
    put_bytes(heap, cell, &bytes[4..4 + 32 * count]);
    Ok(next.into())
}

#[cfg(test)]
#[path = "shield_funding_tests.rs"]
mod tests;
