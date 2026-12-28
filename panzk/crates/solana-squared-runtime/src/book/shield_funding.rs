// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private two-note funding. Funding checks the raw genesis pair in isolation.
//! BoundFunding requires separate registrations for a Step signer and a
//! place-bound receiver. Neither builder submits or installs a settlement.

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
    step::{
        BatchZk, Keys, claims::{self, ClaimBundle}, fold,
        span::recursive::mosaic::portfolio_kv::BoundSetRegistration,
        closing::{Place as LegPlace, ProvenLeg, Shown as ClosingShown, pool5_shield::{ShieldBook, WrappedShieldBook}},
    },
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
            vk: notes_vk, nonce: _, slot: at } = receive else {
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

        let records: [ShieldedRecordWire; 2] = w.state.records.pool.try_into().map_err(|_| "missing funding records")?;
        let mut heap = shield_heap(&env.inst, receive, shield, after, &records)?;
        // Only the raw pair has the separate Ed25519 payer witness.
        put(&mut heap, 12, vk);
        put(&mut heap, 14, before);
        put_bytes(&mut heap, 30, signature);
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

// Pool5Shield reads two words per cell. The program opens the raw v5
// terms in both cases. The claim itself carries the actual registered key.
fn shield_heap(
    inst: &Root, receive: &Claim, shield: &amm::ShieldedLeg,
    after: &amm::View, records: &[ShieldedRecordWire; 2],
) -> Result<Vec<u64>, String> {
    let Claim::Leg { tx, key: account, commitment: post, before: prior, nonce: notes_nonce, slot, .. } = receive else {
        return Err("missing notes leg".into());
    };
    let amm::Op::Shield { notes, nonce, opening } = &shield.op else { return Err("expected a shield".into()) };
    let [sol, tokens] = &notes[..] else { return Err("expected two notes".into()) };
    let [key, to] = &opening.keys[..] else { return Err("expected the payer and the notes account".into()) };
    if to != account || key == to || !opening.exits.is_empty() || !shield.routed.is_empty()
        || *tx != tx_of(&amm::shield_salt(notes, *nonce), &[], opening.keys.iter().copied())
        || *prior != shield.before.commitment() || *post != after.commitment()
    {
        return Err("another funding opening".into());
    }
    let view = &shield.before;
    let mut heap = vec![0; 2 * 841];
    let next = frontier(&mut heap, 40, view)?;
    if frontier(&mut heap, 166, after)? != next + 2 || next + 2 >= 1 << 24 {
        return Err("outside the depth-12 funding frontier".into());
    }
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
    put(&mut heap, 4, inst);
    put(&mut heap, 6, &[*notes_nonce, *slot, *nonce, shield.key.asset]);
    put(&mut heap, 8, &short(&shield.key.digest()));
    put(&mut heap, 10, key);
    put(&mut heap, 16, post);
    put(&mut heap, 18, &[next, anchors.len() as u64, view.nullifiers.depth() as u64, view.nullifiers.next()]);
    put(&mut heap, 20, &digest50_to_words(view.nullifiers.root()));
    put(&mut heap, 24, &view.reserve);
    let pending = view.pending.iter().map(|(cm, c)| pending_leaf(cm, &c.to_bytes())).collect::<Vec<_>>();
    if let Some(root) = pending_root(&pending) {
        put(&mut heap, 25, &[1]);
        put(&mut heap, 26, &digest50_to_words(&root));
    }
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
    Ok(heap)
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

/// One tick and a transfer from an existing Step account to an existing
/// Bound account. The payer signature is part of the Step tape. Only the
/// receiver needs a closing proof. Keep the transparent witness local.
pub struct BoundFunding {
    pub batch: Batch,
    pub after: Shielded,
    pub records: [ShieldedRecordWire; 2],
    heap: Vec<u64>,
    #[cfg(test)]
    transaction: Transaction,
}

enum Receiver<'a> {
    Direct(&'a ShieldBook),
    Wrapped(&'a WrappedShieldBook),
    Set(&'a ShieldBook, &'a BoundSetRegistration<'a>),
}

impl BoundFunding {
    /// The caller must reserve this payer nonce for this transaction only.
    /// No raw key can opt in implicitly. Both account records come from pre.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare(
        book: &ShieldBook, inst: Root, pre: &Ledger, payer: Root, signer: &Keys,
        account: Root, before: &Shielded, pays: [u64; 2], address_hex: &str, seed: [u8; 32],
    ) -> Result<Self, String> {
        Self::build(Receiver::Direct(book), inst, pre, payer, signer, account, before, pays, address_hex, seed)
    }

    /// Require the distinct outer key from genesis. Its terms commit to
    /// the exact entry-0 child descriptor and the raw v5 key.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_wrapped(
        book: &WrappedShieldBook, inst: Root, pre: &Ledger, payer: Root, signer: &Keys,
        account: Root, before: &Shielded, pays: [u64; 2], address_hex: &str, seed: [u8; 32],
    ) -> Result<Self, String> {
        Self::build(Receiver::Wrapped(book), inst, pre, payer, signer, account, before, pays, address_hex, seed)
    }

    /// Credit a pre-registered program set that names this exact Shield
    /// child first. The set's other programs are installed by the receiver.
    #[allow(clippy::too_many_arguments)]
    pub fn prepare_set(
        book: &ShieldBook, set: &BoundSetRegistration<'_>, inst: Root, pre: &Ledger, payer: Root,
        signer: &Keys, account: Root, before: &Shielded, pays: [u64; 2], address_hex: &str, seed: [u8; 32],
    ) -> Result<Self, String> {
        Self::build(Receiver::Set(book, set), inst, pre, payer, signer, account, before, pays, address_hex, seed)
    }

    pub fn prove_set(&self, book: &ShieldBook, set: &BoundSetRegistration<'_>, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        book.prove_set(set, &self.after.key, *self.batch.instance(), self.claim()?, self.heap.clone(), entropy).map_err(why)
    }

    #[allow(clippy::too_many_arguments)]
    fn build(
        book: Receiver<'_>, inst: Root, pre: &Ledger, payer: Root, signer: &Keys,
        account: Root, before: &Shielded, pays: [u64; 2], address_hex: &str, seed: [u8; 32],
    ) -> Result<Self, String> {
        let (pay, receive) = (vk_account(pre, &payer)?, vk_account(pre, &account)?);
        let k = &before.key;
        let bound = match book {
            Receiver::Direct(b) => b.key(k),
            Receiver::Wrapped(b) => b.key(k),
            Receiver::Set(b, set) => b.set_key(k, set),
        }.map_err(why)?.bound_vk();
        if payer == account || pay.vk != wide(&signer.vk()) || receive.vk != wide(&bound)
            || receive.commitment != wide(&before.commitment()) || before.scope() != amm::scope(&inst, &account)
        {
            return Err("another Step payer or Bound receiver".into());
        }
        let [cash, tokens] = pays;
        let (a, b) = (signed(cash)?, signed(tokens)?);
        if k.asset == NATIVE || a == 0 || b == 0 || net(&pay.port, NATIVE) < i128::from(a)
            || net(&pay.port, k.asset) < i128::from(b)
        {
            return Err("expected a funded two-asset payment".into());
        }
        has_room_for(receive, k.asset)?;
        let com = narrow(&pay.commitment).ok_or("a payer commitment")?;
        let slot = pre.slot.checked_add(1).ok_or("no next slot")?;
        let mut batch = Batch::new(inst, pre);
        batch.tick();

        let (made, records, salt, tx) = Self::payment(before, payer, account, pay.nonce, slot, pays, address_hex, seed)?;
        if made.moved != [a, b] {
            return Err("different Shield amounts".into());
        }
        let credit = leg(account, made.after.commitment(), a, (k.asset, b), Auth::Claimed);
        let claim = Claim::Leg {
            tx, key: account, commitment: credit.commitment, moves: credit.moves,
            before: before.commitment(), vk: bound, nonce: receive.nonce, slot,
        };
        let heap = shield_heap(&inst, &claim, &made.leg, made.after.view(), &records)?;
        match book {
            Receiver::Direct(b) => b.execute(k, inst, &claim, heap.clone()),
            Receiver::Wrapped(b) => b.execute(k, inst, &claim, heap.clone()),
            Receiver::Set(b, set) => b.execute_set(set, k, inst, &claim, heap.clone()),
        }.map_err(why)?;

        let moves = Moves { lamports: -a, asset: k.asset, amount: -b };
        let message = batch.leg_digest(&tx, &payer, &com, &moves).ok_or("missing Step payer")?;
        let signature = signer.sign(pay.nonce, &message).ok_or("cannot sign at the payer nonce")?;
        let debit = StepLeg { key: payer, commitment: com, moves, auth: Auth::Signed(signature) };
        let transaction = Transaction { salt, legs: vec![debit, credit], ..Transaction::default() };
        batch.transaction(&transaction).map_err(why)?;
        if batch.claims() != [claim] {
            return Err("expected only the exact Bound receiver claim".into());
        }
        let room = fold::room("open").ok_or("missing open room")?.counts().map_err(why)?;
        if !batch.tile_counts().map_err(why)?.fits(&room) {
            return Err("signed funding exceeds the open Step room".into());
        }
        Ok(Self {
            batch, after: made.after, records, heap,
            #[cfg(test)]
            transaction,
        })
    }

    /// Build the two addressed notes before signing. A recorder can
    /// prepare the next program's input from the resulting frontier.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn payment(
        before: &Shielded, payer: Root, account: Root, nonce: u64, slot: u64,
        pays: [u64; 2], address_hex: &str, seed: [u8; 32],
    ) -> Result<(amm::Made, [ShieldedRecordWire; 2], Root, Root), String> {
        // Same derivation and record format as Work::faucet_pays.
        let to = Payee(decode_hex_exact("a payment address", address_hex)?);
        let mut notes = Vec::new();
        let mut records = Vec::new();
        for (i, (asset, n)) in [NATIVE, before.key.asset].into_iter().zip(pays).enumerate() {
            let m = digest50_framed(b"solana-squared.faucet-note/v1", &[&seed, &[i as u8]]);
            let (note, r) = amm::pay_to(&to, asset, n, m[..32].try_into().expect("32 bytes"))?;
            records.push(ShieldedRecordWire {
                commitment_hex: hex::encode(r.cm),
                leaf_index: u64::from(before.notes()) + i as u64,
                ciphertext_hex: hex::encode(&r.kem[..]),
                body_hex: hex::encode(r.body),
                sealed_hex: None,
            });
            notes.push(note);
        }
        let records = records.try_into().map_err(|_| "expected two payment records")?;
        let salt = amm::shield_salt(&notes, nonce);
        let keys = vec![payer, account];
        let tx = tx_of(&salt, &[], keys.iter().copied());
        let made = before.shield(notes, nonce, Opening { exits: vec![], keys }, slot)?;
        Ok((made, records, salt, tx))
    }

    fn claim(&self) -> Result<&Claim, String> {
        let [c] = self.batch.claims() else { return Err("expected only the receiver claim".into()) };
        Ok(c)
    }

    /// The registered LastWire child for the one outstanding Step claim.
    pub fn prove(&self, book: &ShieldBook, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        book.prove(&self.after.key, *self.batch.instance(), self.claim()?, self.heap.clone(), entropy).map_err(why)
    }

    /// Check the child against this transfer before presenting it in order.
    pub fn shown<'a>(&'a self, book: &ShieldBook, leg: &'a ProvenLeg) -> Result<ClosingShown<'a>, String> {
        let claim = self.claim()?;
        book.verify(&self.after.key, *self.batch.instance(), claim, leg).map_err(why)?;
        Ok(ClosingShown::Bound(claim, leg))
    }

    /// The wrapper over the pinned Shield child for the one outstanding Step claim.
    pub fn prove_wrapped(&self, book: &WrappedShieldBook, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        book.prove(&self.after.key, *self.batch.instance(), self.claim()?, self.heap.clone(), entropy).map_err(why)
    }

    /// Check the child against this transfer before presenting it in order.
    pub fn shown_wrapped<'a>(&'a self, book: &WrappedShieldBook, leg: &'a ProvenLeg) -> Result<ClosingShown<'a>, String> {
        let claim = self.claim()?;
        book.verify(&self.after.key, *self.batch.instance(), claim, leg).map_err(why)?;
        Ok(ClosingShown::Bound(claim, leg))
    }
}

#[cfg(test)]
#[path = "shield_bound_tests.rs"]
mod bound_tests;
