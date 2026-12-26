// SPDX-License-Identifier: AGPL-3.0-or-later
//! A directory account with no token port. A seal can move the clock
//! and advances the batch number. It must leave the records, gaps,
//! wheel, committee, histories and deadline policy alone. This lane
//! applies to the drained state, after authorization and queue processing.

use super::mosaic::{Transition, Venue};
use dsig_field::rng::XofRng;
use super::{Auth, Batch, Moves, Root, Shown, StepLeg, Transaction, ZERO, wide};
use crate::solana_squared::Account;
use crate::solana_squared::oblivious_directory_account::{Action, Directory, Judge};
use crate::solana_squared::step::short;

impl Transition {
    /// Discharge a seal at the ledger slot. The native action and the
    /// independently compiled circuit must agree on both commitments.
    /// Registration and update certificates are separate operations.
    pub fn directory_seal(before: &Directory, after: &Directory) -> Result<Self, String> {
        if before.queue().next().is_some() {
            return Err("drain the forced queue before sealing the directory".into());
        }
        let mut words = [0u64; 55];
        words[..4].copy_from_slice(&[before.slot(), after.slot(), before.batch_seq(), after.batch_seq()]);
        let mut opening = before.preimage();
        // DRGDIR/STATE/v3 || five digests || epoch || batchSeq ||
        // two history digests || currentSlot || forceWindow.
        const SEQUENCE: usize = 15 + 5 * 50 + 8;
        const SLOT: usize = SEQUENCE + 8 + 2 * 50;
        opening[SEQUENCE..SEQUENCE + 8].fill(0);
        opening[SLOT..SLOT + 8].fill(0);
        for (word, bytes) in words[4..54].iter_mut().zip(opening.chunks(8)) {
            let mut le = [0; 8];
            le[..bytes.len()].copy_from_slice(bytes);
            *word = u64::from_le_bytes(le);
        }
        words[54] = 1;
        let t = Venue::DirectorySeal.registration().prepare(&words, 0, [ZERO; 3])?;
        if t.before() != short(&before.commitment()) || t.after() != short(&after.commitment()) {
            return Err("directory seal does not open the two account states".into());
        }
        Ok(t)
    }
}

/// Apply the native seal to a private copy, then prepare the matching
/// proof. Failure leaves the original directory untouched.
pub fn seal(before: &Directory, judge: &impl Judge, slot: u64) -> Result<(Directory, Transition), String> {
    let mut after = before.clone();
    after.step(judge, &Action::SealBatch(slot)).map_err(|e| e.to_string())?;
    let transition = Transition::directory_seal(before, &after)?;
    Ok((after, transition))
}

/// The verifier key is the canonical 32-byte Mosaic registration. This
/// account holds the projected directory commitment alone.
pub fn account(state: &Directory) -> Account {
    super::super::account(&Venue::DirectorySeal.registration().step_key(), &short(&state.commitment()))
}

/// Seal a drained directory in a Mosaic batch. Return the evidence to
/// append in claim order, leaving both inputs unchanged on error.
pub fn seal_in(batch: &mut Batch, key: Root, state: &mut Directory, judge: &impl Judge, rng: &mut XofRng)
    -> Result<Shown, String> {
    let held = batch.ledger().get(&key).and_then(Account::as_vk).ok_or("missing directory account")?;
    let (next, t) = seal(state, judge, batch.ledger().slot)?;
    if held.vk != wide(&t.vk()) || held.commitment != wide(&t.before()) {
        return Err("wrong directory account opening or registered program".into());
    }
    let salt = [u64::from_le_bytes(*b"ssq-seal"), held.nonce, state.batch_seq(), batch.ledger().slot];
    let mut draft = batch.clone();
    draft.transaction(&Transaction { salt, legs: vec![StepLeg {
        key, commitment: t.after(), moves: Moves::default(), auth: Auth::Claimed,
    }], ..Transaction::default() }).map_err(|e| format!("directory transaction: {e:?}"))?;
    let claim = draft.claims().get(batch.claims().len()).ok_or("directory leg not claimed")?;
    let proof = t.prove(draft.instance(), claim, rng)?;
    t.verify(draft.instance(), claim, &proof)?;
    *batch = draft;
    *state = next;
    Ok(t.show(proof))
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::{Closed, Ledger, Opening};
    use crate::solana_squared::oblivious_directory_account::{Forced, Mode, Registration, FORCE_WINDOW};


    struct Registrar;
    impl Judge for Registrar {
        fn home(&self) -> [u8; 50] { [42; 50] }
        fn certified_key(&self, _: &[u8; 50], _: &[u8; 50], proof: &[u8]) -> Option<(Mode, [u8; 50])> {
            (proof == b"registered").then_some((Mode::ScopedPublic, [9; 50]))
        }
    }

    #[test]
    fn unaligned_counter_wrap_opens_both_hashes() {
        use dsig_field::keccak::turboshake256;
        use crate::solana_squared::oblivious_directory_account::PREIMAGE;
        let mut msg: [u8; PREIMAGE] = std::array::from_fn(|i| (i % 251) as u8);
        msg[..15].copy_from_slice(b"DRGDIR/STATE/v3");
        msg[165..215].fill(0);
        msg[273..281].fill(0);
        msg[381..389].fill(0);
        let mut inputs = [0; 55];
        inputs[..4].copy_from_slice(&[7, 8, u64::MAX, 0]);
        inputs[54] = 1;
        for (i, &b) in msg.iter().enumerate() {
            inputs[4 + i / 8] |= u64::from(b) << (8 * (i % 8));
        }
        let digest = |seq: u64, slot: u64| {
            let mut bytes = msg;
            bytes[273..281].copy_from_slice(&seq.to_le_bytes());
            bytes[381..389].copy_from_slice(&slot.to_le_bytes());
            let mut hash = [0; 50];
            turboshake256(&bytes, 0x1f, &mut hash);
            short(&hash)
        };
        let registration = Venue::DirectorySeal.registration();
        let t = registration.prepare(&inputs, 0, [ZERO; 3]).unwrap();
        assert_eq!((t.before(), t.after()), (digest(u64::MAX, 7), digest(0, 8)));
        inputs[1] = 6;
        assert!(registration.prepare(&inputs, 0, [ZERO; 3]).is_err());
        inputs[1] = 8;
        inputs[4 + 20] |= 1 << 40;
        assert!(registration.prepare(&inputs, 0, [ZERO; 3]).is_err());
    }

    #[test]
    fn directory_seals_bind_the_drained_state_and_the_ledger_slot() {
        let mut d = Directory::genesis([11; 50], FORCE_WINDOW);
        d.epoch = 27;
        let item = Registration { name_key: [9; 50], mode: Mode::ScopedPublic, owner_pin: [17; 32],
            ciphertext_digest: [1; 32], blob_digest: [2; 32], lease_expiry: 0, fee_nullifier: [12; 32] };
        let payload = b"registered".to_vec();
        let forced = Forced { enqueued_slot: 0, of: item, payload_digest: Forced::digest(&payload) };
        d.step(&Registrar, &Action::EnqueueForced(forced)).unwrap();
        assert!(seal(&d, &Registrar, 1).is_err());
        d.step(&Registrar, &Action::DrainForced(payload)).unwrap();
        assert_eq!(d.len(), 1);
        let (after, transition) = seal(&d, &Registrar, 1).unwrap();
        assert_eq!(transition.moves(), Moves::default());
        assert_eq!(after.batch_seq(), 1);
        assert!(Transition::directory_seal(&d, &d).is_err());
        let mut other = after.clone();
        other.epoch += 1;
        assert!(Transition::directory_seal(&d, &other).is_err());
        let (_, wrong_slot) = seal(&d, &Registrar, 2).unwrap();

        let opening = Opening { id: [15; 50], chain: [19; 50] };
        let key: Root = [117, 5, 3, 1];
        let genesis = Ledger::genesis(vec![(key, account(&d))], &[]).unwrap();
        let mut batch = Batch::new(opening.instance(), &genesis);
        batch.tick();
        let mut rng = XofRng::from_seed([7; 32]);
        let root = batch.ledger().root();
        assert!(seal_in(&mut batch, key, &mut other, &Registrar, &mut rng).is_err());
        assert_eq!(batch.ledger().root(), root);
        assert!(batch.claims().is_empty());
        let shown = seal_in(&mut batch, key, &mut d, &Registrar, &mut rng).unwrap();
        assert_eq!(d, after);
        assert!(wrong_slot.prove(batch.instance(), &batch.claims()[0], &mut rng).is_err());
        assert!(Closed::of(batch.clone(), opening, &[]).is_err());
        let mut closed = Closed::of(batch, opening, &[shown]).unwrap();
        assert_eq!(closed.run().unwrap().statement.outs[1..5], ZERO);
        // Modify a message word *after* the host has checked the proof.
        closed.tape[44 + 7] ^= 1;
        assert!(closed.run().is_err());
    }
}
