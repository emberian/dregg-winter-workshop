// SPDX-License-Identifier: AGPL-3.0-or-later
//! A directory account with no token port. A seal can move the clock
//! and advances the batch number. It must leave the records, gaps,
//! wheel, committee, histories and deadline policy alone. This lane
//! applies to the drained state. The second lane checks edit policy,
//! both state hashes and which roots may change. The verifier replays
//! table reads, writes and authorizations and opens the resulting digest
//! via [`super::ClosedZk::verify_directory`]. No directory signing key exists.

use super::mosaic::{Transition, Venue};
use dsig_field::rng::XofRng;
use super::{Auth, Batch, Claim, Moves, Root, Shown, StepLeg, Transaction, ZERO, chain, h, tx_of, wide};
use crate::solana_squared::Account;
use crate::solana_squared::oblivious_directory_account::{Action, Directory, Mode, Receipt, Refusal, Registration};
pub use crate::solana_squared::oblivious_directory_account::Judge;
use crate::solana_squared::step::short;

impl Transition {
    /// Discharge a seal at the ledger slot. The native action and the
    /// independently compiled circuit must agree on both commitments.
    /// Registration and update certificates are separate operations.
    pub fn directory_seal(before: &Directory, after: &Directory) -> Result<Self, String> {
        let words = seal_inputs(before, after)?;
        let t = Venue::DirectorySeal.registration().prepare(&words, 0, [ZERO; 3])?;
        if t.before() != short(&before.commitment()) || t.after() != short(&after.commitment()) {
            return Err("directory seal does not open the two account states".into());
        }
        Ok(t)
    }
}

fn seal_inputs(before: &Directory, after: &Directory) -> Result<[u64; 55], String> {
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
    Ok(words)
}

/// Apply the native seal to a private copy, then prepare the matching
/// proof. Failure leaves the original directory untouched.
pub fn seal(before: &Directory, judge: &impl Judge, slot: u64) -> Result<(Directory, Transition), String> {
    let mut after = before.clone();
    after.step(judge, &Action::SealBatch(slot)).map_err(|e| e.to_string())?;
    let transition = Transition::directory_seal(before, &after)?;
    Ok((after, transition))
}

const TAG: u64 = u64::from_le_bytes(*b"DIRKEY1\0");

/// Both registrations are fixed by the emitted book, in this order.
pub fn program_key() -> Root {
    h([TAG, 0, 0, 0], h(Venue::DirectorySeal.registration().step_key(), Venue::DirectoryEdit.registration().step_key()))
}

/// This account holds the projected directory commitment alone.
pub fn account(state: &Directory) -> Account {
    super::super::account(&program_key(), &short(&state.commitment()))
}

/// Seal a drained directory in a Mosaic batch. Return the evidence to
/// append in claim order, leaving both inputs unchanged on error.
pub fn seal_in(batch: &mut Batch, key: Root, state: &mut Directory, judge: &impl Judge, rng: &mut XofRng)
    -> Result<Shown, String> {
    let held = batch.ledger().get(&key).and_then(Account::as_vk).ok_or("missing directory account")?;
    let (next, t) = seal(state, judge, batch.ledger().slot)?;
    let salt = [u64::from_le_bytes(*b"ssq-seal"), held.nonce, state.batch_seq(), batch.ledger().slot];
    let shown = apply(batch, key, salt, t, rng)?;
    *state = next;
    Ok(shown)
}

fn apply(batch: &mut Batch, key: Root, salt: Root, t: Transition, rng: &mut XofRng) -> Result<Shown, String> {
    let held = batch.ledger().get(&key).and_then(Account::as_vk).ok_or("missing directory account")?;
    if held.vk != wide(&t.vk()) || held.commitment != wide(&t.before()) {
        return Err("wrong directory account opening or registered program".into());
    }
    let mut draft = batch.clone();
    draft.transaction(&Transaction { salt, legs: vec![StepLeg {
        key, commitment: t.after(), moves: Moves::default(), auth: Auth::Claimed,
    }], ..Transaction::default() }).map_err(|e| format!("directory transaction: {e:?}"))?;
    let claim = draft.claims().get(batch.claims().len()).ok_or("directory leg not claimed")?;
    let proof = t.prove(draft.instance(), claim, rng)?;
    t.verify(draft.instance(), claim, &proof)?;
    *batch = draft;
    Ok(t.show(proof))
}

/// Native replay supplies the public observations and the candidate state.
struct Edit {
    reads: [u64; 20],
    selector: usize,
    after: Directory,
    receipt: Option<Receipt>,
}

pub(super) fn salt(reads: &[u64], nonce: u64) -> Root {
    h(reads[16..20].try_into().unwrap(), [TAG, nonce, reads[0], reads[2]])
}

fn registration_reads(r: &Registration, d: &Directory, grace_slots: u64, w: &mut [u64; 20]) {
    w[4] = u64::from(r.name_key != [0; 50] && r.name_key != [0xff; 50]);
    w[5] = u64::from(d.is_taken_for_registration(&r.name_key, r.mode, grace_slots));
    w[6] = u64::from(d.has_spent(&r.fee_nullifier));
    w[7] = u64::from(r.mode == Mode::GlobalHandle);
    w[8] = r.lease_expiry;
}

impl Edit {
    fn checked(before: &Directory, action: &Action, judge: &impl Judge) -> Result<Self, String> {
        use dsig_field::keccak::digest50_framed;
        let mut after = before.clone();
        let receipt = after.step(judge, action).map_err(|e| format!("{e:?}"))?;
        let mut w = [0; 20];
        w[1] = before.slot();
        w[2] = after.slot();
        w[11] = 1; // The native action checked the pin, queue opening or deadline.
        w[14] = before.len() as u64;
        w[15] = after.len() as u64;
        let home = judge.home();
        let grace = judge.grace_slots();
        let (branch, statement, ev_commit): (usize, _, [u8; 32]) = match action {
            Action::Register(r, _, _) => {
                registration_reads(r, before, grace, &mut w);
                w[3] = 1;
                if let Some(old) = before.entry_raw(&r.name_key) {
                    // Post-grace in-place replacement of a lapsed global handle (branch 13).
                    w[9] = old.seq;
                    w[10] = old.seq + 1;
                    (13, r.statement(&home, before.top()), [0u8; 32])
                } else {
                    w[9] = 0;
                    w[10] = 1;
                    (w[7] as usize, r.statement(&home, before.top()), [0u8; 32])
                }
            }
            Action::EnqueueForced(f, _, _) => {
                w[0] = 1;
                w[3] = 1;
                w[4] = 1;
                w[7] = u64::from(f.of.mode == Mode::GlobalHandle);
                w[8] = f.of.lease_expiry;
                w[13] = f.enqueued_slot;
                (11, f.of.statement(&home, before.top()), f.payload_digest)
            }
            Action::DrainForced(_) => {
                let f = before.queue().next().ok_or("empty directory queue")?;
                registration_reads(&f.of, before, grace, &mut w);
                w[0] = 2;
                w[3] = u64::from(!matches!(&receipt, Some(r) if r.reason == Refusal::Proof));
                w[12] = receipt.as_ref().map_or(0, |r| r.reason as u64 + 1);
                w[13] = f.enqueued_slot;
                let branch = if w[12] == 0 {
                    if let Some(old) = before.entry_raw(&f.of.name_key) {
                        // Post-grace in-place replacement via forced drain (branch 14).
                        w[9] = old.seq;
                        w[10] = old.seq + 1;
                        14
                    } else {
                        w[9] = 0;
                        w[10] = 1;
                        (2 + w[7]) as usize
                    }
                } else {
                    w[10] = 0;
                    // For FeeSpent / LeaseOver on a lapsed global handle, expose old.seq in w[9].
                    w[9] = if w[5] == 0 {
                        before.entry_raw(&f.of.name_key).map_or(0, |old| old.seq)
                    } else {
                        0
                    };
                    (3 + w[12]) as usize
                };
                (branch, f.of.statement(&home, before.top()), f.payload_digest)
            }
            Action::Update(u, _, _) => {
                let old = before.entry_raw(&u.name_key).ok_or("missing prior directory entry")?;
                w[0] = 3;
                w[3] = 1;
                w[5] = 1;
                w[7] = u64::from(old.mode == Mode::GlobalHandle);
                w[8] = u.lease_expiry;
                w[9] = old.seq;
                w[10] = u.seq;
                (9 + w[7] as usize, u.digest(&home), old.owner_pin)
            }
            Action::AdvanceClock(slot) => {
                w[0] = 4;
                w[13] = before.last_clock();
                (12, digest50_framed(b"DRGDIR/CLOCK/v1", &[&slot.to_le_bytes()]), [0u8; 32])
            }
            Action::SealBatch(_) => return Err("use the directory seal lane".into()),
        };
        let fact = digest50_framed(b"DRGDIR/EDIT/v1", &[&home, &[w[0] as u8], &statement, &ev_commit]);
        w[16..20].copy_from_slice(&short(&fact));
        Ok(Self { reads: w, selector: branch, after, receipt })
    }

    fn inputs(&self, before: &Directory) -> [u64; 135] {
        let mut words = [0; 135];
        words[..20].copy_from_slice(&self.reads);
        for (base, d) in [(20, before), (70, &self.after)] {
            let mut opening = d.preimage();
            // Columns 1 and 2 supply the clocks in the two final rate blocks.
            opening[381..389].fill(0);
            for (i, byte) in opening.iter().enumerate() {
                words[base + i / 8] |= u64::from(*byte) << (8 * (i % 8));
            }
        }
        words[120 + self.selector] = u64::MAX;
        words
    }

    fn prepare(&self, before: &Directory) -> Result<Transition, String> {
        let t = Venue::DirectoryEdit.registration().prepare(&self.inputs(before), 0, [ZERO; 3])?;
        if t.before() != short(&before.commitment()) || t.after() != short(&self.after.commitment()) {
            return Err("directory program and native transition disagree".into());
        }
        Ok(t)
    }
}

/// A member checking the live directory computes its own witness. Its
/// expected public values come from native replay, independently of the
/// witness. This is a row check, without generating a proof per draft.
pub struct Replay {
    venue: Venue,
    expected: Vec<u64>,
    after: Directory,
    receipt: Option<Receipt>,
    prior: Option<Box<oblivious_naming::vpir::DirectoryPreimage>>,
    pub witness: Vec<u64>,
}

impl Replay {
    pub fn new(before: &Directory, judge: &impl Judge, action: &Action) -> Result<Self, String> {
        let (venue, after, receipt, mut expected, witness) = if let Action::SealBatch(_) = action {
            let mut after = before.clone();
            after.step(judge, action).map_err(|e| format!("{e:?}"))?;
            let venue = Venue::DirectorySeal;
            let witness = venue.registration().run(&seal_inputs(before, &after)?)?;
            let public = vec![after.slot()];
            (venue, after, None, public, witness)
        } else {
            let edit = Edit::checked(before, action, judge)?;
            let venue = Venue::DirectoryEdit;
            let witness = venue.registration().run(&edit.inputs(before))?;
            (venue, edit.after, edit.receipt, edit.reads.to_vec(), witness)
        };
        expected.extend(short(&before.commitment()));
        expected.extend(short(&after.commitment()));
        let inserted = match action {
            Action::Register(r, _, _) => Some(r.name_key),
            Action::DrainForced(_) if receipt.is_none() => {
                Some(before.queue().next().ok_or("empty directory queue")?.of.name_key)
            }
            _ => None,
        };
        let prior = if let Some(key) = inserted {
            if let Some(idx) = before.slot_of(&key) {
                // Post-grace in-place replacement: gap tree and live entry count stay fixed.
                if after.len() != before.len()
                    || after.gap_root() != before.gap_root()
                    || after.live_entries().get((idx - 1) as usize).map(|e| e.name_key) != Some(key)
                {
                    return Err("in-place replacement did not update the lapsed slot".into());
                }
                None
            } else {
                let (last, prefix) = after.live_entries().split_last().ok_or("empty registration")?;
                if prefix != before.live_entries() || last.name_key != key {
                    return Err("registration did not append the requested key".into());
                }
                Some(Box::new(before.preimage()))
            }
        } else {
            None
        };
        Ok(Self { venue, expected, after, receipt, prior, witness })
    }

    /// The public observation vector and the emitted order's witness,
    /// for the composite state program. This alone never authorizes an edit.
    pub fn opening(&self) -> Result<(Venue, &[u64]), String> {
        self.venue.registration().check(&self.expected, &self.witness)?;
        Ok((self.venue, &self.expected))
    }

    /// The preimage captured before an actual append, including any
    /// prior expiry or forced queue entry, and its immediate successor.
    pub(in crate::solana_squared::step) fn insertion(&self) -> Option<(&oblivious_naming::vpir::DirectoryPreimage, &Directory)> {
        self.prior.as_deref().map(|prior| (prior, &self.after))
    }

    /// Release the candidate state only if every row and both native
    /// commitment projections agree with the registered circuit.
    pub fn verify(self) -> Result<(Directory, Option<Receipt>), String> {
        self.opening()?;
        Ok((self.after, self.receipt))
    }
}

/// Supply the opening for one edit in claim order. The nonce is the
/// account's before the edit. The key and the verifier are receiver pins.
pub struct Opening<'a> {
    pub before: &'a Directory,
    pub action: &'a Action,
    pub nonce: u64,
}

/// The receiver pins one directory account and verifier. Opening the
/// exact preimages also binds any intervening seals to their state.
pub struct Checks<'a, J> {
    pub key: Root,
    pub judge: &'a J,
    pub openings: &'a [Opening<'a>],
}

impl<J: Judge> Checks<'_, J> {
    pub(super) fn digest(&self, inst: &Root) -> Result<Root, String> {
        if self.openings.is_empty() { return Err("missing directory receipts".into()); }
        pending(inst, self.key, self.judge, self.openings)
    }
}

fn pending(inst: &Root, key: Root, judge: &impl Judge, openings: &[Opening<'_>]) -> Result<Root, String> {
    let mut tail = ZERO;
    for opening in openings.iter().rev() {
        let Opening { before, action, nonce } = *opening;
        let edit = Edit::checked(before, action, judge)?;
        let tx = tx_of(&salt(&edit.reads, nonce), &[], std::iter::once(key));
        let claim = Claim::Leg {
            tx, key, commitment: short(&edit.after.commitment()), moves: Moves::default(),
            before: short(&before.commitment()), vk: program_key(), nonce, slot: edit.after.slot(),
        };
        let groups: &[Root] = edit.reads.as_chunks::<4>().0;
        tail = h(tail, h(claim.digest(inst).ok_or("directory claim")?, chain(groups)));
        if tail == ZERO { return Err("empty edit digest".into()); }
    }
    Ok(tail)
}

/// Register, enqueue, drain, update or expire at this ledger slot. Advance
/// the directory clock before editing in a later slot. Only a forced drain
/// can succeed with a refusal receipt. No input changes on error.
pub fn edit_in(batch: &mut Batch, key: Root, state: &mut Directory, judge: &impl Judge,
    action: &Action, rng: &mut XofRng) -> Result<(Shown, Option<Receipt>), String> {
    let held = batch.ledger().get(&key).and_then(Account::as_vk).ok_or("missing directory account")?;
    if held.vk != wide(&program_key()) || held.commitment != wide(&short(&state.commitment())) {
        return Err("wrong directory opening".into());
    }
    let edit = Edit::checked(state, action, judge)?;
    if edit.after.slot() != batch.ledger().slot { return Err("directory clock is not the ledger slot".into()); }
    let t = edit.prepare(state)?;
    let shown = apply(batch, key, salt(&edit.reads, held.nonce), t, rng)?;
    *state = edit.after;
    Ok((shown, edit.receipt))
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
        let item = Registration {
            name_key: [9; 50], mode: Mode::ScopedPublic, owner_pin: [17; 32],
            ciphertext_digest: [1; 32], blob_digest: [2; 32], lease_expiry: 0, fee_nullifier: [12; 32],
        };
        let payload = b"registered".to_vec();
        let forced = Forced { enqueued_slot: 0, of: item, payload_digest: Forced::digest(&payload) };
        d.step(&Registrar, &Action::EnqueueForced(forced, payload.clone(), false)).unwrap();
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

    // Certificates of the exact registration; the update key is separate.
    struct Issuer;
    impl Judge for Issuer {
        fn home(&self) -> [u8; 50] { [23; 50] }
        fn certified_key(&self, _: &[u8; 50], statement: &[u8; 50], payload: &[u8]) -> Option<(Mode, [u8; 50])> {
            if payload.len() != 101 || payload[51..] != statement[..] { return None; }
            let mode = match payload[0] { 1 => Mode::ScopedPublic, 2 => Mode::GlobalHandle, _ => return None };
            Some((mode, payload[1..51].try_into().ok()?))
        }
        fn max_lease_term(&self) -> u64 { 100 }
        fn grace_slots(&self) -> u64 { 2 }
    }

    fn certificate(r: &Registration, d: &Directory) -> Vec<u8> {
        [&[r.mode as u8][..], &r.name_key, &r.statement(&Issuer.home(), d.top())].concat()
    }

    fn first(mode: Mode) -> Registration {
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed};
        let pk = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[4; 32]).0;
        Registration {
            name_key: [37; 50], mode, owner_pin: oblivious_naming::principal_pin(&pk),
            ciphertext_digest: [0x33; 32], blob_digest: [0x44; 32], lease_expiry: 3, fee_nullifier: [0x55; 32],
        }
    }

    fn update_with(r: &Registration, seq: u64, lease_expiry: u64, paid: bool) -> Action {
        use crate::solana_squared::oblivious_directory_account::{Update, UPDATE_CONTEXT};
        use dsig_mldsa::{MlDsaLevel, ml_dsa_keygen_from_seed, ml_dsa_sign_deterministic};
        let (mut pk, sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[4; 32]);
        let u = Update {
            name_key: r.name_key, seq, owner_pin: oblivious_naming::principal_pin(&pk),
            ciphertext_digest: [11; 32], blob_digest: [12; 32], lease_expiry,
        };
        pk.extend(ml_dsa_sign_deterministic(&sk, &u.digest(&Issuer.home()), UPDATE_CONTEXT).unwrap());
        Action::Update(u, pk, paid)
    }

    fn checked(d: &mut Directory, action: &Action) -> usize {
        let edit = Edit::checked(d, action, &Issuer).unwrap();
        let t = edit.prepare(d).unwrap();
        assert_eq!(t.vk(), program_key());

        // Exercise the same action under the composite account. Even
        // a valid certificate or owner signature cannot replace its proof.
        use crate::solana_squared::step::closing::directory::{Binding, Candidate, Frame, Pins};
        let pins = Pins { authority: [3; 4], edit: [4; 4], gate: [5; 4], studio: [6; 4] };
        let at = Binding { instance: [1; 4], account: [2; 4], nonce: 7, slot: edit.after.slot(), tx: [8; 4] };
        let frame = |state: &Directory, meta| Frame {
            directory: h(short(&state.commitment()), meta),
            studio: [9; 4], doors: [10; 4], config: pins.config(),
        };
        let meta = [[11; 4], [12; 4]];
        let before = frame(d, meta[0]);
        let mut replay = Replay::new(d, &Issuer, action).unwrap();
        let candidate = Candidate::directory(pins, at, before, meta, &replay).unwrap();
        assert_eq!(candidate.after(), frame(&edit.after, meta[1]));
        assert_eq!(candidate.request().unwrap().descriptor, pins.edit);
        assert_eq!(candidate.insertion().is_some(), edit.after.len() > d.len());
        assert!(candidate.prove(None, [0; 32]).is_err());
        replay.witness[11] ^= 1;
        assert!(Candidate::directory(pins, at, before, meta, &replay).is_err());
        if edit.after.queue().next().is_some() {
            assert!(Replay::new(&edit.after, &Issuer, &Action::SealBatch(at.slot)).is_err());
        }

        let mut words = edit.inputs(d);
        words[12] ^= 1;
        assert!(Venue::DirectoryEdit.registration().prepare(&words, 0, [ZERO; 3]).is_err());
        *d = edit.after;
        edit.selector
    }

    #[test]
    fn every_directory_branch_runs_and_rechecks_its_result() {
        let mut hit = [false; 15];
        for mode in [Mode::ScopedPublic, Mode::GlobalHandle] {
            let mut d = Directory::genesis([10; 50], FORCE_WINDOW);
            let r = first(mode);
            let paid = mode == Mode::GlobalHandle;
            let payload = certificate(&r, &d);
            let mut direct = d.clone();
            hit[checked(&mut direct, &Action::Register(r.clone(), payload.clone(), paid))] = true;
            let enqueue = |r: Registration, payload: &[u8], slot: u64| Action::EnqueueForced(
                Forced { enqueued_slot: slot, of: r.clone(), payload_digest: Forced::digest(payload) },
                payload.to_vec(),
                r.mode == Mode::GlobalHandle,
            );
            hit[checked(&mut d, &enqueue(r.clone(), &payload, 0))] = true;
            hit[checked(&mut d, &Action::DrainForced(payload.clone()))] = true;
            assert_eq!(d, direct);
            let mut bad = update_with(&r, 2, 4, paid);
            let Action::Update(_, sig, _) = &mut bad else { unreachable!() };
            sig[0] ^= 1;
            assert!(Edit::checked(&d, &bad, &Issuer).is_err());
            hit[checked(&mut d, &update_with(&r, 2, 4, paid))] = true;
            let mut wrong_seq = Edit::checked(&direct, &update_with(&r, 2, 4, paid), &Issuer).unwrap().inputs(&direct);
            wrong_seq[10] = 3;
            assert!(Venue::DirectoryEdit.registration().prepare(&wrong_seq, 0, [ZERO; 3]).is_err());
            assert_eq!(d.entry(&r.name_key).unwrap().seq, 2);

            // F1: forged proof and out-of-domain key are refused at enqueue time.
            assert!(Edit::checked(&d, &enqueue(r.clone(), &[], 0), &Issuer).is_err());
            let ood = Registration { name_key: [0; 50], ..r.clone() };
            let ood_bytes = certificate(&ood, &d);
            assert!(Edit::checked(&d, &enqueue(ood, &ood_bytes, 0), &Issuer).is_err());

            // Reachable refusals: 3 (KeyTaken), 4 (FeeSpent), 5 (LeaseOver after clock tick).
            for reason in [3usize, 4] {
                let mut other = r.clone();
                if reason == 4 { other.name_key = [39; 50]; }
                let bytes = certificate(&other, &d);
                checked(&mut d, &enqueue(other, &bytes, 0));
                assert!(Edit::checked(&d, &Action::AdvanceClock(FORCE_WINDOW), &Issuer).is_err());
                assert!(Edit::checked(&d, &Action::DrainForced(vec![9]), &Issuer).is_err());
                let branch = checked(&mut d, &Action::DrainForced(bytes));
                assert_eq!(branch, 3 + reason);
                hit[branch] = true;
            }
            if mode == Mode::GlobalHandle {
                // Enqueue at slot 0 with lease_expiry = 2, then tick to slot 2 so DrainForced hits LeaseOver (branch 8).
                let expiring = Registration {
                    name_key: [41; 50], fee_nullifier: [44; 32], mode: Mode::GlobalHandle, lease_expiry: 2, ..r.clone()
                };
                let exp_bytes = certificate(&expiring, &d);
                checked(&mut d, &enqueue(expiring, &exp_bytes, 0));
                hit[checked(&mut d, &Action::AdvanceClock(2))] = true;
                let branch = checked(&mut d, &Action::DrainForced(exp_bytes));
                assert_eq!(branch, 8);
                hit[branch] = true;
                // Advance past lease (4) + grace (2) = 6 to slot 7, testing in-place replacement branches 13 & 14!
                checked(&mut d, &Action::AdvanceClock(7));
                assert!(d.entry(&r.name_key).is_none());
                let repl = Registration { fee_nullifier: [61; 32], lease_expiry: 20, ..r.clone() };
                let repl_bytes = certificate(&repl, &d);
                let mut d_direct_repl = d.clone();
                let b13 = checked(&mut d_direct_repl, &Action::Register(repl.clone(), repl_bytes.clone(), true));
                assert_eq!(b13, 13);
                hit[b13] = true;
                checked(&mut d, &enqueue(repl, &repl_bytes, 7));
                let b14 = checked(&mut d, &Action::DrainForced(repl_bytes));
                assert_eq!(b14, 14);
                hit[b14] = true;
                assert_eq!(d, d_direct_repl);
                assert_eq!(d.entry(&r.name_key).unwrap().seq, 3);
            } else {
                hit[checked(&mut d, &Action::AdvanceClock(4))] = true;
                assert!(d.entry(&r.name_key).is_some());
            }
        }
        // Branches 4 and 5 (Proof / KeyOutOfDomain at drain) are blocked at enqueue by F1; all 13 reachable branches ran.
        for b in [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14] {
            assert!(hit[b], "branch {b} did not run");
        }
    }

    #[test]
    fn directory_edits_and_seal_share_a_key_and_return_the_exact_native_checks() {
        let mut d = Directory::genesis([11; 50], FORCE_WINDOW);
        let vault = [91; 32];
        let opening = super::super::custody::opening(&vault, [43; 50]);
        let key = [231; 4];
        let genesis = Ledger::genesis(vec![(key, account(&d))], &[]).unwrap();
        let mut batch = Batch::new(opening.instance(), &genesis);
        let mut rng = XofRng::from_seed([44; 32]);
        let r = first(Mode::GlobalHandle);
        let register = Action::Register(r.clone(), certificate(&r, &d), true);
        let original = d.clone();
        let (a, _) = edit_in(&mut batch, key, &mut d, &Issuer, &register, &mut rng).unwrap();
        let registered = d.clone();
        let rotate = update_with(&r, 2, 4, true);
        let (b, _) = edit_in(&mut batch, key, &mut d, &Issuer, &rotate, &mut rng).unwrap();
        let c = seal_in(&mut batch, key, &mut d, &Issuer, &mut rng).unwrap();
        let closed = Closed::of(batch, opening, &[a, b, c]).unwrap();
        let edits = [
            super::Opening { before: &original, action: &register, nonce: 0 },
            super::Opening { before: &registered, action: &rotate, nonce: 1 },
        ];
        let checks = Checks { key, judge: &Issuer, openings: &edits };
        let expected = checks.digest(&opening.instance()).unwrap();
        assert_ne!(expected, ZERO);
        assert_eq!(closed.run_directory(&checks).unwrap().statement.outs[1..5], expected);
        assert!(closed.run().is_err());
        let custody = super::super::custody::Custody::new(closed.clone(), vault, vec![], [0; 32], 0).unwrap();
        assert!(custody.run().is_err());
        assert!(closed.run_directory(&Checks { openings: &edits[..1], ..checks }).is_err());
        let changed = [super::Opening { nonce: 1, ..edits[0] }, super::Opening { nonce: 2, ..edits[1] }];
        assert!(closed.run_directory(&Checks { openings: &changed, ..checks }).is_err());
        for at in [4 + 20, 4 + 25, 44 + 3, 44 + 120, 44 + 70 + 28] {
            let mut wrong = closed.clone();
            wrong.tape[at] ^= 1;
            assert!(wrong.run_directory(&checks).is_err(), "tape word {at}");
        }
    }

    #[test]
    fn directory_lifecycle_receipt_proof() {
        let mut d = Directory::genesis([47; 50], FORCE_WINDOW);
        let opening = Opening { id: [41; 50], chain: [31; 50] };
        let key = [211; 4];
        let inst = opening.instance();
        let genesis = Ledger::genesis(vec![(key, account(&d))], &[]).unwrap();
        let mut batch = Batch::new(inst, &genesis);
        let r = first(Mode::GlobalHandle);
        let other = Registration { name_key: [38; 50], fee_nullifier: [0xac; 32], ..r.clone() };
        let payload = certificate(&other, &d);
        let enqueue = Action::EnqueueForced(
            Forced { enqueued_slot: 0, of: other, payload_digest: Forced::digest(&payload) },
            payload.clone(),
            true,
        );
        let actions = [
            Action::Register(r.clone(), certificate(&r, &d), true),
            enqueue.clone(), Action::DrainForced(payload.clone()),
            enqueue, Action::DrainForced(payload),
            update_with(&r, 2, 4, true), Action::AdvanceClock(4),
        ];
        let mut rng = XofRng::from_seed([2; 32]);
        let mut shown = Vec::new();
        let mut states = Vec::new();
        for (i, action) in actions.iter().enumerate() {
            if let Action::AdvanceClock(slot) = action {
                assert_eq!(d.len(), 2);
                for _ in 0..*slot { batch.tick(); }
            }
            states.push(d.clone());
            let (claim, receipt) = edit_in(&mut batch, key, &mut d, &Issuer, action, &mut rng).unwrap();
            assert_eq!(receipt.map(|r| r.reason), (i == 4).then_some(Refusal::KeyTaken));
            shown.push(claim);
        }
        assert!(d.entry(&r.name_key).is_none() && d.queue().next().is_none());
        shown.push(seal_in(&mut batch, key, &mut d, &Issuer, &mut rng).unwrap());
        assert_eq!((d.batch_seq(), d.slot()), (1, 4));
        let closed = Closed::of(batch, opening, &shown).unwrap();
        let proofs: Vec<_> = states.iter().zip(&actions).enumerate().map(|(i, (before, action))|
            super::Opening { before, action, nonce: i as u64 }).collect();
        let checks = Checks { key, judge: &Issuer, openings: &proofs };
        let profile = dsig_binfield::BinZkProfile::Everyday80;
        let (proof, ledger) = closed.prove_directory(profile, [15; 32], &checks).unwrap();
        assert_eq!(ledger.root(), proof.post);
        let swapped: Vec<_> = proofs.iter().rev().map(|e| super::Opening {
            before: e.before, action: e.action, nonce: e.nonce,
        }).collect();
        assert!(proof.verify_directory(&inst, &genesis.root(), &[], &[], profile,
            &Checks { openings: &swapped, ..checks }).is_err());
        let held = ledger.get(&key).unwrap().as_vk().unwrap();
        assert_eq!((held.vk, held.commitment, held.nonce), (wide(&program_key()), wide(&short(&d.commitment())), 8));
        proof.verify_directory(&inst, &genesis.root(), &[], &[], profile, &checks).unwrap();
        assert!(proof.verify(&inst, &genesis.root(), &[], &[], profile).is_err());
        let other_key = Checks { key: [7; 4], ..checks };
        assert!(proof.verify_directory(&inst, &genesis.root(), &[], &[], profile, &other_key).is_err());
        let other_judge = Checks { key, judge: &Registrar, openings: &proofs };
        assert!(proof.verify_directory(&inst, &genesis.root(), &[], &[], profile, &other_judge).is_err());
    }
}
