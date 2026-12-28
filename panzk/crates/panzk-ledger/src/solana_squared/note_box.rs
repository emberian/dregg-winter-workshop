// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account whose lamports can go into one note and nowhere else (Lean `Dreggference.Evm.ShieldedIntentOnboarding.Lands`).
//!
//! Nobody has a key of it. Its initial commitment names the note under a single registered `pairedKey`
//! (Lean `SolanaSquaredClosing.pairedKey`), so whoever pays the address pays for the note. A maker who
//! has nothing on Solana names it in the invoice of an order ([`super::evm_onboarding`]): a solver's deposit
//! is then for the note alone, and anybody who was told the note's opening lands it, with no word from the maker.
//!
//! A leg moves exactly `-(lamports + fee)` native lamports out (`0 < lamports`, `lamports + fee < LIMIT`).
//! Under L1 proof settlement, `noteBoxBook` (`StateAbi { nargs: 4, nouts: 22 }`) proves the box state,
//! `tx = tx_of(shield_salt(&[note], nonce), [], [account, notes])`, and exports `(notes, lamports)` at outputs
//! `17..22`; the paired ClosingBook lane (`Shown::Paired`, Lean `pairedProg`) verifies that the immediately
//! following claim is a leg of `notes` in the exact same transaction, instance, and slot receiving `+lamports`
//! native lamports and no other asset, leaving that companion claim in `left` for L1 `claim_run::shielded`.
//!
//! A second deposit is for a second note of the same opening. It has another place in the tree and so another
//! nullifier: its owner can spend both.

use std::sync::OnceLock;

use super::fission::Book;
use super::shielded_note::{Hash, NoteRecord, bytes, words};
use super::step::claims::Claim;
use super::step::closing::{Place, ProvenKey, ProvenLeg};
use super::step::last_wire::{LastOpening, LastWireProof};
use super::step::{LIMIT, Root, StepError, ZERO, home_of, tx_of, wide};
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::verifier_machine::Descriptor;

/// Directory name of the emitted `noteBoxBook` verifier descriptor (`artifacts/sem_vm/verifier/note_box`).
pub const SHAPE: &str = "note_box";

/// Pinned `Descriptor::digest()` of `artifacts/sem_vm/verifier/note_box/verifier.desc`
/// emitted from `PanZk.Zkvm.SolanaSquared.NoteBox.noteBoxBook`.
pub const NOTE_BOX_SHAPE: Root = [0xddc47a822209503c, 0x78e282534100c926, 0x66bb6f32bb8e7d8a, 0xbd23d93677babf97];

/// The single-source Lean `noteBoxBook` state book (`StateAbi { nargs: 4, nouts: 22 }`).
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let program = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../panzk-zkvm/artifacts/sem_vm/note_box.semstate"))
            .expect("emit panzk/note-box (ssq-note-box-emit)");
        assert_eq!(program.state_abi(), Some(StateAbi { nargs: 4, nouts: 22 }));
        program
    })
}

/// ClosingBook paired key for every `NoteBox` account (`ProvenKey::paired_vk`, head 24).
pub fn note_box_key() -> ProvenKey {
    ProvenKey { shapes: vec![NOTE_BOX_SHAPE], terms: ZERO, asset: NATIVE }
}

/// One program key for every box. The individual invoice is bound by the initial state.
pub fn note_box_vk() -> Root {
    note_box_key().paired_vk()
}

pub fn note_box_digest() -> Digest {
    wide(&note_box_vk())
}

/// Exact `shield_salt(&[note], nonce)` from a single note commitment and box nonce.
pub fn shield_salt_of(note: &Hash, nonce: u64) -> Root {
    super::step::short(&digest50(b"solana-squared.shield/v1", &[note, &nonce.to_le_bytes()]))
}

/// Fixed tile counts of `noteBoxBook` (branchless single-region execution, padded to the minimum table size of `LastOpening::ROOM`).
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let sample = NoteBox { notes: [8, 1, 1, 1], note: [0x21; 32], lamports: 500, fee: 7, memo: [0x43; 32] };
        let exec = sample.execute(&[5; 4], &sample.address(), 0, 1).expect("canonical NoteBox sizing run");
        let mut c = SemTileCounts::of(&exec);
        c.arena_words = c.arena_words.max(8_192);
        c
    })
}

/// Record the transparent verifier shape for `verifier/note_box` (`scripts/emit-all panzk/recorded-note-box`).
pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    let sample = NoteBox { notes: [8, 1, 1, 1], note: [0x21; 32], lamports: 500, fee: 7, memo: [0x43; 32] };
    let exec = sample.execute(&[5; 4], &sample.address(), 0, 1)?;
    let proof = LastWireProof::of(book(), exec, LastOpening::ROOM, room(), [0x4b; 32])?;
    Ok(proof.files()?)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoteBox {
    /// The account of notes.
    pub notes: Root,
    /// The note's commitment, and the lamports it is of. A commitment does not show what it is of; whoever pays the box checks the opening.
    pub note: Hash,
    pub lamports: u64,
    /// What the ledger has for the transaction, out of what arrived. Nobody can make it more.
    pub fee: u64,
    /// Digest of the encrypted note record, or zero for an invoice without a record.
    pub memo: Hash,
}

impl NoteBox {
    pub const LEN: usize = 32 + 32 + 8 + 8 + 32;

    pub fn commitment(&self) -> Root {
        super::step::short(&digest50(b"solana-squared.note-box/state/v1", &[&self.to_bytes()]))
    }

    pub fn matches_memo(&self, ciphertext: &[u8], body: &[u8; 40]) -> bool {
        self.memo == [0; 32] || self.memo == super::evm_onboarding::memo_digest(ciphertext, body)
    }

    /// Only a box with no memo commitment may be landed without a discovery record.
    pub fn accepts_record(&self, record: Option<&NoteRecord>) -> bool {
        match record {
            None => self.memo == [0; 32],
            Some(r) => r.cm == self.note && self.matches_memo(&r.kem[..], &r.body),
        }
    }

    pub fn to_bytes(&self) -> [u8; Self::LEN] {
        let mut b = [0; Self::LEN];
        b[..32].copy_from_slice(&bytes(&self.notes));
        b[32..64].copy_from_slice(&self.note);
        b[64..72].copy_from_slice(&self.lamports.to_le_bytes());
        b[72..80].copy_from_slice(&self.fee.to_le_bytes());
        b[80..].copy_from_slice(&self.memo);
        b
    }

    pub fn from_bytes(b: &[u8; Self::LEN]) -> Self {
        let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"));
        Self { notes: std::array::from_fn(|i| word(8 * i)), note: b[32..64].try_into().expect("32 bytes"), lamports: word(64), fee: word(72), memo: b[80..].try_into().unwrap() }
    }

    /// The key as a step ledger has it, and the one address that an invoice names it by.
    pub fn vk(&self) -> Root {
        note_box_vk()
    }

    pub fn address(&self) -> Root {
        home_of(&self.vk(), None, &self.commitment(), 0)
    }

    /// What has to have arrived.
    pub fn takes(&self) -> Option<i64> {
        self.lamports.checked_add(self.fee).filter(|_| self.lamports != 0).and_then(|n| i64::try_from(n).ok())
    }

    /// Check the leg `st` of the box, but for the note, which `book` settles.
    pub(super) fn verify(&self, st: &LegStatement, book: &Book) -> Result<(), String> {
        let takes = self.takes().ok_or("an amount")?;
        let sum = |native: bool| st.deltas.iter().filter(move |d| (d.asset == NATIVE) == native).map(|d| i128::from(d.delta));
        if sum(true).sum::<i128>() != -i128::from(takes) || sum(false).any(|n| n != 0) {
            return Err("a box pays its note and the fee, and nothing else".into());
        }
        if st.key != wide(&self.address()) || st.before != wide(&self.commitment()) || st.after != st.before {
            return Err("the box differs from the invoice".into());
        }
        book.asks_note(st.tx, wide(&self.notes), self.note);
        Ok(())
    }

    /// 24-word heap matching `PanZk.Zkvm.SolanaSquared.NoteBox.entryM`:
    /// `0..4: notes | 4..8: note | 8..12: memo | 12..16: account | 16..20: inst | 20..22: lamports, fee | 22..24: nonce, slot`.
    pub fn arena(&self, inst: &Root, account: &Root, nonce: u64, slot: u64) -> Vec<u64> {
        let mut h = Vec::with_capacity(24);
        h.extend_from_slice(&self.notes);
        h.extend_from_slice(&words(&self.note));
        h.extend_from_slice(&words(&self.memo));
        h.extend_from_slice(account);
        h.extend_from_slice(inst);
        h.extend_from_slice(&[self.lamports, self.fee, nonce, slot]);
        h
    }

    /// Execute the single-source Lean `noteBoxBook` for this invoice at `(inst, account, nonce, slot)`.
    pub fn execute(&self, inst: &Root, account: &Root, nonce: u64, slot: u64) -> Result<SemExecution, StepError> {
        let takes = self.takes().filter(|n| (*n as u64) < LIMIT).ok_or(StepError::Refused)?;
        let pre = self.commitment();
        let exec = book().execute_with_args(0, 0, 0, &ZERO, 1 << 32, pre, self.arena(inst, account, nonce, slot))?;
        let tx = tx_of(&shield_salt_of(&self.note, nonce), &[], [*account, self.notes].into_iter());
        let place = Place { tx, nonce, slot, key: *account, inst: *inst };
        let mut expected = Vec::with_capacity(22);
        expected.extend_from_slice(&[0, (-takes) as u64, 0]);
        expected.extend_from_slice(&place.outs());
        expected.extend_from_slice(&self.notes);
        expected.push(self.lamports);
        if exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root != pre || exec.statement.outs != expected {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Check the two adjacent legs before proving. The instance is common to the batch
    /// and bound in both claim digests by the closing book. The companion is a leg
    /// of `self.notes` in the same transaction and slot receiving `+self.lamports` native lamports and no other asset.
    pub fn check_paired(&self, claim: &Claim, peer: Option<&Claim>) -> Result<(), String> {
        let Claim::Leg { tx, key, commitment, moves, before, vk, nonce, slot } = claim else {
            return Err("a NoteBox claim must be a leg".into());
        };
        let takes = self.takes().filter(|n| (*n as u64) < LIMIT).ok_or("an amount")?;
        if *vk != self.vk() || *key != self.address() || *before != self.commitment() || *commitment != *before {
            return Err("the box differs from the invoice".into());
        }
        if moves.lamports != -takes || moves.amount != 0 || moves.asset != NATIVE {
            return Err("a box pays its note and the fee, and nothing else".into());
        }
        let expected_tx = tx_of(&shield_salt_of(&self.note, *nonce), &[], [*key, self.notes].into_iter());
        if *tx != expected_tx {
            return Err("the box transaction does not shield its note".into());
        }
        let Some(Claim::Leg { tx: ptx, key: pkey, moves: pmoves, slot: pslot, .. }) = peer else {
            return Err("a NoteBox leg must be immediately followed by its companion notes leg".into());
        };
        if *ptx != *tx || *pkey != self.notes || *pslot != *slot
            || pmoves.lamports != self.lamports as i64 || pmoves.asset != NATIVE || pmoves.amount != 0
        {
            return Err("the companion notes leg does not credit this box's lamports".into());
        }
        Ok(())
    }

    /// Prove this `NoteBox` leg for the paired ClosingBook lane (`Shown::Paired`).
    pub fn prove_paired(&self, inst: &Root, claim: &Claim, peer: &Claim, shape: &Descriptor, entropy: [u8; 32]) -> Result<ProvenLeg, StepError> {
        self.check_paired(claim, Some(peer)).map_err(|_| StepError::Refused)?;
        if shape.digest() != NOTE_BOX_SHAPE {
            return Err(StepError::Shape("unregistered NoteBox descriptor"));
        }
        let Claim::Leg { key, nonce, slot, .. } = claim else {
            return Err(StepError::Refused);
        };
        let exec = self.execute(inst, key, *nonce, *slot)?;
        let proof = LastWireProof::of(book(), exec, LastOpening::ROOM, room(), entropy)?;
        Ok(ProvenLeg { key: note_box_key(), shape: shape.clone(), proof })
    }
}

/// Record deposits only after the whole shielded leg verifies, including its deltas.
pub(super) fn verify_shield(
    leg: &super::shielded_amm::ShieldedLeg,
    inst: &Root,
    st: &LegStatement,
    book: &Book,
    profile: dsig_binfield::BinZkProfile,
) -> Result<(), String> {
    leg.verify(inst, st, book, profile)?;
    if let super::shielded_amm::Op::Shield { notes, .. } = &leg.op {
        for note in notes {
            book.makes_note(st.tx, st.key, note.commitment());
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::shielded_amm::{Opening, Shielded, shield_salt};
    use super::super::shielded_note::{ShieldedKey, note_asset};
    use super::super::step::tx_of;
    use super::super::{Asset, Delta};
    use super::*;
    use dreggference_wire::pool5::DrgPool5Note;
    use dsig_binfield::BinZkProfile;

    const INST: Root = [5; 4];
    const NOTES: Root = [8, 1, 1, 1];

    fn note() -> DrgPool5Note {
        DrgPool5Note::standard(note_asset(NATIVE), 500, [0x21; 32], [0x43; 24])
    }

    fn of(n: &DrgPool5Note) -> NoteBox {
        NoteBox { notes: NOTES, note: n.commitment(), lamports: n.amount, fee: 7, memo: [0; 32] }
    }

    fn st(tx: Digest, key: Root, before: Root, after: Root, deltas: &[(Asset, i64)]) -> LegStatement {
        LegStatement { tx, key: wide(&key), nonce: 0, slot: 1, before: wide(&before), after: wide(&after), deltas: deltas.iter().map(|(asset, delta)| Delta { asset: *asset, delta: *delta }).collect() }
    }

    /// The leg of the notes in the transaction of `keys`, which makes `notes`.
    fn made(book: &Book, notes: &[DrgPool5Note], keys: &[Root]) -> Digest {
        let key = ShieldedKey { asset: 7, pool: [0; 50], slack: [0; 2], floor: 1, epoch_slots: 2, out: None };
        let s = Shielded::new(key, INST, NOTES, 0);
        let m = s.shield(notes.to_vec(), 0, Opening { exits: vec![], keys: keys.to_vec() }, 1).unwrap();
        let tx = wide(&tx_of(&shield_salt(notes, 0), &[], keys.iter().copied()));
        let sum = notes.iter().map(|n| n.amount as i64).sum();
        verify_shield(&m.leg, &INST, &st(tx, NOTES, s.commitment(), m.after.commitment(), &[(NATIVE, sum), (7, 0)]), book, BinZkProfile::Everyday80).unwrap();
        tx
    }

    #[test]
    fn a_note_box_requires_its_committed_record() {
        let b = of(&note());
        let mut r = NoteRecord { cm: b.note, kem: Box::new([1; dsig_realcrypto::mlkem_diversified::CT_BYTES]), body: [2; 40] };
        let bound = NoteBox { memo: super::super::evm_onboarding::memo_digest(&r.kem[..], &r.body), ..b };
        assert!(b.accepts_record(None));
        assert!(!bound.accepts_record(None));
        assert!(bound.accepts_record(Some(&r)));
        r.body[0] ^= 1;
        assert!(!bound.accepts_record(Some(&r)));
        r.body[0] ^= 1;
        r.kem[0] ^= 1;
        assert!(!bound.accepts_record(Some(&r)));
        r.kem[0] ^= 1;
        r.cm[0] ^= 1;
        assert!(!bound.accepts_record(Some(&r)) && !b.accepts_record(Some(&r)));
    }

    #[test]
    fn a_note_box_pays_its_note_and_nothing_else() {
        let (n, b) = (note(), of(&note()));
        assert_eq!(NoteBox::from_bytes(&b.to_bytes()), b);
        let with_memo = NoteBox { memo: super::super::evm_onboarding::memo_digest(&[7; 16], &[9; 40]), ..b };
        assert_eq!(b.vk(), with_memo.vk());
        assert_ne!(b.address(), with_memo.address());
        assert!(with_memo.matches_memo(&[7; 16], &[9; 40]));
        assert!(!with_memo.matches_memo(&[8; 16], &[9; 40]));
        let leg = |tx, deltas: &[(Asset, i64)]| st(tx, b.address(), b.commitment(), b.commitment(), deltas);
        let book = Book::default();
        let tx = made(&book, &[n], &[b.address(), NOTES]);
        assert!(with_memo.verify(&leg(tx, &[(NATIVE, -507)]), &book).is_err());
        b.verify(&leg(tx, &[(NATIVE, -507)]), &book).unwrap();
        book.settle().unwrap();
        for deltas in [&[(NATIVE, -506)][..], &[(NATIVE, -508)], &[(NATIVE, 507)], &[], &[(NATIVE, -507), (7, 1)]] {
            assert!(b.verify(&leg(tx, deltas), &Book::default()).is_err());
        }
        assert!(b.verify(&st(tx, b.address(), b.commitment(), [1; 4], &[(NATIVE, -507)]), &Book::default()).is_err());
        assert!(NoteBox { lamports: 0, ..b }.verify(&leg(tx, &[(NATIVE, -7)]), &Book::default()).is_err());
    }

    /// The transaction has to make the note: not another, not in another transaction or account, and not once for two boxes.
    #[test]
    fn a_note_box_opens_for_its_note_alone() {
        let (n, b) = (note(), of(&note()));
        let other = DrgPool5Note { salt: [1; 24], ..n };
        let leg = |b: &NoteBox, tx| st(tx, b.address(), b.commitment(), b.commitment(), &[(NATIVE, -(b.takes().unwrap()))]);
        let settles = |notes: &[DrgPool5Note], boxes: &[NoteBox], same: bool| {
            let book = Book::default();
            let tx = made(&book, notes, &[b.address(), NOTES]);
            boxes.iter().for_each(|b| b.verify(&leg(b, if same { tx } else { [3; 50] }), &book).unwrap());
            book.settle().is_ok()
        };
        assert!(settles(&[n], &[b], true) && settles(&[other, n], &[b], true) && settles(&[n], &[], true));
        assert!(!settles(&[other], &[b], true));
        assert!(!settles(&[n], &[b], false));
        assert!(!settles(&[n], &[NoteBox { notes: [1; 4], ..b }], true));
        // Two boxes of one note, by their fees.
        let two = [b, NoteBox { fee: 8, ..b }];
        assert!(!settles(&[n], &two, true) && settles(&[n, n], &two, true));
        // No leg of the notes at all, as when they are paid out of.
        let book = Book::default();
        b.verify(&leg(&b, [3; 50]), &book).unwrap();
        assert!(book.settle().unwrap_err().contains("a note that is not made"));
    }

    #[test]
    fn note_box_closes_on_paired_lane_and_refuses_b1_pay_attack() {
        use super::super::step::closing::{self, Shown, closing_book};
        use super::super::step::fold::{Flows, Keys};
        use super::super::step::{Auth, Batch, Ledger, Moves, StepLeg, Transaction};
        use super::super::{Account, VkAccount};

        let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/verifier"));
        let desc = closing::descriptor(dir, SHAPE).expect("verifier/note_box/verifier.desc emitted");
        let actual_vk = ProvenKey { shapes: vec![desc.digest()], terms: ZERO, asset: NATIVE }.paired_vk();
        assert_eq!(
            desc.digest(),
            NOTE_BOX_SHAPE,
            "pinned NOTE_BOX_SHAPE must match emitted descriptor\n  actual NOTE_BOX_SHAPE: [0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}]\n  actual note_box_vk:    [0x{:016x}, 0x{:016x}, 0x{:016x}, 0x{:016x}]\n  actual named_invoice:  {}",
            desc.digest()[0], desc.digest()[1], desc.digest()[2], desc.digest()[3],
            actual_vk[0], actual_vk[1], actual_vk[2], actual_vk[3],
            hex_of(&actual_vk),
        );
        let keys = Keys::read(dir).expect("fold verifier descriptors emitted");

        let n = note();
        let b = NoteBox { notes: NOTES, note: n.commitment(), lamports: n.amount, fee: 7, memo: [0x43; 32] };
        let notes_vk = [0x99; 4];
        let notes_com0 = [0x11; 4];
        let notes_com1 = [0x22; 4];

        let make_ledger = |vk: Root| {
            let box_acc = VkAccount { vk: wide(&vk), floor: None, commitment: wide(&b.commitment()), port: vec![(NATIVE, 0)], nonce: 0 };
            let notes_acc = VkAccount { vk: wide(&notes_vk), floor: None, commitment: wide(&notes_com0), port: vec![(NATIVE, 0)], nonce: 0 };
            Ledger::genesis(vec![(home_of(&vk, None, &b.commitment(), 0), Account::Vk(box_acc)), (NOTES, Account::Vk(notes_acc))], &[vk]).unwrap()
        };

        // Positive: honest LandNote batch (box -(lamports + fee), notes +lamports).
        let ledger = make_ledger(note_box_vk());
        let pre = ledger.root();
        let mut batch = Batch::new(INST, &ledger);
        batch.deposit(b.address(), b.lamports + b.fee).unwrap();
        let salt = shield_salt(&[n], 0);
        let tx = Transaction {
            salt,
            fee: b.fee,
            legs: vec![
                StepLeg { key: b.address(), commitment: b.commitment(), moves: Moves { lamports: -b.takes().unwrap(), asset: NATIVE, amount: 0 }, auth: Auth::Claimed },
                StepLeg { key: NOTES, commitment: notes_com1, moves: Moves { lamports: b.lamports as i64, asset: NATIVE, amount: 0 }, auth: Auth::Claimed },
            ],
            ..Transaction::default()
        };
        batch.transaction(&tx).unwrap();
        let tape = batch.proving_tape();
        let claims = tape.claims.clone();
        assert_eq!(claims.len(), 2);
        let (child, _) = batch.prove_child("open", [1; 32]).unwrap();
        let proven = b.prove_paired(&INST, &claims[0], &claims[1], &desc, [2; 32]).unwrap();

        // The lane that reads one claim takes no leg of this key.
        assert!(closing_book().run(&INST, &keys, &child, &[Shown::Bound(&claims[0], &proven), Shown::Left]).is_err());

        // The paired lane takes the box's leg and leaves L1 the notes'.
        let exec = closing_book().run(&INST, &keys, &child, &[Shown::Paired(&claims[0], &proven, &claims[1])]).unwrap();
        let counts = SemTileCounts::of(&exec);
        assert!(counts.fits(&closing::room()), "NoteBox paired closing must fit closing::room(): {counts:?}");
        let closed = closing_book().prove_child(&INST, &keys, &child, &[Shown::Paired(&claims[0], &proven, &claims[1])], [3; 32]).unwrap();
        closed.holds().unwrap();
        assert_eq!(closed.claims, vec![claims[1].digest(&INST).unwrap()]);
        let zk = closing_book().prove(&INST, &keys, &child, &[Shown::Paired(&claims[0], &proven, &claims[1])], BinZkProfile::Everyday80, [4; 32]).unwrap();
        closing_book().verify(&INST, &keys.digest(), &pre, &closed.claims, &Flows { deposits: closed.deposits.clone(), exits: vec![] }, BinZkProfile::Everyday80, &zk).unwrap();

        // Whoever makes the batch has a note of their own pay one lamport out of the notes, in the transaction that the box asks for: a payment's salt
        // and accounts are free words. No note is made, and the box's lamports go into the fees.
        let drained = |vk: Root, entropy: [u8; 32]| {
            let at = home_of(&vk, None, &b.commitment(), 0);
            let ledger = make_ledger(vk);
            let mut batch = Batch::new(INST, &ledger);
            batch.deposit(at, b.lamports + b.fee).unwrap();
            batch.deposit(NOTES, 100).unwrap();
            let leg = |key, commitment, lamports| StepLeg { key, commitment, moves: Moves { lamports, asset: NATIVE, amount: 0 }, auth: Auth::Claimed };
            batch.transaction(&Transaction {
                salt,
                fee: b.lamports + b.fee + 1,
                legs: vec![leg(at, b.commitment(), -b.takes().unwrap()), leg(NOTES, notes_com1, -1)],
                ..Transaction::default()
            }).unwrap();
            (batch.proving_tape().claims.clone(), batch.prove_child("open", entropy).unwrap().0)
        };
        // Under a key of the lane that reads one claim, the closing takes the box's leg and leaves L1 the payment, which is good by itself.
        let lone = note_box_key().bound_vk();
        let (lone_claims, lone_child) = drained(lone, [7; 32]);
        let Claim::Leg { key, nonce, slot, .. } = &lone_claims[0] else { panic!("the box's leg") };
        let exec = b.execute(&INST, key, *nonce, *slot).unwrap();
        let alone = ProvenLeg { key: note_box_key(), shape: desc.clone(), proof: LastWireProof::of(book(), exec, LastOpening::ROOM, room(), [8; 32]).unwrap() };
        closing_book().run(&INST, &keys, &lone_child, &[Shown::Bound(&lone_claims[0], &alone), Shown::Left]).expect("one claim alone does not show where the lamports went");

        // The box's own key asks for the leg after it.
        let (atk_claims, atk_child) = drained(note_box_vk(), [5; 32]);
        let Claim::Leg { key, nonce, slot, .. } = &atk_claims[0] else { panic!("the box's leg") };
        let exec = b.execute(&INST, key, *nonce, *slot).unwrap();
        let proven = ProvenLeg { proof: LastWireProof::of(book(), exec, LastOpening::ROOM, room(), [9; 32]).unwrap(), ..proven };
        assert!(b.check_paired(&atk_claims[0], Some(&atk_claims[1])).is_err());
        assert!(b.prove_paired(&INST, &atk_claims[0], &atk_claims[1], &desc, [6; 32]).is_err());
        // Nor does the closing take it, with a good proof of the box's leg, in either lane.
        assert!(closing_book().run(&INST, &keys, &atk_child, &[Shown::Bound(&atk_claims[0], &proven), Shown::Left]).is_err());
        assert!(closing_book().run(&INST, &keys, &atk_child, &[Shown::Paired(&atk_claims[0], &proven, &atk_claims[1])]).is_err());

        // Negative: mutated companion account, mutated lamports, nonzero non-native asset, missing companion.
        assert!(b.check_paired(&claims[0], None).is_err());
        let mut wrong_notes = claims[1].clone();
        if let Claim::Leg { ref mut key, .. } = wrong_notes { key[0] ^= 1; }
        assert!(b.check_paired(&claims[0], Some(&wrong_notes)).is_err());
        let mut wrong_asset = claims[1].clone();
        if let Claim::Leg { ref mut moves, .. } = wrong_asset { moves.asset = 7; }
        assert!(b.check_paired(&claims[0], Some(&wrong_asset)).is_err());
        assert!(NoteBox { note: [0x99; 32], ..b }.execute(&INST, &b.address(), 0, 1).is_ok());
        assert!(NoteBox { note: [0x99; 32], ..b }.check_paired(&claims[0], Some(&claims[1])).is_err());
        assert!(NoteBox { lamports: 0, ..b }.execute(&INST, &b.address(), 0, 1).is_err());
    }

    fn hex_of(x: &Root) -> String {
        bytes(x).iter().map(|b| format!("{b:02x}")).collect()
    }

    #[test]
    fn named_invoice_ts_pins_exact_note_box_vk() {
        let path = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dreggference/web/src/lib/named_invoice.ts"));
        let src = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let at = src.find("function boxAddress").expect("boxAddress in named_invoice.ts");
        let after = &src[at..];
        let needle = "const vk = unhex(\"";
        let start = after.find(needle).expect("const vk = unhex(...) in boxAddress") + needle.len();
        let end = after[start..].find('"').expect("closing quote for vk hex") + start;
        let ts_hex = &after[start..end];
        let rust_hex = hex_of(&note_box_vk());
        assert_eq!(ts_hex, rust_hex, "dreggference/web/src/lib/named_invoice.ts boxAddress vk drifted from note_box_vk()");
    }
}
