// SPDX-License-Identifier: AGPL-3.0-or-later
//! An account whose lamports can go into one note and nowhere else (Lean `Dreggference.Evm.ShieldedIntentOnboarding.Lands`).
//!
//! Nobody has a key of it. Its initial commitment names the note under a single registered key, so whoever pays the address pays for the note. A maker who
//! has nothing on Solana names it in the invoice of an order ([`super::evm_onboarding`]): a solver's deposit is then for the note alone, and anybody who was told
//! the note's opening lands it, with no word from the maker.
//!
//! A leg moves exactly the note's lamports and the fee out. **That the note is made is not the leg's to say**: the transaction's digest does not tell a payment into
//! notes from one out of them. So the leg asks for the note, the leg of the account of notes says which it made ([`super::fission::Book`]), and a batch
//! where a box asked for a note that the same transaction did not make is refused. Each note made answers one box.
//!
//! A second deposit is for a second note of the same opening. It has another place in the tree and so another nullifier: its owner can spend both.

use super::fission::Book;
use super::shielded_note::{Hash, NoteRecord, bytes};
use super::step::{Root, home_of, wide};
use super::{Digest, LegStatement, NATIVE};
use crate::bushel_host::digest50;

/// One program key for every box. The individual invoice is bound by the initial state.
pub fn note_box_digest() -> Digest {
    digest50(b"solana-squared.vk.note-box/v2", &[])
}

pub fn note_box_vk() -> Root {
    super::step::short(&note_box_digest())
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
}
