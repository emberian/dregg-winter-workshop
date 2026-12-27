// SPDX-License-Identifier: AGPL-3.0-or-later
//! The room that a custody vault's batches are proved in, and what the emitter of its last proof reads of such a proof.
//!
//! A last proof is of one circuit, whose name the vault keeps from its opening on ([`super::custody`]), so there is one room: every batch of the
//! network fits it or is cut until it does. It has every kind of action that a closed batch of keys has, the entries as the vault's records, tokens
//! that stay, that go back and that leave, exits under the vault's tree, and a committee.

use dsig_solana_wire::bridge_vault::InboxRecordV3;

use super::custody::{Approval, Custody, crossing_of, custody_book, opening};
use super::*;
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};

/// How many items of each kind the room has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Room {
    /// The actions. It has no orders: an entry that orders something is lamports for its recipient ([`crossing_of`]).
    pub actions: super::Room,
    /// Entries of tokens that go back, each of which is an exit too.
    pub tokens_back: usize,
    /// Members of the committee that the batch shows, and how many of them sign.
    pub members: usize,
    pub signers: usize,
}

/// The room of every custody network. The rows of its last proof are 261,645 of the 262,144 that the largest plan holds, by what `ssq-lastproof-emit` prints. Tokens that stay and tokens that
/// leave take about 5,900 of them however few a batch has, so it has two changes of key and not four. It cannot do without the tokens: anybody can have a mint registered and send some, no batch
/// leaves out an entry, and one that has no room here is an entry past which the vault never settles.
pub const ROOM: Room = Room {
    actions: super::Room {
        ticks: 4, credits: 4, deposits: 4, registers: 4, brings: 2, sends: 2, transactions: 4, exits: 4, legs: 4, several: 4, signed: 1, agreed: 1, floors: 2, members: 5, signers: 3, ..NONE
    },
    tokens_back: 2,
    members: 5,
    signers: 4,
};

impl Room {
    /// A settlement that fills it.
    pub fn full(&self) -> Result<Custody, StepError> {
        let bad = |_| StepError::Shape("a room of a custody vault");
        let (vault, names, slot) = ([0x5a; 32], opening(&[0x5a; 32], [2; 50]), 1 << 20);
        let mut records: Vec<InboxRecordV3> = Vec::new();
        let bytes = |x: &Root| -> [u8; 32] { wide(x)[..32].try_into().expect("32 bytes") };
        let mut record = |to: &Root, amount: u64, mint: [u8; 32], decimals: u8| {
            let seq = records.len() as u64;
            let r = InboxRecordV3 {
                seq, posted_slot: seq, mint, amount, refund_to: [0xb0; 32], l2_recipient: bytes(to), kind: 0, decimals, payload_hash: [0; 32], chain: [0; 32],
            };
            records.push(r);
            let r = &records[seq as usize];
            (crossing_of(r), root_at(&r.refund_to, 0).expect("32 bytes"))
        };
        let (mut b, shown) = self.actions.fill(&names, &mut |b, to, n, mint| match mint {
            None => {
                let (x, back) = record(&to, n, [0; 32], 0);
                b.deposit_back(x.to, x.n, back)
            }
            Some((mint, decimals)) => {
                let (x, back) = record(&to, n, bytes(&mint), decimals);
                b.tokens(x.to, x.n, back, mint, decimals).map(drop)
            }
        })?;
        for _ in 0..self.tokens_back {
            let mint = [0xcc; 32];
            let (x, back) = record(&[5; 4], 1, mint, 6);
            b.tokens(x.to, x.n, back, root_at(&mint, 0).expect("32 bytes"), 6)?;
        }
        let closed = Closed::of(b, names, &shown).map_err(bad)?;
        let c = Custody::new(closed, vault, records, [0; 32], slot).map_err(bad)?;
        let (keys, rotation, data, nonce) = (Keys::sizing(), [7; 32], [8; 32], 0);
        let m = c.signs(rotation, &data, nonce);
        let signature = keys.sign_change(nonce, &m).ok_or(StepError::Shape("a member's one-time key"))?;
        let members = (0..self.members).map(|i| (keys.vk(), (i < self.signers).then(|| signature.clone()))).collect();
        c.approved(rotation, data, Approval { threshold: self.signers as u64, members, nonce }).map_err(bad)
    }

    /// The counts of every proof in this room.
    pub fn counts(&self) -> Result<SemTileCounts, StepError> {
        Ok(SemTileCounts::of(&self.full()?.run()?))
    }

    /// What `ssq-lastproof-emit <dir> custody` reads of the room's proofs under `opening`, `(name, text)`.
    pub fn last_wire_files(&self, opening: LastOpening) -> Result<Vec<(&'static str, String)>, StepError> {
        let exec = self.full()?.run()?;
        let counts = SemTileCounts::of(&exec);
        Ok(LastWireProof::of(custody_book(), exec, opening, &counts, [0; 32])?.files()?)
    }
}
