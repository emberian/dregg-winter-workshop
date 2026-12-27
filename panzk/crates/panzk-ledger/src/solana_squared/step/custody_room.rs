// SPDX-License-Identifier: AGPL-3.0-or-later
//! The room that a custody vault's batches are proved in, and what the emitter of its last proof reads of such a proof.
//!
//! Every room has its own verifier and circuit name. A room changes the padding of a run, never the committee or its threshold.
//! Measure the actual run before choosing a registered shape, including the arena, all active regions and the sponge table.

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

/// A quiet batch of native lamports. Keep the same five seats and four signatures as the full room.
pub const MICRO: Room = Room {
    actions: super::Room { ticks: 1, deposits: 1, transactions: 1, legs: 2, exits: 1, ..NONE },
    tokens_back: 0,
    members: ROOM.members,
    signers: ROOM.signers,
};

/// Two ordinary payments, with space for a tick and for credit to a free address.
pub const SMALL: Room = Room {
    actions: super::Room { ticks: 1, credits: 2, deposits: 2, transactions: 2, legs: 4, exits: 2, ..NONE },
    ..MICRO
};

/// The full room. With one account creation and one draw, `ssq-lastproof-emit` counts 253,136 rows of the 262,144 in the largest plan (`k = 18`). Tokens that stay and tokens that
/// leave take about 5,900 of them however few a batch has, so it has two changes of key and not four. It cannot do without the tokens: anybody can have a mint registered and send some, no batch
/// leaves out an entry, and one that has no room here is an entry past which the vault never settles.
pub const ROOM: Room = Room {
    actions: super::Room {
        ticks: 4, credits: 4, deposits: 4, registers: 4, brings: 2, sends: 2, draws: 1, transactions: 4, exits: 4, legs: 4, several: 4, signed: 1, agreed: 1, floors: 2, members: 5, signers: 3, ..NONE
    },
    tokens_back: 2,
    members: 5,
    signers: 4,
};

/// In ascending order. Span proofs use a different book and do not pad a single run.
pub const ROOMS: [(&str, Room); 3] = [("micro", MICRO), ("small", SMALL), ("large", ROOM)];

/// Pick only among verifiers the vault has registered. The index names the original registration.
pub fn select(counts: &SemTileCounts, registered: &[Room]) -> Result<Option<usize>, StepError> {
    for (_, room) in ROOMS {
        if let Some(i) = registered.iter().position(|r| *r == room) {
            if counts.fits(&room.counts()?) {
                return Ok(Some(i));
            }
        }
    }
    Ok(None)
}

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
        // Opening a new public account (including a bearer payment link) is tag 14.
        // Measuring key registration alone does not reserve that region.
        if self.actions.registers != 0 {
            b.create([1 << 20, 1, 0, 0], None, [1, 0, 0, 0], 0)?;
        }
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
        static COUNTS: [OnceLock<Result<SemTileCounts, StepError>>; ROOMS.len()] = [const { OnceLock::new() }; ROOMS.len()];
        super::super::l1::room_counts(self, &ROOMS, &COUNTS, || Ok(SemTileCounts::of(&self.full()?.run()?)))
    }

    /// What `ssq-lastproof-emit <dir> custody` reads of the room's proofs under `opening`, `(name, text)`.
    pub fn last_wire_files(&self, opening: LastOpening) -> Result<Vec<(&'static str, String)>, StepError> {
        let exec = self.full()?.run()?;
        let counts = SemTileCounts::of(&exec);
        Ok(LastWireProof::of(custody_book(), exec, opening, &counts, [0; 32])?.files()?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn smallest_registered_room_covers_the_whole_run() {
        let batch = MICRO.full().unwrap();
        let statement = batch.statement();
        assert_eq!((statement.consumed_to, statement.exits_count), (1, 1));
        assert_ne!(statement.proved_committee_root, [0; 32]);
        let n = SemTileCounts::of(&batch.run().unwrap());
        assert_eq!(select(&n, &[ROOM, SMALL, MICRO]).unwrap(), Some(2));
        assert_eq!(select(&n, &[ROOM, SMALL]).unwrap(), Some(1));
        assert_eq!(select(&n, &[ROOM]).unwrap(), Some(0));
        assert_eq!(select(&n, &[]).unwrap(), None);
        let mut oversized = n.clone();
        oversized.hash_ops += 1;
        assert_eq!(select(&oversized, &[MICRO]).unwrap(), None);
        assert_eq!(select(&ROOM.counts().unwrap(), &[MICRO, SMALL, ROOM]).unwrap(), Some(2));
    }

    #[test]
    fn custody_room_carries_a_registered_wallet_opening() {
        let mut batch = Batch::new([3; 4], &Ledger::genesis(vec![], &[]).unwrap());
        let vk = Keys::new([6; 32]).vk();
        batch.register(vk).unwrap();
        batch.create(vk, None, [1, 0, 0, 0], 0).unwrap();
        // The draft picker counts the step prefix, before approval and the V3 walks.
        let used = batch.tile_counts().unwrap();
        let fits = |r: Room| {
            let mut cap = r.counts().unwrap();
            cap.activations.truncate(used.activations.len());
            used.fits(&cap)
        };
        assert!(fits(ROOM));
        assert!(!fits(MICRO) && !fits(SMALL));
    }

    #[test]
    fn custody_room_draws_fees_to_settler_and_fits_room() {
        use dsig_solana_wire::bridge_vault::SETTLER;
        let settler = crate::solana_squared::step::settler();
        let drawing = Room {
            actions: super::super::Room { ticks: 1, deposits: 1, transactions: 1, legs: 1, draws: 1, ..NONE },
            tokens_back: 0,
            members: ROOM.members,
            signers: ROOM.signers,
        };
        let batch = drawing.full().unwrap();
        let exec = batch.run().unwrap();
        let counts = SemTileCounts::of(&exec);
        assert!(counts.fits(&ROOM.counts().unwrap()), "custody batch with Step.draw must fit ROOM: {counts:?}");
        assert_eq!(select(&counts, &[MICRO, SMALL]).unwrap(), None, "MICRO/SMALL rooms must not accept a Step.draw batch");
        assert_eq!(select(&counts, &[MICRO, SMALL, ROOM]).unwrap(), Some(2), "drawing batch must select large ROOM with draws=1");

        // Differential check: identical custody batches drawing 0 vs DRAW_FROM (2_000_000) lamports
        // must produce identical SemTileCounts (no value-dependent VM cost), zero Ledger.fees on full draw,
        // exit strictly to SETTLER, and fit ROOM while being rejected by MICRO/SMALL.
        let run_draw = |draw_amt: u64| {
            let (vault, names, fee) = ([0x5b; 32], opening(&[0x5b; 32], [3; 50]), 2_000_000u64);
            let keys = Keys::sizing();
            let holder: Root = [1 << 24, 0, 0, 0];
            let rec = InboxRecordV3 {
                seq: 0, posted_slot: 0, mint: [0; 32], amount: fee, refund_to: [0xb0; 32],
                l2_recipient: wide(&holder)[..32].try_into().unwrap(), kind: 0, decimals: 0, payload_hash: [0; 32], chain: [0; 32],
            };
            let x = crossing_of(&rec);
            let back = root_at(&rec.refund_to, 0).expect("32 bytes");
            let genesis = vec![(holder, Account::Vk(VkAccount { vk: wide(&keys.vk()), floor: None, commitment: wide(&ZERO), port: Vec::new(), nonce: 0 }))];
            let mut b = Batch::new(names.instance(), &Ledger::genesis_of(genesis, &[], &[], &[]).unwrap());
            b.tick();
            b.deposit_back(x.to, x.n, back).unwrap();
            let salt = [7, 0, 0, 0];
            let moves = Moves::lamports(-(fee as i64));
            let tx = tx_of(&salt, &[], std::iter::once(holder));
            let m = b.leg_digest(&tx, &holder, &ZERO, &moves).unwrap();
            let sig = keys.sign_change(0, &m).unwrap();
            b.transaction(&Transaction {
                salt,
                legs: vec![StepLeg { key: holder, commitment: ZERO, moves, auth: Auth::Signed(sig) }],
                exits: vec![],
                writes: vec![],
                fee,
            }).unwrap();
            assert_eq!(b.ledger().fees, fee);
            b.draw(draw_amt).unwrap();
            assert_eq!(b.ledger().fees, fee - draw_amt);
            assert_eq!(b.exits(), &[Crossing::value(settler, draw_amt)]);
            assert_eq!(&wide(&settler)[..32], &SETTLER);
            let closed = Closed::of(b, names, &[]).unwrap();
            let c = Custody::new(closed, vault, vec![rec], [0; 32], 1 << 20).unwrap();
            let (rotation, data, nonce) = ([7; 32], [8; 32], 1);
            let msg = c.signs(rotation, &data, nonce);
            let csig = keys.sign_change(nonce, &msg).unwrap();
            let members = (0..ROOM.members).map(|i| (keys.vk(), (i < ROOM.signers).then(|| csig.clone()))).collect();
            let approved = c.approved(rotation, data, Approval { threshold: ROOM.signers as u64, members, nonce }).unwrap();
            SemTileCounts::of(&approved.run().unwrap())
        };
        let zero_counts = run_draw(0);
        let live_counts = run_draw(2_000_000);
        assert_eq!(zero_counts, live_counts, "non-zero Step.draw must match draw(0) SemTileCounts exactly");
        assert!(live_counts.fits(&ROOM.counts().unwrap()), "live non-zero fee draw custody batch must fit ROOM: {live_counts:?}");
        assert_eq!(select(&live_counts, &[MICRO, SMALL]).unwrap(), None);
        assert_eq!(select(&live_counts, &[MICRO, SMALL, ROOM]).unwrap(), Some(2));
    }
}
