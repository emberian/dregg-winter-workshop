// SPDX-License-Identifier: AGPL-3.0-or-later
//! Blocks that more than two thirds of the stake certified (Lean `PanZk.Zkvm.Samasika.Finality`).
//!
//! * **A statement** ([`Final`]) says that a block is the `number`-th one certified, after the statement named `before`. So a statement names its
//!   whole history (Lean `Statement`, `Digest`), and there is one chain of them, or stakers who signed two of one number.
//! * **Who certifies it** ([`certified_with`]): the stakes that the slot lottery uses at the block certified before. Two statements after one
//!   statement are then measured against one table, which is what makes the stakers who signed both more than a third of it (Lean `conflict_convicts`).
//! * **A quorum** ([`quorum`]) is more than two thirds of the table's total, in stake: `2 * total < 3 * signed`. Nothing is rounded.
//! * **A staker signs one statement a number** (Lean `Ruled.once`), after it holds the lock of the block (Lean `SignsLocked`), and for a block that has
//!   the one certified before it (`Ruled.onward`). Two statements of one number with one staker's signature take its bond ([`Final::conflicts`]), as
//!   two blocks for one slot do. Being away costs nothing: a number that gets no quorum is not certified, and the chain goes on by the lottery
//!   (Lean `CertRun.tree`).
//! * **Equal seats** ([`seats`]) are for what must give its holders equal shares, a threshold key or a round's ticket keys: a stake's share of `of`
//!   seats, rounded down (Lean `seat_quorum_is_stake_quorum`, `stake_reaches_seats`, `third_of_stake_third_of_seats`).

//!
//! **On L1** ([`crate::bridge_vault::CERTIFY`]). A vault of the stakers has the last certified statement. It takes the next with its signers' accounts, each of
//! which says what stood behind its staker when the table's epoch began. Statement `n + 1` is of the batch with the number `n`, and that batch settles only as it was certified.
//!
//! * **What is certified** is a block and what it did ([`certified`]). A block's own digest is of orders that are still sealed, and says nothing of
//!   the state after it; L1 knows a batch by its header. So a statement has both.
//! * **A table certifies while its stake is at risk** ([`takes_until`]): up to the epoch [`CERTIFIES`] after it. A stake that left right after the table was
//!   taken down is paid back no sooner than the vault's window after that, so whoever signs a statement that L1 takes, and another of that number, has
//!   its bond there for the whole window (Lean `slashable_while_certifying`). That window is shorter than an epoch, so by the time an account forgets an epoch
//!   nobody can be found liable for its table any more ([`liable_until`]).
//! * **Convicted stake leaves the total** a quorum is measured against, in every table that is kept, with the weight it had there ([`crate::samasika::left_at`]). It signs
//!   nothing more, so the others go on by the same table; and two statements after one still show more than a third of the whole table convicted or signing twice
//!   (Lean `Table.quorums_share_without`, `conflict_costs_a_third`).
//! * **When that time is over** no signature moves the chain of statements. Anybody then has the next one certified by the stakes that these days' slots are drawn
//!   with ([`anew`]). The statement stays what it was, so nobody who signed it has to sign another of its number.

use crate::bridge_vault::{HISTORY, V_LAST_BATCH, V_SEQ, V_STATE, settled_at};
use crate::keccak::Keccak256Oracle;
use crate::samasika::{CERTIFIES, EPOCH_SLOTS, SNAPSHOTS, V_FINAL, V_FINAL_EPOCH, V_RENEWED, drawn_with, epoch_of};

type Key = [u8; 32];

pub const FINAL_TAG: &[u8; 8] = b"SSQFINL1";
pub const CERTIFIED_TAG: &[u8; 8] = b"SSQCBTC1";
pub const FINAL_BYTES: usize = 8 + 32 + 8 + 32 + 8 + 32;

/// The statement that the block of `slot` with the digest `digest` ([`certified`]) is certified, as the
/// `number`-th block after the genesis block, and after the statement whose name is `before`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Final {
    pub instance: Key,
    /// One for the first block certified.
    pub number: u64,
    /// The name of statement `number - 1`; of the genesis ([`Final::genesis`]) for the first.
    pub before: Key,
    pub slot: u64,
    pub digest: Key,
}

impl Final {
    /// What the first statement goes on from: number zero, the genesis block's slot, nothing before it.
    pub fn genesis(instance: Key, digest: Key) -> Self {
        Final { instance, number: 0, before: [0; 32], slot: 0, digest }
    }

    pub fn to_bytes(&self) -> [u8; FINAL_BYTES] {
        let mut b = [0; FINAL_BYTES];
        b[..8].copy_from_slice(FINAL_TAG);
        b[8..40].copy_from_slice(&self.instance);
        b[40..48].copy_from_slice(&self.number.to_le_bytes());
        b[48..80].copy_from_slice(&self.before);
        b[80..88].copy_from_slice(&self.slot.to_le_bytes());
        b[88..].copy_from_slice(&self.digest);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; FINAL_BYTES] = b.try_into().ok()?;
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"));
        (b[..8] == FINAL_TAG[..]).then(|| Final { instance: key(8), number: word(40), before: key(48), slot: word(80), digest: key(88) })
    }

    /// What the next statement names as the one before it: the hash of all of this one, so of its whole history (Lean `Digest.names_one`).
    pub fn name(&self, h: &impl Keccak256Oracle) -> Key {
        h.keccak256(&self.to_bytes())
    }

    /// The statement that certifies the block of `slot` with `digest` after this one. `None` for a block that is not later.
    pub fn then(&self, h: &impl Keccak256Oracle, slot: u64, digest: Key) -> Option<Final> {
        (slot > self.slot).then_some(())?;
        Some(Final { instance: self.instance, number: self.number.checked_add(1)?, before: self.name(h), slot, digest })
    }

    /// Whether `next` goes on from this statement. That its block has this one's among those before it is not seen here: whoever signs has the
    /// chain (Lean `Ruled.onward`).
    pub fn followed_by(&self, h: &impl Keccak256Oracle, next: &Final) -> bool {
        next.instance == self.instance && Some(next.number) == self.number.checked_add(1) && next.before == self.name(h) && next.slot > self.slot
    }

    /// **Two statements of one number** (Lean `Convicted`): whoever signed both loses its bond.
    pub fn conflicts(&self, other: &Final) -> bool {
        self.instance == other.instance && self.number == other.number && self != other
    }
}

/// Alpenglow `< 150 ms` micro-batch Witness `Seal` (`SSQRTFY1`) signed under `SignsOnce` (WAL-before-sign)
/// by `> 2/3` raw unmasked stake (`quorum(signed, left)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AnchorSeal {
    pub vault: Key,
    pub log_seq: u64,
    pub inputs_root: Key,
    pub zoda_da_root: Key,
}

impl AnchorSeal {
    pub fn to_bytes(&self) -> [u8; crate::bridge_vault::ANCHOR_SEAL_BYTES] {
        crate::bridge_vault::anchor_seal_message(&self.vault, self.log_seq, &self.inputs_root, &self.zoda_da_root)
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let (vault, log_seq, inputs_root, zoda_da_root) = crate::bridge_vault::parse_anchor_seal(b)?;
        Some(AnchorSeal { vault, log_seq, inputs_root, zoda_da_root })
    }

    /// Self-proving `DoubleSeal` conflict at `(vault, log_seq)`: honest `SignsOnce` voters never sign conflicting pairs.
    pub fn conflicts(&self, other: &Self) -> bool {
        self.vault == other.vault
            && self.log_seq == other.log_seq
            && (self.inputs_root != other.inputs_root || self.zoda_da_root != other.zoda_da_root)
    }
}

/// What a statement has as its digest: of `block`, what the block's producer signed of it ([`crate::samasika::Block`]), and of `batch`, the digest of the
/// header with which its batch settles on L1. The block's own names the batch while its orders are sealed. L1 knows a batch by its header, so a certificate of the block
/// alone would leave the state after it open. A staker makes that header itself, when it holds the lock and has opened the batch, and then signs.
pub fn certified(h: &impl Keccak256Oracle, block: &Key, batch: &Key) -> Key {
    let mut b = [0; 72];
    b[..8].copy_from_slice(CERTIFIED_TAG);
    b[8..40].copy_from_slice(block);
    b[40..].copy_from_slice(batch);
    h.keccak256(&b)
}

/// The digest of the genesis statement: of the state that the vault begins with.
pub fn genesis_digest(h: &impl Keccak256Oracle, state: &[u8; 50]) -> Key {
    h.keccak256(state)
}

/// The epoch at whose beginning the stakes were as the statement after `before` is certified with them: those the lottery draws with at the
/// slot of the block that `before` certified (Lean `Net.table`).
pub fn certified_with(before: &Final) -> u64 {
    drawn_with(epoch_of(before.slot))
}

// --- What a vault has of it ---

/// Batches that may be certified ahead of the last settled one. The vault keeps as many settled digests at least.
pub const AHEAD: u64 = HISTORY as u64 / 2;

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

/// The last certified statement of the vault at the address `instance`.
pub fn last(vault: &[u8], instance: Key) -> Final {
    let key = |at: usize| vault[at..at + 32].try_into().expect("32 bytes");
    Final { instance, number: word(vault, V_FINAL), before: key(V_FINAL + 8), slot: word(vault, V_FINAL + 40), digest: key(V_FINAL + 48) }
}

/// The epoch whose table certifies the next statement: [`certified_with`] the last, or what [`anew`] made it if that is later.
pub fn table_epoch(vault: &[u8]) -> u64 {
    word(vault, V_FINAL_EPOCH)
}

/// The epoch at whose beginning L1 stops to take certificates by the table of `epoch`.
pub const fn takes_until(epoch: u64) -> u64 {
    epoch.saturating_add(CERTIFIES)
}

fn keep(vault: &mut [u8], f: &Final, epoch: u64) {
    vault[V_FINAL..V_FINAL_EPOCH].copy_from_slice(&f.to_bytes()[40..]);
    vault[V_FINAL_EPOCH..V_FINAL_EPOCH + 8].copy_from_slice(&epoch.to_le_bytes());
}

/// Begin with the genesis block, in a new vault that has its state.
pub fn begin(vault: &mut [u8], h: &impl Keccak256Oracle) {
    let state = vault[V_STATE..V_LAST_BATCH].try_into().expect("a state");
    keep(vault, &Final::genesis([0; 32], genesis_digest(h, state)), 0);
}

/// Whether the vault may take `next` at the slot `now` of the ledger, if a quorum of the table of [`table_epoch`] signed it.
pub fn takes(vault: &[u8], h: &impl Keccak256Oracle, instance: Key, now: u64, next: &Final) -> bool {
    last(vault, instance).followed_by(h, next)
        && next.slot <= now
        && next.number <= word(vault, V_SEQ).saturating_add(AHEAD)
        && epoch_of(now) < takes_until(table_epoch(vault))
}

/// Keep `next`, which a quorum signed, and its digest for the batch it is of.
pub fn take(vault: &mut [u8], next: &Final) {
    let at = settled_at(next.number - 1);
    vault[at..at + 32].copy_from_slice(&next.digest);
    let epoch = certified_with(next).max(table_epoch(vault));
    keep(vault, next, epoch);
}

/// Have the next statement certified by the table that the slot `now` is drawn with, if the time of the one it had is over.
pub fn anew(vault: &mut [u8], now: u64) -> Option<()> {
    (epoch_of(now) >= takes_until(table_epoch(vault))).then_some(())?;
    let epoch = drawn_with(epoch_of(now));
    vault[V_FINAL_EPOCH..V_FINAL_EPOCH + 8].copy_from_slice(&epoch.to_le_bytes());
    let at = renewed_at(epoch);
    let number = word(vault, V_FINAL) + 1;
    vault[at..at + 8].copy_from_slice(&number.to_le_bytes());
    vault[at + 8..at + 16].copy_from_slice(&epoch.to_le_bytes());
    Some(())
}

fn renewed_at(epoch: u64) -> usize {
    V_RENEWED + 16 * (epoch % SNAPSHOTS) as usize
}

/// Whether a statement after `before` is measured by the table of `epoch`: [`certified_with`] it, or a later one that [`anew`] took up at `before` or earlier.
pub fn measured_by(vault: &[u8], before: &Final, epoch: u64) -> bool {
    let (at, with) = (renewed_at(epoch), certified_with(before));
    let number = word(vault, at);
    epoch == with || (epoch > with && (1..=before.number.saturating_add(1)).contains(&number) && word(vault, at + 8) == epoch)
}

/// The last slot of L1 in which a staker may be found to have signed twice by the table of `epoch`: the window after certificates by it are taken. No stake that was in the
/// table is paid back before (Lean `slashable_while_certifying`).
pub fn liable_until(genesis: u64, len: u64, window: u64, epoch: u64) -> u64 {
    genesis.saturating_add(takes_until(epoch).saturating_mul(EPOCH_SLOTS).saturating_mul(len)).saturating_add(window)
}

/// The digest certified for the batch `seq`, which has not settled.
pub fn certified_at(vault: &[u8], seq: u64) -> Option<Key> {
    let at = settled_at(seq);
    (word(vault, V_SEQ)..word(vault, V_FINAL)).contains(&seq).then(|| vault[at..at + 32].try_into().expect("32 bytes"))
}

/// **More than two thirds of the stake** (Lean `Table.Quorum`).
pub fn quorum(signed: u64, total: u64) -> bool {
    2 * u128::from(total) < 3 * u128::from(signed)
}

/// The seats of `stake` when `of` equal seats stand for `total` (Lean `seats`), rounded down: none in an empty table, and no more than `of` for a
/// stake that is in the total.
pub fn seats(of: u64, total: u64, stake: u64) -> u64 {
    if total == 0 { 0 } else { (u128::from(stake.min(total)) * u128::from(of) / u128::from(total)) as u64 }
}

/// The stake of a statement's signers as it is added up: each staker once, in ascending order of its key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tally {
    last: Option<Key>,
    pub signed: u64,
}

impl Tally {
    pub const NONE: Tally = Tally { last: None, signed: 0 };

    /// One signer more, with its stake in the table the statement is certified with. `None` for a staker out of order, so for one counted before.
    pub fn add(self, staker: &Key, stake: u64) -> Option<Tally> {
        if self.last.is_some_and(|k| k >= *staker) {
            return None;
        }
        Some(Tally { last: Some(*staker), signed: self.signed.checked_add(stake)? })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256;
    use crate::samasika::EPOCH_SLOTS;

    const H: HostKeccak256 = HostKeccak256;

    #[test]
    fn a_statement_names_its_history() {
        let g = Final::genesis([1; 32], [2; 32]);
        let a = g.then(&H, 40, [3; 32]).unwrap();
        let b = a.then(&H, 90, [4; 32]).unwrap();
        assert_eq!((a.number, b.number, b.before), (1, 2, a.name(&H)));
        assert_eq!(Final::from_bytes(&b.to_bytes()), Some(b));
        assert!(g.followed_by(&H, &a) && a.followed_by(&H, &b) && !g.followed_by(&H, &b) && !a.followed_by(&H, &a));
        assert!(a.then(&H, 40, [9; 32]).is_none() && a.then(&H, 7, [9; 32]).is_none(), "a block that is not later");
        // Another first block gives every later statement another name, whatever its own block.
        let a2 = g.then(&H, 41, [3; 32]).unwrap();
        let b2 = a2.then(&H, 90, [4; 32]).unwrap();
        assert!((b2.slot, b2.digest) == (b.slot, b.digest) && b2 != b && b2.name(&H) != b.name(&H));
        assert!(!a.followed_by(&H, &b2));
        let mut bytes = b.to_bytes();
        bytes[0] ^= 1;
        assert!(Final::from_bytes(&bytes).is_none() && Final::from_bytes(&b.to_bytes()[1..]).is_none());
        assert!(crate::samasika::Block::from_bytes(&b.to_bytes()[..crate::samasika::BLOCK_BYTES]).is_none(), "no other statement's bytes");
    }

    #[test]
    fn a_digest_is_of_the_block_and_the_batch() {
        let d = certified(&H, &[1; 32], &[2; 32]);
        assert!(d != certified(&H, &[2; 32], &[1; 32]) && d != certified(&H, &[1; 32], &[3; 32]) && d != certified(&H, &[3; 32], &[2; 32]));
        assert_ne!(genesis_digest(&H, &[1; 50]), genesis_digest(&H, &[2; 50]));
    }

    /// Lean `Convicted`: one number, two statements.
    #[test]
    fn two_statements_of_one_number() {
        let g = Final::genesis([1; 32], [2; 32]);
        let a = g.then(&H, 40, [3; 32]).unwrap();
        assert!(!a.conflicts(&a));
        assert!(a.conflicts(&Final { digest: [5; 32], ..a }) && a.conflicts(&Final { slot: 41, ..a }) && a.conflicts(&Final { before: [7; 32], ..a }));
        assert!(!a.conflicts(&Final { number: 2, digest: [5; 32], ..a }) && !a.conflicts(&Final { instance: [9; 32], digest: [5; 32], ..a }));
        // A staker that goes on from what it signed conflicts with nothing it signed.
        let b = a.then(&H, 90, [4; 32]).unwrap();
        assert!(!a.conflicts(&b) && !b.conflicts(&a));
    }

    /// Lean `Table.Quorum`, at the edges; `quorums_share`: two quorums overlap in more than a third.
    #[test]
    fn more_than_two_thirds() {
        assert!(!quorum(2, 3) && quorum(3, 3) && !quorum(66, 99) && quorum(67, 99) && !quorum(6, 9) && quorum(7, 10) && !quorum(0, 0));
        assert!(quorum(u64::MAX, u64::MAX) && !quorum(u64::MAX / 3 * 2, u64::MAX));
        for total in 1..60u64 {
            for a in 0..=total {
                for b in 0..=total {
                    if quorum(a, total) && quorum(b, total) {
                        // Both are of one table, so they share at least `a + b - total`.
                        assert!(3 * (a + b - total) > total, "{a} {b} {total}");
                    }
                }
            }
        }
    }

    /// Lean `seats_floor`, `seat_quorum_is_stake_quorum`, `stake_reaches_seats`, `third_of_stake_third_of_seats`, on tables drawn at random.
    #[test]
    fn seats_are_the_stake_rounded_down() {
        let mut x = 9u64;
        let mut draw = |n: u64| {
            x = x.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            (x >> 33) % n
        };
        let (mut quorums, mut reached) = (0, 0);
        for _ in 0..4_000 {
            let stakes: [u64; 12] = core::array::from_fn(|_| if draw(4) == 0 { 0 } else { 1 + draw(1_000) });
            let behind_nobody = draw(300);
            let total: u64 = stakes.iter().sum::<u64>() + behind_nobody;
            let of = 1 + draw(400);
            let pick: [bool; 12] = core::array::from_fn(|_| draw(3) != 0);
            let stake: u64 = stakes.iter().zip(pick).filter(|x| x.1).map(|x| *x.0).sum();
            let held: u64 = stakes.iter().zip(pick).filter(|x| x.1).map(|x| seats(of, total, *x.0)).sum();
            let holders = pick.iter().filter(|p| **p).count() as u64;
            assert!(u128::from(total) * u128::from(held) <= u128::from(of) * u128::from(stake));
            assert!(stakes.iter().map(|s| seats(of, total, *s)).sum::<u64>() <= of);
            if 2 * of < 3 * held {
                assert!(quorum(stake, total));
                quorums += 1;
            }
            // A threshold of `t` seats is reached by stake whose share of the seats is `t` and one more for each holder.
            let t = 2 * of / 3 + 1;
            if total > 0 && u128::from(total) * u128::from(t + holders) <= u128::from(of) * u128::from(stake) {
                assert!(held >= t);
                reached += 1;
            }
            if 3 * stake <= total {
                assert!(3 * held <= of);
            }
        }
        assert!(quorums > 100 && reached > 20, "{quorums} {reached}");
        assert_eq!((seats(10, 0, 5), seats(0, 9, 5), seats(u64::MAX, u64::MAX, u64::MAX)), (0, 0, u64::MAX));
        assert_eq!((seats(u64::MAX, 1, u64::MAX), seats(7, 3, 9)), (u64::MAX, 7), "a stake above the total has all the seats and no more");
    }

    #[test]
    fn a_signer_counts_once() {
        let t = Tally::NONE.add(&[1; 32], 5).unwrap().add(&[2; 32], 7).unwrap();
        assert_eq!(t.signed, 12);
        assert!(t.add(&[2; 32], 1).is_none() && t.add(&[1; 32], 1).is_none() && t.add(&[3; 32], u64::MAX).is_none());
        assert!(t.add(&[3; 32], 0).is_some());
    }

    /// A vault takes statements one after another, as far ahead as it has places, and settled digests stay beside them.
    #[test]
    fn a_vault_keeps_the_chain() {
        extern crate std;
        use crate::bridge_vault::{VAULT_SPACE, settled_digest};
        let mut v = std::vec![0; VAULT_SPACE];
        v[V_STATE..V_LAST_BATCH].fill(7);
        begin(&mut v, &H);
        let me = [1; 32];
        let mut f = last(&v, me);
        assert_eq!((f, table_epoch(&v)), (Final::genesis(me, genesis_digest(&H, &[7; 50])), 0));
        let batch = |seq: u64| [seq as u8 ^ 0x40; 32];
        let (mut seq, mut slot) = (0u64, 0);
        let settle = |v: &mut [u8], seq: &mut u64| {
            assert_eq!(certified_at(v, *seq), Some(certified(&H, &[*seq as u8; 32], &batch(*seq))));
            v[settled_at(*seq)..settled_at(*seq) + 32].copy_from_slice(&batch(*seq));
            *seq += 1;
            v[V_SEQ..V_SEQ + 8].copy_from_slice(&seq.to_le_bytes());
        };
        for round in 0..600u64 {
            // As far ahead as it may be, then one by one.
            loop {
                slot += 3;
                let next = f.then(&H, slot, certified(&H, &[f.number as u8; 32], &batch(f.number))).unwrap();
                assert!(!takes(&v, &H, me, slot - 1, &next), "a slot to come");
                assert!(!takes(&v, &H, me, slot, &Final { before: [3; 32], ..next }) && !takes(&v, &H, [2; 32], slot, &next));
                if !takes(&v, &H, me, slot, &next) {
                    assert_eq!(f.number, seq + AHEAD);
                    break;
                }
                take(&mut v, &next);
                f = next;
                assert_eq!((last(&v, me), table_epoch(&v)), (next, certified_with(&next)));
            }
            settle(&mut v, &mut seq);
            for s in 0..seq + AHEAD {
                assert_eq!(certified_at(&v, s).is_some(), (seq..f.number).contains(&s), "{s} {round}");
                let kept = settled_digest(&v, s);
                assert!(kept.is_none_or(|d| d == batch(s) && s < seq));
                assert!(kept.is_some() || s >= seq || seq - s > AHEAD);
            }
        }
        while seq < f.number {
            settle(&mut v, &mut seq);
        }
        assert!(certified_at(&v, seq).is_none() && settled_digest(&v, seq - HISTORY as u64) == Some(batch(seq - HISTORY as u64)));
    }

    /// A table certifies up to the third epoch after it; then the time is over for signatures, and the table is of these days.
    #[test]
    fn a_table_has_its_time() {
        extern crate std;
        let mut v = std::vec![0; crate::bridge_vault::VAULT_SPACE];
        begin(&mut v, &H);
        let g = last(&v, [1; 32]);
        let (e, late) = (EPOCH_SLOTS, 7 * EPOCH_SLOTS + 5);
        let a = g.then(&H, 3 * e - 1, [3; 32]).unwrap();
        assert!(takes(&v, &H, [1; 32], 3 * e - 1, &a) && !takes(&v, &H, [1; 32], 3 * e, &a));
        assert!(anew(&mut v, 3 * e - 1).is_none());
        take(&mut v, &a);
        // A block of the last slot of epoch 2, by the table of 1: the whole of epoch 3 is left for the next.
        let b = a.then(&H, 3 * e, [4; 32]).unwrap();
        assert_eq!(table_epoch(&v), 1);
        assert!(takes(&v, &H, [1; 32], 4 * e - 1, &b) && !takes(&v, &H, [1; 32], 4 * e, &b));
        anew(&mut v, late).unwrap();
        assert_eq!((table_epoch(&v), last(&v, [1; 32])), (6, a), "the statement before is the same");
        assert!(takes(&v, &H, [1; 32], late, &b) && anew(&mut v, late).is_none());
        // Two tables measure what follows `a`: that of its own days, and the one taken up there. What comes after goes on by the later one until its own is as late.
        assert_eq!([0, 1, 2, 5, 6, 7].map(|x| measured_by(&v, &a, x)), [false, true, false, false, true, false]);
        assert!(!measured_by(&v, &g, 6), "a table taken up later");
        take(&mut v, &b);
        assert_eq!((certified_with(&b), table_epoch(&v)), (2, 6));
        assert!(measured_by(&v, &b, 6) && measured_by(&v, &b, 2) && !measured_by(&v, &b, 5));
        let c = b.then(&H, 9 * e, [5; 32]).unwrap();
        take(&mut v, &c);
        assert_eq!(table_epoch(&v), 8);
        // Found out in time is before the stake that left first may go, and before any account forgets the epoch.
        for x in 0..9 {
            let begins = 100 + 2 * e * x;
            assert_eq!(liable_until(100, 2, 2 * e - 1, x), crate::samasika::released_after(100, 2, 2 * e - 1, begins));
            assert!(liable_until(100, 2, 2 * e - 1, x) < 100 + 2 * e * (x + SNAPSHOTS));
        }
    }

    /// The table is that of the block certified before, not of the block being certified: two statements after one are measured alike.
    #[test]
    fn the_table_is_the_one_before() {
        let g = Final::genesis([1; 32], [2; 32]);
        let a = g.then(&H, 3 * EPOCH_SLOTS + 5, [3; 32]).unwrap();
        let early = a.then(&H, 3 * EPOCH_SLOTS + 9, [4; 32]).unwrap();
        let late = a.then(&H, 7 * EPOCH_SLOTS, [5; 32]).unwrap();
        assert_eq!((certified_with(&g), certified_with(&a)), (0, 2));
        assert!(early.conflicts(&late));
        assert_eq!((certified_with(&early), certified_with(&late)), (2, 6), "what comes after each is another matter");
    }
}
