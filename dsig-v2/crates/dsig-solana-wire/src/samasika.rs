// SPDX-License-Identifier: AGPL-3.0-or-later
//! What the L1 vault keeps of its ledger's consensus (Lean `PanZk.Zkvm.Samasika`): how far the chain is, who has staked, and
//! what a staker's signature may cost it.
//!
//! * **The tip** ([`Tip`]) is the clock half of Lean's `SamasikaSummary`: blocks, slot, and the counts of the last eleven sub-windows. A batch that
//!   settles names the tip after its blocks. [`Tip::span`] says whether some chain of blocks leads there from the vault's tip, and what
//!   it leaves of the least window density, which nobody has to claim (Lean `Checkpoint.span_exact`).
//! * **A staker** has an account of its own, at `[STAKER_SEED, vault, staker]`: its key for the slot lottery, its `$DREGG`, and the token account
//!   it is paid back to. It bonds, adds, and unbonds whatever other stakers do, and anybody may pay back what waited out its window.
//! * **The table** is the Merkle tree of the active stakes, under the compression the ledger's book has too ([`crate::ledger_run::compress`]): the
//!   leaf of a place is `compress(vrf key, [stake, 0, 0, 0])`, an empty place is zero. The vault has the root and the total now, and as
//!   they were when each of the last [`SNAPSHOTS`] epochs began. Epoch `e` is drawn with the stakes at the beginning of epoch `e - 1`.
//! * **A stake stands behind a staker**, itself unless it names another, whose signature on a certificate counts for all that is behind it
//!   ([`crate::finality`]). What that is, and was when each of the last epochs began, is in that staker's own account. All of it together is never more than the
//!   table's total (Lean `Certify.weights_within_total`).
//! * **Stake that stands behind a staker shares its conviction** for two statements of one number: all that stood behind it in the table by which they are certified is taken
//!   with its own, or a staker with little of its own and much behind it could sign twice for little. Each staker's account says behind whom it stood when each of the last
//!   epochs began ([`Stood`]), so the convicted account needs to say only of which tables ([`Staker::liable`]), and anybody has the rest taken ([`Staker::shares`]).
//! * **Of its own a staker loses its bond on its own signatures alone**: two blocks for one slot, two promises that cannot both be kept, a promise that L1 has seen
//!   broken, two statements of one number, a strip that is not the header's. To be away costs nothing (Lean `offline_or_ddosed_staker_never_slashed`): the next winner of a slot goes on.

use crate::bridge_vault::{HISTORY, V_PLACES, V_STAKED, V_TABLE, V_VACANT, VAULT_LEN, settled_digest};
use crate::ledger_run::{Dg, ZERO, compress};
use dsig_field::binmerkle::{DigestWidth, bin_root_from_path};
use dsig_field::keccak::Digest48;

type Key = [u8; 32];

// --- The tip ---

/// Slots in a sub-window, and in an epoch (Lean `ssqParams`).
pub const SUB_WINDOW_SLOTS: u64 = 1 << 14;
pub const EPOCH_SLOTS: u64 = 63 * SUB_WINDOW_SLOTS;
/// Sub-windows in a window, and the counts kept: a window's and the current sub-window's.
pub const WINDOW: u64 = 10;
pub const COUNTS: usize = 11;
/// No window that ends before this sub-window is measured: the producers are still joining.
pub const MEASURED_FROM: u64 = 21 + WINDOW;
/// The density of a window with a block in every slot.
pub const FULL_DENSITY: u32 = (WINDOW * SUB_WINDOW_SLOTS) as u32;

/// The clock half of a chain's summary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tip {
    /// Blocks of the chain, the genesis block included.
    pub length: u64,
    pub slot: u64,
    /// Blocks in the sub-window of `slot`, then in each of the ten before it.
    pub counts: [u16; COUNTS],
}

pub const TIP_BYTES: usize = 8 + 8 + 2 * COUNTS;

impl Tip {
    /// The genesis block's (Lean `genesis`).
    pub const GENESIS: Tip = {
        let mut counts = [0; COUNTS];
        counts[0] = 1;
        Tip { length: 1, slot: 0, counts }
    };

    pub fn to_bytes(&self) -> [u8; TIP_BYTES] {
        let mut b = [0; TIP_BYTES];
        b[..8].copy_from_slice(&self.length.to_le_bytes());
        b[8..16].copy_from_slice(&self.slot.to_le_bytes());
        for (d, n) in b[16..].as_chunks_mut::<2>().0.iter_mut().zip(self.counts) {
            *d = n.to_le_bytes();
        }
        b
    }

    pub fn from_bytes(b: &[u8; TIP_BYTES]) -> Self {
        let word = |at: usize| u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"));
        Tip { length: word(0), slot: word(8), counts: core::array::from_fn(|i| u16::from_le_bytes([b[16 + 2 * i], b[17 + 2 * i]])) }
    }

    /// The tip with one block more, in `slot`, which is a later one (Lean `stepDensity`).
    pub fn block(&self, slot: u64) -> Option<Tip> {
        if slot <= self.slot {
            return None;
        }
        let on = slot / SUB_WINDOW_SLOTS - self.slot / SUB_WINDOW_SLOTS;
        let mut counts = core::array::from_fn(|i| (i as u64).checked_sub(on).map_or(0, |j| self.counts[j as usize]));
        counts[0] += 1;
        Some(Tip { length: self.length.checked_add(1)?, slot, counts })
    }

    /// What `next` leaves of the least window density `least` of a chain that ends in `self`, if a chain of blocks leads from one to the
    /// other whose counts `next` shows (Lean `Tip.span`): all its blocks are in the last eleven sub-windows, and then every window is known.
    pub fn span(&self, least: u32, next: &Tip) -> Option<u32> {
        let (from, to) = (self.slot / SUB_WINDOW_SLOTS, next.slot / SUB_WINDOW_SLOTS);
        let on = usize::try_from(to.checked_sub(from)?).ok()?;
        let mut blocks = 0;
        for (i, n) in next.counts.iter().enumerate() {
            // The blocks in sub-window `to - i` beyond those that were there, and the slots after the old tip and up to the new one that it has.
            let more = u64::from(n.checked_sub(i.checked_sub(on).map_or(0, |j| self.counts[j]))?);
            let room = to.checked_sub(i as u64).map_or(0, |w| {
                let (first, past) = (w * SUB_WINDOW_SLOTS, (w + 1).saturating_mul(SUB_WINDOW_SLOTS));
                past.min(next.slot.saturating_add(1)).saturating_sub(first.max(self.slot.saturating_add(1)))
            });
            // The last block is the tip's.
            if more > room || (i == 0 && more == 0) {
                return None;
            }
            blocks += more;
        }
        if self.length.checked_add(blocks) != Some(next.length) {
            return None;
        }
        // Blocks in the sub-window `k` after `from` (before it, where `k` is negative).
        let count = |k: i64| {
            let back = |n: i64, c: &[u16; COUNTS]| usize::try_from(n).ok().and_then(|n| c.get(n)).copied();
            back(on as i64 - k, &next.counts).or_else(|| back(-k, &self.counts)).map_or(0, u32::from)
        };
        // The windows that were over on the way and are measured. Where there are more than two windows' worth of them, one of the first lies where no
        // sub-window is counted, which is empty.
        let first = MEASURED_FROM.saturating_sub(from).max(1) as usize;
        Some((first..=on.min(first + 2 * COUNTS)).fold(least, |m, e| m.min((e as i64 - WINDOW as i64..e as i64).map(count).sum())))
    }
}

/// The epoch of a slot.
pub const fn epoch_of(slot: u64) -> u64 {
    slot / EPOCH_SLOTS
}

/// The epoch at whose beginning the stakes were as epoch `epoch` is drawn with them.
pub const fn drawn_with(epoch: u64) -> u64 {
    epoch.saturating_sub(1)
}

/// The slot of the ledger at the slot `now` of L1, whose first is `genesis` and has `len` of L1's. `None` before that.
pub fn slot_at(genesis: u64, len: u64, now: u64) -> Option<u64> {
    now.checked_sub(genesis)?.checked_div(len)
}

/// L1 takes certificates by the table of epoch `e` until epoch `e + CERTIFIES` begins. An epoch is drawn with the table of the one before, and a block of the last slot of
/// an epoch still leaves the whole of the next one for the certificate after it.
pub const CERTIFIES: u64 = 3;

/// The most of L1's slots one of the ledger's may have.
pub const MAX_SLOT_LEN: u64 = 1 << 10;

/// The slot of L1 up to which a stake that leaves the table at `now` stays at risk: the window, from when no epoch is drawn with it any more and L1 takes no
/// certificate by it (Lean `slashable_while_drawn`, `slashable_while_certifying`).
pub fn released_after(genesis: u64, len: u64, window: u64, now: u64) -> u64 {
    let drawn = slot_at(genesis, len, now).map_or(now, |s| genesis.saturating_add((epoch_of(s) + CERTIFIES).saturating_mul(EPOCH_SLOTS).saturating_mul(len)));
    drawn.max(now).saturating_add(window)
}

// --- What the vault has of it, in its account after the digests of its last batches ---

pub const V_TIP: usize = VAULT_LEN + 32 * HISTORY;
/// The least density of a window the chain has completed.
pub const V_DENSITY: usize = V_TIP + TIP_BYTES;
/// How many epochs have begun of which the vault has the table, and the tables of the last [`SNAPSHOTS`]: root and total, epoch `e` at `e % SNAPSHOTS`.
pub const V_EPOCHS: usize = V_DENSITY + 4;
pub const V_SNAPSHOTS: usize = V_EPOCHS + 8;
pub const SNAPSHOTS: u64 = 4;
const SNAPSHOT: usize = 32 + 8;
/// The last certified statement without its tag and instance, and the epoch whose table certifies the next ([`crate::finality`]).
pub const V_FINAL: usize = V_SNAPSHOTS + SNAPSHOTS as usize * SNAPSHOT;
pub const V_FINAL_EPOCH: usize = V_FINAL + 8 + 32 + 8 + 32;
/// When the next statement was last measured by the table of later days, for the last [`SNAPSHOTS`] such tables: one more than the number of the statement before, and the epoch,
/// at `epoch % SNAPSHOTS` ([`crate::finality::anew`]).
pub const V_RENEWED: usize = V_FINAL_EPOCH + 8;
/// Of each table that the vault keeps, the weight in it of the stakers convicted since its epoch began, that of epoch `e` at `e % SNAPSHOTS` ([`left_at`]).
pub const V_CONVICTED: usize = V_RENEWED + 16 * SNAPSHOTS as usize;
pub const VAULT_END: usize = V_CONVICTED + 8 * SNAPSHOTS as usize;

fn word(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().expect("8 bytes"))
}

fn half(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().expect("4 bytes"))
}

fn dg(b: &[u8], at: usize) -> Dg {
    core::array::from_fn(|i| word(b, at + 8 * i))
}

fn put(b: &mut [u8], at: usize, x: &[u8]) {
    b[at..at + x.len()].copy_from_slice(x);
}

/// A table: its root, and the stake in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Table {
    pub root: Dg,
    pub total: u64,
}

pub fn tip(vault: &[u8]) -> Tip {
    Tip::from_bytes(vault[V_TIP..V_DENSITY].try_into().expect("a tip"))
}

pub fn density(vault: &[u8]) -> u32 {
    half(vault, V_DENSITY)
}

pub fn table(vault: &[u8]) -> Table {
    Table { root: dg(vault, V_TABLE), total: word(vault, V_STAKED) }
}

/// The consensus of a new vault.
pub fn begin(vault: &mut [u8]) {
    put(vault, V_TIP, &Tip::GENESIS.to_bytes());
    put(vault, V_DENSITY, &FULL_DENSITY.to_le_bytes());
    put(vault, V_TABLE, &crate::ledger_run::bytes(&EMPTY[LEVELS]));
}

/// Take the table down for the epochs that began since it last changed, at the slot `now` of the ledger: before it changes again.
pub fn begin_epochs(vault: &mut [u8], now: Option<u64>) {
    let Some(now) = now else { return };
    let (begun, t) = (word(vault, V_EPOCHS), table(vault));
    let next = epoch_of(now) + 1;
    for e in begun.max(next.saturating_sub(SNAPSHOTS))..next {
        let at = V_SNAPSHOTS + (e % SNAPSHOTS) as usize * SNAPSHOT;
        put(vault, at, &crate::ledger_run::bytes(&t.root));
        put(vault, at + 32, &t.total.to_le_bytes());
        // Nobody was convicted since that epoch began.
        put(vault, convicted_at(e), &[0; 8]);
    }
    put(vault, V_EPOCHS, &next.max(begun).to_le_bytes());
}

/// The table when epoch `epoch` began, for one that has: the vault has it, or it has not changed since (Lean `snapshot_is_table_at_start`).
pub fn table_at(vault: &[u8], epoch: u64) -> Option<Table> {
    let begun = word(vault, V_EPOCHS);
    if epoch >= begun {
        return Some(table(vault));
    }
    if begun - epoch > SNAPSHOTS {
        return None;
    }
    let at = V_SNAPSHOTS + (epoch % SNAPSHOTS) as usize * SNAPSHOT;
    Some(Table { root: dg(vault, at), total: word(vault, at + 32) })
}

fn convicted_at(epoch: u64) -> usize {
    V_CONVICTED + 8 * (epoch % SNAPSHOTS) as usize
}

/// What a certificate by the table of epoch `epoch` is measured against: its total without the weight that stakers convicted since had in it (Lean `Finality.Table.QuorumWithout`). They sign nothing more, so
/// the others need no later table to go on. The slots of the lottery are drawn with the whole table still ([`table_at`]).
pub fn left_at(vault: &[u8], epoch: u64) -> Option<u64> {
    let total = table_at(vault, epoch)?.total;
    if epoch >= word(vault, V_EPOCHS) { Some(total) } else { total.checked_sub(word(vault, convicted_at(epoch))) }
}

/// Take the weight that `s`, convicted now, had in each table that the vault keeps out of what a quorum is measured against. Once, after the vault and `s` have written down the epochs that began.
pub fn convicted_leaves(vault: &mut [u8], s: &Staker) -> Option<()> {
    let begun = word(vault, V_EPOCHS);
    for e in begun.saturating_sub(SNAPSHOTS)..begun {
        let at = convicted_at(e);
        let out = word(vault, at).checked_add(s.weights[(e % SNAPSHOTS) as usize])?;
        put(vault, at, &out.to_le_bytes());
    }
    Some(())
}

/// Move the active stake by one staker's, from `was` to `is`, and the table to `root`.
pub fn set_table(vault: &mut [u8], root: &Dg, was: u64, is: u64) -> Option<()> {
    let total = word(vault, V_STAKED).checked_sub(was)?.checked_add(is)?;
    put(vault, V_TABLE, &crate::ledger_run::bytes(root));
    put(vault, V_STAKED, &total.to_le_bytes());
    Some(())
}

/// Raw `u64` stake accounting update for `BOND (37)` / `UNBOND (38)` / `SLASH (40)` / `SHARE (69)` in the stripped
/// non-reentrant `vault_node.so` (`0` 20-level page-Merkle climb; `V_TABLE` pins `roster_or_qax_root`).
pub fn set_raw_stake(vault: &mut [u8], roster_or_qax_root: &Dg, was: u64, is: u64) -> Option<u64> {
    let total = word(vault, V_STAKED).checked_sub(was)?.checked_add(is)?;
    put(vault, V_TABLE, &crate::ledger_run::bytes(roster_or_qax_root));
    put(vault, V_STAKED, &total.to_le_bytes());
    Some(total)
}

// --- The table ---

/// Levels of the table, and of the part of it that one account holds.
pub const LEVELS: usize = 20;
pub const PAGE_LEVELS: usize = 5;
pub const PAGES: usize = LEVELS / PAGE_LEVELS;
/// Page `n` of layer `l`, whose leaves are the tops of the pages of layer `l - 1`, or the table's, is at `[PAGE_SEED, vault, l, n]`.
pub const PAGE_SEED: &[u8; 8] = b"SSQTABLE";
const PLACES: usize = 1 << PAGE_LEVELS;
/// The nodes below its top, leaves first, zero where nobody has been; and for each leaf one more than the place given up before it.
const P_VACANT: usize = 8 + 32 * (2 * PLACES - 2);
pub const PAGE_LEN: usize = P_VACANT + 4 * PLACES;

/// The top of an empty tree of each height: zero, then the compression of the last with itself.
pub const EMPTY: [Dg; LEVELS + 1] = include!("samasika/empty.rs");

/// A staker's leaf.
pub fn leaf(vrf: &Dg, stake: u64) -> Dg {
    if stake == 0 { ZERO } else { compress(vrf, &[stake, 0, 0, 0]) }
}

/// The number of the page of layer `layer` that is above `place`.
pub fn page_of(place: u32, layer: usize) -> u32 {
    place >> (PAGE_LEVELS * (layer + 1))
}

/// Put `leaf` at `place`, in the four pages above it: the root.
pub fn set_leaf(pages: &mut [&mut [u8; PAGE_LEN]; PAGES], place: u32, leaf: &Dg) -> Dg {
    let mut node = *leaf;
    for (layer, page) in pages.iter_mut().enumerate() {
        let mut i = place as usize >> (PAGE_LEVELS * layer) & (PLACES - 1);
        let mut first = 0;
        for level in 0..PAGE_LEVELS {
            let at = |i: usize| 8 + 32 * (first + i);
            put(&mut page[..], at(i), &crate::ledger_run::bytes(&node));
            let other = match dg(&page[..], at(i ^ 1)) {
                ZERO => EMPTY[PAGE_LEVELS * layer + level],
                d => d,
            };
            node = if i & 1 == 0 { compress(&node, &other) } else { compress(&other, &node) };
            first += PLACES >> level;
            i >>= 1;
        }
    }
    node
}

/// The place the next staker gets: the last one given up, or a new one.
pub fn next_place(vault: &[u8]) -> Option<u32> {
    match half(vault, V_VACANT) {
        0 => Some(half(vault, V_PLACES)).filter(|n| *n < 1 << LEVELS),
        n => Some(n - 1),
    }
}

fn vacant_at(place: u32) -> usize {
    P_VACANT + 4 * (place as usize & (PLACES - 1))
}

/// Give [`next_place`] away; `page` is the one of layer 0 above it.
pub fn take_place(vault: &mut [u8], page: &mut [u8; PAGE_LEN], place: u32) {
    if half(vault, V_VACANT) == 0 {
        put(vault, V_PLACES, &(place + 1).to_le_bytes());
    } else {
        let before = half(&page[..], vacant_at(place));
        put(vault, V_VACANT, &before.to_le_bytes());
    }
}

/// Take a place back.
pub fn give_up_place(vault: &mut [u8], page: &mut [u8; PAGE_LEN], place: u32) {
    let before = half(vault, V_VACANT);
    put(&mut page[..], vacant_at(place), &before.to_le_bytes());
    put(vault, V_VACANT, &(place + 1).to_le_bytes());
}

// --- A staker ---

pub const STAKER_SEED: &[u8; 8] = b"SSQSTAKE";

/// Behind whom a stake stood when an epoch began: that staker's key, its account's [`Staker::since`], and how much of the stake is not taken since.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Stood {
    pub to: Key,
    pub since: u64,
    pub stake: u64,
}

const STOOD: usize = 32 + 8 + 8;

/// A staker's account.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Staker {
    /// Who signs its blocks and promises, and who bonds and unbonds.
    pub key: Key,
    /// What its wins are drawn with (Lean `vrfPk`).
    pub vrf: Dg,
    /// The token account its stake goes back to, whoever sends the release.
    pub payout: Key,
    /// In the table; and on its way out until after the slot `release`. Both are at risk.
    pub bonded: u64,
    pub unbonding: u64,
    pub release: u64,
    pub place: u32,
    /// Its signatures stay good evidence for good, so it stakes no more with this key and they cost one bond.
    pub convicted: bool,
    /// The slot of L1 this account was made in. One that is made again after the staker left is another, with nothing behind it.
    pub since: u64,
    /// The staker its bonded stake stands behind, and that one's `since`.
    pub to: Key,
    pub to_since: u64,
    /// The bonded stake that stands behind this one, with its own if it is there.
    pub behind: u64,
    /// How many epochs have begun of which this account has the weight, and the weights of the last [`SNAPSHOTS`], as the vault has its tables.
    pub begun: u64,
    pub weights: [u64; SNAPSHOTS as usize],
    /// The epoch in which it was convicted, and the tables, that of epoch `convicted_in - i` at bit `i`, by which it signed two statements of one number.
    pub convicted_in: u64,
    pub liable: u8,
    /// How many epochs have begun of which this account says where its stake stood, and where it did for the last [`SNAPSHOTS`]. Only its owner changes that.
    pub stood_begun: u64,
    pub stood: [Stood; SNAPSHOTS as usize],
}

const S_STOOD: usize = 8 + 3 * 32 + 3 * 8 + 4 + 1 + 8 + 32 + 3 * 8 + 8 * SNAPSHOTS as usize + 8 + 1 + 8;
pub const STAKER_LEN: usize = S_STOOD + STOOD * SNAPSHOTS as usize;

impl Staker {
    pub fn to_bytes(&self) -> [u8; STAKER_LEN] {
        let mut b = [0; STAKER_LEN];
        put(&mut b, 0, STAKER_SEED);
        put(&mut b, 8, &self.key);
        put(&mut b, 40, &crate::ledger_run::bytes(&self.vrf));
        put(&mut b, 72, &self.payout);
        put(&mut b, 104, &self.bonded.to_le_bytes());
        put(&mut b, 112, &self.unbonding.to_le_bytes());
        put(&mut b, 120, &self.release.to_le_bytes());
        put(&mut b, 128, &self.place.to_le_bytes());
        b[132] = self.convicted.into();
        put(&mut b, 133, &self.since.to_le_bytes());
        put(&mut b, 141, &self.to);
        put(&mut b, 173, &self.to_since.to_le_bytes());
        put(&mut b, 181, &self.behind.to_le_bytes());
        put(&mut b, 189, &self.begun.to_le_bytes());
        put(&mut b, 197, &crate::ledger_run::bytes(&self.weights));
        put(&mut b, 229, &self.convicted_in.to_le_bytes());
        b[237] = self.liable;
        put(&mut b, 238, &self.stood_begun.to_le_bytes());
        for (i, s) in self.stood.iter().enumerate() {
            let at = S_STOOD + STOOD * i;
            put(&mut b, at, &s.to);
            put(&mut b, at + 32, &s.since.to_le_bytes());
            put(&mut b, at + 40, &s.stake.to_le_bytes());
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; STAKER_LEN] = b.try_into().ok()?;
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        (b[..8] == STAKER_SEED[..] && b[132] <= 1).then(|| Staker {
            key: key(8),
            vrf: dg(b, 40),
            payout: key(72),
            bonded: word(b, 104),
            unbonding: word(b, 112),
            release: word(b, 120),
            place: half(b, 128),
            convicted: b[132] == 1,
            since: word(b, 133),
            to: key(141),
            to_since: word(b, 173),
            behind: word(b, 181),
            begun: word(b, 189),
            weights: dg(b, 197),
            convicted_in: word(b, 229),
            liable: b[237],
            stood_begun: word(b, 238),
            stood: core::array::from_fn(|i| {
                let at = S_STOOD + STOOD * i;
                Stood { to: key(at), since: word(b, at + 32), stake: word(b, at + 40) }
            }),
        })
    }

    /// A new account, at the slot `now` of L1 and `at` of the ledger: it had no weight when the epochs before began.
    pub fn new(key: Key, place: u32, now: u64, at: Option<u64>) -> Self {
        let begun = at.map_or(0, |s| epoch_of(s) + 1);
        Staker { key, place, since: now, to: key, to_since: now, begun, stood_begun: begun, ..Staker::default() }
    }

    /// What its signature counts for: the stake behind it, while it has a stake of its own to lose.
    pub fn weight(&self) -> u64 {
        if self.convicted || self.bonded == 0 { 0 } else { self.behind }
    }

    /// Take its weight down for the epochs that began since it last changed, as [`begin_epochs`] does the table: before it changes again.
    pub fn begin_epochs(&mut self, now: Option<u64>) {
        let Some(now) = now else { return };
        let next = epoch_of(now) + 1;
        for e in self.begun.max(next.saturating_sub(SNAPSHOTS))..next {
            self.weights[(e % SNAPSHOTS) as usize] = self.weight();
        }
        self.begun = self.begun.max(next);
    }

    /// Its weight when epoch `epoch` began, for one that has. Of one that was convicted since, nothing.
    pub fn weight_at(&self, epoch: u64) -> Option<u64> {
        if self.convicted {
            Some(0)
        } else if epoch >= self.begun {
            Some(self.weight())
        } else {
            (self.begun - epoch <= SNAPSHOTS).then(|| self.weights[(epoch % SNAPSHOTS) as usize])
        }
    }

    /// Whether the stake of `s` is counted behind this one. It is not when this one left since, came back or was convicted: until it is moved it counts for nobody.
    pub fn holds(&self, s: &Staker) -> bool {
        !self.convicted && (self.key, self.since) == (s.to, s.to_since)
    }

    // What a stake owes for whom it stands behind.

    /// Where its stake stands now.
    fn stands(&self) -> Stood {
        Stood { to: self.to, since: self.to_since, stake: self.bonded }
    }

    /// Say where its stake stood for the epochs that began since it last changed: before its owner changes it, and after nothing is owed for what this forgets.
    pub fn begin_standing(&mut self, now: Option<u64>) {
        let Some(now) = now else { return };
        let next = epoch_of(now) + 1;
        for e in self.stood_begun.max(next.saturating_sub(SNAPSHOTS))..next {
            self.stood[(e % SNAPSHOTS) as usize] = self.stands();
        }
        self.stood_begun = self.stood_begun.max(next);
    }

    /// Where its stake stood when epoch `epoch` began, as far back as the account says.
    pub fn stood_at(&self, epoch: u64) -> Option<Stood> {
        if epoch >= self.stood_begun {
            Some(self.stands())
        } else {
            (self.stood_begun - epoch <= SNAPSHOTS).then(|| self.stood[(epoch % SNAPSHOTS) as usize])
        }
    }

    /// The other stakers it stood behind with something, each with its account's `since`, that it may owe for. The same one may come twice.
    pub fn stood_behind(&self) -> impl Iterator<Item = Stood> + '_ {
        core::iter::once(self.stands()).chain(self.stood).filter(|s| s.stake != 0 && s.to != self.key)
    }

    /// Whether the table of `epoch` is one by which it was found to have signed twice.
    pub fn liable_for(&self, epoch: u64) -> bool {
        self.convicted && self.convicted_in.checked_sub(epoch).is_some_and(|i| i < SNAPSHOTS && self.liable >> i & 1 == 1)
    }

    /// Note that it signed two statements by the table of `epoch`, after its conviction is noted. `None` when that is known, or when it had no weight in that table.
    pub fn find_liable(&mut self, epoch: u64) -> Option<()> {
        let i = self.convicted_in.checked_sub(epoch).filter(|i| *i < SNAPSHOTS)?;
        (!self.liable_for(epoch) && self.weights[(epoch % SNAPSHOTS) as usize] != 0).then_some(())?;
        self.liable |= 1 << i;
        Some(())
    }

    /// Convict it, in the slot `now` of the ledger. Its weights stay as they were when the epochs began up to then.
    pub fn convict(&mut self, now: Option<u64>) {
        self.begin_epochs(now);
        (self.convicted, self.convicted_in) = (true, now.map_or(0, epoch_of));
        (self.bonded, self.unbonding) = (0, 0);
    }

    /// What this stake owes for `holder`: the most that stood behind it in one of the tables it is liable for.
    pub fn owes(&self, holder: &Staker) -> u64 {
        let of = |e: u64| self.stood_at(e).filter(|s| holder.liable_for(e) && holder.key != self.key && (s.to, s.since) == (holder.key, holder.since));
        let most = (0..SNAPSHOTS).filter_map(|i| of(holder.convicted_in.checked_sub(i)?)).map(|s| s.stake).max();
        most.unwrap_or(0).min(self.bonded.saturating_add(self.unbonding))
    }

    /// Take what it owes for `holder`, at the slot `now` of L1, from what is in the table first; what is left stays at risk until `until`. The stake that stood elsewhere, or then, is the same
    /// stake: that much less is owed for it. The amount.
    pub fn shares(&mut self, holder: &Staker, until: u64) -> Option<u64> {
        let owed = Some(self.owes(holder)).filter(|n| *n != 0)?;
        self.stood.iter_mut().for_each(|s| s.stake = s.stake.saturating_sub(owed));
        let from_table = owed.min(self.bonded);
        if from_table != 0 {
            self.release = self.release.max(until);
        }
        (self.bonded, self.unbonding) = (self.bonded - from_table, self.unbonding - (owed - from_table));
        Some(owed)
    }

    /// Change what stands behind it by one stake, from `was` to `is`.
    pub fn stand(&mut self, was: u64, is: u64) -> Option<()> {
        self.behind = self.behind.checked_sub(was)?.checked_add(is)?;
        Some(())
    }

    /// All of it that a conviction takes.
    pub fn at_risk(&self) -> Option<u64> {
        self.bonded.checked_add(self.unbonding)
    }

    pub fn leaf(&self) -> Dg {
        leaf(&self.vrf, self.bonded)
    }
}

/// `STAKER_BOND`'s data after the opcode: `$DREGG` to add, the key its wins are drawn with from the next snapshot on, and the staker its stake stands behind from
/// then on.
pub const BOND_DATA: usize = 8 + 32 + 32;

// --- What a staker signs ---

pub const BLOCK_TAG: &[u8; 8] = b"SSQBLOK1";
pub const PRECONF_TAG: &[u8; 8] = b"SSQPREC2";
pub const STRIP_TAG: &[u8; 8] = b"SSQSTRP1";

/// The block with which a slot's winner answers for the slot. Another winner of the slot may have another, and one of them stays outside the chain: that
/// is nobody's fault.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub instance: Key,
    pub slot: u64,
    pub digest: Key,
}

/// The promise that the batch with the digest `digest`, whose last block is in `slot`, settles as number `seq`. Who has seen the committee lock it can
/// make it safely (Lean `BlindSequencing.promise_of_the_lock_is_kept`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Preconf {
    pub instance: Key,
    pub slot: u64,
    pub seq: u64,
    pub digest: Key,
}

/// The statement that leaf `index` of the tree `tree` with the root `root`, one of the three of a header's published data, is `leaf`: what comes with
/// every strip that a staker serves.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Strip {
    pub instance: Key,
    pub slot: u64,
    pub tree: u8,
    pub index: u64,
    pub root: Digest48,
    pub leaf: Digest48,
}

pub const BLOCK_BYTES: usize = 8 + 32 + 8 + 32;
pub const PRECONF_BYTES: usize = BLOCK_BYTES + 8;
pub const STRIP_BYTES: usize = 8 + 32 + 8 + 8 + 8 + 2 * 48;

impl Block {
    pub fn to_bytes(&self) -> [u8; BLOCK_BYTES] {
        let mut b = [0; BLOCK_BYTES];
        put(&mut b, 0, BLOCK_TAG);
        put(&mut b, 8, &self.instance);
        put(&mut b, 40, &self.slot.to_le_bytes());
        put(&mut b, 48, &self.digest);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; BLOCK_BYTES] = b.try_into().ok()?;
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        (b[..8] == BLOCK_TAG[..]).then(|| Block { instance: key(8), slot: word(b, 40), digest: key(48) })
    }

    pub fn conflicts(&self, other: &Block) -> bool {
        self.instance == other.instance && self.slot == other.slot && self.digest != other.digest
    }
}

impl Preconf {
    pub fn to_bytes(&self) -> [u8; PRECONF_BYTES] {
        let mut b = [0; PRECONF_BYTES];
        put(&mut b, 0, PRECONF_TAG);
        put(&mut b, 8, &self.instance);
        put(&mut b, 40, &self.slot.to_le_bytes());
        put(&mut b, 48, &self.seq.to_le_bytes());
        put(&mut b, 56, &self.digest);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; PRECONF_BYTES] = b.try_into().ok()?;
        let key = |at: usize| b[at..at + 32].try_into().expect("32 bytes");
        (b[..8] == PRECONF_TAG[..]).then(|| Preconf { instance: key(8), slot: word(b, 40), seq: word(b, 48), digest: key(56) })
    }

    /// One slot has one block, and one number one batch: two promises of different batches for either cannot both be kept.
    pub fn conflicts(&self, other: &Preconf) -> bool {
        self.instance == other.instance && (self.slot == other.slot || self.seq == other.seq) && self.digest != other.digest
    }

    /// Whether the vault it names, whose account is `vault`, settled another batch at its number (Lean `judge`, `.brokenPreconf`). A batch
    /// that settled in its slot under another number is covered: the promised one then did not settle at its own.
    pub fn broken(&self, vault: &[u8]) -> bool {
        settled_digest(vault, self.seq).is_some_and(|d| d != self.digest)
    }
}

impl Strip {
    pub fn to_bytes(&self) -> [u8; STRIP_BYTES] {
        let mut b = [0; STRIP_BYTES];
        put(&mut b, 0, STRIP_TAG);
        put(&mut b, 8, &self.instance);
        put(&mut b, 40, &self.slot.to_le_bytes());
        put(&mut b, 48, &u64::from(self.tree).to_le_bytes());
        put(&mut b, 56, &self.index.to_le_bytes());
        put(&mut b, 64, &self.root);
        put(&mut b, 112, &self.leaf);
        b
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        let b: &[u8; STRIP_BYTES] = b.try_into().ok()?;
        let tree = u8::try_from(word(b, 48)).ok()?;
        let long = |at: usize| b[at..at + 48].try_into().expect("48 bytes");
        (b[..8] == STRIP_TAG[..] && word(b, 56) < 1 << 56).then(|| Strip {
            instance: b[8..40].try_into().expect("32 bytes"),
            slot: word(b, 40),
            tree,
            index: word(b, 56),
            root: long(64),
            leaf: long(112),
        })
    }

    /// Whether the root has another leaf there: `other`, by the siblings `path` from the leaves up (Lean `judge`, `.strip`).
    pub fn false_by(&self, other: &Digest48, path: &[Digest48]) -> bool {
        other != &self.leaf && bin_root_from_path(DigestWidth::W48, u64::from(self.tree), self.index as usize, *other, path) == Some(self.root)
    }
}

/// The most levels of a tree of published data that a strip is judged under.
pub const MAX_STRIP_PATH: usize = 24;

#[cfg(test)]
mod tests {
    use super::*;
    use crate::bridge_vault::{V_SEQ, VAULT_SPACE, settled_at};
    extern crate std;
    use std::{vec, vec::Vec};

    /// A deterministic stream.
    struct Draw(u64);
    impl Draw {
        fn below(&mut self, n: u64) -> u64 {
            self.0 = self.0.wrapping_mul(0x5851_F42D_4C95_7F2D).wrapping_add(0x1405_7B7E_F767_814F);
            (self.0 >> 33) % n
        }
    }

    /// The density of a chain by its slots alone: the least window, of ten whole sub-windows from 64 on, that was over before the last block's sub-window.
    fn by_history(slots: &[u64]) -> u32 {
        let last = slots.last().unwrap() / SUB_WINDOW_SLOTS;
        let mut counts = vec![0u32; last as usize + 1];
        slots.iter().for_each(|s| counts[(s / SUB_WINDOW_SLOTS) as usize] += 1);
        (MEASURED_FROM..=last).map(|e| counts[(e - WINDOW) as usize..e as usize].iter().sum()).fold(FULL_DENSITY, u32::min)
    }

    /// A span is one block after another, and leaves the density that the whole chain has.
    #[test]
    fn a_span_is_its_blocks() {
        const S: u64 = SUB_WINDOW_SLOTS;
        let mut d = Draw(7);
        let (mut spans, mut long, mut hidden) = (0, 0, 0);
        for _ in 0..120 {
            let (mut slots, mut tip, mut least) = (vec![0], Tip::GENESIS, FULL_DENSITY);
            for _ in 0..40 {
                // From blocks in a row to eleven sub-windows between two.
                let most = [2, S / 7, S, 11 * S, 47 * S][d.below(5) as usize];
                let (mut next, before) = (tip, slots.len());
                for _ in 0..=d.below(60) {
                    let slot = next.slot + 1 + d.below(most);
                    next = next.block(slot).unwrap();
                    slots.push(slot);
                }
                assert_eq!(Tip::from_bytes(&next.to_bytes()), next);
                match tip.span(least, &next) {
                    Some(m) => {
                        assert_eq!(m, by_history(&slots));
                        long += u64::from(next.slot / SUB_WINDOW_SLOTS > tip.slot / SUB_WINDOW_SLOTS + WINDOW);
                        (tip, least, spans) = (next, m, spans + 1);
                    }
                    // Only where blocks are in none of the sub-windows that are counted.
                    None => {
                        assert!(slots[before..].iter().any(|s| s / SUB_WINDOW_SLOTS + WINDOW < next.slot / SUB_WINDOW_SLOTS));
                        slots.truncate(before);
                        hidden += 1;
                    }
                }
                // One block goes on over any gap.
                let slot = tip.slot + 1 + d.below(300 * S);
                let one = tip.block(slot).unwrap();
                slots.push(slot);
                least = tip.span(least, &one).unwrap();
                assert_eq!(least, by_history(&slots));
                tip = one;
            }
        }
        assert!(spans > 1_000 && long > 20 && hidden > 100, "{spans} {long} {hidden}");
    }

    /// What no chain of blocks leads to.
    #[test]
    fn a_span_of_no_blocks() {
        const S: u64 = SUB_WINDOW_SLOTS;
        let tip = Tip::GENESIS.block(3).unwrap().block(S + 6).unwrap();
        let next = tip.block(S + 11).unwrap().block(2 * S + 2).unwrap();
        assert_eq!((tip.counts[..2].to_vec(), next.counts[..3].to_vec()), (vec![1, 2], vec![1, 2, 2]));
        assert!(tip.span(9, &next).is_some());
        let with = |f: &dyn Fn(&mut Tip)| {
            let mut t = next;
            f(&mut t);
            tip.span(9, &t)
        };
        assert!(tip.span(9, &tip).is_none() && next.span(9, &tip).is_none(), "it goes on");
        assert!(with(&|t| t.length += 1).is_none(), "a block that no sub-window counts");
        assert!(with(&|t| t.length -= 1).is_none());
        assert!(with(&|t| (t.length, t.counts[2]) = (t.length + 1, 3)).is_none(), "a block before the tip");
        assert!(with(&|t| (t.length, t.counts[2]) = (t.length - 1, 1)).is_none(), "a block that was, gone");
        assert!(with(&|t| (t.counts[0], t.counts[1]) = (0, 3)).is_none(), "no block in the last slot's sub-window");
        assert!(with(&|t| (t.length, t.counts[0]) = (t.length + 2, 3)).is_some());
        assert!(with(&|t| (t.length, t.counts[0]) = (t.length + 3, 4)).is_none(), "four blocks in three slots");
        assert!(with(&|t| t.slot = u64::MAX).is_none());
    }

    fn zeroed() -> [[u8; PAGE_LEN]; PAGES] {
        [[0; PAGE_LEN]; PAGES]
    }

    #[test]
    fn empty_tops() {
        assert_eq!(EMPTY[0], ZERO);
        for l in 0..LEVELS {
            assert_eq!(EMPTY[l + 1], compress(&EMPTY[l], &EMPTY[l]));
        }
    }

    /// The pages have the tree of all the places, whatever order they are filled in.
    #[test]
    fn the_pages_are_the_tree() {
        let mut d = Draw(3);
        // Places of two pages of layer 0, under one of each other layer.
        let (mut low, [_, mut b, mut c, mut e]) = (vec![[0; PAGE_LEN]; 32], zeroed());
        let mut leaves = vec![ZERO; 1024];
        for n in 0..200 {
            let place = d.below(1024) as u32;
            leaves[place as usize] = if n % 3 == 0 { ZERO } else { leaf(&[n, 1, 2, 3], 1 + n) };
            let a = &mut low[page_of(place, 0) as usize];
            let root = set_leaf(&mut [a, &mut b, &mut c, &mut e], place, &leaves[place as usize]);
            if n % 20 == 0 || n == 199 {
                let mut row = leaves.clone();
                while row.len() > 1 {
                    row = row.as_chunks::<2>().0.iter().map(|[l, r]| compress(l, r)).collect();
                }
                assert_eq!(root, (10..LEVELS).fold(row[0], |x, l| compress(&x, &EMPTY[l])));
            }
        }
    }

    /// A place given up is the next one given, the last first.
    #[test]
    fn places_come_back() {
        let (mut v, mut pages) = (vec![0; VAULT_SPACE], vec![[0; PAGE_LEN]; 3]);
        let mut held = Vec::new();
        let mut d = Draw(11);
        for _ in 0..500 {
            if held.len() < 70 && (held.is_empty() || d.below(2) == 0) {
                let p = next_place(&v).unwrap();
                assert!(!held.contains(&p) && p < 70);
                take_place(&mut v, &mut pages[page_of(p, 0) as usize], p);
                held.push(p);
            } else {
                let p = held.swap_remove(d.below(held.len() as u64) as usize);
                give_up_place(&mut v, &mut pages[page_of(p, 0) as usize], p);
            }
        }
        v[V_VACANT..V_VACANT + 4].fill(0);
        v[V_PLACES..V_PLACES + 4].copy_from_slice(&(1u32 << LEVELS).to_le_bytes());
        assert_eq!(next_place(&v), None);
    }

    /// The table as it was when an epoch began, whenever it changed since.
    #[test]
    fn tables_of_epochs() {
        let mut d = Draw(5);
        let mut v = vec![0; VAULT_SPACE];
        begin(&mut v);
        let (mut at_start, mut now, mut n) = (vec![], 0, 0);
        for _ in 0..200 {
            now += d.below(2 * EPOCH_SLOTS);
            while at_start.len() as u64 <= epoch_of(now) {
                at_start.push(table(&v));
            }
            for (e, t) in at_start.iter().enumerate() {
                let got = table_at(&v, e as u64);
                assert!(got == Some(*t) || (got.is_none() && at_start.len() - e > SNAPSHOTS as usize), "{e} at {now}");
            }
            begin_epochs(&mut v, Some(now));
            n += 1;
            let was = table(&v).total;
            set_table(&mut v, &[n; 4], was, n).unwrap();
        }
    }

    /// Stakers that stake, take out, move, leave, come back and are convicted at random: at the beginning of every epoch their weights are within the
    /// table's total, and each is what stood behind that staker then; and what is left of a table is without the weight in it of whoever was convicted since (Lean
    /// `Certify.weights_within_total`, `weight_at_start`, `convicted_weight`).
    #[test]
    fn weights_of_epochs() {
        const N: usize = 9;
        let mut d = Draw(21);
        let (mut behind_another, mut lost, mut again, mut lighter) = (0, 0, 0, 0);
        for _ in 0..30 {
            let mut v = vec![0; VAULT_SPACE];
            begin(&mut v);
            let mut all: [Option<Staker>; N] = [None; N];
            let mut dead = [false; N];
            // The weights and the total at the beginning of each epoch, by the definition.
            let mut starts: Vec<([u64; N], u64)> = vec![];
            // Of each epoch, the weight of those convicted since it began.
            let mut out: Vec<u64> = vec![];
            let by_definition = |all: &[Option<Staker>; N]| -> ([u64; N], u64) {
                let w = core::array::from_fn(|j| match &all[j] {
                    Some(h) if !h.convicted && h.bonded > 0 => all.iter().flatten().filter(|s| (s.to, s.to_since) == (h.key, h.since)).map(|s| s.bonded).sum(),
                    _ => 0,
                });
                (w, all.iter().flatten().map(|s| s.bonded).sum())
            };
            let mut now = 0;
            for _ in 0..400 {
                now += 1 + if d.below(4) == 0 { d.below(EPOCH_SLOTS * 3 / 2) } else { d.below(1000) };
                while starts.len() as u64 <= epoch_of(now) {
                    starts.push(by_definition(&all));
                    out.push(0);
                }
                let i = d.below(N as u64) as usize;
                if dead[i] {
                    continue;
                }
                let was = all[i].map_or(0, |s| s.bonded);
                let mut me = all[i].unwrap_or_else(|| Staker::new([i as u8; 32], i as u32, now, Some(now)));
                again += u32::from(all[i].is_none() && now > EPOCH_SLOTS);
                let what = d.below(40);
                if what % 3 == 0 && was == 0 && all[i].is_some() {
                    // It has nothing in the table, and goes.
                    all[i] = None;
                    continue;
                }
                let to = if d.below(2) == 0 { i } else { d.below(N as u64) as usize };
                let is = if what < 12 { 0 } else { 10 + d.below(90) };
                me.begin_epochs(Some(now));
                begin_epochs(&mut v, Some(now));
                all[i] = Some(me);
                // Out of where it stood, and into where it says, as the program does it.
                let old = me.to[0] as usize;
                match &mut all[old] {
                    Some(h) if h.holds(&me) => {
                        h.begin_epochs(Some(now));
                        h.stand(was, 0).unwrap();
                    }
                    _ => lost += u32::from(was > 0),
                }
                let s = all[i].as_mut().unwrap();
                s.bonded = is;
                if what == 1 {
                    s.bonded = was;
                    s.convict(Some(now));
                    dead[i] = true;
                    // Its account's, that is: here one may be closed and made again at once, where L1 has it wait until no kept table is of use.
                    let since = all[i].unwrap().since;
                    out.iter_mut().zip(&starts).zip(0..).filter(|(_, e)| since <= e * EPOCH_SLOTS).for_each(|((o, (w, _)), _)| *o += w[i]);
                    convicted_leaves(&mut v, &all[i].unwrap()).unwrap();
                } else {
                    let named = all[to].filter(|h| !h.convicted).map_or(i, |_| to);
                    let since = all[named].unwrap().since;
                    let h = all[named].as_mut().unwrap();
                    h.begin_epochs(Some(now));
                    h.stand(0, is).unwrap();
                    let s = all[i].as_mut().unwrap();
                    (s.to, s.to_since) = ([named as u8; 32], since);
                    behind_another += u32::from(named != i && is > 0);
                }
                set_table(&mut v, &ZERO, was, is).unwrap();
                let (w, total) = by_definition(&all);
                assert_eq!((core::array::from_fn(|j| all[j].map_or(0, |s| s.weight())), table(&v).total), (w, total));
                let begun = starts.len() as u64;
                for e in begun.saturating_sub(CERTIFIES)..begun {
                    let (w, total) = starts[e as usize];
                    assert_eq!((table_at(&v, e).unwrap().total, left_at(&v, e).unwrap()), (total, total - out[e as usize]));
                    lighter += u32::from(out[e as usize] > 0);
                    let got = all.map(|s| s.map_or(0, |s| s.weight_at(e).unwrap()));
                    for (j, (got, w)) in got.iter().zip(w).enumerate() {
                        assert!(*got == w || (*got == 0 && all[j].is_none_or(|s| s.convicted || s.since > e * EPOCH_SLOTS)), "{j} at {e}");
                    }
                    assert!(got.iter().sum::<u64>() <= total);
                }
            }
        }
        assert!(behind_another > 500 && lost > 50 && again > 50 && lighter > 200, "{behind_another} {lost} {again} {lighter}");
    }

    /// Whoever stood behind a staker in a table by which that one signed twice loses what stood there, once, and nobody else anything; whatever was staked, taken out or moved in between, and
    /// however late it is collected (Lean `share_takes_it_all`, `offline_or_ddosed_staker_never_slashed`).
    #[test]
    fn stakes_share_a_conviction() {
        const N: usize = 7;
        const WINDOW_: u64 = EPOCH_SLOTS - 1;
        let mut d = Draw(33);
        let (mut found, mut late, mut twice, mut spared) = (0, 0, 0, 0);
        for _ in 0..1_000 {
            let mut all: [Staker; N] = core::array::from_fn(|i| Staker::new([i as u8; 32], i as u32, 0, None));
            // By the definition: where each stood at the beginning of each epoch, less what was taken since; which are liable; what each lost, and was paid.
            let mut starts: Vec<[(usize, u64); N]> = vec![];
            let mut liable: Vec<(usize, u64)> = vec![];
            let (mut put_in, mut paid, mut lost) = ([0u64; N], [0u64; N], [0u64; N]);
            let mut now = 0;
            let out = |now: u64| released_after(0, 1, WINDOW_, now);
            for _ in 0..60 {
                now += 1 + if d.below(3) == 0 { d.below(EPOCH_SLOTS) } else { d.below(500) };
                while starts.len() as u64 <= epoch_of(now) {
                    starts.push(core::array::from_fn(|i| (all[i].to[0] as usize, all[i].bonded)));
                }
                let (at, i) = (Some(now), d.below(N as u64) as usize);
                if d.below(6) == 0 {
                    // A staker is found to have signed twice by some table that evidence may still be of.
                    let e = d.below(starts.len() as u64);
                    if now <= crate::finality::liable_until(0, 1, WINDOW_, e) {
                        let took = all[i].bonded + all[i].unbonding;
                        if !all[i].convicted {
                            lost[i] += took;
                            let (to, was) = (all[i].to[0] as usize, all[i].bonded);
                            if to != i && !all[to].convicted {
                                all[to].begin_epochs(at);
                                all[to].stand(was, 0).unwrap();
                            } else if to == i {
                                all[i].begin_epochs(at);
                                all[i].stand(was, 0).unwrap();
                            }
                            all[i].convict(at);
                        }
                        if e <= all[i].convicted_in && all[i].find_liable(e).is_some() {
                            twice += u32::from(liable.iter().any(|x| x.0 == i));
                            liable.push((i, e));
                            found += 1;
                        }
                    }
                    continue;
                }
                let owes = |all: &[Staker; N], i: usize| all.iter().map(|h| all[i].owes(h)).max().unwrap();
                // The definition: the most that stood in one liable table and is still to be taken.
                let due = liable.iter().filter(|(h, e)| *h != i && starts[*e as usize][i].0 == *h && !all[i].convicted).map(|(_, e)| starts[*e as usize][i].1).max().unwrap_or(0);
                assert_eq!(owes(&all, i), due, "what stood there is still there, all of it");
                if due > 0 {
                    // Nothing else can be done with it before it is taken.
                    let h = (0..N).find(|h| all[i].owes(&all[*h]) > 0).unwrap();
                    let (holder, was) = (all[h], all[i].bonded);
                    let took = all[i].shares(&holder, out(now)).unwrap();
                    late += u32::from(now > crate::finality::liable_until(0, 1, WINDOW_, holder.convicted_in));
                    let (to, is) = (all[i].to[0] as usize, all[i].bonded);
                    if !all[to].convicted {
                        all[to].begin_epochs(at);
                        all[to].stand(was, is).unwrap();
                    }
                    lost[i] += took;
                    starts.iter_mut().for_each(|s| s[i].1 = s[i].1.saturating_sub(took));
                    continue;
                }
                if all[i].convicted {
                    continue;
                }
                if all[i].unbonding > 0 && now > all[i].release {
                    paid[i] += core::mem::take(&mut all[i].unbonding);
                    continue;
                }
                let to = if d.below(3) == 0 { i } else { d.below(N as u64) as usize };
                let to = if all[to].convicted { i } else { to };
                let (old, was) = (all[i].to[0] as usize, all[i].bonded);
                all[i].begin_standing(at);
                if !all[old].convicted {
                    all[old].begin_epochs(at);
                    all[old].stand(was, 0).unwrap();
                }
                // The weight says that it has a stake: written before that changes.
                all[i].begin_epochs(at);
                if d.below(3) == 0 && was > 0 {
                    let n = 1 + d.below(was);
                    (all[i].bonded, all[i].unbonding, all[i].release) = (was - n, all[i].unbonding + n, out(now));
                } else {
                    let n = 1 + d.below(100);
                    all[i].bonded += n;
                    put_in[i] += n;
                }
                let is = all[i].bonded;
                let since = all[to].since;
                (all[i].to, all[i].to_since) = ([to as u8; 32], since);
                all[to].begin_epochs(at);
                all[to].stand(0, is).unwrap();
            }
            for i in 0..N {
                assert_eq!(all[i].bonded + all[i].unbonding + paid[i] + lost[i], put_in[i]);
                if !all[i].convicted && !liable.iter().any(|(h, e)| starts[*e as usize][i].0 == *h) {
                    assert_eq!(lost[i], 0, "it stood behind nobody that signed twice");
                    spared += 1;
                }
            }
        }
        assert!(found > 300 && late > 20 && twice > 5 && spared > 300, "{found} {late} {twice} {spared}");
    }

    /// Before the genesis nothing is drawn; after it a stake is drawn with until the end of the next epoch.
    #[test]
    fn at_risk_while_drawn() {
        assert_eq!((slot_at(100, 2, 99), slot_at(100, 2, 100), slot_at(100, 2, 105)), (None, Some(0), Some(2)));
        assert_eq!(released_after(100, 2, 50, 99), 149);
        let start = |epoch: u64| 100 + 2 * EPOCH_SLOTS * epoch;
        assert_eq!(released_after(100, 2, 50, 100), start(3) + 50);
        assert_eq!(released_after(100, 2, 50, start(4)), start(7) + 50);
        assert_eq!(released_after(100, 2, 50, start(4) - 1), start(6) + 50);
        for epoch in 0..9 {
            // It left the table at the last moment of epoch `e`, whose own table still had it: so has that which `e + 1` is drawn with, and none later.
            assert_eq!(drawn_with(epoch + 1), epoch);
        }
        assert_eq!(released_after(0, u64::MAX, u64::MAX, u64::MAX), u64::MAX);
    }

    #[test]
    fn statements_and_stakers() {
        let s = Staker {
            key: [1; 32], vrf: [2; 4], payout: [3; 32], bonded: 4, unbonding: 5, release: 6, place: 7, convicted: true,
            since: 8, to: [9; 32], to_since: 10, behind: 11, begun: 12, weights: [13, 14, 15, 16], convicted_in: 17, liable: 9, stood_begun: 18,
            stood: core::array::from_fn(|i| Stood { to: [i as u8; 32], since: 19 + i as u64, stake: 29 + i as u64 }),
        };
        assert_eq!(Staker::from_bytes(&s.to_bytes()), Some(s));
        let b = Block { instance: [1; 32], slot: 2, digest: [3; 32] };
        let p = Preconf { instance: [1; 32], slot: 2, seq: 9, digest: [3; 32] };
        let x = Strip { instance: [1; 32], slot: 2, tree: 0xD0, index: 5, root: [6; 48], leaf: [7; 48] };
        assert_eq!((Block::from_bytes(&b.to_bytes()), Preconf::from_bytes(&p.to_bytes()), Strip::from_bytes(&x.to_bytes())), (Some(b), Some(p), Some(x)));
        assert!(Preconf::from_bytes(&b.to_bytes()).is_none() && Block::from_bytes(&p.to_bytes()).is_none());
        assert!(b.conflicts(&Block { digest: [4; 32], ..b }) && !b.conflicts(&b) && !b.conflicts(&Block { slot: 3, digest: [4; 32], ..b }));
        let other = Preconf { digest: [4; 32], ..p };
        assert!(p.conflicts(&other) && !p.conflicts(&p));
        assert!(p.conflicts(&Preconf { slot: 3, ..other }) && p.conflicts(&Preconf { seq: 8, ..other }));
        assert!(!p.conflicts(&Preconf { slot: 3, seq: 8, ..other }) && !p.conflicts(&Preconf { instance: [2; 32], ..other }));
        // A vault that settled 300 batches, each with the digest of its number.
        let digest = |seq: u64| [seq as u8 ^ (seq >> 8) as u8; 32];
        let mut v = vec![0; VAULT_SPACE];
        for seq in 0..300 {
            assert!(settled_digest(&v, seq).is_none());
            v[settled_at(seq)..settled_at(seq) + 32].copy_from_slice(&digest(seq));
            v[V_SEQ..V_SEQ + 8].copy_from_slice(&(seq + 1).to_le_bytes());
        }
        for seq in [0, 43, 44, 45, 255, 256, 299, 300, u64::MAX] {
            let kept = Preconf { seq, digest: digest(seq), ..p };
            assert!(!kept.broken(&v));
            assert_eq!(Preconf { digest: [9; 32], seq, ..p }.broken(&v), (44..300).contains(&seq), "{seq}");
        }
    }

    /// A strip is false when the root has another leaf there, and only then.
    #[test]
    fn a_false_strip() {
        use dsig_field::binmerkle::{bin_hash_leaf, bin_hash_node};
        let w = DigestWidth::W48;
        let l: Vec<Digest48> = (0..4u8).map(|i| bin_hash_leaf(w, 0xD1, i.into(), &[i; 9])).collect();
        let (a, b) = (bin_hash_node(w, 0xD1, 1, 0, &l[0], &l[1]), bin_hash_node(w, 0xD1, 1, 1, &l[2], &l[3]));
        let root = bin_hash_node(w, 0xD1, 2, 0, &a, &b);
        let s = Strip { instance: [1; 32], slot: 2, tree: 0xD1, index: 2, root, leaf: l[2] };
        assert!(!s.false_by(&l[2], &[l[3], a]));
        assert!(Strip { leaf: l[3], ..s }.false_by(&l[2], &[l[3], a]));
        assert!(!Strip { leaf: l[3], ..s }.false_by(&l[1], &[l[3], a]) && !Strip { leaf: l[3], tree: 0xD0, ..s }.false_by(&l[2], &[l[3], a]));
        assert!(!Strip { leaf: l[3], index: 6, ..s }.false_by(&l[2], &[l[3], a]));
    }
}
