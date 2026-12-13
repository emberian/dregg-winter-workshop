//! George Varghese Hierarchical Cryptographic Clock Wheels (`4 Levels x 64 Slots`, `span = 64^4`).
//!
//! Zero-heap-churn, `O(1)` schedule/lookup, `O(1)` amortized tick advance, whole-bucket `0`-byte
//! eviction, and a `48 B` [`ClockWheelCommit`] Merkle root over all `4 x 64 = 256` bucket digests.
//!
//! # Routing & Exactness (`Dsig.Spine.StatelessGapAndClockWheel`)
//!
//! Every live item carries an expiry tick/era `deadline` satisfying
//! `cursor < deadline < cursor + 64^4` (`1 <= deadline - cursor <= 16,777,215`).
//!
//! - **Level selection (`select_wheel_level_and_slot`):** compute `diff = deadline ^ cursor`.
//!   If `diff >= 64^4` (crossing a `2^24` epoch boundary while strictly `< 64^4` ahead), route to
//!   level `3`; otherwise `level = (63 - diff.leading_zeros()) / 6` in `0..4`.
//! - **Slot index:** `slot = (deadline >> (6 * level)) & 63` in `0..64`.
//! - **History-independence:** at every tick `now < deadline`, a live item resides at the exact
//!   position `select_wheel_level_and_slot(now, deadline)`, enabling `O(1)` bucket lookup/upsert
//!   without any auxiliary index map.
//! - **Cascade & `0`-byte eviction:** advancing `cursor` by 1 cascades level `L ∈ {1, 2, 3}` ONLY
//!   when `cursor % 64^L == 0` (once every `64^L` ticks), lowering every live cascaded item to a
//!   strictly smaller level `L' < L` (at most 3 cascades per item over its entire lifetime), and
//!   resets Level-0 slot `cursor & 63` to an empty bucket (`0` retained payload bytes).
//!
//! # Built-in Payloads
//!
//! Supports arbitrary [`ClockWheelItem`]s plus first-class types for:
//! 1. [`MortalGapBucket`] / [`MortalClockWheel`] (time-bounded `SortedGapTree` nullifiers),
//! 2. [`CoReceiptIntentTimeout`] (expiring `CoReceipt` intents),
//! 3. [`PendingHoleTimeout`] (expiring `PendingHole` obligations),
//! 4. [`EmergencyRevocationEntry`] (1-era wheel-evicted emergency credential revocations).

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest};
use dsig_field::keccak::{DOMAIN_NFT_STATE, turboshake256};

use crate::sorted_gap_nft::{BatchInsertWitness, Digest50, GapNftError, SortedGapTree};
use crate::stateless_gap::{GapWitness, StatelessGapError};

/// Number of hierarchical wheel levels (`L ∈ 0..4`).
pub const CLOCK_WHEEL_LEVELS: usize = 4;
/// Number of slots per wheel level (`2^6 = 64`).
pub const CLOCK_WHEEL_SLOTS: usize = 64;
/// Bit width per wheel level (`log2(64) = 6`).
pub const CLOCK_WHEEL_BITS_PER_LEVEL: u32 = 6;
/// Total horizon span `64^4 = 2^24 = 16,777,216` ticks/eras (`max delta = CLOCK_WHEEL_SPAN - 1`).
pub const CLOCK_WHEEL_SPAN: u64 = 1u64 << (CLOCK_WHEEL_BITS_PER_LEVEL * CLOCK_WHEEL_LEVELS as u32);
/// Total fixed slot count across all levels (`4 * 64 = 256`).
pub const CLOCK_WHEEL_TOTAL_SLOTS: usize = CLOCK_WHEEL_LEVELS * CLOCK_WHEEL_SLOTS;
/// Binary Merkle tree depth over all `256` slots (`6` inside a level + `2` across the 4 levels).
pub const CLOCK_WHEEL_MERKLE_DEPTH: usize = 8;

const BUCKET_EMPTY_TAG: &[u8] = b"CLOCK_BUCKET_EMPTY_V1";
const BUCKET_HASH_TAG: &[u8] = b"CLOCK_BUCKET_HASH_V1";
const WHEEL_NODE_TAG: &[u8] = b"CLOCK_WHEEL_NODE_V1";
const WHEEL_COMMIT_TAG: &[u8] = b"CLOCK_WHEEL_COMMIT_V2";
const ITEM_MORTAL_TAG: &[u8] = b"CLOCK_ITEM_MORTAL_V1";
const ITEM_CORECEIPT_TAG: &[u8] = b"CLOCK_ITEM_CORECEIPT_V1";
const ITEM_HOLE_TAG: &[u8] = b"CLOCK_ITEM_HOLE_V1";
const ITEM_EMERG_REV_TAG: &[u8] = b"CLOCK_ITEM_EMERG_REV_V1";

/// Stride `64^level` of wheel level `level ∈ 0..4`.
#[inline]
pub const fn wheel_level_stride(level: usize) -> u64 {
    1u64 << (CLOCK_WHEEL_BITS_PER_LEVEL * level as u32)
}

/// Errors produced by [`HierarchicalClockWheel`] and [`MortalClockWheel`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ClockWheelError {
    AlreadyExpired { cursor: u64, deadline: u64 },
    HorizonExceeded { cursor: u64, deadline: u64, max_delta: u64 },
    CursorRegression { current: u64, target: u64 },
    CursorOverflow,
    InvalidCoordinates { level: usize, slot: usize },
    GapNft(GapNftError),
    StatelessGap(StatelessGapError),
}

impl From<GapNftError> for ClockWheelError {
    fn from(e: GapNftError) -> Self {
        ClockWheelError::GapNft(e)
    }
}

impl From<StatelessGapError> for ClockWheelError {
    fn from(e: StatelessGapError) -> Self {
        ClockWheelError::StatelessGap(e)
    }
}

/// Exact `O(1)` XOR-MSB hierarchical wheel level & slot selector matching
/// `Dsig.Spine.StatelessGapAndClockWheel.routeWheel` bit-for-bit.
///
/// Valid iff `cursor < deadline` and `deadline - cursor < CLOCK_WHEEL_SPAN`.
#[inline]
pub const fn select_wheel_level_and_slot(
    cursor: u64,
    deadline: u64,
) -> Result<(usize, usize), ClockWheelError> {
    if deadline <= cursor {
        return Err(ClockWheelError::AlreadyExpired { cursor, deadline });
    }
    let delta = deadline - cursor;
    if delta >= CLOCK_WHEEL_SPAN {
        return Err(ClockWheelError::HorizonExceeded {
            cursor,
            deadline,
            max_delta: CLOCK_WHEEL_SPAN - 1,
        });
    }
    let diff = deadline ^ cursor;
    let level = if diff >= CLOCK_WHEEL_SPAN {
        CLOCK_WHEEL_LEVELS - 1
    } else {
        let msb = 63 - diff.leading_zeros();
        (msb / CLOCK_WHEEL_BITS_PER_LEVEL) as usize
    };
    let slot = ((deadline >> (CLOCK_WHEEL_BITS_PER_LEVEL * level as u32)) & 63) as usize;
    Ok((level, slot))
}

fn empty_bucket_digest() -> BinDigest {
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(BUCKET_EMPTY_TAG, DOMAIN_NFT_STATE, &mut out);
    out
}

fn hash_wheel_node(left: &BinDigest, right: &BinDigest) -> BinDigest {
    let mut msg = [0u8; 19 + 2 * BIN_DIGEST_BYTES];
    msg[..19].copy_from_slice(WHEEL_NODE_TAG);
    msg[19..19 + BIN_DIGEST_BYTES].copy_from_slice(left);
    msg[19 + BIN_DIGEST_BYTES..].copy_from_slice(right);
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
    out
}

fn hash_wheel_commit(cursor: u64, slots_root: &BinDigest, live_items: usize) -> BinDigest {
    let mut msg = [0u8; 21 + 8 + BIN_DIGEST_BYTES + 8];
    msg[..21].copy_from_slice(WHEEL_COMMIT_TAG);
    msg[21..29].copy_from_slice(&cursor.to_le_bytes());
    msg[29..29 + BIN_DIGEST_BYTES].copy_from_slice(slots_root);
    msg[29 + BIN_DIGEST_BYTES..].copy_from_slice(&(live_items as u64).to_le_bytes());
    let mut out = [0u8; BIN_DIGEST_BYTES];
    turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
    out
}

/// Smallest tick `t > cursor` at which `(level, slot)` is visited by [`HierarchicalClockWheel::tick`]:
/// `t % 64^level == 0` and `((t >> (6 * level)) & 63) == slot`. Returns `None` on `u64` overflow.
#[inline]
fn next_trigger_for_slot(cursor: u64, level: usize, slot: usize) -> Option<u64> {
    let stride = wheel_level_stride(level);
    let q = (cursor / stride).checked_add(1)?;
    let cur_slot = (q & 63) as usize;
    let delta_slots = ((slot + CLOCK_WHEEL_SLOTS - cur_slot) & 63) as u64;
    q.checked_add(delta_slots)?.checked_mul(stride)
}

/// Trait implemented by items scheduled in [`HierarchicalClockWheel`].
pub trait ClockWheelItem {
    /// Canonical `48 B` cryptographic digest of this item's contents.
    fn item_digest(&self) -> BinDigest;

    /// Resident payload byte estimate for accounting / `0`-byte eviction verification.
    fn payload_bytes(&self) -> usize;
}

/// One scheduled entry inside a clock-wheel bucket.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WheelEntry<T> {
    pub deadline: u64,
    pub payload: T,
}

#[derive(Clone, Debug)]
struct ClockBucket<T> {
    entries: Vec<WheelEntry<T>>,
    /// Cached per-entry `item_digest()` parallel to `entries`, avoiding `O(k)` re-hashing on every
    /// insert or cascade.
    item_digests: Vec<BinDigest>,
    digest: BinDigest,
}

impl<T: ClockWheelItem> ClockBucket<T> {
    fn new(empty_dig: BinDigest) -> Self {
        Self { entries: Vec::new(), item_digests: Vec::new(), digest: empty_dig }
    }

    #[inline]
    fn push_with_digest(&mut self, entry: WheelEntry<T>, item_dig: BinDigest) {
        self.entries.push(entry);
        self.item_digests.push(item_dig);
    }

    fn recompute_digest(&mut self, level: usize, slot: usize, empty_dig: BinDigest) {
        if self.entries.is_empty() {
            self.digest = empty_dig;
            return;
        }
        // Order-independent canonical bucket digest: sort cached `(deadline, item_digest)` pairs.
        let mut keys: Vec<(u64, BinDigest)> = self
            .entries
            .iter()
            .zip(self.item_digests.iter())
            .map(|(e, &dig)| (e.deadline, dig))
            .collect();
        keys.sort_unstable();

        let mut msg = Vec::with_capacity(
            BUCKET_HASH_TAG.len() + 1 + 1 + 8 + keys.len() * (8 + BIN_DIGEST_BYTES),
        );
        msg.extend_from_slice(BUCKET_HASH_TAG);
        msg.push(level as u8);
        msg.push(slot as u8);
        msg.extend_from_slice(&(keys.len() as u64).to_le_bytes());
        for (dl, dig) in keys {
            msg.extend_from_slice(&dl.to_le_bytes());
            msg.extend_from_slice(&dig);
        }
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        self.digest = out;
    }

    fn take_and_reset(&mut self, empty_dig: BinDigest) -> Vec<WheelEntry<T>> {
        self.digest = empty_dig;
        self.item_digests.clear();
        core::mem::take(&mut self.entries)
    }

    fn take_with_digests_and_reset(&mut self, empty_dig: BinDigest) -> (Vec<WheelEntry<T>>, Vec<BinDigest>) {
        self.digest = empty_dig;
        (core::mem::take(&mut self.entries), core::mem::take(&mut self.item_digests))
    }

    fn payload_bytes(&self) -> usize {
        self.entries.iter().map(|e| e.payload.payload_bytes()).sum()
    }
}

/// Compact `48 B` cryptographic commitment to the entire `4 x 64` [`HierarchicalClockWheel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockWheelCommit {
    pub cursor: u64,
    /// Single `48 B` consensus root binding `(cursor, slots_root, live_items)`.
    pub root: BinDigest,
    /// `48 B` binary Merkle root over all `4 x 64 = 256` slot bucket digests.
    pub slots_root: BinDigest,
    /// Authenticated count of live items across all `256` buckets (bound into `root`).
    pub live_items: usize,
}

/// Depth-8 Merkle authentication proof (`384 B` of siblings) authenticating one `(level, slot)`
/// bucket digest against a [`ClockWheelCommit`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockWheelSlotProof {
    pub level: usize,
    pub slot: usize,
    pub bucket_digest: BinDigest,
    pub siblings: [BinDigest; CLOCK_WHEEL_MERKLE_DEPTH],
}

impl ClockWheelSlotProof {
    /// Verify this bucket proof against `commit` in `O(1)` (`8` hashes), authenticating `cursor`,
    /// `slots_root`, AND `live_items`.
    pub fn verify(&self, commit: &ClockWheelCommit) -> bool {
        if self.level >= CLOCK_WHEEL_LEVELS || self.slot >= CLOCK_WHEEL_SLOTS {
            return false;
        }
        let mut idx = (self.level << 6) | self.slot;
        let mut cur = self.bucket_digest;
        for sib in &self.siblings {
            cur = if (idx & 1) == 1 {
                hash_wheel_node(sib, &cur)
            } else {
                hash_wheel_node(&cur, sib)
            };
            idx >>= 1;
        }
        cur == commit.slots_root
            && hash_wheel_commit(commit.cursor, &cur, commit.live_items) == commit.root
    }
}

/// Result of advancing the clock wheel by one tick (`cursor -> cursor + 1`).
#[derive(Clone, Debug)]
pub struct TickOutcome<T> {
    pub new_cursor: u64,
    /// All items whose `deadline == new_cursor` (evicted to `0` retained bytes in the wheel).
    pub evicted: Vec<WheelEntry<T>>,
    /// Number of items cascaded down from higher levels (`L ∈ 1..4`) during this tick.
    pub cascaded_items: usize,
    /// Highest level cascaded on this tick (`0` = no higher cascade, `1..=3` = level cascaded).
    pub highest_cascade_level: usize,
}

/// Fixed-topology `4 x 64` Merkle tree over the `256` bucket digests (`512` nodes = `24 KiB`, zero
/// heap allocation on updates).
#[derive(Clone, Debug)]
struct WheelMerkle256 {
    /// 1-indexed binary heap layout (`nodes[256 + (level << 6) + slot]` are the 256 leaves;
    /// `nodes[1]` is the `slots_root`).
    nodes: Box<[BinDigest; 512]>,
}

impl WheelMerkle256 {
    fn new(empty_dig: BinDigest) -> Self {
        let mut nodes: Box<[BinDigest; 512]> = vec![empty_dig; 512]
            .into_boxed_slice()
            .try_into()
            .expect("fixed 512 Merkle nodes");
        for i in (1..256).rev() {
            nodes[i] = hash_wheel_node(&nodes[2 * i], &nodes[2 * i + 1]);
        }
        Self { nodes }
    }

    #[inline]
    fn root(&self) -> BinDigest {
        self.nodes[1]
    }

    #[inline]
    fn leaf_index(level: usize, slot: usize) -> usize {
        256 + ((level << 6) | slot)
    }

    fn set_slot_digest(&mut self, level: usize, slot: usize, digest: BinDigest) {
        let mut idx = Self::leaf_index(level, slot);
        if self.nodes[idx] == digest {
            return;
        }
        self.nodes[idx] = digest;
        while idx > 1 {
            let parent = idx >> 1;
            self.nodes[parent] = hash_wheel_node(&self.nodes[2 * parent], &self.nodes[2 * parent + 1]);
            idx = parent;
        }
    }

    fn proof(&self, level: usize, slot: usize) -> ClockWheelSlotProof {
        let mut idx = Self::leaf_index(level, slot);
        let bucket_digest = self.nodes[idx];
        let mut siblings = [[0u8; BIN_DIGEST_BYTES]; CLOCK_WHEEL_MERKLE_DEPTH];
        for sib in &mut siblings {
            *sib = self.nodes[idx ^ 1];
            idx >>= 1;
        }
        ClockWheelSlotProof { level, slot, bucket_digest, siblings }
    }
}

/// General, zero-heap-churn **4-level × 64-slot George Varghese Hierarchical Cryptographic Clock
/// Wheel** (`span = 64^4 = 16,777,216` ticks/eras).
#[derive(Clone, Debug)]
pub struct HierarchicalClockWheel<T: ClockWheelItem> {
    cursor: u64,
    empty_dig: BinDigest,
    buckets: Box<[[ClockBucket<T>; CLOCK_WHEEL_SLOTS]; CLOCK_WHEEL_LEVELS]>,
    merkle: WheelMerkle256,
    live_items: usize,
    total_cascades: u64,
    total_evictions: u64,
}

impl<T: ClockWheelItem> HierarchicalClockWheel<T> {
    /// Construct a fresh clock wheel positioned at `start_cursor`.
    pub fn new(start_cursor: u64) -> Self {
        let empty_dig = empty_bucket_digest();
        let make_level = || -> [ClockBucket<T>; CLOCK_WHEEL_SLOTS] {
            core::array::from_fn(|_| ClockBucket::new(empty_dig))
        };
        let buckets = Box::new([make_level(), make_level(), make_level(), make_level()]);
        let merkle = WheelMerkle256::new(empty_dig);
        Self {
            cursor: start_cursor,
            empty_dig,
            buckets,
            merkle,
            live_items: 0,
            total_cascades: 0,
            total_evictions: 0,
        }
    }

    #[inline]
    pub fn cursor(&self) -> u64 {
        self.cursor
    }

    #[inline]
    pub fn live_items(&self) -> usize {
        self.live_items
    }

    #[inline]
    pub fn total_cascades(&self) -> u64 {
        self.total_cascades
    }

    #[inline]
    pub fn total_evictions(&self) -> u64 {
        self.total_evictions
    }

    /// Canonical `48 B` commitment over the wheel cursor, all `4 x 64` bucket digests, and
    /// `live_items`.
    #[inline]
    pub fn commit(&self) -> ClockWheelCommit {
        let slots_root = self.merkle.root();
        ClockWheelCommit {
            cursor: self.cursor,
            root: hash_wheel_commit(self.cursor, &slots_root, self.live_items),
            slots_root,
            live_items: self.live_items,
        }
    }

    /// Exact `48 B` commitment root (`self.commit().root`).
    #[inline]
    pub fn commit_root(&self) -> BinDigest {
        self.commit().root
    }

    /// Generate a depth-8 Merkle proof authenticating `(level, slot)`'s bucket digest against
    /// [`Self::commit`].
    pub fn slot_proof(&self, level: usize, slot: usize) -> Result<ClockWheelSlotProof, ClockWheelError> {
        if level >= CLOCK_WHEEL_LEVELS || slot >= CLOCK_WHEEL_SLOTS {
            return Err(ClockWheelError::InvalidCoordinates { level, slot });
        }
        Ok(self.merkle.proof(level, slot))
    }

    /// Total payload bytes across all currently live buckets.
    pub fn live_payload_bytes(&self) -> usize {
        self.buckets
            .iter()
            .flat_map(|lvl| lvl.iter())
            .map(ClockBucket::payload_bytes)
            .sum()
    }

    /// Total payload bytes retained for expired items (`deadline <= cursor`). Always `0`!
    pub fn expired_retained_bytes(&self) -> usize {
        let now = self.cursor;
        self.buckets
            .iter()
            .flat_map(|lvl| lvl.iter())
            .flat_map(|b| b.entries.iter())
            .filter(|e| e.deadline <= now)
            .map(|e| e.payload.payload_bytes())
            .sum()
    }

    /// Inspect all entries currently residing in the bucket for `deadline` in `O(1)`.
    pub fn entries_for_deadline(&self, deadline: u64) -> Result<&[WheelEntry<T>], ClockWheelError> {
        let (level, slot) = select_wheel_level_and_slot(self.cursor, deadline)?;
        Ok(&self.buckets[level][slot].entries)
    }

    /// Iterate over every currently live [`WheelEntry`] across all `4 x 64` buckets.
    pub fn iter_live_entries(&self) -> impl Iterator<Item = &WheelEntry<T>> {
        self.buckets
            .iter()
            .flat_map(|lvl| lvl.iter())
            .flat_map(|b| b.entries.iter())
    }

    /// **`O(1)` Schedule / Insert** via XOR-MSB wheel level selection + `O(1)` 8-hash Merkle update.
    pub fn schedule(&mut self, deadline: u64, payload: T) -> Result<(usize, usize), ClockWheelError> {
        let (level, slot) = select_wheel_level_and_slot(self.cursor, deadline)?;
        let item_dig = payload.item_digest();
        let bucket = &mut self.buckets[level][slot];
        bucket.push_with_digest(WheelEntry { deadline, payload }, item_dig);
        bucket.recompute_digest(level, slot, self.empty_dig);
        let dig = bucket.digest;
        self.merkle.set_slot_digest(level, slot, dig);
        self.live_items += 1;
        Ok((level, slot))
    }

    /// **100% Transactional `O(1)` Upsert** in the unique `(level, slot)` for `deadline`:
    /// if an existing entry matches `matcher`, runs `updater` on a staged clone and commits it
    /// **only** on `Ok`; otherwise creates and updates a fresh payload and inserts it only on `Ok`.
    /// On `Err`, live payload, bucket digest, Merkle root, and `live_items` remain bit-for-bit
    /// unchanged.
    pub fn upsert<R, E, M, C, U>(
        &mut self,
        deadline: u64,
        matcher: M,
        creator: C,
        updater: U,
    ) -> Result<R, E>
    where
        T: Clone,
        E: From<ClockWheelError>,
        M: Fn(&WheelEntry<T>) -> bool,
        C: FnOnce() -> Result<T, E>,
        U: FnOnce(&mut T) -> Result<R, E>,
    {
        let (level, slot) = select_wheel_level_and_slot(self.cursor, deadline)?;
        let bucket = &mut self.buckets[level][slot];
        let result = if let Some(pos) = bucket.entries.iter().position(&matcher) {
            let mut staged = bucket.entries[pos].payload.clone();
            let res = updater(&mut staged)?;
            let new_dig = staged.item_digest();
            bucket.entries[pos].payload = staged;
            bucket.item_digests[pos] = new_dig;
            res
        } else {
            let mut fresh = creator()?;
            let res = updater(&mut fresh)?;
            let new_dig = fresh.item_digest();
            bucket.push_with_digest(WheelEntry { deadline, payload: fresh }, new_dig);
            self.live_items += 1;
            res
        };
        bucket.recompute_digest(level, slot, self.empty_dig);
        let dig = bucket.digest;
        self.merkle.set_slot_digest(level, slot, dig);
        Ok(result)
    }

    /// **`O(1)` Amortized Tick Advance (`cursor -> cursor + 1`) & Whole-Bucket `0`-Byte Eviction:**
    ///
    /// - Cascades higher level `L ∈ {3, 2, 1}` ONLY when `new_cursor % 64^L == 0`;
    /// - Groups cascaded items by destination bucket and recomputes each affected destination
    ///   bucket's digest and Merkle path **once** (`O(k log k)` instead of `O(k^2 log k)`);
    /// - Evicts all items with `deadline == new_cursor` and resets Level-0 slot `new_cursor & 63`
    ///   to `0` bytes!
    pub fn tick(&mut self) -> Result<TickOutcome<T>, ClockWheelError> {
        let new_cursor = self.cursor.checked_add(1).ok_or(ClockWheelError::CursorOverflow)?;
        self.cursor = new_cursor;

        let mut evicted = Vec::new();
        let mut cascaded_items = 0usize;
        let mut highest_cascade_level = 0usize;
        let mut dirty_flags = [[false; CLOCK_WHEEL_SLOTS]; CLOCK_WHEEL_LEVELS];
        let mut dirty_coords: Vec<(usize, usize)> = Vec::new();

        // Cascade from highest triggered level down to level 1 (only when `new_cursor % 64^L == 0`).
        for level in (1..CLOCK_WHEEL_LEVELS).rev() {
            let stride = wheel_level_stride(level);
            if new_cursor % stride == 0 {
                if highest_cascade_level == 0 {
                    highest_cascade_level = level;
                }
                let slot = ((new_cursor >> (CLOCK_WHEEL_BITS_PER_LEVEL * level as u32)) & 63) as usize;
                let (drained_entries, drained_digests) =
                    self.buckets[level][slot].take_with_digests_and_reset(self.empty_dig);
                if !drained_entries.is_empty() {
                    self.merkle.set_slot_digest(level, slot, self.empty_dig);
                    for (entry, item_dig) in drained_entries.into_iter().zip(drained_digests.into_iter()) {
                        if entry.deadline <= new_cursor {
                            self.live_items -= 1;
                            self.total_evictions += 1;
                            evicted.push(entry);
                        } else {
                            let (dst_lvl, dst_slot) =
                                select_wheel_level_and_slot(new_cursor, entry.deadline)?;
                            debug_assert!(
                                dst_lvl < level,
                                "cascaded item must move to a strictly lower wheel level"
                            );
                            self.buckets[dst_lvl][dst_slot].push_with_digest(entry, item_dig);
                            if !dirty_flags[dst_lvl][dst_slot] {
                                dirty_flags[dst_lvl][dst_slot] = true;
                                dirty_coords.push((dst_lvl, dst_slot));
                            }
                            cascaded_items += 1;
                            self.total_cascades += 1;
                        }
                    }
                }
            }
        }

        // Recompute each cascaded destination bucket's digest and Merkle path once!
        for (dst_lvl, dst_slot) in dirty_coords {
            let dst = &mut self.buckets[dst_lvl][dst_slot];
            dst.recompute_digest(dst_lvl, dst_slot, self.empty_dig);
            let dig = dst.digest;
            self.merkle.set_slot_digest(dst_lvl, dst_slot, dig);
        }

        // Whole-bucket `O(1)` Level-0 eviction to `0` bytes!
        let l0_slot = (new_cursor & 63) as usize;
        let l0_drained = self.buckets[0][l0_slot].take_and_reset(self.empty_dig);
        if !l0_drained.is_empty() {
            self.merkle.set_slot_digest(0, l0_slot, self.empty_dig);
            for entry in l0_drained {
                debug_assert!(entry.deadline <= new_cursor, "live item must never be evicted early");
                self.live_items -= 1;
                self.total_evictions += 1;
                evicted.push(entry);
            }
        }

        Ok(TickOutcome {
            new_cursor,
            evicted,
            cascaded_items,
            highest_cascade_level,
        })
    }

    /// Find the smallest tick `t > self.cursor` at which any non-empty bucket triggers a cascade
    /// or Level-0 eviction.
    fn next_non_empty_trigger(&self) -> Option<u64> {
        let mut best: Option<u64> = None;
        for level in 0..CLOCK_WHEEL_LEVELS {
            for slot in 0..CLOCK_WHEEL_SLOTS {
                if !self.buckets[level][slot].entries.is_empty() {
                    if let Some(t) = next_trigger_for_slot(self.cursor, level, slot) {
                        best = Some(match best {
                            Some(cur) => cur.min(t),
                            None => t,
                        });
                    }
                }
            }
        }
        best
    }

    /// Monotonically advance `cursor` to `target_cursor`, returning all evicted items.
    ///
    /// - If `live_items == 0`, advances in `O(1)` (zero tick iterations even across `2^24 - 1` ticks);
    /// - If `target_cursor - cursor >= CLOCK_WHEEL_SPAN`, wipes all `256` slots in `O(1)` (`256` ops);
    /// - Otherwise fast-skips empty spans directly between non-empty cascade/eviction triggers,
    ///   producing bit-for-bit identical state, evictions, and cascade counts to single-stepping!
    pub fn advance_to(&mut self, target_cursor: u64) -> Result<Vec<WheelEntry<T>>, ClockWheelError> {
        if target_cursor < self.cursor {
            return Err(ClockWheelError::CursorRegression {
                current: self.cursor,
                target: target_cursor,
            });
        }
        if target_cursor == self.cursor {
            return Ok(Vec::new());
        }
        if self.live_items == 0 {
            self.cursor = target_cursor;
            return Ok(Vec::new());
        }
        let mut all_evicted = Vec::new();
        if target_cursor - self.cursor >= CLOCK_WHEEL_SPAN {
            // Every previously live item had `deadline < self.cursor + CLOCK_WHEEL_SPAN <= target_cursor`.
            self.cursor = target_cursor;
            for level in 0..CLOCK_WHEEL_LEVELS {
                for slot in 0..CLOCK_WHEEL_SLOTS {
                    let drained = self.buckets[level][slot].take_and_reset(self.empty_dig);
                    if !drained.is_empty() {
                        self.merkle.set_slot_digest(level, slot, self.empty_dig);
                        self.live_items -= drained.len();
                        self.total_evictions += drained.len() as u64;
                        all_evicted.extend(drained);
                    }
                }
            }
            return Ok(all_evicted);
        }
        while self.cursor < target_cursor {
            match self.next_non_empty_trigger() {
                Some(next_t) if next_t <= target_cursor => {
                    // Every tick in `(self.cursor, next_t)` hits only empty slots across all levels.
                    self.cursor = next_t - 1;
                    let outcome = self.tick()?;
                    all_evicted.extend(outcome.evicted);
                }
                _ => {
                    self.cursor = target_cursor;
                    break;
                }
            }
        }
        Ok(all_evicted)
    }
}

// ------------------------------------------------------------------------------------------------
// First-Class Clock-Wheel Payloads
// ------------------------------------------------------------------------------------------------

/// Time-bounded [`SortedGapTree`] nullifier bucket evicted to `0` bytes when `cursor` reaches
/// `expiry_era`.
#[derive(Clone, Debug)]
pub struct MortalGapBucket {
    pub expiry_era: u64,
    pub tree: SortedGapTree,
    pub seq: u64,
}

impl MortalGapBucket {
    pub fn new(expiry_era: u64, depth: usize) -> Result<Self, GapNftError> {
        Ok(Self { expiry_era, tree: SortedGapTree::new(depth)?, seq: 0 })
    }

    pub fn insert_batch(&mut self, sorted_nfs: &[Digest50]) -> Result<BatchInsertWitness, GapNftError> {
        let wit = self.tree.apply_batch(sorted_nfs)?;
        self.seq += sorted_nfs.len() as u64;
        Ok(wit)
    }

    pub fn contains_nullifier(&self, nf: &Digest50) -> bool {
        self.tree.contains_nullifier(nf)
    }

    pub fn witness_non_membership(&self, nf: &Digest50) -> Result<GapWitness, StatelessGapError> {
        GapWitness::from_tree(&self.tree, nf, self.seq)
    }
}

impl ClockWheelItem for MortalGapBucket {
    fn item_digest(&self) -> BinDigest {
        let state = self.tree.state_digest();
        let mut msg = [0u8; 20 + 8 + 50 + 8];
        msg[..20].copy_from_slice(ITEM_MORTAL_TAG);
        msg[20..28].copy_from_slice(&self.expiry_era.to_le_bytes());
        msg[28..78].copy_from_slice(&state);
        msg[78..86].copy_from_slice(&self.seq.to_le_bytes());
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    fn payload_bytes(&self) -> usize {
        (self.tree.next_free_idx() as usize).saturating_mul(2 * dsig_field::keccak::DIGEST_BYTES)
    }
}

/// High-level `HierarchicalClockWheel`-backed mortal nullifier wheel (`O(1)` insert, `O(1)`
/// amortized era tick, `0`-byte whole-bucket eviction, `48 B` [`ClockWheelCommit`]).
#[derive(Clone, Debug)]
pub struct MortalClockWheel {
    nft_depth: usize,
    wheel: HierarchicalClockWheel<MortalGapBucket>,
}

impl MortalClockWheel {
    pub fn new(start_era: u64, nft_depth: usize) -> Result<Self, ClockWheelError> {
        let _ = SortedGapTree::new(nft_depth)?;
        Ok(Self {
            nft_depth,
            wheel: HierarchicalClockWheel::new(start_era),
        })
    }

    #[inline]
    pub fn current_era(&self) -> u64 {
        self.wheel.cursor()
    }

    #[inline]
    pub fn nft_depth(&self) -> usize {
        self.nft_depth
    }

    #[inline]
    pub fn wheel(&self) -> &HierarchicalClockWheel<MortalGapBucket> {
        &self.wheel
    }

    #[inline]
    pub fn commit(&self) -> ClockWheelCommit {
        self.wheel.commit()
    }

    #[inline]
    pub fn live_payload_bytes(&self) -> usize {
        self.wheel.live_payload_bytes()
    }

    #[inline]
    pub fn expired_retained_bytes(&self) -> usize {
        self.wheel.expired_retained_bytes()
    }

    /// Insert sorted nullifiers into the [`MortalGapBucket`] expiring at `expiry_era`
    /// (`current_era < expiry_era < current_era + 64^4`).
    pub fn insert_mortal(
        &mut self,
        expiry_era: u64,
        sorted_nfs: &[Digest50],
    ) -> Result<BatchInsertWitness, ClockWheelError> {
        let depth = self.nft_depth;
        self.wheel.upsert(
            expiry_era,
            |e| e.deadline == expiry_era && e.payload.expiry_era == expiry_era,
            || Ok(MortalGapBucket::new(expiry_era, depth)?),
            |bucket| Ok(bucket.insert_batch(sorted_nfs)?),
        )
    }

    /// Restore an authenticated live [`MortalGapBucket`] directly at `deadline` (used when
    /// deserializing snapshots). Rejects expired, out-of-horizon, wrong-depth, or duplicate entries.
    pub fn restore_bucket(&mut self, deadline: u64, bucket: MortalGapBucket) -> Result<(), ClockWheelError> {
        if bucket.tree.depth() != self.nft_depth || bucket.expiry_era != deadline {
            return Err(ClockWheelError::GapNft(GapNftError::InvalidDepth));
        }
        if self.bucket(deadline).is_some() {
            return Err(ClockWheelError::GapNft(GapNftError::DuplicateNullifier));
        }
        self.wheel.schedule(deadline, bucket)?;
        Ok(())
    }

    /// Look up the [`MortalGapBucket`] for `expiry_era` in `O(1)`.
    pub fn bucket(&self, expiry_era: u64) -> Option<&MortalGapBucket> {
        let entries = self.wheel.entries_for_deadline(expiry_era).ok()?;
        entries
            .iter()
            .find(|e| e.deadline == expiry_era && e.payload.expiry_era == expiry_era)
            .map(|e| &e.payload)
    }

    /// Check whether `nf` is already spent in `expiry_era`'s mortal bucket in `O(1)` bucket lookup.
    pub fn contains_nullifier(&self, expiry_era: u64, nf: &Digest50) -> bool {
        self.bucket(expiry_era).is_some_and(|b| b.contains_nullifier(nf))
    }

    /// Check whether `nf` is already spent in **any** currently live mortal bucket across the wheel
    /// (enforcing global cross-bucket uniqueness).
    pub fn contains_nullifier_any_live(&self, nf: &Digest50) -> bool {
        self.wheel
            .iter_live_entries()
            .any(|e| e.payload.contains_nullifier(nf))
    }

    /// Iterate over all currently live [`MortalGapBucket`]s in the wheel.
    pub fn iter_live_buckets(&self) -> impl Iterator<Item = &MortalGapBucket> {
        self.wheel.iter_live_entries().map(|e| &e.payload)
    }

    /// Resident leaf payload bytes for `expiry_era`'s bucket (`0` once evicted).
    pub fn bytes_for_expiry(&self, expiry_era: u64) -> usize {
        self.bucket(expiry_era).map_or(0, |b| b.payload_bytes())
    }

    /// Advance the era clock by 1, evicting all buckets with `expiry_era == new_era` to `0` bytes.
    pub fn tick_era(&mut self) -> Result<TickOutcome<MortalGapBucket>, ClockWheelError> {
        self.wheel.tick()
    }

    /// Advance monotonically to `new_era`, returning evicted buckets (`0` expired bytes remain).
    pub fn advance_era(&mut self, new_era: u64) -> Result<Vec<WheelEntry<MortalGapBucket>>, ClockWheelError> {
        self.wheel.advance_to(new_era)
    }
}

/// Expiring `CoReceipt` intent scheduled in [`HierarchicalClockWheel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CoReceiptIntentTimeout {
    pub intent_id: Digest50,
    pub port_ticket_digest: BinDigest,
    pub maker_bushel: u64,
}

impl ClockWheelItem for CoReceiptIntentTimeout {
    fn item_digest(&self) -> BinDigest {
        let mut msg = [0u8; 23 + 50 + BIN_DIGEST_BYTES + 8];
        msg[..23].copy_from_slice(ITEM_CORECEIPT_TAG);
        msg[23..73].copy_from_slice(&self.intent_id);
        msg[73..73 + BIN_DIGEST_BYTES].copy_from_slice(&self.port_ticket_digest);
        msg[73 + BIN_DIGEST_BYTES..].copy_from_slice(&self.maker_bushel.to_le_bytes());
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    fn payload_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

/// Expiring `PendingHole` obligation scheduled in [`HierarchicalClockWheel`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PendingHoleTimeout {
    pub hole_id: BinDigest,
    pub bushel_id: u64,
    pub fallback_digest: BinDigest,
}

impl ClockWheelItem for PendingHoleTimeout {
    fn item_digest(&self) -> BinDigest {
        let mut msg = [0u8; 18 + BIN_DIGEST_BYTES + 8 + BIN_DIGEST_BYTES];
        msg[..18].copy_from_slice(ITEM_HOLE_TAG);
        msg[18..18 + BIN_DIGEST_BYTES].copy_from_slice(&self.hole_id);
        msg[18 + BIN_DIGEST_BYTES..26 + BIN_DIGEST_BYTES].copy_from_slice(&self.bushel_id.to_le_bytes());
        msg[26 + BIN_DIGEST_BYTES..].copy_from_slice(&self.fallback_digest);
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    fn payload_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

/// Mid-era emergency credential revocation record scheduled for 1-era Wheel-0 eviction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmergencyRevocationEntry {
    pub subject_digest: [u8; 32],
    pub revocation_nf: Digest50,
    pub revoked_in_era: u64,
}

impl ClockWheelItem for EmergencyRevocationEntry {
    fn item_digest(&self) -> BinDigest {
        let mut msg = [0u8; 23 + 32 + 50 + 8];
        msg[..23].copy_from_slice(ITEM_EMERG_REV_TAG);
        msg[23..55].copy_from_slice(&self.subject_digest);
        msg[55..105].copy_from_slice(&self.revocation_nf);
        msg[105..].copy_from_slice(&self.revoked_in_era.to_le_bytes());
        let mut out = [0u8; BIN_DIGEST_BYTES];
        turboshake256(&msg, DOMAIN_NFT_STATE, &mut out);
        out
    }

    fn payload_bytes(&self) -> usize {
        core::mem::size_of::<Self>()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sorted_gap_nft::digest50_from_u64;

    #[test]
    fn xor_msb_routing_and_cross_epoch_boundary_exactness() {
        // Basic level routing from cursor = 0:
        assert_eq!(select_wheel_level_and_slot(0, 1).unwrap(), (0, 1));
        assert_eq!(select_wheel_level_and_slot(0, 63).unwrap(), (0, 63));
        assert_eq!(select_wheel_level_and_slot(0, 64).unwrap(), (1, 1));
        assert_eq!(select_wheel_level_and_slot(0, 4_095).unwrap(), (1, 63));
        assert_eq!(select_wheel_level_and_slot(0, 4_096).unwrap(), (2, 1));
        assert_eq!(select_wheel_level_and_slot(0, 262_144).unwrap(), (3, 1));
        assert_eq!(select_wheel_level_and_slot(0, CLOCK_WHEEL_SPAN - 1).unwrap(), (3, 63));

        // Boundary refusals: deadline <= cursor and delta >= 64^4!
        assert!(matches!(
            select_wheel_level_and_slot(10, 10),
            Err(ClockWheelError::AlreadyExpired { cursor: 10, deadline: 10 })
        ));
        assert!(matches!(
            select_wheel_level_and_slot(0, CLOCK_WHEEL_SPAN),
            Err(ClockWheelError::HorizonExceeded { .. })
        ));

        // Cross-2^24 epoch boundary: cursor = 64^4 - 1, deadline = 64^4 (delta = 1!):
        // Naive `(deadline ^ cursor).leading_zeros() / 6` would overflow to level 4!
        // Our exact routing places it in `(level = 3, slot = 0)` and evicts on the VERY NEXT TICK!
        let mut w = HierarchicalClockWheel::<PendingHoleTimeout>::new(CLOCK_WHEEL_SPAN - 1);
        let hole = PendingHoleTimeout {
            hole_id: [0x11; BIN_DIGEST_BYTES],
            bushel_id: 7,
            fallback_digest: [0x22; BIN_DIGEST_BYTES],
        };
        let (lvl, slot) = w.schedule(CLOCK_WHEEL_SPAN, hole).unwrap();
        assert_eq!((lvl, slot), (3, 0));
        assert_eq!(w.live_items(), 1);

        let out = w.tick().unwrap();
        assert_eq!(out.new_cursor, CLOCK_WHEEL_SPAN);
        assert_eq!(out.evicted.len(), 1);
        assert_eq!(out.evicted[0].payload, hole);
        assert_eq!(w.live_items(), 0);
        assert_eq!(w.live_payload_bytes(), 0);
        assert_eq!(w.expired_retained_bytes(), 0);
    }

    #[test]
    fn multi_level_cascade_never_evicts_early_and_evicts_every_item_on_exact_tick() {
        let mut w = HierarchicalClockWheel::<CoReceiptIntentTimeout>::new(10);
        let deadlines = [11u64, 63, 64, 65, 128, 255, 4_096, 4_097, 4_160];
        for (i, &dl) in deadlines.iter().enumerate() {
            let item = CoReceiptIntentTimeout {
                intent_id: digest50_from_u64(1000 + i as u64),
                port_ticket_digest: [i as u8; BIN_DIGEST_BYTES],
                maker_bushel: i as u64,
            };
            w.schedule(dl, item).unwrap();
        }
        assert_eq!(w.live_items(), deadlines.len());

        // Verify cryptographic slot proof for a Level-2 item (`deadline = 4_160`).
        let (l2, s2) = select_wheel_level_and_slot(w.cursor(), 4_160).unwrap();
        assert_eq!(l2, 2);
        let commit = w.commit();
        let proof = w.slot_proof(l2, s2).unwrap();
        assert!(proof.verify(&commit));
        let mut bad_proof = proof;
        bad_proof.bucket_digest[0] ^= 1;
        assert!(!bad_proof.verify(&commit));

        let mut evicted_at: Vec<(u64, u64)> = Vec::new();
        while w.cursor() < 4_200 {
            let outcome = w.tick().unwrap();
            assert_eq!(w.expired_retained_bytes(), 0, "no expired bytes may survive any tick");
            for e in outcome.evicted {
                assert_eq!(
                    e.deadline, outcome.new_cursor,
                    "item must be evicted on its exact deadline tick (never early, never late)"
                );
                evicted_at.push((e.deadline, outcome.new_cursor));
            }
        }
        assert_eq!(evicted_at.len(), deadlines.len());
        assert_eq!(w.live_items(), 0);
        assert_eq!(w.live_payload_bytes(), 0);
        // Every item cascaded at most 3 times total!
        assert!(w.total_cascades() <= (deadlines.len() as u64) * 3);
    }

    #[test]
    fn mortal_clock_wheel_whole_bucket_zero_byte_eviction_and_history_independent_upsert() {
        let mut mw = MortalClockWheel::new(5, 6).unwrap();
        let nf1 = digest50_from_u64(101);
        let nf2 = digest50_from_u64(202);
        let nf3 = digest50_from_u64(303);

        // Insert into expiry_era = 100 at cursor = 5 (sits in Level 1, slot 1).
        mw.insert_mortal(100, &[nf1]).unwrap();
        assert!(mw.contains_nullifier(100, &nf1));
        assert!(mw.live_payload_bytes() > 0);
        let commit_before = mw.commit();

        // Advance cursor to 64 -> cascades expiry_era = 100 from Level 1 slot 1 down to Level 0 slot 36!
        let ev1 = mw.advance_era(64).unwrap();
        assert!(ev1.is_empty(), "expiry_era = 100 must NOT be evicted at era 64");
        assert!(mw.contains_nullifier(100, &nf1), "bucket must survive cascade intact");

        // Upsert another nullifier into the SAME expiry_era = 100 at cursor = 64 -> hits Level 0 slot 36!
        mw.insert_mortal(100, &[nf2]).unwrap();
        assert!(mw.contains_nullifier(100, &nf1));
        assert!(mw.contains_nullifier(100, &nf2));
        // Duplicate nullifier rejected inside the mortal bucket!
        assert!(mw.insert_mortal(100, &[nf1]).is_err());

        // Also schedule a longer-lived bucket at expiry_era = 5000 (Level 2).
        mw.insert_mortal(5_000, &[nf3]).unwrap();
        assert_ne!(mw.commit().root, commit_before.root);

        // Advance to era 99: expiry_era = 100 is STILL live.
        assert!(mw.advance_era(99).unwrap().is_empty());
        assert!(mw.contains_nullifier(100, &nf1));

        // Tick to era 100: expiry_era = 100 evaporates in O(1) to 0 bytes, while 5000 stays live!
        let tick100 = mw.tick_era().unwrap();
        assert_eq!(tick100.evicted.len(), 1);
        assert_eq!(tick100.evicted[0].payload.expiry_era, 100);
        assert!(!mw.contains_nullifier(100, &nf1));
        assert!(mw.contains_nullifier(5_000, &nf3));
        assert_eq!(mw.expired_retained_bytes(), 0);

        // Advance past 5000 -> wheel is 100% empty (0 payload bytes!).
        let ev_rest = mw.advance_era(5_000).unwrap();
        assert_eq!(ev_rest.len(), 1);
        assert_eq!(mw.live_payload_bytes(), 0);
        assert_eq!(mw.expired_retained_bytes(), 0);
    }

    #[test]
    fn upsert_rollback_authenticated_live_items_and_fast_skip_parity() {
        #[derive(Clone, Debug, PartialEq, Eq)]
        struct TestPayload(u64);
        impl ClockWheelItem for TestPayload {
            fn item_digest(&self) -> BinDigest {
                let mut out = [0u8; BIN_DIGEST_BYTES];
                out[..8].copy_from_slice(&self.0.to_le_bytes());
                out
            }
            fn payload_bytes(&self) -> usize {
                8
            }
        }

        // 1. Transactional upsert: failing updater that mutates payload MUST roll back completely.
        let mut w = HierarchicalClockWheel::<TestPayload>::new(10);
        w.schedule(25, TestPayload(111)).unwrap();
        let commit_before = w.commit();
        let err: Result<(), ClockWheelError> = w.upsert(
            25,
            |e| e.deadline == 25,
            || Ok(TestPayload(0)),
            |p| {
                p.0 = 999; // hostile in-place mutation before error
                Err(ClockWheelError::CursorOverflow)
            },
        );
        assert!(err.is_err());
        assert_eq!(w.commit(), commit_before);
        assert_eq!(w.entries_for_deadline(25).unwrap()[0].payload, TestPayload(111));

        // 2. Authenticated `live_items` in ClockWheelCommit: tampering `live_items` invalidates proofs.
        let (lvl, slot) = select_wheel_level_and_slot(10, 25).unwrap();
        let proof = w.slot_proof(lvl, slot).unwrap();
        assert!(proof.verify(&commit_before));
        let mut forged = commit_before;
        forged.live_items = 999;
        assert!(!proof.verify(&forged), "live_items must be authenticated in ClockWheelCommit.root");

        // 3. Fast-skip `advance_to` parity with single-stepping across multi-level cascades & empty spans.
        let mut w_fast = HierarchicalClockWheel::<TestPayload>::new(0);
        let mut w_step = HierarchicalClockWheel::<TestPayload>::new(0);
        for (idx, &dl) in [1u64, 63, 64, 65, 4_096, 4_100, 4_160, 4_161].iter().enumerate() {
            w_fast.schedule(dl, TestPayload(idx as u64)).unwrap();
            w_step.schedule(dl, TestPayload(idx as u64)).unwrap();
        }
        let ev_fast = w_fast.advance_to(4_200).unwrap();
        let mut ev_step = Vec::new();
        while w_step.cursor() < 4_200 {
            ev_step.extend(w_step.tick().unwrap().evicted);
        }
        assert_eq!(ev_fast, ev_step);
        assert_eq!(w_fast.commit(), w_step.commit());
        assert_eq!(w_fast.total_cascades(), w_step.total_cascades());

        // 4. Empty-wheel / sparse `CLOCK_WHEEL_SPAN - 1` advance completes in O(1) without 16M loops!
        let mut w_huge = HierarchicalClockWheel::<TestPayload>::new(0);
        assert!(w_huge.advance_to(CLOCK_WHEEL_SPAN - 1).unwrap().is_empty());
        assert_eq!(w_huge.cursor(), CLOCK_WHEEL_SPAN - 1);
        w_huge.schedule(CLOCK_WHEEL_SPAN + 50, TestPayload(42)).unwrap();
        let ev_cross = w_huge.advance_to(CLOCK_WHEEL_SPAN + 50).unwrap();
        assert_eq!(ev_cross.len(), 1);
        assert_eq!(ev_cross[0].payload, TestPayload(42));
    }
}
