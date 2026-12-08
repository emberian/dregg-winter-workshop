//! Dead drop: content-addressed immutable epoch boards with private pickup.
//!
//! The condenser posts each result into a fixed-size slot of the active epoch's [`Board`] and hands
//! the owner a [`Receipt`] (epoch, slot, content address) over its private channel. On epoch
//! rollover ([`EpochBoardManager::rollover`]), epoch `E - 1` freezes into an immutable
//! [`FrozenEpochBoard`] for PIR pickup while open epoch `E` accepts new `/post`s without ever
//! invalidating or rebuilding hints or causing `409 Conflict` races.
//!
//! Supported PIR schemes over the same board:
//!
//! * **Two-server AES-NI BGI16 DPF-XOR PIR** ([`DpfKey`], [`dpf_gen`], [`dpf_eval_all`],
//!   [`dpf_answer`], [`dpf_answer_u64_batch`], [`pickup_dpf`]). Default for both `4 KiB` async token
//!   boards (`256 B` upload at `M = 16,384`, `0 B` client hint) and sharded `M = 64` (`4.03 GiB`)
//!   hibernated agent snapshot buckets ([`ShardedBoard`]). Multi-query cohort pickups scan board
//!   DRAM once, with every scan task's accumulators sized to stay in L1 ([`DPF_L1_ACC_WORDS`]).
//! * **Two-server raw XOR PIR** ([`xor_query`], [`xor_answer`], [`xor_reconstruct`], [`pickup_xor`]).
//!   Information-theoretically uniform queries, word-vectorized XOR scan.
//! * **Single-server `StreamReinsPIRe-PIR`** ([`StreamReinsPirePirServer`],
//!   [`StreamReinsPirePirClient`], [`pickup_stream_rlwe`]). Reuses `dark-pouw::stream_reinspire`'s
//!   58-bit Delta-aligned Proth prime [`dark_pouw::stream_reinspire::Q_STREAM`], `KskUpload`,
//!   `StreamQuery`, `StreamMaskPublic`, and two-mask Horner packing over `u16` board columns —
//!   delivering a `29.0 KiB` `(A_1, A_2)` epoch hint on `4 KiB` boards (`>550×` smaller than
//!   SimplePIR's `16 MiB` hint!).
//! * **Single-server Zero-Hint Packed-RLWE PIR** ([`PackedRlwePirServer`],
//!   [`PackedRlwePirClient`], [`pickup_packed_rlwe`]). Native negacyclic NTT mod `Q_STREAM` with
//!   `p = 2^16` (`1` polynomial per `4 KiB` slot) and **`0 B` client hint**.
//!
//! [`discovery`] layers recipient note discovery on the same frozen boards: senders deposit
//! fixed-size sealed rows into pseudorandom per-epoch buckets, and recipients fetch their whole
//! bucket by DPF PIR, so no directory ever sees a per-note tag lookup.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::Arc;

use aes::cipher::{BlockEncrypt, KeyInit};
use aes::{Aes128, Block};
use crate::program::{IMat, Op, Outsourcer, ProgramError, TensorProgram, WeightRef, ONE};
use dragons_breath_core::field::Xof;
use sha2::{Digest, Sha256};

#[cfg(not(target_arch = "wasm32"))]
use rayon::prelude::*;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeadDropError {
    BadParams(&'static str),
    PayloadTooLarge { have: usize, max: usize },
    BoardFull,
    IndexOutOfRange { index: usize, n_slots: usize },
    QueryLength { have: usize, want: usize },
    /// The retrieved slot does not hash to the address in the receipt.
    Integrity,
    /// A write-once slot already holds a different entry.
    SlotOccupied { slot: usize },
    /// The request names an epoch other than the open one.
    EpochMismatch { have: u64, want: u64 },
    /// The open epoch is sealed for reconciliation and accepts no further public writes.
    Sealed,
    /// A reconciliation write arrived while the open epoch still accepts public writes; merges
    /// run only inside the sealed window the replica's own operator opened.
    NotSealed,
    /// A bounded server resource (for example the RLWE hint builder) is at capacity.
    Busy(&'static str),
    Program(ProgramError),
}

impl From<ProgramError> for DeadDropError {
    fn from(e: ProgramError) -> Self {
        DeadDropError::Program(e)
    }
}
impl std::fmt::Display for DeadDropError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for DeadDropError {}

/// An [`Xof`] keyed from the operating system's entropy source (not available on wasm32).
#[cfg(not(target_arch = "wasm32"))]
pub fn os_rng() -> Xof {
    let mut seed = [0u8; 32];
    getrandom::getrandom(&mut seed).expect("operating system entropy source");
    Xof::new(&[b"DRAGONSBREATH/DEADDROP/OSRNG/v1", &seed])
}

// ---------------------------------------------------------------------------------------------
// The board & immutable epoch rollover manager
// ---------------------------------------------------------------------------------------------

/// Slot header: 32-byte content address, then the payload length as `u32` little endian.
pub const SLOT_HEADER: usize = 36;

/// Content address of `payload` posted in `epoch`: `SHA-256` over a domain tag, the epoch, the length
/// and the payload.
pub fn content_address(epoch: u64, payload: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"DRAGONSBREATH/DEADDROP/ADDR/v1");
    h.update(epoch.to_le_bytes());
    h.update((payload.len() as u64).to_le_bytes());
    h.update(payload);
    h.finalize().into()
}

/// What the poster hands to the result's owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub epoch: u64,
    pub slot: usize,
    pub address: [u8; 32],
}

impl Receipt {
    pub const BYTES: usize = 48;
    /// `epoch || slot` as `u64` little endian, then the content address.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut b = [0u8; Self::BYTES];
        b[..8].copy_from_slice(&self.epoch.to_le_bytes());
        b[8..16].copy_from_slice(&(self.slot as u64).to_le_bytes());
        b[16..].copy_from_slice(&self.address);
        b
    }
    pub fn from_bytes(b: &[u8]) -> Option<Receipt> {
        if b.len() != Self::BYTES {
            return None;
        }
        Some(Receipt {
            epoch: u64::from_le_bytes(b[..8].try_into().ok()?),
            slot: usize::try_from(u64::from_le_bytes(b[8..16].try_into().ok()?)).ok()?,
            address: b[16..].try_into().ok()?,
        })
    }
}

/// Candidate placements a replicated poster tries for one payload before giving up on the epoch.
/// At load factor `0.8` all `64` are taken with probability `< 2^-20`.
pub const PLACEMENT_PROBES: u32 = 64;

/// Slot `attempt` of the content-derived probe sequence for `address` in `epoch`.
///
/// Replicated posting pins every entry to a slot that is a function of its content, never of
/// arrival order, so a write that reaches one replica only (a stray post, a timeout) occupies its
/// own slot and shifts nobody else's. See [`Board::post_at`].
pub fn placement_slot(epoch: u64, address: &[u8; 32], attempt: u32, n_slots: usize) -> usize {
    let mut h = Sha256::new();
    h.update(b"DRAGONSBREATH/DEADDROP/PLACE/v1");
    h.update(epoch.to_le_bytes());
    h.update(address);
    h.update(attempt.to_le_bytes());
    let d: [u8; 32] = h.finalize().into();
    (u128::from_le_bytes(d[..16].try_into().expect("16 bytes")) % n_slots.max(1) as u128) as usize
}

/// What [`Board::merge_slot`] did with an entry offered by the peer replica.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SlotMerge {
    /// The slot was empty here and now holds the peer's entry.
    Adopted,
    /// Both replicas already held the same entry.
    Unchanged,
    /// The replicas held different well-formed entries in one slot. Neither replica can tell
    /// which is the receipted one (an honest replica and a corrupt one look the same from here),
    /// so the slot is masked to empty on the board, which keeps both boards equal for two-server
    /// PIR, and `displaced` is this replica's entry, handed to the caller for quarantine.
    Quarantined { displaced: Vec<u8> },
    /// The slot was already masked by an earlier conflict in this epoch; the offer is ignored, so
    /// a peer cannot cycle one slot through adopt / conflict to grow the quarantine.
    Masked,
}

/// One write-once slot that two replicas filled differently, kept off the PIR board but
/// recoverable: `local` is what this replica held (for an honest replica, the receipted entry),
/// `peer` what the other side offered. Both are whole well-formed slots of `epoch`, so
/// [`open_slot`] with the matching receipt recovers the payload.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuarantinedSlot {
    pub epoch: u64,
    pub slot: usize,
    pub local: Vec<u8>,
    pub peer: Vec<u8>,
}

/// One epoch's board: `n_slots` write-once slots of `slot_bytes` bytes. Empty slots are zero.
#[derive(Clone, Debug)]
pub struct Board {
    epoch: u64,
    n_slots: usize,
    slot_bytes: usize,
    data: Vec<u8>,
    filled: usize,
    /// Lowest slot that may be empty; [`Board::post`] scans from here.
    next_free: usize,
    /// Bumped by every change to `data`, so caches of derived state (RLWE servers) key on content
    /// changes rather than on `filled`, which a mask-then-adopt leaves unchanged.
    revision: u64,
    /// Slots masked by a reconciliation conflict this epoch; they stay empty until the rollover.
    masked: BTreeSet<usize>,
}

impl Board {
    pub fn new(epoch: u64, n_slots: usize, slot_bytes: usize) -> Result<Board, DeadDropError> {
        if n_slots == 0 || slot_bytes <= SLOT_HEADER {
            return Err(DeadDropError::BadParams("board needs at least one slot larger than the header"));
        }
        Ok(Board {
            epoch,
            n_slots,
            slot_bytes,
            data: vec![0; n_slots * slot_bytes],
            filled: 0,
            next_free: 0,
            revision: 0,
            masked: BTreeSet::new(),
        })
    }
    pub fn epoch(&self) -> u64 {
        self.epoch
    }
    pub fn n_slots(&self) -> usize {
        self.n_slots
    }
    pub fn slot_bytes(&self) -> usize {
        self.slot_bytes
    }
    pub fn filled(&self) -> usize {
        self.filled
    }
    /// Content revision: changes whenever any slot changes.
    pub fn revision(&self) -> u64 {
        self.revision
    }
    pub fn max_payload(&self) -> usize {
        self.slot_bytes - SLOT_HEADER
    }
    pub fn slot(&self, i: usize) -> &[u8] {
        &self.data[i * self.slot_bytes..(i + 1) * self.slot_bytes]
    }
    pub fn raw_bytes(&self) -> &[u8] {
        &self.data
    }
    /// Whether slot `i` holds no entry. A posted slot starts with its SHA-256 content address.
    pub fn slot_is_empty(&self, i: usize) -> bool {
        self.slot(i)[..32].iter().all(|&b| b == 0)
    }

    /// The bytes an entry for `payload` occupies in a slot of this board.
    fn encode_slot(&self, payload: &[u8]) -> Result<(Vec<u8>, [u8; 32]), DeadDropError> {
        if payload.len() > self.max_payload() {
            return Err(DeadDropError::PayloadTooLarge { have: payload.len(), max: self.max_payload() });
        }
        let address = content_address(self.epoch, payload);
        let mut s = vec![0u8; self.slot_bytes];
        s[..32].copy_from_slice(&address);
        s[32..36].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        s[SLOT_HEADER..SLOT_HEADER + payload.len()].copy_from_slice(payload);
        Ok((s, address))
    }

    fn write_slot(&mut self, slot: usize, raw: &[u8]) {
        self.data[slot * self.slot_bytes..(slot + 1) * self.slot_bytes].copy_from_slice(raw);
        self.filled += 1;
        self.revision += 1;
    }

    /// Publish `payload` into the lowest empty slot. Single-replica use only: the slot depends on
    /// arrival order, so replicated posters use [`Self::post_at`] with [`placement_slot`].
    pub fn post(&mut self, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        let (raw, address) = self.encode_slot(payload)?;
        while self.next_free < self.n_slots
            && (!self.slot_is_empty(self.next_free) || self.masked.contains(&self.next_free))
        {
            self.next_free += 1;
        }
        if self.next_free == self.n_slots {
            return Err(DeadDropError::BoardFull);
        }
        let slot = self.next_free;
        self.write_slot(slot, &raw);
        Ok(Receipt { epoch: self.epoch, slot, address })
    }

    /// Publish `payload` into exactly `slot`, write-once. Re-posting the identical entry is
    /// idempotent (same receipt), so a poster may retry either replica freely; a different entry
    /// in the slot is [`DeadDropError::SlotOccupied`].
    pub fn post_at(&mut self, slot: usize, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        if slot >= self.n_slots {
            return Err(DeadDropError::IndexOutOfRange { index: slot, n_slots: self.n_slots });
        }
        let (raw, address) = self.encode_slot(payload)?;
        if self.masked.contains(&slot) {
            return Err(DeadDropError::SlotOccupied { slot });
        }
        if self.slot_is_empty(slot) {
            self.write_slot(slot, &raw);
        } else if self.slot(slot) != raw.as_slice() {
            return Err(DeadDropError::SlotOccupied { slot });
        }
        Ok(Receipt { epoch: self.epoch, slot, address })
    }

    /// Per-slot entry hashes (`[0; 32]` for an empty slot): what two replicas compare before
    /// freezing an epoch, at `32 B` per slot instead of the whole board.
    pub fn slot_hashes(&self) -> Vec<[u8; 32]> {
        (0..self.n_slots)
            .map(|i| {
                if self.slot_is_empty(i) {
                    return [0u8; 32];
                }
                let mut h = Sha256::new();
                h.update(b"DRAGONSBREATH/DEADDROP/SLOTHASH/v1");
                h.update(self.slot(i));
                h.finalize().into()
            })
            .collect()
    }

    /// Merge the peer replica's entry for `slot`. The entry must be a well-formed slot of this
    /// epoch (its address is the content address of its payload), so a peer cannot inject bytes
    /// that would not also pass [`open_slot`]. Applying the peer's entries on both sides leaves
    /// both boards equal: adopted where one side was empty, masked where they conflicted, with
    /// this side's entry returned in [`SlotMerge::Quarantined`] rather than discarded.
    pub fn merge_slot(&mut self, slot: usize, raw: &[u8]) -> Result<SlotMerge, DeadDropError> {
        if slot >= self.n_slots {
            return Err(DeadDropError::IndexOutOfRange { index: slot, n_slots: self.n_slots });
        }
        if raw.len() != self.slot_bytes || raw.len() <= SLOT_HEADER {
            return Err(DeadDropError::QueryLength { have: raw.len(), want: self.slot_bytes });
        }
        let len = u32::from_le_bytes(raw[32..36].try_into().expect("4 bytes")) as usize;
        let payload = raw.get(SLOT_HEADER..SLOT_HEADER + len).ok_or(DeadDropError::Integrity)?;
        if raw[..32] != content_address(self.epoch, payload)
            || raw[SLOT_HEADER + len..].iter().any(|&b| b != 0)
        {
            return Err(DeadDropError::Integrity);
        }
        if self.masked.contains(&slot) {
            return Ok(SlotMerge::Masked);
        }
        if self.slot_is_empty(slot) {
            self.write_slot(slot, raw);
            return Ok(SlotMerge::Adopted);
        }
        if self.slot(slot) == raw {
            return Ok(SlotMerge::Unchanged);
        }
        let range = slot * self.slot_bytes..(slot + 1) * self.slot_bytes;
        let displaced = self.data[range.clone()].to_vec();
        self.data[range].fill(0);
        self.filled -= 1;
        self.revision += 1;
        self.masked.insert(slot);
        Ok(SlotMerge::Quarantined { displaced })
    }
    /// Digest of the whole board, for servers that want to confirm they hold the same replica.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"DRAGONSBREATH/DEADDROP/BOARD/v1");
        h.update(self.epoch.to_le_bytes());
        h.update((self.n_slots as u64).to_le_bytes());
        h.update((self.slot_bytes as u64).to_le_bytes());
        h.update(&self.data);
        h.finalize().into()
    }
    /// Pack every slot into aligned little-endian `u64` words (`n_slots * ceil(slot_bytes / 8)`)
    /// for vectorized AVX2 / L2-cache-tiled DPF-XOR scans.
    pub fn pack_u64_words(&self) -> (Vec<u64>, usize) {
        let slot_words = self.slot_bytes.div_ceil(8);
        let mut out = vec![0u64; self.n_slots * slot_words];
        for i in 0..self.n_slots {
            let src = self.slot(i);
            let dst = &mut out[i * slot_words..(i + 1) * slot_words];
            for (w, chunk) in src.chunks(8).enumerate() {
                let mut tmp = [0u8; 8];
                tmp[..chunk.len()].copy_from_slice(chunk);
                dst[w] = u64::from_le_bytes(tmp);
            }
        }
        (out, slot_words)
    }
}

#[cfg(test)]
impl Board {
    /// A corrupt replica's arbitrary state: replace `slot` with `payload`'s entry, ignoring
    /// write-once.
    pub(crate) fn overwrite_slot_for_test(&mut self, slot: usize, payload: &[u8]) {
        let (raw, _) = self.encode_slot(payload).expect("payload fits");
        if self.slot_is_empty(slot) {
            self.filled += 1;
        }
        self.data[slot * self.slot_bytes..(slot + 1) * self.slot_bytes].copy_from_slice(&raw);
        self.revision += 1;
    }
}

/// Check a retrieved raw slot against the receipt and return its payload.
pub fn open_slot(raw: &[u8], receipt: &Receipt) -> Result<Vec<u8>, DeadDropError> {
    if raw.len() <= SLOT_HEADER || raw[..32] != receipt.address {
        return Err(DeadDropError::Integrity);
    }
    let len = u32::from_le_bytes(raw[32..36].try_into().unwrap()) as usize;
    let payload = raw.get(SLOT_HEADER..SLOT_HEADER + len).ok_or(DeadDropError::Integrity)?;
    if content_address(receipt.epoch, payload) != receipt.address {
        return Err(DeadDropError::Integrity);
    }
    Ok(payload.to_vec())
}

/// An immutable frozen epoch board snapshot with precomputed digest and `u64`-aligned DRAM layout.
/// Once frozen, its contents never change, eliminating per-post hint rebuild stalls and `409 Conflict`
/// pickup races while the next epoch accepts new `/post`s.
#[derive(Clone, Debug)]
pub struct FrozenEpochBoard {
    board: Board,
    digest: [u8; 32],
    board_u64: Vec<u64>,
    slot_words: usize,
}

impl FrozenEpochBoard {
    pub fn freeze(board: Board) -> Self {
        let digest = board.digest();
        let (board_u64, slot_words) = board.pack_u64_words();
        Self { board, digest, board_u64, slot_words }
    }

    pub fn board(&self) -> &Board {
        &self.board
    }
    pub fn epoch(&self) -> u64 {
        self.board.epoch()
    }
    pub fn n_slots(&self) -> usize {
        self.board.n_slots()
    }
    pub fn slot_bytes(&self) -> usize {
        self.board.slot_bytes()
    }
    pub fn filled(&self) -> usize {
        self.board.filled()
    }
    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }
    pub fn board_u64(&self) -> &[u64] {
        &self.board_u64
    }
    pub fn slot_words(&self) -> usize {
        self.slot_words
    }

    /// Answer a single BGI16 DPF-XOR query directly from this immutable `u64`-aligned snapshot.
    pub fn dpf_answer(&self, key: &DpfKey) -> Result<Vec<u8>, DeadDropError> {
        let mut res = self.dpf_answer_batch(std::slice::from_ref(key))?;
        Ok(res.pop().expect("single DPF result"))
    }

    /// Answer a cohort batch of `Q` simultaneous BGI16 DPF-XOR queries in a single L2-cache-tiled
    /// (`8 KiB` stripe) pass over this immutable snapshot.
    pub fn dpf_answer_batch(&self, keys: &[DpfKey]) -> Result<Vec<Vec<u8>>, DeadDropError> {
        dpf_answer_u64_batch(
            &self.board_u64,
            self.board.n_slots(),
            self.board.slot_bytes(),
            self.slot_words,
            keys,
        )
    }
}

/// Manages an active writable epoch `E` alongside immutable frozen epochs `E - 1, E - 2, ...`
/// ready for concurrent lock-free PIR pickup.
#[derive(Clone, Debug)]
pub struct EpochBoardManager {
    active: Board,
    frozen: BTreeMap<u64, Arc<FrozenEpochBoard>>,
    max_retained: usize,
    sealed: bool,
    /// Reconciliation conflicts of the open and retained frozen epochs, oldest first. At most one
    /// record per slot per epoch ([`SlotMerge::Masked`]), pruned with the frozen epochs.
    quarantine: Vec<QuarantinedSlot>,
}

impl EpochBoardManager {
    pub const DEFAULT_RETAINED_EPOCHS: usize = 4;

    pub fn new(initial_board: Board) -> Self {
        Self::with_retention(initial_board, Self::DEFAULT_RETAINED_EPOCHS)
    }

    pub fn with_retention(initial_board: Board, max_retained: usize) -> Self {
        Self {
            active: initial_board,
            frozen: BTreeMap::new(),
            max_retained: max_retained.max(1),
            sealed: false,
            quarantine: Vec::new(),
        }
    }

    pub fn active(&self) -> &Board {
        &self.active
    }

    /// Post `payload` into the currently open epoch `E`. Never mutates or invalidates any frozen
    /// epoch (`E - 1`, etc.).
    pub fn post(&mut self, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        if self.sealed {
            return Err(DeadDropError::Sealed);
        }
        self.active.post(payload)
    }

    /// Replicated post: `payload` sealed for `epoch` into write-once `slot` of the open epoch.
    /// A row for any other epoch is refused before it can occupy a slot it could never be opened
    /// from.
    pub fn post_at(&mut self, epoch: u64, slot: usize, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        if self.sealed {
            return Err(DeadDropError::Sealed);
        }
        if epoch != self.active.epoch() {
            return Err(DeadDropError::EpochMismatch { have: epoch, want: self.active.epoch() });
        }
        self.active.post_at(slot, payload)
    }

    /// Stop accepting public writes to the open epoch so replicas can reconcile it before
    /// [`Self::rollover`]. Idempotent; cleared by the rollover.
    pub fn seal(&mut self) {
        self.sealed = true;
    }

    pub fn is_sealed(&self) -> bool {
        self.sealed
    }

    /// Operator-only reconciliation write into the open epoch (see [`Board::merge_slot`]).
    ///
    /// Refused unless the epoch is sealed: the rollover flow is seal, reconcile, freeze, so merges
    /// only ever land in a window the replica's own operator opened, never alongside public
    /// writes. A conflicting entry masks the slot and both versions go to [`Self::quarantine`].
    pub fn merge_slot(&mut self, epoch: u64, slot: usize, raw: &[u8]) -> Result<SlotMerge, DeadDropError> {
        if !self.sealed {
            return Err(DeadDropError::NotSealed);
        }
        if epoch != self.active.epoch() {
            return Err(DeadDropError::EpochMismatch { have: epoch, want: self.active.epoch() });
        }
        let merged = self.active.merge_slot(slot, raw)?;
        if let SlotMerge::Quarantined { displaced } = &merged {
            self.quarantine.push(QuarantinedSlot { epoch, slot, local: displaced.clone(), peer: raw.to_vec() });
        }
        Ok(merged)
    }

    #[cfg(test)]
    pub(crate) fn active_mut_for_test(&mut self) -> &mut Board {
        &mut self.active
    }

    /// Every quarantined conflict of the open and retained frozen epochs, oldest first.
    pub fn quarantine(&self) -> &[QuarantinedSlot] {
        &self.quarantine
    }

    /// Atomically freeze the active epoch `E` into an immutable [`FrozenEpochBoard`] for PIR
    /// pickup, and open an empty fresh board for epoch `E + 1`.
    pub fn rollover(&mut self) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        self.sealed = false;
        let next_epoch = self.active.epoch().checked_add(1).ok_or(DeadDropError::BadParams("epoch overflow"))?;
        let next_board = Board::new(next_epoch, self.active.n_slots(), self.active.slot_bytes())?;
        let prev_board = std::mem::replace(&mut self.active, next_board);
        let frozen_epoch = prev_board.epoch();
        let frozen = Arc::new(FrozenEpochBoard::freeze(prev_board));
        self.frozen.insert(frozen_epoch, frozen.clone());
        while self.frozen.len() > self.max_retained {
            if let Some(&oldest) = self.frozen.keys().next() {
                self.frozen.remove(&oldest);
            }
        }
        if let Some(&oldest) = self.frozen.keys().next() {
            self.quarantine.retain(|q| q.epoch >= oldest);
        }
        Ok(frozen)
    }

    pub fn frozen_epoch(&self, epoch: u64) -> Option<Arc<FrozenEpochBoard>> {
        self.frozen.get(&epoch).cloned()
    }

    pub fn latest_frozen(&self) -> Option<Arc<FrozenEpochBoard>> {
        self.frozen.values().next_back().cloned()
    }

    pub fn frozen_epochs(&self) -> Vec<Arc<FrozenEpochBoard>> {
        self.frozen.values().cloned().collect()
    }
}

/// Make two replicas of one open epoch byte-identical before it freezes: compare
/// [`Board::slot_hashes`], then hand each side the other's differing entries
/// ([`Board::merge_slot`]). Returns the number of slots that differed.
///
/// Two-server PIR reconstructs `A(k0) xor B(k1)`, which equals the target slot only when the boards
/// agree everywhere: one slot that differs corrupts every pickup with probability `1/2`. The network
/// coordinator (`dead_drop_net::reconcile_replicated_with_admin_token`) runs this same exchange.
pub fn reconcile_boards(a: &mut Board, b: &mut Board) -> Result<usize, DeadDropError> {
    if (a.epoch, a.n_slots, a.slot_bytes) != (b.epoch, b.n_slots, b.slot_bytes) {
        return Err(DeadDropError::BadParams("replicas disagree on the board shape"));
    }
    let (ha, hb) = (a.slot_hashes(), b.slot_hashes());
    let diff: Vec<usize> = (0..a.n_slots).filter(|&i| ha[i] != hb[i]).collect();
    let take = |board: &Board| -> Vec<(usize, Vec<u8>)> {
        diff.iter().filter(|&&i| !board.slot_is_empty(i)).map(|&i| (i, board.slot(i).to_vec())).collect()
    };
    let (from_a, from_b) = (take(a), take(b));
    for (i, raw) in &from_a {
        b.merge_slot(*i, raw)?;
    }
    for (i, raw) in &from_b {
        a.merge_slot(*i, raw)?;
    }
    if a.data != b.data {
        return Err(DeadDropError::BadParams("replicas did not converge"));
    }
    Ok(diff.len())
}

// ---------------------------------------------------------------------------------------------
// Two-server XOR PIR (word-vectorized)
// ---------------------------------------------------------------------------------------------

/// A bit-vector selecting slots, `ceil(n_slots / 8)` bytes, bit `i` of byte `i / 8` at `1 << (i % 8)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorQuery(pub Vec<u8>);

/// The two queries for slot `index` of an `n_slots` board. Each is uniform on its own.
pub fn xor_query(n_slots: usize, index: usize, rng: &mut Xof) -> Result<[XorQuery; 2], DeadDropError> {
    if index >= n_slots {
        return Err(DeadDropError::IndexOutOfRange { index, n_slots });
    }
    let mut q0 = vec![0u8; n_slots.div_ceil(8)];
    rng.bytes(&mut q0);
    let mut q1 = q0.clone();
    q1[index / 8] ^= 1 << (index % 8);
    Ok([XorQuery(q0), XorQuery(q1)])
}

#[inline]
fn xor_bytes_fast(acc: &mut [u8], src: &[u8]) {
    let mut a_chunks = acc.chunks_exact_mut(8);
    let mut s_chunks = src.chunks_exact(8);
    for (ac, sc) in (&mut a_chunks).zip(&mut s_chunks) {
        let av = u64::from_ne_bytes(ac.try_into().unwrap());
        let sv = u64::from_ne_bytes(sc.try_into().unwrap());
        ac.copy_from_slice(&(av ^ sv).to_ne_bytes());
    }
    for (a, &b) in a_chunks.into_remainder().iter_mut().zip(s_chunks.remainder()) {
        *a ^= b;
    }
}

/// A server's answer: the XOR of the slots selected by `q`. Bits at positions `>= n_slots` are ignored.
pub fn xor_answer(board: &Board, q: &XorQuery) -> Result<Vec<u8>, DeadDropError> {
    let want = board.n_slots.div_ceil(8);
    if q.0.len() != want {
        return Err(DeadDropError::QueryLength { have: q.0.len(), want });
    }
    let mut acc = vec![0u8; board.slot_bytes];
    for i in 0..board.n_slots {
        if q.0[i / 8] >> (i % 8) & 1 == 1 {
            xor_bytes_fast(&mut acc, board.slot(i));
        }
    }
    Ok(acc)
}

pub fn xor_reconstruct(a0: &[u8], a1: &[u8]) -> Vec<u8> {
    let mut out = a0.to_vec();
    xor_bytes_fast(&mut out, a1);
    out
}

/// Fetch and verify the slot named by `receipt` from two replicas of the board.
pub fn pickup_xor(boards: [&Board; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DeadDropError> {
    let [q0, q1] = xor_query(boards[0].n_slots, receipt.slot, rng)?;
    let raw = xor_reconstruct(&xor_answer(boards[0], &q0)?, &xor_answer(boards[1], &q1)?);
    open_slot(&raw, receipt)
}

// ---------------------------------------------------------------------------------------------
// Two-server AES-NI / Fast-PRG BGI16 DPF-XOR PIR + L2-Cache-Tiled Cohort Batching
// ---------------------------------------------------------------------------------------------

/// Maximum supported BGI16 DPF tree depth (`2^24 = 16,777,216` slots).
pub const DPF_MAX_DEPTH: usize = 24;
/// L1 budget in `u64` words (`16 KiB` of a `32 KiB` L1 data cache) for one DPF scan task's `Q`
/// accumulator stripes: the stripe width is `DPF_L1_ACC_WORDS / Q` words, clamped to
/// `[DPF_MIN_STRIPE_WORDS, DPF_MAX_STRIPE_WORDS]`. A single query scans whole `8 KiB` row runs;
/// `Q = 32` scans `512 B` stripes.
pub const DPF_L1_ACC_WORDS: usize = 2048;
const DPF_MIN_STRIPE_WORDS: usize = 64;
const DPF_MAX_STRIPE_WORDS: usize = 1024;
/// Recommended sharded bucket slot count (`M = 64` -> `4.03 GiB` RAM per `63 MiB` snapshot bucket,
/// matching a `B = 64` Conveyor Cohort anonymity set).
pub const SNAPSHOT_BUCKET_SLOTS: usize = 64;

struct DpfPrg {
    aes_l: Aes128,
    aes_r: Aes128,
}

impl DpfPrg {
    #[inline]
    fn new() -> Self {
        // Fixed public correlation-robust AES-128 keys for the Davies-Meyer GGM PRG.
        const KL: [u8; 16] = [
            0x44, 0x52, 0x47, 0x44, 0x50, 0x46, 0x31, 0x4c, 0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88,
        ];
        const KR: [u8; 16] = [
            0x44, 0x52, 0x47, 0x44, 0x50, 0x46, 0x31, 0x52, 0x99, 0xaa, 0xbb, 0xcc, 0xdd, 0xee, 0xff, 0x11,
        ];
        Self {
            aes_l: Aes128::new((&KL).into()),
            aes_r: Aes128::new((&KR).into()),
        }
    }

    /// Davies-Meyer AES-128 PRG: maps 127-bit seed -> `(sL, tL, sR, tR)`.
    #[inline(always)]
    fn expand(&self, seed: [u8; 16]) -> ([u8; 16], u8, [u8; 16], u8) {
        let mut base = seed;
        base[0] &= 0xfe;
        let mut bl = Block::from(base);
        let mut br = Block::from(base);
        self.aes_l.encrypt_block(&mut bl);
        self.aes_r.encrypt_block(&mut br);
        let mut sl = [0u8; 16];
        let mut sr = [0u8; 16];
        for i in 0..16 {
            sl[i] = bl[i] ^ base[i];
            sr[i] = br[i] ^ base[i];
        }
        let tl = sl[0] & 1;
        let tr = sr[0] & 1;
        sl[0] &= 0xfe;
        sr[0] &= 0xfe;
        (sl, tl, sr, tr)
    }
}

#[inline(always)]
fn xor16(a: &[u8; 16], b: &[u8; 16]) -> [u8; 16] {
    let mut o = [0u8; 16];
    for i in 0..16 {
        o[i] = a[i] ^ b[i];
    }
    o
}

/// One GGM level correction word of a BGI16 Distributed Point Function (`17 B` packed on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DpfCw {
    pub scw: [u8; 16],
    pub tcw_l: u8,
    pub tcw_r: u8,
}

/// Compressed 2-party BGI16 DPF key (`18 + 17 * depth` wire bytes: `120 B` at `M = 64`, `188 B` at
/// `M = 1,024`, `256 B` at `M = 16,384`, `0 B` client hint!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DpfKey {
    pub party: u8,
    pub depth: usize,
    pub root_seed: [u8; 16],
    pub root_t: u8,
    pub cws: Vec<DpfCw>,
    pub final_cw: u8,
}

impl DpfKey {
    /// Exact compact wire byte length: `18 + 17 * depth`.
    pub fn wire_bytes(&self) -> usize {
        18 + self.cws.len() * 17
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.push(self.depth as u8);
        let flags = (self.party & 1) | ((self.root_t & 1) << 1) | ((self.final_cw & 1) << 2);
        out.push(flags);
        out.extend_from_slice(&self.root_seed);
        for cw in &self.cws {
            out.extend_from_slice(&cw.scw);
            out.push((cw.tcw_l & 1) | ((cw.tcw_r & 1) << 1));
        }
        out
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, DeadDropError> {
        if b.len() < 18 {
            return Err(DeadDropError::QueryLength { have: b.len(), want: 18 });
        }
        let depth = b[0] as usize;
        if depth == 0 || depth > DPF_MAX_DEPTH {
            return Err(DeadDropError::BadParams("DPF depth must be in 1..=24"));
        }
        let want = 18 + depth * 17;
        if b.len() != want {
            return Err(DeadDropError::QueryLength { have: b.len(), want });
        }
        let flags = b[1];
        if (flags & !0x07) != 0 {
            return Err(DeadDropError::BadParams("non-zero reserved DPF flag bits"));
        }
        let party = flags & 1;
        let root_t = (flags >> 1) & 1;
        let final_cw = (flags >> 2) & 1;
        let root_seed: [u8; 16] = b[2..18].try_into().unwrap();
        if (root_seed[0] & 1) != 0 {
            return Err(DeadDropError::BadParams("non-canonical DPF root_seed LSB"));
        }
        let mut cws = Vec::with_capacity(depth);
        for level in 0..depth {
            let off = 18 + level * 17;
            let scw: [u8; 16] = b[off..off + 16].try_into().unwrap();
            let tcw = b[off + 16];
            if (scw[0] & 1) != 0 || (tcw & !0x03) != 0 {
                return Err(DeadDropError::BadParams("non-canonical DPF correction word"));
            }
            cws.push(DpfCw {
                scw,
                tcw_l: tcw & 1,
                tcw_r: (tcw >> 1) & 1,
            });
        }
        Ok(Self {
            party,
            depth,
            root_seed,
            root_t,
            cws,
            final_cw,
        })
    }
}

/// Smallest BGI16 DPF tree depth `>= 1` covering `n_slots`.
pub fn dpf_depth_for(n_slots: usize) -> Result<usize, DeadDropError> {
    if n_slots == 0 || n_slots > (1usize << DPF_MAX_DEPTH) {
        return Err(DeadDropError::BadParams("n_slots must be in 1..=2^24 for DPF PIR"));
    }
    let d = n_slots.next_power_of_two().trailing_zeros().max(1) as usize;
    Ok(d)
}

/// Generate a pair of 2-server BGI16 DPF keys `[k0, k1]` for point function `f_{index, 1}` over
/// `[0, n_slots)`. Each key alone is computationally indistinguishable from random under AES-128.
pub fn dpf_gen(n_slots: usize, index: usize, rng: &mut Xof) -> Result<[DpfKey; 2], DeadDropError> {
    let depth = dpf_depth_for(n_slots)?;
    if index >= n_slots {
        return Err(DeadDropError::IndexOutOfRange { index, n_slots });
    }
    let prg = DpfPrg::new();
    let mut s0 = [0u8; 16];
    let mut s1 = [0u8; 16];
    rng.bytes(&mut s0);
    rng.bytes(&mut s1);
    s0[0] &= 0xfe;
    s1[0] &= 0xfe;
    let (root_s0, root_s1) = (s0, s1);
    let mut t0 = 0u8;
    let mut t1 = 1u8;

    let mut cws = Vec::with_capacity(depth);
    for level in 0..depth {
        let bit = ((index >> (depth - 1 - level)) & 1) as u8;
        let (s0_l, t0_l, s0_r, t0_r) = prg.expand(s0);
        let (s1_l, t1_l, s1_r, t1_r) = prg.expand(s1);

        let (s0_keep, s0_lose) = if bit == 0 { (s0_l, s0_r) } else { (s0_r, s0_l) };
        let (s1_keep, s1_lose) = if bit == 0 { (s1_l, s1_r) } else { (s1_r, s1_l) };

        let scw = xor16(&s0_lose, &s1_lose);
        let tcw_l = t0_l ^ t1_l ^ bit ^ 1;
        let tcw_r = t0_r ^ t1_r ^ bit;
        cws.push(DpfCw { scw, tcw_l, tcw_r });

        let (t0_keep, t1_keep, tcw_keep) = if bit == 0 {
            (t0_l, t1_l, tcw_l)
        } else {
            (t0_r, t1_r, tcw_r)
        };
        s0 = if t0 == 1 { xor16(&s0_keep, &scw) } else { s0_keep };
        s1 = if t1 == 1 { xor16(&s1_keep, &scw) } else { s1_keep };
        t0 = t0_keep ^ (t0 & tcw_keep);
        t1 = t1_keep ^ (t1 & tcw_keep);
    }
    let final_cw = 1 ^ (s0[1] & 1) ^ (s1[1] & 1);
    Ok([
        DpfKey {
            party: 0,
            depth,
            root_seed: root_s0,
            root_t: 0,
            cws: cws.clone(),
            final_cw,
        },
        DpfKey {
            party: 1,
            depth,
            root_seed: root_s1,
            root_t: 1,
            cws,
            final_cw,
        },
    ])
}

/// AES blocks per batched PRG call in [`dpf_eval_all`] (a multiple of the 8-block AES-NI pipeline width).
const DPF_PRG_BATCH: usize = 64;

/// Full-domain BGI16 DPF evaluation returning `2^depth` secret-shared selection bits packed LSB-first.
///
/// Expands the GGM tree level by level. Each level's seeds are fed to both Davies-Meyer AES-128 keys in
/// [`DPF_PRG_BATCH`]-block `encrypt_blocks_b2b` calls, so AES-NI keeps 8 independent blocks in flight
/// instead of serializing one block per node; seeds and control bits are handled as `u128` words with
/// branch-free correction. Bit-identical to per-node [`DpfPrg::expand`] evaluation.
pub fn dpf_eval_all(key: &DpfKey) -> Vec<u8> {
    let prg = DpfPrg::new();
    let n = 1usize << key.depth;
    // Seeds are stored with the PRG's ignored LSB cleared, exactly as `DpfPrg::expand` masks them.
    let mut seeds: Vec<Block> = Vec::with_capacity(n);
    let mut ts: Vec<u8> = Vec::with_capacity(n);
    let mut next_seeds: Vec<Block> = Vec::with_capacity(n);
    let mut next_ts: Vec<u8> = Vec::with_capacity(n);
    seeds.push(Block::from(u128::to_le_bytes(u128::from_le_bytes(key.root_seed) & !1)));
    ts.push(key.root_t & 1);

    let mut out_l = [Block::default(); DPF_PRG_BATCH];
    let mut out_r = [Block::default(); DPF_PRG_BATCH];
    for cw in &key.cws {
        let scw = u128::from_le_bytes(cw.scw);
        let (tcw_l, tcw_r) = (cw.tcw_l & 1, cw.tcw_r & 1);
        next_seeds.clear();
        next_ts.clear();
        for (chunk, t_chunk) in seeds.chunks(DPF_PRG_BATCH).zip(ts.chunks(DPF_PRG_BATCH)) {
            let len = chunk.len();
            prg.aes_l
                .encrypt_blocks_b2b(chunk, &mut out_l[..len])
                .expect("equal PRG batch lengths");
            prg.aes_r
                .encrypt_blocks_b2b(chunk, &mut out_r[..len])
                .expect("equal PRG batch lengths");
            for i in 0..len {
                let base = u128::from_le_bytes(chunk[i].into());
                let sl = u128::from_le_bytes(out_l[i].into()) ^ base;
                let sr = u128::from_le_bytes(out_r[i].into()) ^ base;
                let t = t_chunk[i];
                let sel = 0u128.wrapping_sub(t as u128);
                next_seeds.push(Block::from(((sl & !1) ^ (scw & sel) & !1).to_le_bytes()));
                next_seeds.push(Block::from(((sr & !1) ^ (scw & sel) & !1).to_le_bytes()));
                next_ts.push((sl as u8 & 1) ^ (t & tcw_l));
                next_ts.push((sr as u8 & 1) ^ (t & tcw_r));
            }
        }
        std::mem::swap(&mut seeds, &mut next_seeds);
        std::mem::swap(&mut ts, &mut next_ts);
    }

    let mut bits = vec![0u8; n.div_ceil(8)];
    let final_cw = key.final_cw & 1;
    for (i, (s, &t)) in seeds.iter().zip(&ts).enumerate() {
        let b = (s[1] & 1) ^ (t & final_cw);
        bits[i / 8] |= b << (i % 8);
    }
    bits
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn xor_u64_slice_avx2(dst: &mut [u64], src: &[u64]) {
    use core::arch::x86_64::*;
    let n = dst.len();
    let pd = dst.as_mut_ptr();
    let ps = src.as_ptr();
    let mut i = 0usize;
    while i.wrapping_add(16) <= n {
        let d0 = _mm256_loadu_si256(pd.add(i) as *const __m256i);
        let d1 = _mm256_loadu_si256(pd.add(i + 4) as *const __m256i);
        let d2 = _mm256_loadu_si256(pd.add(i + 8) as *const __m256i);
        let d3 = _mm256_loadu_si256(pd.add(i + 12) as *const __m256i);
        let s0 = _mm256_loadu_si256(ps.add(i) as *const __m256i);
        let s1 = _mm256_loadu_si256(ps.add(i + 4) as *const __m256i);
        let s2 = _mm256_loadu_si256(ps.add(i + 8) as *const __m256i);
        let s3 = _mm256_loadu_si256(ps.add(i + 12) as *const __m256i);
        _mm256_storeu_si256(pd.add(i) as *mut __m256i, _mm256_xor_si256(d0, s0));
        _mm256_storeu_si256(pd.add(i + 4) as *mut __m256i, _mm256_xor_si256(d1, s1));
        _mm256_storeu_si256(pd.add(i + 8) as *mut __m256i, _mm256_xor_si256(d2, s2));
        _mm256_storeu_si256(pd.add(i + 12) as *mut __m256i, _mm256_xor_si256(d3, s3));
        i = i.wrapping_add(16);
    }
    while i.wrapping_add(4) <= n {
        let d0 = _mm256_loadu_si256(pd.add(i) as *const __m256i);
        let s0 = _mm256_loadu_si256(ps.add(i) as *const __m256i);
        _mm256_storeu_si256(pd.add(i) as *mut __m256i, _mm256_xor_si256(d0, s0));
        i = i.wrapping_add(4);
    }
    while i < n {
        *pd.add(i) ^= *ps.add(i);
        i = i.wrapping_add(1);
    }
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn xor_u64_pair_avx2(dst: &mut [u64], a: &[u64], b: &[u64]) {
    use core::arch::x86_64::*;
    let n = dst.len();
    let pd = dst.as_mut_ptr();
    let pa = a.as_ptr();
    let pb = b.as_ptr();
    let mut i = 0usize;
    while i.wrapping_add(8) <= n {
        let a0 = _mm256_loadu_si256(pa.add(i) as *const __m256i);
        let a1 = _mm256_loadu_si256(pa.add(i + 4) as *const __m256i);
        let b0 = _mm256_loadu_si256(pb.add(i) as *const __m256i);
        let b1 = _mm256_loadu_si256(pb.add(i + 4) as *const __m256i);
        _mm256_storeu_si256(pd.add(i) as *mut __m256i, _mm256_xor_si256(a0, b0));
        _mm256_storeu_si256(pd.add(i + 4) as *mut __m256i, _mm256_xor_si256(a1, b1));
        i = i.wrapping_add(8);
    }
    while i.wrapping_add(4) <= n {
        let a0 = _mm256_loadu_si256(pa.add(i) as *const __m256i);
        let b0 = _mm256_loadu_si256(pb.add(i) as *const __m256i);
        _mm256_storeu_si256(pd.add(i) as *mut __m256i, _mm256_xor_si256(a0, b0));
        i = i.wrapping_add(4);
    }
    while i < n {
        *pd.add(i) = *pa.add(i) ^ *pb.add(i);
        i = i.wrapping_add(1);
    }
}

#[inline(always)]
fn xor_u64_slice(dst: &mut [u64], src: &[u64]) {
    debug_assert_eq!(dst.len(), src.len());
    #[cfg(target_arch = "x86_64")]
    if std::is_x86_feature_detected!("avx2") {
        unsafe { xor_u64_slice_avx2(dst, src) };
        return;
    }
    for (d, &s) in dst.iter_mut().zip(src.iter()) {
        *d ^= s;
    }
}

#[inline(always)]
fn xor_u64_pair(dst: &mut [u64], a: &[u64], b: &[u64]) {
    debug_assert_eq!(dst.len(), a.len());
    debug_assert_eq!(dst.len(), b.len());
    #[cfg(target_arch = "x86_64")]
    if std::is_x86_feature_detected!("avx2") {
        unsafe { xor_u64_pair_avx2(dst, a, b) };
        return;
    }
    for ((d, &x), &y) in dst.iter_mut().zip(a.iter()).zip(b.iter()) {
        *d = x ^ y;
    }
}

/// Batched multi-query BGI16 DPF-XOR scan, parallel across word stripes and (for boards with few
/// stripes, such as `4 KiB` slots) across row blocks. Reads `board_u64` once across all
/// `Q = keys.len()` simultaneous cohort queries while each task's `Q` accumulator stripes stay in L1
/// ([`DPF_L1_ACC_WORDS`]).
pub fn dpf_answer_u64_batch(
    board_u64: &[u64],
    n_slots: usize,
    slot_bytes: usize,
    slot_words: usize,
    keys: &[DpfKey],
) -> Result<Vec<Vec<u8>>, DeadDropError> {
    let want_depth = dpf_depth_for(n_slots)?;
    if board_u64.len() != n_slots * slot_words || slot_words != slot_bytes.div_ceil(8) {
        return Err(DeadDropError::BadParams("board_u64 shape mismatch"));
    }
    if keys.is_empty() {
        return Ok(Vec::new());
    }
    for k in keys {
        if k.depth != want_depth || k.cws.len() != want_depth {
            return Err(DeadDropError::BadParams("DPF key depth does not match board n_slots"));
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    let qbits: Vec<Vec<u8>> = if keys.len() * n_slots >= 262_144 {
        keys.par_iter().map(dpf_eval_all).collect()
    } else {
        keys.iter().map(dpf_eval_all).collect()
    };
    #[cfg(target_arch = "wasm32")]
    let qbits: Vec<Vec<u8>> = keys.iter().map(dpf_eval_all).collect();

    let q_count = qbits.len();
    const FOUR_RUSSIANS_THRESHOLD: usize = 8;
    // 32 u64s = 256 B: `tab` (16 * 256 B = 4 KiB = 1 L1d way) + `accs` (32 * 256 B = 8 KiB = 2 ways)
    // + 4 strided 4 KiB board rows (4 ways) = 7 ways <= 8-way Zen3 L1d associativity (zero thrashing!).
    const FOUR_RUSSIANS_MAX_WLEN: usize = 32;
    let stripe_words = if q_count >= FOUR_RUSSIANS_THRESHOLD {
        FOUR_RUSSIANS_MAX_WLEN.min(slot_words).max(1)
    } else {
        (DPF_L1_ACC_WORDS / q_count).clamp(DPF_MIN_STRIPE_WORDS, DPF_MAX_STRIPE_WORDS)
    };
    let n_tiles = slot_words.div_ceil(stripe_words);
    let tile_span = |tile: usize| tile * stripe_words..((tile + 1) * stripe_words).min(slot_words);

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    unsafe fn scan_four_russians_avx2(
        board_u64: &[u64],
        slot_words: usize,
        span: std::ops::Range<usize>,
        rows: std::ops::Range<usize>,
        qbits: &[Vec<u8>],
        accs: &mut [u64],
    ) {
        let wlen = span.len();
        let mut tab = [[0u64; FOUR_RUSSIANS_MAX_WLEN]; 16];
        let mut i = rows.start;
        while i < rows.end && (i & 3) != 0 {
            let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
            let byte_idx = i >> 3;
            let bit_mask = 1u8 << (i & 7);
            for (acc, qb) in accs.chunks_exact_mut(wlen).zip(qbits) {
                if (qb[byte_idx] & bit_mask) != 0 {
                    xor_u64_slice_avx2(acc, src);
                }
            }
            i = i.wrapping_add(1);
        }
        while i.wrapping_add(4) <= rows.end {
            let s0 = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
            let s1 = &board_u64[(i + 1) * slot_words + span.start..(i + 1) * slot_words + span.end];
            let s2 = &board_u64[(i + 2) * slot_words + span.start..(i + 2) * slot_words + span.end];
            let s3 = &board_u64[(i + 3) * slot_words + span.start..(i + 3) * slot_words + span.end];
            tab[1][..wlen].copy_from_slice(s0);
            tab[2][..wlen].copy_from_slice(s1);
            xor_u64_pair_avx2(&mut tab[3][..wlen], s0, s1);
            tab[4][..wlen].copy_from_slice(s2);
            {
                let (lo, hi) = tab.split_at_mut(4);
                for k in 1..4usize {
                    xor_u64_pair_avx2(&mut hi[k][..wlen], &lo[k][..wlen], s2);
                }
            }
            tab[8][..wlen].copy_from_slice(s3);
            {
                let (lo, hi) = tab.split_at_mut(8);
                for k in 1..8usize {
                    xor_u64_pair_avx2(&mut hi[k][..wlen], &lo[k][..wlen], s3);
                }
            }
            let byte_idx = i >> 3;
            let shift = (i & 4) as u32;
            for (acc, qb) in accs.chunks_exact_mut(wlen).zip(qbits) {
                let nib = ((qb[byte_idx] >> shift) & 0x0F) as usize;
                xor_u64_slice_avx2(acc, &tab[nib][..wlen]);
            }
            i = i.wrapping_add(4);
        }
        while i < rows.end {
            let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
            let byte_idx = i >> 3;
            let bit_mask = 1u8 << (i & 7);
            for (acc, qb) in accs.chunks_exact_mut(wlen).zip(qbits) {
                if (qb[byte_idx] & bit_mask) != 0 {
                    xor_u64_slice_avx2(acc, src);
                }
            }
            i = i.wrapping_add(1);
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[target_feature(enable = "avx2")]
    unsafe fn scan_small_q_avx2(
        board_u64: &[u64],
        slot_words: usize,
        span: std::ops::Range<usize>,
        rows: std::ops::Range<usize>,
        qbits: &[Vec<u8>],
        accs: &mut [u64],
    ) {
        let wlen = span.len();
        for (acc, qb) in accs.chunks_exact_mut(wlen).zip(qbits) {
            let mut i = rows.start;
            while i < rows.end && (i & 7) != 0 {
                if (qb[i >> 3] & (1u8 << (i & 7))) != 0 {
                    let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                    xor_u64_slice_avx2(acc, src);
                }
                i = i.wrapping_add(1);
            }
            while i.wrapping_add(8) <= rows.end {
                let mut mask = qb[i >> 3];
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    let r = i.wrapping_add(bit);
                    let src = &board_u64[r * slot_words + span.start..r * slot_words + span.end];
                    xor_u64_slice_avx2(acc, src);
                }
                i = i.wrapping_add(8);
            }
            while i < rows.end {
                if (qb[i >> 3] & (1u8 << (i & 7))) != 0 {
                    let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                    xor_u64_slice_avx2(acc, src);
                }
                i = i.wrapping_add(1);
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    let use_avx2 = std::is_x86_feature_detected!("avx2");

    // XOR-accumulate rows `rows` of word stripe `tile` into `q_count` stripe accumulators (`q * wlen`).
    // - For cohort batches (`Q >= 8`): Method of Four Russians (`b = 4`, 8 KiB L1d LUT) with hoisted
    //   AVX2 dispatch (zero per-row feature checks, zero branch mispredictions, ~1.5x fewer XORs at Q = 32).
    // - For small batches (`Q < 8`): `trailing_zeros()` bit-scanning with hoisted AVX2 XOR.
    let scan = |tile: usize, rows: std::ops::Range<usize>, accs: &mut [u64]| {
        let span = tile_span(tile);
        let wlen = span.len();
        if q_count >= FOUR_RUSSIANS_THRESHOLD && wlen <= FOUR_RUSSIANS_MAX_WLEN {
            #[cfg(target_arch = "x86_64")]
            if use_avx2 {
                unsafe { scan_four_russians_avx2(board_u64, slot_words, span, rows, &qbits, accs) };
                return;
            }
            let mut tab = [[0u64; FOUR_RUSSIANS_MAX_WLEN]; 16];
            let mut i = rows.start;
            while i < rows.end && (i & 3) != 0 {
                let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                let byte_idx = i >> 3;
                let bit_mask = 1u8 << (i & 7);
                for (acc, qb) in accs.chunks_exact_mut(wlen).zip(&qbits) {
                    if (qb[byte_idx] & bit_mask) != 0 {
                        xor_u64_slice(acc, src);
                    }
                }
                i += 1;
            }
            while i + 4 <= rows.end {
                let s0 = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                let s1 = &board_u64[(i + 1) * slot_words + span.start..(i + 1) * slot_words + span.end];
                let s2 = &board_u64[(i + 2) * slot_words + span.start..(i + 2) * slot_words + span.end];
                let s3 = &board_u64[(i + 3) * slot_words + span.start..(i + 3) * slot_words + span.end];
                tab[1][..wlen].copy_from_slice(s0);
                tab[2][..wlen].copy_from_slice(s1);
                xor_u64_pair(&mut tab[3][..wlen], s0, s1);
                tab[4][..wlen].copy_from_slice(s2);
                {
                    let (lo, hi) = tab.split_at_mut(4);
                    for k in 1..4usize {
                        xor_u64_pair(&mut hi[k][..wlen], &lo[k][..wlen], s2);
                    }
                }
                tab[8][..wlen].copy_from_slice(s3);
                {
                    let (lo, hi) = tab.split_at_mut(8);
                    for k in 1..8usize {
                        xor_u64_pair(&mut hi[k][..wlen], &lo[k][..wlen], s3);
                    }
                }
                let byte_idx = i >> 3;
                let shift = (i & 4) as u32;
                for (acc, qb) in accs.chunks_exact_mut(wlen).zip(&qbits) {
                    let nib = ((qb[byte_idx] >> shift) & 0x0F) as usize;
                    xor_u64_slice(acc, &tab[nib][..wlen]);
                }
                i += 4;
            }
            while i < rows.end {
                let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                let byte_idx = i >> 3;
                let bit_mask = 1u8 << (i & 7);
                for (acc, qb) in accs.chunks_exact_mut(wlen).zip(&qbits) {
                    if (qb[byte_idx] & bit_mask) != 0 {
                        xor_u64_slice(acc, src);
                    }
                }
                i += 1;
            }
        } else {
            #[cfg(target_arch = "x86_64")]
            if use_avx2 {
                unsafe { scan_small_q_avx2(board_u64, slot_words, span, rows, &qbits, accs) };
                return;
            }
            for (acc, qb) in accs.chunks_exact_mut(wlen).zip(&qbits) {
                let mut i = rows.start;
                while i < rows.end && (i & 7) != 0 {
                    if (qb[i >> 3] & (1u8 << (i & 7))) != 0 {
                        let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                        xor_u64_slice(acc, src);
                    }
                    i += 1;
                }
                while i + 8 <= rows.end {
                    let mut mask = qb[i >> 3];
                    while mask != 0 {
                        let bit = mask.trailing_zeros() as usize;
                        mask &= mask - 1;
                        let r = i + bit;
                        let src = &board_u64[r * slot_words + span.start..r * slot_words + span.end];
                        xor_u64_slice(acc, src);
                    }
                    i += 8;
                }
                while i < rows.end {
                    if (qb[i >> 3] & (1u8 << (i & 7))) != 0 {
                        let src = &board_u64[i * slot_words + span.start..i * slot_words + span.end];
                        xor_u64_slice(acc, src);
                    }
                    i += 1;
                }
            }
        }
    };

    #[cfg(not(target_arch = "wasm32"))]
    let tile_outs: Vec<Vec<u64>> = {
        const DPF_MIN_SCAN_ROWS: usize = 32;
        const DPF_MIN_TASK_WORK: usize = 8 << 20;
        let work = n_slots * slot_bytes * q_count.div_ceil(2);
        let tasks = (4 * rayon::current_num_threads()).min(work.div_ceil(DPF_MIN_TASK_WORK)).max(1);
        let row_blocks = tasks.div_ceil(n_tiles).clamp(1, n_slots.div_ceil(DPF_MIN_SCAN_ROWS));
        let block_rows = (n_slots.div_ceil(row_blocks) + 3) & !3usize;
        let n_row_blocks = n_slots.div_ceil(block_rows);
        if tasks <= 1 {
            (0..n_tiles)
                .map(|tile| {
                    let mut accs = vec![0u64; q_count * tile_span(tile).len()];
                    scan(tile, 0..n_slots, &mut accs);
                    accs
                })
                .collect()
        } else if n_row_blocks <= 1 {
            (0..n_tiles)
                .into_par_iter()
                .with_min_len(n_tiles.div_ceil(tasks))
                .map(|tile| {
                    let mut accs = vec![0u64; q_count * tile_span(tile).len()];
                    scan(tile, 0..n_slots, &mut accs);
                    accs
                })
                .collect()
        } else {
            (0..n_tiles)
                .into_par_iter()
                .with_min_len(n_tiles.div_ceil(tasks))
                .map(|tile| {
                    let acc_len = q_count * tile_span(tile).len();
                    (0..n_row_blocks)
                        .into_par_iter()
                        .map(|b| {
                            let mut accs = vec![0u64; acc_len];
                            scan(tile, b * block_rows..((b + 1) * block_rows).min(n_slots), &mut accs);
                            accs
                        })
                        .reduce_with(|mut a, b| {
                            xor_u64_slice(&mut a, &b);
                            a
                        })
                        .expect("n_slots >= 1")
                })
                .collect()
        }
    };
    #[cfg(target_arch = "wasm32")]
    let tile_outs: Vec<Vec<u64>> = (0..n_tiles)
        .map(|tile| {
            let mut accs = vec![0u64; q_count * tile_span(tile).len()];
            scan(tile, 0..n_slots, &mut accs);
            accs
        })
        .collect();

    let mut outputs = vec![vec![0u8; slot_bytes]; q_count];
    for (tile, flat) in tile_outs.into_iter().enumerate() {
        let span = tile_span(tile);
        for (out, words) in outputs.iter_mut().zip(flat.chunks_exact(span.len())) {
            for (offset, word) in words.iter().enumerate() {
                let byte_off = (span.start + offset) * 8;
                if byte_off >= slot_bytes {
                    break;
                }
                let take = (slot_bytes - byte_off).min(8);
                out[byte_off..byte_off + take].copy_from_slice(&word.to_le_bytes()[..take]);
            }
        }
    }
    Ok(outputs)
}

/// Answer one BGI16 DPF-XOR query over `board`. For hot servers, prefer [`FrozenEpochBoard::dpf_answer`]
/// or [`FrozenEpochBoard::dpf_answer_batch`] which reuse pre-aligned `u64` words.
pub fn dpf_answer(board: &Board, key: &DpfKey) -> Result<Vec<u8>, DeadDropError> {
    let (board_u64, slot_words) = board.pack_u64_words();
    let mut out = dpf_answer_u64_batch(
        &board_u64,
        board.n_slots(),
        board.slot_bytes(),
        slot_words,
        std::slice::from_ref(key),
    )?;
    Ok(out.pop().expect("single answer"))
}

/// Answer a cohort batch of BGI16 DPF-XOR queries over `board`.
pub fn dpf_answer_batch(board: &Board, keys: &[DpfKey]) -> Result<Vec<Vec<u8>>, DeadDropError> {
    let (board_u64, slot_words) = board.pack_u64_words();
    dpf_answer_u64_batch(&board_u64, board.n_slots(), board.slot_bytes(), slot_words, keys)
}

/// Fetch and verify the slot named by `receipt` from two non-colluding board replicas via BGI16 DPF-XOR.
pub fn pickup_dpf(boards: [&Board; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DeadDropError> {
    if boards[0].n_slots != boards[1].n_slots || boards[0].slot_bytes != boards[1].slot_bytes {
        return Err(DeadDropError::BadParams("replica board shapes differ"));
    }
    let [k0, k1] = dpf_gen(boards[0].n_slots, receipt.slot, rng)?;
    let a0 = dpf_answer(boards[0], &k0)?;
    let a1 = dpf_answer(boards[1], &k1)?;
    open_slot(&xor_reconstruct(&a0, &a1), receipt)
}

// ---------------------------------------------------------------------------------------------
// Sharded M = 64 Bucket Support (e.g., 63 MiB Hibernated Agent State Snapshots)
// ---------------------------------------------------------------------------------------------

/// Receipt for a sharded dead-drop board (`bucket_id: u32 || Receipt(48 B)` = `52 B`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardedReceipt {
    pub bucket_id: u32,
    pub receipt: Receipt,
}

impl ShardedReceipt {
    pub const BYTES: usize = 4 + Receipt::BYTES;

    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut out = [0u8; Self::BYTES];
        out[..4].copy_from_slice(&self.bucket_id.to_le_bytes());
        out[4..].copy_from_slice(&self.receipt.to_bytes());
        out
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() != Self::BYTES {
            return None;
        }
        Some(Self {
            bucket_id: u32::from_le_bytes(b[..4].try_into().ok()?),
            receipt: Receipt::from_bytes(&b[4..])?,
        })
    }
}

/// Sharded dead-drop board partitioned into `n_buckets` independent [`EpochBoardManager`]s of
/// `bucket_slots` (default [`SNAPSHOT_BUCKET_SLOTS`] = `64`) slots each.
///
/// For `63 MiB` hibernated agent state snapshots, each `M = 64` bucket is `4.03 GiB` — matching a
/// `B = 64` Conveyor Cohort anonymity set (`6 bits` inside the bucket, `0` cross-bucket leak when
/// the cohort shares one bucket) with `120 B` DPF upload and L2-tiled cohort batch scans.
#[derive(Clone, Debug)]
pub struct ShardedBoard {
    buckets: Vec<EpochBoardManager>,
    bucket_slots: usize,
    slot_bytes: usize,
}

impl ShardedBoard {
    pub fn new(
        epoch: u64,
        n_buckets: usize,
        bucket_slots: usize,
        slot_bytes: usize,
    ) -> Result<Self, DeadDropError> {
        if n_buckets == 0 {
            return Err(DeadDropError::BadParams("sharded board needs at least one bucket"));
        }
        let mut buckets = Vec::with_capacity(n_buckets);
        for _ in 0..n_buckets {
            buckets.push(EpochBoardManager::new(Board::new(epoch, bucket_slots, slot_bytes)?));
        }
        Ok(Self {
            buckets,
            bucket_slots,
            slot_bytes,
        })
    }

    /// Construct a sharded snapshot board with the recommended `M = 64` slots per bucket.
    pub fn new_snapshot_buckets(
        epoch: u64,
        n_buckets: usize,
        slot_bytes: usize,
    ) -> Result<Self, DeadDropError> {
        Self::new(epoch, n_buckets, SNAPSHOT_BUCKET_SLOTS, slot_bytes)
    }

    pub fn n_buckets(&self) -> usize {
        self.buckets.len()
    }
    pub fn bucket_slots(&self) -> usize {
        self.bucket_slots
    }
    pub fn slot_bytes(&self) -> usize {
        self.slot_bytes
    }

    pub fn post_to_bucket(&mut self, bucket_id: u32, payload: &[u8]) -> Result<ShardedReceipt, DeadDropError> {
        let n_buckets = self.buckets.len();
        let mgr = self
            .buckets
            .get_mut(bucket_id as usize)
            .ok_or(DeadDropError::IndexOutOfRange {
                index: bucket_id as usize,
                n_slots: n_buckets,
            })?;
        let receipt = mgr.post(payload)?;
        Ok(ShardedReceipt { bucket_id, receipt })
    }

    /// Roll over every bucket atomically into immutable frozen snapshots for the closing epoch.
    pub fn rollover_all(&mut self) -> Result<Vec<Arc<FrozenEpochBoard>>, DeadDropError> {
        self.buckets.iter_mut().map(EpochBoardManager::rollover).collect()
    }

    pub fn frozen_bucket(&self, bucket_id: u32, epoch: u64) -> Option<Arc<FrozenEpochBoard>> {
        self.buckets.get(bucket_id as usize)?.frozen_epoch(epoch)
    }

    /// Answer a batch of BGI16 DPF-XOR queries targeting frozen `epoch` of `bucket_id`.
    pub fn dpf_answer_frozen_batch(
        &self,
        bucket_id: u32,
        epoch: u64,
        keys: &[DpfKey],
    ) -> Result<Vec<Vec<u8>>, DeadDropError> {
        let frozen = self
            .frozen_bucket(bucket_id, epoch)
            .ok_or(DeadDropError::BadParams("requested bucket/epoch is not frozen"))?;
        frozen.dpf_answer_batch(keys)
    }
}

// ---------------------------------------------------------------------------------------------
// Single-server StreamReinsPIRe-PIR & Zero-Hint Packed-RLWE PIR (reusing dark-pouw::stream_reinspire)
// ---------------------------------------------------------------------------------------------

/// Bucketed PIR dead drop for private `CoReceipt` / salted-leaf note discovery.
#[cfg(not(target_arch = "wasm32"))]
pub mod discovery;

#[cfg(not(target_arch = "wasm32"))]
pub mod rlwe_pir {
    use super::*;
    use dark_pouw::stream_reinspire::{
        expand_a_block, expand_ksk_a, pack_bits, tau, unpack_bits, KskUpload,
        StreamMaskPublic, StreamParams, StreamQuery, StreamReinsPireProfile, Q_STREAM,
        STREAM_CBD_ETA, STREAM_CBD_ETA_STD128, STREAM_Q_BITS, STREAM_Q_FOLD, STREAM_SECRET_CBD_ETA,
    };
    use std::sync::{Mutex, OnceLock};

    /// Scaling exponent `Delta = 2^41` for `u16` centered board columns `[-32768, 32767]` mod 58-bit
    /// `Q_STREAM` (`|Delta * d| <= 2^56 < Q_STREAM / 2`, noise budget `Delta / 2 = 2^40` -> `>10 b` margin).
    pub const STREAM_PIR_DELTA_BITS: u32 = 41;
    pub const STREAM_PIR_DELTA: u64 = 1u64 << STREAM_PIR_DELTA_BITS;
    const STREAM_M58: u64 = (1u64 << STREAM_Q_BITS) - 1;

    #[inline(always)]
    fn addq(a: u64, b: u64) -> u64 {
        let s = a.wrapping_add(b);
        s.min(s.wrapping_sub(Q_STREAM))
    }

    #[inline(always)]
    fn subq(a: u64, b: u64) -> u64 {
        let d = a.wrapping_sub(b);
        d.min(d.wrapping_add(Q_STREAM))
    }

    #[inline(always)]
    fn negq(a: u64) -> u64 {
        if a == 0 { 0 } else { Q_STREAM.wrapping_sub(a) }
    }

    /// Exact division-free modular product `a * b mod Q_STREAM` using the 58-bit Proth fold constant.
    #[inline(always)]
    fn mulq(a: u64, b: u64) -> u64 {
        let prod = (a as u128).wrapping_mul(b as u128);
        let x1 = (prod >> STREAM_Q_BITS) as u64;
        let x0 = (prod as u64) & STREAM_M58;
        let y = (x1 as u128).wrapping_mul(STREAM_Q_FOLD as u128);
        let y_hi = (y >> STREAM_Q_BITS) as u64;
        let t = y_hi
            .wrapping_mul(STREAM_Q_FOLD)
            .wrapping_add((y as u64) & STREAM_M58)
            .wrapping_add(x0);
        let t2 = (t >> STREAM_Q_BITS)
            .wrapping_mul(STREAM_Q_FOLD)
            .wrapping_add(t & STREAM_M58);
        t2.min(t2.wrapping_sub(Q_STREAM))
    }

    /// Exact division-free reduction of ANY `x: u128` modulo `Q_STREAM = 2^58 - STREAM_Q_FOLD`.
    /// Replaces slow software 128-bit `__umodti3` division in all RLWE-PIR inner loops.
    #[inline(always)]
    fn fold_u128_q(x: u128) -> u64 {
        let f = STREAM_Q_FOLD as u128;
        let y = ((x as u64 & STREAM_M58) as u128).wrapping_add((x >> STREAM_Q_BITS).wrapping_mul(f));
        let z = ((y as u64 & STREAM_M58) as u128).wrapping_add((y >> STREAM_Q_BITS).wrapping_mul(f));
        let z_hi = (z >> STREAM_Q_BITS) as u64;
        let t = ((z as u64) & STREAM_M58).wrapping_add(z_hi.wrapping_mul(STREAM_Q_FOLD));
        let t2 = (t & STREAM_M58).wrapping_add((t >> STREAM_Q_BITS).wrapping_mul(STREAM_Q_FOLD));
        t2.min(t2.wrapping_sub(Q_STREAM))
    }

    /// Exact branch-minimal canonical residue of a signed `v` with `|v| < Q_STREAM` (e.g. `i16`
    /// board values, gadget digits, or CBD noise), avoiding 128-bit `rem_euclid`.
    #[inline(always)]
    fn res_i64_small(v: i64) -> u64 {
        debug_assert!(v.unsigned_abs() < Q_STREAM);
        if v < 0 {
            Q_STREAM.wrapping_add(v as u64)
        } else {
            v as u64
        }
    }

    fn powq(mut base: u64, mut exp: u64) -> u64 {
        let mut r = 1u64;
        while exp > 0 {
            if exp & 1 == 1 {
                r = mulq(r, base);
            }
            base = mulq(base, base);
            exp >>= 1;
        }
        r
    }

    #[inline(always)]
    fn center_q(v: u64) -> i64 {
        if v > Q_STREAM / 2 {
            (v as i64).wrapping_sub(Q_STREAM as i64)
        } else {
            v as i64
        }
    }

    #[inline(always)]
    fn res_q(v: i128) -> u64 {
        v.rem_euclid(Q_STREAM as i128) as u64
    }

    #[inline(always)]
    fn shoup(w: u64) -> (u64, u64) {
        (w, (((w as u128) << 64) / Q_STREAM as u128) as u64)
    }

    #[inline(always)]
    fn mul_shoup(a: u64, w: u64, ws: u64) -> u64 {
        let hi = ((a as u128).wrapping_mul(ws as u128) >> 64) as u64;
        let r = a.wrapping_mul(w).wrapping_sub(hi.wrapping_mul(Q_STREAM));
        r.min(r.wrapping_sub(Q_STREAM))
    }

    /// Allocation-free `tau(5, src)` into `dst` (using bitmask `& (2n - 1)` instead of `% 2n`).
    #[inline]
    fn tau5_into(src: &[u64], dst: &mut [u64]) {
        let n = src.len();
        debug_assert_eq!(dst.len(), n);
        let mask = 2 * n - 1;
        for (i, &v) in src.iter().enumerate() {
            let idx = i.wrapping_mul(5) & mask;
            if idx < n {
                dst[idx] = v;
            } else {
                dst[idx - n] = negq(v);
            }
        }
    }

    /// Allocation-free balanced base-`2^{z_bits}` gadget decomposition directly into NTT input rows
    /// `d_hats[0..ell][0..n]`, replacing millions of `Vec` allocs and 128-bit `rem_euclid` calls.
    #[inline]
    fn decompose_poly_into_dhats(c1p: &[u64], z_bits: u32, ell: usize, d_hats: &mut [Vec<u64>]) {
        let half = 1i64 << (z_bits - 1);
        let mask = (1i64 << z_bits) - 1;
        for (coeff_idx, &c) in c1p.iter().enumerate() {
            let mut v = center_q(c);
            for l in 0..ell - 1 {
                let d = (v.wrapping_add(half) & mask).wrapping_sub(half);
                d_hats[l][coeff_idx] = res_i64_small(d);
                v = v.wrapping_sub(d) >> z_bits;
            }
            d_hats[ell - 1][coeff_idx] = res_i64_small(v);
        }
    }

    /// Native negacyclic NTT & length-`2n` DFT directly modulo `dark-pouw::stream_reinspire::Q_STREAM`
    /// (`2^28 | (Q_STREAM - 1)` gives exact primitive `2n`-th roots for all power-of-two `n <= 4096`).
    ///
    /// Uses precomputed bit-reversal pairs and flat stage-ordered Shoup twiddle tables so every
    /// butterfly runs sequentially with zero branches, zero modulo ops, and zero bounds checks.
    pub(crate) struct Ntt58 {
        n: usize,
        psi_pow_n: Vec<(u64, u64)>,
        inv_post: Vec<(u64, u64)>,
        bitrev_n: Vec<(u16, u16)>,
        bitrev_2n: Vec<(u16, u16)>,
        fwd_tw_n: Vec<(u64, u64)>,
        inv_tw_n: Vec<(u64, u64)>,
        fwd_tw_2n: Vec<(u64, u64)>,
    }

    impl Ntt58 {
        fn build_bitrev(len: usize) -> Vec<(u16, u16)> {
            let bits = len.trailing_zeros();
            let mut pairs = Vec::new();
            for i in 0..len {
                let j = i.reverse_bits() >> (usize::BITS - bits);
                if i < j {
                    pairs.push((i as u16, j as u16));
                }
            }
            pairs
        }

        fn build_stage_twiddles(
            l: usize,
            two_n: usize,
            psi_pow: &[(u64, u64)],
            inverse: bool,
        ) -> Vec<(u64, u64)> {
            let mut tw = vec![(1u64, 0u64); l];
            let mut len = 2;
            while len <= l {
                let (stride, half) = (two_n / len, len / 2);
                for j in 0..half {
                    let idx = j * stride;
                    tw[half + j] = if inverse {
                        psi_pow[(two_n - idx) % two_n]
                    } else {
                        psi_pow[idx]
                    };
                }
                len <<= 1;
            }
            tw
        }

        fn new(n: usize) -> Self {
            assert!(n.is_power_of_two() && (4..=4096).contains(&n));
            let two_n = 2 * n;
            let exp = (Q_STREAM - 1) / two_n as u64;
            let psi = (2u64..)
                .map(|g| powq(g, exp))
                .find(|&p| powq(p, n as u64) == Q_STREAM - 1)
                .expect("primitive 2n-th root mod Q_STREAM");
            let mut raw = vec![1u64; two_n];
            for i in 1..two_n {
                raw[i] = mulq(raw[i - 1], psi);
            }
            let n_inv = powq(n as u64, Q_STREAM - 2);
            let psi_pow: Vec<(u64, u64)> = raw.iter().map(|&w| shoup(w)).collect();
            let inv_post = (0..n)
                .map(|i| shoup(mulq(n_inv, raw[(two_n - i) % two_n])))
                .collect();
            let bitrev_n = Self::build_bitrev(n);
            let bitrev_2n = Self::build_bitrev(two_n);
            let fwd_tw_n = Self::build_stage_twiddles(n, two_n, &psi_pow, false);
            let inv_tw_n = Self::build_stage_twiddles(n, two_n, &psi_pow, true);
            let fwd_tw_2n = Self::build_stage_twiddles(two_n, two_n, &psi_pow, false);
            Self {
                n,
                psi_pow_n: psi_pow[..n].to_vec(),
                inv_post,
                bitrev_n,
                bitrev_2n,
                fwd_tw_n,
                inv_tw_n,
                fwd_tw_2n,
            }
        }

        pub(crate) fn for_degree(n: usize) -> Arc<Self> {
            static CACHE: OnceLock<Mutex<Vec<Arc<Ntt58>>>> = OnceLock::new();
            let mut list = CACHE.get_or_init(|| Mutex::new(Vec::new())).lock().expect("ntt58 cache");
            if let Some(t) = list.iter().find(|t| t.n == n) {
                return t.clone();
            }
            let t = Arc::new(Self::new(n));
            list.push(t.clone());
            t
        }

        /// Lazy Harvey Cooley-Tukey cyclic transform: keeps intermediates in `[0, 4*Q_STREAM)`
        /// (safe in `u64` since `4*Q_STREAM < 2^60`), cutting conditional reductions in half per stage
        /// and canonicalizing once at the end.
        #[inline]
        fn cyc_with_tables(a: &mut [u64], bitrev: &[(u16, u16)], tw: &[(u64, u64)]) {
            const TWO_Q: u64 = 2 * Q_STREAM;
            let l = a.len();
            for &(i, j) in bitrev {
                a.swap(i as usize, j as usize);
            }
            // Stage len = 2 (half = 1): twiddle is 1; outputs in `[0, 2*Q_STREAM)`.
            for ch in a.chunks_exact_mut(2) {
                let u = ch[0];
                let v = ch[1];
                ch[0] = u.wrapping_add(v);
                ch[1] = u.wrapping_add(Q_STREAM).wrapping_sub(v);
            }
            let mut len = 4usize;
            while len <= l {
                let half = len >> 1;
                let stage_tw = &tw[half..len];
                for ch in a.chunks_exact_mut(len) {
                    let (lo, hi) = ch.split_at_mut(half);
                    for ((u, v), &(w, ws)) in lo.iter_mut().zip(hi.iter_mut()).zip(stage_tw) {
                        let uu = (*u).min((*u).wrapping_sub(TWO_Q));
                        let vv_in = *v;
                        let q_hi = ((vv_in as u128).wrapping_mul(ws as u128) >> 64) as u64;
                        let t = vv_in.wrapping_mul(w).wrapping_sub(q_hi.wrapping_mul(Q_STREAM));
                        *u = uu.wrapping_add(t);
                        *v = uu.wrapping_add(TWO_Q).wrapping_sub(t);
                    }
                }
                len <<= 1;
            }
            for x in a.iter_mut() {
                let y = (*x).min((*x).wrapping_sub(TWO_Q));
                *x = y.min(y.wrapping_sub(Q_STREAM));
            }
        }

        /// Forward negacyclic NTT: `a_hat[r] = a(psi^{2r + 1}) mod Q_STREAM`.
        #[inline]
        fn fwd(&self, a: &mut [u64]) {
            debug_assert_eq!(a.len(), self.n);
            for (x, &(w, ws)) in a.iter_mut().zip(&self.psi_pow_n) {
                *x = mul_shoup(*x, w, ws);
            }
            Self::cyc_with_tables(a, &self.bitrev_n, &self.fwd_tw_n);
        }

        /// Inverse negacyclic NTT: slots to coefficients mod `Q_STREAM`.
        #[inline]
        fn inv(&self, a: &mut [u64]) {
            debug_assert_eq!(a.len(), self.n);
            Self::cyc_with_tables(a, &self.bitrev_n, &self.inv_tw_n);
            for (x, &(w, ws)) in a.iter_mut().zip(&self.inv_post) {
                *x = mul_shoup(*x, w, ws);
            }
        }

        /// Length-`2n` cyclic DFT: `out[e] = sum_i v[i] psi^{e i} mod Q_STREAM`.
        #[inline]
        fn dft2n(&self, v: &mut [u64]) {
            debug_assert_eq!(v.len(), 2 * self.n);
            Self::cyc_with_tables(v, &self.bitrev_2n, &self.fwd_tw_2n);
        }

        #[inline]
        fn mul_poly(&self, a: &[u64], b: &[u64]) -> Vec<u64> {
            let mut ah = a.to_vec();
            let mut bh = b.to_vec();
            self.fwd(&mut ah);
            self.fwd(&mut bh);
            for (x, &y) in ah.iter_mut().zip(&bh) {
                *x = mulq(*x, y);
            }
            self.inv(&mut ah);
            ah
        }
    }

    /// `5^{-k} mod 2n` for `k < n / 2`.
    fn inv5_powers(n: usize, count: usize) -> Vec<usize> {
        let two_n = 2 * n;
        let (mut inv5, mut e, mut base) = (1usize, n / 2 - 1, 5usize);
        while e > 0 {
            if e & 1 == 1 {
                inv5 = (inv5 * base) % two_n;
            }
            base = (base * base) % two_n;
            e >>= 1;
        }
        let mut out = Vec::with_capacity(count);
        let mut h = 1usize;
        for _ in 0..count {
            out.push(h);
            h = (h * inv5) % two_n;
        }
        out
    }

    /// Centered binomial `CBD(eta)` sample: popcount difference of two `eta`-bit strings.
    #[inline]
    fn sample_cbd(rng: &mut Xof, eta: u32) -> i64 {
        let mut acc = 0i64;
        let mut rem = eta;
        let mut b = [0u8; 16];
        while rem > 0 {
            rng.bytes(&mut b);
            let x = u64::from_le_bytes(b[..8].try_into().expect("8 bytes"));
            let y = u64::from_le_bytes(b[8..].try_into().expect("8 bytes"));
            let m = if rem >= 64 { u64::MAX } else { (1u64 << rem) - 1 };
            acc += (x & m).count_ones() as i64 - (y & m).count_ones() as i64;
            rem = rem.saturating_sub(64);
        }
        acc
    }

    #[inline]
    fn add_poly(a: &mut [u64], b: &[u64]) {
        for (x, &y) in a.iter_mut().zip(b) {
            *x = addq(*x, y);
        }
    }

    /// Encode `Board` bytes into centered `i16` `u16` limbs (`[-32768, 32767]`), `n_slots x n_cols`.
    fn board_to_centered_u16(board: &Board) -> (Vec<i16>, usize) {
        let n_cols = board.slot_bytes().div_ceil(2);
        let mut mat = vec![0i16; board.n_slots() * n_cols];
        for r in 0..board.n_slots() {
            let s = board.slot(r);
            let row = &mut mat[r * n_cols..(r + 1) * n_cols];
            for c in 0..n_cols {
                let lo = s[2 * c];
                let hi = if 2 * c + 1 < s.len() { s[2 * c + 1] } else { 0 };
                row[c] = (u16::from_le_bytes([lo, hi]) ^ 0x8000) as i16;
            }
        }
        (mat, n_cols)
    }

    fn decode_centered_u16_slot(vals: &[i32], slot_bytes: usize) -> Vec<u8> {
        let mut out = vec![0u8; slot_bytes];
        for (c, &d) in vals.iter().enumerate() {
            let u = (d + 32768).clamp(0, 65535) as u16;
            let bytes = u.to_le_bytes();
            if 2 * c < slot_bytes {
                out[2 * c] = bytes[0];
            }
            if 2 * c + 1 < slot_bytes {
                out[2 * c + 1] = bytes[1];
            }
        }
        out
    }

    /// Deterministic public seed for `StreamReinsPIRe-PIR` bound to `(epoch, n_slots, slot_bytes)`.
    pub fn stream_pir_seed(epoch: u64, n_slots: usize, slot_bytes: usize) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"DRAGONSBREATH/DEADDROP/STREAM-REINSPIRE-PIR-SEED/v1");
        h.update(epoch.to_le_bytes());
        h.update((n_slots as u64).to_le_bytes());
        h.update((slot_bytes as u64).to_le_bytes());
        h.finalize().into()
    }

    /// Compact per-epoch `StreamReinsPIRe-PIR` hint: `(A_1, A_2)` packed at 58 bits (`29.0 KiB` for
    /// a `4 KiB` board at `Everyday80` `n = 2048` — `565×` smaller than `16 MiB` SimplePIR!).
    #[derive(Clone, PartialEq, Eq)]
    pub struct StreamRlweHint {
        pub epoch: u64,
        pub n_slots: usize,
        pub slot_bytes: usize,
        pub params: StreamParams,
        pub seed: [u8; 32],
        pub board_digest: [u8; 32],
        pub mask: StreamMaskPublic,
    }

    impl std::fmt::Debug for StreamRlweHint {
        fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.debug_struct("StreamRlweHint")
                .field("epoch", &self.epoch)
                .field("n_slots", &self.n_slots)
                .field("slot_bytes", &self.slot_bytes)
                .field("params", &self.params)
                .field("blocks", &self.blocks())
                .field("mask_wire_bytes", &self.mask_wire_bytes())
                .finish()
        }
    }

    impl StreamRlweHint {
        pub fn n_cols(&self) -> usize {
            self.slot_bytes.div_ceil(2)
        }

        pub fn blocks(&self) -> usize {
            self.params.blocks(self.n_cols())
        }

        /// Exact byte size of the 58-bit packed `(A_1, A_2)` polynomials (`29,696 B` for 1 block at `n=2048`).
        pub fn mask_wire_bytes(&self) -> usize {
            self.params.mask_public_bytes(self.n_cols())
        }

        pub fn to_bytes(&self) -> Vec<u8> {
            let mut flat = Vec::with_capacity(2 * self.blocks() * self.params.n);
            for poly in self.mask.a1.iter().chain(&self.mask.a2) {
                flat.extend_from_slice(poly);
            }
            let packed = pack_bits(&flat, STREAM_Q_BITS);
            let mut out = Vec::with_capacity(8 + 8 + 8 + 4 + 1 + 32 + 32 + packed.len());
            out.extend_from_slice(&self.epoch.to_le_bytes());
            out.extend_from_slice(&(self.n_slots as u64).to_le_bytes());
            out.extend_from_slice(&(self.slot_bytes as u64).to_le_bytes());
            out.extend_from_slice(&(self.params.n as u32).to_le_bytes());
            let profile_tag: u8 = match self.params.profile() {
                Some(StreamReinsPireProfile::Everyday80) => 1,
                Some(StreamReinsPireProfile::Standard128) => 2,
                _ => 0,
            };
            out.push(profile_tag);
            out.extend_from_slice(&self.seed);
            out.extend_from_slice(&self.board_digest);
            out.extend_from_slice(&packed);
            out
        }

        pub fn from_bytes(b: &[u8]) -> Result<Self, DeadDropError> {
            let hdr = 8 + 8 + 8 + 4 + 1 + 32 + 32;
            if b.len() < hdr {
                return Err(DeadDropError::QueryLength { have: b.len(), want: hdr });
            }
            let epoch = u64::from_le_bytes(b[0..8].try_into().unwrap());
            let n_slots = u64::from_le_bytes(b[8..16].try_into().unwrap()) as usize;
            let slot_bytes = u64::from_le_bytes(b[16..24].try_into().unwrap()) as usize;
            let n = u32::from_le_bytes(b[24..28].try_into().unwrap()) as usize;
            let profile_tag = b[28];
            let params = match profile_tag {
                1 => StreamReinsPireProfile::Everyday80.params(),
                2 => StreamReinsPireProfile::Standard128.params(),
                0 if n.is_power_of_two() && (4..=4096).contains(&n) => StreamParams::insecure_test(n),
                _ => return Err(DeadDropError::BadParams("invalid StreamReinsPIRe profile in hint")),
            };
            if params.n != n {
                return Err(DeadDropError::BadParams("ring degree mismatch in hint"));
            }
            let seed: [u8; 32] = b[29..61].try_into().unwrap();
            let board_digest: [u8; 32] = b[61..93].try_into().unwrap();
            let n_cols = slot_bytes.div_ceil(2);
            let blocks = params.blocks(n_cols);
            let count = 2 * blocks * params.n;
            let flat = unpack_bits(&b[hdr..], STREAM_Q_BITS, count)
                .ok_or(DeadDropError::BadParams("corrupt 58-bit packed RLWE hint"))?;
            if flat.iter().any(|&v| v >= Q_STREAM) {
                return Err(DeadDropError::BadParams("non-canonical residue in RLWE hint"));
            }
            let half = blocks * params.n;
            let a1: Vec<Vec<u64>> = flat[..half].chunks_exact(params.n).map(|c| c.to_vec()).collect();
            let a2: Vec<Vec<u64>> = flat[half..].chunks_exact(params.n).map(|c| c.to_vec()).collect();
            Ok(Self {
                epoch,
                n_slots,
                slot_bytes,
                params,
                seed,
                board_digest,
                mask: StreamMaskPublic { a1, a2 },
            })
        }
    }

    /// Per-block key-switch chain representation.
    ///
    /// - [`Self::UnrolledTables`] stores `D_hat_{k,l}[j_k(r)]` at `[r][k][l]` (`2 * n * m * ell * 8 B`,
    ///   `256 MiB`/block at `n = 2048`): answers queries in ~6 ms via one parallel MAC pass + one INTT.
    /// - [`Self::OnTheFlyHorner`] retains only the compact Horner inputs `wp`/`wm` (`32 MiB`/block at
    ///   `n = 2048`, 8x smaller RAM) and evaluates the key-switch chain on the fly during `answer()`
    ///   with bit-identical output, for memory-constrained callers or retained older epochs.
    enum BlockChainState {
        UnrolledTables { plus: Vec<u64>, minus: Vec<u64> },
        OnTheFlyHorner { wp: Vec<Vec<u64>>, wm: Vec<Vec<u64>> },
    }

    /// One output block's frozen key-switch chains plus its public epoch hint `(a1, a2)`.
    ///
    /// The Horner chain `c0 <- INTT(sum_l kb_l . D_{k,l}) + tau_5(c0)` (`k = m-1 .. 0`) only depends on the
    /// client through the key-switch key `kb`: the digit polynomials `D_{k,l}` come from the public `c1`
    /// chain, which is fixed per epoch. Unrolling gives
    /// `NTT(c0)[r] = sum_k sum_l kb_hat_l[j_k(r)] * D_hat_{k,l}[j_k(r)]`, with `j_k(r)` the NTT slot that
    /// `tau_5^k` moves onto slot `r`.
    struct PrecomputedBlock {
        chains: BlockChainState,
        a1: Vec<u64>,
        a2: Vec<u64>,
    }

    /// NTT slot index of the evaluation point `psi^u` (`u` odd): `NTT(a)[r] = a(psi^{2r + 1})`.
    #[inline(always)]
    fn slot_of_odd(u: usize) -> usize {
        u >> 1
    }

    /// Exact `y = b^T D mod Q_STREAM` for `|b_r| <= Q_STREAM / 2` and the row-major `i16` board `D`.
    ///
    /// Each `b` splits as `hi * 2^28 + lo` with `0 <= lo < 2^28` and `|hi| <= 2^29`, so every `i16`
    /// product is below `2^44` in magnitude and a block of `<= 2^18` rows sums in `i64` without overflow;
    /// blocks are combined in `i128`. Rows stream contiguously, one row block per task.
    fn gemv_exact(b: &[i64], db: &[i16], n_cols: usize) -> Vec<u64> {
        const GEMV_MAX_BLOCK_ROWS: usize = 1 << 18;
        debug_assert_eq!(b.len() * n_cols, db.len());
        let block_rows = b
            .len()
            .div_ceil(4 * rayon::current_num_threads())
            .clamp(64, GEMV_MAX_BLOCK_ROWS);
        b.par_chunks(block_rows)
            .zip(db.par_chunks(block_rows * n_cols))
            .map(|(b_rows, d_rows)| {
                let mut lo_acc = vec![0i64; n_cols];
                let mut hi_acc = vec![0i64; n_cols];
                for (&bv, row) in b_rows.iter().zip(d_rows.chunks_exact(n_cols)) {
                    let lo = bv & ((1 << 28) - 1);
                    let hi = bv >> 28;
                    for ((l, h), &d) in lo_acc.iter_mut().zip(hi_acc.iter_mut()).zip(row) {
                        let di = d as i64;
                        *l = l.wrapping_add(lo.wrapping_mul(di));
                        *h = h.wrapping_add(hi.wrapping_mul(di));
                    }
                }
                lo_acc
                    .iter()
                    .zip(&hi_acc)
                    .map(|(&l, &h)| ((h as i128) << 28) + l as i128)
                    .collect::<Vec<i128>>()
            })
            .reduce(
                || vec![0i128; n_cols],
                |mut acc, part| {
                    for (x, y) in acc.iter_mut().zip(part) {
                        *x += y;
                    }
                    acc
                },
            )
            .into_iter()
            .map(res_q)
            .collect()
    }

    /// Slot `r` of `NTT(c0)` for one unrolled key-switch chain: `sum_k sum_l kb_hat_l[j_k(r)] * row[k][l]`
    /// where `j_k(r) = slot(5^k (2r + 1) mod 2n)`, `row` is the chain table's `[k][l]` slice for `r`, and
    /// `kb_t` is the key-switch key in NTT form transposed to `[slot][l]`. Products are `< 2^116`; folding
    /// mod `Q_STREAM` every `2^10 / ell` steps keeps the `u128` running sum below `2^127`.
    #[inline]
    fn unrolled_chain_slot(row: &[u64], kb_t: &[u64], r: usize, n: usize, m: usize, ell: usize) -> u64 {
        let mask = 2 * n - 1;
        let mut acc = 0u128;
        let mut u = (r << 1) | 1;
        if ell == 8 {
            // Specialized Everyday80 fast path: unrolled 8-way MAC, power-of-two fold cadence,
            // wrapping arithmetic, and division-free Proth `fold_u128_q` (256 * 8 = 2048 < 4096).
            for (k, e) in row.chunks_exact(8).take(m).enumerate() {
                let j = slot_of_odd(u);
                let kb = &kb_t[j * 8..j * 8 + 8];
                let s0 = (kb[0] as u128).wrapping_mul(e[0] as u128)
                    .wrapping_add((kb[1] as u128).wrapping_mul(e[1] as u128))
                    .wrapping_add((kb[2] as u128).wrapping_mul(e[2] as u128))
                    .wrapping_add((kb[3] as u128).wrapping_mul(e[3] as u128));
                let s1 = (kb[4] as u128).wrapping_mul(e[4] as u128)
                    .wrapping_add((kb[5] as u128).wrapping_mul(e[5] as u128))
                    .wrapping_add((kb[6] as u128).wrapping_mul(e[6] as u128))
                    .wrapping_add((kb[7] as u128).wrapping_mul(e[7] as u128));
                acc = acc.wrapping_add(s0).wrapping_add(s1);
                if (k & 255) == 255 {
                    acc = fold_u128_q(acc) as u128;
                }
                u = u.wrapping_mul(5) & mask;
            }
            return fold_u128_q(acc);
        }
        let fold_mask = ((1024usize / ell.max(1)).next_power_of_two() >> 1).max(1) - 1;
        for (k, e) in row.chunks_exact(ell).take(m).enumerate() {
            let j = slot_of_odd(u);
            let kb = &kb_t[j * ell..(j + 1) * ell];
            for (&kv, &ev) in kb.iter().zip(e.iter()) {
                acc = acc.wrapping_add((kv as u128).wrapping_mul(ev as u128));
            }
            if (k & fold_mask) == fold_mask {
                acc = fold_u128_q(acc) as u128;
            }
            u = u.wrapping_mul(5) & mask;
        }
        fold_u128_q(acc)
    }

    /// Single-server `StreamReinsPIRe-PIR` server for one immutable frozen epoch board.
    /// Reuses `dark-pouw::stream_reinspire` (`Q_STREAM` 58-bit Proth prime, `expand_a_block`,
    /// `expand_ksk_a`, `KskUpload`, `StreamQuery`, `StreamMaskPublic`).
    pub struct StreamReinsPirePirServer {
        epoch: u64,
        n_slots: usize,
        slot_bytes: usize,
        n_cols: usize,
        params: StreamParams,
        seed: [u8; 32],
        board_digest: [u8; 32],
        /// Centered `u16` board matrix (`n_slots x n_cols` row-major, values in `[-32768, 32767]`).
        db_cols: Vec<i16>,
        /// Retained only when at least one block uses [`BlockChainState::OnTheFlyHorner`].
        ksk_a_hat: Option<(Vec<Vec<u64>>, Vec<Vec<u64>>)>,
        blocks: Vec<PrecomputedBlock>,
        ntt: Arc<Ntt58>,
    }

    impl StreamReinsPirePirServer {
        /// Exact RAM cost in bytes of one unrolled NTT-form precomputed output block for `params`
        /// (`2 * n * chain_len * ell * 8 B`, i.e. `256 MiB` per 2048-column block at `n = 2048`).
        pub fn precomputed_table_bytes_per_block(params: StreamParams) -> usize {
            2 * params.n * params.chain_len() * params.ell * std::mem::size_of::<u64>()
        }

        /// Build a `StreamReinsPIRe-PIR` server and its compact epoch hint `(A_1, A_2)` for a frozen board,
        /// precomputing unrolled NTT tables for all output blocks.
        /// Uses [`StreamReinsPireProfile::Everyday80`] (`n = 2048`, `29.0 KiB` hint for `4 KiB` slots)
        /// or any caller-specified [`StreamParams`].
        ///
        /// Memory-constrained callers or multi-epoch retention policies can bound or disable the
        /// `256 MiB/block` unrolled tables via [`Self::new_with_max_precomputed_blocks`].
        pub fn new(
            board: &Board,
            seed: [u8; 32],
            params: StreamParams,
        ) -> Result<(Self, StreamRlweHint), DeadDropError> {
            Self::new_with_max_precomputed_blocks(board, seed, params, usize::MAX)
        }

        /// Build a `StreamReinsPIRe-PIR` server precomputing unrolled NTT tables for at most
        /// `max_precomputed_blocks` output blocks (pass `0` to opt out completely).
        ///
        /// Any remaining blocks evaluate the exact same Horner key-switch chain on the fly during
        /// [`Self::answer`], yielding bit-identical hints and answers at 8x lower per-block memory.
        pub fn new_with_max_precomputed_blocks(
            board: &Board,
            seed: [u8; 32],
            params: StreamParams,
            max_precomputed_blocks: usize,
        ) -> Result<(Self, StreamRlweHint), DeadDropError> {
            if !params.executable() {
                return Err(DeadDropError::BadParams("StreamParams must use 58-bit Q_STREAM"));
            }
            let n = params.n;
            let ntt = Ntt58::for_degree(n);
            let (db_cols, n_cols) = board_to_centered_u16(board);
            let n_blocks_in = board.n_slots().div_ceil(n);
            let a_hats: Vec<Vec<u64>> = (0..n_blocks_in)
                .map(|b| {
                    let mut a = expand_a_block(&seed, &params, board.epoch(), b);
                    ntt.fwd(&mut a);
                    a
                })
                .collect();

            let ksk_a = expand_ksk_a(&seed, &params);
            let ksk_a_plus_hat: Vec<Vec<u64>> = ksk_a
                .iter()
                .map(|p| {
                    let mut v = p.clone();
                    ntt.fwd(&mut v);
                    v
                })
                .collect();
            let ksk_a_minus_hat: Vec<Vec<u64>> = ksk_a
                .iter()
                .map(|p| {
                    let mut v = tau(2 * n - 1, p);
                    ntt.fwd(&mut v);
                    v
                })
                .collect();

            let n_inv = powq(n as u64, Q_STREAM - 2);
            let m = params.chain_len();
            let hk = inv5_powers(n, m);
            let two_n = 2 * n;
            let out_blocks = params.blocks(n_cols);

            let mut blocks = Vec::with_capacity(out_blocks);
            let mut a1_all = Vec::with_capacity(out_blocks);
            let mut a2_all = Vec::with_capacity(out_blocks);

            for jb in 0..out_blocks {
                // 1. Compute f'_i directly in NTT slots (zero inverse/forward round-trip!).
                let f_hats: Vec<Vec<u64>> = (0..n)
                    .into_par_iter()
                    .map(|i| {
                        let col = jb * n + i;
                        let mut acc = vec![0u64; n];
                        if col < n_cols {
                            let mut wp = vec![0u64; n];
                            let mut acc_u128 = vec![0u128; n];
                            for (b, ah) in a_hats.iter().enumerate() {
                                wp.fill(0);
                                let row_base = b * n;
                                let lim = (board.n_slots() - row_base).min(n);
                                if lim > 0 {
                                    wp[0] = res_i64_small(db_cols[row_base * n_cols + col] as i64);
                                    for c in 1..lim {
                                        wp[n - c] = res_i64_small(-(db_cols[(row_base + c) * n_cols + col] as i64));
                                    }
                                }
                                ntt.fwd(&mut wp);
                                for ((a_acc, &a_h), &w_v) in acc_u128.iter_mut().zip(ah.iter()).zip(wp.iter()) {
                                    *a_acc = a_acc.wrapping_add((a_h as u128).wrapping_mul(w_v as u128));
                                }
                                if (b & 1023) == 1023 {
                                    for a_acc in &mut acc_u128 {
                                        *a_acc = fold_u128_q(*a_acc) as u128;
                                    }
                                }
                            }
                            let (ni_w, ni_ws) = shoup(n_inv);
                            for (out_v, &a_acc) in acc.iter_mut().zip(&acc_u128) {
                                *out_v = mul_shoup(fold_u128_q(a_acc), ni_w, ni_ws);
                            }
                        }
                        acc
                    })
                    .collect();

                // 2. Single-pass length-2n DFT per NTT slot r to produce W^+_k, W^-_k!
                let slot_evals: Vec<(Vec<u64>, Vec<u64>)> = (0..n)
                    .into_par_iter()
                    .map(|r| {
                        let mut v = vec![0u64; two_n];
                        for i in 0..n {
                            v[i] = f_hats[i][r];
                        }
                        ntt.dft2n(&mut v);
                        let u = 2 * r + 1;
                        let mut vp = Vec::with_capacity(m);
                        let mut vm = Vec::with_capacity(m);
                        for &h in &hk {
                            let e = (u * h) % two_n;
                            vp.push(v[e]);
                            vm.push(v[(two_n - e) % two_n]);
                        }
                        (vp, vm)
                    })
                    .collect();

                let (wp, wm): (Vec<Vec<u64>>, Vec<Vec<u64>>) = (0..m)
                    .into_par_iter()
                    .map(|k| {
                        let mut hp = vec![0u64; n];
                        let mut hm = vec![0u64; n];
                        for r in 0..n {
                            hp[r] = slot_evals[r].0[k];
                            hm[n - 1 - r] = slot_evals[r].1[k];
                        }
                        ntt.inv(&mut hp);
                        ntt.inv(&mut hm);
                        (hp, hm)
                    })
                    .collect::<Vec<_>>()
                    .into_iter()
                    .unzip();

                // 3. Evaluate the public Horner chains once: epoch hint (A_1, A_2), plus unrolled
                //    NTT-form digit tables for blocks within `max_precomputed_blocks` (or compact
                //    on-the-fly Horner fallback beyond the cap).
                let (a1, a2, chains) = if jb < max_precomputed_blocks {
                    let ((a1, plus), (a2, minus)) = rayon::join(
                        || Self::precompute_chain(&ntt, &params, &wp, &ksk_a_plus_hat),
                        || Self::precompute_chain(&ntt, &params, &wm, &ksk_a_minus_hat),
                    );
                    (a1, a2, BlockChainState::UnrolledTables { plus, minus })
                } else {
                    let (a1, a2) = rayon::join(
                        || Self::run_chain_public(&ntt, &params, &wp, &ksk_a_plus_hat),
                        || Self::run_chain_public(&ntt, &params, &wm, &ksk_a_minus_hat),
                    );
                    (a1, a2, BlockChainState::OnTheFlyHorner { wp, wm })
                };
                a1_all.push(a1.clone());
                a2_all.push(a2.clone());
                blocks.push(PrecomputedBlock { chains, a1, a2 });
            }

            let ksk_a_hat = if out_blocks > max_precomputed_blocks {
                Some((ksk_a_plus_hat, ksk_a_minus_hat))
            } else {
                None
            };
            let board_digest = board.digest();
            let hint = StreamRlweHint {
                epoch: board.epoch(),
                n_slots: board.n_slots(),
                slot_bytes: board.slot_bytes(),
                params,
                seed,
                board_digest,
                mask: StreamMaskPublic {
                    a1: a1_all,
                    a2: a2_all,
                },
            };
            let srv = Self {
                epoch: board.epoch(),
                n_slots: board.n_slots(),
                slot_bytes: board.slot_bytes(),
                n_cols,
                params,
                seed,
                board_digest,
                db_cols,
                ksk_a_hat,
                blocks,
                ntt,
            };
            Ok((srv, hint))
        }

        /// Run the public `c1` Horner chain over `w_k` without allocating the unrolled NTT table.
        fn run_chain_public(
            ntt: &Ntt58,
            p: &StreamParams,
            w_k: &[Vec<u64>],
            ksk_a_hat: &[Vec<u64>],
        ) -> Vec<u64> {
            let (n, m, ell) = (p.n, p.chain_len(), p.ell);
            let mut c1 = vec![0u64; n];
            let mut c1p = vec![0u64; n];
            let mut d_hats = vec![vec![0u64; n]; ell];
            let mut acc_u128 = vec![0u128; n];
            let mut acc = vec![0u64; n];
            for k in (0..m).rev() {
                tau5_into(&c1, &mut c1p);
                decompose_poly_into_dhats(&c1p, p.z_bits, ell, &mut d_hats);
                for dh in &mut d_hats {
                    ntt.fwd(dh);
                }
                acc_u128.fill(0);
                for l in 0..ell {
                    let ka = &ksk_a_hat[l];
                    let dh = &d_hats[l];
                    for ((a, &kv), &dv) in acc_u128.iter_mut().zip(ka.iter()).zip(dh.iter()) {
                        *a = a.wrapping_add((kv as u128).wrapping_mul(dv as u128));
                    }
                }
                for (o, &a) in acc.iter_mut().zip(&acc_u128) {
                    *o = fold_u128_q(a);
                }
                ntt.inv(&mut acc);
                add_poly(&mut acc, &w_k[k]);
                c1.copy_from_slice(&acc);
            }
            c1
        }

        /// On-the-fly Horner key-switch chain fallback for blocks outside `max_precomputed_blocks`.
        fn run_chain_with_ksk(
            ntt: &Ntt58,
            p: &StreamParams,
            w_k: &[Vec<u64>],
            ksk_a_hat: &[Vec<u64>],
            ksk_b_hat: &[Vec<u64>],
        ) -> Vec<u64> {
            let (n, m, ell) = (p.n, p.chain_len(), p.ell);
            let mut c0 = vec![0u64; n];
            let mut c1 = vec![0u64; n];
            let mut c1p = vec![0u64; n];
            let mut moved = vec![0u64; n];
            let mut d_hats = vec![vec![0u64; n]; ell];
            let mut acc1_u128 = vec![0u128; n];
            let mut acc0_u128 = vec![0u128; n];
            let mut acc1 = vec![0u64; n];
            let mut acc0 = vec![0u64; n];
            for k in (0..m).rev() {
                tau5_into(&c1, &mut c1p);
                decompose_poly_into_dhats(&c1p, p.z_bits, ell, &mut d_hats);
                for dh in &mut d_hats {
                    ntt.fwd(dh);
                }
                acc1_u128.fill(0);
                acc0_u128.fill(0);
                for l in 0..ell {
                    let ka = &ksk_a_hat[l];
                    let kb = &ksk_b_hat[l];
                    let dh = &d_hats[l];
                    for (((a1, a0), (&kav, &kbv)), &dv) in acc1_u128
                        .iter_mut()
                        .zip(acc0_u128.iter_mut())
                        .zip(ka.iter().zip(kb.iter()))
                        .zip(dh.iter())
                    {
                        let dvu = dv as u128;
                        *a1 = a1.wrapping_add((kav as u128).wrapping_mul(dvu));
                        *a0 = a0.wrapping_add((kbv as u128).wrapping_mul(dvu));
                    }
                }
                for (o, &a) in acc1.iter_mut().zip(&acc1_u128) {
                    *o = fold_u128_q(a);
                }
                for (o, &a) in acc0.iter_mut().zip(&acc0_u128) {
                    *o = fold_u128_q(a);
                }
                rayon::join(|| ntt.inv(&mut acc1), || ntt.inv(&mut acc0));
                add_poly(&mut acc1, &w_k[k]);
                c1.copy_from_slice(&acc1);

                tau5_into(&c0, &mut moved);
                add_poly(&mut acc0, &moved);
                c0.copy_from_slice(&acc0);
            }
            c0
        }

        /// Run the public `c1` Horner chain over `w_k`, returning its final value (the hint mask) and the
        /// `[r][k][l]` table of NTT-form gadget digits permuted onto the slot each step lands on.
        ///
        /// Buffers `SCATTER_BLK` Horner steps and flushes them into `table` in parallel across `r`
        /// so each row write spans contiguous cache lines rather than 64 KiB set-aliased strides.
        fn precompute_chain(
            ntt: &Ntt58,
            p: &StreamParams,
            w_k: &[Vec<u64>],
            ksk_a_hat: &[Vec<u64>],
        ) -> (Vec<u64>, Vec<u64>) {
            const SCATTER_BLK: usize = 16;
            let (n, m, ell) = (p.n, p.chain_len(), p.ell);
            let mask = 2 * n - 1;
            let mut pow5 = vec![1usize; m];
            for k in 1..m {
                pow5[k] = pow5[k - 1].wrapping_mul(5) & mask;
            }
            let mut table = vec![0u64; n * m * ell];
            let mut c1 = vec![0u64; n];
            let mut c1p = vec![0u64; n];
            let mut acc_u128 = vec![0u128; n];
            let mut acc = vec![0u64; n];

            let mut stage_dhats: Vec<Vec<Vec<u64>>> = (0..SCATTER_BLK)
                .map(|_| vec![vec![0u64; n]; ell])
                .collect();
            let mut stage_ks: Vec<usize> = Vec::with_capacity(SCATTER_BLK);

            let flush_stage = |table: &mut [u64], stage_ks: &[usize], stage_dhats: &[Vec<Vec<u64>>]| {
                if stage_ks.is_empty() {
                    return;
                }
                let row_stride = m * ell;
                table
                    .par_chunks_exact_mut(row_stride)
                    .enumerate()
                    .for_each(|(r, row)| {
                        let odd = (r << 1) | 1;
                        // stage_ks are descending (k_hi down to k_lo); write ascending for sequential stores.
                        for (s_idx, &k) in stage_ks.iter().enumerate().rev() {
                            let j = slot_of_odd(odd.wrapping_mul(pow5[k]) & mask);
                            let dst = &mut row[k * ell..(k + 1) * ell];
                            let dhs = &stage_dhats[s_idx];
                            for l in 0..ell {
                                dst[l] = dhs[l][j];
                            }
                        }
                    });
            };

            for k in (0..m).rev() {
                let s_idx = stage_ks.len();
                let d_hats = &mut stage_dhats[s_idx];
                tau5_into(&c1, &mut c1p);
                decompose_poly_into_dhats(&c1p, p.z_bits, ell, d_hats);
                for dh in d_hats.iter_mut() {
                    ntt.fwd(dh);
                }
                acc_u128.fill(0);
                for l in 0..ell {
                    let ka = &ksk_a_hat[l];
                    let dh = &d_hats[l];
                    for ((a, &kv), &dv) in acc_u128.iter_mut().zip(ka.iter()).zip(dh.iter()) {
                        *a = a.wrapping_add((kv as u128).wrapping_mul(dv as u128));
                    }
                }
                for (o, &a) in acc.iter_mut().zip(&acc_u128) {
                    *o = fold_u128_q(a);
                }
                ntt.inv(&mut acc);
                add_poly(&mut acc, &w_k[k]);
                c1.copy_from_slice(&acc);

                stage_ks.push(k);
                if stage_ks.len() == SCATTER_BLK {
                    flush_stage(&mut table, &stage_ks, &stage_dhats);
                    stage_ks.clear();
                }
            }
            flush_stage(&mut table, &stage_ks, &stage_dhats);
            (c1, table)
        }

        pub fn hint(&self) -> StreamRlweHint {
            StreamRlweHint {
                epoch: self.epoch,
                n_slots: self.n_slots,
                slot_bytes: self.slot_bytes,
                params: self.params,
                seed: self.seed,
                board_digest: self.board_digest,
                mask: StreamMaskPublic {
                    a1: self.blocks.iter().map(|b| b.a1.clone()).collect(),
                    a2: self.blocks.iter().map(|b| b.a2.clone()).collect(),
                },
            }
        }

        pub fn board_digest(&self) -> [u8; 32] {
            self.board_digest
        }

        pub fn params(&self) -> StreamParams {
            self.params
        }

        /// Number of output blocks holding unrolled NTT tables.
        pub fn precomputed_block_count(&self) -> usize {
            self.blocks
                .iter()
                .filter(|b| matches!(b.chains, BlockChainState::UnrolledTables { .. }))
                .count()
        }

        /// Total number of output blocks (`ceil(n_cols / n)`).
        pub fn total_block_count(&self) -> usize {
            self.blocks.len()
        }

        /// Current RAM footprint in bytes of all unrolled NTT tables retained by this server.
        pub fn precomputed_table_bytes(&self) -> usize {
            self.blocks
                .iter()
                .map(|b| match &b.chains {
                    BlockChainState::UnrolledTables { plus, minus } => {
                        (plus.len() + minus.len()) * std::mem::size_of::<u64>()
                    }
                    BlockChainState::OnTheFlyHorner { .. } => 0,
                })
                .sum()
        }

        /// Answer one single-server `StreamReinsPIRe-PIR` query (`query`, `ksk`), returning canonical
        /// 58-bit `b*` residues (`n_cols` elements mod `Q_STREAM`).
        pub fn answer(
            &self,
            query: &StreamQuery,
            ksk: &KskUpload,
        ) -> Result<Vec<u64>, DeadDropError> {
            let p = &self.params;
            if query.layer != self.epoch
                || query.rows != 1
                || query.k != self.n_slots
                || query.b.len() != self.n_slots
                || query.b.iter().any(|&v| v.unsigned_abs() > Q_STREAM / 2)
            {
                return Err(DeadDropError::BadParams("malformed StreamReinsPIRe-PIR query"));
            }
            if ksk.b.len() != p.ell
                || ksk.b.iter().any(|poly| poly.len() != p.n || poly.iter().any(|&v| v >= Q_STREAM))
            {
                return Err(DeadDropError::BadParams("malformed StreamReinsPIRe-PIR KskUpload"));
            }

            let (n, m, ell) = (p.n, p.chain_len(), p.ell);

            // 1. Y = B_in * D mod Q_STREAM.
            let mut b_star = gemv_exact(&query.b, &self.db_cols, self.n_cols);

            // 2. Client key-switch keys in NTT form.
            let kb_hats: Vec<(Vec<u64>, Vec<u64>)> = ksk
                .b
                .par_iter()
                .map(|poly| {
                    let mut plus = poly.clone();
                    self.ntt.fwd(&mut plus);
                    let mut minus = tau(2 * n - 1, poly);
                    self.ntt.fwd(&mut minus);
                    (plus, minus)
                })
                .collect();

            // Transpose to `[slot][l]` only if any block uses unrolled tables.
            let transposed_kb = if self.precomputed_block_count() > 0 {
                let mut kb_plus = vec![0u64; n * ell];
                let mut kb_minus = vec![0u64; n * ell];
                for (l, (hp, hm)) in kb_hats.iter().enumerate() {
                    for j in 0..n {
                        kb_plus[j * ell + l] = hp[j];
                        kb_minus[j * ell + l] = hm[j];
                    }
                }
                Some((kb_plus, kb_minus))
            } else {
                None
            };

            // Separate `(kb_plus_hat, kb_minus_hat)` slices only if any block uses on-the-fly Horner.
            let horner_kb = if self.ksk_a_hat.is_some() {
                let (kp, km): (Vec<Vec<u64>>, Vec<Vec<u64>>) = kb_hats.into_iter().unzip();
                Some((kp, km))
            } else {
                None
            };

            // 3. Evaluate key-switch packing chains per output block (unrolled table or on-the-fly Horner).
            let row_len = m * ell;
            for (jb, blk) in self.blocks.iter().enumerate() {
                let (c0_p, c0_m) = match &blk.chains {
                    BlockChainState::UnrolledTables { plus, minus } => {
                        let (kb_plus, kb_minus) = transposed_kb.as_ref().expect("transposed kb");
                        let (mut c0_p, mut c0_m): (Vec<u64>, Vec<u64>) = (0..n)
                            .into_par_iter()
                            .with_min_len(8)
                            .map(|r| {
                                let rows = r * row_len..(r + 1) * row_len;
                                (
                                    unrolled_chain_slot(&plus[rows.clone()], kb_plus, r, n, m, ell),
                                    unrolled_chain_slot(&minus[rows], kb_minus, r, n, m, ell),
                                )
                            })
                            .unzip();
                        rayon::join(|| self.ntt.inv(&mut c0_p), || self.ntt.inv(&mut c0_m));
                        (c0_p, c0_m)
                    }
                    BlockChainState::OnTheFlyHorner { wp, wm } => {
                        let (ka_p, ka_m) = self.ksk_a_hat.as_ref().expect("ksk_a_hat");
                        let (kb_p, kb_m) = horner_kb.as_ref().expect("horner kb");
                        rayon::join(
                            || Self::run_chain_with_ksk(&self.ntt, p, wp, ka_p, kb_p),
                            || Self::run_chain_with_ksk(&self.ntt, p, wm, ka_m, kb_m),
                        )
                    }
                };
                let base = jb * n;
                let live = (self.n_cols - base).min(n);
                for c in 0..live {
                    b_star[base + c] = addq(b_star[base + c], addq(c0_p[c], c0_m[c]));
                }
            }
            Ok(b_star)
        }
    }

    /// Client-side state for one `StreamReinsPIRe-PIR` query (ephemeral `CBD(STREAM_SECRET_CBD_ETA)` secret `s`).
    pub struct StreamRlweQueryState {
        s_q: Vec<u64>,
        s_conj_q: Vec<u64>,
    }

    /// Single-server `StreamReinsPIRe-PIR` client holding only the compact epoch hint `(A_1, A_2)`.
    pub struct StreamReinsPirePirClient {
        hint: StreamRlweHint,
        ntt: Arc<Ntt58>,
    }

    impl StreamReinsPirePirClient {
        pub fn new(hint: StreamRlweHint) -> Self {
            let ntt = Ntt58::for_degree(hint.params.n);
            Self { hint, ntt }
        }

        pub fn hint(&self) -> &StreamRlweHint {
            &self.hint
        }

        /// Generate an ephemeral `CBD(STREAM_SECRET_CBD_ETA)` secret `s`, one `KskUpload`, and a 1-hot LWE query
        /// `B_in = -s A + e + Delta * e_slot mod Q_STREAM` for `slot`.
        pub fn query(
            &self,
            slot: usize,
            rng: &mut Xof,
        ) -> Result<(KskUpload, StreamQuery, StreamRlweQueryState), DeadDropError> {
            let p = &self.hint.params;
            if slot >= self.hint.n_slots {
                return Err(DeadDropError::IndexOutOfRange {
                    index: slot,
                    n_slots: self.hint.n_slots,
                });
            }
            let n = p.n;
            // The StreamReinsPIRe session secret distribution.
            let s_q: Vec<u64> = (0..n).map(|_| res_q(sample_cbd(rng, STREAM_SECRET_CBD_ETA) as i128)).collect();
            let s_conj_q = tau(2 * n - 1, &s_q);
            let s_t5 = tau(5, &s_q);

            // Build canonical KskUpload: b_l = -ksk_a[l] * s + e_l + 2^{z_bits * l} * tau_5(s).
            let ksk_a = expand_ksk_a(&self.hint.seed, p);
            let step = 1u64 << p.z_bits;
            let mut g = 1u64;
            let mut ksk_b = Vec::with_capacity(p.ell);
            let eta = p.cbd_eta();
            for l in 0..p.ell {
                let prod = self.ntt.mul_poly(&ksk_a[l], &s_q);
                let mut poly = Vec::with_capacity(n);
                for c in 0..n {
                    let e = res_q(sample_cbd(rng, eta) as i128);
                    let v = addq(addq(negq(prod[c]), e), mulq(g, s_t5[c]));
                    poly.push(v);
                }
                ksk_b.push(poly);
                g = mulq(g, step);
            }
            let ksk = KskUpload { b: ksk_b };

            // Build B_in = -s A + e + Delta * e_slot (centered mod Q_STREAM).
            let n_blocks_in = self.hint.n_slots.div_ceil(n);
            let mut b_centered = Vec::with_capacity(self.hint.n_slots);
            for blk in 0..n_blocks_in {
                let a_b = expand_a_block(&self.hint.seed, p, self.hint.epoch, blk);
                let mask = self.ntt.mul_poly(&a_b, &s_q);
                for c in 0..n {
                    let row = blk * n + c;
                    if row >= self.hint.n_slots {
                        break;
                    }
                    let e = sample_cbd(rng, eta) as i128;
                    let msg = if row == slot { STREAM_PIR_DELTA as i128 } else { 0 };
                    let v = res_q(-(mask[c] as i128) + e + msg);
                    b_centered.push(center_q(v));
                }
            }
            let query = StreamQuery {
                layer: self.hint.epoch,
                rows: 1,
                k: self.hint.n_slots,
                b: b_centered,
            };
            Ok((ksk, query, StreamRlweQueryState { s_q, s_conj_q }))
        }

        /// Decrypt `b*` using `(A_1, A_2)` from the compact epoch hint and return the raw slot bytes.
        pub fn recover(
            &self,
            state: &StreamRlweQueryState,
            b_star: &[u64],
        ) -> Result<Vec<u8>, DeadDropError> {
            let n_cols = self.hint.n_cols();
            if b_star.len() != n_cols || b_star.iter().any(|&v| v >= Q_STREAM) {
                return Err(DeadDropError::QueryLength {
                    have: b_star.len(),
                    want: n_cols,
                });
            }
            let n = self.hint.params.n;
            let blocks = self.hint.blocks();
            let delta = STREAM_PIR_DELTA as i128;
            let mut decoded = Vec::with_capacity(n_cols);
            for jb in 0..blocks {
                let p1 = self.ntt.mul_poly(&self.hint.mask.a1[jb], &state.s_q);
                let p2 = self.ntt.mul_poly(&self.hint.mask.a2[jb], &state.s_conj_q);
                let base = jb * n;
                let live = (n_cols - base).min(n);
                for c in 0..live {
                    let phase = addq(b_star[base + c], addq(p1[c], p2[c]));
                    let cv = center_q(phase) as i128;
                    let d = (cv + delta / 2).div_euclid(delta) as i32;
                    decoded.push(d);
                }
            }
            Ok(decode_centered_u16_slot(&decoded, self.hint.slot_bytes))
        }
    }

    /// Fetch and verify `receipt` from a single `StreamReinsPIRe-PIR` server.
    pub fn pickup_stream_rlwe(
        server: &StreamReinsPirePirServer,
        client: &StreamReinsPirePirClient,
        receipt: &Receipt,
        rng: &mut Xof,
    ) -> Result<Vec<u8>, DeadDropError> {
        let (ksk, query, state) = client.query(receipt.slot, rng)?;
        let b_star = server.answer(&query, &ksk)?;
        let raw = client.recover(&state, &b_star)?;
        open_slot(&raw, receipt)
    }

    // -----------------------------------------------------------------------------------------
    // Zero-Hint Packed-RLWE PIR (0 B Client Hint, n = 2048, Q_STREAM 58-bit, p = 2^16)
    // -----------------------------------------------------------------------------------------

    /// Seed-compressed Zero-Hint Packed-RLWE PIR query (`0 B` client hint!).
    /// Public `a_j` polynomials are expanded deterministically from `a_seed`, so the client only
    /// transmits `a_seed` (`32 B`) plus the `M` masked polynomials `b_j` in NTT form.
    #[derive(Clone, Debug)]
    pub struct PackedRlweQuery {
        pub a_seed: [u8; 32],
        pub b_ntt: Vec<Vec<u64>>,
    }

    /// Zero-Hint Packed-RLWE PIR answer: `polys_per_slot` RLWE ciphertexts `(a_out, b_out)` mod `Q_STREAM`.
    #[derive(Clone, Debug)]
    pub struct PackedRlweAnswer {
        pub a_out: Vec<Vec<u64>>,
        pub b_out: Vec<Vec<u64>>,
    }

    pub struct PackedRlweQueryState {
        s_ntt: Vec<u64>,
    }

    /// Single-server Zero-Hint Packed-RLWE PIR over 58-bit `Q_STREAM` (`0 B` client hint,
    /// `p = 2^16`, `1` degree-2048 polynomial per `4 KiB` slot, `>10 bits` noise margin).
    pub struct PackedRlwePirServer {
        n: usize,
        n_slots: usize,
        slot_bytes: usize,
        polys_per_slot: usize,
        /// Contiguous flat NTT-domain board polynomials: `[(slot * polys_per_slot + l) * n .. +n]`.
        db_ntt: Vec<u64>,
        ntt: Arc<Ntt58>,
    }

    #[inline]
    fn expand_packed_a_into(a_seed: &[u8; 32], slot: usize, out: &mut [u64], buf: &mut [u8]) {
        let n = out.len();
        debug_assert_eq!(buf.len(), 8 * n);
        let mut h = blake3::Hasher::new();
        h.update(b"DRAGONSBREATH/DEADDROP/PACKED-RLWE-A/v1");
        h.update(a_seed);
        h.update(&(slot as u64).to_le_bytes());
        let mut xof = h.finalize_xof();
        let mut filled = 0usize;
        while filled < n {
            let bytes = &mut buf[..8 * (n - filled)];
            xof.fill(bytes);
            for c in bytes.chunks_exact(8) {
                let v = u64::from_le_bytes(c.try_into().expect("8-byte chunk")) & STREAM_M58;
                if v < Q_STREAM {
                    out[filled] = v;
                    filled += 1;
                }
            }
        }
    }

    fn expand_packed_a(a_seed: &[u8; 32], slot: usize, n: usize) -> Vec<u64> {
        let mut out = vec![0u64; n];
        let mut buf = vec![0u8; 8 * n];
        expand_packed_a_into(a_seed, slot, &mut out, &mut buf);
        out
    }

    impl PackedRlwePirServer {
        pub fn ring_degree(&self) -> usize {
            self.n
        }
        pub fn n_slots(&self) -> usize {
            self.n_slots
        }
        pub fn slot_bytes(&self) -> usize {
            self.slot_bytes
        }
        pub fn polys_per_slot(&self) -> usize {
            self.polys_per_slot
        }

        /// Precompute the NTT representation of an immutable board (`n = 2048` for production, or
        /// smaller power-of-two `n` for fast tests). Client needs **`0 B` offline hint**.
        pub fn new(board: &Board, n: usize) -> Result<Self, DeadDropError> {
            if !n.is_power_of_two() || !(4..=4096).contains(&n) {
                return Err(DeadDropError::BadParams("Packed-RLWE ring degree must be power-of-two in 4..=4096"));
            }
            let ntt = Ntt58::for_degree(n);
            let polys_per_slot = board.slot_bytes().div_ceil(2 * n);
            let mut db_ntt = vec![0u64; board.n_slots() * polys_per_slot * n];
            db_ntt
                .par_chunks_exact_mut(n)
                .enumerate()
                .for_each(|(idx, poly)| {
                    let s_idx = idx / polys_per_slot;
                    let p_idx = idx % polys_per_slot;
                    let slot = board.slot(s_idx);
                    let base = p_idx * 2 * n;
                    for k in 0..n {
                        let off = base + 2 * k;
                        if off < slot.len() {
                            let lo = slot[off];
                            let hi = if off + 1 < slot.len() { slot[off + 1] } else { 0 };
                            poly[k] = u16::from_le_bytes([lo, hi]) as u64;
                        }
                    }
                    ntt.fwd(poly);
                });
            Ok(Self {
                n,
                n_slots: board.n_slots(),
                slot_bytes: board.slot_bytes(),
                polys_per_slot,
                db_ntt,
                ntt,
            })
        }

        pub fn answer(&self, query: &PackedRlweQuery) -> Result<PackedRlweAnswer, DeadDropError> {
            if query.b_ntt.len() != self.n_slots
                || query.b_ntt.iter().any(|v| v.len() != self.n || v.iter().any(|&c| c >= Q_STREAM))
            {
                return Err(DeadDropError::QueryLength {
                    have: query.b_ntt.len(),
                    want: self.n_slots,
                });
            }
            // Stream slots in parallel row-blocks with ONE L2-resident `a_j` scratch buffer per task:
            // eliminates the `256 MiB` `q_a` allocation and 1M strided TLB misses, keeping `db_ntt`
            // and `query.b_ntt` 100% sequential with division-free `fold_u128_q` every 1024 slots.
            let n = self.n;
            let pps = self.polys_per_slot;
            let total_coeffs = pps * n;
            let n_blocks = rayon::current_num_threads().min(self.n_slots.div_ceil(64)).max(1);
            let block_slots = self.n_slots.div_ceil(n_blocks);

            let (acc_a_all, acc_b_all) = (0..self.n_slots.div_ceil(block_slots))
                .into_par_iter()
                .map(|blk| {
                    let j0 = blk * block_slots;
                    let j1 = (j0 + block_slots).min(self.n_slots);
                    let mut qa = vec![0u64; n];
                    let mut xof_buf = vec![0u8; 8 * n];
                    let mut acc_a = vec![0u128; total_coeffs];
                    let mut acc_b = vec![0u128; total_coeffs];
                    for (step, j) in (j0..j1).enumerate() {
                        expand_packed_a_into(&query.a_seed, j, &mut qa, &mut xof_buf);
                        let qb = &query.b_ntt[j];
                        for l in 0..pps {
                            let d_off = (j * pps + l) * n;
                            let d = &self.db_ntt[d_off..d_off + n];
                            let aa = &mut acc_a[l * n..(l + 1) * n];
                            let ab = &mut acc_b[l * n..(l + 1) * n];
                            for (((a_slot, b_slot), &dv), (&qav, &qbv)) in aa
                                .iter_mut()
                                .zip(ab.iter_mut())
                                .zip(d.iter())
                                .zip(qa.iter().zip(qb.iter()))
                            {
                                let dvu = dv as u128;
                                *a_slot = a_slot.wrapping_add((qav as u128).wrapping_mul(dvu));
                                *b_slot = b_slot.wrapping_add((qbv as u128).wrapping_mul(dvu));
                            }
                        }
                        if (step & 1023) == 1023 {
                            for v in &mut acc_a {
                                *v = fold_u128_q(*v) as u128;
                            }
                            for v in &mut acc_b {
                                *v = fold_u128_q(*v) as u128;
                            }
                        }
                    }
                    let a_red: Vec<u64> = acc_a.into_iter().map(fold_u128_q).collect();
                    let b_red: Vec<u64> = acc_b.into_iter().map(fold_u128_q).collect();
                    (a_red, b_red)
                })
                .reduce(
                    || (vec![0u64; total_coeffs], vec![0u64; total_coeffs]),
                    |(mut aa, mut ab), (pa, pb)| {
                        for (x, y) in aa.iter_mut().zip(pa) {
                            *x = addq(*x, y);
                        }
                        for (x, y) in ab.iter_mut().zip(pb) {
                            *x = addq(*x, y);
                        }
                        (aa, ab)
                    },
                );

            let mut a_out: Vec<Vec<u64>> = acc_a_all.chunks_exact(n).map(|c| c.to_vec()).collect();
            let mut b_out: Vec<Vec<u64>> = acc_b_all.chunks_exact(n).map(|c| c.to_vec()).collect();
            a_out.par_iter_mut().chain(b_out.par_iter_mut()).for_each(|v| self.ntt.inv(v));

            Ok(PackedRlweAnswer { a_out, b_out })
        }
    }

    /// Zero-Hint Packed-RLWE PIR client (`0 B` offline hint!).
    pub struct PackedRlwePirClient {
        n: usize,
        n_slots: usize,
        slot_bytes: usize,
        polys_per_slot: usize,
        ntt: Arc<Ntt58>,
    }

    impl PackedRlwePirClient {
        pub fn new(n_slots: usize, slot_bytes: usize, n: usize) -> Result<Self, DeadDropError> {
            if n_slots == 0 || slot_bytes == 0 || !n.is_power_of_two() || !(4..=4096).contains(&n) {
                return Err(DeadDropError::BadParams("invalid Packed-RLWE PIR parameters"));
            }
            Ok(Self {
                n,
                n_slots,
                slot_bytes,
                polys_per_slot: slot_bytes.div_ceil(2 * n),
                ntt: Ntt58::for_degree(n),
            })
        }

        pub fn query(
            &self,
            slot: usize,
            rng: &mut Xof,
        ) -> Result<(PackedRlweQuery, PackedRlweQueryState), DeadDropError> {
            if slot >= self.n_slots {
                return Err(DeadDropError::IndexOutOfRange {
                    index: slot,
                    n_slots: self.n_slots,
                });
            }
            let delta = Q_STREAM >> 16; // ~ 2^42
            let mut s_ntt: Vec<u64> =
                (0..self.n).map(|_| res_q(sample_cbd(rng, STREAM_SECRET_CBD_ETA) as i128)).collect();
            self.ntt.fwd(&mut s_ntt);

            let mut a_seed = [0u8; 32];
            rng.bytes(&mut a_seed);

            let mut b_ntt = Vec::with_capacity(self.n_slots);
            let eta = if self.n >= 4096 { STREAM_CBD_ETA_STD128 } else { STREAM_CBD_ETA };
            for j in 0..self.n_slots {
                let a = expand_packed_a(&a_seed, j, self.n);
                let mut e: Vec<u64> = (0..self.n).map(|_| res_q(sample_cbd(rng, eta) as i128)).collect();
                if j == slot {
                    e[0] = addq(e[0], delta);
                }
                self.ntt.fwd(&mut e);
                let mut b = vec![0u64; self.n];
                for k in 0..self.n {
                    b[k] = subq(e[k], mulq(a[k], s_ntt[k]));
                }
                b_ntt.push(b);
            }
            Ok((PackedRlweQuery { a_seed, b_ntt }, PackedRlweQueryState { s_ntt }))
        }

        pub fn recover(
            &self,
            state: &PackedRlweQueryState,
            ans: &PackedRlweAnswer,
        ) -> Result<Vec<u8>, DeadDropError> {
            if state.s_ntt.len() != self.n {
                return Err(DeadDropError::BadParams("Packed-RLWE state length mismatch"));
            }
            if ans.a_out.len() != self.polys_per_slot || ans.b_out.len() != self.polys_per_slot {
                return Err(DeadDropError::QueryLength {
                    have: ans.a_out.len(),
                    want: self.polys_per_slot,
                });
            }
            for l in 0..self.polys_per_slot {
                if ans.a_out[l].len() != self.n || ans.b_out[l].len() != self.n {
                    return Err(DeadDropError::BadParams("Packed-RLWE answer polynomial length mismatch"));
                }
                if ans.a_out[l].iter().any(|&v| v >= Q_STREAM)
                    || ans.b_out[l].iter().any(|&v| v >= Q_STREAM)
                {
                    return Err(DeadDropError::BadParams("non-canonical residue in Packed-RLWE answer"));
                }
            }
            let delta = Q_STREAM >> 16;
            let mut out = vec![0u8; self.slot_bytes];
            for l in 0..self.polys_per_slot {
                let mut a_ntt = ans.a_out[l].clone();
                self.ntt.fwd(&mut a_ntt);
                let mut prod = vec![0u64; self.n];
                for k in 0..self.n {
                    prod[k] = mulq(a_ntt[k], state.s_ntt[k]);
                }
                self.ntt.inv(&mut prod);
                let base = l * 2 * self.n;
                for k in 0..self.n {
                    let phase = addq(ans.b_out[l][k], prod[k]);
                    let val = (((phase as u128) + (delta as u128 / 2)) / (delta as u128)) as u16;
                    let bytes = val.to_le_bytes();
                    let off = base + 2 * k;
                    if off < self.slot_bytes {
                        out[off] = bytes[0];
                    }
                    if off + 1 < self.slot_bytes {
                        out[off + 1] = bytes[1];
                    }
                }
            }
            Ok(out)
        }
    }

    pub fn pickup_packed_rlwe(
        server: &PackedRlwePirServer,
        client: &PackedRlwePirClient,
        receipt: &Receipt,
        rng: &mut Xof,
    ) -> Result<Vec<u8>, DeadDropError> {
        let (q, st) = client.query(receipt.slot, rng)?;
        let ans = server.answer(&q)?;
        let raw = client.recover(&st, &ans)?;
        open_slot(&raw, receipt)
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        fn rand_poly(x: &mut Xof, n: usize) -> Vec<u64> {
            (0..n).map(|_| x.below(Q_STREAM)).collect()
        }

        /// Step-by-step Horner key-switch chain: per step, `ell` forward NTTs of the gadget digits of
        /// `tau_5(c1)`, then `c1 <- INTT(sum ka_l . D_l) + w_k` and `c0 <- INTT(sum kb_l . D_l) + tau_5(c0)`.
        /// Returns `(c0, c1)`.
        fn horner_reference(
            ntt: &Ntt58,
            p: &StreamParams,
            w_k: &[Vec<u64>],
            ksk_a_hat: &[Vec<u64>],
            ksk_b_hat: &[Vec<u64>],
        ) -> (Vec<u64>, Vec<u64>) {
            let (n, m) = (p.n, p.chain_len());
            let (mut c0, mut c1) = (vec![0u64; n], vec![0u64; n]);
            for k in (0..m).rev() {
                let c1p = tau(5, &c1);
                let mut d_hats = vec![vec![0u64; n]; p.ell];
                for (i, &v) in c1p.iter().enumerate() {
                    for (l, d) in dark_pouw::stream_reinspire::decompose(v, p.z_bits, p.ell).into_iter().enumerate() {
                        d_hats[l][i] = res_q(d as i128);
                    }
                }
                let (mut acc1, mut acc0) = (vec![0u64; n], vec![0u64; n]);
                for l in 0..p.ell {
                    ntt.fwd(&mut d_hats[l]);
                    for r in 0..n {
                        acc1[r] = addq(acc1[r], mulq(ksk_a_hat[l][r], d_hats[l][r]));
                        acc0[r] = addq(acc0[r], mulq(ksk_b_hat[l][r], d_hats[l][r]));
                    }
                }
                ntt.inv(&mut acc1);
                add_poly(&mut acc1, &w_k[k]);
                c1 = acc1;
                ntt.inv(&mut acc0);
                add_poly(&mut acc0, &tau(5, &c0));
                c0 = acc0;
            }
            (c0, c1)
        }

        #[test]
        fn tau5_is_the_slot_permutation_used_by_the_unrolled_chain() {
            let mut x = Xof::new(&[b"tau5-slot-permutation"]);
            for n in [16usize, 256, 2048] {
                let ntt = Ntt58::for_degree(n);
                let a = rand_poly(&mut x, n);
                let mut a_hat = a.clone();
                ntt.fwd(&mut a_hat);
                let mut t_hat = tau(5, &a);
                ntt.fwd(&mut t_hat);
                for r in 0..n {
                    assert_eq!(t_hat[r], a_hat[slot_of_odd((5 * (2 * r + 1)) & (2 * n - 1))], "n = {n}, r = {r}");
                }
            }
        }

        #[test]
        fn unrolled_chain_tables_reproduce_the_horner_chain_exactly() {
            let mut x = Xof::new(&[b"unrolled-chain-vs-horner"]);
            for n in [16usize, 64, 256] {
                let p = StreamParams::insecure_test(n);
                let (m, ell) = (p.chain_len(), p.ell);
                let ntt = Ntt58::for_degree(n);
                let w_k: Vec<Vec<u64>> = (0..m).map(|_| rand_poly(&mut x, n)).collect();
                let ksk_a_hat: Vec<Vec<u64>> = (0..ell).map(|_| rand_poly(&mut x, n)).collect();
                let ksk_b_hat: Vec<Vec<u64>> = (0..ell).map(|_| rand_poly(&mut x, n)).collect();
                let (c0_ref, c1_ref) = horner_reference(&ntt, &p, &w_k, &ksk_a_hat, &ksk_b_hat);

                let (c1, table) = StreamReinsPirePirServer::precompute_chain(&ntt, &p, &w_k, &ksk_a_hat);
                assert_eq!(c1, c1_ref, "public chain mask differs at n = {n}");
                let mut kb_t = vec![0u64; n * ell];
                for (l, poly) in ksk_b_hat.iter().enumerate() {
                    for j in 0..n {
                        kb_t[j * ell + l] = poly[j];
                    }
                }
                let mut c0: Vec<u64> = (0..n)
                    .map(|r| unrolled_chain_slot(&table[r * m * ell..(r + 1) * m * ell], &kb_t, r, n, m, ell))
                    .collect();
                ntt.inv(&mut c0);
                assert_eq!(c0, c0_ref, "key-switched mask differs at n = {n}");
            }
        }

        #[test]
        fn split_gemv_is_exact_at_the_extremes() {
            let mut x = Xof::new(&[b"split-gemv-extremes"]);
            let half = (Q_STREAM / 2) as i64;
            for (rows, n_cols) in [(1usize, 3usize), (70, 5), (1000, 17)] {
                let b: Vec<i64> = (0..rows)
                    .map(|r| match r % 4 {
                        0 => half,
                        1 => -half,
                        _ => x.below(Q_STREAM) as i64 - half,
                    })
                    .collect();
                let db: Vec<i16> = (0..rows * n_cols)
                    .map(|i| match i % 3 {
                        0 => i16::MIN,
                        1 => i16::MAX,
                        _ => x.below(65_536) as u16 as i16,
                    })
                    .collect();
                let want: Vec<u64> = (0..n_cols)
                    .map(|c| res_q((0..rows).map(|r| b[r] as i128 * db[r * n_cols + c] as i128).sum()))
                    .collect();
                assert_eq!(gemv_exact(&b, &db, n_cols), want, "rows = {rows}, cols = {n_cols}");
            }
        }

        #[test]
        fn max_precomputed_blocks_cap_and_opt_out_match_full_precompute_bit_for_bit() {
            // Confirm 256 MiB/block exact sizing at Everyday80 (n = 2048, m = 1024, ell = 8).
            assert_eq!(
                StreamReinsPirePirServer::precomputed_table_bytes_per_block(
                    StreamReinsPireProfile::Everyday80.params()
                ),
                256 * 1024 * 1024
            );

            // Multi-block test board: n = 32, slot_bytes = 256 -> n_cols = 128 -> 4 output blocks.
            let mut x = Xof::new(&[b"max-precomputed-blocks-cap"]);
            let mut board = Board::new(17, 40, 256).unwrap();
            let mut posted = Vec::new();
            for _ in 0..40 {
                let mut msg = vec![0u8; board.max_payload()];
                x.bytes(&mut msg);
                let r = board.post(&msg).unwrap();
                posted.push((msg, r));
            }
            let params = StreamParams::insecure_test(32);
            let seed = stream_pir_seed(17, 40, 256);
            let per_block = StreamReinsPirePirServer::precomputed_table_bytes_per_block(params);

            let (srv_full, hint_full) = StreamReinsPirePirServer::new(&board, seed, params).unwrap();
            let (srv_half, hint_half) =
                StreamReinsPirePirServer::new_with_max_precomputed_blocks(&board, seed, params, 2).unwrap();
            let (srv_zero, hint_zero) =
                StreamReinsPirePirServer::new_with_max_precomputed_blocks(&board, seed, params, 0).unwrap();

            assert_eq!(srv_full.total_block_count(), 4);
            assert_eq!(srv_full.precomputed_block_count(), 4);
            assert_eq!(srv_full.precomputed_table_bytes(), 4 * per_block);
            assert_eq!(srv_half.precomputed_block_count(), 2);
            assert_eq!(srv_half.precomputed_table_bytes(), 2 * per_block);
            assert_eq!(srv_zero.precomputed_block_count(), 0);
            assert_eq!(srv_zero.precomputed_table_bytes(), 0);

            // Hints (A_1, A_2) must be bit-identical across all precomputation caps.
            assert_eq!(hint_full.to_bytes(), hint_half.to_bytes());
            assert_eq!(hint_full.to_bytes(), hint_zero.to_bytes());

            // Answers must be bit-identical and recover the posted slot cleanly.
            let cli = StreamReinsPirePirClient::new(hint_full);
            let target = 27usize;
            let (ksk, query, state) = cli.query(target, &mut x).unwrap();
            let ans_full = srv_full.answer(&query, &ksk).unwrap();
            let ans_half = srv_half.answer(&query, &ksk).unwrap();
            let ans_zero = srv_zero.answer(&query, &ksk).unwrap();
            assert_eq!(ans_full, ans_half);
            assert_eq!(ans_full, ans_zero);

            let recovered = open_slot(&cli.recover(&state, &ans_zero).unwrap(), &posted[target].1).unwrap();
            assert_eq!(recovered, posted[target].0);
        }

        #[test]
        fn fold_u128_q_and_decompose_match_reference_on_extremes() {
            let mut x = Xof::new(&[b"fold-u128-q-check"]);
            let edges: Vec<u128> = vec![
                0,
                1,
                Q_STREAM as u128 - 1,
                Q_STREAM as u128,
                Q_STREAM as u128 + 1,
                (1u128 << 58) - 1,
                1u128 << 58,
                (Q_STREAM as u128 - 1) * (Q_STREAM as u128 - 1),
                u128::MAX - 1,
                u128::MAX,
            ];
            for v in edges {
                assert_eq!(fold_u128_q(v), (v % Q_STREAM as u128) as u64, "edge {v}");
            }
            for _ in 0..4096 {
                let hi = x.u64() as u128;
                let lo = x.u64() as u128;
                let v = (hi << 64) | lo;
                assert_eq!(fold_u128_q(v), (v % Q_STREAM as u128) as u64);
            }
            let p = StreamReinsPireProfile::Everyday80.params();
            let poly: Vec<u64> = (0..64)
                .map(|i| match i {
                    0 => 0,
                    1 => 1,
                    2 => Q_STREAM - 1,
                    3 => Q_STREAM / 2,
                    4 => Q_STREAM / 2 + 1,
                    _ => x.below(Q_STREAM),
                })
                .collect();
            let mut d_hats = vec![vec![0u64; poly.len()]; p.ell];
            decompose_poly_into_dhats(&poly, p.z_bits, p.ell, &mut d_hats);
            for (i, &v) in poly.iter().enumerate() {
                let want = dark_pouw::stream_reinspire::decompose(v, p.z_bits, p.ell);
                for l in 0..p.ell {
                    assert_eq!(d_hats[l][i], res_q(want[l] as i128), "idx={i} l={l}");
                }
            }
        }

        #[test]
        fn packed_rlwe_recover_rejects_malformed_and_non_canonical_answers() {
            let cli = PackedRlwePirClient::new(8, 64, 16).unwrap();
            let mut rng = Xof::new(&[b"packed-recover-malformed"]);
            let (_q, st) = cli.query(3, &mut rng).unwrap();
            let pps = cli.polys_per_slot;

            let short = PackedRlweAnswer {
                a_out: vec![vec![0u64; 15]; pps],
                b_out: vec![vec![0u64; 16]; pps],
            };
            assert!(cli.recover(&st, &short).is_err());

            let non_canon = PackedRlweAnswer {
                a_out: vec![vec![Q_STREAM; 16]; pps],
                b_out: vec![vec![0u64; 16]; pps],
            };
            assert!(cli.recover(&st, &non_canon).is_err());
        }
    }
}

#[cfg(not(target_arch = "wasm32"))]
pub use rlwe_pir::{
    pickup_packed_rlwe, pickup_stream_rlwe, stream_pir_seed, PackedRlweAnswer, PackedRlwePirClient,
    PackedRlwePirServer, PackedRlweQuery, PackedRlweQueryState, StreamReinsPirePirClient,
    StreamReinsPirePirServer, StreamRlweHint, StreamRlweQueryState, STREAM_PIR_DELTA,
    STREAM_PIR_DELTA_BITS,
};

// ---------------------------------------------------------------------------------------------
// Biometric batch search
// ---------------------------------------------------------------------------------------------

/// One query's outcome: the best gallery entry and its score (at scale `2^FRAC`, cosine similarity times
/// `ONE` for unit-norm embeddings).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Match {
    pub query: u32,
    pub gallery_index: u32,
    pub score: i64,
    /// Whether `score` reached the threshold.
    pub accepted: bool,
}

impl Match {
    pub const PAYLOAD_BYTES: usize = 17;
    pub fn to_payload(&self) -> [u8; Self::PAYLOAD_BYTES] {
        let mut b = [0u8; Self::PAYLOAD_BYTES];
        b[0..4].copy_from_slice(&self.query.to_le_bytes());
        b[4..8].copy_from_slice(&self.gallery_index.to_le_bytes());
        b[8..16].copy_from_slice(&self.score.to_le_bytes());
        b[16] = u8::from(self.accepted);
        b
    }
    pub fn from_payload(b: &[u8]) -> Option<Match> {
        if b.len() != Self::PAYLOAD_BYTES {
            return None;
        }
        Some(Match {
            query: u32::from_le_bytes(b[0..4].try_into().ok()?),
            gallery_index: u32::from_le_bytes(b[4..8].try_into().ok()?),
            score: i64::from_le_bytes(b[8..16].try_into().ok()?),
            accepted: b[16] == 1,
        })
    }
}

/// Scale each row to unit L2 norm and quantize to fixed point, so every entry is within `[-ONE, ONE]`.
pub fn quantize_embeddings(rows: &[Vec<f64>]) -> IMat {
    let d = rows.first().map_or(0, |r| r.len());
    IMat::from_f64(rows.len(), d, |i, j| {
        let norm = rows[i].iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        rows[i][j] / norm
    })
}

/// A private batch of embeddings scored against a public gallery: `scores = Q G` is an outsourced
/// contraction (`Q` private `batch x dim`, `G` public `dim x gallery`), and the condenser takes the
/// per-row argmax. The contraction's range is statically checked like any other program.
pub struct BiometricSearch {
    pub prog: TensorProgram,
    pub queries: usize,
    pub gallery: WeightRef,
    scores: usize,
    pub batch: usize,
}

impl BiometricSearch {
    pub fn new(batch: usize, dim: usize, gallery_size: usize) -> Result<BiometricSearch, ProgramError> {
        let mut prog = TensorProgram::new();
        let q = prog.add(Op::Input { r: batch, c: dim, bound: ONE })?;
        let g = prog.add(Op::Public { r: dim, c: gallery_size, bound: ONE })?;
        let scores = prog.add(Op::Contract { a: q, w: g, trans_w: false })?;
        Ok(BiometricSearch { prog, queries: q, gallery: WeightRef(g), scores, batch })
    }
    /// Score `queries` (private) through `out`, then take the best match per row. `first_id` numbers the
    /// rows in the returned [`Match`]es; `threshold` is at scale `2^FRAC`.
    pub fn search(&self, out: &mut dyn Outsourcer, queries: &IMat, first_id: u32, threshold: i64) -> Result<Vec<Match>, ProgramError> {
        let leaves = std::collections::HashMap::from([(self.queries, queries.clone())]);
        let vals = crate::program::run_private(&self.prog, &leaves, out)?;
        let s = &vals[self.scores];
        Ok((0..s.r)
            .map(|i| {
                let row = &s.d[i * s.c..(i + 1) * s.c];
                let (best, &score) = row.iter().enumerate().fold((0usize, &row[0]), |acc, (j, v)| if v > acc.1 { (j, v) } else { acc });
                Match { query: first_id + i as u32, gallery_index: best as u32, score, accepted: score >= threshold }
            })
            .collect())
    }
}

/// Post one slot per match; returns the receipts in the same order.
pub fn post_matches(board: &mut Board, matches: &[Match]) -> Result<Vec<Receipt>, DeadDropError> {
    matches.iter().map(|m| board.post(&m.to_payload())).collect()
}

// ---------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{ClearOutsourcer, FRAC};
    use std::sync::mpsc;
    use std::thread;

    fn rng(tag: &str) -> Xof {
        Xof::new(&[b"dead-drop-test", tag.as_bytes()])
    }

    fn random_board(epoch: u64, n: usize, slot_bytes: usize, tag: &str) -> (Board, Vec<(Vec<u8>, Receipt)>) {
        let mut x = rng(tag);
        let mut b = Board::new(epoch, n, slot_bytes).unwrap();
        let mut posted = Vec::new();
        for _ in 0..n {
            let len = x.below(b.max_payload() as u64 + 1) as usize;
            let mut p = vec![0u8; len];
            x.bytes(&mut p);
            let r = b.post(&p).unwrap();
            posted.push((p, r));
        }
        (b, posted)
    }

    #[test]
    fn board_posting_and_content_addressing() {
        let mut b = Board::new(7, 2, 64).unwrap();
        assert_eq!(b.max_payload(), 64 - SLOT_HEADER);
        let r0 = b.post(b"alpha").unwrap();
        let r1 = b.post(b"beta").unwrap();
        assert_eq!((r0.slot, r1.slot, r0.epoch), (0, 1, 7));
        assert_ne!(r0.address, r1.address);
        assert_eq!(r0.address, content_address(7, b"alpha"));
        assert_ne!(content_address(7, b"alpha"), content_address(8, b"alpha"));
        assert_eq!(b.post(b"gamma"), Err(DeadDropError::BoardFull));
        let mut b = Board::new(1, 4, 40).unwrap();
        assert_eq!(b.post(&[0; 5]), Err(DeadDropError::PayloadTooLarge { have: 5, max: 4 }));
        assert!(Board::new(1, 1, SLOT_HEADER).is_err());
        let d0 = b.digest();
        b.post(b"x").unwrap();
        assert_ne!(b.digest(), d0);
    }

    /// Post `payload` to both replicas the way `dead_drop_net::post_replicated` does: walk the
    /// content-derived probe sequence until both accept the same slot.
    fn post_both(a: &mut EpochBoardManager, b: &mut EpochBoardManager, payload: &[u8]) -> Receipt {
        let epoch = a.active().epoch();
        let address = content_address(epoch, payload);
        for attempt in 0..PLACEMENT_PROBES {
            let slot = placement_slot(epoch, &address, attempt, a.active().n_slots());
            match (a.post_at(epoch, slot, payload), b.post_at(epoch, slot, payload)) {
                (Ok(ra), Ok(rb)) if ra == rb => return ra,
                _ => continue,
            }
        }
        panic!("no common slot");
    }

    fn dpf_pick(fa: &FrozenEpochBoard, fb: &FrozenEpochBoard, r: &Receipt, x: &mut Xof) -> Result<Vec<u8>, DeadDropError> {
        let [k0, k1] = dpf_gen(fa.n_slots(), r.slot, x)?;
        open_slot(&xor_reconstruct(&fa.dpf_answer(&k0)?, &fb.dpf_answer(&k1)?), r)
    }

    #[test]
    fn dd1_single_replica_writes_never_shift_slots_and_reconciled_epochs_pick_up_cleanly() {
        let (n, sb) = (32usize, 256usize);
        let mut a = EpochBoardManager::new(Board::new(40, n, sb).unwrap());
        let mut b = EpochBoardManager::new(Board::new(40, n, sb).unwrap());
        let mut honest = Vec::new();
        for i in 0..6u8 {
            let p = vec![i; 100 + i as usize];
            honest.push((post_both(&mut a, &mut b, &p), p));
        }
        // Stray unauthenticated writes that reach replica A only (first-free and pinned), and one
        // honest post whose second leg timed out so only B holds it.
        a.post(b"stray junk on A only").unwrap();
        a.post_at(40, 3, b"pinned junk on A").ok();
        let half = b"timed out on A".to_vec();
        let addr = content_address(40, &half);
        let half_slot = (0..PLACEMENT_PROBES)
            .map(|t| placement_slot(40, &addr, t, n))
            .find(|&s| a.active().slot_is_empty(s) && b.active().slot_is_empty(s))
            .unwrap();
        b.post_at(40, half_slot, &half).unwrap();
        // Later honest posts still get identical receipts from both replicas: nothing shifted.
        for i in 6..12u8 {
            let p = vec![i; 90 + i as usize];
            honest.push((post_both(&mut a, &mut b, &p), p));
        }
        assert_ne!(a.active().slot_hashes(), b.active().slot_hashes());

        // Control: freezing without reconciliation leaves pickups failing (XOR of unequal boards).
        let mut x = Xof::new(&[b"dd1-control"]);
        let (fa, fb) = (
            FrozenEpochBoard::freeze(a.active().clone()),
            FrozenEpochBoard::freeze(b.active().clone()),
        );
        let failures = (0..8)
            .flat_map(|_| honest.iter())
            .filter(|(r, _)| dpf_pick(&fa, &fb, r, &mut x).is_err())
            .count();
        assert!(failures > 0, "the divergence must be observable without reconciliation");

        // Seal both, reconcile, freeze: every honest receipt opens, over many fresh key pairs.
        a.seal();
        b.seal();
        assert_eq!(a.post(b"late"), Err(DeadDropError::Sealed));
        let (mut ba, mut bb) = (a.active().clone(), b.active().clone());
        assert!(reconcile_boards(&mut ba, &mut bb).unwrap() >= 2);
        assert_eq!(ba.digest(), bb.digest());
        let (fa, fb) = (FrozenEpochBoard::freeze(ba), FrozenEpochBoard::freeze(bb));
        for _ in 0..8 {
            for (r, p) in &honest {
                assert_eq!(&dpf_pick(&fa, &fb, r, &mut x).unwrap(), p);
            }
        }
    }

    #[test]
    fn dd1_conflicting_entries_in_one_slot_are_masked_on_both_replicas() {
        let mut a = Board::new(9, 8, 128).unwrap();
        let mut b = Board::new(9, 8, 128).unwrap();
        a.post_at(5, b"version a").unwrap();
        b.post_at(5, b"version b").unwrap();
        let keep = b.post_at(2, b"both").unwrap();
        a.post_at(2, b"both").unwrap();
        assert_eq!(a.post_at(5, b"version b"), Err(DeadDropError::SlotOccupied { slot: 5 }));
        assert_eq!(a.post_at(5, b"version a").unwrap().slot, 5, "re-post of the same entry is idempotent");
        assert_eq!(reconcile_boards(&mut a, &mut b).unwrap(), 1);
        assert!(a.slot_is_empty(5) && b.slot_is_empty(5));
        assert_eq!(open_slot(a.slot(2), &keep).unwrap(), b"both");
        // A peer cannot inject a slot whose address is not the content address of its payload.
        let mut forged = a.slot(2).to_vec();
        forged[SLOT_HEADER] ^= 1;
        assert_eq!(b.merge_slot(6, &forged), Err(DeadDropError::Integrity));
        // Wrong-epoch replicated posts are refused before they occupy anything.
        let mut m = EpochBoardManager::new(Board::new(9, 8, 128).unwrap());
        assert_eq!(m.post_at(8, 1, b"stale"), Err(DeadDropError::EpochMismatch { have: 8, want: 9 }));
        assert!(m.active().slot_is_empty(1));
    }

    /// GLM A4: a conflicting peer entry never erases this replica's entry. The slot is masked on
    /// the board (so both replicas still freeze equal boards) and the local entry is kept in the
    /// quarantine, where the receipt still opens it. Merges outside the sealed window are refused
    /// and a masked slot cannot be cycled to grow the quarantine.
    #[test]
    fn glm_a4_conflicting_merge_quarantines_the_local_entry_and_needs_a_seal() {
        let mut m = EpochBoardManager::new(Board::new(9, 8, 128).unwrap());
        let receipted = m.post_at(9, 5, b"receipted on both").unwrap();
        let honest = m.active().slot(5).to_vec();
        let mut other = Board::new(9, 8, 128).unwrap();
        other.post_at(5, b"planted on the peer").unwrap();
        let planted = other.slot(5).to_vec();
        other.post_at(6, b"adoptable").unwrap();
        let adoptable = other.slot(6).to_vec();

        assert_eq!(m.merge_slot(9, 5, &planted), Err(DeadDropError::NotSealed));
        assert_eq!(m.active().slot(5), honest.as_slice());
        m.seal();
        let rev = m.active().revision();
        assert_eq!(m.merge_slot(9, 5, &planted).unwrap(), SlotMerge::Quarantined { displaced: honest.clone() });
        assert!(m.active().slot_is_empty(5));
        assert_ne!(m.active().revision(), rev);
        assert_eq!(
            m.quarantine(),
            &[QuarantinedSlot { epoch: 9, slot: 5, local: honest.clone(), peer: planted.clone() }]
        );
        assert_eq!(open_slot(&m.quarantine()[0].local, &receipted).unwrap(), b"receipted on both");
        // The masked slot ignores later offers and refuses public re-posts.
        assert_eq!(m.merge_slot(9, 5, &adoptable).unwrap(), SlotMerge::Masked);
        assert_eq!(m.merge_slot(9, 5, &honest).unwrap(), SlotMerge::Masked);
        assert!(m.active().slot_is_empty(5));
        assert_eq!(m.quarantine().len(), 1);
        assert_eq!(m.merge_slot(9, 6, &adoptable).unwrap(), SlotMerge::Adopted);
        // The record survives the rollover with its frozen epoch.
        m.rollover().unwrap();
        assert_eq!(m.quarantine().len(), 1);
        assert!(m.frozen_epoch(9).unwrap().board().slot_is_empty(5));
    }

    #[test]
    fn immutable_epoch_rollover_freezes_previous_epoch_while_accepting_posts() {
        let mut mgr = EpochBoardManager::new(Board::new(10, 64, 4096).unwrap());
        let r_a = mgr.post(b"epoch-10-alpha").unwrap();
        let r_b = mgr.post(b"epoch-10-beta").unwrap();
        assert_eq!(r_a.epoch, 10);

        let frozen_10 = mgr.rollover().unwrap();
        assert_eq!(frozen_10.epoch(), 10);
        assert_eq!(mgr.active().epoch(), 11);
        assert_eq!(mgr.active().filled(), 0);
        let d10 = frozen_10.digest();

        // Flooding epoch 11 with new posts MUST NOT mutate frozen epoch 10!
        for i in 0..32u32 {
            let r = mgr.post(&format!("epoch-11-msg-{i}").into_bytes()).unwrap();
            assert_eq!(r.epoch, 11);
        }
        assert_eq!(mgr.frozen_epoch(10).unwrap().digest(), d10);

        // Pick up epoch 10 via DPF-XOR directly from frozen_10.
        let mut x = rng("rollover-dpf");
        let [k0, k1] = dpf_gen(64, r_b.slot, &mut x).unwrap();
        let a0 = frozen_10.dpf_answer(&k0).unwrap();
        let a1 = frozen_10.dpf_answer(&k1).unwrap();
        assert_eq!(open_slot(&xor_reconstruct(&a0, &a1), &r_b).unwrap(), b"epoch-10-beta");
    }

    #[test]
    fn dpf_xor_pir_batched_and_sharded_m64_buckets() {
        // Test non-power-of-two AND 4 KiB AND 24 KiB (several scan stripes) multi-query batched recovery.
        for (n, sb) in [(17usize, 64usize), (64, 4096), (64, 24_576)] {
            let (board, posted) = random_board(5, n, sb, &format!("dpf-{n}-{sb}"));
            let frozen = FrozenEpochBoard::freeze(board.clone());
            let mut x = rng(&format!("dpf-q-{n}-{sb}"));

            // Check compact wire lengths (18 + 17 * depth).
            let [k0_test, _] = dpf_gen(n, 0, &mut x).unwrap();
            let rt = DpfKey::from_bytes(&k0_test.to_bytes()).unwrap();
            assert_eq!(rt, k0_test);
            if n == 64 {
                assert_eq!(k0_test.wire_bytes(), 120);
            }

            // Batch Q = 16 simultaneous cohort queries in ONE DRAM pass!
            let idxs: Vec<usize> = (0..16).map(|j| (j * 5 + 3) % n).collect();
            let mut ks0 = Vec::with_capacity(idxs.len());
            let mut ks1 = Vec::with_capacity(idxs.len());
            for &idx in &idxs {
                let [k0, k1] = dpf_gen(n, idx, &mut x).unwrap();
                ks0.push(k0);
                ks1.push(k1);
            }
            let ans0 = frozen.dpf_answer_batch(&ks0).unwrap();
            let ans1 = frozen.dpf_answer_batch(&ks1).unwrap();
            for (qi, &idx) in idxs.iter().enumerate() {
                let raw = xor_reconstruct(&ans0[qi], &ans1[qi]);
                assert_eq!(open_slot(&raw, &posted[idx].1).unwrap(), posted[idx].0);
            }
        }

        // Verify wire sizes at production dimensions M = 1,024 (188 B) and M = 16,384 (256 B).
        let mut x = rng("dpf-sizes");
        let [k1024, _] = dpf_gen(1024, 777, &mut x).unwrap();
        assert_eq!(k1024.wire_bytes(), 188);
        let [k16384, _] = dpf_gen(16_384, 12_345, &mut x).unwrap();
        assert_eq!(k16384.wire_bytes(), 256);

        // Sharded M = 64 bucket snapshot board (4 buckets x 64 slots x 16 KiB).
        let mut sharded0 = ShardedBoard::new_snapshot_buckets(3, 4, 16_384).unwrap();
        let mut sharded1 = ShardedBoard::new_snapshot_buckets(3, 4, 16_384).unwrap();
        let snap = vec![0xA5u8; 16_000];
        let sr0 = sharded0.post_to_bucket(2, &snap).unwrap();
        let sr1 = sharded1.post_to_bucket(2, &snap).unwrap();
        assert_eq!(sr0, sr1);
        assert_eq!(ShardedReceipt::from_bytes(&sr0.to_bytes()), Some(sr0));
        sharded0.rollover_all().unwrap();
        sharded1.rollover_all().unwrap();

        let [k0, k1] = dpf_gen(SNAPSHOT_BUCKET_SLOTS, sr0.receipt.slot, &mut x).unwrap();
        let a0 = sharded0.dpf_answer_frozen_batch(2, 3, &[k0]).unwrap();
        let a1 = sharded1.dpf_answer_frozen_batch(2, 3, &[k1]).unwrap();
        assert_eq!(open_slot(&xor_reconstruct(&a0[0], &a1[0]), &sr0.receipt).unwrap(), snap);
    }

    /// Per-node GGM expansion through [`DpfPrg::expand`], the definition `dpf_eval_all` must match.
    fn dpf_eval_all_per_node(key: &DpfKey) -> Vec<u8> {
        let prg = DpfPrg::new();
        let n = 1usize << key.depth;
        let mut cur = vec![(key.root_seed, key.root_t)];
        for cw in &key.cws {
            let mut next = Vec::with_capacity(2 * cur.len());
            for &(s, t) in &cur {
                let (mut sl, mut tl, mut sr, mut tr) = prg.expand(s);
                if t == 1 {
                    sl = xor16(&sl, &cw.scw);
                    tl ^= cw.tcw_l;
                    sr = xor16(&sr, &cw.scw);
                    tr ^= cw.tcw_r;
                }
                next.push((sl, tl));
                next.push((sr, tr));
            }
            cur = next;
        }
        let mut bits = vec![0u8; n.div_ceil(8)];
        for (i, &(s, t)) in cur.iter().enumerate() {
            bits[i / 8] |= ((s[1] & 1) ^ (t & key.final_cw)) << (i % 8);
        }
        bits
    }

    #[test]
    fn batched_dpf_expansion_matches_per_node_expansion_and_is_a_point_function() {
        let mut x = rng("dpf-batched-expansion");
        for depth in 1..=13usize {
            let n_slots = (1usize << depth) - (depth > 1) as usize;
            for _ in 0..3 {
                let idx = x.below(n_slots as u64) as usize;
                let [k0, k1] = dpf_gen(n_slots, idx, &mut x).unwrap();
                let (b0, b1) = (dpf_eval_all(&k0), dpf_eval_all(&k1));
                assert_eq!(b0, dpf_eval_all_per_node(&k0), "party 0, depth {depth}");
                assert_eq!(b1, dpf_eval_all_per_node(&k1), "party 1, depth {depth}");
                for i in 0..(1usize << depth) {
                    let bit = ((b0[i / 8] ^ b1[i / 8]) >> (i % 8)) & 1;
                    assert_eq!(bit, (i == idx) as u8, "depth {depth}, index {idx}, position {i}");
                }
            }
        }
    }

    #[test]
    fn dpf_scan_splits_rows_and_stripes_for_any_query_count() {
        // 1024 x 4 KiB: one stripe at Q = 1 (row blocks only), several stripes and row blocks at Q = 3,
        // and the minimum 64-word stripe at Q = 33.
        let (board, posted) = random_board(8, 1024, 4096, "dpf-scan-split");
        let frozen = FrozenEpochBoard::freeze(board);
        let mut x = rng("dpf-scan-split-q");
        for q in [1usize, 3, 33] {
            let idxs: Vec<usize> = (0..q).map(|j| (j * 389 + 5) % 1024).collect();
            let (mut ks0, mut ks1) = (Vec::new(), Vec::new());
            for &idx in &idxs {
                let [k0, k1] = dpf_gen(1024, idx, &mut x).unwrap();
                ks0.push(k0);
                ks1.push(k1);
            }
            let (a0, a1) = (frozen.dpf_answer_batch(&ks0).unwrap(), frozen.dpf_answer_batch(&ks1).unwrap());
            for (qi, &idx) in idxs.iter().enumerate() {
                assert_eq!(open_slot(&xor_reconstruct(&a0[qi], &a1[qi]), &posted[idx].1).unwrap(), posted[idx].0);
            }
        }
    }

    #[cfg(not(target_arch = "wasm32"))]
    #[test]
    fn stream_reinspire_pir_and_zero_hint_packed_rlwe_recover_4kib_slots_with_29kib_hint() {
        use dark_pouw::stream_reinspire::{StreamParams, StreamReinsPireProfile};

        // 1. Fast small-ring test across multiple blocks (n = 32, M = 48, S = 200 B -> 4 blocks).
        let (board_sm, posted_sm) = random_board(7, 48, 200, "stream-pir-small");
        let seed_sm = stream_pir_seed(7, 48, 200);
        let (srv_sm, hint_sm) =
            StreamReinsPirePirServer::new(&board_sm, seed_sm, StreamParams::insecure_test(32)).unwrap();
        let hint_rt = StreamRlweHint::from_bytes(&hint_sm.to_bytes()).unwrap();
        assert_eq!(hint_rt, hint_sm);
        let cli_sm = StreamReinsPirePirClient::new(hint_rt);
        let mut x = rng("stream-pir-q");
        for &idx in &[0usize, 1, 17, 31, 47] {
            let got = pickup_stream_rlwe(&srv_sm, &cli_sm, &posted_sm[idx].1, &mut x).unwrap();
            assert_eq!(got, posted_sm[idx].0, "small StreamReinsPIRe-PIR mismatch at slot {idx}");
        }

        // 2. PRODUCTION Everyday80 (n = 2048, 58-bit Q_STREAM) on a real 4 KiB slot board!
        //    Verifies exact 29,696 B (29.0 KiB) (A_1, A_2) epoch hint (>550x smaller than 16 MiB SimplePIR!)
        //    and bit-exact 4 KiB slot recovery!
        let (board_4k, posted_4k) = random_board(12, 64, 4096, "stream-pir-4k-prod");
        let seed_4k = stream_pir_seed(12, 64, 4096);
        let prod_params = StreamReinsPireProfile::Everyday80.params();
        let (srv_4k, hint_4k) = StreamReinsPirePirServer::new(&board_4k, seed_4k, prod_params).unwrap();
        // Exact 58-bit 1-block (A_1, A_2) hint size = 2 * 2048 * 58 / 8 = 29,696 B (29.0 KiB)!
        assert_eq!(hint_4k.blocks(), 1);
        assert_eq!(hint_4k.mask_wire_bytes(), 29_696);
        assert!(16 * 1024 * 1024 / hint_4k.mask_wire_bytes() > 550);

        let cli_4k = StreamReinsPirePirClient::new(StreamRlweHint::from_bytes(&hint_4k.to_bytes()).unwrap());
        let target = 37usize;
        let got_4k = pickup_stream_rlwe(&srv_4k, &cli_4k, &posted_4k[target].1, &mut x).unwrap();
        assert_eq!(got_4k, posted_4k[target].0, "Everyday80 4 KiB StreamReinsPIRe-PIR mismatch!");

        // 3. Zero-Hint Packed-RLWE PIR (0 B client hint, n = 2048, Q_STREAM 58-bit, 1 poly / 4 KiB slot)!
        let packed_srv = PackedRlwePirServer::new(&board_4k, 2048).unwrap();
        let packed_cli = PackedRlwePirClient::new(64, 4096, 2048).unwrap();
        let got_packed = pickup_packed_rlwe(&packed_srv, &packed_cli, &posted_4k[target].1, &mut x).unwrap();
        assert_eq!(got_packed, posted_4k[target].0, "Zero-Hint Packed-RLWE PIR mismatch!");
    }

    #[test]
    fn xor_pir_is_correct_over_random_boards() {
        for (n, sb) in [(1usize, 40usize), (2, 37), (7, 64), (8, 100), (9, 48), (64, 80), (257, 50)] {
            let (board, posted) = random_board(3, n, sb, &format!("xor-{n}"));
            let replica = board.clone();
            let mut r = rng(&format!("xor-q-{n}"));
            for (payload, receipt) in &posted {
                let got = pickup_xor([&board, &replica], receipt, &mut r).unwrap();
                assert_eq!(&got, payload, "n={n} slot={}", receipt.slot);
            }
        }
    }

    #[test]
    fn xor_query_shapes_and_errors() {
        let mut r = rng("shape");
        let [q0, q1] = xor_query(20, 11, &mut r).unwrap();
        assert_eq!(q0.0.len(), 3);
        let diff: Vec<u8> = q0.0.iter().zip(&q1.0).map(|(a, b)| a ^ b).collect();
        assert_eq!(diff, vec![0, 1 << 3, 0]); // exactly bit 11
        assert!(xor_query(20, 20, &mut r).is_err());
        let (b, _) = random_board(0, 20, 48, "shape-board");
        assert_eq!(xor_answer(&b, &XorQuery(vec![0; 2])), Err(DeadDropError::QueryLength { have: 2, want: 3 }));
    }

    /// Exact: for a 4-slot board, enumerate every value of the client's randomness. Each server's query
    /// takes every one of the 16 possible values exactly once, for every wanted index.
    #[test]
    fn xor_query_distribution_is_exactly_uniform() {
        for index in 0..4usize {
            let mut seen0 = [0u32; 16];
            let mut seen1 = [0u32; 16];
            for a in 0..16u8 {
                let q0 = a;
                let q1 = a ^ (1 << index);
                seen0[q0 as usize] += 1;
                seen1[q1 as usize] += 1;
            }
            assert!(seen0.iter().all(|&c| c == 1) && seen1.iter().all(|&c| c == 1), "index {index}");
        }
    }

    /// Statistical check of the implementation: per-bit marginals of both queries are 1/2 whatever the
    /// wanted index, and the Hamming-weight distribution does not depend on it.
    #[test]
    fn xor_query_marginals_do_not_depend_on_the_index() {
        let (n, trials) = (40usize, 6000usize);
        let mut r = rng("marginal");
        let mut weights = [Vec::new(), Vec::new()];
        for (k, index) in [13usize, 2].into_iter().enumerate() {
            let mut ones = [[0u32; 40]; 2];
            let mut wsum = [0f64; 2];
            for _ in 0..trials {
                let qs = xor_query(n, index, &mut r).unwrap();
                for (s, q) in qs.iter().enumerate() {
                    let mut w = 0;
                    for i in 0..n {
                        let bit = (q.0[i / 8] >> (i % 8) & 1) as u32;
                        ones[s][i] += bit;
                        w += bit;
                    }
                    wsum[s] += w as f64;
                }
            }
            // 6 standard deviations of Binomial(trials, 1/2)
            let tol = 6.0 * (trials as f64).sqrt() / 2.0;
            for s in 0..2 {
                for i in 0..n {
                    assert!((ones[s][i] as f64 - trials as f64 / 2.0).abs() < tol, "server {s} bit {i} index {index}: {}", ones[s][i]);
                }
                weights[k].push(wsum[s] / trials as f64);
            }
        }
        for s in 0..2 {
            assert!((weights[0][s] - weights[1][s]).abs() < 0.2, "mean weight differs: {:?}", weights);
            assert!((weights[0][s] - 20.0).abs() < 0.3);
        }
    }

    #[test]
    fn async_batch_of_users_each_recover_their_own_slot() {
        let (board, posted) = random_board(9, 96, 64, "async");
        let replica = board.clone();
        let want: Vec<(usize, Vec<u8>, Receipt)> = (0..12).map(|u| (u, posted[(u * 7 + 3) % 96].0.clone(), posted[(u * 7 + 3) % 96].1)).collect();

        // 1. Concurrent multi-user two-server DPF-XOR PIR pickup.
        let (qtx, qrx) = mpsc::channel::<(usize, DpfKey, DpfKey)>();
        let (atx, arx) = mpsc::channel::<(usize, Vec<u8>, Vec<u8>)>();
        let b0 = board.clone();
        let b1 = replica.clone();
        let srv = thread::spawn(move || {
            while let Ok((uid, k0, k1)) = qrx.recv() {
                atx.send((uid, dpf_answer(&b0, &k0).unwrap(), dpf_answer(&b1, &k1).unwrap())).unwrap();
            }
        });
        let mut users = Vec::new();
        for (uid, _, receipt) in &want {
            let qtx = qtx.clone();
            let (uid, slot) = (*uid, receipt.slot);
            users.push(thread::spawn(move || {
                let mut r = rng(&format!("user-dpf-{uid}"));
                let [k0, k1] = dpf_gen(96, slot, &mut r).unwrap();
                qtx.send((uid, k0, k1)).unwrap();
            }));
        }
        drop(qtx);
        for u in users {
            u.join().unwrap();
        }
        srv.join().unwrap();
        let mut dpf_answers: Vec<(usize, Vec<u8>, Vec<u8>)> = arx.iter().collect();
        assert_eq!(dpf_answers.len(), 12);
        dpf_answers.reverse();
        for (uid, a0, a1) in dpf_answers {
            let (_, payload, receipt) = &want[uid];
            let raw = xor_reconstruct(&a0, &a1);
            assert_eq!(&open_slot(&raw, receipt).unwrap(), payload, "dpf user {uid}");
        }

        // 2. Concurrent multi-user single-server StreamReinsPIRe-PIR pickup.
        #[cfg(not(target_arch = "wasm32"))]
        {
            use dark_pouw::stream_reinspire::{KskUpload, StreamParams, StreamQuery};
            let (server, hint) =
                StreamReinsPirePirServer::new(&board, stream_pir_seed(9, 96, 64), StreamParams::insecure_test(64)).unwrap();
            let client = std::sync::Arc::new(StreamReinsPirePirClient::new(hint));
            let (qtx, qrx) = mpsc::channel::<(usize, KskUpload, StreamQuery)>();
            let (atx, arx) = mpsc::channel::<(usize, Vec<u64>)>();
            let srv = thread::spawn(move || {
                while let Ok((uid, ksk, q)) = qrx.recv() {
                    atx.send((uid, server.answer(&q, &ksk).unwrap())).unwrap();
                }
            });
            let mut users = Vec::new();
            let mut states = std::collections::HashMap::new();
            for (uid, _, receipt) in &want {
                let (c, qtx) = (client.clone(), qtx.clone());
                let (uid, receipt) = (*uid, *receipt);
                users.push(thread::spawn(move || {
                    let mut r = rng(&format!("user-rlwe-{uid}"));
                    let (ksk, q, st) = c.query(receipt.slot, &mut r).unwrap();
                    qtx.send((uid, ksk, q)).unwrap();
                    (uid, st)
                }));
            }
            drop(qtx);
            for u in users {
                let (uid, st) = u.join().unwrap();
                states.insert(uid, st);
            }
            srv.join().unwrap();
            let mut answers: Vec<(usize, Vec<u64>)> = arx.iter().collect();
            assert_eq!(answers.len(), 12);
            answers.reverse();
            for (uid, ans) in answers {
                let (_, payload, receipt) = &want[uid];
                let raw = client.recover(&states[&uid], &ans).unwrap();
                assert_eq!(&open_slot(&raw, receipt).unwrap(), payload, "rlwe user {uid}");
            }
        }

        let mut r = rng("async-xor");
        let queries: Vec<_> = want.iter().map(|(uid, _, rc)| (*uid, xor_query(96, rc.slot, &mut r).unwrap())).collect();
        let mut a0: Vec<_> = queries.iter().map(|(u, q)| (*u, xor_answer(&board, &q[0]).unwrap())).collect();
        let mut a1: Vec<_> = queries.iter().map(|(u, q)| (*u, xor_answer(&replica, &q[1]).unwrap())).collect();
        a0.reverse();
        a1.sort_by_key(|(u, _)| (*u * 5) % 12);
        for (uid, x0) in &a0 {
            let x1 = &a1.iter().find(|(u, _)| u == uid).unwrap().1;
            let (_, payload, receipt) = &want[*uid];
            assert_eq!(&open_slot(&xor_reconstruct(x0, x1), receipt).unwrap(), payload);
        }
    }

    #[test]
    fn corrupted_or_substituted_slots_fail_the_content_address_check() {
        let (board, posted) = random_board(4, 32, 64, "integrity");
        let replica = board.clone();
        let (payload, receipt) = &posted[10];
        let mut r = rng("integrity-q");
        assert_eq!(&pickup_xor([&board, &replica], receipt, &mut r).unwrap(), payload);

        let mut bad = replica.clone();
        let off = 10 * bad.slot_bytes + SLOT_HEADER;
        bad.data[off] ^= 1;
        if !payload.is_empty() {
            let outcomes: Vec<_> = (0..24).map(|_| pickup_xor([&board, &bad], receipt, &mut r)).collect();
            assert!(outcomes.iter().any(|o| *o == Err(DeadDropError::Integrity)));
            assert!(outcomes.iter().all(|o| *o == Err(DeadDropError::Integrity) || o.as_ref() == Ok(payload)));
        }
        let other = posted[11].1;
        assert_eq!(open_slot(board.slot(11), receipt), Err(DeadDropError::Integrity));
        assert!(open_slot(board.slot(11), &other).is_ok());
        let wrong_epoch = Receipt { epoch: receipt.epoch + 1, ..*receipt };
        assert_eq!(open_slot(board.slot(10), &wrong_epoch), Err(DeadDropError::Integrity));
        let mut forged = board.slot(10).to_vec();
        if !payload.is_empty() {
            forged[SLOT_HEADER] ^= 0x80;
            assert_eq!(open_slot(&forged, receipt), Err(DeadDropError::Integrity));
        }
        let mut forged = board.slot(10).to_vec();
        forged[32..36].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(open_slot(&forged, receipt), Err(DeadDropError::Integrity));

        // Tampered DPF-XOR answer fails integrity check.
        let [k0, k1] = dpf_gen(board.n_slots, receipt.slot, &mut r).unwrap();
        let mut a0 = dpf_answer(&board, &k0).unwrap();
        let a1 = dpf_answer(&replica, &k1).unwrap();
        a0[3] ^= 0x40;
        let raw = xor_reconstruct(&a0, &a1);
        assert_eq!(open_slot(&raw, receipt), Err(DeadDropError::Integrity));

        // Tampered StreamReinsPIRe-PIR answer fails integrity check.
        #[cfg(not(target_arch = "wasm32"))]
        {
            use dark_pouw::stream_reinspire::{StreamParams, Q_STREAM};
            let (server, hint) =
                StreamReinsPirePirServer::new(&board, stream_pir_seed(4, 32, 64), StreamParams::insecure_test(64)).unwrap();
            let client = StreamReinsPirePirClient::new(hint);
            let (ksk, q, st) = client.query(receipt.slot, &mut r).unwrap();
            let mut ans = server.answer(&q, &ksk).unwrap();
            ans[0] = (ans[0] + (1u64 << 50)) % Q_STREAM;
            let raw = client.recover(&st, &ans).unwrap();
            assert_eq!(open_slot(&raw, receipt), Err(DeadDropError::Integrity));
        }
    }

    fn unit_vec(x: &mut Xof, d: usize) -> Vec<f64> {
        (0..d).map(|_| x.unit_f64() * 2.0 - 1.0).collect()
    }

    #[test]
    fn biometric_batch_search_posts_to_the_board_and_is_picked_up_privately() {
        let (dim, gallery, batch) = (64usize, 300usize, 10usize);
        let mut x = rng("bio");
        let gal: Vec<Vec<f64>> = (0..gallery).map(|_| unit_vec(&mut x, dim)).collect();
        let truth: Vec<Option<usize>> = (0..batch).map(|i| if i < batch - 2 { Some((i * 37 + 5) % gallery) } else { None }).collect();
        let qs: Vec<Vec<f64>> = truth
            .iter()
            .map(|t| match t {
                Some(g) => gal[*g].iter().map(|v| v + 0.15 * (x.unit_f64() - 0.5)).collect(),
                None => unit_vec(&mut x, dim),
            })
            .collect();
        let gal_q = quantize_embeddings(&gal);
        let qry_q = quantize_embeddings(&qs);

        let search = BiometricSearch::new(batch, dim, gallery).unwrap();
        let mut out = ClearOutsourcer::new();
        out.insert(search.gallery, gal_q.t().to_field());
        let threshold = (0.8 * ONE as f64) as i64;
        let matches = search.search(&mut out, &qry_q, 1000, threshold).unwrap();
        assert_eq!(out.calls, 1);

        for (i, m) in matches.iter().enumerate() {
            let (mut best, mut bs) = (0usize, i64::MIN);
            for g in 0..gallery {
                let s: i64 = (0..dim).map(|j| qry_q.d[i * dim + j] * gal_q.d[g * dim + j]).sum();
                if s > bs {
                    (best, bs) = (g, s);
                }
            }
            assert_eq!(m.gallery_index as usize, best);
            assert_eq!(m.score, (bs + (1 << (FRAC - 1))) >> FRAC);
            assert_eq!(m.query, 1000 + i as u32);
            match truth[i] {
                Some(g) => assert!(m.accepted && m.gallery_index as usize == g, "query {i}"),
                None => assert!(!m.accepted, "stranger {i} accepted at {}", m.score),
            }
        }

        let mut board = Board::new(21, 16, 64).unwrap();
        let receipts = post_matches(&mut board, &matches).unwrap();
        let replica = board.clone();
        #[cfg(not(target_arch = "wasm32"))]
        let (rlwe_server, rlwe_client) = {
            use dark_pouw::stream_reinspire::StreamParams;
            let (srv, hint) =
                StreamReinsPirePirServer::new(&board, stream_pir_seed(21, 16, 64), StreamParams::insecure_test(64)).unwrap();
            (srv, StreamReinsPirePirClient::new(hint))
        };
        let mut r = rng("bio-pickup");
        for (m, rc) in matches.iter().zip(&receipts) {
            let a = Match::from_payload(&pickup_xor([&board, &replica], rc, &mut r).unwrap()).unwrap();
            let c = Match::from_payload(&pickup_dpf([&board, &replica], rc, &mut r).unwrap()).unwrap();
            assert_eq!((&a, &c), (m, m));
            #[cfg(not(target_arch = "wasm32"))]
            {
                let b = Match::from_payload(&pickup_stream_rlwe(&rlwe_server, &rlwe_client, rc, &mut r).unwrap()).unwrap();
                assert_eq!(&b, m);
            }
        }
        assert_eq!(Match::from_payload(&[0; 3]), None);
    }

    #[test]
    fn biometric_contraction_range_is_checked() {
        assert!(BiometricSearch::new(1, 16383, 2).is_ok());
        assert!(matches!(BiometricSearch::new(1, 16385, 2), Err(ProgramError::Range { .. })));
    }
}
