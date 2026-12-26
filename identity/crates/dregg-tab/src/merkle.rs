// SPDX-License-Identifier: AGPL-3.0-or-later
//! Merkle-indexed `PayWord`: one segment of `C` hash chains of length `S` (`S = 2^s`,
//! `C = 2^c`, `S * C <= 2^24` ticks) whose any cumulative amount settles in one verification of
//! at most `S + c` hashes. `S = 64`, `C = 2^14` pays `2^20` ticks at `<= 78` hashes a settlement.
//!
//! ```text
//! H(x)     = Keccak256("DTABPW01" || tab_id || seg_id || x)             (the crate's step, unchanged)
//! rho_j    = H^S(seed_j)                                                 j in 0..C
//! node     = Keccak256("DTABMN01" || seg_id || left || right)           (104 B, one block)
//! seg_root = MerkleRoot(rho_0 .. rho_{C-1})                              leaf position = j
//! ```
//!
//! Cumulative tick `T` in `1..=S*C` lives in chain `j = (T - 1) / S` at depth
//! `i = ((T - 1) % S) + 1` and is the value `p = H^{S - i}(seed_j)`. It is checked either against
//! an earlier verified preimage of the same chain (`H^{delta}(p) == last`: the streaming path,
//! the unchanged `108 B` `DTIK0001` frame) or from nothing (`H^i(p) == rho_j`, then `c` nodes up
//! to `seg_root`, with `j` choosing left or right at each level).
//!
//! A holder of `p` can compute every shallower value of chain `j` and nothing deeper; the other
//! chains have unrelated seeds; and the leaf position binds `rho_j` to `j`, so a preimage of one
//! chain cannot be presented under another index. Payment is therefore monotone in `T`.

use super::{
    ct_eq_32, keccak_f1600, payword_input, u64x4_to_bytes32, AllowanceId, Digest32, TabId,
    TabTickFrame, TabVoucherError, PAYWORD_INPUT_BYTES, TAB_TICK_WIRE_BYTES,
};

#[cfg(feature = "alloc")]
use super::{keccak256_parts, payword_iterate, wipe_bytes};
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Domain tag of a segment-tree node hash.
pub const MERKLE_NODE_TAG: [u8; 8] = *b"DTABMN01";
/// Wire magic of a serialized [`MerkleTabVoucher`].
pub const MERKLE_VOUCHER_WIRE_MAGIC: [u8; 8] = *b"DVCH0002";
/// Largest `s = log2(S)`, the chain length of a segment.
pub const MAX_LOG2_CHAIN_LEN: u8 = 12;
/// Smallest and largest `c = log2(C)`, the chain count (tree depth) of a segment.
pub const MIN_LOG2_CHAINS: u8 = 1;
pub const MAX_LOG2_CHAINS: u8 = 20;
/// Largest `s + c`: a segment pays at most `2^24` ticks.
pub const MAX_LOG2_TICKS: u8 = 24;
/// Most sibling hashes one path holds.
pub const MAX_MERKLE_PATH: usize = MAX_LOG2_CHAINS as usize;
/// Bytes of a [`MerkleTabVoucher`] before its path: `magic || tab_id || seg_id || tick || preimage || path_len`.
pub const MERKLE_VOUCHER_HEADER_BYTES: usize = 8 + 32 + 32 + 4 + 32 + 1;
/// Longest encoded [`MerkleTabVoucher`].
pub const MERKLE_VOUCHER_MAX_WIRE_BYTES: usize = MERKLE_VOUCHER_HEADER_BYTES + 32 * MAX_MERKLE_PATH;
/// Longest streamed tick: a `DTIK0001` frame followed by the path of the chain it enters.
pub const MERKLE_TICK_MAX_WIRE_BYTES: usize = TAB_TICK_WIRE_BYTES + 32 * MAX_MERKLE_PATH;
/// Domain of the per-chain seeds a [`MerklePaywordPayer`] derives from its `tab_seed`.
pub const FINE_SEED_DOMAIN: &[u8] = b"DTAB2/FINE/v1";

/// Checkpoint stride inside the payer's current chain.
#[cfg(feature = "alloc")]
const CHAIN_CHECKPOINT_STRIDE: u32 = 64;

/// Ticks a segment of `2^log2_chains` chains of length `2^log2_len` holds, or `None` for a
/// shape outside the supported range.
#[inline]
pub const fn merkle_capacity(log2_len: u8, log2_chains: u8) -> Option<u32> {
    if log2_len > MAX_LOG2_CHAIN_LEN
        || log2_chains < MIN_LOG2_CHAINS
        || log2_chains > MAX_LOG2_CHAINS
        || log2_len + log2_chains > MAX_LOG2_TICKS
    {
        return None;
    }
    Some(1u32 << (log2_len as u32 + log2_chains as u32))
}

/// `(chain j, depth i)` of cumulative tick `tick >= 1` in a segment of chains of length
/// `2^log2_len`.
#[inline]
pub const fn merkle_tick_position(log2_len: u8, tick: u32) -> (u32, u32) {
    let t = tick - 1;
    (t >> log2_len, (t & ((1u32 << log2_len) - 1)) + 1)
}

/// The contiguous `104 B` node input `"DTABMN01" || seg_id || left || right`, exactly the bytes
/// an on-chain verifier passes to `sol_keccak256`.
#[inline]
pub fn merkle_node_input(
    seg_id: &Digest32,
    left: &Digest32,
    right: &Digest32,
) -> [u8; PAYWORD_INPUT_BYTES] {
    let mut out = [0u8; PAYWORD_INPUT_BYTES];
    out[0..8].copy_from_slice(&MERKLE_NODE_TAG);
    out[8..40].copy_from_slice(seg_id);
    out[40..72].copy_from_slice(left);
    out[72..104].copy_from_slice(right);
    out
}

/// Legacy `Keccak-256` of one `104 B` input (a `PayWord` step or a segment-tree node), equal to
/// `sol_keccak256` over the same bytes.
pub fn keccak256_block104(input: &[u8; PAYWORD_INPUT_BYTES]) -> Digest32 {
    let mut st = [0u64; 25];
    let mut i = 0usize;
    while i < PAYWORD_INPUT_BYTES / 8 {
        let mut w = [0u8; 8];
        w.copy_from_slice(&input[8 * i..8 * i + 8]);
        st[i] = u64::from_le_bytes(w);
        i += 1;
    }
    st[13] = 0x01;
    st[16] = 1u64 << 63;
    keccak_f1600(&mut st);
    u64x4_to_bytes32(&[st[0], st[1], st[2], st[3]])
}

/// One segment-tree node.
#[inline]
pub fn merkle_node(seg_id: &Digest32, left: &Digest32, right: &Digest32) -> Digest32 {
    keccak256_block104(&merkle_node_input(seg_id, left, right))
}

/// The public commitment of one segment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerkleSegment {
    pub tab_id: TabId,
    /// Third field of every `PayWord` step and second field of every node of this segment.
    pub seg_id: Digest32,
    pub seg_root: Digest32,
    /// `log2` of the length of each chain.
    pub log2_len: u8,
    /// `log2` of the number of chains: the depth of the tree and the length of a path.
    pub log2_chains: u8,
    /// Ticks the segment may pay, at most `2^(log2_len + log2_chains)`.
    pub cap_ticks: u32,
}

impl MerkleSegment {
    /// `Ok` when the shape is in range and `1 <= cap_ticks <= 2^(log2_len + log2_chains)`.
    pub fn validate(&self) -> Result<(), TabVoucherError> {
        match merkle_capacity(self.log2_len, self.log2_chains) {
            Some(cap) if self.cap_ticks != 0 && self.cap_ticks <= cap => Ok(()),
            _ => Err(TabVoucherError::InvalidConfig),
        }
    }
}

/// The settlement rule of a segment: `tick` past the checkpoint `(settled_tick,
/// settled_preimage)` is valid when either
/// * `path` is empty, `settled_tick >= 1` lies in the same chain, and
///   `H^{tick - settled_tick}(preimage) == settled_preimage`; or
/// * `path` holds `log2_chains` siblings, `H^i(preimage)` is the chain root `rho_j`, and the
///   path takes `rho_j` at leaf `j` to `seg_root`.
///
/// Everything is range-checked before any hashing, and one call costs at most
/// `2^log2_len + log2_chains` invocations of `keccak` (the `104 B` single-block hash). Returns `tick - settled_tick`; the
/// caller advances its checkpoint to `(tick, preimage)`.
pub fn verify_merkle_step(
    seg: &MerkleSegment,
    settled_tick: u32,
    settled_preimage: &Digest32,
    tick: u32,
    preimage: &Digest32,
    path: &[Digest32],
    mut keccak: impl FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32,
) -> Result<u32, TabVoucherError> {
    seg.validate()?;
    if tick == 0 || tick > seg.cap_ticks {
        return Err(TabVoucherError::TickExceedsMax);
    }
    if tick <= settled_tick {
        return Err(TabVoucherError::StaleOrReplayTick);
    }
    let (chain, depth) = merkle_tick_position(seg.log2_len, tick);
    let mut input = payword_input(&seg.tab_id, &seg.seg_id, preimage);
    let mut walk = |steps: u32, keccak: &mut dyn FnMut(&[u8; PAYWORD_INPUT_BYTES]) -> Digest32| {
        let mut cur = *preimage;
        let mut s = 0u32;
        while s < steps {
            input[72..104].copy_from_slice(&cur);
            cur = keccak(&input);
            s += 1;
        }
        cur
    };
    if path.is_empty() {
        if settled_tick == 0 || merkle_tick_position(seg.log2_len, settled_tick).0 != chain {
            return Err(TabVoucherError::MerklePathRequired);
        }
        if !ct_eq_32(&walk(tick - settled_tick, &mut keccak), settled_preimage) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
    } else {
        if path.len() != usize::from(seg.log2_chains) {
            return Err(TabVoucherError::MalformedWire);
        }
        let mut node = walk(depth, &mut keccak);
        let mut index = chain;
        for sibling in path {
            node = if index & 1 == 0 {
                keccak(&merkle_node_input(&seg.seg_id, &node, sibling))
            } else {
                keccak(&merkle_node_input(&seg.seg_id, sibling, &node))
            };
            index >>= 1;
        }
        if !ct_eq_32(&node, &seg.seg_root) {
            return Err(TabVoucherError::InvalidPaywordPreimage);
        }
    }
    Ok(tick - settled_tick)
}

fn copy_path(path: &[Digest32]) -> Result<(u8, [Digest32; MAX_MERKLE_PATH]), TabVoucherError> {
    if path.len() > MAX_MERKLE_PATH {
        return Err(TabVoucherError::MalformedWire);
    }
    let mut out = [[0u8; 32]; MAX_MERKLE_PATH];
    out[..path.len()].copy_from_slice(path);
    Ok((path.len() as u8, out))
}

fn read_path(src: &[u8]) -> Result<(u8, [Digest32; MAX_MERKLE_PATH]), TabVoucherError> {
    if src.len() % 32 != 0 || src.len() / 32 > MAX_MERKLE_PATH {
        return Err(TabVoucherError::MalformedWire);
    }
    let mut out = [[0u8; 32]; MAX_MERKLE_PATH];
    for (dst, chunk) in out.iter_mut().zip(src.chunks_exact(32)) {
        dst.copy_from_slice(chunk);
    }
    Ok(((src.len() / 32) as u8, out))
}

/// `DVCH0002`: the settlement voucher of a Merkle-indexed segment.
///
/// ```text
/// "DVCH0002" || tab_id 32 || seg_id 32 || tick u32 LE || preimage 32 || path_len u8 || path (path_len x 32)
/// ```
///
/// `path_len == 0` continues the chain of the last settled tick; otherwise `path_len == log2_chains`
/// and the voucher settles from nothing. It names no payee: every settlement layer pays whoever
/// it has recorded for `seg_id`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerkleTabVoucher {
    pub tab_id: TabId,
    pub seg_id: Digest32,
    /// Cumulative tick `1..=cap_ticks`.
    pub tick: u32,
    pub preimage: Digest32,
    pub path_len: u8,
    /// Sibling hashes, leaf level first; entries past `path_len` are zero.
    pub path: [Digest32; MAX_MERKLE_PATH],
}

impl MerkleTabVoucher {
    /// A voucher for `tick` with `path` (empty to continue the settled chain).
    pub fn new(
        tab_id: TabId,
        seg_id: Digest32,
        tick: u32,
        preimage: Digest32,
        path: &[Digest32],
    ) -> Result<Self, TabVoucherError> {
        let (path_len, path) = copy_path(path)?;
        Ok(Self { tab_id, seg_id, tick, preimage, path_len, path })
    }

    /// The siblings carried.
    #[inline]
    pub fn path(&self) -> &[Digest32] {
        &self.path[..usize::from(self.path_len).min(MAX_MERKLE_PATH)]
    }

    /// Encoded length.
    #[inline]
    pub fn wire_len(&self) -> usize {
        MERKLE_VOUCHER_HEADER_BYTES + 32 * self.path().len()
    }

    /// Canonical encoding into `out`; returns the bytes written ([`Self::wire_len`]).
    pub fn write_wire_bytes(&self, out: &mut [u8; MERKLE_VOUCHER_MAX_WIRE_BYTES]) -> usize {
        out[0..8].copy_from_slice(&MERKLE_VOUCHER_WIRE_MAGIC);
        out[8..40].copy_from_slice(&self.tab_id);
        out[40..72].copy_from_slice(&self.seg_id);
        out[72..76].copy_from_slice(&self.tick.to_le_bytes());
        out[76..108].copy_from_slice(&self.preimage);
        out[108] = self.path().len() as u8;
        let mut at = MERKLE_VOUCHER_HEADER_BYTES;
        for sibling in self.path() {
            out[at..at + 32].copy_from_slice(sibling);
            at += 32;
        }
        at
    }

    /// Strict inverse of [`Self::write_wire_bytes`]: the length must be exactly the header plus
    /// `path_len` siblings.
    pub fn from_wire_bytes(bytes: &[u8]) -> Result<Self, TabVoucherError> {
        if bytes.len() < MERKLE_VOUCHER_HEADER_BYTES || bytes[0..8] != MERKLE_VOUCHER_WIRE_MAGIC {
            return Err(TabVoucherError::MalformedWire);
        }
        let (path_len, path) = read_path(&bytes[MERKLE_VOUCHER_HEADER_BYTES..])?;
        if bytes[108] != path_len {
            return Err(TabVoucherError::MalformedWire);
        }
        let mut tab_id = [0u8; 32];
        tab_id.copy_from_slice(&bytes[8..40]);
        let mut seg_id = [0u8; 32];
        seg_id.copy_from_slice(&bytes[40..72]);
        let mut preimage = [0u8; 32];
        preimage.copy_from_slice(&bytes[76..108]);
        Ok(Self {
            tab_id,
            seg_id,
            tick: u32::from_le_bytes([bytes[72], bytes[73], bytes[74], bytes[75]]),
            preimage,
            path_len,
            path,
        })
    }

    /// Check this voucher for `seg` past the checkpoint `(settled_tick, settled_preimage)` with
    /// the software hash ([`verify_merkle_step`]); a settlement layer with a native hash calls
    /// that function directly. Returns the newly settled ticks.
    pub fn verify(
        &self,
        seg: &MerkleSegment,
        settled_tick: u32,
        settled_preimage: &Digest32,
    ) -> Result<u32, TabVoucherError> {
        if !ct_eq_32(&self.tab_id, &seg.tab_id) {
            return Err(TabVoucherError::TabIdMismatch);
        }
        if !ct_eq_32(&self.seg_id, &seg.seg_id) {
            return Err(TabVoucherError::AllowanceIdMismatch);
        }
        verify_merkle_step(
            seg,
            settled_tick,
            settled_preimage,
            self.tick,
            &self.preimage,
            self.path(),
            keccak256_block104,
        )
    }
}

/// Payee-side streaming verifier of one segment. A tick in the chain of the last verified one
/// costs `delta` hashes; the first tick of another chain arrives with that chain's path and
/// costs `i + log2_chains`. No call exceeds `2^log2_len + log2_chains` hashes, so no separate
/// step cap is needed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerklePaywordVerifier {
    seg: MerkleSegment,
    allowance_id: AllowanceId,
    unit_price: u64,
    /// Tick this verifier started from (`0` unless built by [`Self::resume`]).
    base_tick: u32,
    highest_tick: u32,
    highest_preimage: Digest32,
    /// Path of the chain `highest_tick` lies in, when this verifier has seen it.
    path_len: u8,
    path: [Digest32; MAX_MERKLE_PATH],
    closed: bool,
}

impl MerklePaywordVerifier {
    /// A verifier pinned to `seg`, for frames stamped `allowance_id`, paid `unit_price` per tick.
    pub fn new(
        seg: MerkleSegment,
        allowance_id: AllowanceId,
        unit_price: u64,
    ) -> Result<Self, TabVoucherError> {
        seg.validate()?;
        if unit_price == 0 {
            return Err(TabVoucherError::InvalidConfig);
        }
        u64::from(seg.cap_ticks)
            .checked_mul(unit_price)
            .ok_or(TabVoucherError::BudgetOverflow)?;
        Ok(Self {
            seg,
            allowance_id,
            unit_price,
            base_tick: 0,
            highest_tick: 0,
            highest_preimage: seg.seg_root,
            path_len: 0,
            path: [[0u8; 32]; MAX_MERKLE_PATH],
            closed: false,
        })
    }

    /// A verifier that continues from an already settled checkpoint, as a payee does when it
    /// takes over a segment whose earlier ticks were paid to a predecessor. The checkpoint is
    /// trusted input read from the settlement layer. [`Self::accrued_payout`] counts only ticks
    /// verified past `settled_tick`.
    pub fn resume(
        seg: MerkleSegment,
        allowance_id: AllowanceId,
        unit_price: u64,
        settled_tick: u32,
        settled_preimage: Digest32,
    ) -> Result<Self, TabVoucherError> {
        let mut v = Self::new(seg, allowance_id, unit_price)?;
        if settled_tick > seg.cap_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if settled_tick != 0 {
            v.base_tick = settled_tick;
            v.highest_tick = settled_tick;
            v.highest_preimage = settled_preimage;
        }
        Ok(v)
    }

    #[inline]
    pub fn segment(&self) -> &MerkleSegment {
        &self.seg
    }

    #[inline]
    pub fn allowance_id(&self) -> AllowanceId {
        self.allowance_id
    }

    #[inline]
    pub fn unit_price(&self) -> u64 {
        self.unit_price
    }

    #[inline]
    pub fn base_tick(&self) -> u32 {
        self.base_tick
    }

    #[inline]
    pub fn highest_tick(&self) -> u32 {
        self.highest_tick
    }

    #[inline]
    pub fn highest_preimage(&self) -> Digest32 {
        self.highest_preimage
    }

    #[inline]
    pub fn is_closed(&self) -> bool {
        self.closed
    }

    /// Stop accepting ticks.
    #[inline]
    pub fn close(&mut self) {
        self.closed = true;
    }

    /// Payout owed for the ticks verified past [`Self::base_tick`].
    #[inline]
    pub fn accrued_payout(&self) -> Result<u64, TabVoucherError> {
        u64::from(self.highest_tick - self.base_tick)
            .checked_mul(self.unit_price)
            .ok_or(TabVoucherError::BudgetOverflow)
    }

    /// Verify a tick whose chain this verifier is already in. A tick of another chain is
    /// [`TabVoucherError::MerklePathRequired`]: it must come through
    /// [`Self::verify_tick_with_path`].
    pub fn verify_tick(&mut self, tick: &TabTickFrame) -> Result<u32, TabVoucherError> {
        self.verify_tick_with_path(tick, &[])
    }

    /// Verify a tick together with the path of its chain (empty for a tick in the current
    /// chain). Returns the newly paid ticks.
    pub fn verify_tick_with_path(
        &mut self,
        tick: &TabTickFrame,
        path: &[Digest32],
    ) -> Result<u32, TabVoucherError> {
        if self.closed {
            return Err(TabVoucherError::AlreadyClosed);
        }
        if !ct_eq_32(&tick.tab_id, &self.seg.tab_id) {
            return Err(TabVoucherError::TabIdMismatch);
        }
        if !ct_eq_32(&tick.allowance_id, &self.allowance_id) {
            return Err(TabVoucherError::AllowanceIdMismatch);
        }
        let delta = verify_merkle_step(
            &self.seg,
            self.highest_tick,
            &self.highest_preimage,
            tick.tick,
            &tick.preimage,
            path,
            keccak256_block104,
        )?;
        if !path.is_empty() {
            let (path_len, held) = copy_path(path)?;
            self.path_len = path_len;
            self.path = held;
        }
        self.highest_tick = tick.tick;
        self.highest_preimage = tick.preimage;
        Ok(delta)
    }

    /// Decode and verify a streamed tick: a `108 B` `DTIK0001` frame, followed by `log2_chains`
    /// siblings when it is the first of its chain.
    pub fn verify_wire_tick(&mut self, wire: &[u8]) -> Result<u32, TabVoucherError> {
        if wire.len() < TAB_TICK_WIRE_BYTES {
            return Err(TabVoucherError::MalformedWire);
        }
        let frame = TabTickFrame::from_wire_bytes(&wire[..TAB_TICK_WIRE_BYTES])?;
        let (path_len, path) = read_path(&wire[TAB_TICK_WIRE_BYTES..])?;
        self.verify_tick_with_path(&frame, &path[..usize::from(path_len)])
    }

    /// The voucher that settles the highest verified tick from nothing, if this verifier holds
    /// the path of its chain (it does once it has verified a tick with a path in that chain).
    pub fn cold_voucher(&self) -> Option<MerkleTabVoucher> {
        (self.highest_tick > self.base_tick && self.path_len == self.seg.log2_chains).then(|| {
            MerkleTabVoucher {
                tab_id: self.seg.tab_id,
                seg_id: self.seg.seg_id,
                tick: self.highest_tick,
                preimage: self.highest_preimage,
                path_len: self.path_len,
                path: self.path,
            }
        })
    }

    /// The voucher that settles the highest verified tick by continuing the chain of the
    /// settlement layer's checkpoint; valid only while that checkpoint is in the same chain.
    pub fn continuation_voucher(&self) -> MerkleTabVoucher {
        MerkleTabVoucher {
            tab_id: self.seg.tab_id,
            seg_id: self.seg.seg_id,
            tick: self.highest_tick,
            preimage: self.highest_preimage,
            path_len: 0,
            path: [[0u8; 32]; MAX_MERKLE_PATH],
        }
    }
}

/// One emitted tick of a [`MerklePaywordPayer`]: the unchanged `DTIK0001` frame, with the path
/// of its chain when it is the first tick emitted in that chain.
#[cfg(feature = "alloc")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MerkleTick {
    pub frame: TabTickFrame,
    pub path_len: u8,
    pub path: [Digest32; MAX_MERKLE_PATH],
}

#[cfg(feature = "alloc")]
impl MerkleTick {
    /// The siblings carried (empty for a tick in the chain of the previous one).
    #[inline]
    pub fn path(&self) -> &[Digest32] {
        &self.path[..usize::from(self.path_len).min(MAX_MERKLE_PATH)]
    }

    /// `frame || path` into `out`; returns the bytes written (`108`, or `108 + 32 * log2_chains`).
    pub fn write_wire_bytes(&self, out: &mut [u8; MERKLE_TICK_MAX_WIRE_BYTES]) -> usize {
        out[..TAB_TICK_WIRE_BYTES].copy_from_slice(&self.frame.to_wire_bytes());
        let mut at = TAB_TICK_WIRE_BYTES;
        for sibling in self.path() {
            out[at..at + 32].copy_from_slice(sibling);
            at += 32;
        }
        at
    }
}

/// Seed of chain `chain` of the segment a payer derives from `(tab_seed, grant_index)`.
#[cfg(feature = "alloc")]
fn fine_seed(tab_seed: &Digest32, grant_index: u32, chain: u32) -> Digest32 {
    keccak256_parts(&[
        FINE_SEED_DOMAIN,
        tab_seed,
        &grant_index.to_le_bytes(),
        &chain.to_le_bytes(),
    ])
}

/// Payer of one Merkle-indexed segment (non-`Clone`, secrets wiped on [`Drop`]).
///
/// Setup hashes the `ceil(cap_ticks / S)` chains that can ever pay (`S` steps each) and builds
/// the tree; chains past the cap are committed as one hash of their seed, since no tick of them
/// can be accepted. Emission keeps stride-64 checkpoints of the current chain, so a tick costs
/// fewer than 64 hashes after the first of its chain.
#[cfg(feature = "alloc")]
pub struct MerklePaywordPayer {
    tab_id: TabId,
    allowance_id: AllowanceId,
    seg_id: Digest32,
    log2_len: u8,
    log2_chains: u8,
    cap_ticks: u32,
    tab_seed: Digest32,
    grant_index: u32,
    /// Heap-ordered tree: `nodes[1]` is the root and `nodes[C + j]` is `rho_j`.
    nodes: Vec<Digest32>,
    next_tick: u32,
    /// Chain the checkpoints below belong to, and the chain of the last emitted tick.
    checkpoint_chain: Option<u32>,
    last_emitted_chain: Option<u32>,
    checkpoints: Vec<Digest32>,
}

#[cfg(feature = "alloc")]
impl Drop for MerklePaywordPayer {
    fn drop(&mut self) {
        wipe_bytes(&mut self.tab_seed);
        for cp in &mut self.checkpoints {
            wipe_bytes(cp);
        }
    }
}

#[cfg(feature = "alloc")]
impl core::fmt::Debug for MerklePaywordPayer {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("MerklePaywordPayer")
            .field("tab_id", &self.tab_id)
            .field("seg_id", &self.seg_id)
            .field("log2_len", &self.log2_len)
            .field("log2_chains", &self.log2_chains)
            .field("cap_ticks", &self.cap_ticks)
            .field("next_tick", &self.next_tick)
            .field("tab_seed", &"[REDACTED]")
            .finish()
    }
}

#[cfg(feature = "alloc")]
impl MerklePaywordPayer {
    /// Build the segment `(tab_seed, grant_index)` commits to; returns the payer and `seg_root`.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        tab_id: TabId,
        allowance_id: AllowanceId,
        seg_id: Digest32,
        log2_len: u8,
        log2_chains: u8,
        cap_ticks: u32,
        mut tab_seed: Digest32,
        grant_index: u32,
    ) -> Result<(Self, Digest32), TabVoucherError> {
        match merkle_capacity(log2_len, log2_chains) {
            Some(c) if cap_ticks != 0 && cap_ticks <= c => {}
            _ => {
                wipe_bytes(&mut tab_seed);
                return Err(TabVoucherError::InvalidConfig);
            }
        }
        let len = 1u32 << log2_len;
        let chains = 1u32 << log2_chains;
        let live_chains = cap_ticks.div_ceil(len);
        let mut nodes = alloc::vec![[0u8; 32]; 2 * chains as usize];
        let mut chain = 0u32;
        while chain < chains {
            let mut seed = fine_seed(&tab_seed, grant_index, chain);
            let steps = if chain < live_chains { len } else { 1 };
            nodes[(chains + chain) as usize] = payword_iterate(&tab_id, &seg_id, seed, steps);
            wipe_bytes(&mut seed);
            chain += 1;
        }
        let mut k = chains as usize - 1;
        while k >= 1 {
            nodes[k] = merkle_node(&seg_id, &nodes[2 * k], &nodes[2 * k + 1]);
            k -= 1;
        }
        let seg_root = nodes[1];
        Ok((
            Self {
                tab_id,
                allowance_id,
                seg_id,
                log2_len,
                log2_chains,
                cap_ticks,
                tab_seed,
                grant_index,
                nodes,
                next_tick: 1,
                checkpoint_chain: None,
                last_emitted_chain: None,
                checkpoints: Vec::new(),
            },
            seg_root,
        ))
    }

    /// The public commitment of this segment.
    pub fn segment(&self) -> MerkleSegment {
        MerkleSegment {
            tab_id: self.tab_id,
            seg_id: self.seg_id,
            seg_root: self.nodes[1],
            log2_len: self.log2_len,
            log2_chains: self.log2_chains,
            cap_ticks: self.cap_ticks,
        }
    }

    #[inline]
    pub fn seg_root(&self) -> Digest32 {
        self.nodes[1]
    }

    /// Set the `allowance_id` stamped on emitted frames (the chain is bound through `seg_id`).
    #[inline]
    pub fn rebind_allowance(&mut self, allowance_id: AllowanceId) {
        self.allowance_id = allowance_id;
    }

    #[inline]
    pub fn ticks_emitted(&self) -> u32 {
        self.next_tick - 1
    }

    #[inline]
    pub fn remaining_ticks(&self) -> u32 {
        self.cap_ticks - self.ticks_emitted()
    }

    /// The path of chain `chain` (`log2_chains` siblings, leaf level first).
    pub fn chain_path(&self, chain: u32) -> Result<(u8, [Digest32; MAX_MERKLE_PATH]), TabVoucherError> {
        let chains = 1u32 << self.log2_chains;
        if chain >= chains {
            return Err(TabVoucherError::TickExceedsMax);
        }
        let mut out = [[0u8; 32]; MAX_MERKLE_PATH];
        let mut index = (chains + chain) as usize;
        let mut level = 0usize;
        while index > 1 {
            out[level] = self.nodes[index ^ 1];
            index >>= 1;
            level += 1;
        }
        Ok((self.log2_chains, out))
    }

    /// Emit the next sequential tick.
    #[inline]
    pub fn next_tick(&mut self) -> Result<MerkleTick, TabVoucherError> {
        self.advance_by(1)
    }

    /// Pay `delta_ticks >= 1` ticks at once: emit the single tick `delta_ticks` past the last
    /// one emitted. Any step up to the cap is one frame; the payee's cost is bounded by the
    /// segment shape, not by the step.
    pub fn advance_by(&mut self, delta_ticks: u32) -> Result<MerkleTick, TabVoucherError> {
        if delta_ticks == 0 {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let tick = self
            .ticks_emitted()
            .checked_add(delta_ticks)
            .ok_or(TabVoucherError::TickExceedsMax)?;
        self.issue_tick(tick)
    }

    /// Emit explicit cumulative tick `tick` (`next_tick <= tick <= cap_ticks`). The tick
    /// carries its chain's path when it is the first emitted in that chain.
    pub fn issue_tick(&mut self, tick: u32) -> Result<MerkleTick, TabVoucherError> {
        if tick == 0 || tick > self.cap_ticks {
            return Err(TabVoucherError::TickExceedsMax);
        }
        if tick < self.next_tick {
            return Err(TabVoucherError::StaleOrReplayTick);
        }
        let r = 1u32 << self.log2_len;
        let (chain, depth) = merkle_tick_position(self.log2_len, tick);
        let from_seed = r - depth;
        let checkpoint = from_seed / CHAIN_CHECKPOINT_STRIDE;
        if self.checkpoint_chain != Some(chain) {
            for cp in &mut self.checkpoints {
                wipe_bytes(cp);
            }
            self.checkpoints.clear();
            let mut cur = fine_seed(&self.tab_seed, self.grant_index, chain);
            self.checkpoints.push(cur);
            // Later ticks in this chain are closer to the seed.
            for _ in 0..checkpoint {
                cur = payword_iterate(&self.tab_id, &self.seg_id, cur, CHAIN_CHECKPOINT_STRIDE);
                self.checkpoints.push(cur);
            }
            wipe_bytes(&mut cur);
            self.checkpoint_chain = Some(chain);
        }
        let preimage = payword_iterate(
            &self.tab_id,
            &self.seg_id,
            self.checkpoints[checkpoint as usize],
            from_seed % CHAIN_CHECKPOINT_STRIDE,
        );
        let (path_len, path) = if self.last_emitted_chain == Some(chain) {
            (0, [[0u8; 32]; MAX_MERKLE_PATH])
        } else {
            self.chain_path(chain)?
        };
        self.last_emitted_chain = Some(chain);
        self.next_tick = tick + 1;
        Ok(MerkleTick {
            frame: TabTickFrame {
                tab_id: self.tab_id,
                allowance_id: self.allowance_id,
                tick,
                preimage,
            },
            path_len,
            path,
        })
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::{keccak256_single_block, payword_step};

    const TAB: TabId = [0x11; 32];
    const ALLOWANCE: AllowanceId = [0x22; 32];
    const SEG: Digest32 = [0x33; 32];

    fn payer(cap_ticks: u32) -> (MerklePaywordPayer, MerkleSegment) {
        let (p, root) =
            MerklePaywordPayer::new(TAB, ALLOWANCE, SEG, 6, 6, cap_ticks, [0x44; 32], 7).unwrap();
        let seg = p.segment();
        assert_eq!(seg.seg_root, root);
        (p, seg)
    }

    #[test]
    fn the_104_byte_hash_is_the_crate_keccak_and_the_payword_step() {
        let input = payword_input(&TAB, &SEG, &[0x55; 32]);
        assert_eq!(keccak256_block104(&input), keccak256_single_block(&input).unwrap());
        assert_eq!(keccak256_block104(&input), payword_step(&TAB, &SEG, &[0x55; 32]));
        let node = merkle_node_input(&SEG, &[1; 32], &[2; 32]);
        assert_eq!(merkle_node(&SEG, &[1; 32], &[2; 32]), keccak256_single_block(&node).unwrap());
        // A node is not a chain step over the same three fields, nor symmetric in its children.
        assert_ne!(merkle_node(&SEG, &[1; 32], &[2; 32]), payword_step(&SEG, &[1; 32], &[2; 32]));
        assert_ne!(merkle_node(&SEG, &[1; 32], &[2; 32]), merkle_node(&SEG, &[2; 32], &[1; 32]));
    }

    #[test]
    fn tick_positions_cover_the_segment() {
        assert_eq!(merkle_capacity(6, 0), None);
        assert_eq!(merkle_capacity(13, 6), None);
        assert_eq!(merkle_capacity(6, 21), None);
        assert_eq!(merkle_capacity(12, 13), None);
        assert_eq!(merkle_capacity(6, 6), Some(4096));
        assert_eq!(merkle_capacity(6, 14), Some(1 << 20));
        assert_eq!(merkle_capacity(12, 12), Some(1 << 24));
        assert_eq!(merkle_capacity(0, 20), Some(1 << 20));
        assert_eq!(merkle_tick_position(6, 1), (0, 1));
        assert_eq!(merkle_tick_position(6, 64), (0, 64));
        assert_eq!(merkle_tick_position(6, 65), (1, 1));
        assert_eq!(merkle_tick_position(6, 4096), (63, 64));
    }

    #[test]
    fn jumping_into_a_chain_keeps_only_reachable_checkpoints() {
        for tick in [1, 65, 4032, 4096] {
            let (mut p, _) = MerklePaywordPayer::new(TAB, ALLOWANCE, SEG, 12, 1, 8192, [0x44; 32], 7).unwrap();
            let mut v = MerklePaywordVerifier::new(p.segment(), ALLOWANCE, 3).unwrap();
            let first = p.issue_tick(tick).unwrap();
            assert_eq!(p.checkpoints.len(), 1 + ((4096 - tick) / CHAIN_CHECKPOINT_STRIDE) as usize);
            assert_eq!(v.verify_tick_with_path(&first.frame, first.path()).unwrap(), tick);
            let next = p.next_tick().unwrap();
            assert_eq!(v.verify_tick_with_path(&next.frame, next.path()).unwrap(), 1);
        }
    }

    #[test]
    fn streaming_ticks_roll_over_chains_and_any_tick_settles_cold() {
        let (mut p, seg) = payer(4096);
        let mut v = MerklePaywordVerifier::new(seg, ALLOWANCE, 3).unwrap();
        assert!(v.cold_voucher().is_none());

        // The first tick enters chain 0 and brings its path; the next ones are bare frames.
        let first = p.next_tick().unwrap();
        assert_eq!(usize::from(first.path_len), 6);
        assert_eq!(v.verify_tick(&first.frame), Err(TabVoucherError::MerklePathRequired));
        assert_eq!(v.verify_tick_with_path(&first.frame, first.path()).unwrap(), 1);
        let second = p.advance_by(40).unwrap();
        assert_eq!(second.path_len, 0);
        assert_eq!(v.verify_tick(&second.frame).unwrap(), 40);
        assert_eq!(v.verify_tick(&second.frame), Err(TabVoucherError::StaleOrReplayTick));

        // A jump across many chains is one frame plus one path.
        let far = p.issue_tick(64 * 17 + 5).unwrap();
        assert_eq!(usize::from(far.path_len), 6);
        assert_eq!(v.verify_tick(&far.frame), Err(TabVoucherError::MerklePathRequired));
        let mut wire = [0u8; MERKLE_TICK_MAX_WIRE_BYTES];
        let n = far.write_wire_bytes(&mut wire);
        assert_eq!(n, TAB_TICK_WIRE_BYTES + 6 * 32);
        assert_eq!(v.verify_wire_tick(&wire[..n]).unwrap(), 64 * 17 + 5 - 41);
        assert_eq!(v.accrued_payout().unwrap(), u64::from(far.frame.tick) * 3);

        // The cold voucher settles that tick from a zero checkpoint in one call.
        let cold = v.cold_voucher().unwrap();
        let mut bytes = [0u8; MERKLE_VOUCHER_MAX_WIRE_BYTES];
        let len = cold.write_wire_bytes(&mut bytes);
        assert_eq!(len, MERKLE_VOUCHER_HEADER_BYTES + 6 * 32);
        let decoded = MerkleTabVoucher::from_wire_bytes(&bytes[..len]).unwrap();
        assert_eq!(decoded, cold);
        assert_eq!(MerkleTabVoucher::from_wire_bytes(&bytes[..len - 1]), Err(TabVoucherError::MalformedWire));
        assert_eq!(decoded.verify(&seg, 0, &seg.seg_root).unwrap(), far.frame.tick);
        // It also settles past any earlier checkpoint, whatever chain that was in.
        assert_eq!(decoded.verify(&seg, 41, &second.frame.preimage).unwrap(), far.frame.tick - 41);

        // A continuation settles only from a checkpoint in the same chain.
        let next = p.advance_by(9).unwrap();
        v.verify_tick(&next.frame).unwrap();
        let cont = v.continuation_voucher();
        assert_eq!(cont.verify(&seg, far.frame.tick, &far.frame.preimage).unwrap(), 9);
        assert_eq!(
            cont.verify(&seg, 41, &second.frame.preimage),
            Err(TabVoucherError::MerklePathRequired)
        );
        assert_eq!(cont.verify(&seg, 0, &seg.seg_root), Err(TabVoucherError::MerklePathRequired));
    }

    #[test]
    fn a_preimage_is_bound_to_its_chain_and_depth() {
        let (mut p, seg) = payer(4096);
        let t = p.issue_tick(64 * 3 + 10).unwrap();
        let ok = MerkleTabVoucher::new(TAB, SEG, t.frame.tick, t.frame.preimage, t.path()).unwrap();
        ok.verify(&seg, 0, &seg.seg_root).unwrap();

        // The same preimage cannot claim a deeper tick of its chain, or the same depth elsewhere.
        for tick in [t.frame.tick + 1, t.frame.tick - 1, t.frame.tick + 64, t.frame.tick - 64] {
            let forged = MerkleTabVoucher { tick, ..ok };
            assert_eq!(
                forged.verify(&seg, 0, &seg.seg_root),
                Err(TabVoucherError::InvalidPaywordPreimage)
            );
        }
        // A path of another chain, a short path and a tampered sibling are all refused.
        let (_, other) = p.chain_path(4).unwrap();
        let wrong_path = MerkleTabVoucher { path: other, ..ok };
        assert_eq!(wrong_path.verify(&seg, 0, &seg.seg_root), Err(TabVoucherError::InvalidPaywordPreimage));
        let short = MerkleTabVoucher { path_len: 5, ..ok };
        assert_eq!(short.verify(&seg, 0, &seg.seg_root), Err(TabVoucherError::MalformedWire));
        let mut bent = ok;
        bent.path[2][0] ^= 1;
        assert_eq!(bent.verify(&seg, 0, &seg.seg_root), Err(TabVoucherError::InvalidPaywordPreimage));
        // Another segment id changes every hash.
        let elsewhere = MerkleSegment { seg_id: [0x34; 32], ..seg };
        let relabelled = MerkleTabVoucher { seg_id: elsewhere.seg_id, ..ok };
        assert_eq!(
            relabelled.verify(&elsewhere, 0, &elsewhere.seg_root),
            Err(TabVoucherError::InvalidPaywordPreimage)
        );
        assert_eq!(ok.verify(&elsewhere, 0, &seg.seg_root), Err(TabVoucherError::AllowanceIdMismatch));
    }

    #[test]
    fn the_cap_bounds_the_segment_and_a_resumed_verifier_continues_it() {
        // 200 ticks: chains 0..=3 are live, the rest are committed but unpayable.
        let (mut p, seg) = payer(200);
        assert_eq!(p.issue_tick(201).err(), Some(TabVoucherError::TickExceedsMax));
        assert_eq!(p.advance_by(0).err(), Some(TabVoucherError::StaleOrReplayTick));
        let settled = p.issue_tick(130).unwrap();
        let mut successor =
            MerklePaywordVerifier::resume(seg, ALLOWANCE, 5, settled.frame.tick, settled.frame.preimage)
                .unwrap();
        assert_eq!(successor.base_tick(), 130);
        assert_eq!(successor.verify_tick(&settled.frame), Err(TabVoucherError::StaleOrReplayTick));
        let more = p.advance_by(20).unwrap();
        assert_eq!(more.path_len, 0);
        assert_eq!(successor.verify_tick(&more.frame).unwrap(), 20);
        assert_eq!(successor.accrued_payout().unwrap(), 100);
        assert!(successor.cold_voucher().is_none(), "no path seen yet");
        let last = p.issue_tick(200).unwrap();
        assert_eq!(usize::from(last.path_len), 6);
        successor.verify_tick_with_path(&last.frame, last.path()).unwrap();
        successor.cold_voucher().unwrap().verify(&seg, 0, &seg.seg_root).unwrap();
        assert_eq!(p.remaining_ticks(), 0);
        assert_eq!(p.next_tick().err(), Some(TabVoucherError::TickExceedsMax));

        // A voucher past the cap is refused before hashing even with a well-formed path.
        let over = MerkleTabVoucher { tick: 201, ..successor.cold_voucher().unwrap() };
        assert_eq!(over.verify(&seg, 0, &seg.seg_root), Err(TabVoucherError::TickExceedsMax));
        assert_eq!(
            MerklePaywordVerifier::new(MerkleSegment { cap_ticks: 4097, ..seg }, ALLOWANCE, 1).err(),
            Some(TabVoucherError::InvalidConfig)
        );
    }
}
