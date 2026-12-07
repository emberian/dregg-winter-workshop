// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGCONV01`: Sticky-cohort conveyor scheduler, fixed cell classes, middle-relay Fisher-Yates
//! batch shuffling, active-tamper cover-frame injection (`0` drop-timing oracle), and live 3-relay
//! loopback TCP conveyor transport.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{Shutdown, SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{mpsc, Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use rand::rngs::OsRng;
use rand::seq::SliceRandom;
use rand::RngCore;
use zeroize::Zeroize;

use crate::hornet::{
    build_surb_envelope_from_bwd_hops, seal_bwd_first_slot_mac, BackwardPacket, ClientCircuit,
    ForwardPacket, HornetError, RelayNode, SurbEnvelope, TickDedupSet, BWD_AHDR_LEN, BWD_MAC_LEN,
    BWD_SLOT_LEN, BWD_WIRE_HDR_LEN, FS_SEALED_LEN, FWD_WIRE_HDR_LEN, HOPS, SURB_E2E_TAG_LEN,
};

/// Protocol identifier for the sticky-cohort conveyor scheduler.
pub const CONVEYOR_PROTOCOL_TAG: &[u8] = b"DRGCONV01";
/// Maximum permitted per-epoch cohort churn `c <= 0.05` (retains >5.5 bits across K=50 turns at B=128).
pub const MAX_STICKY_CHURN: f64 = 0.05;
/// Cell framing header size: `1 B kind (0=cover, 1=data) || 4 B payload_len LE`.
pub const CELL_HEADER_LEN: usize = 5;

/// Fixed conveyor cell payload classes.
///
/// Every cohort locks one cell size to eliminate packet-size fingerprinting:
/// - [`CellClass::Small4KiB`] (`4,096 B`): coded droplets, `dragon_dead_drop` DPF queries & `4 KiB` responses.
/// - [`CellClass::Stream40KiB`] (`40,960 B`): 58-bit `StreamReinsPIRe` `K=5120` queries (`37,120 B`)
///   + framing + `380 B` `SURB-AHDR` envelope in **1 single cell** with headroom!
/// - [`CellClass::Large64KiB`] (`65,536 B`): `StreamReinsPIRe` session `ksk` / multi-block payloads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CellClass {
    /// `4 KiB` (`4,096 B`) payload class for droplets and `4 KiB` PIR traffic.
    Small4KiB,
    /// `40 KiB` (`40,960 B`) payload class fitting 58-bit `K=5120` `StreamReinsPIRe` + `SURB-AHDR` in 1 cell.
    Stream40KiB,
    /// `64 KiB` (`65,536 B`) payload class for multi-block `StreamReinsPIRe` session keys/responses.
    Large64KiB,
}

impl CellClass {
    /// Exact payload byte length of one cell in this class.
    pub const fn payload_bytes(self) -> usize {
        match self {
            Self::Small4KiB => 4_096,
            Self::Stream40KiB => 40_960,
            Self::Large64KiB => 65_536,
        }
    }

    /// Maximum application message bytes inside one framed cell (`payload_bytes - 5`).
    pub const fn max_message_bytes(self) -> usize {
        self.payload_bytes() - CELL_HEADER_LEN
    }

    /// Wire byte length of one forward HORNET frame carrying a cell of this class.
    pub const fn forward_wire_bytes(self) -> usize {
        FWD_WIRE_HDR_LEN + self.payload_bytes()
    }

    /// Wire byte length of one backward `SURB-AHDR` frame carrying a cell of this class.
    pub const fn backward_wire_bytes(self) -> usize {
        BWD_WIRE_HDR_LEN + self.payload_bytes()
    }

    /// Plaintext byte length sealed inside a fixed-size `SURB-AHDR` E2E reply cell so that
    /// adding [`SURB_E2E_TAG_LEN`] (`16 B`) yields an exact `self.payload_bytes()` wire payload.
    pub const fn reply_plaintext_bytes(self) -> usize {
        self.payload_bytes() - SURB_E2E_TAG_LEN
    }

    /// Maximum application reply message bytes inside one fixed-size `SURB-AHDR` reply cell
    /// (`payload_bytes - SURB_E2E_TAG_LEN - CELL_HEADER_LEN`).
    pub const fn max_reply_message_bytes(self) -> usize {
        self.reply_plaintext_bytes() - CELL_HEADER_LEN
    }
}

/// Standard GPU-aligned cohort batch sizes `B ∈ {32, 64, 128}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CohortSize {
    B32 = 32,
    B64 = 64,
    B128 = 128,
}

impl CohortSize {
    pub const fn as_usize(self) -> usize {
        self as usize
    }

    pub fn anonymity_bits(self) -> f64 {
        (self.as_usize() as f64).log2()
    }
}

/// Errors produced by `DRGCONV01` cell framing, sticky-cohort governance, or TCP transport.
#[derive(Clone, Debug, PartialEq)]
pub enum ConveyorError {
    MessageTooLarge { have: usize, max: usize },
    BadCellLength { have: usize, want: usize },
    BadCellFormat(&'static str),
    InvalidChurnCap(f64),
    CohortSizeMismatch { have: usize, want: usize },
    ChurnExceeded { churn: f64, max_churn: f64 },
    NonMonotonicEpoch { next: u64, current: u64 },
    CoverPoolExhausted,
    EpochClosed { tick: u64, t_end: u32 },
    StaleTick { tick: u64, current_tick: u64 },
    /// The packet claims a tick more than [`MAX_TICK_LEAD`] ahead of the relay-local tick clock.
    FutureTick { tick: u64, now: u64 },
    TickMismatch { packet_tick: u64, batch_tick: u64 },
    BatchTooLarge { have: usize, max: usize },
    Hornet(HornetError),
    Io(String),
}

impl From<HornetError> for ConveyorError {
    fn from(e: HornetError) -> Self {
        Self::Hornet(e)
    }
}

impl From<io::Error> for ConveyorError {
    fn from(e: io::Error) -> Self {
        Self::Io(e.to_string())
    }
}

impl fmt::Display for ConveyorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for ConveyorError {}

/// Frame an application message into an exact `class.payload_bytes()` cell padded with OS CSPRNG bytes.
pub fn pack_data_cell(class: CellClass, msg: &[u8]) -> Result<Vec<u8>, ConveyorError> {
    if msg.len() > class.max_message_bytes() {
        return Err(ConveyorError::MessageTooLarge {
            have: msg.len(),
            max: class.max_message_bytes(),
        });
    }
    let mut cell = vec![0u8; class.payload_bytes()];
    cell[0] = 1; // data frame
    cell[1..5].copy_from_slice(&(msg.len() as u32).to_le_bytes());
    cell[5..5 + msg.len()].copy_from_slice(msg);
    if 5 + msg.len() < cell.len() {
        OsRng.fill_bytes(&mut cell[5 + msg.len()..]);
    }
    Ok(cell)
}

/// Generate a uniform cover cell of exact `class.payload_bytes()` length (`kind = 0`).
pub fn pack_cover_cell(class: CellClass) -> Vec<u8> {
    let mut cell = vec![0u8; class.payload_bytes()];
    OsRng.fill_bytes(&mut cell);
    cell[0] = 0; // cover frame
    cell
}

/// Unpack a fixed-size cell: returns `Ok(Some(msg))` for a data cell, `Ok(None)` for a cover cell.
pub fn unpack_cell(class: CellClass, cell: &[u8]) -> Result<Option<Vec<u8>>, ConveyorError> {
    if cell.len() != class.payload_bytes() {
        return Err(ConveyorError::BadCellLength {
            have: cell.len(),
            want: class.payload_bytes(),
        });
    }
    match cell[0] {
        0 => Ok(None),
        1 => {
            let len = u32::from_le_bytes([cell[1], cell[2], cell[3], cell[4]]) as usize;
            if len > class.max_message_bytes() {
                return Err(ConveyorError::BadCellFormat("cell payload length exceeds class max"));
            }
            Ok(Some(cell[5..5 + len].to_vec()))
        }
        _ => Err(ConveyorError::BadCellFormat("unknown cell kind tag")),
    }
}

/// Frame an application reply message into an exact `class.reply_plaintext_bytes()` cell padded
/// with OS CSPRNG bytes so sealing via [`SurbEnvelope::try_seal_reply`] emits an exact
/// `class.payload_bytes()` ciphertext (`class.backward_wire_bytes()` on the wire).
pub fn pack_reply_data_cell(class: CellClass, msg: &[u8]) -> Result<Vec<u8>, ConveyorError> {
    if msg.len() > class.max_reply_message_bytes() {
        return Err(ConveyorError::MessageTooLarge {
            have: msg.len(),
            max: class.max_reply_message_bytes(),
        });
    }
    let mut cell = vec![0u8; class.reply_plaintext_bytes()];
    cell[0] = 1; // data reply cell
    cell[1..5].copy_from_slice(&(msg.len() as u32).to_le_bytes());
    cell[5..5 + msg.len()].copy_from_slice(msg);
    if 5 + msg.len() < cell.len() {
        OsRng.fill_bytes(&mut cell[5 + msg.len()..]);
    }
    Ok(cell)
}

/// Generate a uniform cover reply cell plaintext of exact `class.reply_plaintext_bytes()` length
/// (`kind = 0`) so sealing via [`SurbEnvelope::try_seal_reply`] emits an exact
/// `class.payload_bytes()` ciphertext (`class.backward_wire_bytes()` on the wire).
pub fn pack_reply_cover_cell(class: CellClass) -> Vec<u8> {
    let mut cell = vec![0u8; class.reply_plaintext_bytes()];
    OsRng.fill_bytes(&mut cell);
    cell[0] = 0; // cover reply cell
    cell
}

/// Unpack a fixed-size `SURB-AHDR` reply plaintext cell: returns `Ok(Some(msg))` for a data reply
/// cell and `Ok(None)` for a cover reply cell.
pub fn unpack_reply_cell(class: CellClass, cell: &[u8]) -> Result<Option<Vec<u8>>, ConveyorError> {
    if cell.len() != class.reply_plaintext_bytes() {
        return Err(ConveyorError::BadCellLength {
            have: cell.len(),
            want: class.reply_plaintext_bytes(),
        });
    }
    match cell[0] {
        0 => Ok(None),
        1 => {
            let len = u32::from_le_bytes([cell[1], cell[2], cell[3], cell[4]]) as usize;
            if len > class.max_reply_message_bytes() {
                return Err(ConveyorError::BadCellFormat(
                    "reply cell payload length exceeds class max",
                ));
            }
            Ok(Some(cell[5..5 + len].to_vec()))
        }
        _ => Err(ConveyorError::BadCellFormat("unknown reply cell kind tag")),
    }
}

/// Pack `msg` into a fixed-size reply cell for `class` and seal it under `surb` so the resulting
/// [`BackwardPacket`] always has `payload.len() == class.payload_bytes()` and
/// `to_wire().len() == class.backward_wire_bytes()`.
/// Consumes `surb`: one SURB seals at most one reply.
pub fn seal_reply_cell(
    surb: SurbEnvelope,
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
    msg: &[u8],
) -> Result<BackwardPacket, ConveyorError> {
    let cell = pack_reply_data_cell(class, msg)?;
    surb.try_seal_reply(tick_id, cohort_id, &cell)
        .map_err(ConveyorError::from)
}

// ============================================================================
// Sticky-Cohort Membership Guard (c <= 0.05 Churn Cap) & Epoch-Locked Pacing
// ============================================================================

/// Enforces `DRGCONV01` Sticky-Cohort membership across epochs (`c <= 0.05` churn cap) so
/// cross-epoch intersection attacks cannot collapse cohort anonymity in 2–3 linked turns.
#[derive(Clone, Debug)]
pub struct StickyCohortGuard {
    cohort_id: u32,
    batch_size: usize,
    max_churn: f64,
    epoch: u64,
    members: BTreeSet<[u8; 32]>,
}

impl StickyCohortGuard {
    pub fn new(
        cohort_id: u32,
        size: CohortSize,
        max_churn: f64,
        epoch: u64,
        initial_members: BTreeSet<[u8; 32]>,
    ) -> Result<Self, ConveyorError> {
        if !(0.0..=MAX_STICKY_CHURN).contains(&max_churn) {
            return Err(ConveyorError::InvalidChurnCap(max_churn));
        }
        let batch_size = size.as_usize();
        if initial_members.len() != batch_size {
            return Err(ConveyorError::CohortSizeMismatch {
                have: initial_members.len(),
                want: batch_size,
            });
        }
        Ok(Self {
            cohort_id,
            batch_size,
            max_churn,
            epoch,
            members: initial_members,
        })
    }

    pub fn cohort_id(&self) -> u32 {
        self.cohort_id
    }

    pub fn batch_size(&self) -> usize {
        self.batch_size
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn max_churn(&self) -> f64 {
        self.max_churn
    }

    /// Validate and commit an epoch membership transition. Rejects if departed fraction exceeds
    /// `max_churn` (which is strictly capped at `<= 0.05`).
    pub fn advance_epoch(
        &mut self,
        next_epoch: u64,
        next_members: BTreeSet<[u8; 32]>,
    ) -> Result<f64, ConveyorError> {
        if next_epoch <= self.epoch {
            return Err(ConveyorError::NonMonotonicEpoch {
                next: next_epoch,
                current: self.epoch,
            });
        }
        if next_members.len() != self.batch_size {
            return Err(ConveyorError::CohortSizeMismatch {
                have: next_members.len(),
                want: self.batch_size,
            });
        }
        let retained = self.members.intersection(&next_members).count();
        let departed = self.batch_size - retained;
        let churn = departed as f64 / self.batch_size as f64;
        if churn > self.max_churn + 1e-12 {
            return Err(ConveyorError::ChurnExceeded {
                churn,
                max_churn: self.max_churn,
            });
        }
        self.epoch = next_epoch;
        self.members = next_members;
        Ok(churn)
    }

    /// Analytical expected intersection size `E[|I_K|] = 1 + (B - 1) * (1 - c)^(K - 1)` after `k`
    /// linked epochs under per-epoch churn `c`.
    pub fn expected_intersection_size(&self, k_epochs: u32, churn_c: f64) -> f64 {
        if k_epochs <= 1 {
            return self.batch_size as f64;
        }
        1.0 + ((self.batch_size - 1) as f64) * (1.0 - churn_c).powi((k_epochs - 1) as i32)
    }

    /// Remaining anonymity entropy `log2(E[|I_K|])` in bits after `k` linked epochs.
    pub fn remaining_entropy_bits(&self, k_epochs: u32, churn_c: f64) -> f64 {
        self.expected_intersection_size(k_epochs, churn_c).log2()
    }
}

/// Conveyor Law #1 (Epoch-Locked Padding): emits exactly 1 fixed-size cell on every tick in
/// `[t_start, t_end)`, substituting indistinguishable cover cells when the client is idle so
/// prompt length and early termination leak `0` bits within an epoch.
pub struct EpochLockedPacer {
    circuit: ClientCircuit,
    class: CellClass,
    next_tick: u64,
    real_sent: u64,
    cover_sent: u64,
}

impl EpochLockedPacer {
    pub fn new(circuit: ClientCircuit, class: CellClass) -> Self {
        let next_tick = circuit.t_start as u64;
        Self {
            circuit,
            class,
            next_tick,
            real_sent: 0,
            cover_sent: 0,
        }
    }

    pub fn next_tick(&self) -> u64 {
        self.next_tick
    }

    pub fn counts(&self) -> (u64, u64) {
        (self.real_sent, self.cover_sent)
    }

    /// Emit the frame for `next_tick`: packs `msg` if `Some`, otherwise emits a uniform cover cell.
    pub fn emit_tick(&mut self, msg: Option<&[u8]>) -> Result<ForwardPacket, ConveyorError> {
        if self.next_tick >= self.circuit.t_end as u64 {
            return Err(ConveyorError::EpochClosed {
                tick: self.next_tick,
                t_end: self.circuit.t_end,
            });
        }
        let cell = match msg {
            Some(m) => {
                self.real_sent += 1;
                pack_data_cell(self.class, m)?
            }
            None => {
                self.cover_sent += 1;
                pack_cover_cell(self.class)
            }
        };
        let pkt = self.circuit.build_forward(self.next_tick, &cell);
        self.next_tick += 1;
        Ok(pkt)
    }

    /// Emit cover cells for all remaining ticks until `t_end` (closing early-abort leaks).
    pub fn drain_epoch_with_cover(&mut self) -> Vec<ForwardPacket> {
        let mut out = Vec::new();
        while let Ok(pkt) = self.emit_tick(None) {
            out.push(pkt);
        }
        out
    }
}

// ============================================================================
// Middle-Relay R_2 Cover Pool & Fisher-Yates Batch Shuffler (0 Drop Oracle!)
// ============================================================================

/// Pre-established exit-relay cover tokens held by honest middle relay `R_2`.
/// Whenever `R_1` tampers with a packet (causing `R_2`'s Poly1305 check to reject) or a cohort
/// slot is idle, `R_2` injects a cover frame built from a distinct token in this pool so `R_3`
/// unwraps all `B` frames cleanly and delivers an exact `B`-frame batch to `W` (`0` drop oracle!).
#[derive(Clone)]
pub struct CoverCircuitPool {
    cohort_id: u32,
    class: CellClass,
    tokens: Vec<([u8; 32], [u8; FS_SEALED_LEN])>,
}

impl Drop for CoverCircuitPool {
    fn drop(&mut self) {
        for (k, _) in &mut self.tokens {
            k.zeroize();
        }
    }
}

impl CoverCircuitPool {
    /// Pre-issue `batch_size` distinct cover `FSHeader` tokens from exit relay `r3`.
    pub fn provision(
        r3: &RelayNode,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        let mut tokens = Vec::with_capacity(batch_size);
        for _ in 0..batch_size {
            tokens.push(r3.issue_cover_fs_fwd(cohort_id, t_start, t_end, worker_id)?);
        }
        Ok(Self {
            cohort_id,
            class,
            tokens,
        })
    }

    pub fn len(&self) -> usize {
        self.tokens.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// Build a valid `R_3`-routed cover frame using token slot `idx` (distinct per cover frame in a tick).
    pub fn build_cover_frame(&self, tick_id: u64, idx: usize) -> Result<ForwardPacket, ConveyorError> {
        let (k_cov, fs_cov) = self.tokens.get(idx).ok_or(ConveyorError::CoverPoolExhausted)?;
        let cell = pack_cover_cell(self.class);
        ForwardPacket::try_build_exit_cover(tick_id, self.cohort_id, k_cov, fs_cov, &cell)
            .map_err(ConveyorError::from)
    }
}

/// Pre-established 3-hop return cover routes (`R_3 -> R_2 -> R_1`) for constant-volume,
/// fixed-size cover replies. Every slot holds pairwise-distinct `(k_i, slot_token_id, fs_bwd)`
/// across all 3 relays so cover replies are indistinguishable from real cohort replies in both
/// wire length (`class.backward_wire_bytes()`) and per-hop `FSHeader` tokens.
#[derive(Clone)]
pub struct CoverReturnPool {
    cohort_id: u32,
    class: CellClass,
    routes: Vec<([[u8; 32]; HOPS], [[u8; FS_SEALED_LEN]; HOPS])>,
}

impl Drop for CoverReturnPool {
    fn drop(&mut self) {
        for (keys, _) in &mut self.routes {
            for k in keys {
                k.zeroize();
            }
        }
    }
}

impl CoverReturnPool {
    /// Pre-issue `count` distinct 3-hop backward cover routes from `[R_1, R_2, R_3]`.
    pub fn provision(
        relays: &[RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        count: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        let mut routes = Vec::with_capacity(count);
        for _ in 0..count {
            let (k0, fs0) = relays[0].issue_cover_fs_bwd(cohort_id, t_start, t_end, 0)?;
            let (k1, fs1) = relays[1].issue_cover_fs_bwd(cohort_id, t_start, t_end, relays[0].id)?;
            let (k2, fs2) = relays[2].issue_cover_fs_bwd(cohort_id, t_start, t_end, relays[1].id)?;
            routes.push(([k0, k1, k2], [fs0, fs1, fs2]));
        }
        Ok(Self {
            cohort_id,
            class,
            routes,
        })
    }

    pub fn len(&self) -> usize {
        self.routes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.routes.is_empty()
    }

    /// Build a fresh 3-hop cover [`SurbEnvelope`] for return slot `idx` at `tick_id`.
    pub fn build_cover_surb(&self, tick_id: u64, idx: usize) -> Result<SurbEnvelope, ConveyorError> {
        let (keys, fs_bwd) = self.routes.get(idx).ok_or(ConveyorError::CoverPoolExhausted)?;
        Ok(build_surb_envelope_from_bwd_hops(keys, fs_bwd, tick_id))
    }

    /// Build a valid 3-hop fixed-size cover [`BackwardPacket`] (`payload.len() == class.payload_bytes()`,
    /// `to_wire().len() == class.backward_wire_bytes()`) routed cleanly back through `R_3 -> R_2 -> R_1`.
    pub fn build_cover_reply(&self, tick_id: u64, idx: usize) -> Result<BackwardPacket, ConveyorError> {
        let surb = self.build_cover_surb(tick_id, idx)?;
        let cell = pack_reply_cover_cell(self.class);
        surb.try_seal_reply(tick_id, self.cohort_id, &cell)
            .map_err(ConveyorError::from)
    }
}

/// `R_1`-targeted backward cover tokens held by middle relay `R_2` so if `R_2` encounters a
/// corrupted backward packet from `R_3`, it substitutes an indistinguishable `R_1`-valid cover
/// backward frame (authentic `R_1` header MAC, zero flags) without shrinking the return batch.
#[derive(Clone)]
struct R1CoverBackwardPool {
    cohort_id: u32,
    class: CellClass,
    tokens: Vec<([u8; 32], [u8; FS_SEALED_LEN])>,
}

impl Drop for R1CoverBackwardPool {
    fn drop(&mut self) {
        for (k, _) in &mut self.tokens {
            k.zeroize();
        }
    }
}

impl R1CoverBackwardPool {
    fn provision(
        r1: &RelayNode,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        count: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        let mut tokens = Vec::with_capacity(count);
        for _ in 0..count {
            tokens.push(r1.issue_cover_fs_bwd(cohort_id, t_start, t_end, 0)?);
        }
        Ok(Self {
            cohort_id,
            class,
            tokens,
        })
    }

    fn build_r1_cover_backward(&self, tick_id: u64, idx: usize) -> BackwardPacket {
        let mut pkt = build_random_cover_backward(tick_id, self.cohort_id, self.class);
        if let Some((k0, fs0)) = self.tokens.get(idx) {
            pkt.ahdr[..FS_SEALED_LEN].copy_from_slice(fs0);
            // Honest replies reach R_1 with all-zero flags; covers must too.
            pkt.ahdr[FS_SEALED_LEN + BWD_MAC_LEN..BWD_SLOT_LEN].fill(0);
            seal_bwd_first_slot_mac(k0, tick_id, &pkt.iv, &mut pkt.ahdr);
        }
        pkt
    }
}

/// Build an indistinguishable fixed-size random cover [`BackwardPacket`] (`payload.len() == class.payload_bytes()`).
fn build_random_cover_backward(tick_id: u64, cohort_id: u32, class: CellClass) -> BackwardPacket {
    let mut iv = [0u8; 12];
    let mut ahdr = [0u8; BWD_AHDR_LEN];
    let mut payload = vec![0u8; class.payload_bytes()];
    OsRng.fill_bytes(&mut iv);
    OsRng.fill_bytes(&mut ahdr);
    OsRng.fill_bytes(&mut payload);
    BackwardPacket {
        tick_id,
        cohort_id,
        iv,
        ahdr,
        payload,
    }
}

/// Largest number of ticks a packet may claim ahead of the relay-local [`TickClock`].
///
/// Without this bound any client holding one authenticated circuit for a cohort (setup accepts any
/// `cohort_id` and any `[t_start, t_end)`) could send a single packet stamped near `t_end`, advance
/// the entry relay's monotonic tick, and turn every honest cohort packet into a `StaleTick` for the
/// rest of the epoch.
pub const MAX_TICK_LEAD: u64 = 1;

/// Relay-local source of the current conveyor tick.
///
/// Deployments derive it from the epoch schedule; tests inject a [`ManualTickClock`] so tick
/// progression stays deterministic.
#[derive(Clone)]
pub struct TickClock(Arc<dyn Fn() -> u64 + Send + Sync>);

impl TickClock {
    /// Clock reading `f()` on every query.
    pub fn from_fn(f: impl Fn() -> u64 + Send + Sync + 'static) -> Self {
        Self(Arc::new(f))
    }

    /// Current relay-local tick.
    #[inline]
    pub fn now(&self) -> u64 {
        (self.0)()
    }
}

impl fmt::Debug for TickClock {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "TickClock(now = {})", self.now())
    }
}

/// Shared, explicitly advanced tick clock.
#[derive(Clone, Debug)]
pub struct ManualTickClock(Arc<AtomicU64>);

impl ManualTickClock {
    pub fn new(start: u64) -> Self {
        Self(Arc::new(AtomicU64::new(start)))
    }

    pub fn now(&self) -> u64 {
        self.0.load(Ordering::Acquire)
    }

    /// Move the clock forward to `tick` (never backwards).
    pub fn advance_to(&self, tick: u64) {
        self.0.fetch_max(tick, Ordering::AcqRel);
    }

    /// A [`TickClock`] view of this clock.
    pub fn clock(&self) -> TickClock {
        let inner = self.0.clone();
        TickClock::from_fn(move || inner.load(Ordering::Acquire))
    }
}

/// Entry relay (`R_1`) batching state enforcing strictly monotonic `tick_id` progression,
/// cross-batch same-tick `slot_token_id` replay deduplication, and zero-panic packet handling.
///
/// Security invariants:
/// - Rejects any batch or packet with `tick_id < current_tick_id` with [`ConveyorError::StaleTick`].
/// - Rejects any batch or packet with `tick_id > clock.now() + MAX_TICK_LEAD` with
///   [`ConveyorError::FutureTick`] before it can move `current_tick_id`.
/// - Only calls `tick_seen.reset_tick()` when `tick_id > current_tick_id`.
/// - Preserves `tick_seen` across multiple batches sharing the same `tick_id`, rejecting replayed
///   packets with [`HornetError::DuplicateSlotInTick`].
pub struct ConveyorEntryBatcher {
    relay: RelayNode,
    batch_size: usize,
    current_tick_id: Option<u64>,
    tick_seen: TickDedupSet,
    work: Vec<u8>,
    clock: TickClock,
    stale_tick_rejected: u64,
    future_tick_rejected: u64,
    replay_rejected: u64,
    malformed_rejected: u64,
}

impl ConveyorEntryBatcher {
    pub fn new(relay: RelayNode, batch_size: usize, class: CellClass, clock: TickClock) -> Self {
        let cell_bytes = class.payload_bytes();
        Self {
            relay,
            batch_size,
            current_tick_id: None,
            tick_seen: TickDedupSet::with_capacity(batch_size),
            work: Vec::with_capacity(224 + cell_bytes),
            clock,
            stale_tick_rejected: 0,
            future_tick_rejected: 0,
            replay_rejected: 0,
            malformed_rejected: 0,
        }
    }

    pub fn future_tick_rejected(&self) -> u64 {
        self.future_tick_rejected
    }

    /// Reject `tick` if it runs more than [`MAX_TICK_LEAD`] ahead of the relay-local clock.
    fn check_tick_lead(&mut self, tick: u64) -> Result<(), ConveyorError> {
        let now = self.clock.now();
        if tick > now.saturating_add(MAX_TICK_LEAD) {
            self.future_tick_rejected += 1;
            return Err(ConveyorError::FutureTick { tick, now });
        }
        Ok(())
    }

    pub fn current_tick_id(&self) -> Option<u64> {
        self.current_tick_id
    }

    pub fn stale_tick_rejected(&self) -> u64 {
        self.stale_tick_rejected
    }

    pub fn replay_rejected(&self) -> u64 {
        self.replay_rejected
    }

    pub fn malformed_rejected(&self) -> u64 {
        self.malformed_rejected
    }

    pub fn seen_in_current_tick(&self) -> usize {
        self.tick_seen.len_in_tick()
    }

    /// Begin or continue processing a batch for `tick_id`.
    /// Rejects `tick_id < current_tick_id` with [`ConveyorError::StaleTick`], resets `tick_seen`
    /// ONLY when `tick_id > current_tick_id`, and preserves `tick_seen` when `tick_id == current_tick_id`.
    pub fn begin_batch(&mut self, tick_id: u64) -> Result<(), ConveyorError> {
        self.check_tick_lead(tick_id)?;
        match self.current_tick_id {
            Some(cur) if tick_id < cur => {
                self.stale_tick_rejected += 1;
                Err(ConveyorError::StaleTick {
                    tick: tick_id,
                    current_tick: cur,
                })
            }
            Some(cur) if tick_id == cur => Ok(()),
            Some(_) | None => {
                self.current_tick_id = Some(tick_id);
                self.tick_seen.reset_tick();
                Ok(())
            }
        }
    }

    /// Verify and unwrap one forward packet belonging to an active batch of `batch_tick_id`.
    /// Rejects stale packet ticks (`pkt.tick_id < current_tick_id`), cross-tick smuggling
    /// (`pkt.tick_id != batch_tick_id`), same-tick duplicates, and tampered/malformed packets.
    pub fn ingest_batch_packet(
        &mut self,
        batch_tick_id: u64,
        pkt: &mut ForwardPacket,
    ) -> Result<u32, ConveyorError> {
        self.check_tick_lead(pkt.tick_id)?;
        if let Some(cur) = self.current_tick_id {
            if pkt.tick_id < cur {
                self.stale_tick_rejected += 1;
                return Err(ConveyorError::StaleTick {
                    tick: pkt.tick_id,
                    current_tick: cur,
                });
            }
        }
        if pkt.tick_id != batch_tick_id {
            self.malformed_rejected += 1;
            return Err(ConveyorError::TickMismatch {
                packet_tick: pkt.tick_id,
                batch_tick: batch_tick_id,
            });
        }
        match self
            .relay
            .process_forward_scratch(pkt, &mut self.tick_seen, &mut self.work)
        {
            Ok(next_hop) => Ok(next_hop),
            Err(HornetError::DuplicateSlotInTick) => {
                self.replay_rejected += 1;
                Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
            }
            Err(e) => {
                self.malformed_rejected += 1;
                Err(ConveyorError::Hornet(e))
            }
        }
    }

    /// Verify and unwrap a standalone forward packet.
    ///
    /// Anti-DoS invariant: when `pkt.tick_id > current_tick_id` (or `current_tick_id` is unset),
    /// `FS_1` and Poly1305 AEAD MUST verify BEFORE advancing `current_tick_id` or clearing
    /// `tick_seen`, so a single unauthenticated future-tick packet cannot lock out honest clients.
    pub fn ingest_packet(&mut self, pkt: &mut ForwardPacket) -> Result<u32, ConveyorError> {
        let tick = pkt.tick_id;
        self.check_tick_lead(tick)?;
        match self.current_tick_id {
            Some(cur) if tick < cur => {
                self.stale_tick_rejected += 1;
                Err(ConveyorError::StaleTick {
                    tick,
                    current_tick: cur,
                })
            }
            Some(cur) if tick == cur => self.ingest_batch_packet(tick, pkt),
            Some(_) | None => match self.relay.process_forward_scratch_untracked(pkt, &mut self.work) {
                Ok((next_hop, token)) => {
                    self.current_tick_id = Some(tick);
                    self.tick_seen.reset_tick();
                    self.tick_seen.insert(&token);
                    Ok(next_hop)
                }
                Err(e) => {
                    self.malformed_rejected += 1;
                    Err(ConveyorError::Hornet(e))
                }
            },
        }
    }

    /// Authenticate and unwrap one packet belonging to a candidate `batch_tick_id` batch without
    /// advancing `current_tick_id` until an authentic packet verifies.
    pub(crate) fn ingest_authenticated_batch_packet(
        &mut self,
        batch_tick_id: u64,
        pkt: &mut ForwardPacket,
    ) -> Result<u32, ConveyorError> {
        self.check_tick_lead(batch_tick_id)?;
        if let Some(cur) = self.current_tick_id {
            if batch_tick_id < cur {
                self.stale_tick_rejected += 1;
                return Err(ConveyorError::StaleTick {
                    tick: batch_tick_id,
                    current_tick: cur,
                });
            }
            if pkt.tick_id < cur {
                self.stale_tick_rejected += 1;
                return Err(ConveyorError::StaleTick {
                    tick: pkt.tick_id,
                    current_tick: cur,
                });
            }
        }
        if pkt.tick_id != batch_tick_id {
            self.malformed_rejected += 1;
            return Err(ConveyorError::TickMismatch {
                packet_tick: pkt.tick_id,
                batch_tick: batch_tick_id,
            });
        }
        if self.current_tick_id == Some(batch_tick_id) {
            self.ingest_batch_packet(batch_tick_id, pkt)
        } else {
            self.ingest_packet(pkt)
        }
    }

    /// Process a full batch for `batch_tick_id`, rejecting stale batches with [`ConveyorError::StaleTick`]
    /// and silently dropping any duplicate, mismatched-tick, or malformed individual packets.
    /// Does not advance `current_tick_id` unless at least one packet authenticates under `FS_1` + AEAD.
    pub fn process_batch(
        &mut self,
        batch_tick_id: u64,
        packets: Vec<ForwardPacket>,
    ) -> Result<Vec<ForwardPacket>, ConveyorError> {
        self.check_tick_lead(batch_tick_id)?;
        if let Some(cur) = self.current_tick_id {
            if batch_tick_id < cur {
                self.stale_tick_rejected += 1;
                return Err(ConveyorError::StaleTick {
                    tick: batch_tick_id,
                    current_tick: cur,
                });
            }
        }
        let mut accepted = Vec::with_capacity(packets.len().min(self.batch_size));
        for mut pkt in packets {
            if accepted.len() >= self.batch_size {
                self.malformed_rejected += 1;
                continue;
            }
            if self.ingest_authenticated_batch_packet(batch_tick_id, &mut pkt).is_ok() {
                accepted.push(pkt);
            }
        }
        Ok(accepted)
    }

    /// Check whether a candidate strictly-newer `batch_tick_id` wire submission passes
    /// `check_tick_lead` and contains at least one authentic `FS_1 + Poly1305` packet for
    /// `batch_tick_id`, WITHOUT advancing `current_tick_id` or clearing `tick_seen`.
    ///
    /// Used by `R_1`'s tick-deadline mixer before flushing an in-flight earlier tick window so an
    /// unauthenticated or out-of-lead future-tick flood can never prematurely flush an open cohort
    /// mixing window. When this returns `false`, rejection counters have already been accounted for.
    pub(crate) fn preview_newer_tick_has_authentic_packet(
        &mut self,
        batch_tick_id: u64,
        raw_frames: &[Vec<u8>],
    ) -> (bool, u64, u64) {
        if self.check_tick_lead(batch_tick_id).is_err() {
            return (false, 0, raw_frames.len() as u64);
        }
        for raw in raw_frames {
            if let Ok(mut pkt) = ForwardPacket::from_wire(raw) {
                if pkt.tick_id == batch_tick_id
                    && self
                        .relay
                        .process_forward_scratch_untracked(&mut pkt, &mut self.work)
                        .is_ok()
                {
                    return (true, 0, 0);
                }
            }
        }
        let mut stales = 0u64;
        let mut drops = 0u64;
        let cur = self.current_tick_id;
        for raw in raw_frames {
            match ForwardPacket::from_wire(raw) {
                Ok(pkt) => {
                    if cur.is_some_and(|c| pkt.tick_id < c) {
                        self.stale_tick_rejected += 1;
                        stales += 1;
                    } else {
                        self.malformed_rejected += 1;
                        drops += 1;
                    }
                }
                Err(_) => {
                    self.malformed_rejected += 1;
                    drops += 1;
                }
            }
        }
        (false, stales, drops)
    }
}

/// Statistics emitted by [`ConveyorMiddleBatcher`] for one flushed cohort tick.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TickFlushStats {
    pub tick_id: u64,
    pub real_accepted: usize,
    pub tamper_rejected: usize,
    pub cover_injected: usize,
    pub total_emitted: usize,
}

/// Honest middle relay (`R_2`) batching engine: verifies each incoming frame's Poly1305 AEAD,
/// enforces monotonic tick progression (preserving `tick_seen` across batches of the same tick),
/// rejects active tampers/floods, pads to exact cohort size `B` with valid `R_3`-routed cover
/// frames (`0` drop-timing oracle!), and applies an OS-entropy Fisher-Yates shuffle.
pub struct ConveyorMiddleBatcher {
    relay: RelayNode,
    batch_size: usize,
    cover_pool: CoverCircuitPool,
    current_tick_id: Option<u64>,
    last_flushed_tick: Option<u64>,
    cover_cursor: usize,
    tick_seen: TickDedupSet,
    work: Vec<u8>,
    accepted: Vec<ForwardPacket>,
    tamper_rejected: usize,
}

impl ConveyorMiddleBatcher {
    pub fn new(relay: RelayNode, batch_size: usize, cover_pool: CoverCircuitPool) -> Self {
        let cell_bytes = cover_pool.class.payload_bytes();
        Self {
            relay,
            batch_size,
            cover_pool,
            current_tick_id: None,
            last_flushed_tick: None,
            cover_cursor: 0,
            tick_seen: TickDedupSet::with_capacity(batch_size),
            work: Vec::with_capacity(224 + cell_bytes),
            accepted: Vec::with_capacity(batch_size),
            tamper_rejected: 0,
        }
    }

    pub fn current_tick_id(&self) -> Option<u64> {
        self.current_tick_id
    }

    pub fn last_flushed_tick(&self) -> Option<u64> {
        self.last_flushed_tick
    }

    pub fn accepted_len(&self) -> usize {
        self.accepted.len()
    }

    /// Begin or continue a cohort tick, enforcing monotonic `tick_id`, rejecting re-opening any
    /// already-flushed tick (`tick_id <= last_flushed_tick`, preventing sub-batch trickle/splitting
    /// by a compromised `R_1`), and preserving `tick_seen` across multiple ingress sub-batches
    /// streaming into the currently open tick.
    pub fn begin_batch(&mut self, tick_id: u64) -> Result<(), ConveyorError> {
        if let Some(flushed) = self.last_flushed_tick {
            if tick_id <= flushed {
                return Err(ConveyorError::StaleTick {
                    tick: tick_id,
                    current_tick: self.current_tick_id.unwrap_or(flushed),
                });
            }
        }
        match self.current_tick_id {
            Some(cur) if tick_id < cur => Err(ConveyorError::StaleTick {
                tick: tick_id,
                current_tick: cur,
            }),
            Some(cur) if tick_id == cur => Ok(()),
            Some(_) | None => {
                self.current_tick_id = Some(tick_id);
                self.cover_cursor = 0;
                self.tick_seen.reset_tick();
                // Frames accepted for an older tick that was never flushed must not leak into this one.
                self.accepted.clear();
                self.tamper_rejected = 0;
                Ok(())
            }
        }
    }

    /// Record a malformed/unparseable wire packet rejected before AEAD verification.
    pub fn record_malformed(&mut self) {
        self.tamper_rejected += 1;
    }

    /// Ingest one incoming forward packet from `R_1` for the tick opened by [`Self::begin_batch`].
    /// If `R_1` tampered with any bit, replayed a slot, or sent a packet for any other tick, the
    /// packet is silently discarded and accounted for so `flush_tick` injects an `R_3`-valid cover
    /// frame. A packet's claimed `tick_id` never moves the batcher's tick: that field is not
    /// authenticated until the hop AEAD verifies, so letting it advance the tick would let one
    /// forged header mark every honest frame of the cohort stale.
    pub fn ingest(&mut self, mut pkt: ForwardPacket) -> Result<u32, HornetError> {
        let cur = self.current_tick_id.unwrap_or(0);
        if self.last_flushed_tick.is_some_and(|fl| pkt.tick_id <= fl)
            || self.current_tick_id != Some(pkt.tick_id)
        {
            self.tamper_rejected += 1;
            let cur_u32 = cur.min(u32::MAX as u64) as u32;
            return Err(HornetError::TickOutOfRange {
                tick: pkt.tick_id,
                t_start: cur_u32,
                t_end: cur_u32.saturating_add(1),
            });
        }
        if self.accepted.len() >= self.batch_size {
            self.tamper_rejected += 1;
            return Err(HornetError::DuplicateSlotInTick);
        }
        match self
            .relay
            .process_forward_scratch(&mut pkt, &mut self.tick_seen, &mut self.work)
        {
            Ok(next_hop) => {
                self.accepted.push(pkt);
                Ok(next_hop)
            }
            Err(e) => {
                self.tamper_rejected += 1;
                Err(e)
            }
        }
    }

    /// Complete and seal the tick: inject valid cover frames for every rejected or idle slot until
    /// `batch.len() == batch_size`, apply an OS-entropy Fisher-Yates permutation, and permanently
    /// seal `tick_id` (`last_flushed_tick = Some(tick_id)`) so no second sub-batch can ever flush
    /// under `tick_id`.
    pub fn flush_tick(&mut self, tick_id: u64) -> Result<(Vec<ForwardPacket>, TickFlushStats), ConveyorError> {
        self.begin_batch(tick_id)?;
        let real_accepted = self.accepted.len();
        let tamper_rejected = self.tamper_rejected;
        let cover_needed = self.batch_size.saturating_sub(real_accepted);

        let mut out = std::mem::take(&mut self.accepted);
        out.reserve(cover_needed);
        if cover_needed > 0 {
            let pool_len = self.cover_pool.len();
            if pool_len == 0 {
                return Err(ConveyorError::CoverPoolExhausted);
            }
            for c_idx in 0..cover_needed {
                let tok_idx = (self.cover_cursor + c_idx) % pool_len;
                out.push(self.cover_pool.build_cover_frame(tick_id, tok_idx)?);
            }
            self.cover_cursor = (self.cover_cursor + cover_needed) % pool_len;
        }
        // OS-entropy Fisher-Yates shuffle breaks ingress->egress ordering against colluding (R_1, R_3, W).
        out.shuffle(&mut OsRng);

        self.tamper_rejected = 0;
        self.last_flushed_tick = Some(tick_id);

        let stats = TickFlushStats {
            tick_id,
            real_accepted,
            tamper_rejected,
            cover_injected: cover_needed,
            total_emitted: out.len(),
        };
        Ok((out, stats))
    }
}

// ============================================================================
// Live Loopback TCP 3-Relay Bidirectional Conveyor (R_1 -> R_2 Shuffle -> R_3 -> W)
// ============================================================================

const TCP_IO_TIMEOUT: Duration = Duration::from_secs(30);
/// Default tick-deadline mixing window (`3 ms`) coalescing concurrent client submissions targeting
/// the same `tick_id` into one unified `B`-frame Fisher-Yates cohort batch at `R_1` / `R_2`.
pub const DEFAULT_TICK_MIX_WINDOW: Duration = Duration::from_millis(3);
/// Maximum concurrent client TCP sessions accepted at `R_1` before backpressuring new sockets.
const MAX_CONCURRENT_CLIENT_SESSIONS: usize = 256;
/// `R_1 -> R_2` link opcode: stream an authenticated ingress sub-batch into the open `tick_id` window.
const R1_R2_OP_INGEST: u8 = 1;
/// `R_1 -> R_2` link opcode: seal and flush `tick_id` once its tick deadline or full `B` cohort is reached.
const R1_R2_OP_FLUSH: u8 = 2;
/// Wire sentinel in `R_1 -> Client` response header indicating [`ConveyorError::StaleTick`].
const BWD_SENTINEL_STALE_TICK: u32 = u32::MAX;
/// Wire sentinel in `R_1 -> Client` response header indicating [`ConveyorError::EpochClosed`].
const BWD_SENTINEL_EPOCH_CLOSED: u32 = u32::MAX - 1;
/// Hard upper bound on any single backward packet wire length accepted off TCP (`64 KiB` cell + overhead).
const MAX_BWD_WIRE_BYTES: usize = CellClass::Large64KiB.backward_wire_bytes() + 1024;

/// Configuration for [`LiveTcpConveyor`] tick-deadline cohort mixing, relay clock, and fault hooks.
#[derive(Clone, Debug)]
pub struct ConveyorConfig {
    /// Duration `R_1` and `R_2` hold an open `tick_id` window to coalesce concurrent cohort
    /// submissions before sealing, cover-padding to `B`, and Fisher-Yates permuting as one batch.
    /// Flushes immediately (`0` wait) as soon as `batch_size` authenticated frames arrive.
    pub tick_mix_window: Duration,
    /// Optional external epoch tick schedule for `R_1` (defaults to the internal `ManualTickClock`).
    pub r1_clock: Option<TickClock>,
    /// Adversarial fault-injection hooks for relay resilience tests.
    pub faults: ConveyorFaults,
}

impl Default for ConveyorConfig {
    fn default() -> Self {
        Self {
            tick_mix_window: DEFAULT_TICK_MIX_WINDOW,
            r1_clock: None,
            faults: ConveyorFaults::default(),
        }
    }
}

enum R1Event {
    Submission {
        batch_tick_id: u64,
        raw_frames: Vec<Vec<u8>>,
        reply_tx: mpsc::SyncSender<ClientOutcome>,
    },
    Shutdown,
}

enum ClientOutcome {
    Replies(Vec<BackwardPacket>),
    StaleTick { tick: u64, current_tick: u64 },
    EpochClosed { tick: u64, t_end: u32 },
}

struct OpenTickWindow {
    tick_id: u64,
    deadline: Instant,
    accepted_count: usize,
    raw_slot_cursor: usize,
    waiters: Vec<mpsc::SyncSender<ClientOutcome>>,
}

/// Bidirectional live TCP 3-relay conveyor cluster (`R_1 -> R_2 Fisher-Yates + Cover-Fill -> R_3 -> Handler`)
/// with `SURB-AHDR` return routing (`Handler -> R_3 -> R_2 -> R_1 -> Client`).
///
/// Concurrent clients submitting frames for the same `tick_id` within `tick_mix_window` are
/// coalesced across `R_1 -> R_2`, padded to exact `batch_size` with `R_3`-valid cover frames, and
/// Fisher-Yates shuffled together in a single unified cohort tick flush (at most one flush per
/// `tick_id`), returning an exact `batch_size` cohort of fixed-size `SURB-AHDR` backward frames.
pub struct LiveTcpConveyor {
    pub entry_addr: SocketAddr,
    pub relays: [RelayNode; HOPS],
    pub cohort_id: u32,
    pub batch_size: usize,
    pub class: CellClass,
    pub tick_mix_window: Duration,
    pub r1_stale_tick_rejected_count: Arc<AtomicU64>,
    pub r1_replay_rejected_count: Arc<AtomicU64>,
    pub r1_drop_count: Arc<AtomicU64>,
    pub r2_tamper_count: Arc<AtomicU64>,
    pub r2_cover_injected_count: Arc<AtomicU64>,
    pub r3_drop_count: Arc<AtomicU64>,
    tick_clock: ManualTickClock,
    stop: Arc<AtomicBool>,
    handles: Vec<JoinHandle<()>>,
}

/// Fault injection hooks for adversarial tests (simulating malicious/corrupted relays or links).
#[derive(Clone, Copy, Debug, Default)]
pub struct ConveyorFaults {
    /// If `Some(slot_idx)`, `R_1` flips 1 payload bit on frame `slot_idx` of every tick after unwrapping.
    pub r1_flip_slot: Option<usize>,
    /// If `Some(slot_idx)`, `R_1` overwrites frame `slot_idx` with random wire bytes before forwarding to `R_2`.
    pub r1_corrupt_slot: Option<usize>,
    /// If `Some(slot_idx)`, `R_2` corrupts wire bytes of shuffled frame `slot_idx` before forwarding to `R_3`.
    pub r2_corrupt_slot: Option<usize>,
    /// If `true`, `r2_corrupt_slot` overwrites the entire wire frame with random bytes instead of bit flips.
    pub r2_corrupt_random: bool,
}

impl LiveTcpConveyor {
    /// Start a live 3-relay TCP conveyor feeding `worker_handler` (invoked once per tick with the
    /// `B` unwrapped `CellClass` forward cells; returns `BackwardPacket` replies padded to exact
    /// `batch_size` with cover return onions routed back through `R_3 -> R_2 -> R_1 -> Client`).
    ///
    /// `R_1` bounds claimed ticks by an internal [`ManualTickClock`] that the in-process clients
    /// returned by [`Self::connect`] advance as they submit (the loopback harness's tick scheduler).
    /// Use [`Self::start_with_clock`] or [`Self::start_with_config`] to drive `R_1` from an external
    /// epoch schedule or customize `tick_mix_window`.
    pub fn start<F>(
        relays: [RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
        faults: ConveyorFaults,
        worker_handler: F,
    ) -> Result<Self, ConveyorError>
    where
        F: Fn(u64, Vec<Vec<u8>>) -> Vec<BackwardPacket> + Send + 'static,
    {
        Self::start_with_config(
            relays,
            cohort_id,
            t_start,
            t_end,
            worker_id,
            batch_size,
            class,
            ConveyorConfig {
                faults,
                ..Default::default()
            },
            worker_handler,
        )
    }

    /// Like [`Self::start`], but `R_1` bounds claimed ticks by `r1_clock` (an external epoch
    /// schedule) rather than by the in-process clients' submissions.
    pub fn start_with_clock<F>(
        relays: [RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
        faults: ConveyorFaults,
        r1_clock: TickClock,
        worker_handler: F,
    ) -> Result<Self, ConveyorError>
    where
        F: Fn(u64, Vec<Vec<u8>>) -> Vec<BackwardPacket> + Send + 'static,
    {
        Self::start_with_config(
            relays,
            cohort_id,
            t_start,
            t_end,
            worker_id,
            batch_size,
            class,
            ConveyorConfig {
                r1_clock: Some(r1_clock),
                faults,
                ..Default::default()
            },
            worker_handler,
        )
    }

    /// Start a live 3-relay TCP conveyor with explicit [`ConveyorConfig`] (`tick_mix_window`,
    /// optional external `r1_clock`, and `faults`).
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_config<F>(
        relays: [RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
        config: ConveyorConfig,
        worker_handler: F,
    ) -> Result<Self, ConveyorError>
    where
        F: Fn(u64, Vec<Vec<u8>>) -> Vec<BackwardPacket> + Send + 'static,
    {
        if batch_size == 0 {
            return Err(ConveyorError::CohortSizeMismatch { have: 0, want: 1 });
        }
        let tick_mix_window = config.tick_mix_window;
        let faults = config.faults;
        let cover_pool = CoverCircuitPool::provision(
            &relays[2],
            cohort_id,
            t_start,
            t_end,
            worker_id,
            batch_size.saturating_mul(4),
            class,
        )?;
        let w_return_pool = CoverReturnPool::provision(
            &relays,
            cohort_id,
            t_start,
            t_end,
            batch_size.saturating_mul(4),
            class,
        )?;
        let r3_return_pool = CoverReturnPool::provision(
            &relays,
            cohort_id,
            t_start,
            t_end,
            batch_size.saturating_mul(4),
            class,
        )?;
        let r2_bwd_pool = R1CoverBackwardPool::provision(
            &relays[0],
            cohort_id,
            t_start,
            t_end,
            batch_size.saturating_mul(4),
            class,
        )?;

        let fwd_wire_len = class.forward_wire_bytes();
        let cell_len = class.payload_bytes();
        let max_incoming = batch_size.max(256).saturating_mul(4);
        let max_bwd_count = batch_size.max(256);

        let l_w = TcpListener::bind("127.0.0.1:0")?;
        let addr_w = l_w.local_addr()?;
        let l_r3 = TcpListener::bind("127.0.0.1:0")?;
        let addr_r3 = l_r3.local_addr()?;
        let l_r2 = TcpListener::bind("127.0.0.1:0")?;
        let addr_r2 = l_r2.local_addr()?;
        let l_r1 = TcpListener::bind("127.0.0.1:0")?;
        let entry_addr = l_r1.local_addr()?;

        let stop = Arc::new(AtomicBool::new(false));
        let r1_stale_tick_rejected_count = Arc::new(AtomicU64::new(0));
        let r1_replay_rejected_count = Arc::new(AtomicU64::new(0));
        let r1_drop_count = Arc::new(AtomicU64::new(0));
        let r2_tamper_count = Arc::new(AtomicU64::new(0));
        let r2_cover_injected_count = Arc::new(AtomicU64::new(0));
        let r3_drop_count = Arc::new(AtomicU64::new(0));
        let tick_clock = ManualTickClock::new(t_start as u64);
        let r1_clock = config.r1_clock.unwrap_or_else(|| tick_clock.clock());

        // Worker W thread
        let stop_w = stop.clone();
        let tw = thread::spawn(move || {
            let Ok((mut s, _)) = l_w.accept() else { return };
            let _ = s.set_nodelay(true);
            let _ = s.set_read_timeout(Some(TCP_IO_TIMEOUT));
            let _ = s.set_write_timeout(Some(TCP_IO_TIMEOUT));
            let mut tick_hdr = [0u8; 8];
            let mut last_tick: Option<u64> = None;
            let mut pad_cursor = 0usize;
            while !stop_w.load(Ordering::Acquire) {
                if s.read_exact(&mut tick_hdr).is_err() {
                    break;
                }
                let tick_id = u64::from_le_bytes(tick_hdr);
                if last_tick != Some(tick_id) {
                    last_tick = Some(tick_id);
                    pad_cursor = 0;
                }
                let mut cells = Vec::with_capacity(batch_size);
                for _ in 0..batch_size {
                    let mut buf = vec![0u8; cell_len];
                    if s.read_exact(&mut buf).is_err() {
                        return;
                    }
                    cells.push(buf);
                }
                let mut replies = worker_handler(tick_id, cells);
                if replies.len() > batch_size {
                    replies.truncate(batch_size);
                }
                let pool_len = w_return_pool.len().max(1);
                while replies.len() < batch_size {
                    let cov = w_return_pool
                        .build_cover_reply(tick_id, pad_cursor % pool_len)
                        .unwrap_or_else(|_| build_random_cover_backward(tick_id, cohort_id, class));
                    replies.push(cov);
                    pad_cursor = pad_cursor.wrapping_add(1);
                }
                if write_bwd_batch(&mut s, &replies).is_err() {
                    break;
                }
            }
        });

        // Exit Relay R_3 thread (panic-free: replaces any malformed/corrupted frame with cover)
        let r3 = relays[2].clone();
        let stop_3 = stop.clone();
        let r3_drop_ctr = r3_drop_count.clone();
        let t3 = thread::spawn(move || {
            let Ok((mut sin, _)) = l_r3.accept() else { return };
            let _ = sin.set_nodelay(true);
            let Ok(mut sout) = TcpStream::connect(addr_w) else { return };
            let _ = sout.set_nodelay(true);
            let mut raw = vec![0u8; fwd_wire_len];
            let mut work = Vec::with_capacity(224 + cell_len);
            let mut seen = TickDedupSet::with_capacity(batch_size);
            let mut bwd_seen = TickDedupSet::with_capacity(batch_size);
            let mut r3_bwd_cursor = 0usize;
            let mut current_tick_id: Option<u64> = None;
            let mut tick_hdr = [0u8; 8];
            while !stop_3.load(Ordering::Acquire) {
                if sin.read_exact(&mut tick_hdr).is_err() {
                    break;
                }
                let batch_tick_id = u64::from_le_bytes(tick_hdr);
                let stale_batch = match current_tick_id {
                    Some(cur) if batch_tick_id < cur => true,
                    Some(cur) if batch_tick_id == cur => false,
                    Some(_) | None => {
                        current_tick_id = Some(batch_tick_id);
                        seen.reset_tick();
                        bwd_seen.reset_tick();
                        r3_bwd_cursor = 0;
                        false
                    }
                };

                let mut unwrapped = Vec::with_capacity(batch_size);
                for _ in 0..batch_size {
                    if sin.read_exact(&mut raw).is_err() {
                        return;
                    }
                    if stale_batch {
                        r3_drop_ctr.fetch_add(1, Ordering::Relaxed);
                        unwrapped.push(pack_cover_cell(class));
                        continue;
                    }
                    let cell = match ForwardPacket::from_wire(&raw) {
                        Ok(mut pkt) => {
                            if pkt.tick_id == batch_tick_id
                                && pkt.payload.len() == cell_len
                                && r3
                                    .process_forward_scratch(&mut pkt, &mut seen, &mut work)
                                    .is_ok()
                            {
                                pkt.payload
                            } else {
                                r3_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                pack_cover_cell(class)
                            }
                        }
                        Err(_) => {
                            r3_drop_ctr.fetch_add(1, Ordering::Relaxed);
                            pack_cover_cell(class)
                        }
                    };
                    unwrapped.push(cell);
                }
                if sout.write_all(&tick_hdr).is_err() {
                    break;
                }
                for cell in &unwrapped {
                    if sout.write_all(cell).is_err() {
                        return;
                    }
                }
                let Ok(mut replies) = read_bwd_batch(&mut sout, max_bwd_count, MAX_BWD_WIRE_BYTES)
                else {
                    break;
                };
                let r3_pool_len = r3_return_pool.len().max(1);
                for bpkt in &mut replies {
                    let ok = bpkt.tick_id == batch_tick_id
                        && r3.process_backward_in_place_dedup(bpkt, &mut bwd_seen).is_ok();
                    if !ok {
                        r3_drop_ctr.fetch_add(1, Ordering::Relaxed);
                        let slot = r3_bwd_cursor % r3_pool_len;
                        r3_bwd_cursor = r3_bwd_cursor.wrapping_add(1);
                        let mut repl = r3_return_pool
                            .build_cover_reply(batch_tick_id, slot)
                            .unwrap_or_else(|_| {
                                build_random_cover_backward(batch_tick_id, cohort_id, class)
                            });
                        if r3.process_backward_in_place(&mut repl).is_err() {
                            repl = build_random_cover_backward(batch_tick_id, cohort_id, class);
                        }
                        *bpkt = repl;
                    }
                }
                if write_bwd_batch(&mut sin, &replies).is_err() {
                    break;
                }
            }
        });

        // Honest Middle Relay R_2 thread: accumulates R_1 ingress sub-batches (`R1_R2_OP_INGEST`)
        // across the tick deadline, enforces at-most-once flush per tick + its own `tick_mix_window`
        // hold floor (`R1_R2_OP_FLUSH`), cover-pads to `B`, and Fisher-Yates shuffles as one batch.
        let r2 = relays[1].clone();
        let stop_2 = stop.clone();
        let tamper_ctr = r2_tamper_count.clone();
        let cover_ctr = r2_cover_injected_count.clone();
        let t2 = thread::spawn(move || {
            let Ok((mut sin, _)) = l_r2.accept() else { return };
            let _ = sin.set_nodelay(true);
            let Ok(mut sout) = TcpStream::connect(addr_r3) else { return };
            let _ = sout.set_nodelay(true);
            let mut batcher = ConveyorMiddleBatcher::new(r2.clone(), batch_size, cover_pool);
            let mut bwd_seen = TickDedupSet::with_capacity(batch_size);
            let mut last_bwd_tick: Option<u64> = None;
            let mut r2_bwd_cursor = 0usize;
            let mut open_tick_started: Option<(u64, Instant)> = None;
            let mut pending_stale_tamper = 0usize;
            let mut raw = vec![0u8; fwd_wire_len];
            let mut op_hdr = [0u8; 1];
            let mut tick_hdr = [0u8; 8];
            let mut count_hdr = [0u8; 4];

            while !stop_2.load(Ordering::Acquire) {
                if sin.read_exact(&mut op_hdr).is_err() || sin.read_exact(&mut tick_hdr).is_err() {
                    break;
                }
                let tick_id = u64::from_le_bytes(tick_hdr);
                match op_hdr[0] {
                    R1_R2_OP_INGEST => {
                        if sin.read_exact(&mut count_hdr).is_err() {
                            break;
                        }
                        let incoming_count = u32::from_le_bytes(count_hdr) as usize;
                        if incoming_count > max_incoming {
                            tamper_ctr.fetch_add(1, Ordering::Relaxed);
                            break;
                        }
                        let batch_ok = batcher.begin_batch(tick_id).is_ok();
                        if batch_ok && open_tick_started.map(|(t, _)| t) != Some(tick_id) {
                            open_tick_started = Some((tick_id, Instant::now()));
                        }
                        for _ in 0..incoming_count {
                            if sin.read_exact(&mut raw).is_err() {
                                return;
                            }
                            if !batch_ok {
                                pending_stale_tamper = pending_stale_tamper.saturating_add(1);
                                continue;
                            }
                            match ForwardPacket::from_wire(&raw) {
                                Ok(pkt)
                                    if pkt.tick_id == tick_id && pkt.payload.len() == cell_len =>
                                {
                                    let _ = batcher.ingest(pkt);
                                }
                                _ => {
                                    batcher.record_malformed();
                                }
                            }
                        }
                    }
                    R1_R2_OP_FLUSH => {
                        // Enforce R_2's own tick-deadline hold floor unless all B cohort frames
                        // already arrived, preventing a compromised R_1 from rushing early flushes.
                        if batcher.current_tick_id() == Some(tick_id)
                            && batcher.last_flushed_tick() != Some(tick_id)
                            && batcher.accepted_len() < batch_size
                        {
                            if let Some((opened_tick, opened_at)) = open_tick_started {
                                if opened_tick == tick_id {
                                    let deadline = opened_at + tick_mix_window;
                                    let now = Instant::now();
                                    if now < deadline && !stop_2.load(Ordering::Acquire) {
                                        thread::sleep(deadline - now);
                                    }
                                }
                            }
                        }
                        open_tick_started = None;

                        let shuffled = match batcher.flush_tick(tick_id) {
                            Ok((frames, stats)) => {
                                tamper_ctr.fetch_add(
                                    (stats.tamper_rejected + pending_stale_tamper) as u64,
                                    Ordering::Relaxed,
                                );
                                pending_stale_tamper = 0;
                                cover_ctr
                                    .fetch_add(stats.cover_injected as u64, Ordering::Relaxed);
                                frames
                            }
                            Err(_) => {
                                // Stale or re-flushed tick from a compromised R_1: emit pure cover
                                // frames so a sub-batch splitting attempt leaks zero real frames.
                                tamper_ctr.fetch_add(
                                    pending_stale_tamper.max(1) as u64,
                                    Ordering::Relaxed,
                                );
                                pending_stale_tamper = 0;
                                cover_ctr.fetch_add(batch_size as u64, Ordering::Relaxed);
                                let pool_len = batcher.cover_pool.len().max(1);
                                let mut cov = Vec::with_capacity(batch_size);
                                for i in 0..batch_size {
                                    if let Ok(f) =
                                        batcher.cover_pool.build_cover_frame(tick_id, i % pool_len)
                                    {
                                        cov.push(f);
                                    }
                                }
                                if cov.len() != batch_size {
                                    break;
                                }
                                cov.shuffle(&mut OsRng);
                                cov
                            }
                        };

                        if sout.write_all(&tick_hdr).is_err() {
                            break;
                        }
                        for (idx, frame) in shuffled.iter().enumerate() {
                            let mut wire = frame.to_wire();
                            if faults.r2_corrupt_slot == Some(idx) {
                                if faults.r2_corrupt_random {
                                    OsRng.fill_bytes(&mut wire);
                                } else if wire.len() > FWD_WIRE_HDR_LEN {
                                    wire[24] ^= 0xFF;
                                    wire[FWD_WIRE_HDR_LEN] ^= 0x01;
                                }
                            }
                            if sout.write_all(&wire).is_err() {
                                return;
                            }
                        }
                        let Ok(mut replies) =
                            read_bwd_batch(&mut sout, max_bwd_count, MAX_BWD_WIRE_BYTES)
                        else {
                            break;
                        };
                        if last_bwd_tick != Some(tick_id) {
                            last_bwd_tick = Some(tick_id);
                            bwd_seen.reset_tick();
                            r2_bwd_cursor = 0;
                        }
                        let r2_pool_len = r2_bwd_pool.tokens.len().max(1);
                        for bpkt in &mut replies {
                            let ok = bpkt.tick_id == tick_id
                                && r2
                                    .process_backward_in_place_dedup(bpkt, &mut bwd_seen)
                                    .is_ok();
                            if !ok {
                                tamper_ctr.fetch_add(1, Ordering::Relaxed);
                                let slot = r2_bwd_cursor % r2_pool_len;
                                r2_bwd_cursor = r2_bwd_cursor.wrapping_add(1);
                                *bpkt = r2_bwd_pool.build_r1_cover_backward(tick_id, slot);
                            }
                        }
                        replies.shuffle(&mut OsRng);
                        if write_bwd_batch(&mut sin, &replies).is_err() {
                            break;
                        }
                    }
                    _ => {
                        tamper_ctr.fetch_add(1, Ordering::Relaxed);
                        break;
                    }
                }
            }
        });

        // Entry Relay R_1: concurrent client acceptor + tick-deadline mixer.
        let (ev_tx, ev_rx) = mpsc::channel::<R1Event>();
        let r1 = relays[0].clone();
        let stop_1m = stop.clone();
        let r1_stale_ctr = r1_stale_tick_rejected_count.clone();
        let r1_replay_ctr = r1_replay_rejected_count.clone();
        let r1_drop_ctr = r1_drop_count.clone();

        let t1_mixer = thread::spawn(move || {
            let Ok(mut sout) = TcpStream::connect(addr_r2) else { return };
            let _ = sout.set_nodelay(true);
            let mut entry = ConveyorEntryBatcher::new(r1.clone(), batch_size, class, r1_clock);
            let mut last_flushed_tick: Option<u64> = None;
            let mut bwd_seen = TickDedupSet::with_capacity(batch_size);
            let mut last_bwd_tick: Option<u64> = None;
            let mut open_window: Option<OpenTickWindow> = None;

            let flush_window = |open_window: &mut Option<OpenTickWindow>,
                                last_flushed_tick: &mut Option<u64>,
                                bwd_seen: &mut TickDedupSet,
                                last_bwd_tick: &mut Option<u64>,
                                sout: &mut TcpStream|
             -> bool {
                let Some(win) = open_window.take() else {
                    return true;
                };
                if sout.write_all(&[R1_R2_OP_FLUSH]).is_err()
                    || sout.write_all(&win.tick_id.to_le_bytes()).is_err()
                {
                    return false;
                }
                let Ok(mut replies) = read_bwd_batch(sout, max_bwd_count, MAX_BWD_WIRE_BYTES)
                else {
                    return false;
                };
                if *last_bwd_tick != Some(win.tick_id) {
                    *last_bwd_tick = Some(win.tick_id);
                    bwd_seen.reset_tick();
                }
                for bpkt in &mut replies {
                    let ok = bpkt.tick_id == win.tick_id
                        && r1.process_backward_in_place_dedup(bpkt, bwd_seen).is_ok();
                    if !ok {
                        r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                        *bpkt = build_random_cover_backward(win.tick_id, cohort_id, class);
                    }
                }
                *last_flushed_tick = Some(win.tick_id);
                for waiter in win.waiters {
                    let _ = waiter.send(ClientOutcome::Replies(replies.clone()));
                }
                true
            };

            let send_cover_only = |tick_id: u64, reply_tx: mpsc::SyncSender<ClientOutcome>| {
                let cover_replies: Vec<BackwardPacket> = (0..batch_size)
                    .map(|_| build_random_cover_backward(tick_id, cohort_id, class))
                    .collect();
                let _ = reply_tx.send(ClientOutcome::Replies(cover_replies));
            };

            while !stop_1m.load(Ordering::Acquire) {
                let next_ev = if let Some(ref win) = open_window {
                    let now = Instant::now();
                    if now >= win.deadline || win.accepted_count >= batch_size {
                        if !flush_window(
                            &mut open_window,
                            &mut last_flushed_tick,
                            &mut bwd_seen,
                            &mut last_bwd_tick,
                            &mut sout,
                        ) {
                            break;
                        }
                        continue;
                    }
                    ev_rx.recv_timeout(win.deadline - now)
                } else {
                    ev_rx
                        .recv()
                        .map_err(|_| mpsc::RecvTimeoutError::Disconnected)
                };

                match next_ev {
                    Err(mpsc::RecvTimeoutError::Timeout) => {
                        if !flush_window(
                            &mut open_window,
                            &mut last_flushed_tick,
                            &mut bwd_seen,
                            &mut last_bwd_tick,
                            &mut sout,
                        ) {
                            break;
                        }
                    }
                    Err(mpsc::RecvTimeoutError::Disconnected) | Ok(R1Event::Shutdown) => {
                        if open_window.is_some() && !stop_1m.load(Ordering::Acquire) {
                            let _ = flush_window(
                                &mut open_window,
                                &mut last_flushed_tick,
                                &mut bwd_seen,
                                &mut last_bwd_tick,
                                &mut sout,
                            );
                        }
                        break;
                    }
                    Ok(R1Event::Submission {
                        batch_tick_id,
                        raw_frames,
                        reply_tx,
                    }) => {
                        if batch_tick_id < t_start as u64 || batch_tick_id >= t_end as u64 {
                            r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                            let _ = reply_tx.send(ClientOutcome::EpochClosed {
                                tick: batch_tick_id,
                                t_end,
                            });
                            continue;
                        }

                        if let Some(cur) = entry.current_tick_id() {
                            if batch_tick_id < cur {
                                r1_stale_ctr.fetch_add(1, Ordering::Relaxed);
                                let _ = reply_tx.send(ClientOutcome::StaleTick {
                                    tick: batch_tick_id,
                                    current_tick: cur,
                                });
                                continue;
                            }
                        }
                        if let Some(flushed) = last_flushed_tick {
                            if batch_tick_id <= flushed {
                                let cur = entry.current_tick_id().unwrap_or(flushed);
                                r1_stale_ctr.fetch_add(1, Ordering::Relaxed);
                                let _ = reply_tx.send(ClientOutcome::StaleTick {
                                    tick: batch_tick_id,
                                    current_tick: cur,
                                });
                                continue;
                            }
                        }

                        // If an earlier tick window is open and a candidate strictly-newer tick
                        // arrives, require at least one authentic packet within MAX_TICK_LEAD
                        // BEFORE sealing the open window so unauthenticated/future floods cannot
                        // prematurely flush honest cohorts.
                        if open_window
                            .as_ref()
                            .is_some_and(|win| batch_tick_id > win.tick_id)
                        {
                            let (has_auth, stales, drops) = entry
                                .preview_newer_tick_has_authentic_packet(
                                    batch_tick_id,
                                    &raw_frames,
                                );
                            if !has_auth {
                                r1_stale_ctr.fetch_add(stales, Ordering::Relaxed);
                                r1_drop_ctr.fetch_add(drops, Ordering::Relaxed);
                                send_cover_only(batch_tick_id, reply_tx);
                                continue;
                            }
                            if !flush_window(
                                &mut open_window,
                                &mut last_flushed_tick,
                                &mut bwd_seen,
                                &mut last_bwd_tick,
                                &mut sout,
                            ) {
                                break;
                            }
                        }

                        let slots_left = open_window
                            .as_ref()
                            .map(|w| batch_size.saturating_sub(w.accepted_count))
                            .unwrap_or(batch_size);
                        let base_slot = open_window
                            .as_ref()
                            .map(|w| w.raw_slot_cursor)
                            .unwrap_or(0);

                        let mut forwarded_wires: Vec<Vec<u8>> =
                            Vec::with_capacity(raw_frames.len().min(slots_left));
                        for (rel_idx, raw) in raw_frames.iter().enumerate() {
                            let slot_idx = base_slot + rel_idx;
                            if forwarded_wires.len() >= slots_left {
                                r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                continue;
                            }
                            match ForwardPacket::from_wire(raw) {
                                Ok(mut pkt) => match entry
                                    .ingest_authenticated_batch_packet(batch_tick_id, &mut pkt)
                                {
                                    Ok(_) => {
                                        if faults.r1_flip_slot == Some(slot_idx)
                                            && !pkt.payload.is_empty()
                                        {
                                            pkt.payload[0] ^= 0x01;
                                        }
                                        let mut wire = pkt.to_wire();
                                        if faults.r1_corrupt_slot == Some(slot_idx) {
                                            OsRng.fill_bytes(&mut wire);
                                        }
                                        forwarded_wires.push(wire);
                                    }
                                    Err(ConveyorError::StaleTick { .. }) => {
                                        r1_stale_ctr.fetch_add(1, Ordering::Relaxed);
                                    }
                                    Err(ConveyorError::Hornet(
                                        HornetError::DuplicateSlotInTick,
                                    )) => {
                                        r1_replay_ctr.fetch_add(1, Ordering::Relaxed);
                                    }
                                    Err(_) => {
                                        r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                    }
                                },
                                Err(_) => {
                                    r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                }
                            }
                        }

                        if let Some(ref mut win) = open_window {
                            win.raw_slot_cursor = base_slot + raw_frames.len();
                        }

                        if forwarded_wires.is_empty() {
                            send_cover_only(batch_tick_id, reply_tx);
                            continue;
                        }

                        // Stream this authenticated ingress sub-batch to R_2 (`R1_R2_OP_INGEST`).
                        if sout.write_all(&[R1_R2_OP_INGEST]).is_err()
                            || sout.write_all(&batch_tick_id.to_le_bytes()).is_err()
                            || sout
                                .write_all(&(forwarded_wires.len() as u32).to_le_bytes())
                                .is_err()
                        {
                            break;
                        }
                        let mut link_broken = false;
                        for wire in &forwarded_wires {
                            if sout.write_all(wire).is_err() {
                                link_broken = true;
                                break;
                            }
                        }
                        if link_broken {
                            break;
                        }

                        match open_window {
                            Some(ref mut win) => {
                                win.accepted_count += forwarded_wires.len();
                                win.waiters.push(reply_tx);
                            }
                            None => {
                                open_window = Some(OpenTickWindow {
                                    tick_id: batch_tick_id,
                                    deadline: Instant::now() + tick_mix_window,
                                    accepted_count: forwarded_wires.len(),
                                    raw_slot_cursor: raw_frames.len(),
                                    waiters: vec![reply_tx],
                                });
                            }
                        }

                        let flush_now = open_window.as_ref().is_some_and(|w| {
                            w.accepted_count >= batch_size || tick_mix_window.is_zero()
                        });
                        if flush_now
                            && !flush_window(
                                &mut open_window,
                                &mut last_flushed_tick,
                                &mut bwd_seen,
                                &mut last_bwd_tick,
                                &mut sout,
                            )
                        {
                            break;
                        }
                    }
                }
            }
        });

        let stop_1a = stop.clone();
        let r1_drop_accept = r1_drop_count.clone();
        let t1_accept = thread::spawn(move || {
            let active_streams: Arc<Mutex<BTreeMap<u64, TcpStream>>> =
                Arc::new(Mutex::new(BTreeMap::new()));
            let mut client_handles: Vec<JoinHandle<()>> = Vec::new();
            let mut next_conn_id = 0u64;

            while !stop_1a.load(Ordering::Acquire) {
                let Ok((mut sin, _)) = l_r1.accept() else { break };
                if stop_1a.load(Ordering::Acquire) {
                    break;
                }
                if active_streams.lock().unwrap().len() >= MAX_CONCURRENT_CLIENT_SESSIONS {
                    r1_drop_accept.fetch_add(1, Ordering::Relaxed);
                    continue;
                }
                let _ = sin.set_nodelay(true);
                let _ = sin.set_read_timeout(Some(TCP_IO_TIMEOUT));
                let _ = sin.set_write_timeout(Some(TCP_IO_TIMEOUT));

                let conn_id = next_conn_id;
                next_conn_id = next_conn_id.wrapping_add(1);
                if let Ok(cloned) = sin.try_clone() {
                    active_streams.lock().unwrap().insert(conn_id, cloned);
                }

                let tx = ev_tx.clone();
                let stop_c = stop_1a.clone();
                let drop_c = r1_drop_accept.clone();
                let streams_c = active_streams.clone();
                let h = thread::spawn(move || {
                    let mut tick_hdr = [0u8; 8];
                    let mut count_hdr = [0u8; 4];
                    while !stop_c.load(Ordering::Acquire) {
                        if sin.read_exact(&mut tick_hdr).is_err()
                            || sin.read_exact(&mut count_hdr).is_err()
                        {
                            break;
                        }
                        let batch_tick_id = u64::from_le_bytes(tick_hdr);
                        let incoming_count = u32::from_le_bytes(count_hdr) as usize;
                        if incoming_count > max_incoming {
                            drop_c.fetch_add(1, Ordering::Relaxed);
                            break;
                        }
                        let mut raw_frames = Vec::with_capacity(incoming_count);
                        let mut truncated = false;
                        for _ in 0..incoming_count {
                            let mut raw = vec![0u8; fwd_wire_len];
                            if sin.read_exact(&mut raw).is_err() {
                                truncated = true;
                                break;
                            }
                            raw_frames.push(raw);
                        }
                        if truncated {
                            drop_c.fetch_add(1, Ordering::Relaxed);
                            break;
                        }

                        let (reply_tx, reply_rx) = mpsc::sync_channel(1);
                        if tx
                            .send(R1Event::Submission {
                                batch_tick_id,
                                raw_frames,
                                reply_tx,
                            })
                            .is_err()
                        {
                            break;
                        }
                        let Ok(outcome) = reply_rx.recv() else { break };
                        let write_res = match outcome {
                            ClientOutcome::Replies(replies) => write_bwd_batch(&mut sin, &replies),
                            ClientOutcome::StaleTick { tick, current_tick } => {
                                write_client_stale_tick(&mut sin, tick, current_tick)
                            }
                            ClientOutcome::EpochClosed { tick, t_end } => {
                                write_client_epoch_closed(&mut sin, tick, t_end)
                            }
                        };
                        if write_res.is_err() {
                            break;
                        }
                    }
                    streams_c.lock().unwrap().remove(&conn_id);
                });
                client_handles.push(h);
            }

            let _ = ev_tx.send(R1Event::Shutdown);
            let drained = std::mem::take(&mut *active_streams.lock().unwrap());
            for (_, s) in drained {
                let _ = s.shutdown(Shutdown::Both);
            }
            for h in client_handles {
                let _ = h.join();
            }
        });

        Ok(Self {
            entry_addr,
            relays,
            cohort_id,
            batch_size,
            class,
            tick_mix_window,
            r1_stale_tick_rejected_count,
            r1_replay_rejected_count,
            r1_drop_count,
            r2_tamper_count,
            r2_cover_injected_count,
            r3_drop_count,
            tick_clock,
            stop,
            handles: vec![t1_accept, t1_mixer, t2, t3, tw],
        })
    }

    /// `R_1`'s relay-local tick clock (advanced by in-process [`TcpConveyorClient`]s as they submit).
    pub fn tick_clock(&self) -> ManualTickClock {
        self.tick_clock.clone()
    }

    /// Connect an in-process scheduler client session to entry relay `R_1`.
    pub fn connect(&self) -> Result<TcpConveyorClient, ConveyorError> {
        let stream = TcpStream::connect_timeout(&self.entry_addr, TCP_IO_TIMEOUT)?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
        stream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
        Ok(TcpConveyorClient {
            stream,
            class: self.class,
            batch_size: self.batch_size,
            tick_clock: self.tick_clock.clone(),
        })
    }

    /// Shut down the relay threads cleanly after closing client streams.
    pub fn shutdown(mut self) {
        self.stop.store(true, Ordering::Release);
        // Wake R_1 if blocked inside accept().
        let _ = TcpStream::connect_timeout(&self.entry_addr, Duration::from_secs(2));
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// Active TCP client handle connected to entry relay `R_1` of a [`LiveTcpConveyor`].
pub struct TcpConveyorClient {
    stream: TcpStream,
    class: CellClass,
    batch_size: usize,
    tick_clock: ManualTickClock,
}

impl TcpConveyorClient {
    /// Submit a tick's forward frames (up to `B`; any missing slots are cover-filled by `R_2`)
    /// and collect the tick's returned `SURB-AHDR` backward frames.
    pub fn send_tick(
        &mut self,
        tick_id: u64,
        frames: &[ForwardPacket],
    ) -> Result<Vec<BackwardPacket>, ConveyorError> {
        let (replies, _wire_bytes) = self.send_tick_measured(tick_id, frames)?;
        Ok(replies)
    }

    /// Submit a tick's forward frames and return `(backward_packets, exact_wire_reply_bytes_read)`
    /// for wire-level constant-volume / side-channel verification.
    pub fn send_tick_measured(
        &mut self,
        tick_id: u64,
        frames: &[ForwardPacket],
    ) -> Result<(Vec<BackwardPacket>, usize), ConveyorError> {
        let expected_payload = self.class.payload_bytes();
        for f in frames {
            if f.payload.len() != expected_payload {
                return Err(ConveyorError::BadCellLength {
                    have: f.payload.len(),
                    want: expected_payload,
                });
            }
        }
        self.tick_clock.advance_to(tick_id);
        self.stream.write_all(&tick_id.to_le_bytes())?;
        self.stream.write_all(&(frames.len() as u32).to_le_bytes())?;
        for f in frames {
            self.stream.write_all(&f.to_wire())?;
        }
        read_client_bwd_response(
            &mut self.stream,
            self.batch_size.max(256),
            MAX_BWD_WIRE_BYTES,
        )
    }
}

fn write_bwd_batch(w: &mut impl Write, packets: &[BackwardPacket]) -> io::Result<()> {
    w.write_all(&(packets.len() as u32).to_le_bytes())?;
    for p in packets {
        let wire = p.to_wire();
        w.write_all(&(wire.len() as u32).to_le_bytes())?;
        w.write_all(&wire)?;
    }
    Ok(())
}

fn write_client_stale_tick(w: &mut impl Write, tick: u64, current_tick: u64) -> io::Result<()> {
    w.write_all(&BWD_SENTINEL_STALE_TICK.to_le_bytes())?;
    w.write_all(&tick.to_le_bytes())?;
    w.write_all(&current_tick.to_le_bytes())
}

fn write_client_epoch_closed(w: &mut impl Write, tick: u64, t_end: u32) -> io::Result<()> {
    w.write_all(&BWD_SENTINEL_EPOCH_CLOSED.to_le_bytes())?;
    w.write_all(&tick.to_le_bytes())?;
    w.write_all(&t_end.to_le_bytes())
}

fn read_bwd_batch(
    r: &mut impl Read,
    max_count: usize,
    max_wire_len: usize,
) -> io::Result<Vec<BackwardPacket>> {
    let mut n_buf = [0u8; 4];
    r.read_exact(&mut n_buf)?;
    let count = u32::from_le_bytes(n_buf) as usize;
    if count > max_count {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "backward batch count exceeds limit",
        ));
    }
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let mut l_buf = [0u8; 4];
        r.read_exact(&mut l_buf)?;
        let len = u32::from_le_bytes(l_buf) as usize;
        if len > max_wire_len {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "backward packet wire length exceeds limit",
            ));
        }
        let mut wire = vec![0u8; len];
        r.read_exact(&mut wire)?;
        let pkt = BackwardPacket::from_wire(&wire)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
        out.push(pkt);
    }
    Ok(out)
}

fn read_client_bwd_response(
    r: &mut impl Read,
    max_count: usize,
    max_wire_len: usize,
) -> Result<(Vec<BackwardPacket>, usize), ConveyorError> {
    let mut n_buf = [0u8; 4];
    r.read_exact(&mut n_buf)?;
    let raw_count = u32::from_le_bytes(n_buf);
    if raw_count == BWD_SENTINEL_STALE_TICK {
        let mut t_buf = [0u8; 8];
        let mut c_buf = [0u8; 8];
        r.read_exact(&mut t_buf)?;
        r.read_exact(&mut c_buf)?;
        return Err(ConveyorError::StaleTick {
            tick: u64::from_le_bytes(t_buf),
            current_tick: u64::from_le_bytes(c_buf),
        });
    }
    if raw_count == BWD_SENTINEL_EPOCH_CLOSED {
        let mut t_buf = [0u8; 8];
        let mut e_buf = [0u8; 4];
        r.read_exact(&mut t_buf)?;
        r.read_exact(&mut e_buf)?;
        return Err(ConveyorError::EpochClosed {
            tick: u64::from_le_bytes(t_buf),
            t_end: u32::from_le_bytes(e_buf),
        });
    }
    let count = raw_count as usize;
    if count > max_count {
        return Err(ConveyorError::BatchTooLarge {
            have: count,
            max: max_count,
        });
    }
    let mut wire_bytes = 4usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let mut l_buf = [0u8; 4];
        r.read_exact(&mut l_buf)?;
        let len = u32::from_le_bytes(l_buf) as usize;
        if len > max_wire_len {
            return Err(ConveyorError::BadCellLength {
                have: len,
                want: max_wire_len,
            });
        }
        let mut wire = vec![0u8; len];
        r.read_exact(&mut wire)?;
        wire_bytes = wire_bytes.saturating_add(4).saturating_add(len);
        let pkt = BackwardPacket::from_wire(&wire)?;
        out.push(pkt);
    }
    Ok((out, wire_bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hornet::{SurbEnvelope, SURB_ENVELOPE_LEN};
    use std::sync::Barrier;

    /// The middle relay's substitute replies toward `R_1` must be indistinguishable to `R_1` from
    /// honest ones: an authentic header MAC and all-zero flags.
    #[test]
    fn r2_backward_cover_passes_r1_mac_with_zero_flags() {
        let relays = [RelayNode::new(61), RelayNode::new(62), RelayNode::new(63)];
        let class = CellClass::Small4KiB;
        let pool = R1CoverBackwardPool::provision(&relays[0], 5, 0, 100, 4, class).unwrap();
        for idx in 0..4 {
            let mut cov = pool.build_r1_cover_backward(17, idx);
            assert_eq!(cov.ahdr[FS_SEALED_LEN + BWD_MAC_LEN..BWD_SLOT_LEN], [0u8; 4]);
            relays[0].process_backward_in_place(&mut cov).unwrap();
        }
    }

    #[test]
    fn cell_classes_fit_58bit_streamreinspire_k5120_and_surb_in_one_cell() {
        // 58-bit StreamReinsPIRe K=5120 query: 5120 * 58 / 8 = 37,120 B + 16 B header = 37,136 B.
        // Embedded SURB-AHDR envelope: 380 B. Total = 37,516 B < 40,955 B max message in Stream40KiB!
        let stream_58b_k5120 = (5120 * 58) / 8 + 16 + SURB_ENVELOPE_LEN;
        assert_eq!(stream_58b_k5120, 37_516);
        assert_eq!(CellClass::Stream40KiB.payload_bytes(), 40_960);
        assert!(stream_58b_k5120 <= CellClass::Stream40KiB.max_message_bytes());

        let msg = vec![0xCDu8; stream_58b_k5120];
        let cell = pack_data_cell(CellClass::Stream40KiB, &msg).unwrap();
        assert_eq!(cell.len(), 40_960);
        assert_eq!(unpack_cell(CellClass::Stream40KiB, &cell).unwrap(), Some(msg));

        let cover = pack_cover_cell(CellClass::Small4KiB);
        assert_eq!(cover.len(), 4_096);
        assert_eq!(unpack_cell(CellClass::Small4KiB, &cover).unwrap(), None);
    }

    /// A packet's unauthenticated `tick_id` must not move the middle relay's tick: before this was
    /// enforced, one forged far-future header made every honest frame of the open tick "stale" and
    /// failed the tick's flush.
    #[test]
    fn middle_batcher_ignores_forged_future_tick_and_drops_unflushed_frames() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let circuit = ClientCircuit::setup(&relays, 77, 5, 100, 200).unwrap();
        let class = CellClass::Small4KiB;
        let pool = CoverCircuitPool::provision(&relays[2], 5, 100, 200, 77, 16, class).unwrap();
        let mut batcher = ConveyorMiddleBatcher::new(relays[1].clone(), 4, pool);

        let at_r2 = |tick: u64| {
            let mut pkt = circuit.build_forward(tick, &pack_data_cell(class, b"hi").unwrap());
            let mut seen = TickDedupSet::with_capacity(4);
            relays[0].process_forward_in_place(&mut pkt, &mut seen).unwrap();
            pkt
        };

        batcher.begin_batch(110).unwrap();
        let mut forged = at_r2(110);
        forged.tick_id = u64::MAX;
        assert!(batcher.ingest(forged).is_err());
        assert_eq!(batcher.current_tick_id(), Some(110));
        batcher.ingest(at_r2(110)).unwrap();
        let (frames, stats) = batcher.flush_tick(110).unwrap();
        assert_eq!(frames.len(), 4);
        assert_eq!((stats.real_accepted, stats.tamper_rejected, stats.cover_injected), (1, 1, 3));

        // An accepted frame of tick 111 that is never flushed must not be emitted under tick 112.
        batcher.begin_batch(111).unwrap();
        batcher.ingest(at_r2(111)).unwrap();
        batcher.begin_batch(112).unwrap();
        let (frames, stats) = batcher.flush_tick(112).unwrap();
        assert_eq!(stats.real_accepted, 0);
        assert!(frames.iter().all(|f| f.tick_id == 112));
    }

    #[test]
    fn sticky_cohort_guard_enforces_five_percent_churn_cap() {
        let mk_id = |i: u32| *blake3::hash(&i.to_le_bytes()).as_bytes();
        let initial: BTreeSet<[u8; 32]> = (0..64u32).map(mk_id).collect();
        // Max churn > 0.05 is rejected at construction.
        assert!(matches!(
            StickyCohortGuard::new(1, CohortSize::B64, 0.06, 1, initial.clone()),
            Err(ConveyorError::InvalidChurnCap(_))
        ));

        let mut guard =
            StickyCohortGuard::new(1, CohortSize::B64, MAX_STICKY_CHURN, 1, initial.clone())
                .unwrap();

        // 3/64 = 4.6875% <= 5% succeeds.
        let mut ok_next = initial.clone();
        for i in 0..3u32 {
            ok_next.remove(&mk_id(i));
            ok_next.insert(mk_id(1000 + i));
        }
        let churn = guard.advance_epoch(2, ok_next.clone()).unwrap();
        assert!((churn - 3.0 / 64.0).abs() < 1e-9);

        // 4/64 = 6.25% > 5% is REJECTED!
        let mut bad_next = ok_next;
        for i in 3..7u32 {
            bad_next.remove(&mk_id(i));
            bad_next.insert(mk_id(2000 + i));
        }
        assert!(matches!(
            guard.advance_epoch(3, bad_next),
            Err(ConveyorError::ChurnExceeded { .. })
        ));
        // Sticky cohort at B=128, c=0.02 retains > 5.5 bits after K=50 linked turns.
        let m128: BTreeSet<[u8; 32]> = (0..128u32).map(mk_id).collect();
        let g128 = StickyCohortGuard::new(2, CohortSize::B128, 0.05, 1, m128).unwrap();
        assert!(g128.remaining_entropy_bits(50, 0.02) > 5.5);
    }

    #[test]
    fn live_tcp_three_relay_conveyor_shuffles_handles_r1_tamper_with_cover_and_returns_surbs() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let batch_b = CohortSize::B32.as_usize();
        let class = CellClass::Small4KiB;
        let cohort_id = 77u32;

        let circuits: Vec<ClientCircuit> = (0..batch_b)
            .map(|_| ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap())
            .collect();

        let observed_batches: Arc<Mutex<Vec<(usize, usize)>>> = Arc::new(Mutex::new(Vec::new()));
        let obs_clone = observed_batches.clone();

        // Simulate a malicious R_1 actively flipping 1 bit on slot 5 of every tick!
        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            0,
            100,
            999,
            batch_b,
            class,
            ConveyorFaults {
                r1_flip_slot: Some(5),
                ..Default::default()
            },
            move |tick_id, cells| {
                let mut data_count = 0usize;
                let mut cover_count = 0usize;
                let mut replies = Vec::new();
                for cell in cells {
                    match unpack_cell(class, &cell).unwrap() {
                        Some(msg) => {
                            data_count += 1;
                            let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]).unwrap();
                            let body = &msg[SURB_ENVELOPE_LEN..];
                            let mut resp = b"ECHO:".to_vec();
                            resp.extend_from_slice(body);
                            replies.push(
                                seal_reply_cell(surb, tick_id, cohort_id, class, &resp).unwrap(),
                            );
                        }
                        None => {
                            cover_count += 1;
                        }
                    }
                }
                obs_clone.lock().unwrap().push((data_count, cover_count));
                replies
            },
        )
        .unwrap();

        let mut client = conveyor.connect().unwrap();
        // Send only 24 real frames (leaving 8 idle slots), PLUS R_1 corrupts slot 5 ->
        // R_2 must reject slot 5 and inject 9 valid cover frames so W STILL observes exact 32 frames,
        // AND the return conveyor pads with 9 indistinguishable cover replies so R_1 observes exact 32
        // fixed-size backward frames (0 drop-timing oracle on BOTH forward and return paths!).
        let active_clients = 24usize;
        let mut states = Vec::new();
        let mut frames = Vec::with_capacity(active_clients);
        for slot in 0..active_clients {
            let (surb, state) = circuits[slot].build_surb_envelope(1);
            let mut body = surb.to_bytes().to_vec();
            body.extend_from_slice(format!("slot-{slot}").as_bytes());
            let cell = pack_data_cell(class, &body).unwrap();
            frames.push(circuits[slot].build_forward(1, &cell));
            states.push((slot, state));
        }

        let bwd_replies = client.send_tick(1, &frames).unwrap();
        assert_eq!(
            bwd_replies.len(),
            batch_b,
            "return batch must always equal full cohort size B (no cover-stripping oracle)"
        );
        for bwd in &bwd_replies {
            assert_eq!(bwd.payload.len(), class.payload_bytes());
            assert_eq!(bwd.to_wire().len(), class.backward_wire_bytes());
        }
        assert_eq!(conveyor.r2_tamper_count.load(Ordering::Relaxed), 1);
        assert_eq!(
            conveyor.r2_cover_injected_count.load(Ordering::Relaxed),
            (batch_b - active_clients + 1) as u64
        );
        assert_eq!(conveyor.r3_drop_count.load(Ordering::Relaxed), 0);

        // Worker W MUST have received exact B = 32 cells (23 data + 9 indistinguishable cover)!
        {
            let obs = observed_batches.lock().unwrap();
            assert_eq!(obs.as_slice(), &[(23, 9)]);
        }

        // Every honest client recovers its exact authenticated SURB reply; slot 5 gets none.
        let mut recovered = 0usize;
        for (slot, state) in &states {
            let matches: Vec<Vec<u8>> = bwd_replies
                .iter()
                .filter_map(|b| {
                    let raw = circuits[*slot].open_surb_reply(state, b).ok()?;
                    unpack_reply_cell(class, &raw).ok()?
                })
                .collect();
            if *slot == 5 {
                assert!(matches.is_empty(), "tampered slot 5 must not reach worker");
            } else {
                assert_eq!(matches.len(), 1);
                assert_eq!(matches[0], format!("ECHO:slot-{slot}").into_bytes());
                recovered += 1;
            }
        }
        assert_eq!(recovered, active_clients - 1);

        drop(client);
        conveyor.shutdown();
    }

    #[test]
    fn r1_entry_batcher_enforces_monotonic_ticks_and_same_tick_cross_batch_replay_rejection() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let class = CellClass::Small4KiB;
        let cohort_id = 42u32;
        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c1 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        let clock = ManualTickClock::new(10);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), 32, class, clock.clock());
        assert_eq!(entry.current_tick_id(), None);

        let cell0 = pack_data_cell(class, b"c0-t10").unwrap();
        let cell1 = pack_data_cell(class, b"c1-t10").unwrap();
        let pkt_c0_t10 = c0.build_forward(10, &cell0);
        let pkt_c1_t10 = c1.build_forward(10, &cell1);

        // Batch 1 for tick 10: c0 succeeds.
        let acc1 = entry.process_batch(10, vec![pkt_c0_t10.clone()]).unwrap();
        assert_eq!(acc1.len(), 1);
        assert_eq!(entry.current_tick_id(), Some(10));
        assert_eq!(entry.seen_in_current_tick(), 1);

        // Batch 2 for the SAME tick 10: replaying pkt_c0_t10 MUST be rejected because `seen` is
        // preserved across batches sharing tick 10, while fresh pkt_c1_t10 still succeeds!
        let acc2 = entry
            .process_batch(10, vec![pkt_c0_t10.clone(), pkt_c1_t10])
            .unwrap();
        assert_eq!(acc2.len(), 1, "replayed packet must be dropped; fresh client accepted");
        assert_eq!(entry.replay_rejected(), 1);
        assert_eq!(entry.seen_in_current_tick(), 2);

        // Direct ingest of identical packet at tick 10 returns DuplicateSlotInTick.
        let mut dup_pkt = pkt_c0_t10.clone();
        assert_eq!(
            entry.ingest_packet(&mut dup_pkt),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );

        // Advance tick to 11: `seen` resets cleanly so c0's fresh tick-11 packet succeeds.
        clock.advance_to(11);
        let pkt_c0_t11 = c0.build_forward(11, &pack_data_cell(class, b"c0-t11").unwrap());
        let acc3 = entry.process_batch(11, vec![pkt_c0_t11]).unwrap();
        assert_eq!(acc3.len(), 1);
        assert_eq!(entry.current_tick_id(), Some(11));
        assert_eq!(entry.seen_in_current_tick(), 1);

        // Replaying an older tick (tick 10 < current_tick 11) MUST be rejected with StaleTick!
        assert_eq!(
            entry.begin_batch(10),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 11,
            })
        );
        let mut stale_pkt = pkt_c0_t10.clone();
        assert_eq!(
            entry.ingest_packet(&mut stale_pkt),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 11,
            })
        );
        assert!(entry.stale_tick_rejected() >= 2);

        // Smuggling a stale tick-10 packet inside a newer tick-12 batch MUST also be rejected!
        clock.advance_to(12);
        entry.begin_batch(12).unwrap();
        let mut smuggled = pkt_c0_t10;
        assert_eq!(
            entry.ingest_batch_packet(12, &mut smuggled),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 12,
            })
        );
        let mut future_pkt = c0.build_forward(13, &pack_data_cell(class, b"c0-t13").unwrap());
        assert_eq!(
            entry.ingest_batch_packet(12, &mut future_pkt),
            Err(ConveyorError::TickMismatch {
                packet_tick: 13,
                batch_tick: 12,
            })
        );
    }

    #[test]
    fn live_tcp_conveyor_rejects_same_tick_replay_and_stale_tick_replay() {
        let relays = [RelayNode::new(11), RelayNode::new(12), RelayNode::new(13)];
        let batch_b = CohortSize::B32.as_usize();
        let class = CellClass::Small4KiB;
        let cohort_id = 88u32;

        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c1 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        let worker_seen: Arc<Mutex<Vec<(u64, Vec<Vec<u8>>)>>> = Arc::new(Mutex::new(Vec::new()));
        let seen_clone = worker_seen.clone();

        let conveyor = LiveTcpConveyor::start_with_config(
            relays,
            cohort_id,
            0,
            100,
            999,
            batch_b,
            class,
            ConveyorConfig {
                tick_mix_window: Duration::from_millis(30),
                ..Default::default()
            },
            move |tick_id, cells| {
                let mut payloads = Vec::new();
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                        let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]).unwrap();
                        let body = msg[SURB_ENVELOPE_LEN..].to_vec();
                        payloads.push(body.clone());
                        replies.push(
                            seal_reply_cell(surb, tick_id, cohort_id, class, &body).unwrap(),
                        );
                    }
                }
                seen_clone.lock().unwrap().push((tick_id, payloads));
                replies
            },
        )
        .unwrap();

        let mk_frame = |circuit: &ClientCircuit, tick: u64, label: &[u8]| {
            let (surb, state) = circuit.build_surb_envelope(tick);
            let mut body = surb.to_bytes().to_vec();
            body.extend_from_slice(label);
            let cell = pack_data_cell(class, &body).unwrap();
            (circuit.build_forward(tick, &cell), state)
        };

        // 1 & 2. Tick 10 across two concurrent TCP clients within the tick mixing window:
        //    - client0 sends `pkt_c0_t10`
        //    - client1 replays `pkt_c0_t10` alongside fresh `pkt_c1_t10`
        // R_1 MUST deduplicate the cross-connection same-tick replay, coalesce both honest senders
        // into ONE unified tick-10 flush at R_2, and serve both c0 and c1!
        let (pkt_c0_t10, state_c0_t10) = mk_frame(&c0, 10, b"c0-t10");
        let (pkt_c1_t10, state_c1_t10) = mk_frame(&c1, 10, b"c1-t10");
        let mut client0 = conveyor.connect().unwrap();
        let mut client1 = conveyor.connect().unwrap();
        let bar = Arc::new(Barrier::new(2));
        let bar1 = bar.clone();
        let pkt_c0_for_c1 = pkt_c0_t10.clone();
        let pkt_c1_for_c1 = pkt_c1_t10.clone();
        let h1 = thread::spawn(move || {
            bar1.wait();
            thread::sleep(Duration::from_millis(3));
            let r = client1
                .send_tick(10, &[pkt_c0_for_c1, pkt_c1_for_c1])
                .unwrap();
            (client1, r)
        });
        bar.wait();
        let rep1 = client0
            .send_tick(10, std::slice::from_ref(&pkt_c0_t10))
            .unwrap();
        let (mut client, rep2) = h1.join().unwrap();
        drop(client0);

        assert_eq!(rep1.len(), batch_b);
        assert_eq!(rep2.len(), batch_b);
        assert_eq!(conveyor.r1_replay_rejected_count.load(Ordering::Relaxed), 1);
        let got1: Vec<Vec<u8>> = rep1
            .iter()
            .filter_map(|b| {
                unpack_reply_cell(class, &c0.open_surb_reply(&state_c0_t10, b).ok()?).ok()?
            })
            .collect();
        assert_eq!(got1, vec![b"c0-t10".to_vec()]);
        let c1_matches: Vec<_> = rep2
            .iter()
            .filter_map(|b| {
                unpack_reply_cell(class, &c1.open_surb_reply(&state_c1_t10, b).ok()?).ok()?
            })
            .collect();
        assert_eq!(c1_matches, vec![b"c1-t10".to_vec()]);

        // Post-deadline submission for already-flushed tick 10 MUST be rejected as StaleTick
        // (preventing sub-batch trickle/splitting of a sealed tick!).
        assert_eq!(
            client.send_tick(10, &[pkt_c1_t10]).unwrap_err(),
            ConveyorError::StaleTick {
                tick: 10,
                current_tick: 10,
            }
        );

        // 3. Advance to tick 11: honest c0 succeeds.
        let (pkt_c0_t11, state_c0_t11) = mk_frame(&c0, 11, b"c0-t11");
        let rep3 = client.send_tick(11, &[pkt_c0_t11]).unwrap();
        let got3: Vec<_> = rep3
            .iter()
            .filter_map(|b| {
                unpack_reply_cell(class, &c0.open_surb_reply(&state_c0_t11, b).ok()?).ok()?
            })
            .collect();
        assert_eq!(got3, vec![b"c0-t11".to_vec()]);

        // 4. Stale tick replay (tick 10 < current_tick 11): MUST be rejected with StaleTick!
        let stale_err = client
            .send_tick(10, std::slice::from_ref(&pkt_c0_t10))
            .unwrap_err();
        assert_eq!(
            stale_err,
            ConveyorError::StaleTick {
                tick: 10,
                current_tick: 11,
            }
        );
        assert_eq!(
            conveyor.r1_stale_tick_rejected_count.load(Ordering::Relaxed),
            2
        );

        // 5. Connection remains cleanly usable after StaleTick rejection; smuggling old tick-10
        // packet inside a tick-12 batch drops the smuggled packet while serving honest c1!
        let (pkt_c1_t12, state_c1_t12) = mk_frame(&c1, 12, b"c1-t12");
        let rep4 = client.send_tick(12, &[pkt_c0_t10, pkt_c1_t12]).unwrap();
        assert_eq!(
            conveyor.r1_stale_tick_rejected_count.load(Ordering::Relaxed),
            3
        );
        let got4: Vec<_> = rep4
            .iter()
            .filter_map(|b| {
                unpack_reply_cell(class, &c1.open_surb_reply(&state_c1_t12, b).ok()?).ok()?
            })
            .collect();
        assert_eq!(got4, vec![b"c1-t12".to_vec()]);

        // Verify worker W received ONE unified mixed batch for tick 10 (containing both c0-t10 and
        // c1-t10 once each) rather than two 1-by-1 sub-batches, and NEVER saw c0-t10 twice!
        {
            let obs = worker_seen.lock().unwrap();
            assert_eq!(obs.len(), 3, "exactly 1 worker flush per tick (10, 11, 12)");
            assert_eq!(obs[0].0, 10);
            let mut t10_sorted = obs[0].1.clone();
            t10_sorted.sort();
            assert_eq!(
                t10_sorted,
                vec![b"c0-t10".to_vec(), b"c1-t10".to_vec()]
            );
            assert_eq!(obs[1], (11, vec![b"c0-t11".to_vec()]));
            assert_eq!(obs[2], (12, vec![b"c1-t12".to_vec()]));
        }

        drop(client);
        conveyor.shutdown();
    }

    #[test]
    fn live_tcp_conveyor_survives_hostile_malformed_packets_at_r1_r2_and_r3_without_panic() {
        let class = CellClass::Small4KiB;
        let batch_b = CohortSize::B32.as_usize();
        let cohort_id = 55u32;

        // Phase A: Hostile raw TCP garbage + malformed packets at R_1, R_2 (r1_corrupt_slot),
        // R_3 (r2_corrupt_slot bit-flip), AND forged SURB-AHDR on the return path!
        {
            let relays = [RelayNode::new(21), RelayNode::new(22), RelayNode::new(23)];
            let circuits: Vec<ClientCircuit> = (0..18)
                .map(|_| ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap())
                .collect();

            let conveyor = LiveTcpConveyor::start(
                relays,
                cohort_id,
                0,
                100,
                999,
                batch_b,
                class,
                ConveyorFaults {
                    r1_flip_slot: None,
                    r1_corrupt_slot: Some(4),
                    r2_corrupt_slot: Some(0),
                    r2_corrupt_random: false,
                },
                move |tick_id, cells| {
                    let mut replies = Vec::new();
                    for cell in cells {
                        if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                            if msg.len() >= SURB_ENVELOPE_LEN {
                                if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN])
                                {
                                    let body = &msg[SURB_ENVELOPE_LEN..];
                                    if let Ok(bpkt) =
                                        seal_reply_cell(surb, tick_id, cohort_id, class, body)
                                    {
                                        replies.push(bpkt);
                                    }
                                }
                            }
                        }
                    }
                    replies
                },
            )
            .unwrap();

            // 1. Blast truncated random bytes on a raw TCP connection to R_1 -> must NOT panic or kill R_1!
            {
                let mut hostile = TcpStream::connect(conveyor.entry_addr).unwrap();
                let mut garbage = [0u8; 73];
                OsRng.fill_bytes(&mut garbage);
                let _ = hostile.write_all(&garbage);
            }
            // 2. Blast absurd incoming_count = u32::MAX to R_1 -> must NOT OOM panic!
            {
                let mut hostile = TcpStream::connect(conveyor.entry_addr).unwrap();
                let _ = hostile.write_all(&1u64.to_le_bytes());
                let _ = hostile.write_all(&u32::MAX.to_le_bytes());
            }

            // 3. Honest cohort connects AFTER hostile raw blasts and shares tick 1 with:
            //    - 2 completely random garbage ForwardPackets (dropped by R_1),
            //    - 1 bit-flipped ForwardPacket (dropped by R_1),
            //    - 1 honest packet carrying a forged/garbage SURB-AHDR (triggers R_3 backward recovery!),
            //    - 16 honest cohort packets (slot 4 gets random-corrupted between R_1->R_2, and
            //      shuffled slot 0 gets bit-flipped between R_2->R_3!).
            let mut client = conveyor.connect().unwrap();
            let mut frames = Vec::new();
            let mut honest_states = Vec::new();

            // Two random garbage packets aimed at R_1.
            for _ in 0..2 {
                let mut iv = [0u8; 12];
                let mut ahdr = [0u8; crate::hornet::FWD_AHDR_LEN];
                let mut payload = vec![0u8; class.payload_bytes()];
                OsRng.fill_bytes(&mut iv);
                OsRng.fill_bytes(&mut ahdr);
                OsRng.fill_bytes(&mut payload);
                frames.push(ForwardPacket {
                    tick_id: 1,
                    cohort_id,
                    iv,
                    ahdr,
                    payload,
                });
            }
            // One bit-flipped packet aimed at R_1.
            let mut flipped_r1 =
                circuits[16].build_forward(1, &pack_data_cell(class, b"flipped-r1").unwrap());
            flipped_r1.ahdr[0] ^= 0xFF;
            frames.push(flipped_r1);

            // One valid forward packet with a garbage SURB-AHDR to exercise R_3's backward error path.
            {
                let mut bad_surb = [0u8; SURB_ENVELOPE_LEN];
                OsRng.fill_bytes(&mut bad_surb);
                let mut msg = bad_surb.to_vec();
                msg.extend_from_slice(b"forged-surb");
                let cell = pack_data_cell(class, &msg).unwrap();
                frames.push(circuits[17].build_forward(1, &cell));
            }

            // 16 honest packets (frames[4] will be hit by r1_corrupt_slot = Some(4)!).
            for slot in 0..16usize {
                let (surb, state) = circuits[slot].build_surb_envelope(1);
                let mut body = surb.to_bytes().to_vec();
                body.extend_from_slice(format!("honest-t1-{slot}").as_bytes());
                let cell = pack_data_cell(class, &body).unwrap();
                frames.push(circuits[slot].build_forward(1, &cell));
                honest_states.push((slot, state));
            }

            let rep1 = client.send_tick(1, &frames).unwrap();
            assert_eq!(rep1.len(), batch_b);
            for bwd in &rep1 {
                assert_eq!(bwd.payload.len(), class.payload_bytes());
                assert_eq!(bwd.to_wire().len(), class.backward_wire_bytes());
            }
            assert!(
                conveyor.r1_drop_count.load(Ordering::Relaxed) >= 3,
                "R_1 must drop random/flipped frames without panicking"
            );
            assert!(
                conveyor.r2_tamper_count.load(Ordering::Relaxed) >= 1,
                "R_2 must reject corrupted R_1->R_2 frame without panicking"
            );
            assert!(
                conveyor.r3_drop_count.load(Ordering::Relaxed) >= 1,
                "R_3 must drop corrupted R_2->R_3 frame and substitute cover without panicking"
            );

            // At most 2 of the 16 honest slots were corrupted (1 by r1_corrupt_slot, at most 1 by r2_corrupt_slot).
            let mut recovered_t1 = 0usize;
            for (slot, state) in &honest_states {
                let got: Vec<Vec<u8>> = rep1
                    .iter()
                    .filter_map(|b| {
                        unpack_reply_cell(class, &circuits[*slot].open_surb_reply(state, b).ok()?)
                            .ok()?
                    })
                    .collect();
                if !got.is_empty() {
                    assert_eq!(got, vec![format!("honest-t1-{slot}").into_bytes()]);
                    recovered_t1 += 1;
                }
            }
            assert!(
                recovered_t1 >= 14,
                "honest cohort members must keep receiving service despite hostile corruption (got {recovered_t1}/16)"
            );

            // Tick 2: verify continuous service on subsequent ticks after all 3 relays survived faults!
            let mut t2_frames = Vec::new();
            let mut t2_states = Vec::new();
            for slot in 0..12usize {
                let (surb, state) = circuits[slot].build_surb_envelope(2);
                let mut body = surb.to_bytes().to_vec();
                body.extend_from_slice(format!("honest-t2-{slot}").as_bytes());
                let cell = pack_data_cell(class, &body).unwrap();
                t2_frames.push(circuits[slot].build_forward(2, &cell));
                t2_states.push((slot, state));
            }
            let rep2 = client.send_tick(2, &t2_frames).unwrap();
            assert_eq!(rep2.len(), batch_b);
            let mut recovered_t2 = 0usize;
            for (slot, state) in &t2_states {
                let got: Vec<Vec<u8>> = rep2
                    .iter()
                    .filter_map(|b| {
                        unpack_reply_cell(class, &circuits[*slot].open_surb_reply(state, b).ok()?)
                            .ok()?
                    })
                    .collect();
                if !got.is_empty() {
                    assert_eq!(got, vec![format!("honest-t2-{slot}").into_bytes()]);
                    recovered_t2 += 1;
                }
            }
            assert!(
                recovered_t2 >= 10,
                "continuous service on tick 2 must remain intact (got {recovered_t2}/12)"
            );

            drop(client);
            conveyor.shutdown();
        }

        // Phase B: Full random wire overwrite directly into R_3 (r2_corrupt_random = true) across 3 ticks!
        {
            let relays = [RelayNode::new(31), RelayNode::new(32), RelayNode::new(33)];
            let circuits: Vec<ClientCircuit> = (0..10)
                .map(|_| ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap())
                .collect();

            let conveyor = LiveTcpConveyor::start(
                relays,
                cohort_id,
                0,
                100,
                999,
                batch_b,
                class,
                ConveyorFaults {
                    r1_flip_slot: None,
                    r1_corrupt_slot: None,
                    r2_corrupt_slot: Some(0),
                    r2_corrupt_random: true,
                },
                move |tick_id, cells| {
                    let mut replies = Vec::new();
                    for cell in cells {
                        if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                            if msg.len() >= SURB_ENVELOPE_LEN {
                                if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN])
                                {
                                    if let Ok(bpkt) = seal_reply_cell(
                                        surb,
                                        tick_id,
                                        cohort_id,
                                        class,
                                        &msg[SURB_ENVELOPE_LEN..],
                                    ) {
                                        replies.push(bpkt);
                                    }
                                }
                            }
                        }
                    }
                    replies
                },
            )
            .unwrap();

            let mut client = conveyor.connect().unwrap();
            for tick in 1..=3u64 {
                let mut frames = Vec::new();
                let mut states = Vec::new();
                for slot in 0..10usize {
                    let (surb, state) = circuits[slot].build_surb_envelope(tick);
                    let mut body = surb.to_bytes().to_vec();
                    body.extend_from_slice(format!("phase-b-t{tick}-s{slot}").as_bytes());
                    let cell = pack_data_cell(class, &body).unwrap();
                    frames.push(circuits[slot].build_forward(tick, &cell));
                    states.push((slot, state));
                }
                let rep = client.send_tick(tick, &frames).unwrap();
                assert_eq!(rep.len(), batch_b);
                let mut ok = 0usize;
                for (slot, state) in &states {
                    let got: Vec<Vec<u8>> = rep
                        .iter()
                        .filter_map(|b| {
                            unpack_reply_cell(class, &circuits[*slot].open_surb_reply(state, b).ok()?)
                                .ok()?
                        })
                        .collect();
                    if !got.is_empty() {
                        assert_eq!(got, vec![format!("phase-b-t{tick}-s{slot}").into_bytes()]);
                        ok += 1;
                    }
                }
                assert!(
                    ok >= 9,
                    "R_3 random corruption on 1 slot must leave >=9/10 honest clients served (tick {tick}: {ok})"
                );
            }
            assert_eq!(conveyor.r3_drop_count.load(Ordering::Relaxed), 3);

            drop(client);
            conveyor.shutdown();
        }
    }

    #[test]
    fn epoch_locked_pacer_pads_remaining_ticks_with_cover_and_closes_at_t_end() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let circuit = ClientCircuit::setup(&relays, 999, 11, 5, 10).unwrap();
        let mut pacer = EpochLockedPacer::new(circuit, CellClass::Small4KiB);
        let p0 = pacer.emit_tick(Some(b"turn-1")).unwrap();
        let p1 = pacer.emit_tick(None).unwrap();
        assert_eq!((p0.tick_id, p1.tick_id), (5, 6));
        let drained = pacer.drain_epoch_with_cover();
        assert_eq!(drained.len(), 3); // ticks 7, 8, 9
        assert_eq!(pacer.counts(), (1, 4));
        assert!(matches!(
            pacer.emit_tick(None),
            Err(ConveyorError::EpochClosed { tick: 10, t_end: 10 })
        ));
    }

    #[test]
    fn sticky_cohort_guard_rejects_non_monotonic_epoch_churn_bypass() {
        let mk_id = |i: u32| *blake3::hash(&i.to_le_bytes()).as_bytes();
        let initial: BTreeSet<[u8; 32]> = (0..64u32).map(mk_id).collect();
        let mut guard =
            StickyCohortGuard::new(1, CohortSize::B64, MAX_STICKY_CHURN, 5, initial.clone())
                .unwrap();

        let mut next = initial.clone();
        next.remove(&mk_id(0));
        next.insert(mk_id(1000));
        assert_eq!(
            guard.advance_epoch(5, next.clone()),
            Err(ConveyorError::NonMonotonicEpoch { next: 5, current: 5 })
        );
        assert_eq!(
            guard.advance_epoch(4, next.clone()),
            Err(ConveyorError::NonMonotonicEpoch { next: 4, current: 5 })
        );
        assert!(guard.advance_epoch(6, next).is_ok());
    }

    /// A fully authentic packet from a client that set up its own circuit for the cohort, stamped
    /// far ahead of the relay-local clock, must not advance the entry relay's tick and lock the rest
    /// of the cohort out with `StaleTick`.
    #[test]
    fn authenticated_far_future_tick_cannot_lock_out_cohort() {
        let relays = [RelayNode::new(41), RelayNode::new(42), RelayNode::new(43)];
        let class = CellClass::Small4KiB;
        let cohort_id = 77u32;
        let attacker = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let honest = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        let clock = ManualTickClock::new(5);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), 32, class, clock.clock());

        let mut far = attacker.build_forward(99, &pack_data_cell(class, b"far").unwrap());
        assert_eq!(
            entry.ingest_packet(&mut far),
            Err(ConveyorError::FutureTick { tick: 99, now: 5 })
        );
        let far_batch = attacker.build_forward(99, &pack_data_cell(class, b"far").unwrap());
        assert_eq!(
            entry.process_batch(99, vec![far_batch]),
            Err(ConveyorError::FutureTick { tick: 99, now: 5 })
        );
        assert_eq!(entry.current_tick_id(), None, "future tick must not move the entry clock");

        let honest_t5 = honest.build_forward(5, &pack_data_cell(class, b"h5").unwrap());
        assert_eq!(entry.process_batch(5, vec![honest_t5]).unwrap().len(), 1);
        assert_eq!(entry.current_tick_id(), Some(5));

        // The lead window admits the next scheduled tick.
        clock.advance_to(6);
        let honest_t6 = honest.build_forward(6, &pack_data_cell(class, b"h6").unwrap());
        assert_eq!(entry.process_batch(6, vec![honest_t6]).unwrap().len(), 1);
        assert_eq!(entry.future_tick_rejected(), 2);

        // Same attack over the live TCP conveyor driven by an external schedule clock.
        let schedule = ManualTickClock::new(1);
        let conveyor = LiveTcpConveyor::start_with_clock(
            relays,
            cohort_id,
            0,
            100,
            999,
            CohortSize::B32.as_usize(),
            class,
            ConveyorFaults::default(),
            schedule.clock(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                        if msg.len() >= SURB_ENVELOPE_LEN {
                            if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) {
                                let body = msg[SURB_ENVELOPE_LEN..].to_vec();
                                if let Ok(bpkt) = seal_reply_cell(surb, tick_id, cohort_id, class, &body) {
                                    replies.push(bpkt);
                                }
                            }
                        }
                    }
                }
                replies
            },
        )
        .unwrap();
        let mut att = conveyor.connect().unwrap();
        let far_live = attacker.build_forward(90, &pack_data_cell(class, b"far").unwrap());
        assert_eq!(att.send_tick(90, &[far_live]).unwrap().len(), CohortSize::B32.as_usize());
        drop(att);

        let mut cli = conveyor.connect().unwrap();
        let (surb, state) = honest.build_surb_envelope(1);
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"served-at-t1");
        let pkt = honest.build_forward(1, &pack_data_cell(class, &body).unwrap());
        let rep = cli.send_tick(1, &[pkt]).expect("honest tick-1 batch must not be StaleTick");
        let got: Vec<Vec<u8>> = rep
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &honest.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(got, vec![b"served-at-t1".to_vec()]);
        drop(cli);
        conveyor.shutdown();
    }

    #[test]
    fn forged_future_tick_packet_and_empty_batch_cannot_lock_out_conveyor() {
        let relays = [RelayNode::new(31), RelayNode::new(32), RelayNode::new(33)];
        let class = CellClass::Small4KiB;
        let cohort_id = 91u32;
        let batch_b = CohortSize::B32.as_usize();
        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        // 1. Unit level: forged u64::MAX packet MUST NOT poison ConveyorEntryBatcher.
        let clock = ManualTickClock::new(1);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), batch_b, class, clock.clock());
        let mut honest_t1 = c0.build_forward(1, &pack_data_cell(class, b"honest-1").unwrap());
        entry.ingest_packet(&mut honest_t1).unwrap();
        assert_eq!(entry.current_tick_id(), Some(1));

        let mut forged = c0.build_forward(2, &pack_data_cell(class, b"forged").unwrap());
        forged.tick_id = u64::MAX;
        assert!(entry.ingest_packet(&mut forged).is_err());
        assert_eq!(entry.current_tick_id(), Some(1), "forged future packet must not advance clock");
        assert_eq!(entry.seen_in_current_tick(), 1, "forged future packet must not wipe tick_seen");

        let mut forged_batch_pkt = c0.build_forward(99, &pack_data_cell(class, b"bad").unwrap());
        forged_batch_pkt.ahdr[0] ^= 0xFF;
        assert_eq!(
            entry.process_batch(99, vec![forged_batch_pkt]),
            Err(ConveyorError::FutureTick { tick: 99, now: 1 })
        );
        assert_eq!(entry.current_tick_id(), Some(1), "all-forged future batch must not advance clock");

        // 2. Live TCP conveyor: unauthenticated TCP attacker blasts (tick=99, count=0) AND
        //    (tick=99, count=1, [random garbage]); honest clients on ticks 2..4 MUST still succeed!
        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            0,
            100,
            999,
            batch_b,
            class,
            ConveyorFaults::default(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                        if msg.len() >= SURB_ENVELOPE_LEN {
                            if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) {
                                let body = &msg[SURB_ENVELOPE_LEN..];
                                if let Ok(bpkt) = seal_reply_cell(surb, tick_id, cohort_id, class, body) {
                                    replies.push(bpkt);
                                }
                            }
                        }
                    }
                }
                replies
            },
        )
        .unwrap();

        let mut attacker = conveyor.connect().unwrap();
        // Attack A: empty batch claiming end-of-epoch tick 99.
        let rep_empty = attacker.send_tick(99, &[]).unwrap();
        assert_eq!(rep_empty.len(), batch_b);
        // Attack B: forged random frame claiming end-of-epoch tick 99.
        let mut garbage_pkt = c0.build_forward(99, &pack_data_cell(class, b"forged").unwrap());
        garbage_pkt.ahdr[0] ^= 0x55;
        let rep_forged = attacker.send_tick(99, &[garbage_pkt]).unwrap();
        assert_eq!(rep_forged.len(), batch_b);
        drop(attacker);

        // Honest client MUST still get served at tick 2 without StaleTick lockout!
        let mut honest = conveyor.connect().unwrap();
        let (surb, state) = c0.build_surb_envelope(2);
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"alive-at-t2");
        let pkt = c0.build_forward(2, &pack_data_cell(class, &body).unwrap());
        let rep = honest.send_tick(2, &[pkt]).unwrap();
        let got: Vec<Vec<u8>> = rep
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &c0.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(got, vec![b"alive-at-t2".to_vec()]);
        drop(honest);
        conveyor.shutdown();
    }

    #[test]
    fn live_tcp_conveyor_rejects_replayed_and_wrong_tick_backward_surbs() {
        let relays = [RelayNode::new(41), RelayNode::new(42), RelayNode::new(43)];
        let class = CellClass::Small4KiB;
        let cohort_id = 92u32;
        let batch_b = CohortSize::B32.as_usize();
        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        // Compromised worker replays the victim's SURB 3 times in the same tick AND injects one
        // backward packet claiming a wrong tick_id!
        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            0,
            100,
            999,
            batch_b,
            class,
            ConveyorFaults::default(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) = unpack_cell(class, &cell) {
                        if msg.len() >= SURB_ENVELOPE_LEN {
                            if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) {
                                let body = &msg[SURB_ENVELOPE_LEN..];
                                if let Ok(bpkt) = seal_reply_cell(surb, tick_id, cohort_id, class, body) {
                                    // Replay the exact same SURB 3 times!
                                    replies.push(bpkt.clone());
                                    replies.push(bpkt.clone());
                                    replies.push(bpkt.clone());
                                    // Also smuggle a wrong-tick backward packet!
                                    let mut wrong_tick = bpkt;
                                    wrong_tick.tick_id = tick_id + 1;
                                    replies.push(wrong_tick);
                                }
                            }
                        }
                    }
                }
                replies
            },
        )
        .unwrap();

        let mut client = conveyor.connect().unwrap();
        let (surb, state) = c0.build_surb_envelope(5);
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"once-only");
        let pkt = c0.build_forward(5, &pack_data_cell(class, &body).unwrap());
        let replies = client.send_tick(5, &[pkt]).unwrap();
        assert_eq!(replies.len(), batch_b);
        assert!(
            conveyor.r3_drop_count.load(Ordering::Relaxed) >= 3,
            "R_3 must drop the 2 replayed SURBs and 1 wrong-tick SURB"
        );
        let got: Vec<Vec<u8>> = replies
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &c0.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(got, vec![b"once-only".to_vec()], "client must see victim SURB reply at most once");
        drop(client);
        conveyor.shutdown();
    }

    /// Concurrent senders arriving at `R_1` within the same `tick_mix_window` MUST be coalesced,
    /// cover-padded to `B`, and Fisher-Yates shuffled together in ONE unified cohort batch per tick
    /// (breaking arrival order even when Sender 0 consistently arrives ahead of Senders 1..3).
    #[test]
    fn live_tcp_conveyor_coalesces_concurrent_senders_into_unified_shuffled_tick_batches() {
        let relays = [RelayNode::new(71), RelayNode::new(72), RelayNode::new(73)];
        let class = CellClass::Small4KiB;
        let cohort_id = 104u32;
        let batch_b = CohortSize::B32.as_usize();
        let num_senders = 4usize;
        let num_ticks = 12u64;

        let circuits: Vec<ClientCircuit> = (0..num_senders)
            .map(|_| ClientCircuit::setup(&relays, 999, cohort_id, 0, 200).unwrap())
            .collect();

        // Record `(tick_id, total_cells, [(slot_in_batch, sender_id)])` at exit worker W.
        type BatchObs = (u64, usize, Vec<(usize, u8)>);
        let worker_obs: Arc<Mutex<Vec<BatchObs>>> = Arc::new(Mutex::new(Vec::new()));
        let obs_clone = worker_obs.clone();

        let conveyor = LiveTcpConveyor::start_with_config(
            relays,
            cohort_id,
            0,
            200,
            999,
            batch_b,
            class,
            ConveyorConfig {
                tick_mix_window: Duration::from_millis(25),
                ..Default::default()
            },
            move |tick_id, cells| {
                let mut real_positions = Vec::new();
                let mut replies = Vec::new();
                for (slot_idx, cell) in cells.iter().enumerate() {
                    if let Ok(Some(msg)) = unpack_cell(class, cell) {
                        let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]).unwrap();
                        let body = &msg[SURB_ENVELOPE_LEN..];
                        real_positions.push((slot_idx, body[0]));
                        let mut ack = b"ACK:".to_vec();
                        ack.extend_from_slice(body);
                        replies.push(
                            seal_reply_cell(surb, tick_id, cohort_id, class, &ack).unwrap(),
                        );
                    }
                }
                obs_clone
                    .lock()
                    .unwrap()
                    .push((tick_id, cells.len(), real_positions));
                replies
            },
        )
        .unwrap();

        let barrier = Arc::new(Barrier::new(num_senders));
        let mut sender_threads = Vec::with_capacity(num_senders);
        for (sender_idx, circuit) in circuits.into_iter().enumerate() {
            let mut cli = conveyor.connect().unwrap();
            let bar = barrier.clone();
            sender_threads.push(thread::spawn(move || {
                for tick in 1..=num_ticks {
                    bar.wait();
                    // Sender 0 always arrives first on TCP; Senders 1..3 arrive 2 ms later inside
                    // the 25 ms tick window so unshuffled ingress order is always [0, 1..3].
                    if sender_idx > 0 {
                        thread::sleep(Duration::from_millis(2));
                    }
                    let tag = [sender_idx as u8, tick as u8];
                    let (surb, state) = circuit.build_surb_envelope(tick);
                    let mut body = surb.to_bytes().to_vec();
                    body.extend_from_slice(&tag);
                    let pkt = circuit.build_forward(tick, &pack_data_cell(class, &body).unwrap());
                    let (replies, wire_bytes) = cli.send_tick_measured(tick, &[pkt]).unwrap();
                    assert_eq!(replies.len(), batch_b);
                    assert_eq!(wire_bytes, 4 + batch_b * (4 + class.backward_wire_bytes()));
                    let opened: Vec<Vec<u8>> = replies
                        .iter()
                        .filter_map(|b| {
                            unpack_reply_cell(class, &circuit.open_surb_reply(&state, b).ok()?)
                                .ok()?
                        })
                        .collect();
                    let mut want = b"ACK:".to_vec();
                    want.extend_from_slice(&tag);
                    assert_eq!(opened, vec![want]);
                }
            }));
        }
        for th in sender_threads {
            th.join().unwrap();
        }
        conveyor.shutdown();

        let obs = worker_obs.lock().unwrap();
        assert_eq!(
            obs.len(),
            num_ticks as usize,
            "48 concurrent client submissions across 12 ticks must coalesce into 12 unified tick batches"
        );
        let mut sender0_not_first = 0usize;
        let mut max_slot_seen = 0usize;
        for (i, (tick_id, total_cells, real_positions)) in obs.iter().enumerate() {
            assert_eq!(*tick_id, (i + 1) as u64);
            assert_eq!(*total_cells, batch_b);
            assert_eq!(
                real_positions.len(),
                num_senders,
                "all 4 concurrent senders must be mixed together in tick {tick_id}"
            );
            let mut ids: Vec<u8> = real_positions.iter().map(|&(_, s)| s).collect();
            if ids[0] != 0 {
                sender0_not_first += 1;
            }
            for &(slot, _) in real_positions {
                max_slot_seen = max_slot_seen.max(slot);
            }
            ids.sort_unstable();
            assert_eq!(ids, vec![0, 1, 2, 3]);
        }
        // Under uniform Fisher-Yates over 4 senders across 12 independent ticks, P(sender 0 is
        // always first in all 12 ticks) = (1/4)^12 = 2^-24, and P(all 48 real cells land in 0..4)
        // is < 2^-100.
        assert!(
            sender0_not_first > 0,
            "Fisher-Yates shuffle must break Sender 0's head-start arrival ordering"
        );
        assert!(
            max_slot_seen >= num_senders,
            "real cells must be permuted across cover slots 0..B, not clustered in 0..num_senders"
        );
    }

    /// `ConveyorMiddleBatcher` accumulates multiple ingress sub-batches during an open tick and
    /// permanently seals `tick_id` on `flush_tick`, refusing any second sub-batch/flush for the
    /// same `tick_id` so a compromised `R_1` cannot split a cohort tick into 1-by-1 sub-batches.
    #[test]
    fn middle_batcher_accumulates_subbatches_and_seals_flushed_tick_against_r1_splitting() {
        let relays = [RelayNode::new(81), RelayNode::new(82), RelayNode::new(83)];
        let class = CellClass::Small4KiB;
        let c0 = ClientCircuit::setup(&relays, 999, 7, 0, 100).unwrap();
        let c1 = ClientCircuit::setup(&relays, 999, 7, 0, 100).unwrap();
        let c2 = ClientCircuit::setup(&relays, 999, 7, 0, 100).unwrap();
        let pool = CoverCircuitPool::provision(&relays[2], 7, 0, 100, 999, 16, class).unwrap();
        let mut batcher = ConveyorMiddleBatcher::new(relays[1].clone(), 8, pool);

        let mut r1_seen = TickDedupSet::with_capacity(8);
        let unwrap_r1 = |c: &ClientCircuit, msg: &[u8], seen: &mut TickDedupSet| {
            let mut pkt = c.build_forward(5, &pack_data_cell(class, msg).unwrap());
            relays[0].process_forward_in_place(&mut pkt, seen).unwrap();
            pkt
        };

        // Sub-batch 1 and Sub-batch 2 for open tick 5 both accumulate before flush.
        batcher.begin_batch(5).unwrap();
        batcher.ingest(unwrap_r1(&c0, b"m0", &mut r1_seen)).unwrap();
        batcher.begin_batch(5).unwrap();
        batcher.ingest(unwrap_r1(&c1, b"m1", &mut r1_seen)).unwrap();
        assert_eq!(batcher.accepted_len(), 2);

        let (frames, stats) = batcher.flush_tick(5).unwrap();
        assert_eq!(frames.len(), 8);
        assert_eq!((stats.real_accepted, stats.cover_injected), (2, 6));
        assert_eq!(batcher.last_flushed_tick(), Some(5));

        // Compromised R_1 tries to trickle c2's tick-5 frame in a second tick-5 flush: REJECTED!
        let split_pkt = unwrap_r1(&c2, b"m2-split", &mut r1_seen);
        assert_eq!(
            batcher.begin_batch(5),
            Err(ConveyorError::StaleTick {
                tick: 5,
                current_tick: 5,
            })
        );
        assert!(batcher.ingest(split_pkt).is_err());
        assert_eq!(
            batcher.flush_tick(5),
            Err(ConveyorError::StaleTick {
                tick: 5,
                current_tick: 5,
            })
        );
    }
}
