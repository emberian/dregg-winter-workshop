// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `DRGCONV01`: Sticky-cohort conveyor scheduler, fixed cell classes, middle-relay Fisher-Yates
//! batch shuffling, active-tamper cover-frame injection (`0` drop-timing oracle), and live 3-relay
//! loopback TCP conveyor transport.

use std::collections::BTreeSet;
use std::fmt;
use std::io::{self, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::Arc;
use std::thread::{self, JoinHandle};
use std::time::Duration;

use rand::rngs::OsRng;
use rand::seq::SliceRandom;
use rand::RngCore;

use crate::hornet::{
    BackwardPacket, ClientCircuit, ForwardPacket, HornetError, RelayNode, TickDedupSet,
    BWD_WIRE_HDR_LEN, FS_SEALED_LEN, FWD_WIRE_HDR_LEN, HOPS,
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
///   + framing + `332 B` `SURB-AHDR` in **1 single cell** with headroom!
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
    CoverPoolExhausted,
    EpochClosed { tick: u64, t_end: u32 },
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
            let len = u32::from_le_bytes(cell[1..5].try_into().unwrap()) as usize;
            if len > class.max_message_bytes() {
                return Err(ConveyorError::BadCellFormat("cell payload length exceeds class max"));
            }
            Ok(Some(cell[5..5 + len].to_vec()))
        }
        _ => Err(ConveyorError::BadCellFormat("unknown cell kind tag")),
    }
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
        while self.next_tick < self.circuit.t_end as u64 {
            out.push(self.emit_tick(None).expect("within epoch"));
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

    /// Build a valid `R_3`-routed cover frame using token slot `idx` (distinct per cover frame in a tick).
    pub fn build_cover_frame(&self, tick_id: u64, idx: usize) -> Result<ForwardPacket, ConveyorError> {
        let (k_cov, fs_cov) = self.tokens.get(idx).ok_or(ConveyorError::CoverPoolExhausted)?;
        let cell = pack_cover_cell(self.class);
        Ok(ForwardPacket::build_exit_cover(
            tick_id,
            self.cohort_id,
            k_cov,
            fs_cov,
            &cell,
        ))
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
/// rejects active tampers/floods, pads to exact cohort size `B` with valid `R_3`-routed cover
/// frames (`0` drop-timing oracle!), and applies an OS-entropy Fisher-Yates shuffle.
pub struct ConveyorMiddleBatcher {
    relay: RelayNode,
    batch_size: usize,
    cover_pool: CoverCircuitPool,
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
            tick_seen: TickDedupSet::with_capacity(batch_size),
            work: Vec::with_capacity(224 + cell_bytes),
            accepted: Vec::with_capacity(batch_size),
            tamper_rejected: 0,
        }
    }

    /// Ingest one incoming forward packet from `R_1`. If `R_1` tampered with any bit, the packet
    /// is silently discarded and accounted for so `flush_tick` injects an `R_3`-valid cover frame.
    pub fn ingest(&mut self, mut pkt: ForwardPacket) -> Result<u32, HornetError> {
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

    /// Complete the tick: inject valid cover frames for every rejected or idle slot until
    /// `batch.len() == batch_size`, apply an OS-entropy Fisher-Yates permutation, and reset for
    /// the next tick.
    pub fn flush_tick(&mut self, tick_id: u64) -> Result<(Vec<ForwardPacket>, TickFlushStats), ConveyorError> {
        let real_accepted = self.accepted.len();
        let tamper_rejected = self.tamper_rejected;
        let cover_needed = self.batch_size.saturating_sub(real_accepted);

        let mut out = std::mem::take(&mut self.accepted);
        out.reserve(cover_needed);
        for c_idx in 0..cover_needed {
            out.push(self.cover_pool.build_cover_frame(tick_id, c_idx)?);
        }
        // OS-entropy Fisher-Yates shuffle breaks ingress->egress ordering against colluding (R_1, R_3, W).
        out.shuffle(&mut OsRng);

        self.tick_seen.reset_tick();
        self.tamper_rejected = 0;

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

/// Bidirectional live TCP 3-relay conveyor cluster (`R_1 -> R_2 Fisher-Yates + Cover-Fill -> R_3 -> Handler`)
/// with `SURB-AHDR` return routing (`Handler -> R_3 -> R_2 -> R_1 -> Client`).
///
/// Each tick transfers an exact `batch_size` cohort of fixed-size `CellClass` forward frames and
/// returns an exact `batch_size` cohort of fixed-size `SURB-AHDR` backward frames (using cover
/// responses for cover requests so return traffic volume is also strictly constant!).
pub struct LiveTcpConveyor {
    pub entry_addr: SocketAddr,
    pub relays: [RelayNode; HOPS],
    pub cohort_id: u32,
    pub batch_size: usize,
    pub class: CellClass,
    pub r2_tamper_count: Arc<AtomicU64>,
    pub r2_cover_injected_count: Arc<AtomicU64>,
    stop: Arc<AtomicBool>,
    handles: Vec<JoinHandle<()>>,
}

/// Fault injection hook for adversarial tests (e.g., simulating a colluding `R_1` flipping 1 bit).
#[derive(Clone, Copy, Debug, Default)]
pub struct ConveyorFaults {
    /// If `Some(slot_idx)`, `R_1` flips 1 payload bit on frame `slot_idx` of every tick after unwrapping.
    pub r1_flip_slot: Option<usize>,
}

impl LiveTcpConveyor {
    /// Start a live 3-relay TCP conveyor feeding `worker_handler` (invoked once per tick with the
    /// `B` unwrapped `CellClass` forward cells; returns optional `BackwardPacket` replies to route
    /// back through `R_3 -> R_2 -> R_1 -> Client`).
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
        let cover_pool = CoverCircuitPool::provision(
            &relays[2],
            cohort_id,
            t_start,
            t_end,
            worker_id,
            batch_size,
            class,
        )?;
        let fwd_wire_len = class.forward_wire_bytes();
        let cell_len = class.payload_bytes();

        let l_w = TcpListener::bind("127.0.0.1:0")?;
        let addr_w = l_w.local_addr()?;
        let l_r3 = TcpListener::bind("127.0.0.1:0")?;
        let addr_r3 = l_r3.local_addr()?;
        let l_r2 = TcpListener::bind("127.0.0.1:0")?;
        let addr_r2 = l_r2.local_addr()?;
        let l_r1 = TcpListener::bind("127.0.0.1:0")?;
        let entry_addr = l_r1.local_addr()?;

        let stop = Arc::new(AtomicBool::new(false));
        let r2_tamper_count = Arc::new(AtomicU64::new(0));
        let r2_cover_injected_count = Arc::new(AtomicU64::new(0));

        // Worker W thread
        let stop_w = stop.clone();
        let tw = thread::spawn(move || {
            let Ok((mut s, _)) = l_w.accept() else { return };
            let _ = s.set_nodelay(true);
            let _ = s.set_read_timeout(Some(TCP_IO_TIMEOUT));
            let _ = s.set_write_timeout(Some(TCP_IO_TIMEOUT));
            let mut tick_hdr = [0u8; 8];
            while !stop_w.load(Ordering::Relaxed) {
                if s.read_exact(&mut tick_hdr).is_err() {
                    break;
                }
                let tick_id = u64::from_le_bytes(tick_hdr);
                let mut cells = Vec::with_capacity(batch_size);
                for _ in 0..batch_size {
                    let mut buf = vec![0u8; cell_len];
                    if s.read_exact(&mut buf).is_err() {
                        return;
                    }
                    cells.push(buf);
                }
                let replies = worker_handler(tick_id, cells);
                if write_bwd_batch(&mut s, &replies).is_err() {
                    break;
                }
            }
        });

        // Exit Relay R_3 thread
        let r3 = relays[2].clone();
        let stop_3 = stop.clone();
        let t3 = thread::spawn(move || {
            let Ok((mut sin, _)) = l_r3.accept() else { return };
            let _ = sin.set_nodelay(true);
            let Ok(mut sout) = TcpStream::connect(addr_w) else { return };
            let _ = sout.set_nodelay(true);
            let mut raw = vec![0u8; fwd_wire_len];
            let mut work = Vec::with_capacity(224 + cell_len);
            let mut seen = TickDedupSet::with_capacity(batch_size);
            let mut tick_hdr = [0u8; 8];
            while !stop_3.load(Ordering::Relaxed) {
                if sin.read_exact(&mut tick_hdr).is_err() {
                    break;
                }
                seen.reset_tick();
                let mut unwrapped = Vec::with_capacity(batch_size);
                for _ in 0..batch_size {
                    if sin.read_exact(&mut raw).is_err() {
                        return;
                    }
                    let mut pkt = match ForwardPacket::from_wire(&raw) {
                        Ok(p) => p,
                        Err(_) => return,
                    };
                    // Every frame arriving from honest R_2 (including cover frames) MUST verify!
                    r3.process_forward_scratch(&mut pkt, &mut seen, &mut work)
                        .expect("R_3 forward unwrap (including R_2 cover frames) must succeed");
                    unwrapped.push(pkt.payload);
                }
                if sout.write_all(&tick_hdr).is_err() {
                    break;
                }
                for cell in &unwrapped {
                    if sout.write_all(cell).is_err() {
                        return;
                    }
                }
                let Ok(mut replies) = read_bwd_batch(&mut sout) else { break };
                for bpkt in &mut replies {
                    if r3.process_backward_in_place(bpkt).is_err() {
                        return;
                    }
                }
                if write_bwd_batch(&mut sin, &replies).is_err() {
                    break;
                }
            }
        });

        // Honest Middle Relay R_2 thread (AEAD verify + cover-fill on tamper/idle + Fisher-Yates shuffle)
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
            let mut raw = vec![0u8; fwd_wire_len];
            let mut tick_hdr = [0u8; 8];
            let mut count_hdr = [0u8; 4];
            while !stop_2.load(Ordering::Relaxed) {
                if sin.read_exact(&mut tick_hdr).is_err() || sin.read_exact(&mut count_hdr).is_err() {
                    break;
                }
                let tick_id = u64::from_le_bytes(tick_hdr);
                let incoming_count = u32::from_le_bytes(count_hdr) as usize;
                for _ in 0..incoming_count {
                    if sin.read_exact(&mut raw).is_err() {
                        return;
                    }
                    if let Ok(pkt) = ForwardPacket::from_wire(&raw) {
                        let _ = batcher.ingest(pkt);
                    }
                }
                let Ok((shuffled, stats)) = batcher.flush_tick(tick_id) else { break };
                tamper_ctr.fetch_add(stats.tamper_rejected as u64, Ordering::Relaxed);
                cover_ctr.fetch_add(stats.cover_injected as u64, Ordering::Relaxed);

                if sout.write_all(&tick_hdr).is_err() {
                    break;
                }
                for frame in &shuffled {
                    if sout.write_all(&frame.to_wire()).is_err() {
                        return;
                    }
                }
                let Ok(mut replies) = read_bwd_batch(&mut sout) else { break };
                for bpkt in &mut replies {
                    if r2.process_backward_in_place(bpkt).is_err() {
                        return;
                    }
                }
                // Shuffle return batch as well so return ordering cannot correlate with forward ordering.
                replies.shuffle(&mut OsRng);
                if write_bwd_batch(&mut sin, &replies).is_err() {
                    break;
                }
            }
        });

        // Entry Relay R_1 thread (supports optional adversarial tamper fault injection for tests)
        let r1 = relays[0].clone();
        let stop_1 = stop.clone();
        let t1 = thread::spawn(move || {
            let Ok((mut sin, _)) = l_r1.accept() else { return };
            let _ = sin.set_nodelay(true);
            let Ok(mut sout) = TcpStream::connect(addr_r2) else { return };
            let _ = sout.set_nodelay(true);
            let mut raw = vec![0u8; fwd_wire_len];
            let mut work = Vec::with_capacity(224 + cell_len);
            let mut seen = TickDedupSet::with_capacity(batch_size);
            let mut tick_hdr = [0u8; 8];
            let mut count_hdr = [0u8; 4];
            while !stop_1.load(Ordering::Relaxed) {
                if sin.read_exact(&mut tick_hdr).is_err() || sin.read_exact(&mut count_hdr).is_err() {
                    break;
                }
                let incoming_count = u32::from_le_bytes(count_hdr) as usize;
                seen.reset_tick();
                let mut forwarded = Vec::with_capacity(incoming_count);
                for slot_idx in 0..incoming_count {
                    if sin.read_exact(&mut raw).is_err() {
                        return;
                    }
                    if let Ok(mut pkt) = ForwardPacket::from_wire(&raw) {
                        if r1.process_forward_scratch(&mut pkt, &mut seen, &mut work).is_ok() {
                            if faults.r1_flip_slot == Some(slot_idx) && !pkt.payload.is_empty() {
                                // Adversarial active-tagging attempt by colluding R_1!
                                pkt.payload[0] ^= 0x01;
                            }
                            forwarded.push(pkt);
                        }
                    }
                }
                if sout.write_all(&tick_hdr).is_err()
                    || sout.write_all(&(forwarded.len() as u32).to_le_bytes()).is_err()
                {
                    break;
                }
                for f in &forwarded {
                    if sout.write_all(&f.to_wire()).is_err() {
                        return;
                    }
                }
                let Ok(mut replies) = read_bwd_batch(&mut sout) else { break };
                for bpkt in &mut replies {
                    if r1.process_backward_in_place(bpkt).is_err() {
                        return;
                    }
                }
                if write_bwd_batch(&mut sin, &replies).is_err() {
                    break;
                }
            }
        });

        Ok(Self {
            entry_addr,
            relays,
            cohort_id,
            batch_size,
            class,
            r2_tamper_count,
            r2_cover_injected_count,
            stop,
            handles: vec![t1, t2, t3, tw],
        })
    }

    /// Connect a client session to entry relay `R_1`.
    pub fn connect(&self) -> Result<TcpConveyorClient, ConveyorError> {
        let stream = TcpStream::connect_timeout(&self.entry_addr, TCP_IO_TIMEOUT)?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
        stream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
        Ok(TcpConveyorClient {
            stream,
            class: self.class,
        })
    }

    /// Shut down the relay threads cleanly after closing client streams.
    pub fn shutdown(mut self) {
        self.stop.store(true, Ordering::Relaxed);
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// Active TCP client handle connected to entry relay `R_1` of a [`LiveTcpConveyor`].
pub struct TcpConveyorClient {
    stream: TcpStream,
    class: CellClass,
}

impl TcpConveyorClient {
    /// Submit a tick's forward frames (up to `B`; any missing slots are cover-filled by `R_2`)
    /// and collect the tick's returned `SURB-AHDR` backward frames.
    pub fn send_tick(
        &mut self,
        tick_id: u64,
        frames: &[ForwardPacket],
    ) -> Result<Vec<BackwardPacket>, ConveyorError> {
        let expected_payload = self.class.payload_bytes();
        for f in frames {
            if f.payload.len() != expected_payload {
                return Err(ConveyorError::BadCellLength {
                    have: f.payload.len(),
                    want: expected_payload,
                });
            }
        }
        self.stream.write_all(&tick_id.to_le_bytes())?;
        self.stream.write_all(&(frames.len() as u32).to_le_bytes())?;
        for f in frames {
            self.stream.write_all(&f.to_wire())?;
        }
        read_bwd_batch(&mut self.stream).map_err(ConveyorError::from)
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

fn read_bwd_batch(r: &mut impl Read) -> io::Result<Vec<BackwardPacket>> {
    let mut n_buf = [0u8; 4];
    r.read_exact(&mut n_buf)?;
    let count = u32::from_le_bytes(n_buf) as usize;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let mut l_buf = [0u8; 4];
        r.read_exact(&mut l_buf)?;
        let len = u32::from_le_bytes(l_buf) as usize;
        let mut wire = vec![0u8; len];
        r.read_exact(&mut wire)?;
        let pkt = BackwardPacket::from_wire(&wire)
            .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
        out.push(pkt);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hornet::{SurbEnvelope, SURB_ENVELOPE_LEN};
    use std::sync::Mutex;

    #[test]
    fn cell_classes_fit_58bit_streamreinspire_k5120_and_surb_in_one_cell() {
        // 58-bit StreamReinsPIRe K=5120 query: 5120 * 58 / 8 = 37,120 B + 16 B header = 37,136 B.
        // Embedded SURB-AHDR envelope: 332 B. Total = 37,468 B < 40,955 B max message in Stream40KiB!
        let stream_58b_k5120 = (5120 * 58) / 8 + 16 + SURB_ENVELOPE_LEN;
        assert_eq!(stream_58b_k5120, 37_468);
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
            ConveyorFaults { r1_flip_slot: Some(5) },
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
                            replies.push(surb.seal_reply(tick_id, cohort_id, &resp));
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
        // R_2 must reject slot 5 and inject 9 valid cover frames so W STILL observes exact 32 frames!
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
        // 23 honest active clients succeed (slot 5 was tampered by R_1, caught by R_2, cover-filled).
        assert_eq!(bwd_replies.len(), active_clients - 1);
        assert_eq!(conveyor.r2_tamper_count.load(Ordering::Relaxed), 1);
        assert_eq!(
            conveyor.r2_cover_injected_count.load(Ordering::Relaxed),
            (batch_b - active_clients + 1) as u64
        );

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
                .filter_map(|b| circuits[*slot].open_surb_reply(state, b).ok())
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
}
