// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGCONV01`: fixed-size cells over three relays, one per client and tick, shuffled in batches.
//!
//! A client sends one cell in every tick of its epoch, data or cover ([`EpochLockedPacer`]), sealed
//! to the worker. The middle relay ([`ConveyorMiddleBatcher`]) collects the cells of a tick, replaces
//! missing or altered ones by cover cells of its own that the exit relay accepts, shuffles, and
//! passes on exactly one batch per tick. Replies return the same way.
//!
//! **What this hides.** From observers of the links and from any single relay: which client's cell is
//! which worker cell, whether a client is active, and lengths.
//!
//! **What it does not.** If the first and last relay cooperate, they can drop one client's cell and see
//! which circuit is missing at the exit: circuits live for many ticks, and the middle relay has no key
//! to imitate the missing one. One-tick circuits, or spreading a payload with [`crate::coded`], limit
//! what that shows. Over many ticks, membership of the batch itself narrows the candidates;
//! [`StickyCohortGuard`] caps how fast it may change.
//!
//! [`LiveTcpConveyor`] runs all three relays in one process over loopback TCP, for tests and
//! simulation: its links between relays are not authenticated.

use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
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
    build_surb_envelope_from_bwd_hops, open_worker_payload, open_worker_payload_anonymous,
    seal_bwd_first_slot_mac, seal_fs_wire, seal_r1_cover_backward_auth, seal_worker_payload,
    seal_worker_payload_anonymous, setup_single_hop_pq, BackwardPacket, ClientCircuit, Decaf448Point,
    Decaf448Scalar, ForwardPacket, HornetError, PendingPqSetup, RelayCircuitTag, RelayNode,
    RelayOnionPublicKey, SurbEnvelope, SurbState, TickDedupSet, WorkerKeypair, WorkerPublicKey, ALPHA_LEN, BWD_AHDR_LEN,
    BWD_WIRE_HDR_LEN, FS_SEALED_LEN, FS_WIRE_LEN, FWD_WIRE_HDR_LEN,
    HOPS, MLKEM_CT_LEN, SURB_E2E_TAG_LEN, SURB_ENVELOPE_LEN, WORKER_E2E_OVERHEAD,
    WORKER_SEALED_OVERHEAD,
};
use crate::relay_pay::{RelayPayError, RelayPayTable};
use crate::stamps::{EpochPass, RelayStampVerifier, StampError};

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
/// - [`CellClass::Stream40KiB`] (`43,008 B` = 42 KiB): one 58-bit `StreamReinsPIRe` `K=5120` query
///   (`37,120 B` + `16 B` header) plus its `3,892 B` PQ `SURB-AHDR` envelope (3 hops x
///   `FS_wire || MAC || sealed POLYVAL hop authenticator || flags`, then IV, reply key, reply length)
///   in one cell: `41,028 B` against a `42,975 B` session-E2E and a `41,843 B` stateless sealed-box
///   message limit, so both forward modes carry it. The class name is kept for wire/API stability;
///   it grew from `40,960 B`, which stopped fitting when the 64 B backward hop authenticator landed.
/// - [`CellClass::Large64KiB`] (`65,536 B`): `StreamReinsPIRe` session `ksk` / multi-block payloads.
/// - [`CellClass::Stamped512KiB`] (`524,288 B`): stateless Mode B `DRGSTMP2` QROM-128 PQ-ZK stamped dead-drop cells.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CellClass {
    /// `4 KiB` (`4,096 B`) payload class for droplets and `4 KiB` PIR traffic.
    Small4KiB,
    /// `42 KiB` (`43,008 B`) payload class fitting 58-bit `K=5120` `StreamReinsPIRe` + PQ `SURB-AHDR` in 1 cell.
    Stream40KiB,
    /// `64 KiB` (`65,536 B`) payload class for multi-block `StreamReinsPIRe` session keys/responses.
    Large64KiB,
    /// `512 KiB` (`524,288 B`) payload class for stateless Mode B `DRGSTMP2` QROM-128 PQ-ZK stamped cells.
    Stamped512KiB,
}

impl CellClass {
    /// Exact payload byte length of one cell in this class.
    pub const fn payload_bytes(self) -> usize {
        match self {
            Self::Small4KiB => 4_096,
            Self::Stream40KiB => 43_008,
            Self::Large64KiB => 65_536,
            Self::Stamped512KiB => 524_288,
        }
    }

    /// Maximum application message bytes inside one end-to-end `worker_key`-encrypted forward cell
    /// (`payload_bytes - WORKER_E2E_OVERHEAD - CELL_HEADER_LEN`).
    pub const fn max_message_bytes(self) -> usize {
        self.max_e2e_message_bytes()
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

    /// Plaintext byte length sealed inside a fixed-size end-to-end `worker_key` forward cell so
    /// that adding [`WORKER_E2E_OVERHEAD`] (`28 B`) yields an exact `self.payload_bytes()` ciphertext.
    pub const fn e2e_plaintext_bytes(self) -> usize {
        self.payload_bytes() - WORKER_E2E_OVERHEAD
    }

    /// Maximum application message bytes inside one end-to-end `worker_key`-encrypted forward cell
    /// (`payload_bytes - WORKER_E2E_OVERHEAD - CELL_HEADER_LEN`).
    pub const fn max_e2e_message_bytes(self) -> usize {
        self.e2e_plaintext_bytes() - CELL_HEADER_LEN
    }

    /// Plaintext byte length sealed inside a stateless multi-client anonymous sealed-box forward
    /// cell so adding [`WORKER_SEALED_OVERHEAD`] (`1,160 B`) yields exact `self.payload_bytes()`.
    pub const fn sealed_e2e_plaintext_bytes(self) -> usize {
        self.payload_bytes() - WORKER_SEALED_OVERHEAD
    }

    /// Maximum application message bytes inside one stateless multi-client anonymous sealed-box
    /// forward cell (`payload_bytes - WORKER_SEALED_OVERHEAD - CELL_HEADER_LEN`).
    pub const fn max_sealed_e2e_message_bytes(self) -> usize {
        self.sealed_e2e_plaintext_bytes() - CELL_HEADER_LEN
    }
}

/// Wire format of relay-injected opaque cover payloads emitted by `R_2`'s [`CoverCircuitPool`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CoverPayloadFormat {
    /// Uniform OS-CSPRNG bytes (`class.payload_bytes()`), computationally indistinguishable at
    /// exit relay `R_3` from symmetric `worker_key` E2E cells ([`pack_e2e_data_cell`],
    /// [`pack_e2e_cover_cell`]) and coded stripes.
    #[default]
    UniformRandom,
    /// Uniform OS-CSPRNG `ML-KEM-768` ciphertext width (`1,088 B`) + fresh uniform random
    /// `Decaf448` ephemeral point (`56 B`) + uniform OS-CSPRNG body, computationally
    /// indistinguishable under MLWE + DDH at exit relay `R_3` from stateless multi-client
    /// post-quantum hybrid anonymous sealed-box cells ([`pack_sealed_e2e_data_cell`],
    /// [`pack_sealed_e2e_cover_cell`]).
    SealedPq,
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
    /// `R_1` authenticated no packet of the submission for `tick`: it answers with a `20 B`
    /// sentinel, never with a reply batch an unauthenticated sender could amplify.
    Unauthenticated { tick: u64 },
    /// An authenticated packet whose circuit is not a member of the entry relay's sticky cohort.
    NotCohortMember,
    Hornet(HornetError),
    /// The relay's bandwidth meter refused the cell ([`crate::relay_pay`]).
    RelayPay(RelayPayError),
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

/// Generate a uniform random opaque cover cell of exact `class.payload_bytes()` length.
/// Computationally indistinguishable from [`pack_e2e_data_cell`] and [`pack_e2e_cover_cell`]
/// ciphertexts to exit relay `R_3` (no cleartext `cell[0]` marker).
pub fn pack_opaque_cover_cell(class: CellClass) -> Vec<u8> {
    let mut cell = vec![0u8; class.payload_bytes()];
    OsRng.fill_bytes(&mut cell);
    cell
}

/// Generate an opaque post-quantum hybrid sealed-box cover cell of exact `class.payload_bytes()`
/// length: `1,088 B` uniform OS-CSPRNG (MLWE-indistinguishable from an `ML-KEM-768` ciphertext) +
/// `56 B` fresh uniform random `Decaf448` point + uniform OS-CSPRNG body.
pub fn pack_opaque_sealed_cover_cell(class: CellClass) -> Vec<u8> {
    let mut cell = vec![0u8; class.payload_bytes()];
    OsRng.fill_bytes(&mut cell);
    let mut e = Decaf448Scalar::random(&mut OsRng);
    let ephem_pk = Decaf448Point::mul_base(&e).compress().0;
    e.zeroize();
    cell[MLKEM_CT_LEN..MLKEM_CT_LEN + ALPHA_LEN].copy_from_slice(&ephem_pk);
    cell
}

/// Pack `msg` into a fixed-size cell and encrypt the entire cell (real/cover tag, length,
/// application message, and any embedded [`SurbEnvelope`]) end-to-end under `worker_key`
/// (`ChaCha20-Poly1305` bound to `(tick_id, cohort_id)`), producing an exact `class.payload_bytes()`
/// uniform ciphertext opaque to exit relay `R_3`.
pub fn pack_e2e_data_cell(
    worker_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
    msg: &[u8],
) -> Result<Vec<u8>, ConveyorError> {
    if msg.len() > class.max_e2e_message_bytes() {
        return Err(ConveyorError::MessageTooLarge {
            have: msg.len(),
            max: class.max_e2e_message_bytes(),
        });
    }
    let mut pt = vec![0u8; class.e2e_plaintext_bytes()];
    pt[0] = 1; // data frame
    pt[1..5].copy_from_slice(&(msg.len() as u32).to_le_bytes());
    pt[5..5 + msg.len()].copy_from_slice(msg);
    if 5 + msg.len() < pt.len() {
        OsRng.fill_bytes(&mut pt[5 + msg.len()..]);
    }
    let sealed = seal_worker_payload(worker_key, tick_id, cohort_id, &pt);
    pt.zeroize();
    Ok(sealed?)
}

/// Pack a client cover cell (`kind = 0`) and encrypt it end-to-end under `worker_key` so exit
/// relay `R_3` sees uniform `class.payload_bytes()` ciphertext indistinguishable from
/// [`pack_e2e_data_cell`].
pub fn pack_e2e_cover_cell(
    worker_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
) -> Result<Vec<u8>, ConveyorError> {
    let mut pt = vec![0u8; class.e2e_plaintext_bytes()];
    OsRng.fill_bytes(&mut pt);
    pt[0] = 0; // cover frame
    let sealed = seal_worker_payload(worker_key, tick_id, cohort_id, &pt);
    pt.zeroize();
    Ok(sealed?)
}

/// Authenticate, decrypt, and unpack an end-to-end `worker_key`-encrypted forward cell.
/// Returns `Ok(Some(msg))` for an authentic data cell, `Ok(None)` for an authentic client cover
/// cell, or `Err(ConveyorError::Hornet(HornetError::WorkerPayloadAuthFailed))` for relay-injected
/// opaque cover cells, cells belonging to other sessions, or exit-tampered cells.
pub fn unpack_e2e_cell(
    worker_key: &[u8; 32],
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
    cell: &[u8],
) -> Result<Option<Vec<u8>>, ConveyorError> {
    if cell.len() != class.payload_bytes() {
        return Err(ConveyorError::BadCellLength {
            have: cell.len(),
            want: class.payload_bytes(),
        });
    }
    let mut pt = open_worker_payload(worker_key, tick_id, cohort_id, cell)?;
    let res = match pt[0] {
        0 => Ok(None),
        1 => {
            let len = u32::from_le_bytes([pt[1], pt[2], pt[3], pt[4]]) as usize;
            if len > class.max_e2e_message_bytes() {
                Err(ConveyorError::BadCellFormat(
                    "e2e cell payload length exceeds class max",
                ))
            } else {
                Ok(Some(pt[5..5 + len].to_vec()))
            }
        }
        _ => Err(ConveyorError::BadCellFormat("unknown e2e cell kind tag")),
    };
    pt.zeroize();
    res
}

/// Pack `msg` into a fixed-size cell and seal it anonymously end-to-end to `worker_pk`
/// (hybrid `ML-KEM-768 + Decaf448` + `ChaCha20-Poly1305` bound to `(tick_id, cohort_id)`),
/// producing an exact `class.payload_bytes()` ciphertext opaque and unlinkable at exit relay `R_3`.
pub fn pack_sealed_e2e_data_cell(
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
    msg: &[u8],
) -> Result<Vec<u8>, ConveyorError> {
    if msg.len() > class.max_sealed_e2e_message_bytes() {
        return Err(ConveyorError::MessageTooLarge {
            have: msg.len(),
            max: class.max_sealed_e2e_message_bytes(),
        });
    }
    let mut pt = vec![0u8; class.sealed_e2e_plaintext_bytes()];
    pt[0] = 1; // data frame
    pt[1..5].copy_from_slice(&(msg.len() as u32).to_le_bytes());
    pt[5..5 + msg.len()].copy_from_slice(msg);
    if 5 + msg.len() < pt.len() {
        OsRng.fill_bytes(&mut pt[5 + msg.len()..]);
    }
    let sealed = seal_worker_payload_anonymous(worker_pk, tick_id, cohort_id, &pt);
    pt.zeroize();
    Ok(sealed?)
}

/// Pack a client cover cell (`kind = 0`) and seal it anonymously end-to-end to `worker_pk` so exit
/// relay `R_3` cannot distinguish it from [`pack_sealed_e2e_data_cell`] or
/// [`pack_opaque_sealed_cover_cell`].
pub fn pack_sealed_e2e_cover_cell(
    worker_pk: &WorkerPublicKey,
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
) -> Result<Vec<u8>, ConveyorError> {
    let mut pt = vec![0u8; class.sealed_e2e_plaintext_bytes()];
    OsRng.fill_bytes(&mut pt);
    pt[0] = 0; // cover frame
    let sealed = seal_worker_payload_anonymous(worker_pk, tick_id, cohort_id, &pt);
    pt.zeroize();
    Ok(sealed?)
}

/// Authenticate, decrypt, and unpack a stateless anonymous hybrid PQ sealed-box forward cell
/// created by [`pack_sealed_e2e_data_cell`] or [`pack_sealed_e2e_cover_cell`].
pub fn unpack_sealed_e2e_cell(
    worker_kp: &WorkerKeypair,
    tick_id: u64,
    cohort_id: u32,
    class: CellClass,
    cell: &[u8],
) -> Result<Option<Vec<u8>>, ConveyorError> {
    if cell.len() != class.payload_bytes() {
        return Err(ConveyorError::BadCellLength {
            have: cell.len(),
            want: class.payload_bytes(),
        });
    }
    let mut pt = open_worker_payload_anonymous(worker_kp, tick_id, cohort_id, cell)?;
    let res = match pt[0] {
        0 => Ok(None),
        1 => {
            let len = u32::from_le_bytes([pt[1], pt[2], pt[3], pt[4]]) as usize;
            if len > class.max_sealed_e2e_message_bytes() {
                Err(ConveyorError::BadCellFormat(
                    "sealed e2e cell payload length exceeds class max",
                ))
            } else {
                Ok(Some(pt[5..5 + len].to_vec()))
            }
        }
        _ => Err(ConveyorError::BadCellFormat(
            "unknown sealed e2e cell kind tag",
        )),
    };
    pt.zeroize();
    res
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

    /// Whether `member` (a circuit's entry-hop pay session, [`ClientCircuit::relay_pay_sessions`]`[0]`)
    /// belongs to the cohort this epoch.
    pub fn is_member(&self, member: &[u8; 32]) -> bool {
        self.members.contains(member)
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

/// Conveyor Law #1 (Epoch-Locked Padding with End-to-End `worker_key` Confidentiality): emits
/// exactly 1 fixed-size `worker_key`-encrypted cell on every tick in `[t_start, t_end)`,
/// substituting encrypted cover cells when the client is idle so exit relay `R_3` observes only
/// uniform ciphertext and learns `0` bits about prompt contents, lengths, real-vs-cover status,
/// or embedded `SurbEnvelope` reply keys within an epoch.
pub struct EpochLockedPacer {
    circuit: ClientCircuit,
    class: CellClass,
    sealed_worker_pk: Option<WorkerPublicKey>,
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
            sealed_worker_pk: None,
            next_tick,
            real_sent: 0,
            cover_sent: 0,
        }
    }

    /// Epoch pacing for stateless multi-client anonymous sealed-box gateways. Active and cover
    /// cells both use the same hybrid PQ sealed format as the gateway's ordinary traffic.
    pub fn new_sealed(circuit: ClientCircuit, class: CellClass, worker_pk: WorkerPublicKey) -> Self {
        let next_tick = circuit.t_start as u64;
        Self {
            circuit,
            class,
            sealed_worker_pk: Some(worker_pk),
            next_tick,
            real_sent: 0,
            cover_sent: 0,
        }
    }

    fn pack_data(&self, msg: &[u8]) -> Result<Vec<u8>, ConveyorError> {
        match &self.sealed_worker_pk {
            Some(pk) => pack_sealed_e2e_data_cell(
                pk,
                self.next_tick,
                self.circuit.cohort_id,
                self.class,
                msg,
            ),
            None => pack_e2e_data_cell(
                &self.circuit.worker_key,
                self.next_tick,
                self.circuit.cohort_id,
                self.class,
                msg,
            ),
        }
    }

    fn pack_cover(&self) -> Result<Vec<u8>, ConveyorError> {
        match &self.sealed_worker_pk {
            Some(pk) => pack_sealed_e2e_cover_cell(
                pk,
                self.next_tick,
                self.circuit.cohort_id,
                self.class,
            ),
            None => pack_e2e_cover_cell(
                &self.circuit.worker_key,
                self.next_tick,
                self.circuit.cohort_id,
                self.class,
            ),
        }
    }

    pub fn circuit(&self) -> &ClientCircuit {
        &self.circuit
    }

    pub fn next_tick(&self) -> u64 {
        self.next_tick
    }

    pub fn counts(&self) -> (u64, u64) {
        (self.real_sent, self.cover_sent)
    }

    /// Emit the frame for `next_tick`: encrypts either `Some(msg)` or a cover cell end-to-end
    /// under `circuit.worker_key` before wrapping in the 3-hop forward onion.
    pub fn emit_tick(&mut self, msg: Option<&[u8]>) -> Result<ForwardPacket, ConveyorError> {
        if self.next_tick >= self.circuit.t_end as u64 {
            return Err(ConveyorError::EpochClosed {
                tick: self.next_tick,
                t_end: self.circuit.t_end,
            });
        }
        let cell = match msg {
            Some(m) => {
                let c = self.pack_data(m)?;
                self.real_sent += 1;
                c
            }
            None => {
                let c = self.pack_cover()?;
                self.cover_sent += 1;
                c
            }
        };
        let pkt = self.circuit.build_forward(self.next_tick, &cell);
        self.next_tick += 1;
        Ok(pkt)
    }

    /// Build a fresh [`SurbEnvelope`] for `next_tick`, prepend it to `msg`, encrypt the combined
    /// cell end-to-end under `circuit.worker_key`, and wrap into a 3-hop forward onion. Exit relay
    /// `R_3` sees only uniform ciphertext and cannot extract or forge `SurbEnvelope.reply_key`.
    pub fn emit_tick_with_surb(
        &mut self,
        msg: &[u8],
    ) -> Result<(ForwardPacket, SurbState), ConveyorError> {
        if self.next_tick >= self.circuit.t_end as u64 {
            return Err(ConveyorError::EpochClosed {
                tick: self.next_tick,
                t_end: self.circuit.t_end,
            });
        }
        let (surb, state) = self
            .circuit
            .build_surb_envelope(self.next_tick, self.class.payload_bytes());
        let mut combined = Vec::with_capacity(SURB_ENVELOPE_LEN + msg.len());
        combined.extend_from_slice(&surb.to_bytes());
        combined.extend_from_slice(msg);
        let cell_res = self.pack_data(&combined);
        combined.zeroize();
        let cell = cell_res?;
        let pkt = self.circuit.build_forward(self.next_tick, &cell);
        self.real_sent += 1;
        self.next_tick += 1;
        Ok((pkt, state))
    }

    /// Emit encrypted cover cells for all remaining ticks until `t_end` (closing early-abort leaks).
    pub fn drain_epoch_with_cover(&mut self) -> Vec<ForwardPacket> {
        let mut out = Vec::new();
        while let Ok(pkt) = self.emit_tick(None) {
            out.push(pkt);
        }
        out
    }
}

// ============================================================================
// Middle-Relay R_2 Cover Pool (Standard Sphinx Setup) & Fisher-Yates Batch Shuffler
// ============================================================================

/// Pre-established exit-relay cover circuits held by honest middle relay `R_2`.
///
/// Each cover circuit is established through `R_3`'s ordinary setup
/// ([`RelayNode::process_pq_setup`]), and emits opaque uniform random payloads
/// indistinguishable to `R_3` from `worker_key`-encrypted client cells. Whenever `R_1` tampers with
/// a packet (causing `R_2`'s Poly1305 check to reject) or a cohort slot is idle, `R_2` injects a
/// cover frame to keep the cohort batch size fixed at `B` and Fisher-Yates shuffled.
///
/// Threat-model caveat: cover substitution maintains constant batch volume and hides passive/tamper
/// drops, but cannot impersonate a dropped victim circuit's exit key against colluding active
/// `(R_1, R_3)` performing targeted drops or `n - 1` flooding.
#[derive(Clone)]
pub struct CoverCircuitPool {
    cohort_id: u32,
    t_start: u32,
    t_end: u32,
    class: CellClass,
    cover_format: CoverPayloadFormat,
    r3_pk: RelayOnionPublicKey,
    tokens: Vec<([u8; 32], [u8; FS_SEALED_LEN], [u8; 32])>,
}

impl Drop for CoverCircuitPool {
    fn drop(&mut self) {
        for (k, _, preauth) in &mut self.tokens {
            k.zeroize();
            preauth.zeroize();
        }
    }
}

impl CoverCircuitPool {
    /// Establish `batch_size` cover circuits at exit relay `r3` via standard `DRGHOR03` PQ setup
    /// (`r3.process_pq_setup` with `prev_hop_id = r2_id`, identical to client hop-2 setups).
    #[allow(clippy::too_many_arguments)]
    pub fn provision_via_sphinx(
        r3: &RelayNode,
        r2_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        let mut tokens = Vec::with_capacity(batch_size);
        for _ in 0..batch_size {
            let (k_fwd, mut k_bwd, fs_fwd, _fs_bwd, preauth_key) =
                setup_single_hop_pq(r3, cohort_id, t_start, t_end, r2_id, worker_id, None)?;
            k_bwd.zeroize();
            tokens.push((k_fwd, fs_fwd, preauth_key));
        }
        Ok(Self {
            cohort_id,
            t_start,
            t_end,
            class,
            cover_format: CoverPayloadFormat::UniformRandom,
            r3_pk: r3.onion_pk.clone(),
            tokens,
        })
    }

    /// Establish `batch_size` cover circuits at exit relay `r3` via standard `DRGHOR03` PQ setup
    /// WITH valid Mode A `DRGSTMP2` post-quantum [`EpochPass`] credentials verified and spent
    /// against `r3_verifier`, so cover setups are indistinguishable from client setups when relay
    /// pass enforcement is enabled.
    #[allow(clippy::too_many_arguments)]
    pub fn provision_via_sphinx_with_passes(
        r3: &RelayNode,
        r2_id: u32,
        r3_verifier: &mut RelayStampVerifier,
        passes: &[EpochPass],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        if passes.len() < batch_size {
            return Err(HornetError::MissingEpochPass);
        }
        let mut tokens = Vec::with_capacity(batch_size);
        for pass in passes.iter().take(batch_size) {
            let (k_fwd, mut k_bwd, fs_fwd, _fs_bwd, preauth_key) = setup_single_hop_pq(
                r3,
                cohort_id,
                t_start,
                t_end,
                r2_id,
                worker_id,
                Some((pass, r3_verifier)),
            )?;
            k_bwd.zeroize();
            tokens.push((k_fwd, fs_fwd, preauth_key));
        }
        Ok(Self {
            cohort_id,
            t_start,
            t_end,
            class,
            cover_format: CoverPayloadFormat::UniformRandom,
            r3_pk: r3.onion_pk.clone(),
            tokens,
        })
    }

    /// Configure the opaque payload format emitted by [`Self::build_cover_frame`] to match the
    /// cohort's end-to-end cell format (`UniformRandom` or `SealedPq`).
    pub fn with_cover_format(mut self, cover_format: CoverPayloadFormat) -> Self {
        self.cover_format = cover_format;
        self
    }

    /// Establish `batch_size` cover circuits at exit relay `r3` via standard `DRGHOR03` PQ setup.
    pub fn provision(
        r3: &RelayNode,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        worker_id: u32,
        batch_size: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        Self::provision_via_sphinx(r3, 0, cohort_id, t_start, t_end, worker_id, batch_size, class)
    }

    pub fn len(&self) -> usize {
        self.tokens.len()
    }

    pub fn is_empty(&self) -> bool {
        self.tokens.is_empty()
    }

    /// Build a valid `R_3`-routed opaque cover frame using circuit slot `idx` (distinct per cover
    /// frame in a tick; payload matches the configured [`CoverPayloadFormat`] and is opaque to `R_3`,
    /// while `FS_wire` is freshly re-sealed under FIPS 203 `ML-KEM-768`).
    pub fn build_cover_frame(&self, tick_id: u64, idx: usize) -> Result<ForwardPacket, ConveyorError> {
        let (k_cov, fs_cov, preauth_key) = self
            .tokens
            .get(idx)
            .ok_or(ConveyorError::CoverPoolExhausted)?;
        let cell = match self.cover_format {
            CoverPayloadFormat::UniformRandom => pack_opaque_cover_cell(self.class),
            CoverPayloadFormat::SealedPq => pack_opaque_sealed_cover_cell(self.class),
        };
        ForwardPacket::try_build_exit_cover(
            tick_id,
            self.cohort_id,
            &self.r3_pk,
            preauth_key,
            k_cov,
            fs_cov,
            &cell,
        )
        .map_err(ConveyorError::from)
    }
}

/// Pre-established 3-hop return cover routes (`R_3 -> R_2 -> R_1`) created via standard 3-hop
/// `DRGHOR03` PQ setup (`ClientCircuit::setup` or `ClientCircuit::setup_with_epoch_passes`) so
/// none of `R_1`, `R_2`, or `R_3` see cover-specific setup RPCs distinct from normal client circuits.
#[derive(Clone)]
#[allow(clippy::type_complexity)]
pub struct CoverReturnPool {
    cohort_id: u32,
    class: CellClass,
    relay_pks: [RelayOnionPublicKey; HOPS],
    routes: Vec<([[u8; 32]; HOPS], [[u8; FS_SEALED_LEN]; HOPS], [[u8; 32]; HOPS])>,
}

impl Drop for CoverReturnPool {
    fn drop(&mut self) {
        for (keys, _, preauth_keys) in &mut self.routes {
            for k in keys {
                k.zeroize();
            }
            for pk in preauth_keys {
                pk.zeroize();
            }
        }
    }
}

impl CoverReturnPool {
    /// Establish `count` distinct 3-hop return cover routes via standard PQ setup through `[R_1, R_2, R_3]`.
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
            let circuit = ClientCircuit::setup(relays, 0, cohort_id, t_start, t_end)?;
            routes.push((*circuit.keys_bwd(), circuit.fs_bwd, *circuit.preauth_keys()));
        }
        Ok(Self {
            cohort_id,
            class,
            relay_pks: [
                relays[0].onion_pk.clone(),
                relays[1].onion_pk.clone(),
                relays[2].onion_pk.clone(),
            ],
            routes,
        })
    }

    /// Establish `count` distinct 3-hop return cover routes WITH valid per-hop Mode A `DRGSTMP2`
    /// [`EpochPass`]es verified against `verifiers`, indistinguishable from client circuit setups
    /// when pass enforcement is active on all relays.
    #[allow(clippy::too_many_arguments)]
    pub fn provision_with_passes(
        relays: &[RelayNode; HOPS],
        verifiers: &mut [&mut RelayStampVerifier; HOPS],
        passes: &[[EpochPass; HOPS]],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        count: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        if passes.len() < count {
            return Err(HornetError::MissingEpochPass);
        }
        let mut routes = Vec::with_capacity(count);
        for hop_passes in passes.iter().take(count) {
            let circuit = ClientCircuit::setup_with_epoch_passes(
                relays, verifiers, hop_passes, 0, cohort_id, t_start, t_end,
            )?;
            routes.push((*circuit.keys_bwd(), circuit.fs_bwd, *circuit.preauth_keys()));
        }
        Ok(Self {
            cohort_id,
            class,
            relay_pks: [
                relays[0].onion_pk.clone(),
                relays[1].onion_pk.clone(),
                relays[2].onion_pk.clone(),
            ],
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
        let (keys, fs_bwd, preauth_keys) = self
            .routes
            .get(idx)
            .ok_or(ConveyorError::CoverPoolExhausted)?;
        Ok(build_surb_envelope_from_bwd_hops(
            &self.relay_pks,
            preauth_keys,
            keys,
            fs_bwd,
            tick_id,
            self.cohort_id,
            self.class.payload_bytes(),
        ))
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

/// `R_1`-targeted backward cover routes held by middle relay `R_2` (established via standard
/// `DRGHOR03` setup at `R_1` with `prev_hop_id = 0, next_hop_id = r2_id`) so if `R_2` encounters a
/// corrupted backward packet from `R_3`, it substitutes an `R_1`-valid cover backward frame
/// (authentic `R_1` ephemeral `ML-KEM-768` `FS_wire`, header MAC, zero flags) without shrinking
/// the return batch.
#[derive(Clone)]
struct R1CoverBackwardPool {
    cohort_id: u32,
    class: CellClass,
    r1_pk: RelayOnionPublicKey,
    tokens: Vec<([u8; 32], [u8; FS_SEALED_LEN], [u8; 32])>,
}

impl Drop for R1CoverBackwardPool {
    fn drop(&mut self) {
        for (k, _, preauth) in &mut self.tokens {
            k.zeroize();
            preauth.zeroize();
        }
    }
}

impl R1CoverBackwardPool {
    fn provision(
        r1: &RelayNode,
        r2_id: u32,
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        count: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        let mut tokens = Vec::with_capacity(count);
        for _ in 0..count {
            let (mut k_fwd, k_bwd, _fs_fwd, fs_bwd, preauth_key) =
                setup_single_hop_pq(r1, cohort_id, t_start, t_end, 0, r2_id, None)?;
            k_fwd.zeroize();
            tokens.push((k_bwd, fs_bwd, preauth_key));
        }
        Ok(Self {
            cohort_id,
            class,
            r1_pk: r1.onion_pk.clone(),
            tokens,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn provision_with_passes(
        r1: &RelayNode,
        r2_id: u32,
        r1_verifier: &mut RelayStampVerifier,
        passes: &[EpochPass],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        count: usize,
        class: CellClass,
    ) -> Result<Self, HornetError> {
        if passes.len() < count {
            return Err(HornetError::MissingEpochPass);
        }
        let mut tokens = Vec::with_capacity(count);
        for pass in passes.iter().take(count) {
            let (mut k_fwd, k_bwd, _fs_fwd, fs_bwd, preauth_key) = setup_single_hop_pq(
                r1,
                cohort_id,
                t_start,
                t_end,
                0,
                r2_id,
                Some((pass, r1_verifier)),
            )?;
            k_fwd.zeroize();
            tokens.push((k_bwd, fs_bwd, preauth_key));
        }
        Ok(Self {
            cohort_id,
            class,
            r1_pk: r1.onion_pk.clone(),
            tokens,
        })
    }

    fn build_r1_cover_backward(&self, tick_id: u64, idx: usize) -> BackwardPacket {
        let mut pkt = build_random_cover_backward(tick_id, self.cohort_id, self.class);
        if let Some((k0, fs0, preauth0)) = self.tokens.get(idx) {
            if let Ok(wire_fs0) = seal_fs_wire(
                &self.r1_pk.mlkem768_ek,
                preauth0,
                fs0,
                1,
                tick_id,
                self.cohort_id,
                &pkt.iv,
            ) {
                pkt.ahdr[..FS_WIRE_LEN].copy_from_slice(&wire_fs0);
                // A substituted cover needs the same valid POLYVAL capsule/tag as an honest reply.
                pkt.payload_tags[0] = seal_r1_cover_backward_auth(
                    k0,
                    tick_id,
                    self.cohort_id,
                    &pkt.iv,
                    &mut pkt.ahdr,
                    &pkt.payload,
                );
                seal_bwd_first_slot_mac(k0, tick_id, &pkt.iv, &mut pkt.ahdr);
            }
        }
        pkt
    }
}

/// Build an indistinguishable fixed-size random cover [`BackwardPacket`] (`payload.len() == class.payload_bytes()`).
fn build_random_cover_backward(tick_id: u64, cohort_id: u32, class: CellClass) -> BackwardPacket {
    let mut iv = [0u8; 12];
    let mut ahdr = [0u8; BWD_AHDR_LEN];
    let mut payload = vec![0u8; class.payload_bytes()];
    let mut payload_tags = [[0u8; 16]; HOPS];
    OsRng.fill_bytes(&mut iv);
    OsRng.fill_bytes(&mut ahdr);
    OsRng.fill_bytes(&mut payload);
    for tag in &mut payload_tags {
        OsRng.fill_bytes(tag);
    }
    BackwardPacket {
        tick_id,
        cohort_id,
        iv,
        ahdr,
        payload_tags,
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
/// Bounded clock-skew tolerance (`1` tick behind `clock.now()`), giving an acceptance window of
/// `[now - MAX_TICK_SKEW, now + MAX_TICK_LEAD]` (`[now - 1, now + 1]`) so an early `now + 1`
/// arrival cannot evict in-flight `now` or `now - 1` cohort dedup sets.
pub const MAX_TICK_SKEW: u64 = MAX_TICK_LEAD;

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

/// The tick a forward packet's wire bytes claim.
fn wire_tick(wire: &[u8]) -> Result<u64, HornetError> {
    let mut tick = [0u8; 8];
    tick.copy_from_slice(wire.get(..8).ok_or(HornetError::TruncatedWirePacket { have: wire.len(), min: FWD_WIRE_HDR_LEN })?);
    Ok(u64::from_le_bytes(tick))
}

/// Entry relay (`R_1`) batching state enforcing a bounded `[now - MAX_TICK_SKEW, now + MAX_TICK_LEAD]`
/// (`[now - 1, now + 1]`) clock-skew acceptance window, per-tick `slot_token_id` replay
/// deduplication across all active window ticks (with zero heap growth after init), and zero-panic
/// packet handling.
///
/// Security invariants:
/// - Rejects any batch or packet with `tick_id > clock.now() + MAX_TICK_LEAD` with
///   [`ConveyorError::FutureTick`] before touching `high_water_tick` or dedup state.
/// - Rejects any batch or packet with `tick_id < min_accepted_tick()` (`max(now - MAX_TICK_SKEW,
///   high_water_tick - (MAX_TICK_SKEW + MAX_TICK_LEAD))`) with [`ConveyorError::StaleTick`].
/// - Preserves per-tick deduplication tables across the entire 3-tick skew window `[now - 1, now + 1]`
///   so an early `now + 1` packet NEVER evicts `now` or `now - 1` cohort slots.
/// - Only advances `high_water_tick` or allocates a window slot AFTER authenticating `FS_1` +
///   Poly1305 AEAD, and rejects replayed packets within any active window tick with
///   [`HornetError::DuplicateSlotInTick`].
pub struct ConveyorEntryBatcher {
    relay: RelayNode,
    batch_size: usize,
    high_water_tick: Option<u64>,
    window_seen: [(Option<u64>, TickDedupSet); 3],
    clock: TickClock,
    stale_tick_rejected: u64,
    future_tick_rejected: u64,
    replay_rejected: u64,
    malformed_rejected: u64,
    /// When set, only circuits whose entry-hop pay session is a cohort member are admitted.
    cohort_guard: Option<StickyCohortGuard>,
    cohort_rejected: u64,
}

impl ConveyorEntryBatcher {
    /// Admit only circuits of `guard`'s cohort; membership moves only through
    /// [`StickyCohortGuard::advance_epoch`] and its churn cap.
    pub fn with_cohort_guard(mut self, guard: StickyCohortGuard) -> Self {
        self.cohort_guard = Some(guard);
        self
    }

    /// The cohort guard, to advance its epoch.
    pub fn cohort_guard_mut(&mut self) -> Option<&mut StickyCohortGuard> {
        self.cohort_guard.as_mut()
    }

    /// Authenticated packets refused because their circuit is not a cohort member.
    pub fn cohort_rejected(&self) -> u64 {
        self.cohort_rejected
    }

    fn admits_member(&mut self, session: &[u8; 32]) -> Result<(), ConveyorError> {
        if self.cohort_guard.as_ref().is_some_and(|g| !g.is_member(session)) {
            self.cohort_rejected += 1;
            return Err(ConveyorError::NotCohortMember);
        }
        Ok(())
    }

    pub fn new(mut relay: RelayNode, batch_size: usize, clock: TickClock) -> Self {
        let clk = clock.clone();
        relay.attach_tick_clock(move || clk.now());
        let _ = relay.advance_tick_from_clock();
        Self {
            relay,
            batch_size,
            high_water_tick: None,
            window_seen: std::array::from_fn(|_| (None, TickDedupSet::with_capacity(batch_size))),
            clock,
            stale_tick_rejected: 0,
            future_tick_rejected: 0,
            replay_rejected: 0,
            malformed_rejected: 0,
            cohort_guard: None,
            cohort_rejected: 0,
        }
    }

    pub fn future_tick_rejected(&self) -> u64 {
        self.future_tick_rejected
    }

    #[inline]
    fn min_accepted_tick_at(&self, now: u64) -> Option<u64> {
        self.high_water_tick.map(|hw| {
            let clock_min = now.saturating_sub(MAX_TICK_SKEW);
            let hw_min = hw.saturating_sub(MAX_TICK_SKEW + MAX_TICK_LEAD);
            clock_min.max(hw_min)
        })
    }

    /// Inclusive lower bound of the bounded `[now - MAX_TICK_SKEW, now + MAX_TICK_LEAD]` skew
    /// window once at least one authentic tick has been accepted (`0` before the first tick).
    pub fn min_accepted_tick(&self) -> u64 {
        self.min_accepted_tick_at(self.clock.now()).unwrap_or(0)
    }

    /// Enforce `[min_accepted_tick, now + MAX_TICK_LEAD]` and synchronize `self.relay`'s live tick.
    fn check_tick_window(&mut self, tick: u64) -> Result<u64, ConveyorError> {
        let now = self.clock.now();
        let _ = self.relay.advance_tick_from_clock();
        if tick > now.saturating_add(MAX_TICK_LEAD) {
            self.future_tick_rejected += 1;
            return Err(ConveyorError::FutureTick { tick, now });
        }
        if let Some(min_allowed) = self.min_accepted_tick_at(now) {
            if tick < min_allowed {
                self.stale_tick_rejected += 1;
                let current_tick = self.high_water_tick.map_or(now, |hw| hw.max(now));
                return Err(ConveyorError::StaleTick { tick, current_tick });
            }
            Ok(min_allowed)
        } else {
            Ok(0)
        }
    }

    #[inline]
    fn find_window_slot(&self, tick: u64) -> Option<usize> {
        self.window_seen
            .iter()
            .position(|(slot_tick, _)| *slot_tick == Some(tick))
    }

    /// Return the slot index tracking `tick`, recycling only an empty or expired (`< min_allowed`)
    /// slot so active `[now - 1, now + 1]` dedup tables are never evicted.
    fn ensure_window_slot(&mut self, tick: u64, min_allowed: u64) -> usize {
        if let Some(idx) = self.find_window_slot(tick) {
            return idx;
        }
        let idx = self
            .window_seen
            .iter()
            .position(|(t, _)| t.is_none())
            .or_else(|| {
                self.window_seen
                    .iter()
                    .position(|(t, _)| t.is_some_and(|st| st < min_allowed))
            })
            .unwrap_or_else(|| {
                self.window_seen
                    .iter()
                    .enumerate()
                    .min_by_key(|(_, (t, _))| t.unwrap_or(0))
                    .map(|(i, _)| i)
                    .unwrap_or(0)
            });
        self.window_seen[idx].0 = Some(tick);
        self.window_seen[idx].1.reset_tick();
        idx
    }

    fn ingest_in_window(
        &mut self,
        tick: u64,
        min_allowed: u64,
        wire: &mut [u8],
    ) -> Result<(u32, RelayCircuitTag), ConveyorError> {
        let mut session = [0u8; 32];
        let slot = self.find_window_slot(tick);
        let seen = slot.map(|idx| &mut self.window_seen[idx].1);
        match self.relay.forward_hop(wire, seen, Some(&mut session)) {
            Ok((next_hop, token, circuit)) => {
                // A non-member never opens a window slot or moves the high-water tick, and neither
                // does a packet that failed to authenticate.
                self.admits_member(&session)?;
                if slot.is_none() {
                    let idx = self.ensure_window_slot(tick, min_allowed);
                    self.window_seen[idx].1.insert(&token);
                    self.high_water_tick = Some(self.high_water_tick.map_or(tick, |hw| hw.max(tick)));
                }
                Ok((next_hop, circuit))
            }
            Err(e) => {
                if e == HornetError::DuplicateSlotInTick {
                    self.replay_rejected += 1;
                } else {
                    self.malformed_rejected += 1;
                }
                Err(ConveyorError::Hornet(e))
            }
        }
    }

    /// [`Self::ingest_in_window`] of a parsed packet.
    fn ingest_packet_in_window(&mut self, min_allowed: u64, pkt: &mut ForwardPacket) -> Result<u32, ConveyorError> {
        let mut wire = pkt.to_wire();
        let (next_hop, _) = self.ingest_in_window(pkt.tick_id, min_allowed, &mut wire)?;
        pkt.update_from_hop(&wire);
        Ok(next_hop)
    }

    /// Highest authenticated tick accepted so far across the bounded skew window.
    pub fn high_water_tick(&self) -> Option<u64> {
        self.high_water_tick
    }

    /// Alias for [`Self::high_water_tick`].
    pub fn current_tick_id(&self) -> Option<u64> {
        self.high_water_tick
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

    /// Number of distinct authentic slots accepted so far for `tick` (if tracked in the active
    /// `[now - MAX_TICK_SKEW, now + MAX_TICK_LEAD]` window).
    pub fn seen_in_tick(&self, tick: u64) -> usize {
        self.find_window_slot(tick)
            .map(|idx| self.window_seen[idx].1.len_in_tick())
            .unwrap_or(0)
    }

    /// Number of distinct authentic slots accepted so far in the high-water tick.
    pub fn seen_in_current_tick(&self) -> usize {
        self.high_water_tick
            .map(|hw| self.seen_in_tick(hw))
            .unwrap_or(0)
    }

    /// Begin or continue processing a batch for `tick_id` within the bounded skew window.
    /// Rejects ticks outside `[min_accepted_tick(), now + MAX_TICK_LEAD]` and preserves all
    /// active in-window dedup sets without eviction.
    pub fn begin_batch(&mut self, tick_id: u64) -> Result<(), ConveyorError> {
        let min_allowed = self.check_tick_window(tick_id)?;
        let _ = self.ensure_window_slot(tick_id, min_allowed);
        self.high_water_tick = Some(self.high_water_tick.map_or(tick_id, |hw| hw.max(tick_id)));
        Ok(())
    }

    /// Verify and unwrap one forward packet belonging to an active batch of `batch_tick_id`.
    /// Rejects out-of-window ticks, cross-tick smuggling (`pkt.tick_id != batch_tick_id`),
    /// same-tick duplicates, and tampered/malformed packets.
    pub fn ingest_batch_packet(
        &mut self,
        batch_tick_id: u64,
        pkt: &mut ForwardPacket,
    ) -> Result<u32, ConveyorError> {
        let min_allowed = self.check_tick_window(pkt.tick_id)?;
        if pkt.tick_id != batch_tick_id {
            self.malformed_rejected += 1;
            return Err(ConveyorError::TickMismatch {
                packet_tick: pkt.tick_id,
                batch_tick: batch_tick_id,
            });
        }
        self.ingest_packet_in_window(min_allowed, pkt)
    }

    /// Verify and unwrap a standalone forward packet within `[now - MAX_TICK_SKEW, now + MAX_TICK_LEAD]`.
    ///
    /// Anti-DoS invariant: when `pkt.tick_id` does not yet have a window slot, `FS_1` and Poly1305
    /// AEAD MUST verify BEFORE allocating a slot or advancing `high_water_tick`, and an early
    /// `now + 1` packet NEVER evicts active `now` or `now - 1` cohort dedup state.
    pub fn ingest_packet(&mut self, pkt: &mut ForwardPacket) -> Result<u32, ConveyorError> {
        let min_allowed = self.check_tick_window(pkt.tick_id)?;
        self.ingest_packet_in_window(min_allowed, pkt)
    }

    /// Authenticate and unwrap one packet of a candidate `batch_tick_id` batch in place, on its
    /// wire bytes. Only an authentic packet opens a window slot or advances `high_water_tick`.
    /// Also returns this relay's [`RelayCircuitTag`] for the packet's circuit, which `R_1` uses to
    /// hand the circuit's reply back to the session that submitted it.
    pub(crate) fn ingest_batch_wire(
        &mut self,
        batch_tick_id: u64,
        wire: &mut [u8],
    ) -> Result<(u32, RelayCircuitTag), ConveyorError> {
        let min_allowed = self.check_tick_window(batch_tick_id)?;
        let packet_tick = wire_tick(wire)?;
        if packet_tick != batch_tick_id {
            let _ = self.check_tick_window(packet_tick)?;
            self.malformed_rejected += 1;
            return Err(ConveyorError::TickMismatch { packet_tick, batch_tick: batch_tick_id });
        }
        self.ingest_in_window(batch_tick_id, min_allowed, wire)
    }

    /// Process a full batch for `batch_tick_id`, rejecting out-of-window batches with
    /// [`ConveyorError::StaleTick`] / [`ConveyorError::FutureTick`] and silently dropping any
    /// duplicate, mismatched-tick, or malformed individual packets.
    /// Does not advance `high_water_tick` unless at least one packet authenticates under `FS_1` + AEAD.
    pub fn process_batch(
        &mut self,
        batch_tick_id: u64,
        packets: Vec<ForwardPacket>,
    ) -> Result<Vec<ForwardPacket>, ConveyorError> {
        let _ = self.check_tick_window(batch_tick_id)?;
        let mut accepted = Vec::with_capacity(packets.len().min(self.batch_size));
        let mut wire = Vec::new();
        for mut pkt in packets {
            if accepted.len() >= self.batch_size {
                self.malformed_rejected += 1;
                continue;
            }
            pkt.write_wire(&mut wire);
            if self.ingest_batch_wire(batch_tick_id, &mut wire).is_ok() {
                pkt.update_from_hop(&wire);
                accepted.push(pkt);
            }
        }
        Ok(accepted)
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
/// enforces monotonic tick progression and upstream tick-lead bounds (`[t_start, t_end)` and
/// `MAX_TICK_LEAD`, preventing a compromised `R_1` from poisoning `last_flushed_tick` with
/// `u64::MAX`), preserves `tick_seen` across sub-batches of the same tick, rejects active
/// tampers/floods, pads to exact cohort size `B` with standard-Sphinx opaque cover frames, and
/// applies an OS-entropy Fisher-Yates shuffle.
pub struct ConveyorMiddleBatcher {
    relay: RelayNode,
    batch_size: usize,
    cover_pool: CoverCircuitPool,
    t_start: u32,
    t_end: u32,
    clock: Option<TickClock>,
    current_tick_id: Option<u64>,
    last_flushed_tick: Option<u64>,
    future_tick_rejected: u64,
    cover_cursor: usize,
    tick_seen: TickDedupSet,
    /// Unwrapped packets of the open tick, as wire bytes.
    accepted: Vec<Vec<u8>>,
    tamper_rejected: usize,
}

impl ConveyorMiddleBatcher {
    pub fn new(relay: RelayNode, batch_size: usize, cover_pool: CoverCircuitPool) -> Self {
        let t_start = cover_pool.t_start;
        let t_end = cover_pool.t_end;
        Self {
            relay,
            batch_size,
            cover_pool,
            t_start,
            t_end,
            clock: None,
            current_tick_id: None,
            last_flushed_tick: None,
            future_tick_rejected: 0,
            cover_cursor: 0,
            tick_seen: TickDedupSet::with_capacity(batch_size),
            accepted: Vec::with_capacity(batch_size),
            tamper_rejected: 0,
        }
    }

    /// Construct a middle batcher anchored to a relay-local [`TickClock`] so upstream ticks
    /// exceeding `clock.now() + MAX_TICK_LEAD` are rejected before mutating `current_tick_id`
    /// or `last_flushed_tick`, and attach `clock` onto `relay` for live tick enforcement.
    pub fn with_clock(
        mut relay: RelayNode,
        batch_size: usize,
        cover_pool: CoverCircuitPool,
        clock: TickClock,
    ) -> Self {
        let clk = clock.clone();
        relay.attach_tick_clock(move || clk.now());
        let _ = relay.advance_tick_from_clock();
        let mut s = Self::new(relay, batch_size, cover_pool);
        s.clock = Some(clock);
        s
    }

    pub fn future_tick_rejected(&self) -> u64 {
        self.future_tick_rejected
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

    /// Begin or continue a cohort tick, enforcing epoch bounds `[t_start, t_end)`, upstream tick
    /// lead `tick_id <= current_tick + MAX_TICK_LEAD` (preventing a compromised `R_1` from sending
    /// `u64::MAX` to brick `last_flushed_tick`), monotonic `tick_id`, and no re-opening of any
    /// already-flushed tick (`tick_id <= last_flushed_tick`).
    pub fn begin_batch(&mut self, tick_id: u64) -> Result<(), ConveyorError> {
        if tick_id < self.t_start as u64 || tick_id >= self.t_end as u64 {
            self.future_tick_rejected += 1;
            return Err(ConveyorError::EpochClosed {
                tick: tick_id,
                t_end: self.t_end,
            });
        }
        if let Some(ref clock) = self.clock {
            let _ = self.relay.advance_tick_from_clock();
            let now = clock.now();
            if tick_id > now.saturating_add(MAX_TICK_LEAD) {
                self.future_tick_rejected += 1;
                return Err(ConveyorError::FutureTick { tick: tick_id, now });
            }
        } else if let Some(cur) = self.current_tick_id.or(self.last_flushed_tick) {
            if tick_id > cur.saturating_add(MAX_TICK_LEAD) {
                self.future_tick_rejected += 1;
                return Err(ConveyorError::FutureTick {
                    tick: tick_id,
                    now: cur,
                });
            }
        }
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
    pub fn ingest(&mut self, pkt: ForwardPacket) -> Result<u32, ConveyorError> {
        self.ingest_wire(pkt.to_wire(), None)
    }

    /// [`Self::ingest`] for a relay paid per forwarded cell. After the packet authenticates, its
    /// circuit's pay session is charged one cell in `pay`
    /// ([`RelayPayTable::admit_cell`]); a cell beyond the session's unpaid window is dropped like a
    /// tampered one, so `flush_tick` fills its slot with cover and the batch looks the same.
    pub fn ingest_paid(&mut self, pkt: ForwardPacket, pay: &mut RelayPayTable) -> Result<u32, ConveyorError> {
        self.ingest_wire(pkt.to_wire(), Some(pay))
    }

    /// Ingest one packet as wire bytes, unwrapping it in place.
    fn ingest_wire(&mut self, mut wire: Vec<u8>, pay: Option<&mut RelayPayTable>) -> Result<u32, ConveyorError> {
        let result = self.try_ingest(&mut wire, pay);
        match result {
            Ok(_) => self.accepted.push(wire),
            Err(_) => self.tamper_rejected += 1,
        }
        result
    }

    fn try_ingest(&mut self, wire: &mut [u8], pay: Option<&mut RelayPayTable>) -> Result<u32, ConveyorError> {
        // Tick and capacity first: no cryptography for a packet that cannot be kept.
        let tick = wire_tick(wire)?;
        if self.current_tick_id != Some(tick) || self.last_flushed_tick.is_some_and(|fl| tick <= fl) {
            let cur = u32::try_from(self.current_tick_id.unwrap_or(0)).unwrap_or(u32::MAX);
            return Err(HornetError::TickOutOfRange { tick, t_start: cur, t_end: cur.saturating_add(1) }.into());
        }
        if self.accepted.len() >= self.batch_size {
            return Err(HornetError::DuplicateSlotInTick.into());
        }
        let mut session = [0u8; 32];
        let (next_hop, _, _) = self.relay.forward_hop(wire, Some(&mut self.tick_seen), Some(&mut session))?;
        if let Some(pay) = pay {
            pay.admit_cell(&session, self.cover_pool.class).map_err(ConveyorError::RelayPay)?;
        }
        Ok(next_hop)
    }

    /// Complete and seal the tick: inject valid cover frames for every rejected or idle slot until
    /// `batch.len() == batch_size`, apply an OS-entropy Fisher-Yates permutation, and permanently
    /// seal `tick_id` (`last_flushed_tick = Some(tick_id)`) so no second sub-batch can ever flush
    /// under `tick_id`.
    pub fn flush_tick(&mut self, tick_id: u64) -> Result<(Vec<ForwardPacket>, TickFlushStats), ConveyorError> {
        let (wires, stats) = self.flush_tick_wire(tick_id)?;
        let packets = wires.iter().map(|w| ForwardPacket::from_wire(w)).collect::<Result<_, _>>()?;
        Ok((packets, stats))
    }

    /// [`Self::flush_tick`], leaving the packets as wire bytes.
    fn flush_tick_wire(&mut self, tick_id: u64) -> Result<(Vec<Vec<u8>>, TickFlushStats), ConveyorError> {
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
                out.push(self.cover_pool.build_cover_frame(tick_id, tok_idx)?.to_wire());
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
/// Wire sentinel in `R_1 -> Client` response header indicating [`ConveyorError::Unauthenticated`].
const BWD_SENTINEL_UNAUTHENTICATED: u32 = u32::MAX - 2;
/// Hard upper bound on any single backward packet wire length accepted off TCP (`512 KiB` cell + overhead).
const MAX_BWD_WIRE_BYTES: usize = CellClass::Stamped512KiB.backward_wire_bytes() + 1024;
/// Bound on one nested setup cell, including optional per-hop epoch passes.
const MAX_NESTED_SETUP_CELL_BYTES: usize = 4 * 1024 * 1024;
/// Nested setup replies contain three fixed-size setup replies plus AEAD framing.
const MAX_NESTED_SETUP_REPLY_BYTES: usize = 16 * 1024;
/// Maximum setup sessions retained by one relay accept loop before it reaps the oldest.
const MAX_NESTED_SETUP_SESSIONS: usize = 64;

/// Configuration for [`LiveTcpConveyor`] tick-deadline cohort mixing, relay clock, and fault hooks.
#[derive(Clone, Debug)]
pub struct ConveyorConfig {
    /// Duration `R_1` and `R_2` hold an open `tick_id` window to coalesce concurrent cohort
    /// submissions before sealing, cover-padding to `B`, and Fisher-Yates permuting as one batch.
    /// The window closes only at this absolute deadline or as soon as `batch_size` authenticated
    /// frames arrive; a submission for a newer tick waits for it and never closes it early.
    pub tick_mix_window: Duration,
    /// External epoch tick schedule for all three relays. `None` uses the conveyor's own
    /// [`ManualTickClock`], which only its owner moves ([`LiveTcpConveyor::advance_tick`]); no
    /// client submission ever moves a relay clock.
    pub r1_clock: Option<TickClock>,
    /// Adversarial fault-injection hooks for relay resilience tests.
    pub faults: ConveyorFaults,
    /// Opaque payload format for `R_2`-injected cover cells (`UniformRandom` for symmetric
    /// `worker_key` E2E cohorts; `SealedPq` for stateless multi-client sealed-box gateways).
    pub cover_format: CoverPayloadFormat,
    /// `R_1` admits only circuits of this sticky cohort (keyed by entry-hop pay session).
    pub r1_cohort_guard: Option<StickyCohortGuard>,
    /// `R_2` charges every forwarded cell to its circuit's pay session here
    /// ([`ConveyorMiddleBatcher::ingest_paid`]); cells past a session's unpaid window are replaced
    /// by cover. The table's ticks arrive by the relay's own channel.
    pub r2_pay_table: Option<Arc<Mutex<RelayPayTable>>>,
}

impl Default for ConveyorConfig {
    fn default() -> Self {
        Self {
            tick_mix_window: DEFAULT_TICK_MIX_WINDOW,
            r1_clock: None,
            faults: ConveyorFaults::default(),
            cover_format: CoverPayloadFormat::UniformRandom,
            r1_cohort_guard: None,
            r2_pay_table: None,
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
    /// Exactly one backward cell per frame `R_1` forwarded for this session this tick.
    Replies(Vec<BackwardPacket>),
    StaleTick { tick: u64, current_tick: u64 },
    EpochClosed { tick: u64, t_end: u32 },
    /// `20 B` sentinel: [`BWD_SENTINEL_UNAUTHENTICATED`].
    Refused { tick: u64, sentinel: u32 },
}

/// One client session waiting on an open tick, with the circuits `R_1` forwarded for it.
struct TickWaiter {
    reply_tx: mpsc::SyncSender<ClientOutcome>,
    circuits: Vec<RelayCircuitTag>,
}

struct OpenTickWindow {
    tick_id: u64,
    deadline: Instant,
    accepted_count: usize,
    raw_slot_cursor: usize,
    waiters: Vec<TickWaiter>,
}

fn write_bounded_frame(w: &mut impl Write, bytes: &[u8]) -> io::Result<()> {
    let len = u32::try_from(bytes.len())
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "frame exceeds u32 length"))?;
    w.write_all(&len.to_le_bytes())?;
    w.write_all(bytes)
}

fn read_bounded_frame(r: &mut impl Read, max_len: usize) -> io::Result<Vec<u8>> {
    let mut len_buf = [0u8; 4];
    r.read_exact(&mut len_buf)?;
    let len = u32::from_le_bytes(len_buf) as usize;
    if len == 0 || len > max_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "invalid bounded frame length"));
    }
    let mut out = vec![0u8; len];
    r.read_exact(&mut out)?;
    Ok(out)
}

fn serve_nested_setup_connection(
    mut stream: TcpStream,
    relay: RelayNode,
    next_setup_addr: Option<SocketAddr>,
    hop_index: u8,
) -> io::Result<()> {
    stream.set_nodelay(true)?;
    stream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
    stream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
    let cell = read_bounded_frame(&mut stream, MAX_NESTED_SETUP_CELL_BYTES)?;
    let opened = relay
        .process_nested_setup_cell(hop_index, &cell)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
    let downstream_reply = if let Some(addr) = next_setup_addr {
        let mut downstream = TcpStream::connect_timeout(&addr, TCP_IO_TIMEOUT)?;
        downstream.set_nodelay(true)?;
        downstream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
        downstream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
        write_bounded_frame(&mut downstream, &opened.next_cell)?;
        read_bounded_frame(&mut downstream, MAX_NESTED_SETUP_REPLY_BYTES)?
    } else {
        Vec::new()
    };
    let reply = opened
        .seal_reply(&downstream_reply)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?;
    write_bounded_frame(&mut stream, &reply)
}

fn spawn_nested_setup_listener(
    listener: TcpListener,
    relay: RelayNode,
    next_setup_addr: Option<SocketAddr>,
    hop_index: u8,
    stop: Arc<AtomicBool>,
) -> JoinHandle<()> {
    thread::spawn(move || {
        let mut sessions: Vec<JoinHandle<()>> = Vec::new();
        while !stop.load(Ordering::Acquire) {
            let Ok((stream, _)) = listener.accept() else { break };
            if stop.load(Ordering::Acquire) {
                break;
            }
            if sessions.len() >= MAX_NESTED_SETUP_SESSIONS {
                let oldest = sessions.remove(0);
                let _ = oldest.join();
            }
            let relay = relay.clone();
            sessions.push(thread::spawn(move || {
                let _ = serve_nested_setup_connection(stream, relay, next_setup_addr, hop_index);
            }));
        }
        for session in sessions {
            let _ = session.join();
        }
    })
}

/// Bidirectional live TCP 3-relay conveyor cluster (`R_1 -> R_2 Fisher-Yates + Cover-Fill -> R_3 -> Handler`)
/// with `SURB-AHDR` return routing (`Handler -> R_3 -> R_2 -> R_1 -> Client`).
///
/// Concurrent clients submitting frames for the same `tick_id` within `tick_mix_window` are
/// coalesced across `R_1 -> R_2`, padded to exact `batch_size` with `R_3`-valid cover frames, and
/// Fisher-Yates shuffled together in a single unified cohort tick flush (at most one flush per
/// `tick_id`). The exact `batch_size` cohort of fixed-size `SURB-AHDR` backward frames returns to
/// `R_1`, which hands each submitting session one backward frame per frame it forwarded for it.
pub struct LiveTcpConveyor {
    pub entry_addr: SocketAddr,
    /// The relays' secret state stays inside the conveyor: clients build circuits from
    /// [`Self::relay_publics`].
    relays: [RelayNode; HOPS],
    setup_addrs: [SocketAddr; HOPS],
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
        let pool_cap = batch_size.saturating_mul(4);
        let cover_pool = CoverCircuitPool::provision_via_sphinx(
            &relays[2],
            relays[1].id,
            cohort_id,
            t_start,
            t_end,
            worker_id,
            pool_cap,
            class,
        )?
        .with_cover_format(config.cover_format);
        let w_return_pool = CoverReturnPool::provision(
            &relays,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        let r3_return_pool = CoverReturnPool::provision(
            &relays,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        let r2_bwd_pool = R1CoverBackwardPool::provision(
            &relays[0],
            relays[1].id,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        Self::start_with_pools(
            relays,
            cohort_id,
            t_start,
            t_end,
            batch_size,
            class,
            config,
            cover_pool,
            w_return_pool,
            r3_return_pool,
            r2_bwd_pool,
            worker_handler,
        )
    }

    /// Start a live 3-relay TCP conveyor with relay `EpochPass` enforcement active: every internal
    /// cover-pool Sphinx setup (`CoverCircuitPool` at `R_3`, `CoverReturnPool` across `R_1..R_3`,
    /// and `R1CoverBackwardPool` at `R_1`) is provisioned with valid blind mint [`EpochPass`]es
    /// verified and spent through `verifiers`, making cover setups indistinguishable from client
    /// setups at every relay.
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_pass_enforcement<F, M>(
        relays: [RelayNode; HOPS],
        verifiers: &mut [&mut RelayStampVerifier; HOPS],
        mut mint_pass: M,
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
        M: FnMut(u32) -> Result<EpochPass, StampError>,
    {
        if batch_size == 0 {
            return Err(ConveyorError::CohortSizeMismatch { have: 0, want: 1 });
        }
        let pool_cap = batch_size.saturating_mul(4);
        let r3_cov_passes: Vec<EpochPass> = (0..pool_cap)
            .map(|_| mint_pass(relays[2].id).map_err(HornetError::from))
            .collect::<Result<_, _>>()?;
        let cover_pool = CoverCircuitPool::provision_via_sphinx_with_passes(
            &relays[2],
            relays[1].id,
            verifiers[2],
            &r3_cov_passes,
            cohort_id,
            t_start,
            t_end,
            worker_id,
            pool_cap,
            class,
        )?
        .with_cover_format(config.cover_format);

        let mut mint_3hop = |count: usize| -> Result<Vec<[EpochPass; HOPS]>, HornetError> {
            let mut out = Vec::with_capacity(count);
            for _ in 0..count {
                out.push([
                    mint_pass(relays[0].id)?,
                    mint_pass(relays[1].id)?,
                    mint_pass(relays[2].id)?,
                ]);
            }
            Ok(out)
        };
        let w_ret_passes = mint_3hop(pool_cap)?;
        let w_return_pool = CoverReturnPool::provision_with_passes(
            &relays,
            verifiers,
            &w_ret_passes,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        let r3_ret_passes = mint_3hop(pool_cap)?;
        let r3_return_pool = CoverReturnPool::provision_with_passes(
            &relays,
            verifiers,
            &r3_ret_passes,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        let r1_bwd_passes: Vec<EpochPass> = (0..pool_cap)
            .map(|_| mint_pass(relays[0].id).map_err(HornetError::from))
            .collect::<Result<_, _>>()?;
        let r2_bwd_pool = R1CoverBackwardPool::provision_with_passes(
            &relays[0],
            relays[1].id,
            verifiers[0],
            &r1_bwd_passes,
            cohort_id,
            t_start,
            t_end,
            pool_cap,
            class,
        )?;
        Self::start_with_pools(
            relays,
            cohort_id,
            t_start,
            t_end,
            batch_size,
            class,
            config,
            cover_pool,
            w_return_pool,
            r3_return_pool,
            r2_bwd_pool,
            worker_handler,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn start_with_pools<F>(
        mut relays: [RelayNode; HOPS],
        cohort_id: u32,
        t_start: u32,
        t_end: u32,
        batch_size: usize,
        class: CellClass,
        config: ConveyorConfig,
        cover_pool: CoverCircuitPool,
        w_return_pool: CoverReturnPool,
        r3_return_pool: CoverReturnPool,
        r2_bwd_pool: R1CoverBackwardPool,
        worker_handler: F,
    ) -> Result<Self, ConveyorError>
    where
        F: Fn(u64, Vec<Vec<u8>>) -> Vec<BackwardPacket> + Send + 'static,
    {
        let tick_mix_window = config.tick_mix_window;
        let faults = config.faults;
        let r1_cohort_guard = config.r1_cohort_guard.clone();
        let r2_pay_table = config.r2_pay_table.clone();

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
        let l_setup_r3 = TcpListener::bind("127.0.0.1:0")?;
        let l_setup_r2 = TcpListener::bind("127.0.0.1:0")?;
        let l_setup_r1 = TcpListener::bind("127.0.0.1:0")?;
        let setup_addrs = [
            l_setup_r1.local_addr()?,
            l_setup_r2.local_addr()?,
            l_setup_r3.local_addr()?,
        ];

        let stop = Arc::new(AtomicBool::new(false));
        let r1_stale_tick_rejected_count = Arc::new(AtomicU64::new(0));
        let r1_replay_rejected_count = Arc::new(AtomicU64::new(0));
        let r1_drop_count = Arc::new(AtomicU64::new(0));
        let r2_tamper_count = Arc::new(AtomicU64::new(0));
        let r2_cover_injected_count = Arc::new(AtomicU64::new(0));
        let r3_drop_count = Arc::new(AtomicU64::new(0));
        let tick_clock = ManualTickClock::new(t_start as u64);
        let r1_clock = config.r1_clock.unwrap_or_else(|| tick_clock.clock());
        let r2_clock = r1_clock.clone();
        let r3_clock = r1_clock.clone();

        // Attach the live tick clock onto all 3 relays BEFORE cloning into worker threads so
        // `self.relays[i].current_tick()` and each relay thread stay synchronized in lockstep.
        for r in &mut relays {
            let clk = r1_clock.clone();
            r.attach_tick_clock(move || clk.now());
            let _ = r.advance_tick_from_clock();
        }

        let t_setup3 = spawn_nested_setup_listener(
            l_setup_r3,
            relays[2].clone(),
            None,
            2,
            stop.clone(),
        );
        let t_setup2 = spawn_nested_setup_listener(
            l_setup_r2,
            relays[1].clone(),
            Some(setup_addrs[2]),
            1,
            stop.clone(),
        );
        let t_setup1 = spawn_nested_setup_listener(
            l_setup_r1,
            relays[0].clone(),
            Some(setup_addrs[1]),
            0,
            stop.clone(),
        );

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
                let _ = r3.advance_tick_from_clock();
                // Enforce epoch bounds and relay-local MAX_TICK_LEAD at R_3 so a malicious
                // upstream relay cannot poison `current_tick_id` with `u64::MAX`.
                let future_or_oob = batch_tick_id < t_start as u64
                    || batch_tick_id >= t_end as u64
                    || batch_tick_id > r3_clock.now().saturating_add(MAX_TICK_LEAD);
                let stale_batch = if future_or_oob {
                    true
                } else {
                    match current_tick_id {
                        Some(cur) if batch_tick_id < cur => true,
                        Some(cur) if batch_tick_id == cur => false,
                        Some(_) | None => {
                            current_tick_id = Some(batch_tick_id);
                            seen.reset_tick();
                            bwd_seen.reset_tick();
                            r3_bwd_cursor = 0;
                            false
                        }
                    }
                };

                // Keep the batch barrier, but send from each unwrapped frame's own payload.
                let mut unwrapped = Vec::with_capacity(batch_size);
                for _ in 0..batch_size {
                    let mut raw = vec![0u8; fwd_wire_len];
                    if sin.read_exact(&mut raw).is_err() {
                        return;
                    }
                    if stale_batch || wire_tick(&raw) != Ok(batch_tick_id)
                        || r3.process_forward_wire(&mut raw, &mut seen).is_err()
                    {
                        r3_drop_ctr.fetch_add(1, Ordering::Relaxed);
                        OsRng.fill_bytes(&mut raw[FWD_WIRE_HDR_LEN..]);
                    }
                    unwrapped.push(raw);
                }
                if future_or_oob {
                    let cover_replies: Vec<BackwardPacket> = (0..batch_size)
                        .map(|_| build_random_cover_backward(batch_tick_id, cohort_id, class))
                        .collect();
                    if write_bwd_batch(&mut sin, &cover_replies).is_err() {
                        break;
                    }
                    continue;
                }
                if sout.write_all(&tick_hdr).is_err() {
                    break;
                }
                for frame in unwrapped {
                    if sout.write_all(&frame[FWD_WIRE_HDR_LEN..]).is_err() {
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
            let mut batcher =
                ConveyorMiddleBatcher::with_clock(r2.clone(), batch_size, cover_pool, r2_clock);
            let mut bwd_seen = TickDedupSet::with_capacity(batch_size);
            let mut last_bwd_tick: Option<u64> = None;
            let mut r2_bwd_cursor = 0usize;
            let mut open_tick_started: Option<(u64, Instant)> = None;
            let mut pending_stale_tamper = 0usize;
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
                            let mut wire = vec![0u8; fwd_wire_len];
                            if sin.read_exact(&mut wire).is_err() {
                                return;
                            }
                            if !batch_ok {
                                pending_stale_tamper = pending_stale_tamper.saturating_add(1);
                                continue;
                            }
                            let mut table = r2_pay_table.as_ref().map(|t| t.lock().unwrap_or_else(|e| e.into_inner()));
                            let _ = batcher.ingest_wire(wire, table.as_deref_mut());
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

                        let shuffled = match batcher.flush_tick_wire(tick_id) {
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
                            Err(
                                ConveyorError::FutureTick { .. }
                                | ConveyorError::EpochClosed { .. },
                            ) => {
                                // Out-of-epoch or excessive future-lead tick from compromised R_1:
                                // reject without poisoning `last_flushed_tick` or forwarding to R_3.
                                tamper_ctr.fetch_add(
                                    pending_stale_tamper.max(1) as u64,
                                    Ordering::Relaxed,
                                );
                                pending_stale_tamper = 0;
                                let cover_replies: Vec<BackwardPacket> = (0..batch_size)
                                    .map(|_| {
                                        build_random_cover_backward(tick_id, cohort_id, class)
                                    })
                                    .collect();
                                if write_bwd_batch(&mut sin, &cover_replies).is_err() {
                                    break;
                                }
                                continue;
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
                                        cov.push(f.to_wire());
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
                        for (idx, mut wire) in shuffled.into_iter().enumerate() {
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
            let mut entry = ConveyorEntryBatcher::new(r1.clone(), batch_size, r1_clock);
            if let Some(guard) = r1_cohort_guard {
                entry = entry.with_cohort_guard(guard);
            }
            let mut last_flushed_tick: Option<u64> = None;
            let mut bwd_seen = TickDedupSet::with_capacity(batch_size);
            let mut last_bwd_tick: Option<u64> = None;
            let mut open_window: Option<OpenTickWindow> = None;
            // Submissions for a tick newer than the open window, held until that window closes at
            // its own deadline (or full B). At most one per client session: each session's reader
            // blocks on its reply, and sessions are capped at MAX_CONCURRENT_CLIENT_SESSIONS.
            let mut deferred: VecDeque<R1Event> = VecDeque::new();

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
                let Ok(replies) = read_bwd_batch(sout, max_bwd_count, MAX_BWD_WIRE_BYTES)
                else {
                    return false;
                };
                if *last_bwd_tick != Some(win.tick_id) {
                    *last_bwd_tick = Some(win.tick_id);
                    bwd_seen.reset_tick();
                }
                // Per-session reply routing. Each waiter gets exactly one backward cell per frame
                // R_1 forwarded for it, never the whole B-cell batch, so a tick's reply egress is
                // at most B cells however many sessions share it (broadcasting was B cells per
                // waiter: O(B^2) bytes a tick, which forced a waiter cap that locked a B-member
                // 512 KiB cohort out of its own tick).
                //
                // Unlinkability: this tells nobody anything they did not already know.
                // - R_1 itself: both FS directions of a circuit open here under that circuit's one
                //   pre-screen cookie and resolve to the same RelayCircuitTag (and k_fwd, k_bwd both
                //   derive from the hop key R_1 set up), and R_1 already knows which session sent
                //   each forward frame. Matching reply to session is a link R_1 holds regardless.
                // - A client-link observer: a session's reply count equals the count of frames R_1
                //   forwarded for it, already visible on the forward link; every cell is the fixed
                //   class size, re-encrypted under R_1's backward layer so it cannot be matched to an
                //   R_2 -> R_1 cell, and padded below with fresh random cover when its owned reply
                //   was dropped upstream, so the count never depends on the worker or on tampering.
                // - The client: it now sees only its own cells instead of every member's.
                let owner: HashMap<RelayCircuitTag, usize> = win
                    .waiters
                    .iter()
                    .enumerate()
                    .flat_map(|(w_idx, w)| w.circuits.iter().map(move |c| (*c, w_idx)))
                    .collect();
                let mut routed: Vec<Vec<BackwardPacket>> = win
                    .waiters
                    .iter()
                    .map(|w| Vec::with_capacity(w.circuits.len()))
                    .collect();
                for mut bpkt in replies {
                    let processed = (bpkt.tick_id == win.tick_id)
                        .then(|| r1.process_backward_inner(&mut bpkt, Some(&mut *bwd_seen)));
                    match processed {
                        // Authentic replies on circuits that sent nothing this tick (R_2's
                        // substitute cover, return-pool cover circuits) have no session to go to.
                        Some(Ok((_, circuit))) => {
                            if let Some(&w_idx) = owner.get(&circuit) {
                                routed[w_idx].push(bpkt);
                            }
                        }
                        _ => {
                            r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
                *last_flushed_tick = Some(win.tick_id);
                for (waiter, mut cells) in win.waiters.into_iter().zip(routed) {
                    // `bwd_seen` admits one backward cell per circuit per tick and each circuit
                    // has one owner, so a session never owns more cells than circuits it sent.
                    debug_assert!(cells.len() <= waiter.circuits.len());
                    while cells.len() < waiter.circuits.len() {
                        cells.push(build_random_cover_backward(win.tick_id, cohort_id, class));
                    }
                    cells.shuffle(&mut OsRng);
                    let _ = waiter.reply_tx.send(ClientOutcome::Replies(cells));
                }
                true
            };

            // No authentic packet: a `20 B` sentinel, never `B` backward packets to amplify.
            let send_unauthenticated = |tick: u64, reply_tx: mpsc::SyncSender<ClientOutcome>| {
                let _ = reply_tx.send(ClientOutcome::Refused { tick, sentinel: BWD_SENTINEL_UNAUTHENTICATED });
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
                    // A held submission for this (or an older) tick is handled before waiting.
                    let held = deferred
                        .iter()
                        .position(|ev| {
                            matches!(ev, R1Event::Submission { batch_tick_id, .. } if *batch_tick_id <= win.tick_id)
                        })
                        .and_then(|pos| deferred.remove(pos));
                    match held {
                        Some(ev) => Ok(ev),
                        None => ev_rx.recv_timeout(win.deadline - now),
                    }
                } else if let Some(ev) = deferred.pop_front() {
                    Ok(ev)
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
                            if batch_tick_id < entry.min_accepted_tick() {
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
                        if let Some(ref win) = open_window {
                            if batch_tick_id < win.tick_id {
                                r1_stale_ctr.fetch_add(1, Ordering::Relaxed);
                                let _ = reply_tx.send(ClientOutcome::StaleTick {
                                    tick: batch_tick_id,
                                    current_tick: win.tick_id,
                                });
                                continue;
                            }
                        }

                        // A strictly-newer tick never ends the open window early: it is held until
                        // that window closes at its own absolute deadline (or at a full B). Ending it
                        // on the first authenticated newer-tick frame let one insider sending T then
                        // T+1 cut tick T's mixing short and turn every later honest T submitter
                        // stale. A quorum of newer-tick senders would not fix that soundly (an
                        // insider can hold several circuits, and it would still need this hold for
                        // sub-quorum submissions), and the absolute window already bounds how long
                        // T+1 waits: at most `tick_mix_window`.
                        if open_window
                            .as_ref()
                            .is_some_and(|win| batch_tick_id > win.tick_id)
                        {
                            deferred.push_back(R1Event::Submission {
                                batch_tick_id,
                                raw_frames,
                                reply_tx,
                            });
                            continue;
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
                        let mut circuits: Vec<RelayCircuitTag> =
                            Vec::with_capacity(raw_frames.len().min(slots_left));
                        let raw_count = raw_frames.len();
                        for (rel_idx, mut wire) in raw_frames.into_iter().enumerate() {
                            let slot_idx = base_slot + rel_idx;
                            if forwarded_wires.len() >= slots_left {
                                r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                continue;
                            }
                            match entry.ingest_batch_wire(batch_tick_id, &mut wire) {
                                Ok((_, circuit)) => {
                                    if faults.r1_flip_slot == Some(slot_idx) {
                                        wire[FWD_WIRE_HDR_LEN] ^= 0x01;
                                    }
                                    if faults.r1_corrupt_slot == Some(slot_idx) {
                                        OsRng.fill_bytes(&mut wire);
                                    }
                                    forwarded_wires.push(wire);
                                    circuits.push(circuit);
                                }
                                Err(ConveyorError::StaleTick { .. }) => {
                                    r1_stale_ctr.fetch_add(1, Ordering::Relaxed);
                                }
                                Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick)) => {
                                    r1_replay_ctr.fetch_add(1, Ordering::Relaxed);
                                }
                                Err(_) => {
                                    r1_drop_ctr.fetch_add(1, Ordering::Relaxed);
                                }
                            }
                        }

                        if let Some(ref mut win) = open_window {
                            win.raw_slot_cursor = base_slot + raw_count;
                        }

                        if forwarded_wires.is_empty() {
                            send_unauthenticated(batch_tick_id, reply_tx);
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

                        let waiter = TickWaiter { reply_tx, circuits };
                        match open_window {
                            Some(ref mut win) => {
                                win.accepted_count += forwarded_wires.len();
                                win.waiters.push(waiter);
                            }
                            None => {
                                open_window = Some(OpenTickWindow {
                                    tick_id: batch_tick_id,
                                    deadline: Instant::now() + tick_mix_window,
                                    accepted_count: forwarded_wires.len(),
                                    raw_slot_cursor: raw_count,
                                    waiters: vec![waiter],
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
                // A failed accept (e.g. the process is out of descriptors while sessions are
                // full) must not close R_1's listener for good: count it, back off, retry.
                let (mut sin, _) = match l_r1.accept() {
                    Ok(conn) => conn,
                    Err(_) => {
                        r1_drop_accept.fetch_add(1, Ordering::Relaxed);
                        thread::sleep(Duration::from_millis(10));
                        continue;
                    }
                };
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
                            ClientOutcome::Refused { tick, sentinel } => {
                                write_client_refused(&mut sin, sentinel, tick)
                            }
                        };
                        if write_res.is_err() {
                            break;
                        }
                    }
                    streams_c.lock().unwrap().remove(&conn_id);
                });
                client_handles.retain(|h: &JoinHandle<()>| !h.is_finished());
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
            setup_addrs,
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
            handles: vec![t1_accept, t1_mixer, t2, t3, tw, t_setup1, t_setup2, t_setup3],
        })
    }

    /// The conveyor's own tick clock, which drives all three relays unless
    /// [`ConveyorConfig::r1_clock`] was given. Only the conveyor's owner moves it.
    pub fn tick_clock(&self) -> ManualTickClock {
        self.tick_clock.clone()
    }

    /// Move the conveyor's own tick clock forward to `tick` (the epoch scheduler's step). Has no
    /// effect on relays driven by an external [`ConveyorConfig::r1_clock`].
    pub fn advance_tick(&self, tick: u64) {
        self.tick_clock.advance_to(tick);
    }

    /// Current live monotonic tick observed by each relay `[R_1, R_2, R_3]`.
    pub fn relay_current_ticks(&self) -> [u64; HOPS] {
        [
            self.relays[0].current_tick(),
            self.relays[1].current_tick(),
            self.relays[2].current_tick(),
        ]
    }

    /// Public hybrid onion keys for client setup. No KEM, DH, signing, SV, or pre-auth secret leaves
    /// the conveyor through this method.
    pub fn relay_publics(&self) -> [RelayOnionPublicKey; HOPS] {
        std::array::from_fn(|i| self.relays[i].onion_pk.clone())
    }

    pub fn relay_ids(&self) -> [u32; HOPS] {
        std::array::from_fn(|i| self.relays[i].id)
    }

    /// Public setup endpoints corresponding to [`Self::relay_publics`]. Clients connect only to the
    /// first; the other two are used by R1 and R2 for nested downstream setup forwarding.
    pub fn relay_setup_addrs(&self) -> [SocketAddr; HOPS] {
        self.setup_addrs
    }

    /// Connect an in-process scheduler client session to entry relay `R_1`.
    pub fn connect(&self) -> Result<TcpConveyorClient, ConveyorError> {
        let stream = TcpStream::connect_timeout(&self.entry_addr, TCP_IO_TIMEOUT)?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
        stream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
        Ok(TcpConveyorClient {
            stream,
            setup_addr: self.setup_addrs[0],
            class: self.class,
            batch_size: self.batch_size,
        })
    }

    /// Shut down the relay threads cleanly after closing client streams.
    pub fn shutdown(mut self) {
        self.stop.store(true, Ordering::Release);
        // Wake every accept loop blocked inside accept().
        let _ = TcpStream::connect_timeout(&self.entry_addr, Duration::from_secs(2));
        for addr in self.setup_addrs {
            let _ = TcpStream::connect_timeout(&addr, Duration::from_secs(2));
        }
        for h in self.handles.drain(..) {
            let _ = h.join();
        }
    }
}

/// Active TCP client handle connected to entry relay `R_1` of a [`LiveTcpConveyor`].
pub struct TcpConveyorClient {
    stream: TcpStream,
    setup_addr: SocketAddr,
    class: CellClass,
    batch_size: usize,
}

impl TcpConveyorClient {
    /// Establish a circuit entirely in band: R1 opens hop 1 and forwards the sealed hop-2 cell,
    /// R2 forwards the sealed hop-3 cell, and the nested encrypted replies return through the same
    /// path. `pending` can be built from verified public [`crate::descriptor::SignedRelayDescriptor`]s.
    pub fn establish_nested_circuit(
        &mut self,
        pending: PendingPqSetup,
        worker_key: [u8; 32],
    ) -> Result<ClientCircuit, ConveyorError> {
        let cell = pending.build_nested_setup_cell()?;
        let mut stream = TcpStream::connect_timeout(&self.setup_addr, TCP_IO_TIMEOUT)?;
        stream.set_nodelay(true)?;
        stream.set_read_timeout(Some(TCP_IO_TIMEOUT))?;
        stream.set_write_timeout(Some(TCP_IO_TIMEOUT))?;
        write_bounded_frame(&mut stream, &cell)?;
        let reply = read_bounded_frame(&mut stream, MAX_NESTED_SETUP_REPLY_BYTES)?;
        pending
            .finalize_nested_with_worker_key(&reply, worker_key)
            .map_err(ConveyorError::from)
    }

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

    /// Send the pacer's cell for its next tick: `msg` when there is one, an end-to-end cover cell
    /// otherwise. Call it on every tick of `[t_start, t_end)` so the client->`R_1` link carries
    /// exactly one fixed-size cell a tick whether or not the client has work (Conveyor Law #1).
    /// With `with_surb`, `msg` carries a fresh reply `SURB` and its state is returned.
    pub fn send_paced_tick(
        &mut self,
        pacer: &mut EpochLockedPacer,
        msg: Option<&[u8]>,
        with_surb: bool,
    ) -> Result<(u64, Vec<BackwardPacket>, Option<SurbState>), ConveyorError> {
        let tick = pacer.next_tick();
        let (pkt, state) = match (msg, with_surb) {
            (Some(m), true) => {
                let (pkt, state) = pacer.emit_tick_with_surb(m)?;
                (pkt, Some(state))
            }
            (msg, _) => (pacer.emit_tick(msg)?, None),
        };
        let replies = self.send_tick(tick, std::slice::from_ref(&pkt))?;
        Ok((tick, replies, state))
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
        write_fwd_batch(&mut self.stream, tick_id, frames)?;
        read_client_bwd_response(
            &mut self.stream,
            self.batch_size.max(256),
            MAX_BWD_WIRE_BYTES,
        )
    }
}

fn wire_count(len: usize) -> io::Result<[u8; 4]> {
    u32::try_from(len).map(u32::to_le_bytes)
        .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "wire length exceeds u32"))
}

fn write_fwd_batch(w: &mut impl Write, tick: u64, frames: &[ForwardPacket]) -> io::Result<()> {
    let count = wire_count(frames.len())?;
    w.write_all(&tick.to_le_bytes())?;
    w.write_all(&count)?;
    let mut header = Vec::new();
    for f in frames {
        f.write_header(&mut header);
        w.write_all(&header)?;
        w.write_all(&f.payload)?;
    }
    Ok(())
}

fn write_bwd_batch(w: &mut impl Write, packets: &[BackwardPacket]) -> io::Result<()> {
    w.write_all(&wire_count(packets.len())?)?;
    let mut header = Vec::new();
    for p in packets {
        p.write_header(&mut header);
        w.write_all(&wire_count(header.len() + p.payload.len())?)?;
        w.write_all(&header)?;
        w.write_all(&p.payload)?;
    }
    Ok(())
}

// Both callers check their length cap first. Read the declared bytes even for a
// short header, so a truncated stream still reports an I/O error before framing.
fn read_bwd_packet<E: From<io::Error>>(
    r: &mut impl Read,
    len: usize,
    invalid: impl FnOnce(HornetError) -> E,
) -> Result<BackwardPacket, E> {
    let mut header = [0; BWD_WIRE_HDR_LEN];
    let used = len.min(header.len());
    r.read_exact(&mut header[..used])?;
    let mut packet = BackwardPacket::from_wire(&header[..used]).map_err(invalid)?;
    packet.payload.resize(len - used, 0);
    r.read_exact(&mut packet.payload)?;
    Ok(packet)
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

fn write_client_refused(w: &mut impl Write, sentinel: u32, tick: u64) -> io::Result<()> {
    w.write_all(&sentinel.to_le_bytes())?;
    w.write_all(&tick.to_le_bytes())?;
    w.write_all(&[0u8; 8])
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
        out.push(read_bwd_packet(r, len, |e| io::Error::new(io::ErrorKind::InvalidData, e.to_string()))?);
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
    if raw_count == BWD_SENTINEL_UNAUTHENTICATED {
        let mut t_buf = [0u8; 8];
        r.read_exact(&mut t_buf)?;
        r.read_exact(&mut [0u8; 8])?;
        return Err(ConveyorError::Unauthenticated {
            tick: u64::from_le_bytes(t_buf),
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
        out.push(read_bwd_packet(r, len, ConveyorError::Hornet)?);
        wire_bytes = wire_bytes.saturating_add(4).saturating_add(len);
    }
    Ok((out, wire_bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::descriptor::{RelayDescriptor, RelayRole, SignedRelayDescriptor};
    use crate::hornet::{
        SurbEnvelope, BWD_AHDR_LEN, BWD_AUTH_AT, BWD_AUTH_SEALED_LEN, BWD_FLAGS_AT, BWD_MAC_LEN, BWD_SLOT_LEN,
        DEFAULT_MAX_EPOCH_LEAD, FS_PREAUTH_TAG_LEN, SURB_ENVELOPE_LEN,
    };
    use dregg_id::ed448::Ed448SigningKey;
    use dsig_mldsa::{ml_dsa_keygen_from_seed, MlDsaLevel};
    use std::sync::Barrier;

    #[test]
    fn conveyor_streams_payloads_directly_and_preserves_the_wire() {
        struct Sink<'a> {
            payload: &'a [u8],
            direct: bool,
            wire: Vec<u8>,
        }
        impl Write for Sink<'_> {
            fn write(&mut self, buf: &[u8]) -> io::Result<usize> {
                self.direct |= std::ptr::eq(buf, self.payload);
                let n = buf.len().min(4093);
                self.wire.extend_from_slice(&buf[..n]);
                Ok(n)
            }
            fn flush(&mut self) -> io::Result<()> { Ok(()) }
        }
        struct Fragmented<'a>(&'a [u8], bool);
        impl Read for Fragmented<'_> {
            fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
                self.1 = !self.1;
                if self.1 { return Err(io::ErrorKind::Interrupted.into()); }
                let n = buf.len().min(509);
                self.0.read(&mut buf[..n])
            }
        }
        for class in [CellClass::Small4KiB, CellClass::Stream40KiB, CellClass::Large64KiB, CellClass::Stamped512KiB] {
            let b = build_random_cover_backward(17, 7, class);
            let f = ForwardPacket {
                tick_id: 17, cohort_id: 7, iv: [3; 12],
                ahdr: [4; crate::hornet::FWD_AHDR_LEN], payload: vec![5; class.payload_bytes()],
            };
            let mut sink = Sink { payload: &f.payload, direct: false, wire: vec![] };
            write_fwd_batch(&mut sink, 17, std::slice::from_ref(&f)).unwrap();
            assert!(sink.direct);
            assert_eq!(&sink.wire[..8], &17u64.to_le_bytes());
            assert_eq!(&sink.wire[8..12], &1u32.to_le_bytes());
            assert_eq!(&sink.wire[12..], f.to_wire());
            let mut sink = Sink { payload: &b.payload, direct: false, wire: vec![] };
            write_bwd_batch(&mut sink, std::slice::from_ref(&b)).unwrap();
            assert!(sink.direct);
            assert_eq!(sink.wire.len(), 8 + class.backward_wire_bytes());
            assert_eq!(&sink.wire[8..], b.to_wire());
            let (read, bytes) = read_client_bwd_response(&mut Fragmented(&sink.wire, false), 1, MAX_BWD_WIRE_BYTES).unwrap();
            assert_eq!(bytes, sink.wire.len());
            assert_eq!(read, [b]);
        }
    }

    #[test]
    fn backward_lengths_and_statuses_remain_distinct() {
        let mut wire = 1u32.to_le_bytes().to_vec();
        wire.extend_from_slice(&2u32.to_le_bytes());
        wire.push(0);
        let read = |wire: &[u8]| read_client_bwd_response(&mut &wire[..], 1, MAX_BWD_WIRE_BYTES);
        assert_eq!(read_bwd_batch(&mut wire.as_slice(), 1, MAX_BWD_WIRE_BYTES).unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
        wire.push(0);
        assert_eq!(read(&wire), Err(ConveyorError::Hornet(HornetError::TruncatedWirePacket { have: 2, min: BWD_WIRE_HDR_LEN })));
        assert_eq!(read_bwd_batch(&mut wire.as_slice(), 1, MAX_BWD_WIRE_BYTES).unwrap_err().kind(), io::ErrorKind::InvalidData);
        wire[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        assert!(matches!(read(&wire), Err(ConveyorError::BadCellLength { .. })));
        wire.clear();
        write_client_stale_tick(&mut wire, 7, 9).unwrap();
        assert_eq!(read(&wire), Err(ConveyorError::StaleTick { tick: 7, current_tick: 9 }));
        wire.clear();
        write_client_epoch_closed(&mut wire, 7, 6).unwrap();
        assert_eq!(read(&wire), Err(ConveyorError::EpochClosed { tick: 7, t_end: 6 }));
        wire.clear();
        write_client_refused(&mut wire, BWD_SENTINEL_UNAUTHENTICATED, 7).unwrap();
        assert_eq!(read(&wire), Err(ConveyorError::Unauthenticated { tick: 7 }));
    }

    #[test]
    fn backward_batch_reuses_storage_across_cell_sizes() {
        let packets: Vec<_> = (0..64)
            .map(|i| {
                let class = if i % 2 == 0 { CellClass::Large64KiB } else { CellClass::Small4KiB };
                build_random_cover_backward(i, 7, class)
            })
            .collect();
        let mut wire = Vec::new();
        write_bwd_batch(&mut wire, &packets).unwrap();
        let mut expected = (packets.len() as u32).to_le_bytes().to_vec();
        for p in &packets {
            let frame = p.to_wire();
            expected.extend_from_slice(&(frame.len() as u32).to_le_bytes());
            expected.extend_from_slice(&frame);
        }
        assert_eq!(wire, expected);
        let relay = read_bwd_batch(&mut wire.as_slice(), 64, MAX_BWD_WIRE_BYTES).unwrap();
        assert_eq!(relay, packets);
        let (client, bytes) = read_client_bwd_response(&mut wire.as_slice(), 64, MAX_BWD_WIRE_BYTES).unwrap();
        assert_eq!(client, packets);
        assert_eq!(bytes, wire.len());
    }

    /// The middle relay's substitute replies toward `R_1` must be indistinguishable to `R_1` from
    /// honest ones: an authentic header MAC, a sealed hop authenticator `R_1` opens and checks
    /// against the payload tag, and all-zero flags.
    #[test]
    fn r2_backward_cover_passes_r1_mac_with_zero_flags() {
        let relays = [RelayNode::new(61), RelayNode::new(62), RelayNode::new(63)];
        let class = CellClass::Small4KiB;
        let pool =
            R1CoverBackwardPool::provision(&relays[0], relays[1].id, 5, 0, 100, 4, class).unwrap();
        assert_eq!(BWD_AUTH_AT, FS_WIRE_LEN + BWD_MAC_LEN);
        assert_eq!(BWD_FLAGS_AT, BWD_AUTH_AT + BWD_AUTH_SEALED_LEN);
        for idx in 0..4 {
            let cov = pool.build_r1_cover_backward(17, idx);
            assert_eq!(cov.ahdr[BWD_FLAGS_AT..BWD_SLOT_LEN], [0u8; 4]);
            relays[0].process_backward_in_place(&mut cov.clone()).unwrap();

            // The authenticator is what admits the cover: any bit of it, or of the payload tag it
            // keys, flipped and `R_1` refuses the packet.
            for at in [BWD_AUTH_AT, BWD_FLAGS_AT - 1] {
                let mut bad = cov.clone();
                bad.ahdr[at] ^= 0x01;
                assert!(relays[0].process_backward_in_place(&mut bad).is_err(), "auth byte {at} unchecked");
            }
            let mut bad = cov.clone();
            bad.payload_tags[0][0] ^= 0x01;
            assert!(relays[0].process_backward_in_place(&mut bad).is_err(), "payload tag unchecked");
        }
    }

    #[test]
    fn cell_classes_fit_58bit_streamreinspire_k5120_and_surb_in_one_cell() {
        // 58-bit StreamReinsPIRe K=5120 query: 5120 * 58 / 8 = 37,120 B + 16 B header.
        // Embedded PQ SURB envelope: per hop `FS_wire || header MAC || sealed hop authenticator ||
        // flags`, then IV, reply key and reply length.
        assert_eq!(BWD_SLOT_LEN, FS_WIRE_LEN + BWD_MAC_LEN + BWD_AUTH_SEALED_LEN + 4);
        assert_eq!(SURB_ENVELOPE_LEN, BWD_AHDR_LEN + 12 + 32 + 8);
        assert_eq!(BWD_AHDR_LEN, HOPS * BWD_SLOT_LEN);
        let stream_58b_k5120 = (5120 * 58) / 8 + 16 + SURB_ENVELOPE_LEN;
        assert_eq!(SURB_ENVELOPE_LEN, 3_892);
        assert_eq!(stream_58b_k5120, 41_028);
        assert_eq!(CellClass::Stream40KiB.payload_bytes(), 43_008);
        assert!(stream_58b_k5120 <= CellClass::Stream40KiB.max_message_bytes());
        assert!(stream_58b_k5120 <= CellClass::Stream40KiB.max_sealed_e2e_message_bytes());
        assert!(stream_58b_k5120 <= CellClass::Large64KiB.max_sealed_e2e_message_bytes());
        // One byte past the limit must not pack: the fit above is the class bound, not slack.
        let wk = [0x42u8; 32];
        let over = vec![0u8; CellClass::Stream40KiB.max_message_bytes() + 1];
        assert!(pack_e2e_data_cell(&wk, 1, 7, CellClass::Stream40KiB, &over).is_err());

        let msg = vec![0xCDu8; stream_58b_k5120];
        let cell = pack_e2e_data_cell(&wk, 1, 7, CellClass::Stream40KiB, &msg).unwrap();
        assert_eq!(cell.len(), 43_008);
        assert_eq!(
            unpack_e2e_cell(&wk, 1, 7, CellClass::Stream40KiB, &cell).unwrap(),
            Some(msg)
        );

        let cover = pack_e2e_cover_cell(&wk, 2, 7, CellClass::Small4KiB).unwrap();
        assert_eq!(cover.len(), 4_096);
        assert_eq!(
            unpack_e2e_cell(&wk, 2, 7, CellClass::Small4KiB, &cover).unwrap(),
            None
        );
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
            let cell = pack_e2e_data_cell(circuit.worker_key(), tick, 5, class, b"hi").unwrap();
            let mut pkt = circuit.build_forward(tick, &cell);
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

        let worker_key = [0x11u8; 32];
        let circuits: Vec<ClientCircuit> = (0..batch_b)
            .map(|_| {
                ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                    .unwrap()
            })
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
                    match unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell) {
                        Ok(Some(msg)) if msg.len() >= SURB_ENVELOPE_LEN => {
                            data_count += 1;
                            let surb = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]).unwrap();
                            let body = &msg[SURB_ENVELOPE_LEN..];
                            let mut resp = b"ECHO:".to_vec();
                            resp.extend_from_slice(body);
                            replies.push(
                                seal_reply_cell(surb, tick_id, cohort_id, class, &resp).unwrap(),
                            );
                        }
                        _ => {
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
        // AND the return conveyor pads with indistinguishable cover replies so R_1 observes exact 32
        // fixed-size backward frames (0 drop-timing oracle on BOTH forward and return paths!).
        // R_1 then hands this session one cell per frame it forwarded for it (24), with slot 5's
        // missing reply replaced by fresh random cover, so the count never reveals the drop.
        let active_clients = 24usize;
        let mut states = Vec::new();
        let mut frames = Vec::with_capacity(active_clients);
        for slot in 0..active_clients {
            let (surb, state) = circuits[slot].build_surb_envelope(1, class.payload_bytes());
            let mut body = surb.to_bytes().to_vec();
            body.extend_from_slice(format!("slot-{slot}").as_bytes());
            let cell =
                pack_e2e_data_cell(circuits[slot].worker_key(), 1, cohort_id, class, &body).unwrap();
            frames.push(circuits[slot].build_forward(1, &cell));
            states.push((slot, state));
        }

        let bwd_replies = client.send_tick(1, &frames).unwrap();
        assert_eq!(
            bwd_replies.len(),
            active_clients,
            "one reply cell per forwarded frame, the dropped slot padded (no cover-stripping oracle)"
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
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), 32, clock.clock());
        assert_eq!(entry.current_tick_id(), None);

        let cell0 = pack_e2e_data_cell(c0.worker_key(), 10, cohort_id, class, b"c0-t10").unwrap();
        let cell1 = pack_e2e_data_cell(c1.worker_key(), 10, cohort_id, class, b"c1-t10").unwrap();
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

        // Advance tick to 11: tick 11 gets its own dedup slot while tick 10 stays preserved inside
        // the bounded [now - 1, now + 1] = [10, 12] skew window, so replaying pkt_c0_t10 is still
        // caught as DuplicateSlotInTick!
        clock.advance_to(11);
        let pkt_c0_t11 = c0.build_forward(
            11,
            &pack_e2e_data_cell(c0.worker_key(), 11, cohort_id, class, b"c0-t11").unwrap(),
        );
        let acc3 = entry.process_batch(11, vec![pkt_c0_t11]).unwrap();
        assert_eq!(acc3.len(), 1);
        assert_eq!(entry.current_tick_id(), Some(11));
        assert_eq!(entry.seen_in_current_tick(), 1);
        assert_eq!(entry.seen_in_tick(10), 2);

        let mut dup_t10 = pkt_c0_t10.clone();
        assert_eq!(
            entry.ingest_packet(&mut dup_t10),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );

        // Advance clock to 12: tick 10 now falls below [now - 1, now + 1] = [11, 13] and MUST be
        // rejected with StaleTick!
        clock.advance_to(12);
        assert_eq!(
            entry.begin_batch(10),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 12,
            })
        );
        let mut stale_pkt = pkt_c0_t10.clone();
        assert_eq!(
            entry.ingest_packet(&mut stale_pkt),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 12,
            })
        );
        assert!(entry.stale_tick_rejected() >= 2);

        // Smuggling a stale tick-10 packet inside a newer tick-12 batch MUST also be rejected!
        entry.begin_batch(12).unwrap();
        let mut smuggled = pkt_c0_t10;
        assert_eq!(
            entry.ingest_batch_packet(12, &mut smuggled),
            Err(ConveyorError::StaleTick {
                tick: 10,
                current_tick: 12,
            })
        );
        let mut future_pkt = c0.build_forward(
            13,
            &pack_e2e_data_cell(c0.worker_key(), 13, cohort_id, class, b"c0-t13").unwrap(),
        );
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

        let worker_key = [0x22u8; 32];
        let c0 = ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key).unwrap();
        let c1 = ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key).unwrap();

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
                    if let Ok(Some(msg)) = unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell) {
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
            let (surb, state) = circuit.build_surb_envelope(tick, class.payload_bytes());
            let mut body = surb.to_bytes().to_vec();
            body.extend_from_slice(label);
            let cell = pack_e2e_data_cell(circuit.worker_key(), tick, cohort_id, class, &body).unwrap();
            (circuit.build_forward(tick, &cell), state)
        };

        // 1 & 2. Tick 10 across two concurrent TCP clients within the tick mixing window:
        //    - client0 sends `pkt_c0_t10`
        //    - client1 replays `pkt_c0_t10` alongside fresh `pkt_c1_t10`
        // R_1 MUST deduplicate the cross-connection same-tick replay, coalesce both honest senders
        // into ONE unified tick-10 flush at R_2, and serve both c0 and c1!
        let (pkt_c0_t10, state_c0_t10) = mk_frame(&c0, 10, b"c0-t10");
        let (pkt_c1_t10, state_c1_t10) = mk_frame(&c1, 10, b"c1-t10");
        conveyor.advance_tick(10);
        let mut client0 = conveyor.connect().unwrap();
        let mut client = conveyor.connect().unwrap();
        let ready = Barrier::new(2);
        let pkt_c0_for_c1 = pkt_c0_t10.clone();
        let pkt_c1_for_c1 = pkt_c1_t10.clone();
        let r1 = &conveyor.relays[0];
        let before = r1.fs_kem_decaps_ops();
        let (rep1, rep2) = thread::scope(|scope| {
            let h0 = scope.spawn(|| {
                ready.wait();
                client0
                    .send_tick(10, std::slice::from_ref(&pkt_c0_t10))
                    .unwrap()
            });
            ready.wait();
            // Only client0 can advance this counter yet. Once R_1's single mixer starts
            // its frame, it will finish it before the replay. Replies wait for the flush.
            while r1.fs_kem_decaps_ops() == before && !h0.is_finished() {
                thread::yield_now();
            }
            let rep2 = client
                .send_tick(10, &[pkt_c0_for_c1, pkt_c1_for_c1])
                .unwrap();
            (h0.join().unwrap(), rep2)
        });
        drop(client0);

        // One reply cell per frame R_1 forwarded for the session (client1's c0 replay is dropped).
        assert_eq!(rep1.len(), 1);
        assert_eq!(rep2.len(), 1);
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
        conveyor.advance_tick(11);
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
        conveyor.advance_tick(12);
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
            let worker_key = [0x33u8; 32];
            let circuits: Vec<ClientCircuit> = (0..18)
                .map(|_| {
                    ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                        .unwrap()
                })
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
                        if let Ok(Some(msg)) =
                            unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                        {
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
            let mut flipped_r1 = circuits[16].build_forward(
                1,
                &pack_e2e_data_cell(&worker_key, 1, cohort_id, class, b"flipped-r1").unwrap(),
            );
            flipped_r1.ahdr[0] ^= 0xFF;
            frames.push(flipped_r1);

            // One valid forward packet with a garbage SURB-AHDR to exercise R_3's backward error path.
            {
                let mut bad_surb = [0u8; SURB_ENVELOPE_LEN];
                OsRng.fill_bytes(&mut bad_surb);
                let mut msg = bad_surb.to_vec();
                msg.extend_from_slice(b"forged-surb");
                let cell = pack_e2e_data_cell(&worker_key, 1, cohort_id, class, &msg).unwrap();
                frames.push(circuits[17].build_forward(1, &cell));
            }

            // 16 honest packets (frames[4] will be hit by r1_corrupt_slot = Some(4)!).
            for slot in 0..16usize {
                let (surb, state) = circuits[slot].build_surb_envelope(1, class.payload_bytes());
                let mut body = surb.to_bytes().to_vec();
                body.extend_from_slice(format!("honest-t1-{slot}").as_bytes());
                let cell = pack_e2e_data_cell(&worker_key, 1, cohort_id, class, &body).unwrap();
                frames.push(circuits[slot].build_forward(1, &cell));
                honest_states.push((slot, state));
            }

            let rep1 = client.send_tick(1, &frames).unwrap();
            // One reply cell per frame R_1 forwarded: all but the 2 garbage and 1 flipped frames.
            assert_eq!(rep1.len(), frames.len() - 3);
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
                let (surb, state) = circuits[slot].build_surb_envelope(2, class.payload_bytes());
                let mut body = surb.to_bytes().to_vec();
                body.extend_from_slice(format!("honest-t2-{slot}").as_bytes());
                let cell = pack_e2e_data_cell(&worker_key, 2, cohort_id, class, &body).unwrap();
                t2_frames.push(circuits[slot].build_forward(2, &cell));
                t2_states.push((slot, state));
            }
            conveyor.advance_tick(2);
            let rep2 = client.send_tick(2, &t2_frames).unwrap();
            assert_eq!(rep2.len(), t2_frames.len());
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
            let worker_key = [0x44u8; 32];
            let circuits: Vec<ClientCircuit> = (0..10)
                .map(|_| {
                    ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                        .unwrap()
                })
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
                        if let Ok(Some(msg)) =
                            unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                        {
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
                    let (surb, state) = circuits[slot].build_surb_envelope(tick, class.payload_bytes());
                    let mut body = surb.to_bytes().to_vec();
                    body.extend_from_slice(format!("phase-b-t{tick}-s{slot}").as_bytes());
                    let cell = pack_e2e_data_cell(&worker_key, tick, cohort_id, class, &body).unwrap();
                    frames.push(circuits[slot].build_forward(tick, &cell));
                    states.push((slot, state));
                }
                conveyor.advance_tick(tick);
                let rep = client.send_tick(tick, &frames).unwrap();
                assert_eq!(rep.len(), frames.len());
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
    fn epoch_locked_pacer_encrypts_cells_e2e_hides_cover_and_surbs_and_closes_at_t_end() {
        let relays = [RelayNode::new(1), RelayNode::new(2), RelayNode::new(3)];
        let worker_key = [0xC3u8; 32];
        let cohort_id = 11u32;
        let class = CellClass::Small4KiB;
        let circuit =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 5, 10, worker_key)
                .unwrap();
        let mut pacer = EpochLockedPacer::new(circuit, class);
        let (mut p0, surb_state) = pacer.emit_tick_with_surb(b"TOP_SECRET_PROMPT_TURN_1").unwrap();
        let mut p1 = pacer.emit_tick(None).unwrap();
        assert_eq!((p0.tick_id, p1.tick_id), (5, 6));
        let mut drained = pacer.drain_epoch_with_cover();
        assert_eq!(drained.len(), 3); // ticks 7, 8, 9
        assert_eq!(pacer.counts(), (1, 4));
        assert!(matches!(
            pacer.emit_tick(None),
            Err(ConveyorError::EpochClosed { tick: 10, t_end: 10 })
        ));

        // Route tick 5 (real+SURB) and tick 6 (cover) through R_1 -> R_2 -> R_3.
        let unwrap_3hop = |pkt: &mut ForwardPacket| {
            let mut seen = [
                TickDedupSet::with_capacity(8),
                TickDedupSet::with_capacity(8),
                TickDedupSet::with_capacity(8),
            ];
            for i in 0..HOPS {
                relays[i].process_forward_in_place(pkt, &mut seen[i]).unwrap();
            }
        };
        unwrap_3hop(&mut p0);
        unwrap_3hop(&mut p1);
        assert_eq!(p0.payload.len(), class.payload_bytes());
        assert_eq!(p1.payload.len(), class.payload_bytes());

        // Exit relay R_3 CANNOT read the prompt OR extract the embedded SURB reply_key!
        assert!(!p0.payload.windows(10).any(|w| w == b"TOP_SECRET"));

        // Worker decrypts p0 -> recovers SURB + prompt; decrypts p1 -> Ok(None) (cover).
        let msg0 = unpack_e2e_cell(&worker_key, 5, cohort_id, class, &p0.payload)
            .unwrap()
            .expect("tick 5 is a real data cell");
        let surb0 = SurbEnvelope::from_bytes(&msg0[..SURB_ENVELOPE_LEN]).unwrap();
        assert!(!p0.payload.windows(32).any(|w| w == surb0.reply_key.as_slice()));
        assert_eq!(&msg0[SURB_ENVELOPE_LEN..], b"TOP_SECRET_PROMPT_TURN_1");
        assert_eq!(
            unpack_e2e_cell(&worker_key, 6, cohort_id, class, &p1.payload).unwrap(),
            None
        );

        // Worker seals SURB reply, routes back R_3 -> R_2 -> R_1, client recovers reply!
        let mut bwd = seal_reply_cell(surb0, 5, cohort_id, class, b"SECRET_REPLY_1").unwrap();
        for i in (0..HOPS).rev() {
            relays[i].process_backward_in_place(&mut bwd).unwrap();
        }
        let raw_reply = pacer.circuit().open_surb_reply(&surb_state, &bwd).unwrap();
        assert_eq!(
            unpack_reply_cell(class, &raw_reply).unwrap(),
            Some(b"SECRET_REPLY_1".to_vec())
        );

        // Drained ticks 7..9 also decrypt cleanly as cover cells at the worker.
        for pkt in &mut drained {
            let tick = pkt.tick_id;
            unwrap_3hop(pkt);
            assert_eq!(
                unpack_e2e_cell(&worker_key, tick, cohort_id, class, &pkt.payload).unwrap(),
                None
            );
        }
    }

    /// Standard-Sphinx cover frames from `CoverCircuitPool` must pass `R_3` cleanly and produce
    /// opaque uniform exit payloads (not fixed `cell[0] = 0`).
    #[test]
    fn sphinx_cover_pool_produces_exit_valid_opaque_payloads() {
        let relays = [RelayNode::new(91), RelayNode::new(92), RelayNode::new(93)];
        let class = CellClass::Small4KiB;
        let pool = CoverCircuitPool::provision_via_sphinx(
            &relays[2],
            relays[1].id,
            19,
            10,
            50,
            999,
            32,
            class,
        )
        .unwrap();
        let mut seen = TickDedupSet::with_capacity(64);
        let mut first_bytes = BTreeSet::new();
        for idx in 0..32 {
            let mut pkt = pool.build_cover_frame(15, idx).unwrap();
            assert_eq!(
                relays[2].process_forward_in_place(&mut pkt, &mut seen).unwrap(),
                999
            );
            assert_eq!(pkt.payload.len(), class.payload_bytes());
            first_bytes.insert(pkt.payload[0]);
        }
        // Under uniform random bytes across 32 cells, probability all 32 have cell[0] == 0 is 2^-256.
        assert!(
            first_bytes.len() > 1,
            "cover payloads must be opaque uniform bytes, not plaintext cell[0] = 0"
        );
    }

    /// Upstream `tick_id = u64::MAX` or `tick_id > current_tick + MAX_TICK_LEAD` MUST be rejected
    /// by `R_2` (`ConveyorMiddleBatcher`) without poisoning `current_tick_id` or `last_flushed_tick`.
    #[test]
    fn middle_batcher_rejects_upstream_u64_max_and_excessive_tick_lead() {
        let relays = [RelayNode::new(101), RelayNode::new(102), RelayNode::new(103)];
        let class = CellClass::Small4KiB;
        let cohort_id = 33u32;
        let circuit = ClientCircuit::setup(&relays, 999, cohort_id, 10, 200).unwrap();
        let pool = CoverCircuitPool::provision_via_sphinx(
            &relays[2],
            relays[1].id,
            cohort_id,
            10,
            200,
            999,
            8,
            class,
        )
        .unwrap();
        let mut batcher = ConveyorMiddleBatcher::new(relays[1].clone(), 4, pool);

        let at_r2 = |tick: u64| {
            let mut pkt = circuit.build_forward(tick, &pack_opaque_cover_cell(class));
            let mut seen = TickDedupSet::with_capacity(4);
            relays[0].process_forward_in_place(&mut pkt, &mut seen).unwrap();
            pkt
        };

        // Malicious R_1 tries to brick R_2 with u64::MAX before any tick is processed.
        assert_eq!(
            batcher.begin_batch(u64::MAX),
            Err(ConveyorError::EpochClosed {
                tick: u64::MAX,
                t_end: 200
            })
        );
        assert_eq!(
            batcher.flush_tick(u64::MAX),
            Err(ConveyorError::EpochClosed {
                tick: u64::MAX,
                t_end: 200
            })
        );
        assert_eq!(batcher.current_tick_id(), None);
        assert_eq!(batcher.last_flushed_tick(), None);

        // Honest tick 20 succeeds and flushes.
        batcher.begin_batch(20).unwrap();
        batcher.ingest(at_r2(20)).unwrap();
        let (_, stats20) = batcher.flush_tick(20).unwrap();
        assert_eq!(stats20.real_accepted, 1);
        assert_eq!(batcher.last_flushed_tick(), Some(20));

        // Malicious R_1 jumps ahead within epoch to tick 150 (> 20 + MAX_TICK_LEAD): REJECTED!
        assert_eq!(
            batcher.begin_batch(150),
            Err(ConveyorError::FutureTick { tick: 150, now: 20 })
        );
        assert_eq!(
            batcher.flush_tick(150),
            Err(ConveyorError::FutureTick { tick: 150, now: 20 })
        );
        assert_eq!(batcher.last_flushed_tick(), Some(20));

        // Honest tick 21 STILL succeeds cleanly!
        batcher.begin_batch(21).unwrap();
        batcher.ingest(at_r2(21)).unwrap();
        let (_, stats21) = batcher.flush_tick(21).unwrap();
        assert_eq!(stats21.real_accepted, 1);
        assert_eq!(batcher.last_flushed_tick(), Some(21));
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
        let worker_key = [0x55u8; 32];
        let attacker =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                .unwrap();
        let honest =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                .unwrap();

        let clock = ManualTickClock::new(5);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), 32, clock.clock());

        let mut far = attacker.build_forward(
            99,
            &pack_e2e_data_cell(&worker_key, 99, cohort_id, class, b"far").unwrap(),
        );
        assert_eq!(
            entry.ingest_packet(&mut far),
            Err(ConveyorError::FutureTick { tick: 99, now: 5 })
        );
        let far_batch = attacker.build_forward(
            99,
            &pack_e2e_data_cell(&worker_key, 99, cohort_id, class, b"far").unwrap(),
        );
        assert_eq!(
            entry.process_batch(99, vec![far_batch]),
            Err(ConveyorError::FutureTick { tick: 99, now: 5 })
        );
        assert_eq!(entry.current_tick_id(), None, "future tick must not move the entry clock");

        let honest_t5 = honest.build_forward(
            5,
            &pack_e2e_data_cell(&worker_key, 5, cohort_id, class, b"h5").unwrap(),
        );
        assert_eq!(entry.process_batch(5, vec![honest_t5]).unwrap().len(), 1);
        assert_eq!(entry.current_tick_id(), Some(5));

        // The lead window admits the next scheduled tick.
        clock.advance_to(6);
        let honest_t6 = honest.build_forward(
            6,
            &pack_e2e_data_cell(&worker_key, 6, cohort_id, class, b"h6").unwrap(),
        );
        assert_eq!(entry.process_batch(6, vec![honest_t6]).unwrap().len(), 1);
        assert_eq!(entry.future_tick_rejected(), 2);

        // Same attack over the live TCP conveyor driven by an external schedule clock (starting at
        // tick 10 >= relays[0].current_tick() = 6 from Phase 1).
        let schedule = ManualTickClock::new(10);
        let conveyor = LiveTcpConveyor::start_with_clock(
            relays,
            cohort_id,
            10,
            100,
            999,
            CohortSize::B32.as_usize(),
            class,
            ConveyorFaults::default(),
            schedule.clock(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    {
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
        let far_live = attacker.build_forward(
            90,
            &pack_e2e_data_cell(&worker_key, 90, cohort_id, class, b"far").unwrap(),
        );
        // A far-future packet authenticates nowhere: a 20 B sentinel, no reply batch to amplify,
        // and the schedule clock does not move.
        assert_eq!(att.send_tick(90, &[far_live]).unwrap_err(), ConveyorError::Unauthenticated { tick: 90 });
        assert_eq!(schedule.now(), 10);
        drop(att);

        let mut cli = conveyor.connect().unwrap();
        let (surb, state) = honest.build_surb_envelope(10, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"served-at-t10");
        let pkt = honest.build_forward(
            10,
            &pack_e2e_data_cell(&worker_key, 10, cohort_id, class, &body).unwrap(),
        );
        let rep = cli.send_tick(10, &[pkt]).expect("honest tick-10 batch must not be StaleTick");
        let got: Vec<Vec<u8>> = rep
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &honest.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(got, vec![b"served-at-t10".to_vec()]);
        drop(cli);
        conveyor.shutdown();
    }

    #[test]
    fn forged_future_tick_packet_and_empty_batch_cannot_lock_out_conveyor() {
        let relays = [RelayNode::new(31), RelayNode::new(32), RelayNode::new(33)];
        let class = CellClass::Small4KiB;
        let cohort_id = 91u32;
        let batch_b = CohortSize::B32.as_usize();
        let worker_key = [0x66u8; 32];
        let c0 =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                .unwrap();

        // 1. Unit level: forged u64::MAX packet MUST NOT poison ConveyorEntryBatcher.
        let clock = ManualTickClock::new(1);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), batch_b, clock.clock());
        let mut honest_t1 = c0.build_forward(
            1,
            &pack_e2e_data_cell(&worker_key, 1, cohort_id, class, b"honest-1").unwrap(),
        );
        entry.ingest_packet(&mut honest_t1).unwrap();
        assert_eq!(entry.current_tick_id(), Some(1));

        let mut forged = c0.build_forward(
            2,
            &pack_e2e_data_cell(&worker_key, 2, cohort_id, class, b"forged").unwrap(),
        );
        forged.tick_id = u64::MAX;
        assert!(entry.ingest_packet(&mut forged).is_err());
        assert_eq!(entry.current_tick_id(), Some(1), "forged future packet must not advance clock");
        assert_eq!(entry.seen_in_current_tick(), 1, "forged future packet must not wipe tick_seen");

        let mut forged_batch_pkt = c0.build_forward(
            99,
            &pack_e2e_data_cell(&worker_key, 99, cohort_id, class, b"bad").unwrap(),
        );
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
            1,
            100,
            999,
            batch_b,
            class,
            ConveyorFaults::default(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    {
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
        assert_eq!(attacker.send_tick(99, &[]).unwrap_err(), ConveyorError::Unauthenticated { tick: 99 });
        // Attack B: forged random frame claiming end-of-epoch tick 99.
        let mut garbage_pkt = c0.build_forward(
            99,
            &pack_e2e_data_cell(&worker_key, 99, cohort_id, class, b"forged").unwrap(),
        );
        garbage_pkt.ahdr[0] ^= 0x55;
        assert_eq!(
            attacker.send_tick(99, &[garbage_pkt]).unwrap_err(),
            ConveyorError::Unauthenticated { tick: 99 }
        );
        drop(attacker);
        // No submission moved the conveyor's clock or any relay's tick.
        assert_eq!(conveyor.tick_clock().now(), 1);

        // Honest client MUST still get served at tick 2 without StaleTick lockout!
        let mut honest = conveyor.connect().unwrap();
        let (surb, state) = c0.build_surb_envelope(2, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"alive-at-t2");
        let pkt = c0.build_forward(
            2,
            &pack_e2e_data_cell(&worker_key, 2, cohort_id, class, &body).unwrap(),
        );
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
        let worker_key = [0x77u8; 32];
        let c0 =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key)
                .unwrap();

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
                    if let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    {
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
        let (surb, state) = c0.build_surb_envelope(5, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"once-only");
        let pkt = c0.build_forward(
            5,
            &pack_e2e_data_cell(&worker_key, 5, cohort_id, class, &body).unwrap(),
        );
        conveyor.advance_tick(5);
        let replies = client.send_tick(5, &[pkt]).unwrap();
        assert_eq!(replies.len(), 1);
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

        let worker_key = [0x88u8; 32];
        let circuits: Vec<ClientCircuit> = (0..num_senders)
            .map(|_| {
                ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 200, worker_key)
                    .unwrap()
            })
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
                    if let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, cell)
                    {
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
            let schedule = conveyor.tick_clock();
            sender_threads.push(thread::spawn(move || {
                for tick in 1..=num_ticks {
                    schedule.advance_to(tick);
                    bar.wait();
                    // Sender 0 always arrives first on TCP; Senders 1..3 arrive 2 ms later inside
                    // the 25 ms tick window so unshuffled ingress order is always [0, 1..3].
                    if sender_idx > 0 {
                        thread::sleep(Duration::from_millis(2));
                    }
                    let tag = [sender_idx as u8, tick as u8];
                    let (surb, state) = circuit.build_surb_envelope(tick, class.payload_bytes());
                    let mut body = surb.to_bytes().to_vec();
                    body.extend_from_slice(&tag);
                    let pkt = circuit.build_forward(
                        tick,
                        &pack_e2e_data_cell(circuit.worker_key(), tick, cohort_id, class, &body)
                            .unwrap(),
                    );
                    let (replies, wire_bytes) = cli.send_tick_measured(tick, &[pkt]).unwrap();
                    // Each session gets its own one reply cell back, never the whole B batch.
                    assert_eq!(replies.len(), 1);
                    assert_eq!(wire_bytes, 4 + (4 + class.backward_wire_bytes()));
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
            let cell = pack_e2e_data_cell(c.worker_key(), 5, 7, class, msg).unwrap();
            let mut pkt = c.build_forward(5, &cell);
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

    /// Stateless multi-client sealed-box E2E cells (`pack_sealed_e2e_data_cell` /
    /// `pack_sealed_e2e_cover_cell`) and `CoverPayloadFormat::SealedPq` cover frames all
    /// exit `R_3` with a `1,088 B` MLWE-indistinguishable prefix + valid uniform `Decaf448`
    /// ephemeral point followed by indistinguishable ciphertext/random bytes; `R_3` sees zero
    /// plaintext bytes or `SurbEnvelope` keys, while the worker decrypts in `O(1)` without
    /// per-client state.
    #[test]
    fn sealed_e2e_cells_and_sealed_cover_pool_are_exit_opaque_and_stateless_multi_client() {
        use crate::hornet::generate_worker_keypair;
        use dregg_id::decaf448::CompressedDecaf448;

        let relays = [RelayNode::new(111), RelayNode::new(112), RelayNode::new(113)];
        let class = CellClass::Stream40KiB;
        let cohort_id = 51u32;
        let worker_kp = generate_worker_keypair();
        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c1 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        let (surb0, _state0) = c0.build_surb_envelope(9, class.payload_bytes());
        let mut msg0 = surb0.to_bytes().to_vec();
        msg0.extend_from_slice(b"MULTI_CLIENT_SECRET_0");
        let cell0 = pack_sealed_e2e_data_cell(&worker_kp.public, 9, cohort_id, class, &msg0).unwrap();
        let cell1_cov = pack_sealed_e2e_cover_cell(&worker_kp.public, 9, cohort_id, class).unwrap();

        let pool = CoverCircuitPool::provision_via_sphinx(
            &relays[2],
            relays[1].id,
            cohort_id,
            0,
            100,
            999,
            4,
            class,
        )
        .unwrap()
        .with_cover_format(CoverPayloadFormat::SealedPq);

        let mut p0 = c0.build_forward(9, &cell0);
        let mut p1 = c1.build_forward(9, &cell1_cov);
        let mut seen = [
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
            TickDedupSet::with_capacity(8),
        ];
        for i in 0..HOPS {
            relays[i].process_forward_in_place(&mut p0, &mut seen[i]).unwrap();
            relays[i].process_forward_in_place(&mut p1, &mut seen[i]).unwrap();
        }
        let mut r2_cov = pool.build_cover_frame(9, 0).unwrap();
        relays[2]
            .process_forward_in_place(&mut r2_cov, &mut seen[2])
            .unwrap();

        // All three exit payloads have exact class width and contain a valid non-identity Decaf448 point
        // right after the 1,088-byte ML-KEM-768 ciphertext slot.
        for exit_payload in [&p0.payload, &p1.payload, &r2_cov.payload] {
            assert_eq!(exit_payload.len(), class.payload_bytes());
            let mut ephem = [0u8; ALPHA_LEN];
            ephem.copy_from_slice(&exit_payload[MLKEM_CT_LEN..MLKEM_CT_LEN + ALPHA_LEN]);
            let pt = CompressedDecaf448(ephem)
                .decompress()
                .expect("exit cell ephem_dh slot must be a valid Decaf448 point");
            assert!(!pt.is_identity());
        }
        // Exit relay R_3 sees neither plaintext nor SURB reply_key!
        assert!(!p0.payload.windows(12).any(|w| w == b"MULTI_CLIENT"));
        assert!(!p0.payload.windows(32).any(|w| w == surb0.reply_key.as_slice()));

        // Worker decrypts p0 -> data, p1 -> client cover (Ok(None)), r2_cov -> opaque cover (Err).
        let got0 = unpack_sealed_e2e_cell(&worker_kp, 9, cohort_id, class, &p0.payload)
            .unwrap()
            .expect("real sealed cell");
        assert_eq!(got0, msg0);
        assert_eq!(
            unpack_sealed_e2e_cell(&worker_kp, 9, cohort_id, class, &p1.payload).unwrap(),
            None
        );
        assert!(matches!(
            unpack_sealed_e2e_cell(&worker_kp, 9, cohort_id, class, &r2_cov.payload),
            Err(ConveyorError::Hornet(HornetError::WorkerPayloadAuthFailed))
        ));
    }

    #[test]
    fn cover_pools_provision_with_epoch_passes_and_emit_unlinkable_ephemeral_wire_fs() {
        use crate::stamps::{PqStampMint, StampMsg, StampTier, TierMintKeys};

        let mint = PqStampMint::keygen_from_seed([0xE5u8; 32]);
        let pk = mint.public_key().clone();
        let keys = TierMintKeys::single(StampTier::ConveyorEpochPassShort, pk);
        let relays = [RelayNode::new(401), RelayNode::new(402), RelayNode::new(403)];
        let epoch = 12u64;
        let mut v0 = RelayStampVerifier::new(401, epoch, keys.clone(), 64, 4096);
        let mut v1 = RelayStampVerifier::new(402, epoch, keys.clone(), 64, 4096);
        let mut v2 = RelayStampVerifier::new(403, epoch, keys, 64, 4096);

        let mint_for = |rid: u32| {
            mint.issue_epoch_pass(&StampMsg::random(
                epoch,
                rid,
                StampTier::ConveyorEpochPassShort,
            ))
        };

        assert_eq!(
            CoverCircuitPool::provision_via_sphinx_with_passes(
                &relays[2],
                relays[1].id,
                &mut v2,
                &[],
                7,
                0,
                64,
                999,
                2,
                CellClass::Small4KiB,
            )
            .err(),
            Some(HornetError::MissingEpochPass)
        );
        assert_eq!(v2.spent_count(), 0);

        let batch_size = 2usize;
        let class = CellClass::Small4KiB;
        let worker_key = [0x61u8; 32];
        let conv = LiveTcpConveyor::start_with_pass_enforcement(
            relays.clone(),
            &mut [&mut v0, &mut v1, &mut v2],
            mint_for,
            7,
            0,
            64,
            999,
            batch_size,
            class,
            ConveyorConfig::default(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) = unpack_e2e_cell(&worker_key, tick_id, 7, class, &cell) {
                        if msg.len() >= SURB_ENVELOPE_LEN {
                            if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) {
                                let reply = pack_reply_data_cell(class, &msg[SURB_ENVELOPE_LEN..]).unwrap();
                                replies.push(surb.seal_reply(tick_id, 7, &reply));
                            }
                        }
                    }
                }
                replies
            },
        )
        .unwrap();

        let pool_cap = batch_size * 4;
        assert_eq!(v0.spent_count(), pool_cap * 3);
        assert_eq!(v1.spent_count(), pool_cap * 2);
        assert_eq!(v2.spent_count(), pool_cap * 3);

        let client_passes = [mint_for(401).unwrap(), mint_for(402).unwrap(), mint_for(403).unwrap()];
        let circuit = ClientCircuit::setup_with_epoch_passes_and_worker_key(
            &relays,
            &mut [&mut v0, &mut v1, &mut v2],
            &client_passes,
            999,
            7,
            0,
            64,
            worker_key,
        )
        .unwrap();
        let mut cli = conv.connect().unwrap();
        let (surb, state) = circuit.build_surb_envelope(10, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"pass-enforced-ping");
        let cell = pack_e2e_data_cell(&worker_key, 10, 7, class, &body).unwrap();
        let pkt = circuit.build_forward(10, &cell);
        conv.advance_tick(10);
        let replies = cli.send_tick(10, &[pkt]).unwrap();
        assert_eq!(replies.len(), 1);
        let opened: Vec<_> = replies
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &circuit.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(opened, vec![b"pass-enforced-ping".to_vec()]);

        let r3_passes = [mint_for(403).unwrap()];
        let pool = CoverCircuitPool::provision_via_sphinx_with_passes(
            &relays[2],
            relays[1].id,
            &mut v2,
            &r3_passes,
            7,
            10,
            64,
            999,
            1,
            class,
        )
        .unwrap();
        let mut cov_t10 = pool.build_cover_frame(10, 0).unwrap();
        let mut cov_t11 = pool.build_cover_frame(11, 0).unwrap();
        assert_ne!(&cov_t10.ahdr[..FS_PREAUTH_TAG_LEN], &cov_t11.ahdr[..FS_PREAUTH_TAG_LEN]);
        assert_ne!(
            &cov_t10.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN],
            &cov_t11.ahdr[FS_PREAUTH_TAG_LEN..FS_PREAUTH_TAG_LEN + MLKEM_CT_LEN]
        );
        assert_ne!(&cov_t10.ahdr[..FS_WIRE_LEN], &cov_t11.ahdr[..FS_WIRE_LEN]);
        let mut seen = TickDedupSet::with_capacity(8);
        relays[2].process_forward_in_place(&mut cov_t10, &mut seen).unwrap();
        seen.reset_tick();
        relays[2].process_forward_in_place(&mut cov_t11, &mut seen).unwrap();

        drop(cli);
        conv.shutdown();
    }

    #[test]
    fn live_conveyor_and_batchers_advance_relay_current_ticks_live() {
        let class = CellClass::Small4KiB;
        let cohort_id = 63u32;
        let worker_key = [0x91u8; 32];

        // 1. ConveyorEntryBatcher and ConveyorMiddleBatcher attach the tick clock onto their relays.
        let r_batch = [RelayNode::new(501), RelayNode::new(502), RelayNode::new(503)];
        let r1_obs = r_batch[0].clone();
        let r2_obs = r_batch[1].clone();
        let pool = CoverCircuitPool::provision_via_sphinx(
            &r_batch[2],
            r_batch[1].id,
            cohort_id,
            0,
            200,
            999,
            8,
            class,
        )
        .unwrap();
        let clk = ManualTickClock::new(15);
        let mut entry = ConveyorEntryBatcher::new(r_batch[0].clone(), 8, clk.clock());
        let mut middle = ConveyorMiddleBatcher::with_clock(r_batch[1].clone(), 8, pool, clk.clock());
        assert_eq!(r1_obs.current_tick(), 15);
        assert_eq!(r2_obs.current_tick(), 15);

        clk.advance_to(24);
        entry.begin_batch(24).unwrap();
        middle.begin_batch(24).unwrap();
        assert_eq!(r1_obs.current_tick(), 24);
        assert_eq!(r2_obs.current_tick(), 24);

        // 2. LiveTcpConveyor advances all 3 relays' live ticks in lockstep and enforces t_start >= live tick!
        let relays = [RelayNode::new(511), RelayNode::new(512), RelayNode::new(513)];
        let c0 =
            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 200, worker_key)
                .unwrap();
        let schedule = ManualTickClock::new(10);
        let conveyor = LiveTcpConveyor::start_with_clock(
            relays,
            cohort_id,
            0,
            200,
            999,
            4,
            class,
            ConveyorFaults::default(),
            schedule.clock(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    if let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    {
                        if msg.len() >= SURB_ENVELOPE_LEN {
                            if let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) {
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

        assert_eq!(conveyor.relay_current_ticks(), [10, 10, 10]);

        schedule.advance_to(25);
        let mut cli = conveyor.connect().unwrap();
        let (surb, state) = c0.build_surb_envelope(25, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(b"tick-25");
        let pkt = c0.build_forward(
            25,
            &pack_e2e_data_cell(&worker_key, 25, cohort_id, class, &body).unwrap(),
        );
        let replies = cli.send_tick(25, &[pkt]).unwrap();
        let opened: Vec<_> = replies
            .iter()
            .filter_map(|b| unpack_reply_cell(class, &c0.open_surb_reply(&state, b).ok()?).ok()?)
            .collect();
        assert_eq!(opened, vec![b"tick-25".to_vec()]);
        assert_eq!(conveyor.relay_current_ticks(), [25, 25, 25]);

        // Live Sphinx setup on conveyor.relays MUST reject t_start < 25 and accept t_start == 25!
        assert_eq!(
            ClientCircuit::setup(&conveyor.relays, 999, cohort_id, 24, 100).err(),
            Some(HornetError::StartTickOutOfBounds {
                t_start: 24,
                current_tick: 25,
                max_epoch_lead: DEFAULT_MAX_EPOCH_LEAD,
            })
        );
        assert!(ClientCircuit::setup(&conveyor.relays, 999, cohort_id, 25, 100).is_ok());

        drop(cli);
        conveyor.shutdown();
    }

    #[test]
    fn entry_batcher_bounded_one_tick_skew_window_preserves_cohort_without_eviction() {
        let relays = [RelayNode::new(521), RelayNode::new(522), RelayNode::new(523)];
        let class = CellClass::Small4KiB;
        let cohort_id = 77u32;
        let c0 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c1 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c2 = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let c_early = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();

        let mk_pkt = |c: &ClientCircuit, tick: u64, tag: &[u8]| {
            let cell = pack_e2e_data_cell(c.worker_key(), tick, cohort_id, class, tag).unwrap();
            c.build_forward(tick, &cell)
        };

        let clock = ManualTickClock::new(10);
        let mut entry = ConveyorEntryBatcher::new(relays[0].clone(), 32, clock.clock());
        assert_eq!(entry.high_water_tick(), None);

        // 1. Accept c0 at tick 10 (now).
        let pkt_c0_t10 = mk_pkt(&c0, 10, b"c0-t10");
        let mut p = pkt_c0_t10.clone();
        entry.ingest_packet(&mut p).unwrap();
        assert_eq!(entry.high_water_tick(), Some(10));
        assert_eq!(entry.seen_in_tick(10), 1);

        // 2. Receive an early authentic packet from c_early at tick 11 (now + 1):
        //    high_water_tick advances to Some(11) WITHOUT evicting tick 10's dedup set!
        let pkt_early_t11 = mk_pkt(&c_early, 11, b"early-t11");
        let mut p_early = pkt_early_t11.clone();
        entry.ingest_packet(&mut p_early).unwrap();
        assert_eq!(entry.high_water_tick(), Some(11));
        assert_eq!(entry.seen_in_current_tick(), 1);
        assert_eq!(entry.seen_in_tick(11), 1);
        assert_eq!(entry.seen_in_tick(10), 1);

        // 3. Subsequent honest c1 at tick 10 SUCCEEDS!
        let mut pkt_c1_t10 = mk_pkt(&c1, 10, b"c1-t10");
        entry.ingest_packet(&mut pkt_c1_t10).unwrap();
        assert_eq!(entry.seen_in_tick(10), 2);
        assert_eq!(entry.high_water_tick(), Some(11));

        // 4. Replay of c0 at tick 10 STILL FAILS with DuplicateSlotInTick!
        let mut replay_c0_t10 = pkt_c0_t10.clone();
        assert_eq!(
            entry.ingest_packet(&mut replay_c0_t10),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );

        // 5. 1-tick lagging honest c2 at tick 9 (now - 1) SUCCEEDS and deduplicates replays!
        let pkt_c2_t9 = mk_pkt(&c2, 9, b"c2-t9");
        let mut p_lag = pkt_c2_t9.clone();
        entry.ingest_packet(&mut p_lag).unwrap();
        assert_eq!(entry.seen_in_tick(9), 1);
        assert_eq!(entry.seen_in_tick(10), 2);
        assert_eq!(entry.seen_in_tick(11), 1);
        assert_eq!(entry.high_water_tick(), Some(11));
        let mut replay_c2_t9 = pkt_c2_t9;
        assert_eq!(
            entry.ingest_packet(&mut replay_c2_t9),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );

        // 6. Stale tick 8 (now - 2) FAILS with StaleTick!
        let mut stale_t8 = mk_pkt(&c0, 8, b"stale-t8");
        assert_eq!(
            entry.ingest_packet(&mut stale_t8),
            Err(ConveyorError::StaleTick {
                tick: 8,
                current_tick: 11,
            })
        );

        // 7. Future tick 12 (now + 2) FAILS with FutureTick!
        let mut future_t12 = mk_pkt(&c0, 12, b"future-t12");
        assert_eq!(
            entry.ingest_packet(&mut future_t12),
            Err(ConveyorError::FutureTick { tick: 12, now: 10 })
        );

        // 8. Advance clock to 11 -> window shifts to [10, 12]: tick 9 expires (StaleTick),
        //    tick 12 succeeds by recycling tick 9's slot, while ticks 10 and 11 stay intact!
        clock.advance_to(11);
        let mut stale_t9 = mk_pkt(&c1, 9, b"stale-t9");
        assert_eq!(
            entry.ingest_packet(&mut stale_t9),
            Err(ConveyorError::StaleTick {
                tick: 9,
                current_tick: 11,
            })
        );
        let mut ok_t12 = mk_pkt(&c0, 12, b"ok-t12");
        entry.ingest_packet(&mut ok_t12).unwrap();
        assert_eq!(entry.high_water_tick(), Some(12));
        assert_eq!(entry.seen_in_tick(12), 1);
        assert_eq!(entry.seen_in_tick(10), 2);
        assert_eq!(entry.seen_in_tick(11), 1);

        // Replays of tick 10 and tick 11 STILL fail with DuplicateSlotInTick after slot recycling!
        let mut replay_t10 = pkt_c0_t10;
        assert_eq!(
            entry.ingest_packet(&mut replay_t10),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );
        let mut replay_t11 = pkt_early_t11;
        assert_eq!(
            entry.ingest_packet(&mut replay_t11),
            Err(ConveyorError::Hornet(HornetError::DuplicateSlotInTick))
        );
    }

    #[test]
    fn sticky_cohort_guard_admits_members_only_at_the_entry_relay() {
        let relays = [RelayNode::new(611), RelayNode::new(612), RelayNode::new(613)];
        let class = CellClass::Small4KiB;
        let cohort_id = 78u32;
        let member = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let outsider = ClientCircuit::setup(&relays, 999, cohort_id, 0, 100).unwrap();
        let mut members: BTreeSet<[u8; 32]> = (1..32u8).map(|i| [i; 32]).collect();
        members.insert(member.relay_pay_sessions()[0]);
        let guard = StickyCohortGuard::new(cohort_id, CohortSize::B32, MAX_STICKY_CHURN, 1, members).unwrap();
        let clock = ManualTickClock::new(10);
        let mut entry =
            ConveyorEntryBatcher::new(relays[0].clone(), 32, clock.clock()).with_cohort_guard(guard);
        let mk = |c: &ClientCircuit| {
            c.build_forward(10, &pack_e2e_data_cell(c.worker_key(), 10, cohort_id, class, b"x").unwrap())
        };
        // An authenticated outsider neither opens the tick window nor is forwarded.
        assert_eq!(entry.ingest_packet(&mut mk(&outsider)), Err(ConveyorError::NotCohortMember));
        assert_eq!(entry.high_water_tick(), None);
        assert_eq!(entry.cohort_rejected(), 1);
        entry.ingest_packet(&mut mk(&member)).unwrap();
        assert_eq!(entry.high_water_tick(), Some(10));
        assert_eq!(entry.ingest_packet(&mut mk(&outsider)), Err(ConveyorError::NotCohortMember));
        assert_eq!(entry.cohort_rejected(), 2);
    }

    #[test]
    fn paced_client_sends_one_authentic_cell_every_tick_idle_or_not() {
        let relays = [RelayNode::new(621), RelayNode::new(622), RelayNode::new(623)];
        let class = CellClass::Small4KiB;
        let circuit = ClientCircuit::setup(&relays, 999, 5, 0, 100).unwrap();
        let conveyor =
            LiveTcpConveyor::start(relays, 5, 0, 100, 999, 4, class, ConveyorFaults::default(), |_, _| Vec::new())
                .unwrap();
        let mut client = conveyor.connect().unwrap();
        let mut pacer = EpochLockedPacer::new(circuit, class);
        for tick in 0..4u64 {
            conveyor.advance_tick(tick);
            let msg: Option<&[u8]> = (tick == 2).then_some(b"work");
            // Idle ticks send cover that R_1 authenticates: one reply cell, never the
            // unauthenticated sentinel, so the uplink looks the same busy or idle.
            let (sent, replies, _) = client.send_paced_tick(&mut pacer, msg, false).unwrap();
            assert_eq!(sent, tick);
            assert_eq!(replies.len(), 1);
        }
        assert_eq!(pacer.counts(), (1, 3));
        drop(client);
        conveyor.shutdown();
    }

    /// Exit worker that answers every E2E cell carrying a `SURB` with `body` sealed back on it.
    fn surb_echo_worker(
        worker_key: [u8; 32],
        cohort_id: u32,
        class: CellClass,
    ) -> impl Fn(u64, Vec<Vec<u8>>) -> Vec<BackwardPacket> + Send + 'static {
        move |tick_id, cells| {
            cells
                .iter()
                .filter_map(|cell| {
                    let msg = unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, cell).ok()??;
                    let surb = SurbEnvelope::from_bytes(msg.get(..SURB_ENVELOPE_LEN)?).ok()?;
                    seal_reply_cell(surb, tick_id, cohort_id, class, &msg[SURB_ENVELOPE_LEN..]).ok()
                })
                .collect()
        }
    }

    fn surb_frame(circuit: &ClientCircuit, tick: u64, class: CellClass, tag: &[u8]) -> (ForwardPacket, SurbState) {
        let (surb, state) = circuit.build_surb_envelope(tick, class.payload_bytes());
        let mut body = surb.to_bytes().to_vec();
        body.extend_from_slice(tag);
        let cell = pack_e2e_data_cell(circuit.worker_key(), tick, circuit.cohort_id, class, &body).unwrap();
        (circuit.build_forward(tick, &cell), state)
    }

    /// GLM-RT-B6: at default settings a full `B`-member cohort of `512 KiB` cells spread over 64
    /// concurrent TCP sessions is served in ONE tick for `B = 64` (one circuit per session) and
    /// `B = 128` (two circuits per session). Each session gets back exactly its own reply cells.
    /// (Broadcasting the whole batch to every waiter under a flat 64 MiB budget seated
    /// `64 MiB / (B * 528 KB)` = 1 waiter at both sizes, refusing the other 63 sessions.) Sessions
    /// stay at 64 because client and relays share this process: each session holds three
    /// descriptors here (client end, accepted end, R_1's shutdown clone) under a 256-fd default.
    #[test]
    fn live_tcp_512kib_full_cohort_of_sessions_each_get_own_reply_in_one_tick() {
        let class = CellClass::Stamped512KiB;
        let sessions = 64usize;
        for (base, cohort) in [(701u32, CohortSize::B64), (711, CohortSize::B128)] {
            let batch_b = cohort.as_usize();
            let per_session = batch_b / sessions;
            let relays = [RelayNode::new(base), RelayNode::new(base + 1), RelayNode::new(base + 2)];
            let cohort_id = 120u32;
            let worker_key = [0x5au8; 32];
            let circuits: Vec<Vec<ClientCircuit>> = (0..sessions)
                .map(|_| {
                    (0..per_session)
                        .map(|_| {
                            ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 50, worker_key)
                                .unwrap()
                        })
                        .collect()
                })
                .collect();
            let conveyor = LiveTcpConveyor::start_with_config(
                relays,
                cohort_id,
                0,
                50,
                999,
                batch_b,
                class,
                // Only the window is widened so every member lands in tick 1 on a loaded test
                // host; it closes as soon as all B frames are in.
                ConveyorConfig { tick_mix_window: Duration::from_secs(60), ..Default::default() },
                surb_echo_worker(worker_key, cohort_id, class),
            )
            .unwrap();
            conveyor.advance_tick(1);
            let barrier = Arc::new(Barrier::new(sessions));
            let members: Vec<_> = circuits
                .into_iter()
                .enumerate()
                .map(|(i, owned)| {
                    let mut cli = conveyor.connect().unwrap();
                    let bar = barrier.clone();
                    thread::spawn(move || {
                        let tags: Vec<Vec<u8>> =
                            (0..owned.len()).map(|j| format!("member-{i}-{j}").into_bytes()).collect();
                        let (pkts, states): (Vec<_>, Vec<_>) =
                            owned.iter().zip(&tags).map(|(c, tag)| surb_frame(c, 1, class, tag)).unzip();
                        bar.wait();
                        let (replies, wire_bytes) = cli
                            .send_tick_measured(1, &pkts)
                            .unwrap_or_else(|e| panic!("B={batch_b} session {i} refused: {e:?}"));
                        assert_eq!(replies.len(), owned.len(), "B={batch_b} session {i}: one reply per frame");
                        assert_eq!(wire_bytes, 4 + owned.len() * (4 + class.backward_wire_bytes()));
                        for ((circuit, state), tag) in owned.iter().zip(&states).zip(tags) {
                            let opened: Vec<Vec<u8>> = replies
                                .iter()
                                .filter_map(|b| unpack_reply_cell(class, &circuit.open_surb_reply(state, b).ok()?).ok()?)
                                .collect();
                            assert_eq!(opened, vec![tag], "B={batch_b} session {i} must recover its own reply");
                        }
                    })
                })
                .collect();
            for m in members {
                m.join().unwrap();
            }
            assert_eq!(conveyor.r1_drop_count.load(Ordering::Relaxed), 0, "B={batch_b}");
            assert_eq!(conveyor.r1_stale_tick_rejected_count.load(Ordering::Relaxed), 0, "B={batch_b}");
            conveyor.shutdown();
        }
    }

    /// GLM-RT-B6: one authenticated insider that submits tick `T` and then `T + 1` cannot end tick
    /// `T`'s mixing window early. An honest member arriving later, still inside `T`'s window, is
    /// served in `T` (the old early flush sealed `T` on the insider's `T + 1` frame and answered
    /// the honest member `StaleTick`), and the insider's `T + 1` frame is served after `T` closes.
    #[test]
    fn insider_newer_tick_submission_does_not_end_open_tick_window() {
        let relays = [RelayNode::new(731), RelayNode::new(732), RelayNode::new(733)];
        let class = CellClass::Small4KiB;
        let cohort_id = 121u32;
        let worker_key = [0x5bu8; 32];
        let insider = ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key).unwrap();
        let honest = ClientCircuit::setup_with_worker_key(&relays, 999, cohort_id, 0, 100, worker_key).unwrap();
        let window = Duration::from_millis(800);
        let conveyor = LiveTcpConveyor::start_with_config(
            relays,
            cohort_id,
            0,
            100,
            999,
            8,
            class,
            ConveyorConfig { tick_mix_window: window, ..Default::default() },
            surb_echo_worker(worker_key, cohort_id, class),
        )
        .unwrap();
        conveyor.advance_tick(5);

        let (ins_t5, ins_t5_state) = surb_frame(&insider, 5, class, b"insider-t5");
        let (ins_t6, ins_t6_state) = surb_frame(&insider, 6, class, b"insider-t6");
        let (hon_t5, hon_t5_state) = surb_frame(&honest, 5, class, b"honest-t5");
        let mut cli_t5 = conveyor.connect().unwrap();
        let mut cli_t6 = conveyor.connect().unwrap();
        let mut cli_honest = conveyor.connect().unwrap();

        let opened_at = Instant::now();
        let insider_t5 = thread::spawn(move || {
            let replies = cli_t5.send_tick(5, &[ins_t5]).unwrap();
            (replies, opened_at.elapsed())
        });
        thread::sleep(Duration::from_millis(100));
        let insider_t6 = thread::spawn(move || cli_t6.send_tick(6, &[ins_t6]).unwrap());
        thread::sleep(Duration::from_millis(100));

        let honest_replies = cli_honest
            .send_tick(5, &[hon_t5])
            .expect("an honest tick-5 member inside the window must not be answered StaleTick");
        let opened = |c: &ClientCircuit, st: &SurbState, rs: &[BackwardPacket]| -> Vec<Vec<u8>> {
            rs.iter()
                .filter_map(|b| unpack_reply_cell(class, &c.open_surb_reply(st, b).ok()?).ok()?)
                .collect()
        };
        assert_eq!(opened(&honest, &hon_t5_state, &honest_replies), vec![b"honest-t5".to_vec()]);

        let (ins_t5_replies, t5_closed_after) = insider_t5.join().unwrap();
        assert_eq!(opened(&insider, &ins_t5_state, &ins_t5_replies), vec![b"insider-t5".to_vec()]);
        assert!(
            t5_closed_after >= window - Duration::from_millis(50),
            "tick 5 closed after {t5_closed_after:?}, before its {window:?} window"
        );
        let ins_t6_replies = insider_t6.join().unwrap();
        assert_eq!(opened(&insider, &ins_t6_state, &ins_t6_replies), vec![b"insider-t6".to_vec()]);
        assert_eq!(conveyor.r1_stale_tick_rejected_count.load(Ordering::Relaxed), 0);

        drop(cli_honest);
        conveyor.shutdown();
    }

    #[test]
    fn nested_setup_over_tcp_uses_only_public_descriptors_and_roundtrips_surb() {
        let relays = [RelayNode::new(631), RelayNode::new(632), RelayNode::new(633)];
        let class = CellClass::Small4KiB;
        let cohort_id = 79u32;
        let worker_id = 999u32;
        let worker_key = [0x42u8; 32];
        let conveyor = LiveTcpConveyor::start(
            relays,
            cohort_id,
            0,
            100,
            worker_id,
            1,
            class,
            ConveyorFaults::default(),
            move |tick_id, cells| {
                let mut replies = Vec::new();
                for cell in cells {
                    let Ok(Some(msg)) =
                        unpack_e2e_cell(&worker_key, tick_id, cohort_id, class, &cell)
                    else {
                        continue;
                    };
                    if msg.len() < SURB_ENVELOPE_LEN {
                        continue;
                    }
                    let Ok(surb) = SurbEnvelope::from_bytes(&msg[..SURB_ENVELOPE_LEN]) else {
                        continue;
                    };
                    if let Ok(reply) = seal_reply_cell(
                        surb,
                        tick_id,
                        cohort_id,
                        class,
                        &msg[SURB_ENVELOPE_LEN..],
                    ) {
                        replies.push(reply);
                    }
                }
                replies
            },
        )
        .unwrap();

        // Client provisioning sees only ids, addresses, public keys, and signatures. In particular,
        // no RelayNode or private relay field is captured by the setup/round-trip flow below.
        let relay_ids = conveyor.relay_ids();
        let relay_pks = conveyor.relay_publics();
        let setup_addrs = conveyor.relay_setup_addrs();
        let descriptors: [SignedRelayDescriptor; HOPS] = std::array::from_fn(|i| {
            let ed448 = Ed448SigningKey::from_seed([i as u8 + 1; 57]);
            let (mldsa_pk, mldsa_sk) =
                ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[i as u8 + 11; 32]);
            SignedRelayDescriptor::sign(
                RelayDescriptor {
                    role: RelayRole::Hornet,
                    listen_addr: setup_addrs[i].to_string(),
                    not_before_unix_s: 100,
                    not_after_unix_s: 200,
                    kem_public: WorkerPublicKey {
                        mlkem768_ek: relay_pks[i].mlkem768_ek,
                        decaf448_pk: relay_pks[i].decaf448_pk,
                    },
                    ed448_pk: ed448.verifying_key().0,
                    mldsa44_pk: mldsa_pk.try_into().unwrap(),
                },
                &ed448,
                &mldsa_sk,
            )
            .unwrap()
        });
        let pending = ClientCircuit::build_pq_setup_verified(
            relay_ids,
            &descriptors,
            150,
            worker_id,
            cohort_id,
            0,
            100,
            None,
        )
        .unwrap();
        let mut client = conveyor.connect().unwrap();
        let circuit = client.establish_nested_circuit(pending, worker_key).unwrap();

        let request = b"nested-public-descriptor-setup-roundtrip";
        let mut pacer = EpochLockedPacer::new(circuit.clone(), class);
        let (tick, replies, state) = client
            .send_paced_tick(&mut pacer, Some(request), true)
            .unwrap();
        assert_eq!(tick, 0);
        let state = state.unwrap();
        let mut opened = None;
        for reply in &replies {
            if let Ok(raw) = circuit.open_surb_reply(&state, reply) {
                if let Ok(Some(body)) = unpack_reply_cell(class, &raw) {
                    opened = Some(body);
                    break;
                }
            }
        }
        assert_eq!(opened.as_deref(), Some(request.as_slice()));
        drop(client);
        conveyor.shutdown();
    }
}
