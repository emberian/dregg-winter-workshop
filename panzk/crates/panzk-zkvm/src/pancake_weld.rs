//! End-to-end verified Pancake (`TwistRam`) ↔ `sem_vm` (`SemDsl`) ↔ `UmemTwistCo` / `PrefixUmem` ↔
//! `.zolean` weld over salted 48-byte (`384`-bit) `DRGLINK/BUS/v1` commitments.
//!
//! Related Lean definitions:
//! `panzk/lean/PanZk/Zkvm/PancakeSemVmWeld.lean` (`pancake_semvm_bus_weld_sound`,
//! `capRingPushStep_preserves_safety`, `pancakeCapRingBook`).
//!
//! Zero handwritten Rust constraints: [`pinned_pancake_cap_ring_program`] loads the canonical
//! Lean-emitted `SVB6` book [`PANCAKE_CAP_RING_SEMBOOK`] (`TurboShake12` +
//! `ArenaHashPtr`) directly via [`SemVmProgram::from_lean_book_bytes`],
//! pairs it with hiding [`dsig_slab::twist::UmemTwistCo`] (`UniformPlan`, `BinZkProfile::Standard128`)
//! boundary commitments `pre_umem_root -> post_umem_root`, and links the exact 48-byte
//! `DRGLINK/BUS/v1` `commit48` bus port directly into a hiding `.zolean` [`ZoleanCert`] deriving
//! the closed safety conclusion `⊢ SafetyInvariant(post_mem_root)`.

use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::twist::{
    UmemChainError, UmemChainProof, params as twist_params, prove_umem_chain,
    segments as twist_segments, verify_umem_chain,
};
use dsig_twist::{Init, Op as TwistOp, TwistError, TwistParams, TwistWitness, UmemRoot};

use crate::sem_vm::{
    HashSpongeKind, SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement,
    SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};
use crate::zolean::{
    BusPortDir, EMPTY_CTX_SENTINEL, HolographicEnv, IMPORT_FVAR_BASE, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort,
    ZoleanBusWitness, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry,
    ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness,
};

#[inline]
fn ts12(inputs: [u64; 8]) -> [u64; 4] {
    HashSpongeKind::TurboShake12.hash64(inputs)
}

fn os_fresh_seed(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u8; 32], PancakeWeldError> {
    crate::fresh_zk_seed(domain, caller_entropy)
        .map_err(|e| PancakeWeldError::EntropyUnavailable(e.to_string()))
}

#[cfg(feature = "full")]
use crate::prefix_umem::{BitPrefix, PrefixRadixUmem, PrefixUmemError, UmemRegionSlot};

/// Lean-emitted `SVB6` bytes of `PanZk.Zkvm.PancakeSemVmWeld.pancakeCapRingBook`.
pub const PANCAKE_CAP_RING_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/pancake_cap_ring.sembook");

/// Canonical domain separator `"PNKEVTv1"` matching `PanZk.Zkvm.PancakeSemVmWeld.domPancakeEv`.
pub const DOM_PANCAKE_EV: u64 = 0x504E_4B45_5654_7631;
/// Canonical domain separator `"PNKBUSv1"` matching `PanZk.Zkvm.PancakeSemVmWeld.domPancakeWeldBus`.
pub const DOM_PANCAKE_WELD_BUS: u64 = 0x504E_4B42_5553_7631;
/// Program tag `"PNKRING1"` matching `PanZk.Zkvm.PancakeSemVmWeld.progTagCapRingV1`.
pub const PROG_TAG_CAP_RING_V1: u64 = 0x504E_4B52_494E_4731;
/// Domain tag compressing a 48-byte [`UmemRoot`] into a 256-bit `sem_vm` boundary root.
pub const DOM_UMEM_ROOT_COMPRESS: u64 = 0x504E_4B55_4D45_4D31;

/// `.zolean` predicate constant ID for `CrepSpec : Nat^12 -> Prop`, applied to the memory root before,
/// the memory root after and the statement payload; the book carries it
/// (`PanZk.Zkvm.PancakeSemVmWeld.crepSpecConstIdCapRing`).
pub const CREP_SPEC_CONST_ID_CAP_RING: u64 = 6;
/// `.zolean` predicate constant ID for `CapRingSafetyInvariant : Nat -> Nat -> Nat -> Nat -> Prop`.
pub const SAFETY_INVARIANT_CONST_ID: u64 = 7002;
/// `.zolean` Hoare implication constant ID `capRingPush_hoare_safety`.
pub const HOARE_SAFETY_THM_CONST_ID: u64 = 7003;

/// `log2(16)` = `4` address bits for the 16-cell bounded capability ring-buffer RAM page.
pub const CAP_RING_LOG_K: usize = 4;
/// Number of 64-bit cells in the bounded capability ring-buffer RAM page (`2^4 = 16`).
pub const CAP_RING_CELLS: usize = 1 << CAP_RING_LOG_K;
/// Number of static `RamEvent` sites of `capRingPushProg` (Lean `capRingPushProg_ramEvents`).
pub const CAP_RING_STATIC_EVENTS: usize = 25;
/// Cycle bits of the page's Twist RAM: a cycle per event, padded to `2^5` with reads of cell 0.
pub const CAP_RING_LOG_T: usize = 5;

const DOM_LVL_NODE: u64 = 0x5A4C_4C56_4C4E_4431;
const DOM_EXPR_NODE: u64 = 0x5A4C_4558_504E_4431;

const SEED_DOMAIN_SALT: &[u8] = b"panzk-zkvm/pancake_weld/bus_salt/v1";
const SEED_DOMAIN_TWIST: &[u8] = b"panzk-zkvm/pancake_weld/umem_twist/v1";
const SEED_DOMAIN_SEMVM: &[u8] = b"panzk-zkvm/pancake_weld/sem_vm/v1";
const SEED_DOMAIN_ZOLEAN: &[u8] = b"panzk-zkvm/pancake_weld/zolean/v1";

static PINNED_CAP_RING_PROGRAM: OnceLock<SemVmProgram> = OnceLock::new();

/// Errors produced when executing, proving, or verifying a Pancake ↔ `sem_vm` ↔ `.zolean` weld.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PancakeWeldError {
    EntropyUnavailable(String),
    SemVm(SemVmError),
    Twist(TwistError),
    UmemChain(UmemChainError),
    Zolean(ZoleanError),
    #[cfg(feature = "full")]
    PrefixUmem(PrefixUmemError),
    InvalidMemoryLength(usize),
    UnsafeInitialState,
    ForgedRamResponse { event_idx: usize, expected: u64, got: u64 },
    OutOfBoundsAddress(u64),
    KernelTrapped(SemOutcome),
    BookDigestMismatch,
    SchemaMismatch,
    SettledRootMismatch,
    BusPortLinkMismatch(&'static str),
    ZoleanStatementMismatch(&'static str),
}

impl From<SemVmError> for PancakeWeldError {
    fn from(e: SemVmError) -> Self {
        Self::SemVm(e)
    }
}

impl From<TwistError> for PancakeWeldError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<UmemChainError> for PancakeWeldError {
    fn from(e: UmemChainError) -> Self {
        Self::UmemChain(e)
    }
}

impl From<ZoleanError> for PancakeWeldError {
    fn from(e: ZoleanError) -> Self {
        Self::Zolean(e)
    }
}

#[cfg(feature = "full")]
impl From<PrefixUmemError> for PancakeWeldError {
    fn from(e: PrefixUmemError) -> Self {
        Self::PrefixUmem(e)
    }
}

/// Load the canonical Lean-emitted `pancake_cap_ring.sembook` (`SVB6`) once.
pub fn pinned_pancake_cap_ring_program() -> Result<&'static SemVmProgram, PancakeWeldError> {
    if let Some(p) = PINNED_CAP_RING_PROGRAM.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(PANCAKE_CAP_RING_SEMBOOK)?;
    Ok(PINNED_CAP_RING_PROGRAM.get_or_init(|| parsed))
}

#[inline]
fn digest48_to_words(d: &BinDigest) -> [u64; 6] {
    let mut out = [0u64; 6];
    for (i, slot) in out.iter_mut().enumerate() {
        *slot = u64::from_le_bytes(d[i * 8..(i + 1) * 8].try_into().unwrap());
    }
    out
}

/// Compress a 48-byte `UmemTwistCo` [`UmemRoot`] into a canonical 256-bit (`4 × u64`) boundary root
/// fed into `pancake_cap_ring.sembook`.
pub fn compress_umem_root(root: UmemRoot) -> [u64; 4] {
    let mut words = [0u64; 6];
    let raw = root.as_bytes();
    for (i, chunk) in raw.chunks_exact(8).enumerate().take(6) {
        words[i] = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    ts12([
        DOM_UMEM_ROOT_COMPRESS,
        u64::from(root.tag()),
        words[0],
        words[1],
        words[2],
        words[3],
        words[4],
        words[5],
    ])
}

/// Mirror of `PanZk.Compile.TwistRam.RamEvent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RamEvent {
    pub live: bool,
    pub is_write: bool,
    pub addr: u64,
    pub val: u64,
}

/// Mirror of `PanZk.Zkvm.PancakeSemVmWeld.eventsDigest`.
pub fn events_digest(prog_tag: u64, arg0: u64, arg1: u64, evs: &[RamEvent]) -> [u64; 4] {
    let mut acc = [DOM_PANCAKE_EV, prog_tag, arg0, arg1];
    for ev in evs {
        acc = ts12([
            acc[0],
            acc[1],
            acc[2],
            acc[3],
            u64::from(ev.live),
            u64::from(ev.is_write),
            ev.addr,
            ev.val,
        ]);
    }
    acc
}

/// Mirror of `PanZk.Zkvm.PancakeSemVmWeld.pancakeStmtPayload`.
pub fn pancake_stmt_payload(
    prog_tag: u64,
    arg0: u64,
    arg1: u64,
    out_var0: u64,
    final_clock: u64,
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    evs: &[RamEvent],
) -> [u64; 4] {
    let ev_d = events_digest(prog_tag, arg0, arg1, evs);
    let io_h = ts12([
        ev_d[0],
        ev_d[1],
        ev_d[2],
        ev_d[3],
        out_var0,
        final_clock,
        0,
        evs.len() as u64,
    ]);
    let mem_h = ts12([
        pre_mem_root[0],
        pre_mem_root[1],
        pre_mem_root[2],
        pre_mem_root[3],
        post_mem_root[0],
        post_mem_root[1],
        post_mem_root[2],
        post_mem_root[3],
    ]);
    ts12([
        mem_h[0], mem_h[1], mem_h[2], mem_h[3], io_h[0], io_h[1], io_h[2], io_h[3],
    ])
}

/// The expression hash of the constant `const_id` applied to the literals `args` in order.
fn pred_app_hash(const_id: u64, args: &[u64]) -> [u64; 4] {
    let lu = ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]);
    let mut cur = ts12([DOM_EXPR_NODE, 3, const_id, 0, lu[0], lu[1], lu[2], lu[3]]);
    for &w in args {
        let lit = ts12([DOM_EXPR_NODE, 8, w, 0, 0, 0, 0, 0]);
        let pair = ts12([cur[0], cur[1], cur[2], cur[3], lit[0], lit[1], lit[2], lit[3]]);
        cur = ts12([DOM_EXPR_NODE, 4, pair[0], pair[1], pair[2], pair[3], 0, 0]);
    }
    cur
}

/// The arguments of `CrepSpec`: the memory roots before and after, then the statement payload.
fn crep_spec_args(pre_mem_root: [u64; 4], post_mem_root: [u64; 4], payload: [u64; 4]) -> [u64; 12] {
    let mut args = [0u64; 12];
    args[..4].copy_from_slice(&pre_mem_root);
    args[4..8].copy_from_slice(&post_mem_root);
    args[8..].copy_from_slice(&payload);
    args
}

/// Mirror of `PanZk.Zkvm.PancakeSemVmWeld.crepSpecExprHashDirect`.
pub fn crep_spec_expr_hash(const_id: u64, pre_mem_root: [u64; 4], post_mem_root: [u64; 4], payload: [u64; 4]) -> [u64; 4] {
    pred_app_hash(const_id, &crep_spec_args(pre_mem_root, post_mem_root, payload))
}

/// Mirror of `PanZk.Zkvm.PancakeSemVmWeld.pancakeSettledRoot`.
pub fn pancake_settled_root(
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    schema: u64,
    commit48: &BinDigest,
) -> [u64; 4] {
    let cw = digest48_to_words(commit48);
    let mem_h = ts12([
        pre_mem_root[0],
        pre_mem_root[1],
        pre_mem_root[2],
        pre_mem_root[3],
        post_mem_root[0],
        post_mem_root[1],
        post_mem_root[2],
        post_mem_root[3],
    ]);
    let bus_d = ts12([
        DOM_PANCAKE_WELD_BUS,
        schema,
        cw[0],
        cw[1],
        cw[2],
        cw[3],
        cw[4],
        cw[5],
    ]);
    ts12([
        mem_h[0], mem_h[1], mem_h[2], mem_h[3], bus_d[0], bus_d[1], bus_d[2], bus_d[3],
    ])
}

// =================================================================================================
// 1. Bounded Capability Ring-Buffer State, Honest Event Tracer, & Twist RAM Trace Builder
// =================================================================================================

/// Structured view of the 16-cell bounded capability ring-buffer RAM page (`capRingLayout`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapRingState {
    pub cells: [u64; CAP_RING_CELLS],
}

impl CapRingState {
    /// Construct a safe initial capability ring state (automatically computing `checksum`).
    pub fn new(head: u64, count: u64, epoch: u64, slots: [u64; 8], perm_mask: u64) -> Self {
        let mut cells = [0u64; CAP_RING_CELLS];
        cells[0] = head;
        cells[1] = count;
        cells[2] = epoch;
        cells[4..12].copy_from_slice(&slots);
        cells[12] = perm_mask;
        cells[3] = cap_ring_checksum(&cells);
        Self { cells }
    }

    pub fn from_vec(mem: &[u64]) -> Result<Self, PancakeWeldError> {
        if mem.len() != CAP_RING_CELLS {
            return Err(PancakeWeldError::InvalidMemoryLength(mem.len()));
        }
        let mut cells = [0u64; CAP_RING_CELLS];
        cells.copy_from_slice(mem);
        Ok(Self { cells })
    }

    pub fn head(&self) -> u64 {
        self.cells[0]
    }

    pub fn count(&self) -> u64 {
        self.cells[1]
    }

    pub fn epoch(&self) -> u64 {
        self.cells[2]
    }

    pub fn checksum(&self) -> u64 {
        self.cells[3]
    }

    pub fn perm_mask(&self) -> u64 {
        self.cells[12]
    }

    /// Mirrors `PanZk.Zkvm.PancakeSemVmWeld.CapRingSafe`.
    pub fn is_safe(&self) -> bool {
        self.head() < 8 && self.count() <= 8 && self.checksum() == cap_ring_checksum(&self.cells)
    }

    pub fn to_vec(&self) -> Vec<u64> {
        self.cells.to_vec()
    }
}

/// Pure 8-slot XOR checksum matching `PanZk.Zkvm.PancakeSemVmWeld.capRingChecksum`.
pub fn cap_ring_checksum(cells: &[u64; CAP_RING_CELLS]) -> u64 {
    cells[4]
        ^ cells[5]
        ^ cells[6]
        ^ cells[7]
        ^ cells[8]
        ^ cells[9]
        ^ cells[10]
        ^ cells[11]
}

/// Complete execution trace of `capRingPushProg`: its `RamEvent`s in the program's order, per-site load
/// responses, final memory image, and `TwistOp` cycle schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapRingTrace {
    pub init_mem: [u64; CAP_RING_CELLS],
    pub final_mem: [u64; CAP_RING_CELLS],
    pub new_cap_word: u64,
    pub req_mask: u64,
    pub init_clock: u64,
    pub final_clock: u64,
    pub out_var0: u64,
    pub accepted: bool,
    pub resps: [u64; CAP_RING_STATIC_EVENTS],
    pub events: [RamEvent; CAP_RING_STATIC_EVENTS],
    pub twist_ops: Vec<TwistOp>,
}

/// Check a `RamEvent` stream against `mem_init`, mirroring `PanZk.Compile.TwistRam.checkRam`.
pub fn check_ram_events(
    mem_init: &[u64; CAP_RING_CELLS],
    events: &[RamEvent],
) -> Result<[u64; CAP_RING_CELLS], PancakeWeldError> {
    let mut mem = *mem_init;
    for (idx, ev) in events.iter().enumerate() {
        if !ev.live {
            continue;
        }
        if ev.addr % 8 != 0 || (ev.addr / 8) as usize >= CAP_RING_CELLS {
            return Err(PancakeWeldError::OutOfBoundsAddress(ev.addr));
        }
        let cell = (ev.addr / 8) as usize;
        if ev.is_write {
            mem[cell] = ev.val;
        } else if mem[cell] != ev.val {
            return Err(PancakeWeldError::ForgedRamResponse {
                event_idx: idx,
                expected: mem[cell],
                got: ev.val,
            });
        }
    }
    Ok(mem)
}

/// Trace `capRingPushProg` on `(state, new_cap_word, req_mask, init_clock)`, producing the exact
/// `RamEvent` stream, per-site load responses, and `TwistOp` schedule matching Lean's `texec`.
pub fn trace_cap_ring_push(
    state: &CapRingState,
    new_cap_word: u64,
    req_mask: u64,
    init_clock: u64,
) -> Result<CapRingTrace, PancakeWeldError> {
    if !state.is_safe() {
        return Err(PancakeWeldError::UnsafeInitialState);
    }
    let mut mem = state.cells;
    let mut events: Vec<RamEvent> = Vec::with_capacity(CAP_RING_STATIC_EVENTS);
    let load = |events: &mut Vec<RamEvent>, addr: u64, val: u64| {
        events.push(RamEvent { live: true, is_write: false, addr, val });
        val
    };

    // The header, then the eight slots the program recomputes the checksum from before it writes
    // anything (`loadHeader`, `enforcePreSafe`; a safe state passes the check).
    let head = load(&mut events, 0, mem[0]);
    let count = load(&mut events, 8, mem[1]);
    let epoch = load(&mut events, 16, mem[2]);
    let perm = load(&mut events, 96, mem[12]);
    let checksum = load(&mut events, 24, mem[3]);
    for i in 0..8 {
        load(&mut events, slot_addr(i), mem[4 + i as usize]);
    }

    let accepted = count < 8 && (perm & req_mask) == req_mask;
    if accepted && init_clock < 8 {
        return Err(PancakeWeldError::KernelTrapped(SemOutcome::Trap));
    }
    // The accepting branch: three stores, the checksum loop, its store. A refused push emits the
    // same events, none of them live, from the variables as they are (no assignment ran).
    let slot_idx = head.wrapping_add(count) & 7;
    let bump = u64::from(accepted);
    let new_count = count + bump;
    let store = |events: &mut Vec<RamEvent>, mem: &mut [u64; CAP_RING_CELLS], addr: u64, val: u64| {
        events.push(RamEvent { live: accepted, is_write: true, addr, val });
        if accepted {
            mem[(addr / 8) as usize] = val;
        }
    };
    store(&mut events, &mut mem, slot_addr(slot_idx), new_cap_word);
    store(&mut events, &mut mem, 8, new_count);
    store(&mut events, &mut mem, 16, epoch.wrapping_add(bump));
    for i in 0..8 {
        if accepted {
            load(&mut events, slot_addr(i), mem[4 + i as usize]);
        } else {
            // The loop's index variable still holds the checksum the header load left in it.
            events.push(RamEvent { live: false, is_write: false, addr: slot_addr(checksum), val: 0 });
        }
    }
    let new_checksum = if accepted { cap_ring_checksum(&mem) } else { checksum };
    store(&mut events, &mut mem, 24, new_checksum);

    let events: [RamEvent; CAP_RING_STATIC_EVENTS] = events.try_into().expect("an event per static site");
    let checked_mem = check_ram_events(&state.cells, &events)?;
    debug_assert_eq!(checked_mem, mem);
    let twist_ops = events
        .iter()
        .map(|ev| match *ev {
            RamEvent { live: false, .. } => TwistOp::Read(0),
            RamEvent { is_write: false, addr, .. } => TwistOp::Read((addr / 8) as u32),
            RamEvent { addr, val, .. } => TwistOp::Write((addr / 8) as u32, val),
        })
        .chain(core::iter::repeat(TwistOp::Read(0)))
        .take(1 << CAP_RING_LOG_T)
        .collect();

    Ok(CapRingTrace {
        init_mem: state.cells,
        final_mem: mem,
        new_cap_word,
        req_mask,
        init_clock,
        final_clock: if accepted { init_clock - 8 } else { init_clock },
        out_var0: if accepted { (1u64 << 32) | new_count } else { 0 },
        accepted,
        resps: events.map(|ev| if ev.is_write { 0 } else { ev.val }),
        events,
        twist_ops,
    })
}

/// The address `capRingPushProg` computes for slot `i` (`32 + (i << 3)`, wrapping as its words do).
fn slot_addr(i: u64) -> u64 {
    32u64.wrapping_add(i << 3)
}

/// Pack the `initial_arena` consumed by Lean-emitted `pancake_cap_ring.sembook`.
pub fn pack_pancake_initial_arena(
    bus_salt: [u64; 4],
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    init_clock: u64,
    resps: &[u64; CAP_RING_STATIC_EVENTS],
) -> Vec<u64> {
    // Cells 0..1: bus_salt (4 words)
    // Cells 2..3: pre_mem_root (4 words)
    // Cells 4..5: post_mem_root (4 words)
    // Cell 6: (init_clock, 0) (2 words)
    // Cells 7..31: (resps[k], 0) (50 words)
    const CELLS: usize = 7 + CAP_RING_STATIC_EVENTS;
    const { assert!(CELLS.is_multiple_of(2), "digests are two cells at an even cell") };
    let mut arena = Vec::with_capacity(2 * CELLS);
    arena.extend_from_slice(&bus_salt);
    arena.extend_from_slice(&pre_mem_root);
    arena.extend_from_slice(&post_mem_root);
    arena.push(init_clock);
    arena.push(0);
    for &r in resps {
        arena.push(r);
        arena.push(0);
    }
    arena
}

// =================================================================================================
// 2. `.zolean` Hoare Safety Environment & Linked Witness Builder
// =================================================================================================

/// Registered `.zolean` environment binding
/// `capRingPush_hoare_safety : CrepSpec(preMemRoot, postMemRoot, payload) -> SafetyInvariant(postMemRoot)`.
#[derive(Clone, Debug)]
pub struct PancakeHoareZoleanEnv {
    pub env: HolographicEnv,
    pub levels: Vec<ZoleanLevelKind>,
    pub exprs: Vec<ZoleanExprKind>,
    pub crep_spec_expr_idx: u32,
    pub safety_goal_expr_idx: u32,
    pub hoare_imp_expr_idx: u32,
    pub hoare_thm_const_expr_idx: u32,
    pub hoare_thm_env_idx: usize,
    pub crep_spec_expr_hash: [u64; 4],
    pub hoare_imp_expr_hash: [u64; 4],
    pub safety_goal_hash: BinDigest,
}

fn push_pred_app(exprs: &mut Vec<ZoleanExprKind>, const_id: u64, ulst_nil: u32, args: &[u64]) -> u32 {
    let mut cur = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id,
        ulst: ulst_nil,
        is_ctor_nf: false,
        ctor_env_idx: None,
    });
    for &w in args {
        let lit = exprs.len() as u32;
        exprs.push(ZoleanExprKind::LitNat(w));
        let app = exprs.len() as u32;
        exprs.push(ZoleanExprKind::App(cur, lit));
        cur = app;
    }
    cur
}

/// Build the `.zolean` `HolographicEnv` registering the Hoare safety implication
/// `capRingPush_hoare_safety : CrepSpec(pre_mem_root, post_mem_root, payload) -> CapRingSafetyInvariant(post_mem_root)`.
/// The program checks the state it starts from, so its specification needs no premise about it.
pub fn build_pancake_hoare_zolean_env(
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    payload: [u64; 4],
) -> Result<PancakeHoareZoleanEnv, PancakeWeldError> {
    let levels = vec![ZoleanLevelKind::ListNil];
    let mut exprs = Vec::new();
    let crep_spec_expr_idx = push_pred_app(&mut exprs, CREP_SPEC_CONST_ID_CAP_RING, 0, &crep_spec_args(pre_mem_root, post_mem_root, payload));
    let safety_goal_expr_idx = push_pred_app(&mut exprs, SAFETY_INVARIANT_CONST_ID, 0, &post_mem_root);
    let hoare_imp_expr_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::ForallE(crep_spec_expr_idx, safety_goal_expr_idx));
    let hoare_thm_const_expr_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id: HOARE_SAFETY_THM_CONST_ID,
        ulst: 0,
        is_ctor_nf: false,
        ctor_env_idx: None,
    });

    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: safety_goal_expr_idx,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let crep_hash = crep_spec_expr_hash(CREP_SPEC_CONST_ID_CAP_RING, pre_mem_root, post_mem_root, payload);
    let safety_expr_hash = pred_app_hash(SAFETY_INVARIANT_CONST_ID, &post_mem_root);
    let imp_pair = ts12([
        crep_hash[0],
        crep_hash[1],
        crep_hash[2],
        crep_hash[3],
        safety_expr_hash[0],
        safety_expr_hash[1],
        safety_expr_hash[2],
        safety_expr_hash[3],
    ]);
    let crep_spec_expr_hash = crep_hash;
    let hoare_imp_expr_hash = ts12([
        DOM_EXPR_NODE,
        6,
        imp_pair[0],
        imp_pair[1],
        imp_pair[2],
        imp_pair[3],
        0,
        0,
    ]);
    let safety_goal_hash = tmp.compute_goal_hash()?;

    let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
        const_id: HOARE_SAFETY_THM_CONST_ID,
        num_us: 0,
        decl_kind: ZoleanDeclKind::Axiom,
        raw_hash: hoare_imp_expr_hash,
    }]);

    Ok(PancakeHoareZoleanEnv {
        env,
        levels,
        exprs,
        crep_spec_expr_idx,
        safety_goal_expr_idx,
        hoare_imp_expr_idx,
        hoare_thm_const_expr_idx,
        hoare_thm_env_idx: 0,
        crep_spec_expr_hash,
        hoare_imp_expr_hash,
        safety_goal_hash,
    })
}

/// Build the `.zolean` witness deriving `⊢ CapRingSafetyInvariant(post_mem_root)` by combining
/// `CiteEnv(capRingPush_hoare_safety)` with a single `BusImportHyp` importing `⊢ CrepSpec(pre, post, payload)`
/// over the exact 48-byte `DRGLINK/BUS/v1` `commit48` emitted by `pancake_cap_ring.sembook`!
pub fn build_linked_safety_zolean_witness(
    hoare_env: &PancakeHoareZoleanEnv,
    bus_salt: [u64; 4],
) -> ZoleanWitness {
    let mut exprs = hoare_env.exprs.clone();
    let h_crep_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE)));
    let app_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::App(hoare_env.hoare_thm_const_expr_idx, h_crep_expr));

    let bus_ports = vec![ZoleanBusWitness {
        direction: BusPortDir::ImportHyp,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: hoare_env.crep_spec_expr_hash,
        salt: bus_salt,
    }];

    let facts = vec![
        // Fact 0: `CiteEnv` raw theorem typing `hoare_thm : CrepSpec -> SafetyInvariant`
        ZoleanFactStep {
            rank: 1,
            cls: 8,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: hoare_env.hoare_thm_const_expr_idx,
            b_expr: hoare_env.hoare_imp_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CiteEnv {
                sub: 0,
                decl_kind: ZoleanDeclKind::Axiom,
                env_idx: hoare_env.hoare_thm_env_idx,
                raw_hash: hoare_env.hoare_imp_expr_hash,
                poly_prem: None,
            },
        },
        // Fact 1: lift `CiteEnv` into closed `HasType [] hoare_thm (CrepSpec -> SafetyInvariant)`
        ZoleanFactStep {
            rank: 2,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: hoare_env.hoare_thm_const_expr_idx,
            b_expr: hoare_env.hoare_imp_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
        },
        // Fact 2: `BusImportHyp` importing `⊢ CrepSpec(pre, post, payload)` over exact 48B `DRGLINK/BUS/v1`!
        ZoleanFactStep {
            rank: 3,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: h_crep_expr,
            b_expr: hoare_env.crep_spec_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BusImportHyp {
                port_idx: 0,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
            },
        },
        // Fact 3: `CongSubstApp (sub = 6)` O(1) closed `ModusPonens` -> `⊢ SafetyInvariant(post_mem_root)`!
        ZoleanFactStep {
            rank: 4,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: app_expr,
            b_expr: hoare_env.safety_goal_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 6,
                lift_on_inst_eq: false,
                p1: Some(1),
                p2: Some(2),
                p3: None,
                e1: app_expr,
                e2: Some(hoare_env.safety_goal_expr_idx),
                e3: Some(hoare_env.hoare_imp_expr_idx),
                l1: None,
                l2: None,
            },
        },
    ];

    ZoleanWitness {
        levels: hoare_env.levels.clone(),
        exprs,
        facts,
        goal_fact_idx: 3,
        goal_expr_idx: hoare_env.safety_goal_expr_idx,
        bus_ports,
        nat_env_idx: None,
        reflect: None,
    }
}

// =================================================================================================
// 3. Complete Hiding `UniformPlan` (`Standard128`) Prover & Verifier
// =================================================================================================

/// Twist RAM layout and parameters for the 16-cell, 32-cycle capability ring page.
pub fn cap_ring_twist_layout() -> Result<(TwistParams, Layout), PancakeWeldError> {
    let tp = twist_params(CAP_RING_LOG_K, CAP_RING_LOG_T)?;
    let seg_names: Vec<(String, usize)> = twist_segments(&tp)
        .iter()
        .map(|(s, v)| (format!("ram/{s}"), *v))
        .collect();
    let seg_specs: Vec<(&str, usize)> = seg_names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&seg_specs)
        .map_err(|e| PancakeWeldError::UmemChain(UmemChainError::Slab(format!("{e:?}"))))?;
    Ok((tp, layout))
}

/// Complete end-to-end hiding `UniformPlan` (`Standard128` or `Everyday80`) Pancake ↔ `sem_vm` ↔
/// `UmemTwistCo` ↔ `.zolean` certificate linked across salted 48-byte `DRGLINK/BUS/v1`.
#[derive(Clone, Debug)]
pub struct PancakeWeldCert {
    pub profile: BinZkProfile,
    pub book_digest: BinDigest,
    pub sem_statement: SemVmStatement,
    pub sem_proof: SemVmZkProof,
    pub umem_chain: UmemChainProof,
    pub pre_umem_root: UmemRoot,
    pub post_umem_root: UmemRoot,
    pub bus_schema: u64,
    pub bus_commit48: BinDigest,
    pub zolean_cert: ZoleanCert,
}

impl PancakeWeldCert {
    pub fn sem_proof_bytes(&self) -> usize {
        self.sem_proof.byte_len()
    }
}

/// Execute `pancake_cap_ring.sembook` directly on raw inputs & arena (useful for negative trap tests).
pub fn execute_raw_pancake_cap_ring(
    new_cap_word: u64,
    req_mask: u64,
    initial_arena: Vec<u64>,
) -> Result<SemExecution, PancakeWeldError> {
    let prog = pinned_pancake_cap_ring_program()?;
    Ok(prog.execute(0, new_cap_word, req_mask, 64, [0u64; 4], initial_arena)?)
}

/// Prove a complete stateful `capRingPushProg` transition in hiding `UniformPlan` ZK (`Standard128`
/// recommended), combining:
/// 1. `UmemTwistCo` hiding boundary-root RAM continuation (`pre_umem_root -> post_umem_root`);
/// 2. Lean-emitted `pancake_cap_ring.sembook` `sem_vm` hiding proof binding `(pre_mem_root,
///    post_mem_root, bus_commit48)` in `settled_root`;
/// 3. Linked hiding `.zolean` [`ZoleanCert`] importing `⊢ CrepSpec` over the exact 48-byte
///    `DRGLINK/BUS/v1` `commit48` to derive `⊢ CapRingSafetyInvariant(post_mem_root)`.
///
/// Draws fresh OS CSPRNG entropy via [`crate::fresh_zk_seed`] for the `DRGLINK/BUS/v1` salt and
/// every hiding prover blinding tape (never falls back to deterministic zero entropy).
pub fn prove_pancake_cap_ring_weld(
    state: &CapRingState,
    new_cap_word: u64,
    req_mask: u64,
    init_clock: u64,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(PancakeWeldCert, CapRingTrace, PancakeHoareZoleanEnv), PancakeWeldError> {
    if !state.is_safe() {
        return Err(PancakeWeldError::UnsafeInitialState);
    }
    let trace = trace_cap_ring_push(state, new_cap_word, req_mask, init_clock)?;
    let (tp, layout) = cap_ring_twist_layout()?;

    // 1. Build and prove hiding `UmemTwistCo` continuation (`pre_umem_root -> post_umem_root`):
    let (twist_wit, twist_final) =
        TwistWitness::execute_ops(&tp, &Init::Image(trace.init_mem.to_vec()), &trace.twist_ops)?;
    debug_assert_eq!(twist_final.as_slice(), &trace.final_mem[..]);

    let twist_seed = os_fresh_seed(SEED_DOMAIN_TWIST, caller_entropy)?;
    let mut twist_rng = XofRng::from_seed(twist_seed);
    let umem_chain = prove_umem_chain(
        &layout,
        "ram",
        &tp,
        trace.init_mem.to_vec(),
        &[twist_wit],
        vec![trace.final_mem.to_vec()],
        profile,
        dsig_binfield::Destination::Offchain,
        &mut twist_rng,
    )?;
    let pre_umem_root = umem_chain.roots[0];
    let post_umem_root = umem_chain.roots[1];
    let pre_mem_root = compress_umem_root(pre_umem_root);
    let post_mem_root = compress_umem_root(post_umem_root);

    // 2. Draw fresh 256-bit `DRGLINK/BUS/v1` blinding salt from OS CSPRNG:
    let salt_seed = os_fresh_seed(SEED_DOMAIN_SALT, caller_entropy)?;
    let mut salt_rng = XofRng::from_seed(salt_seed);
    let bus_salt = [
        salt_rng.next_u64(),
        salt_rng.next_u64(),
        salt_rng.next_u64(),
        salt_rng.next_u64(),
    ];

    // 3. Execute & prove Lean-emitted `pancake_cap_ring.sembook` in hiding `UniformPlan` ZK:
    let payload = pancake_stmt_payload(
        PROG_TAG_CAP_RING_V1,
        new_cap_word,
        req_mask,
        trace.out_var0,
        trace.final_clock,
        pre_mem_root,
        post_mem_root,
        &trace.events,
    );
    let crep_eh = crep_spec_expr_hash(CREP_SPEC_CONST_ID_CAP_RING, pre_mem_root, post_mem_root, payload);
    let bus_wit = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: crep_eh,
        salt: bus_salt,
    };
    let bus_commit48 = bus_wit.commit48();
    let expected_settled =
        pancake_settled_root(pre_mem_root, post_mem_root, ZOLEAN_PROP_BUS_SCHEMA, &bus_commit48);

    let arena = pack_pancake_initial_arena(
        bus_salt,
        pre_mem_root,
        post_mem_root,
        init_clock,
        &trace.resps,
    );
    let prog = pinned_pancake_cap_ring_program()?;
    let sem_exec = prog.execute(0, new_cap_word, req_mask, 64, [0u64; 4], arena)?;
    if sem_exec.statement.outcome != SemOutcome::Ok {
        return Err(PancakeWeldError::KernelTrapped(sem_exec.statement.outcome));
    }
    if sem_exec.statement.settled_root != expected_settled {
        return Err(PancakeWeldError::SettledRootMismatch);
    }

    let sem_seed = os_fresh_seed(SEED_DOMAIN_SEMVM, caller_entropy)?;
    let sem_proof = prog.prove(&sem_exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), sem_seed))?;

    // 4. Prove linked hiding `.zolean` certificate deriving `⊢ CapRingSafetyInvariant(post_mem_root)`
    //    via `BusImportHyp` over the EXACT 48-byte `DRGLINK/BUS/v1` `bus_commit48`:
    let hoare_env = build_pancake_hoare_zolean_env(pre_mem_root, post_mem_root, payload)?;
    let zolean_wit = build_linked_safety_zolean_witness(&hoare_env, bus_salt);
    let zolean_seed = os_fresh_seed(SEED_DOMAIN_ZOLEAN, caller_entropy)?;
    let zolean_cert = ZoleanCert::prove_zklean_zk(&hoare_env.env, &zolean_wit, profile, zolean_seed)?;

    let cert = PancakeWeldCert {
        profile,
        book_digest: *prog.book_digest(),
        sem_statement: sem_exec.statement,
        sem_proof,
        umem_chain,
        pre_umem_root,
        post_umem_root,
        bus_schema: ZOLEAN_PROP_BUS_SCHEMA,
        bus_commit48,
        zolean_cert,
    };
    Ok((cert, trace, hoare_env))
}

/// Verify an end-to-end [`PancakeWeldCert`] strictly enforcing `profile` (`Standard128` or
/// `Everyday80`), `UmemTwistCo` boundary consistency, `settled_root` binding, `sem_vm` ZK
/// soundness, and the 48-byte `DRGLINK/BUS/v1` `.zolean` Hoare safety link!
pub fn verify_pancake_cap_ring_weld(
    cert: &PancakeWeldCert,
    expected_env_root: &BinDigest,
    expected_safety_goal_hash: &BinDigest,
    profile: BinZkProfile,
) -> Result<(), PancakeWeldError> {
    let prog = pinned_pancake_cap_ring_program()?;
    if cert.book_digest != *prog.book_digest() {
        return Err(PancakeWeldError::BookDigestMismatch);
    }
    if cert.bus_schema != ZOLEAN_PROP_BUS_SCHEMA {
        return Err(PancakeWeldError::SchemaMismatch);
    }
    if cert.sem_statement.entry_region != 0 || cert.sem_statement.outcome != SemOutcome::Ok {
        return Err(PancakeWeldError::KernelTrapped(cert.sem_statement.outcome));
    }

    // 1. Verify hiding `UmemTwistCo` boundary continuation (`pre_umem_root -> post_umem_root`):
    let (tp, layout) = cap_ring_twist_layout()?;
    verify_umem_chain(&layout, "ram", &tp, &cert.umem_chain, profile, dsig_binfield::Destination::Offchain)?;
    if cert.umem_chain.roots.len() != 2
        || cert.umem_chain.roots[0] != cert.pre_umem_root
        || cert.umem_chain.roots[1] != cert.post_umem_root
    {
        return Err(PancakeWeldError::BusPortLinkMismatch(
            "UmemTwistCo boundary roots do not match certificate pre/post roots",
        ));
    }

    // 2. Verify `sem_vm` `settled_root` pins `(pre_mem_root, post_mem_root, schema, bus_commit48)`:
    let pre_mem_root = compress_umem_root(cert.pre_umem_root);
    let post_mem_root = compress_umem_root(cert.post_umem_root);
    let expected_settled =
        pancake_settled_root(pre_mem_root, post_mem_root, cert.bus_schema, &cert.bus_commit48);
    if cert.sem_statement.settled_root != expected_settled {
        return Err(PancakeWeldError::SettledRootMismatch);
    }

    // 3. Verify Lean-emitted `pancake_cap_ring.sembook` hiding `UniformPlan` proof:
    prog.verify(&cert.sem_statement, &cert.sem_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;

    // 4. Verify `.zolean` safety certificate and EXACT 48-byte `DRGLINK/BUS/v1` bus-port match:
    if cert.zolean_cert.domain != ZoleanDomain::ZkLean
        || !matches!(cert.zolean_cert.entry_mode, ZoleanEntryMode::Theorem)
    {
        return Err(PancakeWeldError::ZoleanStatementMismatch(
            "linked certificate must be a ZkLean Theorem certificate",
        ));
    }
    if cert.zolean_cert.env_root != *expected_env_root {
        return Err(PancakeWeldError::ZoleanStatementMismatch(
            "linked .zolean environment root mismatch",
        ));
    }
    if cert.zolean_cert.goal_expr_hash != *expected_safety_goal_hash {
        return Err(PancakeWeldError::ZoleanStatementMismatch(
            "linked .zolean safety goal hash mismatch",
        ));
    }
    if cert.zolean_cert.bus_port_commits.len() != 1 {
        return Err(PancakeWeldError::BusPortLinkMismatch(
            "linked .zolean certificate must carry exactly 1 ImportHyp bus port",
        ));
    }
    let expected_port = ZoleanBusPort {
        direction: BusPortDir::ImportHyp,
        schema: cert.bus_schema,
        commit: cert.bus_commit48,
    };
    if cert.zolean_cert.bus_port_commits[0] != expected_port {
        return Err(PancakeWeldError::BusPortLinkMismatch(
            "48-byte DRGLINK/BUS/v1 commitment mismatch between Pancake sem_vm and .zolean",
        ));
    }
    let target = dsig_slab::zk::uniform_target(profile);
    cert.zolean_cert.verify_with_open_imports(profile, target)?;
    Ok(())
}

/// Apply the verified `UmemTwistCo` page transition `(pre_umem_root -> post_umem_root)` at
/// `active_prefix` inside a spatial [`PrefixRadixUmem`] tree while verifying blind-frame root
/// invariance over a disjoint sibling subtree `frame_prefix` (`PanZk.Bushel.PrefixUmem.blindFrame_root_invariant`).
#[cfg(feature = "full")]
pub fn apply_pancake_weld_to_prefix_umem(
    pre_tree: &PrefixRadixUmem,
    active_prefix: &BitPrefix,
    frame_prefix: &BitPrefix,
    cert: &PancakeWeldCert,
) -> Result<(PrefixRadixUmem, [u8; 50], [u8; 50]), PancakeWeldError> {
    if !active_prefix.is_disjoint_from(frame_prefix) {
        return Err(PancakeWeldError::PrefixUmem(PrefixUmemError::PrefixesNotDisjoint));
    }
    let expected_pre_slot =
        UmemRegionSlot::from_twist_root(CAP_RING_LOG_K as u8, cert.pre_umem_root);
    let post_slot = UmemRegionSlot::from_twist_root(CAP_RING_LOG_K as u8, cert.post_umem_root);

    match pre_tree.get_at(active_prefix) {
        Some(PrefixRadixUmem::Leaf(slot)) if *slot == expected_pre_slot => {}
        _ => return Err(PancakeWeldError::PrefixUmem(PrefixUmemError::PageCommitMismatch)),
    }

    let pre_blind = pre_tree.blind_at(frame_prefix)?;
    if pre_blind.root() != pre_tree.root() {
        return Err(PancakeWeldError::PrefixUmem(PrefixUmemError::RootMismatch(
            "pre-state blind frame root diverged",
        )));
    }
    let post_tree = pre_tree.set_at(active_prefix, PrefixRadixUmem::Leaf(post_slot.clone()))?;
    let post_blind = pre_blind.set_at(active_prefix, PrefixRadixUmem::Leaf(post_slot))?;
    let post_root = post_tree.root();
    if post_blind.root() != post_root {
        return Err(PancakeWeldError::PrefixUmem(PrefixUmemError::RootMismatch(
            "post-state blind frame root diverged",
        )));
    }
    Ok((post_tree, pre_tree.root(), post_root))
}

// =================================================================================================
// 4. Unit & End-to-End Standard128 Hiding ZK Tests + Negative Falsifiers
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_ring_state() -> CapRingState {
        CapRingState::new(1, 2, 5, [0x11, 0x22, 0, 0, 0, 0, 0, 0], 0xFF)
    }

    /// The linking witness alone: the import types the variable of its own port.
    #[test]
    fn linked_safety_witness_runs_with_the_ports_own_variable() {
        let env = build_pancake_hoare_zolean_env([1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12]).unwrap();
        let mut wit = build_linked_safety_zolean_witness(&env, [9; 4]);
        let (_, goal) = wit.execute(&env.env).unwrap();
        assert_eq!(goal, env.safety_goal_hash);
        let variable = wit.facts[2].a_expr as usize;
        wit.exprs[variable] = ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE) + 1);
        assert!(matches!(wit.execute(&env.env), Err(ZoleanError::ExecutionTrapped(_))));
    }

    #[test]
    fn pancake_cap_ring_standard128_uniform_zk_and_zolean_bus_weld_end_to_end() {
        let init_state = sample_ring_state();
        assert!(init_state.is_safe());

        // 1. Prove full stateful Pancake capability ring-buffer push in hiding UniformPlan Standard128
        //    linked across salted 48-byte DRGLINK/BUS/v1 directly into `.zolean`!
        let t0 = std::time::Instant::now();
        let (cert, trace, hoare_env) = prove_pancake_cap_ring_weld(
            &init_state,
            0xCAFE,
            0x0F,
            16,
            BinZkProfile::Standard128,
            [0x42; 32],
        )
        .expect("Standard128 Pancake <-> sem_vm <-> UmemTwistCo <-> .zolean weld must prove");
        let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

        assert!(trace.accepted);
        assert_eq!(trace.out_var0, (1u64 << 32) | 3);
        let post_state = CapRingState::from_vec(&trace.final_mem).unwrap();
        assert!(post_state.is_safe());
        assert_eq!(post_state.count(), 3);
        assert_eq!(post_state.epoch(), 6);
        assert_eq!(post_state.cells[7], 0xCAFE);
        assert_eq!(post_state.checksum(), 0x11 ^ 0x22 ^ 0xCAFE);

        let tv = std::time::Instant::now();
        verify_pancake_cap_ring_weld(
            &cert,
            &hoare_env.env.env_root,
            &hoare_env.safety_goal_hash,
            BinZkProfile::Standard128,
        )
        .expect("Standard128 welded proof must verify end-to-end");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "pancake_cap_ring Standard128 Uniform+Twist+Zolean weld: prove={prove_ms:.1}ms verify={verify_ms:.1}ms sem_proof={}B",
            cert.sem_proof_bytes()
        );

        // 2. PrefixRadixUmem blind-frame root invariance across disjoint sibling prefix:
        #[cfg(feature = "full")]
        {
            let active_pfx = BitPrefix::from_bits(vec![false]);
            let sibling_pfx = BitPrefix::from_bits(vec![true]);
            let pre_tree = PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(
                    CAP_RING_LOG_K as u8,
                    cert.pre_umem_root,
                )),
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin {
                    carrier_digest: [0xAB; 50],
                }),
            );
            let (post_tree, pre_root, post_root) =
                apply_pancake_weld_to_prefix_umem(&pre_tree, &active_pfx, &sibling_pfx, &cert)
                    .expect("PrefixRadixUmem blind-frame update must preserve sibling root");
            assert_ne!(pre_root, post_root);
            assert_eq!(post_tree.get_at(&sibling_pfx), pre_tree.get_at(&sibling_pfx));
        }

        // 3. Negative Tooth A: Tampered 48-byte `DRGLINK/BUS/v1` commitment is rejected!
        let mut bad_bus = cert.clone();
        bad_bus.bus_commit48[0] ^= 0x01;
        assert!(matches!(
            verify_pancake_cap_ring_weld(
                &bad_bus,
                &hoare_env.env.env_root,
                &hoare_env.safety_goal_hash,
                BinZkProfile::Standard128,
            ),
            Err(PancakeWeldError::SettledRootMismatch)
        ));

        // 4. Negative Tooth B: Tampered `post_umem_root` is rejected!
        let mut bad_root = cert.clone();
        bad_root.post_umem_root = UmemRoot::D48([0x99; 48]);
        assert!(matches!(
            verify_pancake_cap_ring_weld(
                &bad_root,
                &hoare_env.env.env_root,
                &hoare_env.safety_goal_hash,
                BinZkProfile::Standard128,
            ),
            Err(PancakeWeldError::BusPortLinkMismatch(_))
        ));

        // 5. Negative Tooth C: Mismatched `.zolean` safety goal or environment root is rejected!
        let mut wrong_goal = hoare_env.safety_goal_hash;
        wrong_goal[0] ^= 0xFF;
        assert!(matches!(
            verify_pancake_cap_ring_weld(
                &cert,
                &hoare_env.env.env_root,
                &wrong_goal,
                BinZkProfile::Standard128,
            ),
            Err(PancakeWeldError::ZoleanStatementMismatch(_))
        ));

        // 6. Negative Tooth D: Profile mismatch (`Everyday80` verifier on `Standard128` proof) is rejected!
        assert!(
            verify_pancake_cap_ring_weld(
                &cert,
                &hoare_env.env.env_root,
                &hoare_env.safety_goal_hash,
                BinZkProfile::Everyday80,
            )
            .is_err()
        );
    }

    #[test]
    fn pancake_cap_ring_negative_teeth_forged_ram_clock_trap_and_refused_mutation() {
        let init_state = sample_ring_state();

        // Tooth 1: Unauthorized caller (perm = 0) or full ring (count = 8) leaves RAM untouched
        //          and sets out_var0 = 0, matching `tooth_pancake_weld_full_ring_refuses_mutation`.
        let mut unauth = init_state.clone();
        unauth.cells[12] = 0;
        let unauth_trace = trace_cap_ring_push(&unauth, 0xCAFE, 0x0F, 16).unwrap();
        assert!(!unauth_trace.accepted);
        assert_eq!(unauth_trace.out_var0, 0);
        assert_eq!(unauth_trace.final_mem, unauth.cells);

        let mut full = init_state.clone();
        full.cells[1] = 8;
        let full_trace = trace_cap_ring_push(&full, 0xCAFE, 0x0F, 16).unwrap();
        assert!(!full_trace.accepted);
        assert_eq!(full_trace.out_var0, 0);
        assert_eq!(full_trace.final_mem, full.cells);

        // Verify the Lean-emitted `sem_vm` book accepts the refusal trace with exact settled_root!
        let salt = [0x11, 0x22, 0x33, 0x44];
        let pre_r = [1, 2, 3, 4];
        let post_r = [1, 2, 3, 4];
        let payload = pancake_stmt_payload(
            PROG_TAG_CAP_RING_V1,
            0xCAFE,
            0x0F,
            full_trace.out_var0,
            full_trace.final_clock,
            pre_r,
            post_r,
            &full_trace.events,
        );
        let eh = crep_spec_expr_hash(CREP_SPEC_CONST_ID_CAP_RING, pre_r, post_r, payload);
        let c48 = ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: eh,
            salt,
        }
        .commit48();
        let expected_settled = pancake_settled_root(pre_r, post_r, ZOLEAN_PROP_BUS_SCHEMA, &c48);
        let arena = pack_pancake_initial_arena(salt, pre_r, post_r, 16, &full_trace.resps);
        let exec = execute_raw_pancake_cap_ring(0xCAFE, 0x0F, arena).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.settled_root, expected_settled);

        // Tooth 2: Forged RAM load response (claiming perm = 0xFF when cell 12 holds 0) is rejected
        //          by `check_ram_events`, matching `tooth_pancake_weld_forged_ram_load_rejected`!
        let honest_trace = trace_cap_ring_push(&init_state, 0xCAFE, 0x0F, 16).unwrap();
        assert_eq!(
            check_ram_events(&unauth.cells, &honest_trace.events),
            Err(PancakeWeldError::ForgedRamResponse {
                event_idx: 3,
                expected: 0,
                got: 0xFF,
            })
        );

        // Tooth 3: Insufficient Pancake clock (`clock = 2` for an 8-iteration checksum loop) traps
        //          directly inside the Lean-emitted `pancake_cap_ring.sembook` (`SemOutcome::Trap`),
        //          matching `tooth_pancake_weld_insufficient_clock_traps`!
        let low_clk_arena = pack_pancake_initial_arena(salt, pre_r, post_r, 2, &honest_trace.resps);
        let trapped = execute_raw_pancake_cap_ring(0xCAFE, 0x0F, low_clk_arena).unwrap();
        assert_eq!(trapped.statement.outcome, SemOutcome::Trap);

        // The book checks the state it starts from itself: a stored checksum that is not the slots'
        // traps, matching `tooth_pancake_weld_unsafe_prestate_traps`.
        let mut bad_resps = honest_trace.resps;
        bad_resps[4] ^= 1;
        let unsafe_arena = pack_pancake_initial_arena(salt, pre_r, post_r, 16, &bad_resps);
        let trapped = execute_raw_pancake_cap_ring(0xCAFE, 0x0F, unsafe_arena).unwrap();
        assert_eq!(trapped.statement.outcome, SemOutcome::Trap);

        // Tooth 4 (REVIEW_05 #4): Unsafe initial states (`head >= 8`, `count > 8`, or bad checksum)
        // must be rejected before tracing or proving `CapRingSafetyInvariant`!
        let bad_head = CapRingState::new(8, 0, 0, [0; 8], 0xFF);
        assert!(!bad_head.is_safe());
        assert_eq!(
            trace_cap_ring_push(&bad_head, 0xCAFE, 0x0F, 16),
            Err(PancakeWeldError::UnsafeInitialState)
        );
        assert!(matches!(
            prove_pancake_cap_ring_weld(&bad_head, 0xCAFE, 0x0F, 16, BinZkProfile::Everyday80, [0x11; 32]),
            Err(PancakeWeldError::UnsafeInitialState)
        ));
        let bad_count = CapRingState::new(0, 9, 0, [0; 8], 0xFF);
        assert_eq!(
            trace_cap_ring_push(&bad_count, 0xCAFE, 0x0F, 16),
            Err(PancakeWeldError::UnsafeInitialState)
        );
        let mut bad_csum = init_state.clone();
        bad_csum.cells[3] ^= 1;
        assert_eq!(
            trace_cap_ring_push(&bad_csum, 0xCAFE, 0x0F, 16),
            Err(PancakeWeldError::UnsafeInitialState)
        );
    }
}
