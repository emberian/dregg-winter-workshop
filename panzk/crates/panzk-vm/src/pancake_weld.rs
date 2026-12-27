//! A Pancake program run on a committed page: one hiding `sem_vm` proof whose region holds the page in
//! a Twist port, linked over a salted 48-byte `DRGLINK/BUS/v1` commitment to a hiding `.zolean` proof
//! of a consequence of that run.
//!
//! What the `sem_vm` half proves is that the program ran. The `.zolean` half is a demonstration of the link: its
//! environment *assumes*, as an axiom written for the roots of the one call, that such a run leaves a safe page
//! ([`build_pancake_hoare_zolean_env`]). The theorem about runs is Lean's `capRingPushStep_preserves_safety`, which no
//! certificate here cites.
//!
//! Lean: `panzk/lean/PanZk/Zkvm/PancakeSemVmWeld.lean`. The book ([`PANCAKE_CAP_RING_SEMBOOK`]) is
//! emitted from it, and `pancake_semvm_bus_weld_sound` says what an accepted certificate means. The
//! region writes the page into its port, runs the program's RAM events against the port and reads
//! the page back; the two page roots are digests it computes of those cells. A load whose word is not the
//! port's traps, and the port's run ([`dsig_slab::twist::TwistLaneCo`]) is in the same proof, on the same table.

use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_twist::UmemRoot;

use crate::sem_vm::{
    HashSpongeKind, SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement,
    SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};
use crate::zolean::{
    BusPortDir, DOM_EXPR_NODE, EMPTY_CTX_SENTINEL, HolographicEnv, IMPORT_FVAR_BASE, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort,
    ZoleanBusWitness, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry,
    ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness,
    zolean_pred_app_hash,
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
    include_bytes!("../../panzk-zkvm/artifacts/sem_vm/pancake_cap_ring.sembook");

/// Domain separator `"PNKSTMT1"` (`PanZk.Zkvm.PancakeSemVmWeld.domPancakeStmt`).
pub const DOM_PANCAKE_STMT: u64 = 0x504E_4B53_544D_5431;
/// Domain separator `"PNKPAGE1"` (`PanZk.Zkvm.PancakeSemVmWeld.domPancakePage`).
pub const DOM_PANCAKE_PAGE: u64 = 0x504E_4B50_4147_4531;
/// Canonical domain separator `"PNKBUSv1"` matching `PanZk.Zkvm.PancakeSemVmWeld.domPancakeWeldBus`.
pub const DOM_PANCAKE_WELD_BUS: u64 = 0x504E_4B42_5553_7631;
/// Program tag `"PNKRING1"` matching `PanZk.Zkvm.PancakeSemVmWeld.progTagCapRingV1`.
pub const PROG_TAG_CAP_RING_V1: u64 = 0x504E_4B52_494E_4731;
/// `.zolean` predicate constant ID for `CrepSpec : Nat^12 -> Prop`, applied to the memory root before,
/// the memory root after and the statement payload; the book carries it
/// (`PanZk.Zkvm.PancakeSemVmWeld.crepSpecConstIdCapRing`).
pub const CREP_SPEC_CONST_ID_CAP_RING: u64 = 6;
/// `.zolean` predicate constant ID for `CapRingSafetyInvariant : Nat -> Nat -> Nat -> Nat -> Prop`.
pub const SAFETY_INVARIANT_CONST_ID: u64 = 7002;
/// `.zolean` constant ID `capRingPush_hoare_safety` of the assumed implication from `CrepSpec` to the invariant.
pub const HOARE_SAFETY_AXIOM_CONST_ID: u64 = 7003;

/// `log2(16)` = `4` address bits for the 16-cell bounded capability ring-buffer RAM page.
pub const CAP_RING_LOG_K: usize = 4;
/// Number of 64-bit cells in the bounded capability ring-buffer RAM page (`2^4 = 16`).
pub const CAP_RING_CELLS: usize = 1 << CAP_RING_LOG_K;
/// Number of static `RamEvent` sites of `capRingPushProg` (Lean `capRingPushProg_ramEvents`).
pub const CAP_RING_STATIC_EVENTS: usize = 25;
/// Arena words the loads' words take: one per event, two to a cell.
const CAP_RING_RESP_WORDS: usize = CAP_RING_STATIC_EVENTS.next_multiple_of(2);

const SEED_DOMAIN_SALT: &[u8] = b"panzk-zkvm/pancake_weld/bus_salt/v1";
const SEED_DOMAIN_PAGE: &[u8] = b"panzk-zkvm/pancake_weld/page_salt/v1";
const SEED_DOMAIN_SEMVM: &[u8] = b"panzk-zkvm/pancake_weld/sem_vm/v1";
const SEED_DOMAIN_ZOLEAN: &[u8] = b"panzk-zkvm/pancake_weld/zolean/v1";

static PINNED_CAP_RING_PROGRAM: OnceLock<SemVmProgram> = OnceLock::new();

/// Errors produced when executing, proving, or verifying a Pancake ↔ `sem_vm` ↔ `.zolean` weld.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PancakeWeldError {
    EntropyUnavailable(String),
    SemVm(SemVmError),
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

/// The salted digest of a page (`PanZk.Zkvm.PancakeSemVmWeld.pageRoot`): a header block with the salt and
/// the page's length, then its words four to a block.
pub fn page_root(salt: [u64; 4], page: &[u64; CAP_RING_CELLS]) -> [u64; 4] {
    let head = ts12([DOM_PANCAKE_PAGE, CAP_RING_CELLS as u64, 0, 0, salt[0], salt[1], salt[2], salt[3]]);
    page.chunks_exact(4).fold(head, |a, w| ts12([a[0], a[1], a[2], a[3], w[0], w[1], w[2], w[3]]))
}

/// A page root as the root of a memory page in a `PrefixRadixUmem`.
pub fn page_umem_root(root: [u64; 4]) -> UmemRoot {
    let mut bytes = [0u8; 32];
    bytes.chunks_exact_mut(8).zip(root).for_each(|(b, w)| b.copy_from_slice(&w.to_le_bytes()));
    UmemRoot::D32(bytes)
}

/// Mirror of `PanZk.Compile.TwistRam.RamEvent`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RamEvent {
    pub live: bool,
    pub is_write: bool,
    pub addr: u64,
    pub val: u64,
}

/// `PanZk.Zkvm.PancakeSemVmWeld.pancakeStmtPayload`.
#[allow(clippy::too_many_arguments)]
pub fn pancake_stmt_payload(
    prog_tag: u64,
    arg0: u64,
    arg1: u64,
    out_var0: u64,
    init_clock: u64,
    final_clock: u64,
    pre_page_root: [u64; 4],
    post_page_root: [u64; 4],
) -> [u64; 4] {
    let io = ts12([DOM_PANCAKE_STMT, prog_tag, arg0, arg1, out_var0, init_clock, final_clock, 0]);
    hash_pair(hash_pair(pre_page_root, post_page_root), io)
}

fn hash_pair(a: [u64; 4], b: [u64; 4]) -> [u64; 4] {
    ts12([a[0], a[1], a[2], a[3], b[0], b[1], b[2], b[3]])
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
    zolean_pred_app_hash(const_id, &crep_spec_args(pre_mem_root, post_mem_root, payload))
}

/// Mirror of `PanZk.Zkvm.PancakeSemVmWeld.pancakeSettledRoot`.
pub fn pancake_settled_root(
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    schema: u64,
    commit48: &BinDigest,
) -> [u64; 4] {
    let cw = digest48_to_words(commit48);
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
    hash_pair(hash_pair(pre_mem_root, post_mem_root), bus_d)
}

// =================================================================================================
// 1. Bounded Capability Ring-Buffer State, Honest Event Tracer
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

/// The page a ring lives in, and the salt of its root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CapRingPage {
    pub state: CapRingState,
    pub salt: [u64; 4],
}

impl CapRingPage {
    /// A page with a fresh salt. Its holder keeps the salt: the next call opens the root with it.
    pub fn fresh(state: CapRingState, caller_entropy: [u8; 32]) -> Result<Self, PancakeWeldError> {
        Ok(Self { state, salt: fresh_salt(SEED_DOMAIN_PAGE, caller_entropy)? })
    }

    pub fn root(&self) -> [u64; 4] {
        page_root(self.salt, &self.state.cells)
    }
}

/// Complete execution trace of `capRingPushProg`: its `RamEvent`s in the program's order, the words its
/// loads take, and the page after.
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
/// `RamEvent` stream and per-site load responses of Lean's `texec`.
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
    })
}

/// The address `capRingPushProg` computes for slot `i` (`32 + (i << 3)`, wrapping as its words do).
fn slot_addr(i: u64) -> u64 {
    32u64.wrapping_add(i << 3)
}

/// The arena the book reads: the bus commitment's salt and the salts of the two roots (cells `0`, `2`,
/// `4`), the clock (cell `6`), the page, and the word each event's load takes, two words to a cell.
pub fn pack_pancake_initial_arena(
    bus_salt: [u64; 4],
    pre_salt: [u64; 4],
    post_salt: [u64; 4],
    init_clock: u64,
    page: &[u64; CAP_RING_CELLS],
    resps: &[u64; CAP_RING_STATIC_EVENTS],
) -> Vec<u64> {
    const WORDS: usize = 14 + CAP_RING_CELLS + CAP_RING_RESP_WORDS;
    const { assert!(WORDS.is_multiple_of(4), "digests are two cells at an even cell") };
    let mut arena = Vec::with_capacity(WORDS);
    for salt in [bus_salt, pre_salt, post_salt] {
        arena.extend(salt);
    }
    arena.extend([init_clock, 0]);
    arena.extend(page);
    arena.extend(resps);
    arena.resize(WORDS, 0);
    arena
}

// =================================================================================================
// 2. `.zolean` Hoare Safety Environment & Linked Witness Builder
// =================================================================================================

/// `.zolean` environment of one axiom,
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

/// Build the `.zolean` `HolographicEnv` that assumes the Hoare safety implication
/// `capRingPush_hoare_safety : CrepSpec(pre_mem_root, post_mem_root, payload) -> CapRingSafetyInvariant(post_mem_root)`.
/// The program checks the state it starts from, so its specification needs no premise about it.
///
/// Neither predicate has a definition in the environment, and whoever builds one may name any roots. A receiver that
/// takes the root of this environment from the prover learns that the page is safe only if it believes the axiom.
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
        const_id: HOARE_SAFETY_AXIOM_CONST_ID,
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
    let safety_expr_hash = zolean_pred_app_hash(SAFETY_INVARIANT_CONST_ID, &post_mem_root);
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
        const_id: HOARE_SAFETY_AXIOM_CONST_ID,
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

/// A push on a committed page: the hiding `sem_vm` proof of the book, with its page in a Twist port of
/// the same table, and the hiding `.zolean` proof, from the axiom of [`PancakeHoareZoleanEnv`], that the page after is safe.
#[derive(Clone, Debug)]
pub struct PancakeWeldCert {
    pub profile: BinZkProfile,
    pub book_digest: BinDigest,
    pub sem_statement: SemVmStatement,
    pub sem_proof: SemVmZkProof,
    /// The root of the page before the call ([`page_root`]).
    pub pre_page_root: [u64; 4],
    /// The root of the page after the call.
    pub post_page_root: [u64; 4],
    pub bus_schema: u64,
    pub bus_commit48: BinDigest,
    pub zolean_cert: ZoleanCert,
}

impl PancakeWeldCert {
    pub fn sem_proof_bytes(&self) -> usize {
        self.sem_proof.byte_len()
    }
}

/// A proved push: the certificate, what ran, the page it leaves (whose salt the holder keeps), and the
/// environment and goal of its safety statement.
#[derive(Clone, Debug)]
pub struct CapRingPush {
    pub cert: PancakeWeldCert,
    pub trace: CapRingTrace,
    pub next: CapRingPage,
    pub hoare_env: PancakeHoareZoleanEnv,
}

/// 256 bits of fresh salt.
fn fresh_salt(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u64; 4], PancakeWeldError> {
    let mut rng = XofRng::from_seed(os_fresh_seed(domain, caller_entropy)?);
    Ok(core::array::from_fn(|_| rng.next_u64()))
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

/// Prove one `capRingPushProg` call on `page`: the hiding proof of the book and the linked hiding
/// `.zolean` proof of `CapRingSafetyInvariant` of the page after. Every salt and blinding tape is drawn
/// from the operating system's generator ([`crate::fresh_zk_seed`]).
pub fn prove_pancake_cap_ring_weld(
    page: &CapRingPage,
    new_cap_word: u64,
    req_mask: u64,
    init_clock: u64,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<CapRingPush, PancakeWeldError> {
    let trace = trace_cap_ring_push(&page.state, new_cap_word, req_mask, init_clock)?;
    let next = CapRingPage::fresh(CapRingState { cells: trace.final_mem }, caller_entropy)?;
    let bus_salt = fresh_salt(SEED_DOMAIN_SALT, caller_entropy)?;
    let (cert, hoare_env) = prove_cap_ring_call(page, &next, bus_salt, &trace, profile, caller_entropy)?;
    Ok(CapRingPush { cert, trace, next, hoare_env })
}

/// The two proofs of a call whose loads take `trace.resps` and that leaves the page `next`.
fn prove_cap_ring_call(
    page: &CapRingPage,
    next: &CapRingPage,
    bus_salt: [u64; 4],
    trace: &CapRingTrace,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(PancakeWeldCert, PancakeHoareZoleanEnv), PancakeWeldError> {
    let (pre_page_root, post_page_root) = (page.root(), next.root());

    // The statement, its commitment on the bus, and the record the book returns.
    let payload = pancake_stmt_payload(
        PROG_TAG_CAP_RING_V1,
        trace.new_cap_word,
        trace.req_mask,
        trace.out_var0,
        trace.init_clock,
        trace.final_clock,
        pre_page_root,
        post_page_root,
    );
    let bus_commit48 = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: crep_spec_expr_hash(CREP_SPEC_CONST_ID_CAP_RING, pre_page_root, post_page_root, payload),
        salt: bus_salt,
    }
    .commit48();
    let expected_settled = pancake_settled_root(pre_page_root, post_page_root, ZOLEAN_PROP_BUS_SCHEMA, &bus_commit48);

    // The book's run and its hiding proof, the page's port with it.
    let arena = pack_pancake_initial_arena(bus_salt, page.salt, next.salt, trace.init_clock, &page.state.cells, &trace.resps);
    let prog = pinned_pancake_cap_ring_program()?;
    let sem_exec = execute_raw_pancake_cap_ring(trace.new_cap_word, trace.req_mask, arena)?;
    if sem_exec.statement.outcome != SemOutcome::Ok {
        return Err(PancakeWeldError::KernelTrapped(sem_exec.statement.outcome));
    }
    if sem_exec.statement.settled_root != expected_settled {
        return Err(PancakeWeldError::SettledRootMismatch);
    }
    let sem_seed = os_fresh_seed(SEED_DOMAIN_SEMVM, caller_entropy)?;
    let sem_proof = prog.prove(&sem_exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), sem_seed))?;

    // The safety statement, importing `CrepSpec` over the same commitment.
    let hoare_env = build_pancake_hoare_zolean_env(pre_page_root, post_page_root, payload)?;
    let zolean_wit = build_linked_safety_zolean_witness(&hoare_env, bus_salt);
    let zolean_seed = os_fresh_seed(SEED_DOMAIN_ZOLEAN, caller_entropy)?;
    let zolean_cert = ZoleanCert::prove_zklean_zk(&hoare_env.env, &zolean_wit, profile, zolean_seed)?;

    let cert = PancakeWeldCert {
        profile,
        book_digest: *prog.book_digest(),
        sem_statement: sem_exec.statement,
        sem_proof,
        pre_page_root,
        post_page_root,
        bus_schema: ZOLEAN_PROP_BUS_SCHEMA,
        bus_commit48,
        zolean_cert,
    };
    Ok((cert, hoare_env))
}

/// Verify a [`PancakeWeldCert`] at `profile`: the record the book returned commits to the two page roots
/// and the bus commitment, the book's hiding proof holds (its page's port included), and the `.zolean`
/// certificate proves the expected goal in the expected environment from that commitment.
/// `PanZk.Zkvm.PancakeSemVmWeld.pancake_semvm_bus_weld_sound` is what acceptance gives.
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

    // The record binds the page roots, the schema and the bus commitment.
    let expected_settled =
        pancake_settled_root(cert.pre_page_root, cert.post_page_root, cert.bus_schema, &cert.bus_commit48);
    if cert.sem_statement.settled_root != expected_settled {
        return Err(PancakeWeldError::SettledRootMismatch);
    }

    // The book's proof: its rows, its links and its page's port, on one table.
    prog.verify(&cert.sem_statement, &cert.sem_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;

    // The `.zolean` safety certificate, and the 48-byte `DRGLINK/BUS/v1` bus-port match:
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

/// Apply a verified page transition `(pre_page_root -> post_page_root)` at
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
        UmemRegionSlot::from_twist_root(CAP_RING_LOG_K as u8, page_umem_root(cert.pre_page_root));
    let post_slot = UmemRegionSlot::from_twist_root(CAP_RING_LOG_K as u8, page_umem_root(cert.post_page_root));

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

    fn page(state: CapRingState, salt: u64) -> CapRingPage {
        CapRingPage { state, salt: [salt, 2, 3, 4] }
    }

    fn check(push: &CapRingPush, cert: &PancakeWeldCert, profile: BinZkProfile) -> Result<(), PancakeWeldError> {
        verify_pancake_cap_ring_weld(cert, &push.hoare_env.env.env_root, &push.hoare_env.safety_goal_hash, profile)
    }

    /// The region has the port the Lean names: sixteen words, 64 accesses.
    #[test]
    fn the_book_holds_its_page_in_one_port() {
        let prog = pinned_pancake_cap_ring_program().unwrap();
        let [region] = prog.regions() else { panic!("one region") };
        let [port] = &region.twist_ports[..] else { panic!("one port") };
        assert_eq!((port.log_k(), port.slot_vars), (CAP_RING_LOG_K, 6));
    }

    #[test]
    fn a_push_proves_and_verifies_and_its_page_carries_the_next_push() {
        const PROFILE: BinZkProfile = BinZkProfile::Standard128;
        let start = CapRingPage::fresh(sample_ring_state(), [0x41; 32]).unwrap();
        let t0 = std::time::Instant::now();
        let push = prove_pancake_cap_ring_weld(&start, 0xCAFE, 0x0F, 16, PROFILE, [0x42; 32]).expect("the push proves");
        let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let (cert, after) = (&push.cert, &push.next.state);

        assert!(push.trace.accepted && after.is_safe());
        assert_eq!(push.trace.out_var0, (1u64 << 32) | 3);
        assert_eq!((after.count(), after.epoch(), after.cells[7]), (3, 6, 0xCAFE));
        assert_eq!(after.checksum(), 0x11 ^ 0x22 ^ 0xCAFE);
        assert_eq!((cert.pre_page_root, cert.post_page_root), (start.root(), push.next.root()));
        assert_eq!(cert.sem_proof.twists.len(), 1, "the page's port is proved in the book's own table");

        let tv = std::time::Instant::now();
        check(&push, cert, PROFILE).expect("the push verifies");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
        eprintln!(
            "pancake_cap_ring {PROFILE:?}: prove={prove_ms:.1}ms verify={verify_ms:.1}ms sem_proof={}B zolean={}B",
            cert.sem_proof_bytes(),
            cert.zolean_cert.to_bytes().len()
        );

        // The page the push left is the one the next push opens.
        let second = prove_pancake_cap_ring_weld(&push.next, 0xBEEF, 0x0F, 16, BinZkProfile::Everyday80, [0x43; 32]).unwrap();
        assert_eq!(second.cert.pre_page_root, cert.post_page_root);
        check(&second, &second.cert, BinZkProfile::Everyday80).unwrap();

        // The page inside a `PrefixRadixUmem`: the update leaves the other subtree as it was.
        #[cfg(feature = "full")]
        {
            let active_pfx = BitPrefix::from_bits(vec![false]);
            let sibling_pfx = BitPrefix::from_bits(vec![true]);
            let pre_tree = PrefixRadixUmem::branch(
                PrefixRadixUmem::Leaf(UmemRegionSlot::from_twist_root(CAP_RING_LOG_K as u8, page_umem_root(cert.pre_page_root))),
                PrefixRadixUmem::Leaf(UmemRegionSlot::ConfluentJoin { carrier_digest: [0xAB; 50] }),
            );
            let (post_tree, pre_root, post_root) =
                apply_pancake_weld_to_prefix_umem(&pre_tree, &active_pfx, &sibling_pfx, cert).unwrap();
            assert_ne!(pre_root, post_root);
            assert_eq!(post_tree.get_at(&sibling_pfx), pre_tree.get_at(&sibling_pfx));
        }

        // Every public value is bound.
        let refused = |change: &dyn Fn(&mut PancakeWeldCert)| {
            let mut bad = cert.clone();
            change(&mut bad);
            check(&push, &bad, PROFILE).unwrap_err()
        };
        assert_eq!(refused(&|c| c.bus_commit48[0] ^= 1), PancakeWeldError::SettledRootMismatch);
        assert_eq!(refused(&|c| c.pre_page_root[1] ^= 1), PancakeWeldError::SettledRootMismatch);
        assert_eq!(refused(&|c| c.post_page_root[0] ^= 1), PancakeWeldError::SettledRootMismatch);
        assert!(matches!(refused(&|c| c.sem_proof.twists.clear()), PancakeWeldError::SemVm(_)));
        let mut wrong_goal = push.hoare_env.safety_goal_hash;
        wrong_goal[0] ^= 0xFF;
        assert!(matches!(
            verify_pancake_cap_ring_weld(cert, &push.hoare_env.env.env_root, &wrong_goal, PROFILE),
            Err(PancakeWeldError::ZoleanStatementMismatch(_))
        ));
        assert!(check(&push, cert, BinZkProfile::Everyday80).is_err());
    }

    /// **A false load.** The page gives nobody a permission (`permMask = 0`). The prover hands the
    /// program the word `0xFF` for that cell, and the program, which checks authorization against the
    /// word it was handed, pushes the capability. All else is honest: the stores, the checksum, both
    /// roots, the statement and the safety proof.
    ///
    /// The book traps on it, since the port returns `0`. If the port's cells say `0xFF` too, every row and
    /// every link of the table holds, and the port's own run refuses it. Without that run the
    /// receiver accepts the certificate, which is what a memory proof apart from the book's proof let
    /// through.
    #[test]
    fn a_push_authorized_by_a_false_load_is_refused() {
        use crate::sem_vm::{SKIP_CHECK, TWIST_LIE, TWIST_REPLAY_OFF};
        const PROFILE: BinZkProfile = BinZkProfile::Everyday80;
        const PERM_LOAD: usize = 3;
        let mut unauthorized = sample_ring_state();
        unauthorized.cells[12] = 0;
        let start = page(unauthorized.clone(), 7);
        assert!(!trace_cap_ring_push(&unauthorized, 0xCAFE, 0x0F, 16).unwrap().accepted);

        // The program's run on the false word, and the page it leaves: an access writes back the word it
        // read, so the false word stays in the page.
        let forged = trace_cap_ring_push(&sample_ring_state(), 0xCAFE, 0x0F, 16).unwrap();
        assert!(forged.accepted);
        assert_eq!((forged.events[PERM_LOAD].addr, forged.resps[PERM_LOAD]), (96, 0xFF));
        assert_eq!(
            check_ram_events(&unauthorized.cells, &forged.events),
            Err(PancakeWeldError::ForgedRamResponse { event_idx: PERM_LOAD, expected: 0, got: 0xFF })
        );
        let next = page(CapRingState { cells: forged.final_mem }, 8);
        assert_eq!((next.state.count(), next.state.perm_mask()), (3, 0xFF));
        let prove = || prove_cap_ring_call(&start, &next, [9; 4], &forged, PROFILE, [0x51; 32]);

        // The port answers with the page's word.
        assert!(matches!(prove(), Err(PancakeWeldError::KernelTrapped(SemOutcome::Trap))));

        // The port answers with the false word: read `16 + 3` of the lane, after the page's sixteen writes.
        struct Off;
        impl Drop for Off {
            fn drop(&mut self) {
                TWIST_LIE.with(|l| l.set(None));
                TWIST_REPLAY_OFF.with(|c| c.set(false));
                SKIP_CHECK.with(|s| s.set(""));
            }
        }
        let _off = Off;
        let lie = || TWIST_LIE.with(|l| l.set(Some((0, 0, CAP_RING_CELLS + PERM_LOAD, 0xFF))));
        lie();
        let err = format!("{:?}", prove().unwrap_err());
        assert!(err.contains("out of table order"), "the prover's replay: {err}");
        TWIST_REPLAY_OFF.with(|c| c.set(true));
        lie();
        let err = format!("{:?}", prove().unwrap_err());
        assert!(err.contains("twist"), "the prover's own check of the port's run: {err}");

        // A prover that leaves the port's run out: the receiver refuses, and nothing else would.
        SKIP_CHECK.with(|s| s.set("twist"));
        lie();
        let (cert, env) = prove().expect("a certificate of the false push, without the port's run");
        let verify = || verify_pancake_cap_ring_weld(&cert, &env.env.env_root, &env.safety_goal_hash, PROFILE);
        assert_eq!(verify(), Ok(()), "every other check accepts the false push");
        SKIP_CHECK.with(|s| s.set(""));
        assert!(matches!(verify(), Err(PancakeWeldError::SemVm(_))), "the receiver accepted a false load");
    }

    #[test]
    fn refused_pushes_leave_the_page_and_bad_runs_trap() {
        let init_state = sample_ring_state();
        let (salt, pre_salt, post_salt) = ([0x11, 0x22, 0x33, 0x44], [1, 2, 3, 4], [5, 6, 7, 8]);
        let run = |state: &CapRingState, clock: u64, resps: &[u64; CAP_RING_STATIC_EVENTS]| {
            let arena = pack_pancake_initial_arena(salt, pre_salt, post_salt, clock, &state.cells, resps);
            execute_raw_pancake_cap_ring(0xCAFE, 0x0F, arena).unwrap().statement
        };

        // No permission, or a full ring: the page is as it was and `v0 = 0`, and the book returns the
        // record of that statement.
        let mut unauth = init_state.clone();
        unauth.cells[12] = 0;
        let mut full = init_state.clone();
        full.cells[1] = 8;
        for state in [&unauth, &full] {
            let trace = trace_cap_ring_push(state, 0xCAFE, 0x0F, 16).unwrap();
            assert_eq!((trace.accepted, trace.out_var0, trace.final_mem), (false, 0, state.cells));
            let (pre, post) = (page_root(pre_salt, &state.cells), page_root(post_salt, &state.cells));
            let payload = pancake_stmt_payload(PROG_TAG_CAP_RING_V1, 0xCAFE, 0x0F, 0, 16, trace.final_clock, pre, post);
            let commit = ZoleanBusWitness {
                direction: BusPortDir::Export,
                schema: ZOLEAN_PROP_BUS_SCHEMA,
                payload_words: crep_spec_expr_hash(CREP_SPEC_CONST_ID_CAP_RING, pre, post, payload),
                salt,
            }
            .commit48();
            let stmt = run(state, 16, &trace.resps);
            assert_eq!(stmt.outcome, SemOutcome::Ok);
            assert_eq!(stmt.settled_root, pancake_settled_root(pre, post, ZOLEAN_PROP_BUS_SCHEMA, &commit));
        }

        // A clock too short for the checksum loop, and a false word for any load, trap.
        let honest = trace_cap_ring_push(&init_state, 0xCAFE, 0x0F, 16).unwrap();
        assert_eq!(run(&init_state, 16, &honest.resps).outcome, SemOutcome::Ok);
        assert_eq!(run(&init_state, 2, &honest.resps).outcome, SemOutcome::Trap);
        for (i, ev) in honest.events.iter().enumerate().filter(|(_, ev)| !ev.is_write) {
            let mut resps = honest.resps;
            resps[i] ^= 1 << 40;
            assert_eq!(run(&init_state, 16, &resps).outcome, SemOutcome::Trap, "load {i} at {:#x}", ev.addr);
        }

        // Unsafe pages: the tracer refuses them, and so does the book on their own words.
        let bad_head = CapRingState::new(8, 0, 0, [0; 8], 0xFF);
        let bad_count = CapRingState::new(0, 9, 0, [0; 8], 0xFF);
        let mut bad_csum = init_state.clone();
        bad_csum.cells[3] ^= 1;
        for state in [bad_head, bad_count, bad_csum] {
            assert!(!state.is_safe());
            assert_eq!(trace_cap_ring_push(&state, 0xCAFE, 0x0F, 16), Err(PancakeWeldError::UnsafeInitialState));
            assert!(matches!(
                prove_pancake_cap_ring_weld(&page(state.clone(), 1), 0xCAFE, 0x0F, 16, BinZkProfile::Everyday80, [0x11; 32]),
                Err(PancakeWeldError::UnsafeInitialState)
            ));
            let mut resps = honest.resps;
            for (r, ev) in resps.iter_mut().zip(&honest.events).take(13) {
                *r = state.cells[(ev.addr / 8) as usize];
            }
            assert_eq!(run(&state, 16, &resps).outcome, SemOutcome::Trap);
        }
    }
}
