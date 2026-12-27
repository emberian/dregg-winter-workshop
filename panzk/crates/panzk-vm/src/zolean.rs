//! `.zolean`: Holographic 48-byte `EnvRoot`, narrow ragged `ZkLeanSemVm`, universal rule-hiding
//! `ZkHolSemVm`, and multi-ZKP `DRGLINK/BUS/v1` theorem linking & code reflection on `sem_vm`.
//!
//! Single-source circuits and soundness theorems live in `panzk/lean/PanZk/ZkLean/SemVmBook.lean`
//! and `panzk/lean/PanZk/ZkLean/InductiveKernelCheck.lean`:
//! * `zklean_semvm.sembook` (24 narrow regions `R_0..R_23`, compiled by `SemReg.compile`);
//! * `zkhol_semvm.sembook` (12 universal rule-hiding HOL regions `R_0..R_11`, compiled by `SemReg.compile`).

#[cfg(feature = "lean-native")]
pub(crate) mod lean_ffi;
#[cfg(feature = "lean-native")]
mod native;
pub mod hol_to_lean;
pub mod kept;
pub mod search;

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::sync::{Arc, LazyLock, OnceLock};

use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinTarget, BinZkProfile};

use crate::sem_vm::{
    ArenaShape, CondSClkEnvelope, EnvelopeBucket, SemExecution, SemOutcome,
    SemVmBinPcsProof, SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof,
    SemBinPcsPolicy, SemHidingPolicy, SemProveOptions, SemRandomness,
};
#[cfg(test)]
use crate::zkhol::Step as HolStep;
use crate::zkhol::{
    self, Dag as HolDag, MRow as HolMRow, Node as HolNode, Tables as HolTables, View as HolView,
};
use crate::zklean::ZkLeanTables;

/// Embedded Lean-emitted 24-region `ZkLeanSemVm` book (`PanZk.ZkLean.SemVmBook.zkLeanSemBook`).
pub const ZKLEAN_SEMVM_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/zolean/zklean_semvm.sembook");
/// Embedded Lean-emitted 12-region universal `ZkHolSemVm` book (`PanZk.ZkLean.SemVmBook.zkHolSemBook`).
pub const ZKHOL_SEMVM_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/zolean/zkhol_semvm.sembook");
/// Lean-emitted 48-byte `SemVmBookDigest` table for the `.zolean` books.
pub const ZOLEAN_BOOK_DIGESTS_TXT: &str = include_str!("../../panzk-zkvm/artifacts/zolean/zolean_book_digests.txt");

/// Canonical `.zolean` wire magic (`1` word on [`dsig_binfield::wire`]).
pub const ZOLEAN_WIRE_MAGIC: &[u8; 8] = b"ZOLN0001";

/// Default 48-bit `DRGLINK/BUS/v1` schema identifier for 256-bit `ZkLean` proposition `exprHash` links
/// (fits in `hdr >> 16` of `R_8: check_cite_and_ctx` `sub = 3`).
pub const ZOLEAN_PROP_BUS_SCHEMA: u64 = 0x5052_4F50_5631; // "PROPV1"

// Domain constants matching `PanZk.ZkLean.SemVmBook` bit-for-bit:
pub use crate::{DOM_DRGLINK_A, DOM_DRGLINK_B, ts12};
pub const DOM_ZOLEAN_PRE: u64 = 0x5A4F_4C4E_5052_4531; // "ZOLNPRE1"
pub const DOM_ZOLEAN_GOAL: u64 = 0x5A4F_4C4E_474F_414C; // "ZOLNGOAL"
pub const DOM_ENV_ROOT: u64 = 0x5A4C_454E_5652_5431; // "ZLENVRT1"
pub const DOM_ENV_LEAF: u64 = 0x5A4C_454E_564C_4631; // "ZLENVLF1"
pub const DOM_LVL_NODE: u64 = 0x5A4C_4C56_4C4E_4431; // "ZLLVLND1"
pub const DOM_INST_BODY: u64 = 0x5A4C_494E_5354_4231; // "ZLINSTB1"
pub const DOM_EXPR_NODE: u64 = 0x5A4C_4558_504E_4431; // "ZLEXPND1"
pub const DOM_HOL_ROOT: u64 = 0x5A48_4F4C_524F_4F54; // "ZHOLROOT"
pub const DOM_HOL_LEAF: u64 = 0x5A48_4F4C_4C45_4146; // "ZHOLLEAF"
pub const DOM_HOL_NODE: u64 = 0x5A48_4F4C_4E4F_4445; // "ZHOLNODE"
pub const DOM_HOL_SEM: u64 = 0x5A48_4F4C_5345_4D31; // "ZHOLSEM1"
pub const DOM_HOL_MEMO: u64 = 0x5A48_4F4C_4D45_4D4F; // "ZHOLMEMO"
pub const DOM_HOL_STEP: u64 = 0x5A48_4F4C_5354_4550; // "ZHOLSTEP"
pub const DOM_HOL_ENV: u64 = 0x5A48_4F4C_454E_5631; // "ZHOLENV1"

pub const EMPTY_CTX_SENTINEL: u32 = 0xFFFF_FFFF;

/// The variable that stands for the proof behind import port `slot` is `fvar (IMPORT_FVAR_BASE + slot)`
/// (`R_8` sub 3). A context declaration uses ids below it (`R_8` sub 5).
pub const IMPORT_FVAR_BASE: u32 = 0x8000_0000;

/// Minimum constant ID reserved for user-submitted in-circuit custom inductives (`2^48`),
/// matching `PanZk.ZkLean.InductiveKernelCheck.customIndConstIdBase`.
pub const CUSTOM_IND_CONST_ID_BASE: u64 = 1u64 << 48;

/// Even 6-bit lane mask (`lanes 0, 2, 4, 6, 8`) matching `InductiveKernelCheck.evenMask60`.
pub const SWAR60_EVEN_MASK: u64 = 0x003F_03F0_3F03_F03F;
/// Guard bit above each even 6-bit lane (`bits 6, 18, 30, 42, 54`) matching `borrowGuard60`.
pub const SWAR60_BORROW_GUARD: u64 = 0x0040_0400_4004_0040;

/// Straight-line 10x6-bit SWAR lanewise `a <= b`, matching `InductiveKernelCheck.swar60Leq`.
#[inline]
pub const fn swar60_leq(a: u64, b: u64) -> bool {
    let a_e = a & SWAR60_EVEN_MASK;
    let b_e = b & SWAR60_EVEN_MASK;
    let ok_e = (((b_e | SWAR60_BORROW_GUARD).wrapping_sub(a_e)) & SWAR60_BORROW_GUARD)
        == SWAR60_BORROW_GUARD;
    let a_o = (a >> 6) & SWAR60_EVEN_MASK;
    let b_o = (b >> 6) & SWAR60_EVEN_MASK;
    let ok_o = (((b_o | SWAR60_BORROW_GUARD).wrapping_sub(a_o)) & SWAR60_BORROW_GUARD)
        == SWAR60_BORROW_GUARD;
    ok_e && ok_o
}

/// 2-word 128-bit SWAR polymorphic universe `a <= b`, matching `InductiveKernelCheck.swar128Leq`.
#[inline]
pub const fn swar128_leq(a: (u64, u64), b: (u64, u64)) -> bool {
    swar60_leq(a.0, b.0) && swar60_leq(a.1, b.1)
}

/// 2-word SWAR exact zero predicate (`a === 0`), matching `InductiveKernelCheck.swar128IsZero`.
#[inline]
pub const fn swar128_is_zero(a: (u64, u64)) -> bool {
    (a.0 | a.1) == 0
}

/// 1-op SWAR `isNeverZero` predicate (`lane 0 != 0`), matching `InductiveKernelCheck.swar128IsNeverZero`.
#[inline]
pub const fn swar128_is_never_zero(a: (u64, u64)) -> bool {
    (a.0 & 0x3F) != 0
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZoleanError {
    SorryAxiomRefused,
    InvalidWitness(String),
    BookDigestMismatch,
    /// The certificate proves a statement other than the one the verifier asked for.
    StatementMismatch(&'static str),
    LinkMismatch(&'static str),
    ExecutionTrapped(SemOutcome),
    UpgradeRefused(&'static str),
    SemVm(SemVmError),
    Codec,
}

impl From<SemVmError> for ZoleanError {
    fn from(e: SemVmError) -> Self {
        ZoleanError::SemVm(e)
    }
}

#[inline]
pub fn pack32(lo: u64, hi: u64) -> u64 {
    (lo & 0xFFFF_FFFF) | ((hi & 0xFFFF_FFFF) << 32)
}

pub use dsig_field::drglink::{digest48_to_words, words_to_digest48};

/// The `exprHash` of the constant `const_id` (no universe levels) applied to the `Nat` literals
/// `args` in order.
pub fn zolean_pred_app_hash(const_id: u64, args: &[u64]) -> [u64; 4] {
    args.iter().fold(expr_const_hash(const_id, false), |f, &w| {
        expr_app_hash(f, ts12([DOM_EXPR_NODE, 8, w, 0, 0, 0, 0, 0]), false)
    })
}

fn extend_to_digest48(lo: [u64; 4], ext_dom: u64, aux0: u64, aux1: u64) -> BinDigest {
    let hi = ts12([ext_dom, lo[0], lo[1], lo[2], lo[3], aux0, aux1, 0]);
    words_to_digest48([lo[0], lo[1], lo[2], lo[3], hi[0], hi[1]])
}

/// Cached `ZkLeanSemVm` program loaded from `zklean_semvm.sembook`.
pub fn zklean_semvm_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(ZKLEAN_SEMVM_SEMBOOK)
            .expect("valid Lean-emitted zklean_semvm.sembook")
    })
}

/// Cached `ZkHolSemVm` program loaded from `zkhol_semvm.sembook`.
pub fn zkhol_semvm_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(ZKHOL_SEMVM_SEMBOOK)
            .expect("valid Lean-emitted zkhol_semvm.sembook")
    })
}

// ------------------------------------------------------------------------------------------------
// Binary `TurboShake12` Merkle Tree & Even-Aligned `sem_vm` Initial-Arena Builder
// ------------------------------------------------------------------------------------------------

type MerkleDigest = [u64; 4];

fn merkle_pair(l: MerkleDigest, r: MerkleDigest) -> MerkleDigest {
    ts12([l[0], l[1], l[2], l[3], r[0], r[1], r[2], r[3]])
}

/// Matches Lean's `instBodyHash`. The two full digests fill the inner block.
/// Only a nonempty, pre-instantiated level list takes this path.
pub(crate) fn inst_body_hash(levels: MerkleDigest, body: MerkleDigest) -> MerkleDigest {
    let [a, b, c, d] = merkle_pair(levels, body);
    ts12([DOM_INST_BODY, 0, 0, 0, a, b, c, d])
}

// Height zero is the literal zero leaf of buildEnvTree. At each subsequent height
// R_22 hashes two copies of the previous empty subtree. Share these across tables.
// R_0 requires depth < 30 and R_23 requires baseDepth < 29.
const MAX_MERKLE_DEPTH: usize = 29;
static EMPTY_ROOTS: LazyLock<[MerkleDigest; MAX_MERKLE_DEPTH + 1]> = LazyLock::new(|| {
    let mut roots = [[0; 4]; MAX_MERKLE_DEPTH + 1];
    for d in 0..MAX_MERKLE_DEPTH {
        roots[d + 1] = merkle_pair(roots[d], roots[d]);
    }
    roots
});

#[derive(Clone, Debug)]
struct MerkleTable {
    depth: usize,
    root: MerkleDigest,
    // A leaf or an entirely implicit subtree has no children.
    children: Option<Arc<[Self; 2]>>,
}

fn tree_depth(n: usize) -> u64 {
    u64::from(usize::BITS - n.saturating_sub(1).leading_zeros())
}

impl MerkleTable {
    fn empty(depth: usize) -> Self {
        Self { depth, root: EMPTY_ROOTS[depth], children: None }
    }

    fn branch(left: Self, right: Self) -> Self {
        debug_assert_eq!(left.depth, right.depth);
        Self {
            depth: left.depth + 1,
            root: merkle_pair(left.root, right.root),
            children: Some(Arc::new([left, right])),
        }
    }

    fn build(leaves: &[MerkleDigest]) -> Self {
        Self::build_at(leaves, tree_depth(leaves.len()) as usize, |x| *x)
    }

    fn build_at<T>(leaves: &[T], depth: usize, hash: fn(&T) -> MerkleDigest) -> Self {
        if leaves.is_empty() {
            return Self::empty(depth);
        }
        if depth == 0 {
            return Self { depth, root: hash(&leaves[0]), children: None };
        }
        let half = 1usize << (depth - 1);
        let (l, r) = leaves.split_at(half.min(leaves.len()));
        Self::branch(Self::build_at(l, depth - 1, hash), Self::build_at(r, depth - 1, hash))
    }

    fn lift(mut self, depth: usize) -> Self {
        while self.depth < depth {
            let empty = Self::empty(self.depth);
            self = Self::branch(self, empty);
        }
        self
    }

    fn path(&self, idx: usize) -> Vec<MerkleDigest> {
        assert!(idx < 1usize << self.depth);
        // Descend by the high bits. Lean's path and R_1 consume the siblings
        // leaf first. Inside an absent subtree every remaining sibling is empty.
        let mut out = EMPTY_ROOTS[..self.depth].to_vec();
        let mut node = self;
        while let Some(children) = &node.children {
            let d = node.depth - 1;
            let side = (idx >> d) & 1;
            out[d] = children[side ^ 1].root;
            node = &children[side];
        }
        out
    }
}

struct ArenaBuilder {
    words: Vec<u64>,
    /// Interned read-only nodes: a digest by its words, a path cell by `(sibling, rest)`. Paths
    /// of one tree share every suffix towards the root, so `n` openings cost the distinct
    /// siblings on their paths, not `n * depth` of them.
    quads: HashMap<[u64; 4], u64>,
    path_cells: HashMap<(u64, u64), u64>,
}

impl ArenaBuilder {
    fn new() -> Self {
        // Reserve cells 0 and 1 (`[0, 0, 0, 0]`) as the even-aligned null/zero sentinel.
        Self { words: vec![0, 0, 0, 0], quads: HashMap::new(), path_cells: HashMap::new() }
    }

    /// A digest nobody overwrites (`arena` cells that later passes patch are never interned).
    fn intern_quad(&mut self, q: [u64; 4]) -> u64 {
        if let Some(&c) = self.quads.get(&q) {
            return c;
        }
        let c = self.alloc_even_quad(q);
        self.quads.insert(q, c);
        c
    }

    fn next_cell(&self) -> u64 {
        (self.words.len() / 2) as u64
    }

    fn align_even(&mut self) {
        if !self.next_cell().is_multiple_of(2) {
            self.words.extend_from_slice(&[0, 0]);
        }
    }

    fn alloc_pair(&mut self, fst: u64, snd: u64) -> u64 {
        let c = self.next_cell();
        self.words.push(fst);
        self.words.push(snd);
        c
    }

    fn alloc_pairs(&mut self, pairs: &[(u64, u64)]) -> u64 {
        if pairs.is_empty() {
            return 0;
        }
        let base = self.next_cell();
        for &(a, b) in pairs {
            self.words.push(a);
            self.words.push(b);
        }
        base
    }

    fn alloc_even_quad(&mut self, q: [u64; 4]) -> u64 {
        self.align_even();
        let c = self.next_cell();
        self.words.extend_from_slice(&q);
        c
    }

    fn alloc_even_words(&mut self, ws: &[u64]) -> u64 {
        assert_eq!(ws.len() % 2, 0);
        self.align_even();
        let c = self.next_cell();
        self.words.extend_from_slice(ws);
        c
    }

    fn alloc_merkle_path(&mut self, sibs: &[[u64; 4]]) -> u64 {
        let mut head = 0u64;
        for sib in sibs.iter().rev() {
            let cell = (self.intern_quad(*sib), head);
            head = match self.path_cells.get(&cell) {
                Some(&c) => c,
                None => {
                    let c = self.alloc_pair(cell.0, cell.1);
                    self.path_cells.insert(cell, c);
                    c
                }
            };
        }
        head
    }

    fn finish(self) -> Vec<u64> {
        self.words
    }
}

// ------------------------------------------------------------------------------------------------
// Salted `DRGLINK/BUS/v1` Bus Ports & Settlement Root Derivation
// ------------------------------------------------------------------------------------------------

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BusPortDir {
    /// Exports this certificate's proved goal proposition (`w0..w3 == goal_expr_hash[0..4]`).
    Export = 0,
    /// Imports an external theorem hypothesis into `R_8` (`sub = 3: BusImportHyp`).
    ImportHyp = 1,
}

impl BusPortDir {
    pub const fn bit(self) -> u64 {
        self as u64
    }
}

/// Public salted 48-byte bus-port commitment inside a [`ZoleanCert`] (hides both witness & salt).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZoleanBusPort {
    pub direction: BusPortDir,
    pub schema: u64,
    pub commit: BinDigest,
}

/// Private bus-port witness (`exprHash256` payload + 256-bit salt) supplied to the prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZoleanBusWitness {
    pub direction: BusPortDir,
    pub schema: u64,
    pub payload_words: [u64; 4],
    pub salt: [u64; 4],
}

impl ZoleanBusWitness {
    /// Commit with the three-block `PanZk.ZkLean.SemVmBook.drglinkBusCommit48` encoding.
    pub fn commit48(&self) -> BinDigest {
        crate::drglink_bus_commit48(self.schema, self.payload_words, self.salt)
    }

    pub fn to_public(&self) -> ZoleanBusPort {
        ZoleanBusPort {
            direction: self.direction,
            schema: self.schema,
            commit: self.commit48(),
        }
    }
}

pub fn fold_bus_port_commits(ports: &[ZoleanBusPort]) -> [u64; 6] {
    let mut acc = [0u64; 6];
    for (slot, p) in ports.iter().enumerate() {
        let dir_slot = p.direction.bit() | ((slot as u64) << 1);
        let cw = digest48_to_words(&p.commit);
        let f = ts12([acc[0], acc[1], acc[2], acc[3], acc[4], acc[5], dir_slot, p.schema]);
        let n_lo = ts12([f[0], f[1], f[2], f[3], cw[0], cw[1], cw[2], cw[3]]);
        let n_hi = ts12([
            f[0] ^ (DOM_DRGLINK_A ^ 1),
            f[1],
            cw[4],
            cw[5],
            dir_slot,
            p.schema,
            cw[0],
            cw[2],
        ]);
        acc = [n_lo[0], n_lo[1], n_lo[2], n_lo[3], n_hi[0], n_hi[1]];
    }
    acc
}

/// Public arguments of the final Zolean settlement hash. A recursive
/// verifier can pin these two halves without the private proof DAG.
pub(crate) fn zolean_frontier(
    env_root: &BinDigest,
    bus_acc: [u64; 6],
    goal_hash: &BinDigest,
    mode_flag: u64,
) -> ([u64; 4], [u64; 4]) {
    let er = digest48_to_words(env_root);
    let gh = digest48_to_words(goal_hash);
    // `er[5] & 0xFF` carries `env_depth` (`th_depth` for HOL) deterministically so the verifier
    // needs zero private metadata to reconstruct `bindPre`!
    let env_depth = er[5] & 0xFF;
    let p = ts12([DOM_ZOLEAN_PRE, er[0], er[1], er[2], er[3], er[4], er[5], env_depth]);
    let bp = ts12([p[0], p[1], p[2], p[3], bus_acc[0], bus_acc[1], bus_acc[2], bus_acc[3]]);
    let bind_pre = ts12([bp[0], bp[1], bp[2], bp[3], bus_acc[4], bus_acc[5], env_depth, 0]);
    let bind_goal = ts12([DOM_ZOLEAN_GOAL, gh[0], gh[1], gh[2], gh[3], gh[4], gh[5], mode_flag]);
    (bind_pre, bind_goal)
}

fn compute_zolean_roots(
    env_root: &BinDigest,
    bus_acc: [u64; 6],
    goal_hash: &BinDigest,
    mode_flag: u64,
) -> ([u64; 4], [u64; 4]) {
    let (bind_pre, bind_goal) = zolean_frontier(env_root, bus_acc, goal_hash, mode_flag);
    let settled = ts12([
        bind_pre[0],
        bind_pre[1],
        bind_pre[2],
        bind_pre[3],
        bind_goal[0],
        bind_goal[1],
        bind_goal[2],
        bind_goal[3],
    ]);
    (bind_pre, settled)
}

// ------------------------------------------------------------------------------------------------
// Holographic 48-Byte `EnvRoot` & Standard Axiom Whitelist (`propext`, `choice`, `Quot.sound`)
// ------------------------------------------------------------------------------------------------

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZoleanDeclKind {
    Axiom = 0,
    Defn = 1,
    Inductive = 2,
    Ctor = 3,
    Rec = 4,
    StdAxiom = 5,
}

/// Explicit 3-constructor whitelist of Lean 4's standard axioms (`PanZk.ZkLean.SemVmBook.StdAxiomKind`).
/// `sorryAx` has no constructor and is unconditionally refused by [`StdAxiomKind::from_lean_name`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StdAxiomKind {
    Propext { iff_id: u64, eq_id: u64 },
    ClassicalChoice { nonempty_id: u64 },
    QuotSound { quot_id: u64, quot_mk_id: u64, eq_id: u64 },
}

impl StdAxiomKind {
    pub fn from_lean_name(
        name: &str,
        ids: &[u64],
    ) -> Result<Self, ZoleanError> {
        match name {
            "sorryAx" => Err(ZoleanError::SorryAxiomRefused),
            "propext" if ids.len() == 2 => Ok(Self::Propext { iff_id: ids[0], eq_id: ids[1] }),
            "Classical.choice" if ids.len() == 1 => Ok(Self::ClassicalChoice { nonempty_id: ids[0] }),
            "Quot.sound" if ids.len() == 3 => Ok(Self::QuotSound {
                quot_id: ids[0],
                quot_mk_id: ids[1],
                eq_id: ids[2],
            }),
            _ => Err(ZoleanError::InvalidWitness(format!("unrecognized std axiom '{name}'"))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ZoleanEnvEntry {
    /// Constant typing entry (`entryKind = 0`). For pre-instantiated closed universe lists (`num_us > 0`),
    /// `raw_hash = inst_body_hash(lvl_list_hash, type_expr_hash)`; for monomorphic (`num_us == 0`) or
    /// polymorphic `LInst`, `raw_hash = type_expr_hash`.
    DeclTyping {
        const_id: u64,
        num_us: u8,
        decl_kind: ZoleanDeclKind,
        raw_hash: [u64; 4],
    },
    /// Definition unfolding `δ` entry (`entryKind = 1`).
    DeclDelta {
        const_id: u64,
        num_us: u8,
        raw_hash: [u64; 4],
    },
    /// Recursor `ι` computation schema (`entryKind = 2`).
    RecRuleSchema {
        rec_id: u64,
        ctor_id: u64,
        num_us: u8,
        n_before_major: u16,
        n_ctor_args: u16,
        n_keep_pre: u16,
        n_drop_params: u16,
        raw_rhs_hash: [u64; 4],
    },
    /// Binary `Nat` literal configuration (`entryKind = 3`).
    NatConfig {
        nat_id: u64,
        zero_id: u64,
        succ_id: u64,
        add_id: u64,
        mul_id: u64,
    },
    /// Lazy opaque library subterm (`entryKind = 4`): $O(1)$ leaf handle in `R_6` without AST hydration!
    OpaqueSubterm {
        summary_lo32: u64,
        expr_hash: [u64; 4],
    },
    /// Zero-hash Merkle alignment pad (`[0; 4]`) created when lifting a base subtree to `2^d_half`
    /// during multi-block custom inductive extension (`R_22`/`R_23`); never citable as a declaration.
    EmptyPad,
}

/// Canonical `summary_lo32` tag for `ZoleanEnvEntry::OpaqueSubterm` (`R_6` in `SemVmBook.lean`).
pub const OPAQUE_SUBTERM_SUMMARY_LO32: u64 = 10;

impl ZoleanEnvEntry {
    pub fn leaf_hash(&self) -> [u64; 4] {
        match *self {
            ZoleanEnvEntry::DeclTyping { const_id, num_us, decl_kind, raw_hash } => {
                let meta = (num_us as u64) | ((decl_kind as u64) << 8);
                ts12([
                    DOM_ENV_LEAF,
                    0,
                    const_id,
                    meta,
                    raw_hash[0],
                    raw_hash[1],
                    raw_hash[2],
                    raw_hash[3],
                ])
            }
            ZoleanEnvEntry::DeclDelta { const_id, num_us, raw_hash } => {
                let meta = (num_us as u64) | ((ZoleanDeclKind::Defn as u64) << 8);
                ts12([
                    DOM_ENV_LEAF,
                    1,
                    const_id,
                    meta,
                    raw_hash[0],
                    raw_hash[1],
                    raw_hash[2],
                    raw_hash[3],
                ])
            }
            ZoleanEnvEntry::RecRuleSchema {
                rec_id,
                ctor_id,
                num_us,
                n_before_major,
                n_ctor_args,
                n_keep_pre,
                n_drop_params,
                raw_rhs_hash,
            } => {
                let fw3 = (n_before_major as u64)
                    | ((n_ctor_args as u64) << 16)
                    | ((n_keep_pre as u64) << 32)
                    | ((n_drop_params as u64) << 48);
                let sch = ts12([
                    fw3,
                    n_keep_pre as u64,
                    ctor_id,
                    num_us as u64,
                    raw_rhs_hash[0],
                    raw_rhs_hash[1],
                    raw_rhs_hash[2],
                    raw_rhs_hash[3],
                ]);
                ts12([DOM_ENV_LEAF, 2, rec_id, ctor_id, sch[0], sch[1], sch[2], sch[3]])
            }
            ZoleanEnvEntry::NatConfig { nat_id, zero_id, succ_id, add_id, mul_id } => {
                ts12([DOM_ENV_LEAF, 3, nat_id, zero_id, succ_id, add_id, mul_id, 0])
            }
            ZoleanEnvEntry::OpaqueSubterm { summary_lo32, expr_hash } => ts12([
                DOM_ENV_LEAF,
                4,
                0,
                summary_lo32 & 0xFFFF_FFFF,
                expr_hash[0],
                expr_hash[1],
                expr_hash[2],
                expr_hash[3],
            ]),
            ZoleanEnvEntry::EmptyPad => [0u64; 4],
        }
    }
}

/// A real run of leaves, starting at its absolute index in the environment.
/// Index only supplied entries. The gap before this run costs no space.
#[derive(Debug)]
struct EntryBlock {
    start: usize,
    entries: Vec<ZoleanEnvEntry>,
    entry_index: HashMap<ZoleanEnvEntry, usize>,
    ctor_zero_index: HashMap<u64, Result<(usize, MerkleDigest), ()>>,
}

impl EntryBlock {
    fn new(start: usize, entries: Vec<ZoleanEnvEntry>) -> Self {
        let mut entry_index = HashMap::with_capacity(entries.len());
        let mut ctor_zero_index = HashMap::new();
        for (i, e) in entries.iter().enumerate() {
            if matches!(e, ZoleanEnvEntry::EmptyPad) {
                continue;
            }
            let idx = start + i;
            entry_index.entry(e.clone()).or_insert(idx);
            if let ZoleanEnvEntry::DeclTyping {
                const_id,
                num_us: 0,
                decl_kind: ZoleanDeclKind::Ctor,
                raw_hash,
            } = *e
            {
                ctor_zero_index
                    .entry(const_id)
                    .and_modify(|slot| {
                        if let Ok((_, prev_h)) = *slot {
                            if prev_h != raw_hash {
                                *slot = Err(());
                            }
                        }
                    })
                    .or_insert(Ok((idx, raw_hash)));
            }
        }
        Self { start, entries, entry_index, ctor_zero_index }
    }
}

/// Read-only leaf sequence in wire order. Each extension contributes one block,
/// so even with all snapshots live the actual entries and indexes are shared.
#[derive(Clone, Debug)]
pub struct HolographicEntries {
    blocks: Arc<[Arc<EntryBlock>]>,
}

impl HolographicEntries {
    /// Logical count committed by envRoot48, including alignment before each delta.
    pub fn len(&self) -> usize {
        let last = self.blocks.last().unwrap();
        last.start + last.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn get(&self, idx: usize) -> Option<&ZoleanEnvEntry> {
        if idx >= self.len() {
            return None;
        }
        let block = &self.blocks[self.blocks.partition_point(|b| b.start <= idx) - 1];
        Some(block.entries.get(idx - block.start).unwrap_or(&ZoleanEnvEntry::EmptyPad))
    }

    /// All logical slots, including the implicit EmptyPads at their original indices.
    pub fn iter(&self) -> impl Iterator<Item = &ZoleanEnvEntry> {
        let mut end = 0;
        self.blocks.iter().flat_map(move |b| {
            let gap = b.start - end;
            end = b.start + b.entries.len();
            std::iter::repeat_n(&ZoleanEnvEntry::EmptyPad, gap).chain(&b.entries)
        })
    }

    /// Visit supplied leaves with their wire indices, skipping implicit alignment gaps.
    pub fn stored(&self) -> impl Iterator<Item = (usize, &ZoleanEnvEntry)> {
        self.blocks.iter().flat_map(|b| (b.start..).zip(&b.entries))
    }
}

impl std::ops::Index<usize> for HolographicEntries {
    type Output = ZoleanEnvEntry;

    fn index(&self, idx: usize) -> &Self::Output {
        self.get(idx).expect("environment leaf index out of range")
    }
}

impl PartialEq<Vec<ZoleanEnvEntry>> for HolographicEntries {
    fn eq(&self, other: &Vec<ZoleanEnvEntry>) -> bool {
        self.len() == other.len() && self.iter().eq(other)
    }
}

#[derive(Clone, Debug)]
pub struct HolographicEnv {
    pub entries: HolographicEntries,
    merkle: MerkleTable,
    pub env_root: BinDigest,
}

impl HolographicEnv {
    fn from_tree(entries: HolographicEntries, merkle: MerkleTable) -> Self {
        let count = entries.len() as u64;
        let lo = ts12([
            DOM_ENV_ROOT,
            merkle.depth as u64,
            count,
            merkle.root[0],
            merkle.root[1],
            merkle.root[2],
            merkle.root[3],
            0,
        ]);
        let hi = ts12([
            DOM_ENV_ROOT ^ 1,
            merkle.root[0],
            merkle.root[1],
            merkle.root[2],
            merkle.root[3],
            count,
            merkle.depth as u64,
            lo[0],
        ]);
        // Embed `merkle.depth` in the low byte of word 5 so `compute_zolean_roots` recovers it
        // deterministically from the 48-byte `env_root` alone (with 376 bits of collision entropy!).
        let w5 = (hi[1] & !0xFF) | ((merkle.depth as u64) & 0xFF);
        let env_root = words_to_digest48([lo[0], lo[1], lo[2], lo[3], hi[0], w5]);
        Self { entries, merkle, env_root }
    }

    /// First matching leaf, with one hash lookup per block (one block for a flat environment).
    pub fn find_entry_index(&self, entry: &ZoleanEnvEntry) -> Option<usize> {
        self.entries.blocks.iter().find_map(|b| b.entry_index.get(entry).copied())
    }

    /// Identical monomorphic constructors retain their first index. Conflicting
    /// declarations within one block or across blocks are ambiguous.
    pub fn find_ctor_zero_index(&self, const_id: u64) -> Result<usize, ZoleanError> {
        let mut first = None;
        for entry in self.entries.blocks.iter().filter_map(|b| b.ctor_zero_index.get(&const_id)) {
            match (*entry, first) {
                (Ok(pair), None) => first = Some(pair),
                (Ok((_, h)), Some((_, prev))) if h == prev => {}
                _ => return Err(ZoleanError::InvalidWitness(format!(
                    "conflicting duplicate ctor entries for const_id {const_id} in HolographicEnv"
                ))),
            }
        }
        first.map(|(idx, _)| idx).ok_or_else(|| ZoleanError::InvalidWitness(format!(
            "ctor const_id {const_id} missing from pinned HolographicEnv"
        )))
    }

    pub fn build(mut entries: Vec<ZoleanEnvEntry>) -> Self {
        if entries.is_empty() {
            // Ensure non-empty Merkle tree with depth >= 0.
            entries.push(ZoleanEnvEntry::OpaqueSubterm {
                summary_lo32: OPAQUE_SUBTERM_SUMMARY_LO32,
                expr_hash: [0; 4],
            });
        }
        let depth = tree_depth(entries.len()) as usize;
        let merkle = MerkleTable::build_at(&entries, depth, ZoleanEnvEntry::leaf_hash);
        let block = Arc::new(EntryBlock::new(0, entries));
        Self::from_tree(HolographicEntries { blocks: Arc::new([block]) }, merkle)
    }

    /// Extend `self` with a non-empty right-subtree delta block using the exact binary Merkle
    /// lift `hashPair(lift(base, dHalf), lift(delta, dHalf))` verified by `R_22`/`R_23`.
    /// Every base entry keeps its exact original index `0 .. self.entries.len()`, and `delta[i]`
    /// lives at index `delta_base + i` where `delta_base = 1 << max(base_depth, delta_depth)`.
    pub fn extend_with_delta_leaves(&self, delta: &[ZoleanEnvEntry]) -> Result<(Self, usize), ZoleanError> {
        if delta.is_empty() {
            return Err(ZoleanError::InvalidWitness("delta leaf slice must be non-empty".into()));
        }
        let d_half = self.depth().max(tree_depth(delta.len()) as usize);
        if d_half >= MAX_MERKLE_DEPTH {
            return Err(ZoleanError::InvalidWitness("extended environment depth must be below 30".into()));
        }
        let half_cap = 1usize << d_half;
        // Building the right side at the target depth performs the delta lift
        // directly. Neither side visits an old leaf or descends into a gap.
        let left = self.merkle.clone().lift(d_half);
        let right = MerkleTable::build_at(delta, d_half, ZoleanEnvEntry::leaf_hash);
        let mut blocks = Vec::with_capacity(self.entries.blocks.len() + 1);
        blocks.extend_from_slice(&self.entries.blocks);
        blocks.push(Arc::new(EntryBlock::new(half_cap, delta.to_vec())));
        let entries = HolographicEntries { blocks: blocks.into() };
        Ok((Self::from_tree(entries, MerkleTable::branch(left, right)), half_cap))
    }

    /// Build the temporary `tmpEnv = baseEnv U {indLeaf}` (`depth = base_depth + 1`) used by
    /// `R_23` for non-circular field-sort typing before ctors/recursors exist.
    ///
    /// Panics if the base is already at the book's depth limit. For an arbitrary
    /// base use [`Self::extend_with_delta_leaves`] to return a witness error instead.
    pub fn extend_with_single_leaf(&self, leaf: ZoleanEnvEntry) -> (Self, usize) {
        self.extend_with_delta_leaves(&[leaf])
            .expect("room for a single-leaf extension")
    }

    pub fn depth(&self) -> usize {
        self.merkle.depth
    }

    pub fn merkle_root(&self) -> [u64; 4] {
        self.merkle.root
    }

    fn path(&self, idx: usize) -> Vec<[u64; 4]> {
        self.merkle.path(idx)
    }

    /// Build the canonical 48-byte holographic environment directly from a `ZLFACE` v1 interface's
    /// raw level (`4`-word), expression (`10`-word), and public fact (`17`-word) tables.
    pub fn from_zlface_tables(
        l_words: &[u64],
        e_words: &[u64],
        f_words: &[u64],
        ctor_const_ids: &BTreeSet<u64>,
    ) -> Result<Self, ZoleanError> {
        if !l_words.len().is_multiple_of(4)
            || !e_words.len().is_multiple_of(10)
            || !f_words.len().is_multiple_of(17)
        {
            return Err(ZoleanError::InvalidWitness("unaligned ZLFACE table width".into()));
        }
        let mut levels = Vec::new();
        for lr in l_words.chunks_exact(4) {
            let lk = match lr[0] {
                0 => ZoleanLevelKind::Zero,
                1 => ZoleanLevelKind::Succ(lr[1] as u32),
                2 => ZoleanLevelKind::Max(lr[1] as u32, lr[2] as u32),
                3 => ZoleanLevelKind::Imax(lr[1] as u32, lr[2] as u32),
                t => return Err(ZoleanError::InvalidWitness(format!("unknown ZLFACE level tag {t}"))),
            };
            levels.push(lk);
        }
        let nil_ulst = levels.len() as u32;
        levels.push(ZoleanLevelKind::ListNil);
        let mut ulst1_cache: BTreeMap<u32, u32> = BTreeMap::new();
        let mut ulst2_cache: BTreeMap<(u32, u32), u32> = BTreeMap::new();
        let mut intern_ulst = |n: u64, l1: u32, l2: u32| -> u32 {
            match n {
                0 => nil_ulst,
                1 => *ulst1_cache.entry(l1).or_insert_with(|| {
                    let id = levels.len() as u32;
                    levels.push(ZoleanLevelKind::ListCons(l1, nil_ulst));
                    id
                }),
                _ => *ulst2_cache.entry((l1, l2)).or_insert_with(|| {
                    let tail = *ulst1_cache.entry(l2).or_insert_with(|| {
                        let id = levels.len() as u32;
                        levels.push(ZoleanLevelKind::ListCons(l2, nil_ulst));
                        id
                    });
                    let id = levels.len() as u32;
                    levels.push(ZoleanLevelKind::ListCons(l1, tail));
                    id
                }),
            }
        };

        let mut exprs = Vec::with_capacity(e_words.len() / 10);
        for r in e_words.chunks_exact(10) {
            let ek = match r[0] {
                0 => ZoleanExprKind::Bvar(r[1]),
                1 => ZoleanExprKind::Fvar(r[1]),
                2 => ZoleanExprKind::Sort(r[6] as u32),
                3 => {
                    let ulst = intern_ulst(r[5], r[6] as u32, r[7] as u32);
                    let is_ctor = r[5] == 0 && ctor_const_ids.contains(&r[1]);
                    ZoleanExprKind::Const {
                        const_id: r[1],
                        ulst,
                        is_ctor_nf: is_ctor,
                        ctor_env_idx: None,
                    }
                }
                4 => ZoleanExprKind::App(r[2] as u32, r[3] as u32),
                5 => ZoleanExprKind::Lam(r[2] as u32, r[3] as u32),
                6 => ZoleanExprKind::ForallE(r[2] as u32, r[3] as u32),
                7 => ZoleanExprKind::LetE(r[2] as u32, r[3] as u32, r[4] as u32),
                8 => ZoleanExprKind::LitNat(r[1]),
                9 => ZoleanExprKind::Proj { struct_id: r[1], field_idx: r[5], expr: r[2] as u32 },
                t => return Err(ZoleanError::InvalidWitness(format!("unknown ZLFACE expr tag {t}"))),
            };
            exprs.push(ek);
        }

        let tmp = ZoleanWitness {
            levels,
            exprs,
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: 0,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let cert_lvls = tmp.certify_levels()?;
        let cert_exprs = tmp.certify_exprs(&cert_lvls)?;

        // Class 7 facts equate a constant with its value.
        let unfoldings = f_words.chunks_exact(17).filter(|r| r[0] == 7).map(|r| {
            let expr = |i: u64| tmp.exprs.get(i as usize).ok_or_else(|| ZoleanError::InvalidWitness("ZLFACE fact handle out of bounds".into()));
            let ZoleanExprKind::Const { const_id, .. } = *expr(r[9])? else {
                return Err(ZoleanError::InvalidWitness("ZLFACE unfolding of no constant".into()));
            };
            expr(r[10]).map(|_| (const_id, r[10] as u32))
        });
        if !unfoldings_end(&tmp.exprs, &unfoldings.collect::<Result<Vec<_>, _>>()?) {
            return Err(ZoleanError::InvalidWitness("a ZLFACE definition unfolds to itself".into()));
        }
        let mut env_entries: Vec<ZoleanEnvEntry> = Vec::with_capacity(f_words.len() / 17);
        let mut seen_ctors: BTreeSet<u64> = BTreeSet::new();
        for r in f_words.chunks_exact(17) {
            let cls = u8::try_from(r[0])
                .map_err(|_| ZoleanError::InvalidWitness("ZLFACE fact cls out of u8 range".into()))?;
            let a_e = usize::try_from(r[9])
                .map_err(|_| ZoleanError::InvalidWitness("ZLFACE a_e handle overflow".into()))?;
            let b_e = usize::try_from(r[10])
                .map_err(|_| ZoleanError::InvalidWitness("ZLFACE b_e handle overflow".into()))?;
            let c_e = usize::try_from(r[11])
                .map_err(|_| ZoleanError::InvalidWitness("ZLFACE c_e handle overflow".into()))?;
            let ce_a = cert_exprs
                .get(a_e)
                .ok_or_else(|| ZoleanError::InvalidWitness("ZLFACE fact a_e handle out of bounds".into()))?;
            let ce_b = cert_exprs
                .get(b_e)
                .ok_or_else(|| ZoleanError::InvalidWitness("ZLFACE fact b_e handle out of bounds".into()))?;
            if cls == 6 && c_e >= cert_exprs.len() {
                return Err(ZoleanError::InvalidWitness("ZLFACE fact c_e handle out of bounds".into()));
            }
            let ulst_a = (ce_a.aux >> 32) as usize;
            let cl_a = cert_lvls.get(ulst_a).ok_or_else(|| {
                ZoleanError::InvalidWitness("ZLFACE fact ulst handle out of bounds".into())
            })?;
            let num_us = u8::try_from(cl_a.lval)
                .map_err(|_| ZoleanError::InvalidWitness("ZLFACE num_us exceeds u8".into()))?;
            let bh = ce_b.expr_hash;
            let raw_hash = if num_us == 0 {
                bh
            } else {
                inst_body_hash(cl_a.hash, bh)
            };
            let const_id = ce_a.d1;
            let entry = match cls {
                8 => {
                    let decl_kind = if ctor_const_ids.contains(&const_id) {
                        if num_us == 0 {
                            seen_ctors.insert(const_id);
                        }
                        ZoleanDeclKind::Ctor
                    } else {
                        ZoleanDeclKind::Axiom
                    };
                    ZoleanEnvEntry::DeclTyping { const_id, num_us, decl_kind, raw_hash }
                }
                7 => ZoleanEnvEntry::DeclDelta { const_id, num_us, raw_hash },
                6 => ZoleanEnvEntry::RecRuleSchema {
                    rec_id: const_id,
                    ctor_id: cert_exprs[c_e].d1,
                    num_us,
                    n_before_major: u16::try_from(r[13])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLFACE n_before_major exceeds u16".into()))?,
                    n_ctor_args: u16::try_from(r[14])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLFACE n_ctor_args exceeds u16".into()))?,
                    n_keep_pre: u16::try_from(r[15])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLFACE n_keep_pre exceeds u16".into()))?,
                    n_drop_params: u16::try_from(r[16])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLFACE n_drop_params exceeds u16".into()))?,
                    raw_rhs_hash: raw_hash,
                },
                _ => {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "unexpected ZLFACE public fact cls {cls}"
                    )));
                }
            };
            env_entries.push(entry);
        }
        if let Some(c) = ctor_const_ids.difference(&seen_ctors).next() {
            return Err(ZoleanError::InvalidWitness(format!("constructor {c} is not in the ZLFACE interface")));
        }
        Ok(Self::build(env_entries))
    }
}

/// Kahn's algorithm on internal references. Only the existence of an order is
/// observable: neither translator emits declarations in worklist order.
fn definitions_acyclic<K: Copy + Eq + std::hash::Hash>(uses: HashMap<K, HashSet<K>>) -> bool {
    let mut remaining = HashMap::with_capacity(uses.len());
    let mut users: HashMap<K, Vec<K>> = HashMap::new();
    let mut ready = Vec::new();
    for (name, deps) in uses {
        if deps.is_empty() {
            ready.push(name);
        }
        remaining.insert(name, deps.len());
        for dep in deps {
            users.entry(dep).or_default().push(name);
        }
    }
    let mut settled = 0;
    while let Some(name) = ready.pop() {
        settled += 1;
        if let Some(next) = users.get(&name) {
            for user in next {
                let count = remaining.get_mut(user).expect("user is a definition");
                *count -= 1;
                if *count == 0 {
                    ready.push(*user);
                }
            }
        }
    }
    settled == remaining.len()
}

/// Whether every chain of definitions ends, for the definitions `(constant, value)` over `exprs`: what Lean
/// `PanZk.ZkLean.EnvGrounded.Grounded` says of an environment. With `c` defined as `c + 1` the kernel's own rule would equate a number
/// with its successor (`loop_joins`).
fn unfoldings_end(exprs: &[ZoleanExprKind], defs: &[(u64, u32)]) -> bool {
    let defined: HashSet<u64> = defs.iter().map(|d| d.0).collect();
    // The definitions each definition mentions.
    let mut open: HashMap<u64, HashSet<u64>> = HashMap::new();
    for &(c, value) in defs {
        let (mut todo, mut seen) = (vec![value], HashSet::new());
        let mentions = open.entry(c).or_default();
        while let Some(e) = todo.pop() {
            if !seen.insert(e) {
                continue;
            }
            match exprs.get(e as usize) {
                Some(ZoleanExprKind::Const { const_id, .. }) if defined.contains(const_id) => _ = mentions.insert(*const_id),
                Some(ZoleanExprKind::App(a, b) | ZoleanExprKind::Lam(a, b) | ZoleanExprKind::ForallE(a, b)) => todo.extend([*a, *b]),
                Some(ZoleanExprKind::LetE(a, b, c)) => todo.extend([*a, *b, *c]),
                Some(ZoleanExprKind::Proj { expr, .. }) => todo.push(*expr),
                _ => {}
            }
        }
    }
    definitions_acyclic(open)
}

// ------------------------------------------------------------------------------------------------
// `ZkLeanSemVm` Witness Builder & `ZLWIT` Automatic Converter
// ------------------------------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZoleanLevelKind {
    Zero,
    Succ(u32),
    Max(u32, u32),
    Imax(u32, u32),
    Param(u32),
    ListNil,
    ListCons(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CertLevel {
    mword: u64,
    kids: u64,
    lval: u64,
    has_param: u64,
    hash: [u64; 4],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ZoleanExprKind {
    Bvar(u64),
    Fvar(u64),
    Sort(u32),
    Const { const_id: u64, ulst: u32, is_ctor_nf: bool, ctor_env_idx: Option<usize> },
    App(u32, u32),
    Lam(u32, u32),
    ForallE(u32, u32),
    LetE(u32, u32, u32),
    LitNat(u64),
    Proj { struct_id: u64, field_idx: u64, expr: u32 },
    OpaqueSubterm {
        has_fvar: bool,
        has_lparam: bool,
        is_ctor_nf: bool,
        bvar_range: u16,
        fvb: u32,
        expr_hash: [u64; 4],
        env_idx: usize,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct CertExpr {
    mword: u64,
    d1: u64,
    kids: u64,
    aux: u64,
    expr_hash: [u64; 4],
}

/// The rule of a fact and its premises. Below, `a`, `b`, `c` are the fact's `a_expr`, `b_expr` and
/// `c_field`, `g` its context; `TY g, e : A` is a class 1 fact and `CONV g, x ≡ y : A` a class 0 fact.
#[derive(Clone, Debug)]
pub enum ZoleanFactRule {
    /// `R_8`: `sub ∈ 0..2` (`CiteTyping`, `CiteDelta`, `CiteRecSchema`).
    CiteEnv {
        sub: u8,
        decl_kind: ZoleanDeclKind,
        env_idx: usize,
        raw_hash: [u64; 4],
        poly_prem: Option<usize>,
    },
    /// `R_8`: `sub ∈ 0..2` direct closed-level citation where `a_expr`'s universe list is
    /// non-canonical (e.g. `[max 1 0]`), verified elementwise equal to canonical `canon_ulst` via
    /// `R_16` (`hdr >>> 16 = canon_ulst + 1`). The book takes it for typings (`sub = 0`) only.
    CiteEnvCanon {
        sub: u8,
        decl_kind: ZoleanDeclKind,
        env_idx: usize,
        raw_hash: [u64; 4],
        canon_ulst: u32,
    },
    /// `R_8`: `sub = 3` (`BusImportHyp` opening `port_idx` in `portRoot`); `a` is
    /// `fvar (IMPORT_FVAR_BASE + port_idx)`.
    BusImportHyp { port_idx: usize, schema: u64 },
    /// `R_8`: `sub = 4` (`CtxNil`).
    CtxNil,
    /// `R_8`: `sub = 5` (`CtxDecl`, `n3 ∈ {1=cdecl, 2=ldecl}`), of a variable below `IMPORT_FVAR_BASE`.
    CtxDecl { parent_fact: usize },
    /// `R_8`: `sub = 6` (`MemHere`).
    MemHere { ctx_fact: usize },
    /// `R_8`: `sub = 7` (`MemThere`).
    MemThere { ctx_fact: usize, prev_mem: usize },
    /// `R_9`:
    /// * 0 `Refl` `a ≡ a : c`: `p1` TY `a : c`;
    /// * 1 `Symm`: `p1` CONV `b ≡ a : c`;
    /// * 2 `Trans`: `p1` CONV `a ≡ m : c`, `p2` CONV `m ≡ b : c`;
    /// * 3 `TyConv` `a : b`: `p1` TY `a : A`, `p2` CONV `A ≡ b : Sort _`;
    /// * 4 `CloseEmptyCtx` `a : b`: `p1` the same typing in the context `p2`, which is `CtxNil`;
    /// * 5 `Delta`: `p1` the class 7 citation `(a, b)`, `p2` TY `a : c`;
    /// * 6 `TyAxUse` `a : b`: `p1` the class 8 citation, `p2` the context when `g` is not empty;
    /// * 7 `ConvType`: `p1` CONV `a ≡ b : A`, `p2` CONV `A ≡ c : Sort _`;
    /// * 8 `TyOfConv` `a : b`: `p1` CONV `x ≡ a : b`.
    EqStruct { sub: u8, p1: Option<usize>, p2: Option<usize> },
    /// `R_10`:
    /// * 0 `CongApp` `f x ≡ f' x' : B[x]`: `p1` CONV `f ≡ f' : Π D, B`, `p2` CONV `x ≡ x' : D`, `p3` the
    ///   instantiation of `B`, absent when `B` has no loose variable;
    /// * 1 is refused: no row types a projection;
    /// * 2 `SortEq`/`ConstLevels`: `p1` TY `a : c`;
    /// * 3 `TySort`, 5 `TyLit`: `p1` the context when `g` is not empty; 4 `TyFVar`: `p1` MEM;
    /// * 6 `TyApp`: `p1` TY `f : Π D, B`, `p2` TY `x : D`, `p3` as in 0;
    /// * 7 `OpKeep`, 8 `OpVar`, 9 `OpCong`: the substitution facts (class 4);
    /// * 10 `HashEquiv`: `p1` TY `a : c`.
    CongSubstApp {
        sub: u8,
        lift_on_inst_eq: bool,
        p1: Option<usize>,
        p2: Option<usize>,
        p3: Option<usize>,
        e1: u32,
        e2: Option<u32>,
        e3: Option<u32>,
        l1: Option<u32>,
        l2: Option<u32>,
    },
    /// `R_11`, `prems` in order:
    /// * 0 `Beta` `(λ D. body) x ≡ body[x] : B[x]`: the instantiation of `body`, TY `λ D. body : Π D, B`,
    ///   TY `x : D`, the instantiation of `B` (absent when `B` has no loose variable);
    /// * 1 `ZetaLet`: the instantiation, TY `a : c`;
    /// * 2 `ZetaFVar`: MEM of the `ldecl`; `c` is its declared type;
    /// * 3 `CongLam`/`CongPi`: CONV of the domains at a sort, the extended context, CONV of the opened
    ///   bodies at `T`, their two abstractions; for `λ` also the abstraction of `T` (`prems[5]`), with `c`
    ///   the `Π` over it; for `Π`, `T` is a sort `v` and `c` is `Sort (imax u v)`;
    /// * 4 `EtaLam`: TY `b : c` with `c` a `Π`, the lift of `b`;
    /// * 5 `ProofIrrel`: TY `c : Prop`, TY `a : c`, TY `b : c`;
    /// * 6 `NatLit`: TY `a : c`;
    /// * 7 `TyLam`, 8 `TyPi`, 9 `TyLet`; 10 `IStart`, 11 `IStep`;
    /// * 12 `Iota`: the walk (class 5), the schema (class 6), TY `a : c`.
    BindIota {
        sub: u8,
        prems: [Option<usize>; 7],
        step_arg_expr: Option<u32>,
        e1: Option<u32>,
        e2: Option<u32>,
        e3: Option<u32>,
        l_or_e4: Option<(u32, bool)>,
        imax_lvl: Option<u32>,
    },
    /// `R_14`: `Nat.add` (`is_mul = false`) or `Nat.mul` of two literals; `lhs_ty` is TY `a : c`.
    NatArith { is_mul: bool, lhs_ty: Option<usize> },
}

#[derive(Clone, Debug)]
pub struct ZoleanFactStep {
    pub rank: u32,
    pub cls: u8,
    pub n3_or_cut: u16,
    pub op_tag: u8,
    pub g_ctx: u32,
    /// An expression handle in class 0 (the type of the equation), class 5 and 6 (the constructor
    /// spine) and class 4 with `op_tag = 0` (the argument); a universe list in class 4 with
    /// `op_tag = 3`; not read in the other classes.
    pub c_field: u32,
    pub a_expr: u32,
    pub b_expr: u32,
    pub f3_lo: u32,
    pub f3_hi: u32,
    /// Force this step into `cutRoot` (`mode = 1`). All `CTX` steps (`cls == 2`) and steps with
    /// fanout >= 2 are automatically placed in `cutRoot`.
    pub force_cut: bool,
    pub rule: ZoleanFactRule,
}

fn bundle_counts(lengths: [usize; 4]) -> Result<u64, ZoleanError> {
    let mut word = 0;
    for (i, table) in ["level", "expression", "cut fact", "bus port"].iter().enumerate() {
        let count = u16::try_from(lengths[i])
            .map_err(|_| ZoleanError::InvalidWitness(format!("{table} count exceeds 16-bit lane")))?;
        word |= u64::from(count) << (16 * i);
    }
    Ok(word)
}

#[test]
fn runtime_bundle_counts_are_disjoint() {
    assert_eq!(bundle_counts([65535; 4]).unwrap(), u64::MAX);
    for i in 0..4 {
        let mut lanes = [0; 4];
        lanes[i] = 65535;
        assert_eq!(bundle_counts(lanes).unwrap(), 65535u64 << (i * 16));
        lanes[i] += 1;
        assert!(matches!(bundle_counts(lanes), Err(ZoleanError::InvalidWitness(_))));
    }
}

#[test]
fn runtime_bundle_shared_paths_reduce_arena_words() {
    let env = HolographicEnv::build((0..8).map(|id| ZoleanEnvEntry::DeclTyping {
        const_id: id, num_us: 0, decl_kind: ZoleanDeclKind::Axiom, raw_hash: [1; 4],
    }).collect());
    // Packing only. Vary which leaf is opened while keeping every allocation
    // except the number of distinct paths identical.
    let words = |distinct: bool| {
        let mut w = build_modus_ponens_linker_witness(
            vec![], vec![ZoleanExprKind::LitNat(1), ZoleanExprKind::LitNat(2)], 0, 1, [1; 4], [2; 4],
        ).unwrap();
        for i in 0..8 {
            let mut f = w.facts[0].clone();
            f.rule = ZoleanFactRule::CiteEnv {
                sub: 0, decl_kind: ZoleanDeclKind::Axiom, env_idx: if distinct { i } else { 0 },
                raw_hash: [1; 4], poly_prem: None,
            };
            w.facts.push(f);
        }
        let mut arena = ArenaBuilder::new();
        w.pack_bundle_into_arena(&env, &mut arena, &[]).unwrap();
        arena.words.len()
    };
    assert!(words(false) < words(true));
}

/// Opening every leaf of a tree costs the tree, not leaves times depth: each path cell and each
/// sibling digest is stored once, and every path still reads back sibling by sibling.
#[cfg(test)]
#[test]
fn merkle_paths_of_one_tree_share_their_suffixes() {
    let leaves: Vec<[u64; 4]> = (0..256u64).map(|i| [i + 1, 2, 3, 4]).collect();
    let tree = MerkleTable::build(&leaves);
    let mut arena = ArenaBuilder::new();
    let heads: Vec<u64> = (0..leaves.len()).map(|i| arena.alloc_merkle_path(&tree.path(i))).collect();
    let cell = |c: u64| (arena.words[2 * c as usize], arena.words[2 * c as usize + 1]);
    for (i, &head) in heads.iter().enumerate() {
        let mut at = head;
        for sib in tree.path(i) {
            let (sp, rest) = cell(at);
            assert_eq!(sp % 2, 0, "a digest starts at an even cell");
            let ((a, b), (c, d)) = (cell(sp), cell(sp + 1));
            assert_eq!([a, b, c, d], sib);
            at = rest;
        }
        assert_eq!(at, 0);
    }
    // 510 digests below the root and 510 path cells, at most 8 words for each pair of them.
    let unshared = leaves.len() * tree.depth * 6;
    assert!(arena.words.len() <= 4 + 510 * 8, "{} words", arena.words.len());
    assert!(arena.words.len() * 3 <= unshared);
}

/// A rule region that ran a few times beside one that ran 40,000 is padded to a sixteenth of the
/// larger region's lanes, or an eighth for the one on the odd powers; the largest sets the scale, and no region shows its count more closely
/// than its tier.
#[cfg(test)]
#[test]
fn rule_regions_take_their_own_tier_within_two_of_the_largest() {
    let tiers = |counts: [usize; 4]| {
        let mut own = [0u8; 4];
        for (o, c) in own.iter_mut().zip(counts) {
            *o = (c.max(8).next_power_of_two().trailing_zeros() as u8).max(3);
        }
        lean_rule_tiers(own)
    };
    assert_eq!(tiers([9_000, 30_000, 40_000, 3_600]), [14, 16, 16, 13]);
    assert_eq!(tiers([1, 0, 40_000, 5]), [12, 12, 16, 13]);
    assert_eq!(tiers([9_100, 11_300, 53_700, 6_700]), [14, 14, 16, 13]);
    assert_eq!(tiers([1, 2, 3, 4]), [4, 4, 4, 5]);
}

#[test]
fn runtime_bundle_bad_rule_handles_return_errors() {
    let env = HolographicEnv::build(vec![]);
    let mut w = build_modus_ponens_linker_witness(
        vec![], vec![ZoleanExprKind::LitNat(1), ZoleanExprKind::LitNat(2)], 0, 1, [1; 4], [2; 4],
    ).unwrap();
    for rule in [
        ZoleanFactRule::CtxDecl { parent_fact: usize::MAX },
        ZoleanFactRule::EqStruct { sub: 0, p1: Some(usize::MAX), p2: None },
        ZoleanFactRule::BusImportHyp { port_idx: usize::MAX, schema: 0 },
        ZoleanFactRule::CiteEnv {
            sub: 0, decl_kind: ZoleanDeclKind::Axiom, env_idx: usize::MAX, raw_hash: [0; 4], poly_prem: None,
        },
    ] {
        w.facts[0].rule = rule;
        assert!(matches!(w.pack_bundle_into_arena(&env, &mut ArenaBuilder::new(), &[]),
            Err(ZoleanError::InvalidWitness(_))));
    }
}

/// Internal packed `bundlePtr` metadata shared by `R_0` and `R_23`.
struct PackedZkLeanBundle {
    bundle_ptr: u64,
    open_adv_ptr: u64,
    cut_slot_of: Vec<Option<usize>>,
    fact_prem_specs: Vec<u64>,
    port_arr: u64,
    goal_hash48: BinDigest,
}

impl PackedZkLeanBundle {
    fn prem_spec(&self, idx: Option<usize>) -> u64 {
        match idx {
            None => 0,
            Some(fi) => self.fact_prem_specs.get(fi).copied().unwrap_or(0),
        }
    }

    fn ctx_cut_id(&self, idx: Option<usize>) -> u64 {
        match idx {
            None => EMPTY_CTX_SENTINEL as u64,
            Some(fi) => self
                .cut_slot_of
                .get(fi)
                .and_then(|&c| c)
                .map(|c| c as u64)
                .unwrap_or(EMPTY_CTX_SENTINEL as u64),
        }
    }
}

/// One `OpAbs` link step in `R_19` `phase = 2` (`ABS_CHAIN`), connecting an opened field or
/// parameter type in a local `CTX` telescope back to its closed/bound de Bruijn `ForallE` domain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CustomInductiveOpenLink {
    /// Fact index of the `CTX` cut (`cls = 2`, either `CtxDecl` or terminal `CtxNil`).
    pub ctx_fact: usize,
    /// Fact index of the `OP` `abstractAt` step (`cls = 4, opTag = 2`), or `None` for terminal `CtxNil`.
    pub abs_fact: Option<usize>,
}

/// Parameter `CtxDecl` entry for `R_19` `phase = 0` (`PARAM_PREFIX`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomInductiveParamCtx {
    pub ctx_fact: usize,
    pub open_links: Vec<CustomInductiveOpenLink>,
}

/// Per-field witness for `R_19` `phase = 1` (`FIELD_LOOP`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomInductiveFieldWitness {
    pub field_ty_expr: u32,
    pub is_rec: bool,
    pub exp_n_ys: u16,
    pub in_res_idx_bit: bool,
    pub in_res_idx_pos: u8,
    pub u_j_lvl: u32,
    pub cur_ctx_fact: Option<usize>,
    pub field_sort_fact: usize,
    pub open_links: Vec<CustomInductiveOpenLink>,
    pub next_ctx_fact: Option<usize>,
}

/// Per-constructor witness for `R_19` (`ind_check_ctor`) and `R_20`/`R_21`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomInductiveCtorWitness {
    pub ctor_id: u64,
    pub ctor_type_expr: u32,
    pub param_ctxs: Vec<CustomInductiveParamCtx>,
    pub init_ctx_fact: Option<usize>,
    pub fields: Vec<CustomInductiveFieldWitness>,
    pub res_idx_exprs: Vec<u32>,
    /// Recursive field positions `(field_idx, n_ys)` in field order.
    pub rec_fields: Vec<(u16, u16)>,
    pub ctor_res_expr: u32,
}

/// One closed recursor instantiation (`#REC` + `K` `#RR` `ι`-rules) checked by `R_21` (`ind_check_rec_inst`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CustomInductiveRecInstWitness {
    pub motive_lvl: u32,
    pub rec_ulst: u32,
    pub rec_type_expr: u32,
    pub rec_num_us: u8,
    /// `ι`-reduction RHS expression index per constructor `r = 0..K-1` (in `tmp_witness.exprs`).
    pub rhs_exprs: Vec<u32>,
    /// Optional `OpLift` fact index per constructor `r` and field `j` (for dependent/parameterized minors).
    pub minor_lifts: Vec<Vec<Option<usize>>>,
}

/// Complete in-circuit prover witness for `R_23: custom_ind_root` (`ZoleanEntryMode::CustomInductive`).
///
/// Proves BOTH:
/// 1. Soundness of a brand-new user-submitted `#IND / #CTOR / #REC` block (strict positivity via
///    `R_18`, 2-word 128-bit SWAR universe bounds via `R_17`, `Prop` large-elimination guard via
///    `R_19`/`R_21`, canonical `#REC` & `ι`-rule synthesis via `R_20`/`R_21`, and non-circular
///    binary Merkle extension via `R_22`); AND
/// 2. A theorem proof in the synthesized `extEnv` via `R_0: zklean_root` in the **same** `sem_vm`
///    transaction, settling directly against the verifier's `base_env.env_root` (`0` pre-trusted
///    custom inductive axioms!).
#[derive(Clone, Debug)]
pub struct CustomInductiveWitness {
    pub ind_id: u64,
    pub rec_id: u64,
    pub ind_ulst: u32,
    pub ind_num_lparams: u8,
    pub num_params: u8,
    pub num_indices: u8,
    pub ind_type_expr: u32,
    pub u_res_lvl: u32,
    pub ind_type_sort_fact: usize,
    pub param_ty_exprs: Vec<u32>,
    pub idx_ty_exprs: Vec<u32>,
    pub res_swar: (u64, u64),
    pub small_only: bool,
    pub ctors: Vec<CustomInductiveCtorWitness>,
    pub rec_insts: Vec<CustomInductiveRecInstWitness>,
    /// Synthesized delta leaves `[ind, ctors..., rec_0, rules_0..., ...]` committed into `extEnv`.
    pub delta_entries: Vec<ZoleanEnvEntry>,
    /// Typing bundle in `tmpEnv = baseEnv U {ind}` (`0` ctors, `0` recursor).
    pub tmp_witness: ZoleanWitness,
    /// Theorem proof bundle in `extEnv = baseEnv U delta_entries`.
    pub ext_witness: ZoleanWitness,
}

impl CustomInductiveWitness {
    fn public_bus_ports(&self) -> Vec<ZoleanBusPort> {
        self.ext_witness.public_bus_ports()
    }

    fn alloc_open_links(
        ar: &mut ArenaBuilder,
        tmp: &PackedZkLeanBundle,
        links: &[CustomInductiveOpenLink],
    ) -> u64 {
        let mut head = 0u64;
        for link in links.iter().rev() {
            let a_spec = tmp.prem_spec(link.abs_fact);
            let rest = ar.alloc_pair(a_spec, head);
            let c_spec = tmp.prem_spec(Some(link.ctx_fact));
            head = ar.alloc_pair(c_spec, rest);
        }
        head
    }

    /// Build the `sem_vm` arena and execute `R_23: custom_ind_root` natively on `zklean_semvm.sembook`.
    /// Returns `Err(ExecutionTrapped)` if the in-circuit checker rejects the custom inductive or proof.
    pub fn execute(&self, base_env: &HolographicEnv) -> Result<(SemExecution, BinDigest), ZoleanError> {
        let (exec, goal_hash48) = self.execute_on(zklean_semvm_program(), base_env)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(ZoleanError::ExecutionTrapped(exec.statement.outcome));
        }
        Ok((exec, goal_hash48))
    }

    /// Build the `sem_vm` arena and execute `R_23: custom_ind_root` on `prog`, returning the
    /// execution regardless of outcome (for adversarial in-circuit trap tests).
    pub fn execute_on(
        &self,
        prog: &SemVmProgram,
        base_env: &HolographicEnv,
    ) -> Result<(SemExecution, BinDigest), ZoleanError> {
        if self.delta_entries.is_empty() {
            return Err(ZoleanError::InvalidWitness("delta_entries must be non-empty".into()));
        }
        let (tmp_env, _) = base_env.extend_with_delta_leaves(&self.delta_entries[..1])?;
        let (ext_env, _delta_base_idx) = base_env.extend_with_delta_leaves(&self.delta_entries)?;

        // Collect every `tmp_witness` fact directly referenced from `R_19`/`R_20`/`R_23`.
        let mut tmp_extra_refs: Vec<usize> = vec![self.ind_type_sort_fact];
        for c in &self.ctors {
            for pc in &c.param_ctxs {
                tmp_extra_refs.push(pc.ctx_fact);
                for lk in &pc.open_links {
                    tmp_extra_refs.push(lk.ctx_fact);
                    if let Some(af) = lk.abs_fact {
                        tmp_extra_refs.push(af);
                    }
                }
            }
            if let Some(ic) = c.init_ctx_fact {
                tmp_extra_refs.push(ic);
            }
            for f in &c.fields {
                if let Some(cc) = f.cur_ctx_fact {
                    tmp_extra_refs.push(cc);
                }
                tmp_extra_refs.push(f.field_sort_fact);
                for lk in &f.open_links {
                    tmp_extra_refs.push(lk.ctx_fact);
                    if let Some(af) = lk.abs_fact {
                        tmp_extra_refs.push(af);
                    }
                }
                if let Some(nc) = f.next_ctx_fact {
                    tmp_extra_refs.push(nc);
                }
            }
        }
        for ri in &self.rec_insts {
            for r_lifts in &ri.minor_lifts {
                for l_opt in r_lifts {
                    if let Some(lf) = *l_opt {
                        tmp_extra_refs.push(lf);
                    }
                }
            }
        }

        let mut ar = ArenaBuilder::new();
        // Pre-allocate `customHdrPtr` (`14` cells = `28` words at fixed even cell `2`) and
        // `extHdrPtr` (`8` cells = `16` words at even cell `16`) so `entry_arg0 = 2` is constant!
        let custom_hdr_ptr = ar.alloc_even_words(&[0u64; 28]);
        let ext_hdr_ptr = ar.alloc_even_words(&[0u64; 16]);

        let tmp_packed = self.tmp_witness.pack_bundle_into_arena(&tmp_env, &mut ar, &tmp_extra_refs)?;
        let ext_packed = self.ext_witness.pack_bundle_into_arena(&ext_env, &mut ar, &[])?;
        let goal_hash48 = ext_packed.goal_hash48;

        // Populate `extHdrPtr` for `R_0: zklean_root` (`modeFlag = 2`):
        let ext_er_w = digest48_to_words(&ext_env.env_root);
        let gh_w = digest48_to_words(&goal_hash48);
        let ext_goal_spec = ext_packed.prem_spec(Some(self.ext_witness.goal_fact_idx));
        let eh_off = (ext_hdr_ptr as usize) * 2;
        ar.words[eh_off..eh_off + 16].copy_from_slice(&[
            ext_er_w[0],
            ext_er_w[1],
            ext_er_w[2],
            ext_er_w[3],
            ext_er_w[4],
            ext_er_w[5],
            ext_env.entries.len() as u64,
            ext_packed.bundle_ptr,
            gh_w[0],
            gh_w[1],
            gh_w[2],
            gh_w[3],
            gh_w[4],
            gh_w[5],
            ext_goal_spec,
            ext_packed.open_adv_ptr,
        ]);

        // Allocate `paramTysArr`, `idxTysArr`, `ctorInfoArr`, and `indMetaPtr`:
        let param_ty_pairs: Vec<(u64, u64)> =
            self.param_ty_exprs.iter().map(|&e| (0u64, e as u64)).collect();
        let param_tys_arr = ar.alloc_pairs(&param_ty_pairs);
        let idx_ty_pairs: Vec<(u64, u64)> =
            self.idx_ty_exprs.iter().map(|&e| (0u64, e as u64)).collect();
        let idx_tys_arr = ar.alloc_pairs(&idx_ty_pairs);

        let mut ctor_info_pairs = Vec::with_capacity(self.ctors.len());
        for c in &self.ctors {
            let mut field_pairs = Vec::with_capacity(c.fields.len());
            for f in &c.fields {
                let fw0 = u64::from(f.is_rec)
                    | ((f.exp_n_ys as u64) << 16)
                    | (u64::from(f.in_res_idx_bit) << 32)
                    | ((f.in_res_idx_pos as u64) << 40);
                let cur_ctx_cut = tmp_packed.ctx_cut_id(f.cur_ctx_fact);
                let fw1 = pack32(f.u_j_lvl as u64, cur_ctx_cut);
                let f_sort_spec = tmp_packed.prem_spec(Some(f.field_sort_fact));
                let open_link_ptr = Self::alloc_open_links(&mut ar, &tmp_packed, &f.open_links);
                let next_ctx_spec = tmp_packed.prem_spec(f.next_ctx_fact);
                let next_ctx_cut = match f.next_ctx_fact {
                    None => 0u64,
                    Some(_) => tmp_packed.ctx_cut_id(f.next_ctx_fact),
                };
                let f_adv_ptr = ar.alloc_even_words(&[
                    fw0,
                    fw1,
                    f_sort_spec,
                    open_link_ptr,
                    next_ctx_spec,
                    next_ctx_cut,
                    0,
                    0,
                ]);
                field_pairs.push((f.field_ty_expr as u64, f_adv_ptr));
            }
            let fields_arr = ar.alloc_pairs(&field_pairs);

            let mut pctx_pairs = Vec::with_capacity(c.param_ctxs.len());
            for pc in &c.param_ctxs {
                let p_spec = tmp_packed.prem_spec(Some(pc.ctx_fact));
                let p_next_cut = tmp_packed.ctx_cut_id(Some(pc.ctx_fact));
                let p_open_link = Self::alloc_open_links(&mut ar, &tmp_packed, &pc.open_links);
                pctx_pairs.push((p_spec, pack32(p_next_cut, p_open_link)));
            }
            let param_ctx_arr = ar.alloc_pairs(&pctx_pairs);

            let res_idx_pairs: Vec<(u64, u64)> =
                c.res_idx_exprs.iter().map(|&e| (0u64, e as u64)).collect();
            let res_idx_arr = ar.alloc_pairs(&res_idx_pairs);

            let rec_field_pairs: Vec<(u64, u64)> = c
                .rec_fields
                .iter()
                .map(|&(k, n_ys)| ((k as u64) | ((n_ys as u64) << 16), 0u64))
                .collect();
            let rec_fields_arr = ar.alloc_pairs(&rec_field_pairs);

            let n_fields_u16 = u16::try_from(c.fields.len()).map_err(|_| {
                ZoleanError::InvalidWitness(format!("custom ctor fields count {} exceeds u16", c.fields.len()))
            })?;
            let n_recs_u16 = u16::try_from(c.rec_fields.len()).map_err(|_| {
                ZoleanError::InvalidWitness(format!(
                    "custom ctor rec_fields count {} exceeds u16",
                    c.rec_fields.len()
                ))
            })?;
            let c_meta = (c.ctor_type_expr as u64)
                | ((n_fields_u16 as u64) << 32)
                | ((n_recs_u16 as u64) << 48);
            let init_ctx_cut = tmp_packed.ctx_cut_id(c.init_ctx_fact);
            let ctor_rec_ptr = ar.alloc_even_words(&[
                c.ctor_id,
                c_meta,
                fields_arr,
                param_ctx_arr,
                init_ctx_cut,
                res_idx_arr,
                rec_fields_arr,
                c.ctor_res_expr as u64,
            ]);
            ctor_info_pairs.push((c.ctor_id, ctor_rec_ptr));
        }
        let ctor_info_arr = ar.alloc_pairs(&ctor_info_pairs);

        let num_ctors_u8 = u8::try_from(self.ctors.len()).map_err(|_| {
            ZoleanError::InvalidWitness(format!(
                "custom inductive constructor count {} exceeds wire limit 255",
                self.ctors.len()
            ))
        })?;
        if self.rec_insts.len() > 4 {
            return Err(ZoleanError::InvalidWitness(format!(
                "custom inductive recursor instantiation count {} exceeds R_23 limit 4",
                self.rec_insts.len()
            )));
        }
        let meta_word = (self.ind_ulst as u64)
            | ((self.ind_num_lparams as u64) << 32)
            | ((self.num_params as u64) << 40)
            | ((self.num_indices as u64) << 48)
            | ((num_ctors_u8 as u64) << 56);
        let ind_meta_ptr = ar.alloc_even_words(&[
            self.ind_id,
            self.rec_id,
            meta_word,
            pack32(param_tys_arr, idx_tys_arr),
            self.res_swar.0,
            self.res_swar.1,
            ctor_info_arr,
            u64::from(self.small_only),
        ]);

        // Allocate `recInstsArr`:
        let mut rec_inst_pairs = Vec::with_capacity(self.rec_insts.len());
        for ri in &self.rec_insts {
            let rr_pairs: Vec<(u64, u64)> = ri.rhs_exprs.iter().map(|&e| (e as u64, 0u64)).collect();
            let rec_rules_arr = ar.alloc_pairs(&rr_pairs);
            let mut minor_aux_pairs = Vec::with_capacity(ri.minor_lifts.len());
            for r_lifts in &ri.minor_lifts {
                let l_pairs: Vec<(u64, u64)> = r_lifts
                    .iter()
                    .map(|&l_opt| (0u64, tmp_packed.prem_spec(l_opt)))
                    .collect();
                let lift_arr = ar.alloc_pairs(&l_pairs);
                minor_aux_pairs.push((0u64, lift_arr));
            }
            let minor_aux_arr = ar.alloc_pairs(&minor_aux_pairs);
            let rec_inst_ptr = ar.alloc_even_words(&[
                pack32(ri.motive_lvl as u64, ri.rec_ulst as u64),
                pack32(ri.rec_type_expr as u64, ri.rec_num_us as u64),
                rec_rules_arr,
                minor_aux_arr,
                0,
                0,
                0,
                0,
            ]);
            rec_inst_pairs.push((0u64, rec_inst_ptr));
        }
        let rec_insts_arr = ar.alloc_pairs(&rec_inst_pairs);

        // Allocate `deltaLeavesArr` (each entry is `(0, leafHashQuadPtr)`):
        let mut delta_leaf_pairs = Vec::with_capacity(self.delta_entries.len());
        for entry in &self.delta_entries {
            let qp = ar.alloc_even_quad(entry.leaf_hash());
            delta_leaf_pairs.push((0u64, qp));
        }
        let delta_leaves_arr = ar.alloc_pairs(&delta_leaf_pairs);
        let delta_count = self.delta_entries.len() as u64;
        let delta_depth = self.delta_entries.len().next_power_of_two().trailing_zeros() as u64;

        // Populate `customHdrPtr` (`14` cells = `28` words at cell `2`):
        let br_w = digest48_to_words(&base_env.env_root);
        let bm = base_env.merkle_root();
        let ind_sort_spec = tmp_packed.prem_spec(Some(self.ind_type_sort_fact));
        let n_bus_ports = self.ext_witness.bus_ports.len() as u64;
        let ch_off = (custom_hdr_ptr as usize) * 2;
        ar.words[ch_off..ch_off + 28].copy_from_slice(&[
            br_w[0],
            br_w[1],
            br_w[2],
            br_w[3],
            br_w[4],
            br_w[5],
            base_env.entries.len() as u64,
            base_env.depth() as u64,
            bm[0],
            bm[1],
            bm[2],
            bm[3],
            gh_w[0],
            gh_w[1],
            gh_w[2],
            gh_w[3],
            gh_w[4],
            gh_w[5],
            tmp_packed.bundle_ptr,
            ext_hdr_ptr,
            ind_meta_ptr,
            pack32(self.ind_type_expr as u64, self.u_res_lvl as u64),
            ind_sort_spec,
            pack32(self.rec_insts.len() as u64, rec_insts_arr),
            delta_depth | (delta_count << 16),
            delta_leaves_arr,
            pack32(n_bus_ports, ext_packed.port_arr),
            0,
        ]);

        let pub_ports = self.public_bus_ports();
        let bus_acc = fold_bus_port_commits(&pub_ports);
        let (pre_root, expected_settled) =
            compute_zolean_roots(&base_env.env_root, bus_acc, &goal_hash48, 2);

        let fuel_limit = 1u64 << 30;
        let exec = prog.execute(23, custom_hdr_ptr, 0, fuel_limit, pre_root, ar.finish())?;
        debug_assert!(
            exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root == expected_settled
        );
        Ok((exec, goal_hash48))
    }
}

/// How many arguments a goal that `R_15` reflects may have (`SemVmBook.reflectMax`).
pub const REFLECT_MAX_ARGS: usize = 12;

/// The header of `R_15: reflect_goal`: `(zl_hdr, n, goal_idx, former)` and [`REFLECT_MAX_ARGS`] hashes.
const REFLECT_HEADER_WORDS: usize = 4 + 4 * REFLECT_MAX_ARGS;

/// A goal `former a_1 ... a_n`, by the constant at its head and the expression hash of each argument.
///
/// It is what a prover asks `R_15: reflect_goal` to check of a certificate's goal, and what a receiver holds: the receiver writes one
/// down from the statement former and the digests it expects, and [`ZoleanCert::verify_reflected`] says whether a certificate
/// proves that goal, every argument being a closed constructor normal form of the environment (Lean
/// `zkLeanSemBook_reflect_built_sound`). Neither walks an argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Reflection {
    /// The constant at the head of the goal, at no universe levels.
    pub former: u64,
    /// The hash of each argument, first to last.
    pub args: Vec<[u64; 4]>,
}

impl Reflection {
    /// The constant and argument hashes of the goal of `wit`.
    pub fn of_goal(wit: &ZoleanWitness) -> Result<Self, ZoleanError> {
        let exprs = wit.certify_exprs(&wit.certify_levels()?)?;
        let mut args = Vec::new();
        let mut at = wit.goal_expr_idx;
        loop {
            match wit.exprs.get(at as usize) {
                Some(&ZoleanExprKind::App(f, a)) => {
                    args.push(exprs[a as usize].expr_hash);
                    at = f;
                }
                Some(&ZoleanExprKind::Const { const_id: former, .. }) => {
                    args.reverse();
                    return Ok(Self { former, args });
                }
                _ => return Err(ZoleanError::InvalidWitness("the goal is not a constant applied to arguments".into())),
            }
        }
    }

    /// The goal's `.zolean` digest (`SemVmBookSound.reflGoalHash`). The head is hashed as a constant that is no constructor.
    pub fn goal_hash(&self) -> BinDigest {
        let head = expr_const_hash(self.former, false);
        expr_hash_to_digest48(self.args.iter().fold(head, |f, &a| expr_app_hash(f, a, false)))
    }

    /// The header `R_15` reads: the last argument's hash first.
    fn header(&self, zl_hdr_ptr: u64, goal_expr_idx: u32) -> Result<[u64; REFLECT_HEADER_WORDS], ZoleanError> {
        if self.args.len() > REFLECT_MAX_ARGS {
            return Err(ZoleanError::InvalidWitness(format!("a reflected goal has at most {REFLECT_MAX_ARGS} arguments")));
        }
        let mut w = [0; REFLECT_HEADER_WORDS];
        w[..4].copy_from_slice(&[zl_hdr_ptr, self.args.len() as u64, u64::from(goal_expr_idx), self.former]);
        for (slot, h) in w[4..].chunks_exact_mut(4).zip(self.args.iter().rev()) {
            slot.copy_from_slice(h);
        }
        Ok(w)
    }
}

/// The hash of constant `id` at no universe levels, a constructor of the environment or not.
pub fn expr_const_hash(id: u64, ctor: bool) -> [u64; 4] {
    let nil = ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]);
    ts12([DOM_EXPR_NODE, 3 | (u64::from(ctor) << 10), id, 0, nil[0], nil[1], nil[2], nil[3]])
}

/// The hash of the application of two closed expressions without universe parameters, a constructor normal form or not.
pub fn expr_app_hash(f: [u64; 4], a: [u64; 4], normal: bool) -> [u64; 4] {
    let p = ts12([f[0], f[1], f[2], f[3], a[0], a[1], a[2], a[3]]);
    ts12([DOM_EXPR_NODE, 4 | (u64::from(normal) << 10), p[0], p[1], p[2], p[3], 0, 0])
}

/// Complete `ZkLeanSemVm` prover witness.
#[derive(Clone, Debug)]
pub struct ZoleanWitness {
    pub levels: Vec<ZoleanLevelKind>,
    pub exprs: Vec<ZoleanExprKind>,
    pub facts: Vec<ZoleanFactStep>,
    pub goal_fact_idx: usize,
    pub goal_expr_idx: u32,
    pub bus_ports: Vec<ZoleanBusWitness>,
    pub nat_env_idx: Option<(usize, [u64; 5])>,
    /// What `R_15: reflect_goal` checks of the goal before the root does, when it is the entry.
    pub reflect: Option<Reflection>,
}

/// Canonical Rust `Level` / `List Level` summary & TurboSHAKE12 hash encoder shared by
/// `ZoleanWitness::certify_levels` and `DagArena::intern_lvl` (matching `SemVmBook.lvlHash`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EncodedLevel {
    pub has_param: bool,
    pub lval: u64,
    pub mword: u64,
    pub kids: u64,
    pub hash256: [u64; 4],
}

pub(crate) fn encode_level_node(
    kind: ZoleanLevelKind,
    get_child: impl Fn(u32) -> Result<(bool, u64, [u64; 4]), ZoleanError>,
) -> Result<EncodedLevel, ZoleanError> {
    let (ltag, ch1, ch2, has_param, lval, hash256) = match kind {
        ZoleanLevelKind::Zero => (
            0u64,
            None,
            None,
            false,
            0u64,
            ts12([DOM_LVL_NODE, 0, 0, 0, 0, 0, 0, 0]),
        ),
        ZoleanLevelKind::Succ(u) => {
            let (hp, lv, h_u) = get_child(u)?;
            let h = ts12([DOM_LVL_NODE, 1, h_u[0], h_u[1], h_u[2], h_u[3], 0, 0]);
            (1, Some(u), None, hp, lv.wrapping_add(1), h)
        }
        ZoleanLevelKind::Max(a, b) => {
            let (hp_a, lv_a, ha) = get_child(a)?;
            let (hp_b, lv_b, hb) = get_child(b)?;
            let p = ts12([ha[0], ha[1], ha[2], ha[3], hb[0], hb[1], hb[2], hb[3]]);
            let h = ts12([DOM_LVL_NODE, 2, p[0], p[1], p[2], p[3], 0, 0]);
            (2, Some(a), Some(b), hp_a || hp_b, lv_a.max(lv_b), h)
        }
        ZoleanLevelKind::Imax(a, b) => {
            let (hp_a, lv_a, ha) = get_child(a)?;
            let (hp_b, lv_b, hb) = get_child(b)?;
            let p = ts12([ha[0], ha[1], ha[2], ha[3], hb[0], hb[1], hb[2], hb[3]]);
            let h = ts12([DOM_LVL_NODE, 3, p[0], p[1], p[2], p[3], 0, 0]);
            let v = if !hp_b && lv_b == 0 { 0 } else { lv_a.max(lv_b) };
            (3, Some(a), Some(b), hp_a || hp_b, v, h)
        }
        ZoleanLevelKind::Param(p) => {
            let h = ts12([DOM_LVL_NODE, 4, p as u64, 0, 0, 0, 0, 0]);
            (4, Some(p), None, true, p as u64, h)
        }
        ZoleanLevelKind::ListNil => (
            5,
            None,
            None,
            false,
            0,
            ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]),
        ),
        ZoleanLevelKind::ListCons(hd, tl) => {
            let (hp_a, _, ha) = get_child(hd)?;
            let (hp_b, lv_b, hb) = get_child(tl)?;
            let p = ts12([ha[0], ha[1], ha[2], ha[3], hb[0], hb[1], hb[2], hb[3]]);
            let h = ts12([DOM_LVL_NODE, 6, p[0], p[1], p[2], p[3], 0, 0]);
            (6, Some(hd), Some(tl), hp_a || hp_b, lv_b.wrapping_add(1), h)
        }
    };
    let mword = ltag | (u64::from(has_param) << 8) | (lval << 16);
    let kids = pack32(ch1.unwrap_or(0) as u64, ch2.unwrap_or(0) as u64);
    Ok(EncodedLevel { has_param, lval, mword, kids, hash256 })
}

/// Child expression summary input to [`encode_expr_node`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct ChildExprSummary {
    pub bvar_range: u16,
    pub fvb: u32,
    pub has_fvar: bool,
    pub has_lparam: bool,
    pub is_ctor_nf: bool,
    pub hash256: [u64; 4],
}

/// Canonical Rust `Expr` summary & TurboSHAKE12 hash encoder shared by `ZoleanWitness::certify_exprs`
/// and `DagArena::intern_expr` (matching `SemVmBook.exprHash` bit-for-bit).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct EncodedExpr {
    pub bvar_range: u16,
    pub fvb: u32,
    pub has_fvar: bool,
    pub has_lparam: bool,
    pub is_ctor_nf: bool,
    pub mword: u64,
    pub d1: u64,
    pub kids: u64,
    pub aux: u64,
    pub hash256: [u64; 4],
}

pub(crate) fn encode_expr_node(
    kind: ZoleanExprKind,
    get_lvl: impl Fn(u32) -> Result<(bool, u64, [u64; 4]), ZoleanError>,
    get_expr: impl Fn(u32) -> Result<ChildExprSummary, ZoleanError>,
) -> Result<EncodedExpr, ZoleanError> {
    match kind {
        ZoleanExprKind::Bvar(i) => {
            let rng = (i.wrapping_add(1) & 0xFFFF) as u16;
            let mword = (rng as u64) << 16;
            let hash256 = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, i, 0, 0, 0, 0, 0]);
            Ok(EncodedExpr {
                bvar_range: rng,
                fvb: 0,
                has_fvar: false,
                has_lparam: false,
                is_ctor_nf: false,
                mword,
                d1: i,
                kids: 0,
                aux: 0,
                hash256,
            })
        }
        ZoleanExprKind::Fvar(x) => {
            let fvb = (x.wrapping_add(1) & 0xFFFF_FFFF) as u32;
            let mword = 1 | (1 << 8) | ((fvb as u64) << 32);
            let hash256 = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, x, 0, 0, 0, 0, 0]);
            Ok(EncodedExpr {
                bvar_range: 0,
                fvb,
                has_fvar: true,
                has_lparam: false,
                is_ctor_nf: false,
                mword,
                d1: x,
                kids: 0,
                aux: 0,
                hash256,
            })
        }
        ZoleanExprKind::Sort(u) => {
            let (hp, _, lh) = get_lvl(u)?;
            let mword = 2 | (u64::from(hp) << 9);
            let aux = (u as u64) << 32;
            let hash256 = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, lh[0], lh[1], lh[2], lh[3], 0, 0]);
            Ok(EncodedExpr {
                bvar_range: 0,
                fvb: 0,
                has_fvar: false,
                has_lparam: hp,
                is_ctor_nf: false,
                mword,
                d1: 0,
                kids: 0,
                aux,
                hash256,
            })
        }
        ZoleanExprKind::Const { const_id, ulst, is_ctor_nf, .. } => {
            let (hp, lval, lh) = get_lvl(ulst)?;
            let mword = 3 | (u64::from(hp) << 9) | (u64::from(is_ctor_nf) << 10);
            let aux = (ulst as u64) << 32;
            let hash256 = ts12([
                DOM_EXPR_NODE,
                mword & 0xFFFF_FFFF,
                const_id,
                lval,
                lh[0],
                lh[1],
                lh[2],
                lh[3],
            ]);
            Ok(EncodedExpr {
                bvar_range: 0,
                fvb: 0,
                has_fvar: false,
                has_lparam: hp,
                is_ctor_nf,
                mword,
                d1: const_id,
                kids: 0,
                aux,
                hash256,
            })
        }
        ZoleanExprKind::LitNat(n) => {
            let mword = 8u64;
            let hash256 = ts12([DOM_EXPR_NODE, mword, n, 0, 0, 0, 0, 0]);
            Ok(EncodedExpr {
                bvar_range: 0,
                fvb: 0,
                has_fvar: false,
                has_lparam: false,
                is_ctor_nf: false,
                mword,
                d1: n,
                kids: 0,
                aux: 0,
                hash256,
            })
        }
        ZoleanExprKind::OpaqueSubterm {
            has_fvar,
            has_lparam,
            is_ctor_nf,
            bvar_range,
            fvb,
            expr_hash,
            ..
        } => {
            let mword = 10
                | (u64::from(has_fvar) << 8)
                | (u64::from(has_lparam) << 9)
                | (u64::from(is_ctor_nf) << 10)
                | ((bvar_range as u64) << 16)
                | ((fvb as u64) << 32);
            Ok(EncodedExpr {
                bvar_range,
                fvb,
                has_fvar,
                has_lparam,
                is_ctor_nf,
                mword,
                d1: 0,
                kids: 0,
                aux: 0,
                hash256: expr_hash,
            })
        }
        ZoleanExprKind::App(f, a) | ZoleanExprKind::Lam(f, a) | ZoleanExprKind::ForallE(f, a) => {
            let etag = match kind {
                ZoleanExprKind::App(..) => 4u64,
                ZoleanExprKind::Lam(..) => 5u64,
                _ => 6u64,
            };
            let c1 = get_expr(f)?;
            let c2 = get_expr(a)?;
            let rng = if etag == 4 {
                c1.bvar_range.max(c2.bvar_range)
            } else {
                c1.bvar_range.max(c2.bvar_range.saturating_sub(1))
            };
            let fvb = c1.fvb.max(c2.fvb);
            let fv = c1.has_fvar || c2.has_fvar;
            let lp = c1.has_lparam || c2.has_lparam;
            let nf = etag == 4 && c1.is_ctor_nf && c2.is_ctor_nf;
            let mword = etag
                | (u64::from(fv) << 8)
                | (u64::from(lp) << 9)
                | (u64::from(nf) << 10)
                | ((rng as u64) << 16)
                | ((fvb as u64) << 32);
            let kids = pack32(f as u64, a as u64);
            let p12 = ts12([
                c1.hash256[0],
                c1.hash256[1],
                c1.hash256[2],
                c1.hash256[3],
                c2.hash256[0],
                c2.hash256[1],
                c2.hash256[2],
                c2.hash256[3],
            ]);
            let hash256 = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, p12[0], p12[1], p12[2], p12[3], 0, 0]);
            Ok(EncodedExpr {
                bvar_range: rng,
                fvb,
                has_fvar: fv,
                has_lparam: lp,
                is_ctor_nf: nf,
                mword,
                d1: 0,
                kids,
                aux: 0,
                hash256,
            })
        }
        ZoleanExprKind::LetE(t, v, b) => {
            let c1 = get_expr(t)?;
            let c2 = get_expr(v)?;
            let c3 = get_expr(b)?;
            let rng = c1.bvar_range.max(c2.bvar_range).max(c3.bvar_range.saturating_sub(1));
            let fvb = c1.fvb.max(c2.fvb).max(c3.fvb);
            let fv = c1.has_fvar || c2.has_fvar || c3.has_fvar;
            let lp = c1.has_lparam || c2.has_lparam || c3.has_lparam;
            let mword = 7
                | (u64::from(fv) << 8)
                | (u64::from(lp) << 9)
                | ((rng as u64) << 16)
                | ((fvb as u64) << 32);
            let kids = pack32(t as u64, v as u64);
            let aux = b as u64;
            let p12 = ts12([
                c1.hash256[0],
                c1.hash256[1],
                c1.hash256[2],
                c1.hash256[3],
                c2.hash256[0],
                c2.hash256[1],
                c2.hash256[2],
                c2.hash256[3],
            ]);
            let p123 = ts12([
                p12[0],
                p12[1],
                p12[2],
                p12[3],
                c3.hash256[0],
                c3.hash256[1],
                c3.hash256[2],
                c3.hash256[3],
            ]);
            let hash256 = ts12([DOM_EXPR_NODE, mword & 0xFFFF_FFFF, p123[0], p123[1], p123[2], p123[3], 0, 0]);
            Ok(EncodedExpr {
                bvar_range: rng,
                fvb,
                has_fvar: fv,
                has_lparam: lp,
                is_ctor_nf: false,
                mword,
                d1: 0,
                kids,
                aux,
                hash256,
            })
        }
        ZoleanExprKind::Proj { struct_id, field_idx, expr } => {
            let c1 = get_expr(expr)?;
            let mword = 9
                | (u64::from(c1.has_fvar) << 8)
                | (u64::from(c1.has_lparam) << 9)
                | ((c1.bvar_range as u64) << 16)
                | ((c1.fvb as u64) << 32);
            let kids = expr as u64;
            let aux = field_idx << 32;
            let hash256 = ts12([
                DOM_EXPR_NODE,
                mword & 0xFFFF_FFFF,
                struct_id,
                field_idx,
                c1.hash256[0],
                c1.hash256[1],
                c1.hash256[2],
                c1.hash256[3],
            ]);
            Ok(EncodedExpr {
                bvar_range: c1.bvar_range,
                fvb: c1.fvb,
                has_fvar: c1.has_fvar,
                has_lparam: c1.has_lparam,
                is_ctor_nf: false,
                mword,
                d1: struct_id,
                kids,
                aux,
                hash256,
            })
        }
    }
}

impl ZoleanWitness {
    /// Compute the canonical 48-byte `goal_expr_hash` of this witness.
    pub fn compute_goal_hash(&self) -> Result<BinDigest, ZoleanError> {
        let lvls = self.certify_levels()?;
        let exprs = self.certify_exprs(&lvls)?;
        let ge = exprs
            .get(self.goal_expr_idx as usize)
            .ok_or_else(|| ZoleanError::InvalidWitness("goal_expr_idx out of bounds".into()))?;
        Ok(expr_hash_to_digest48(ge.expr_hash))
    }

    fn certify_levels(&self) -> Result<Vec<CertLevel>, ZoleanError> {
        #[cfg(feature = "lean-native")]
        { native::levels(self) }
        #[cfg(not(feature = "lean-native"))]
        { self.certify_levels_rust() }
    }

    #[cfg(any(test, not(feature = "lean-native")))]
    fn certify_levels_rust(&self) -> Result<Vec<CertLevel>, ZoleanError> {
        let mut out: Vec<CertLevel> = Vec::with_capacity(self.levels.len());
        for &k in &self.levels {
            let enc = encode_level_node(k, |u| {
                let prev = out
                    .get(u as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("level child out of bounds/order".into()))?;
                Ok((prev.has_param != 0, prev.lval, prev.hash))
            })?;
            out.push(CertLevel {
                mword: enc.mword,
                kids: enc.kids,
                lval: enc.lval,
                has_param: u64::from(enc.has_param),
                hash: enc.hash256,
            });
        }
        Ok(out)
    }

    fn certify_exprs(&self, lvls: &[CertLevel]) -> Result<Vec<CertExpr>, ZoleanError> {
        #[cfg(feature = "lean-native")]
        { native::exprs(self, lvls) }
        #[cfg(not(feature = "lean-native"))]
        { self.certify_exprs_rust(lvls) }
    }

    #[cfg(any(test, not(feature = "lean-native")))]
    fn certify_exprs_rust(&self, lvls: &[CertLevel]) -> Result<Vec<CertExpr>, ZoleanError> {
        let mut out: Vec<CertExpr> = Vec::with_capacity(self.exprs.len());
        for &k in &self.exprs {
            // R_6 stores the successor. Check the original word before adding one.
            if matches!(k, ZoleanExprKind::Bvar(i) if i >= u64::from(u16::MAX))
                || matches!(k, ZoleanExprKind::Fvar(i) if i >= u64::from(u32::MAX))
            {
                return Err(ZoleanError::InvalidWitness("variable index exceeds R_6 summary width".into()));
            }
            let enc = encode_expr_node(
                k,
                |u| {
                    let lu = lvls
                        .get(u as usize)
                        .ok_or_else(|| ZoleanError::InvalidWitness("expr level handle out of bounds".into()))?;
                    Ok((lu.has_param != 0, lu.lval, lu.hash))
                },
                |child| {
                    let c = out
                        .get(child as usize)
                        .ok_or_else(|| ZoleanError::InvalidWitness("expr child handle out of bounds/order".into()))?;
                    Ok(ChildExprSummary {
                        bvar_range: ((c.mword >> 16) & 0xFFFF) as u16,
                        fvb: (c.mword >> 32) as u32,
                        has_fvar: ((c.mword >> 8) & 1) != 0,
                        has_lparam: ((c.mword >> 9) & 1) != 0,
                        is_ctor_nf: ((c.mword >> 10) & 1) != 0,
                        hash256: c.expr_hash,
                    })
                },
            )?;
            out.push(CertExpr {
                mword: enc.mword,
                d1: enc.d1,
                kids: enc.kids,
                aux: enc.aux,
                expr_hash: enc.hash256,
            });
        }
        Ok(out)
    }

    /// Build the `sem_vm` arena and execute `zklean_semvm.sembook` natively (`R_0` or `R_15`).
    /// A run the book refuses is `Err(ExecutionTrapped)`.
    pub fn execute(&self, env: &HolographicEnv) -> Result<(SemExecution, BinDigest), ZoleanError> {
        let (exec, goal_hash48) = self.execute_on(zklean_semvm_program(), env)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(ZoleanError::ExecutionTrapped(exec.statement.outcome));
        }
        Ok((exec, goal_hash48))
    }

    /// Build the `sem_vm` arena and run it on `prog`, returning the execution whatever its
    /// outcome. For looking at a refused run, or at this witness under another build of the book.
    fn pack_into(
        &self,
        env: &HolographicEnv,
        ar: &mut ArenaBuilder,
    ) -> Result<(u64, Option<u64>, BinDigest), ZoleanError> {
        let zl_hdr_ptr = ar.alloc_even_words(&[0u64; 16]);
        let ref_ptr_pre = self.reflect.as_ref().map(|_| ar.alloc_even_words(&[0u64; REFLECT_HEADER_WORDS]));
        if self.reflect.is_none() && self.goal_fact_idx >= self.facts.len() {
            return Err(ZoleanError::InvalidWitness("goal fact out of bounds".into()));
        }
        let packed = self.pack_bundle_into_arena(env, ar, &[])?;
        let goal_hash48 = packed.goal_hash48;

        let er_w = digest48_to_words(&env.env_root);
        let gh_w = digest48_to_words(&goal_hash48);
        let goal_spec_ptr = packed.prem_spec(Some(self.goal_fact_idx));
        let zh_off = (zl_hdr_ptr as usize) * 2;
        ar.words[zh_off..zh_off + 16].copy_from_slice(&[
            er_w[0],
            er_w[1],
            er_w[2],
            er_w[3],
            er_w[4],
            er_w[5],
            env.entries.len() as u64,
            packed.bundle_ptr,
            gh_w[0],
            gh_w[1],
            gh_w[2],
            gh_w[3],
            gh_w[4],
            gh_w[5],
            goal_spec_ptr,
            packed.open_adv_ptr,
        ]);
        Ok((zl_hdr_ptr, ref_ptr_pre, goal_hash48))
    }

    pub fn execute_on(
        &self,
        prog: &SemVmProgram,
        env: &HolographicEnv,
    ) -> Result<(SemExecution, BinDigest), ZoleanError> {
        let mut ar = ArenaBuilder::new();
        let (zl_hdr_ptr, ref_ptr_pre, goal_hash48) = self.pack_into(env, &mut ar)?;

        let (entry_reg, arg0, mode_flag) = match (&self.reflect, ref_ptr_pre) {
            (Some(reflection), Some(ref_ptr)) => {
                let at = (ref_ptr as usize) * 2;
                ar.words[at..at + REFLECT_HEADER_WORDS]
                    .copy_from_slice(&reflection.header(zl_hdr_ptr, self.goal_expr_idx)?);
                (15u64, ref_ptr, 1u64)
            }
            _ => (0u64, zl_hdr_ptr, 0u64),
        };

        let pub_ports: Vec<ZoleanBusPort> = self.bus_ports.iter().map(ZoleanBusWitness::to_public).collect();
        let bus_acc = fold_bus_port_commits(&pub_ports);
        let (pre_root, expected_settled) =
            compute_zolean_roots(&env.env_root, bus_acc, &goal_hash48, mode_flag);

        let fuel_limit = 1u64 << 30;
        let exec = prog.execute(entry_reg, arg0, 0, fuel_limit, pre_root, ar.finish())?;
        debug_assert!(
            exec.statement.outcome != SemOutcome::Ok || exec.statement.settled_root == expected_settled
        );
        Ok((exec, goal_hash48))
    }

    /// The heap of a program that has the kernel's regions and data of its own: `front` from the cell 2 on, then this witness. Returns the cell of the header that `R_0` reads.
    pub fn arena_behind(&self, env: &HolographicEnv, front: &[u64]) -> Result<(Vec<u64>, u64), ZoleanError> {
        if self.reflect.is_some() {
            return Err(ZoleanError::InvalidWitness("a reflected goal is no part of another program".into()));
        }
        let mut ar = ArenaBuilder::new();
        let mut front = front.to_vec();
        front.resize(front.len().next_multiple_of(4), 0);
        ar.alloc_even_words(&front);
        let (header, _, _) = self.pack_into(env, &mut ar)?;
        Ok((ar.finish(), header))
    }

    fn pack_bundle_into_arena(
        &self,
        env: &HolographicEnv,
        ar: &mut ArenaBuilder,
        extra_fact_refs: &[usize],
    ) -> Result<PackedZkLeanBundle, ZoleanError> {
        // The root reads four disjoint 16-bit lanes. Never let a large
        // table silently carry into another field or truncate its high bits.
        let counts = bundle_counts([self.levels.len(), self.exprs.len(), 0, self.bus_ports.len()])?;
        let lvls = self.certify_levels()?;
        let exprs = self.certify_exprs(&lvls)?;
        if exprs.is_empty() {
            return Err(ZoleanError::InvalidWitness("expr table must be non-empty".into()));
        }
        let ge = exprs
            .get(self.goal_expr_idx as usize)
            .ok_or_else(|| ZoleanError::InvalidWitness("goal_expr_idx out of bounds".into()))?;
        let goal_hash48 = expr_hash_to_digest48(ge.expr_hash);

        // Determine fanout of every fact step; any step with fanout >= 2, `cls == 2` (`CTX`), or
        // `force_cut` goes into `cutRoot` (`mode = 1`), while `fanout == 1` steps run as direct
        // `mode = 0` `SP.call`s (0 Merkle hashes!).
        let nf = self.facts.len();
        let mut fanout = vec![0usize; nf];
        if self.goal_fact_idx < nf {
            fanout[self.goal_fact_idx] += 1;
        }
        for &fi in extra_fact_refs {
            *fanout.get_mut(fi).ok_or_else(|| ZoleanError::InvalidWitness("external premise out of bounds".into()))? += 1;
        }
        for f in &self.facts {
            for p in f.referenced_premises() {
                *fanout.get_mut(p).ok_or_else(|| ZoleanError::InvalidWitness("premise out of bounds".into()))? += 1;
            }
        }
        let mut cut_slot_of: Vec<Option<usize>> = vec![None; nf];
        let mut cut_fact_indices: Vec<usize> = Vec::new();
        for (i, f) in self.facts.iter().enumerate() {
            if f.cls == 2 || f.cls == 6 || f.force_cut || fanout[i] >= 2 {
                cut_slot_of[i] = Some(cut_fact_indices.len());
                cut_fact_indices.push(i);
            }
        }
        let counts_word = counts | bundle_counts([0, 0, cut_fact_indices.len(), 0])?;
        // Remap `CTX` (`cls == 2`) and `IS` (`cls == 6`) handles to their unique `cut_idx`!
        let map_ctx = |g: u32| -> u32 {
            if g == EMPTY_CTX_SENTINEL {
                EMPTY_CTX_SENTINEL
            } else if let Some(Some(ci)) = cut_slot_of.get(g as usize) {
                *ci as u32
            } else {
                g
            }
        };
        let fact_words: Vec<[u64; 4]> = self
            .facts
            .iter()
            .enumerate()
            .map(|(i, f)| {
                let fw0 = (f.cls as u64)
                    | ((f.n3_or_cut as u64) << 8)
                    | ((f.op_tag as u64) << 24)
                    | ((f.rank as u64) << 32);
                let g_mapped = if f.cls == 6 {
                    cut_slot_of[i].expect("IS in cutRoot") as u32
                } else {
                    map_ctx(f.g_ctx)
                };
                let c_mapped = if f.cls == 2 {
                    cut_slot_of[i].expect("CTX in cutRoot") as u32
                } else {
                    f.c_field
                };
                let fw1 = pack32(g_mapped as u64, c_mapped as u64);
                let fw2 = pack32(f.a_expr as u64, f.b_expr as u64);
                let fw3 = pack32(f.f3_lo as u64, f.f3_hi as u64);
                [fw0, fw1, fw2, fw3]
            })
            .collect();

        let port_leaves: Vec<[u64; 4]> = self
            .bus_ports
            .iter()
            .enumerate()
            .map(|(slot, p)| {
                let dir_slot = p.direction.bit() | ((slot as u64) << 1);
                ts12([
                    DOM_DRGLINK_B,
                    dir_slot,
                    p.schema,
                    p.payload_words[0],
                    p.payload_words[1],
                    p.payload_words[2],
                    p.payload_words[3],
                    0,
                ])
            })
            .collect();
        let port_tree = MerkleTable::build(&port_leaves);

        // Pre-allocate `bundlePtr` (12 cells = 24 words at an even cell):
        let bundle_ptr = ar.alloc_even_words(&[0u64; 24]);
        // Single shared 1-cell `open_entry` advice `(bundlePtr, 0)` used by legacy advice fields:
        let open_adv_ptr = ar.alloc_pair(bundle_ptr, 0);

        // Allocate `PointerLinkCo`-pinned certified tables (`lvlCertArr`, `exprCertArr`, `cutCertArr`):
        let mut lvl_cert_elems = Vec::with_capacity(lvls.len());
        for cl in &lvls {
            let dp = ar.alloc_even_words(&[
                cl.mword,
                0,
                cl.kids,
                0,
                cl.hash[0],
                cl.hash[1],
                cl.hash[2],
                cl.hash[3],
            ]);
            lvl_cert_elems.push((0u64, dp));
        }
        let lvl_cert_arr = ar.alloc_pairs(&lvl_cert_elems);

        let mut expr_cert_elems = Vec::with_capacity(exprs.len());
        for ce in &exprs {
            let dp = ar.alloc_even_words(&[
                ce.mword,
                ce.d1,
                ce.kids,
                ce.aux,
                ce.expr_hash[0],
                ce.expr_hash[1],
                ce.expr_hash[2],
                ce.expr_hash[3],
            ]);
            expr_cert_elems.push((0u64, dp));
        }
        let expr_cert_arr = ar.alloc_pairs(&expr_cert_elems);

        let mut cut_cert_elems = Vec::with_capacity(cut_fact_indices.len());
        for &fi in &cut_fact_indices {
            let fp = ar.alloc_even_quad(fact_words[fi]);
            cut_cert_elems.push((0u64, fp));
        }
        let cut_cert_arr = ar.alloc_pairs(&cut_cert_elems);

        // The row index lives in the rule. Every present lookup uses the
        // same bundle pointer, regardless of which row it selects.
        let advice = |present: bool| if present { open_adv_ptr } else { 0 };

        // 1. Build `lvlArr` items (`R_5: check_lvl`):
        let mut lvl_elems = Vec::with_capacity(lvls.len());
        for (i, cl) in lvls.iter().enumerate() {
            use ZoleanLevelKind::*;
            let (c1_adv, c2_adv) = match self.levels[i] {
                Zero | Param(_) | ListNil => (0, 0),
                Succ(_) => (open_adv_ptr, 0),
                Max(..) | Imax(..) | ListCons(..) => (open_adv_ptr, open_adv_ptr),
            };
            let item_ptr = ar.alloc_even_words(&[
                pack32(i as u64, cl.mword),
                cl.kids,
                c1_adv,
                c2_adv,
            ]);
            lvl_elems.push((5u64, item_ptr));
        }
        let lvl_arr = ar.alloc_pairs(&lvl_elems);

        // Source tables are immutable during one bundle. Reuse only read-only
        // advice, never mutable verifier scratch or paths across environments.
        let mut env_paths = HashMap::new();
        let mut port_paths = HashMap::new();
        let mut env_path = |ar: &mut ArenaBuilder, idx: usize| -> Result<u64, ZoleanError> {
            if idx >= env.entries.len() {
                return Err(ZoleanError::InvalidWitness("environment handle out of bounds".into()));
            }
            Ok(*env_paths.entry(idx).or_insert_with(|| ar.alloc_merkle_path(&env.path(idx))))
        };
        let quad = |ar: &mut ArenaBuilder, words: [u64; 4]| ar.intern_quad(words);

        // 2. Build `exprArr` items (`R_6: check_expr_leaf` & `R_7: check_expr_node`):
        let mut expr_elems = Vec::with_capacity(exprs.len());
        for (i, ce) in exprs.iter().enumerate() {
            use ZoleanExprKind::*;
            let kind = self.exprs[i];
            if !matches!(kind, App(..) | Lam(..) | ForallE(..) | LetE(..) | Proj { .. }) {
                let (lvl_adv, env_idx, env_path_ptr, env_hdr_ptr) = match kind {
                    Sort(_) => (open_adv_ptr, 0, 0, 0),
                    Const { is_ctor_nf, ctor_env_idx, .. } => {
                        if is_ctor_nf {
                            let ei = ctor_env_idx.ok_or_else(|| {
                                ZoleanError::InvalidWitness("is_ctor_nf const missing ctor_env_idx".into())
                            })?;
                            let pp = env_path(ar, ei)?;
                            let raw_h = match env.entries[ei] {
                                ZoleanEnvEntry::DeclTyping { raw_hash, .. } => raw_hash,
                                _ => [0; 4],
                            };
                            let hp = quad(ar, raw_h);
                            (open_adv_ptr, ei as u64, pp, hp)
                        } else {
                            (open_adv_ptr, 0, 0, 0)
                        }
                    }
                    ZoleanExprKind::OpaqueSubterm { expr_hash, env_idx, .. } => {
                        let pp = env_path(ar, env_idx)?;
                        let hp = quad(ar, expr_hash);
                        (0, env_idx as u64, pp, hp)
                    }
                    _ => (0, 0, 0, 0),
                };
                let item_ptr = ar.alloc_even_words(&[
                    i as u64,
                    ce.mword,
                    ce.d1,
                    ce.aux,
                    lvl_adv,
                    env_path_ptr,
                    env_idx,
                    env_hdr_ptr,
                ]);
                expr_elems.push((6u64, item_ptr));
            } else {
                let c1_adv = open_adv_ptr;
                let c2_adv = advice(!matches!(kind, Proj { .. }));
                let c3_adv = advice(matches!(kind, LetE(..)));
                let item_ptr = ar.alloc_even_words(&[
                    i as u64,
                    ce.mword,
                    ce.d1,
                    ce.kids,
                    ce.aux,
                    c1_adv,
                    c2_adv,
                    c3_adv,
                ]);
                expr_elems.push((7u64, item_ptr));
            }
        }
        let expr_arr = ar.alloc_pairs(&expr_elems);

        // 3. Build `portArr` items:
        let mut port_elems = Vec::with_capacity(self.bus_ports.len());
        for (slot, p) in self.bus_ports.iter().enumerate() {
            let dir_slot = p.direction.bit() | ((slot as u64) << 1);
            let c48 = digest48_to_words(&p.commit48());
            let p_ptr = ar.alloc_even_words(&[
                dir_slot,
                p.schema,
                c48[4],
                c48[5],
                p.payload_words[0],
                p.payload_words[1],
                p.payload_words[2],
                p.payload_words[3],
                p.salt[0],
                p.salt[1],
                p.salt[2],
                p.salt[3],
            ]);
            port_elems.push((0u64, p_ptr));
        }
        let port_arr = ar.alloc_pairs(&port_elems);

        // 4. Build fact rule advice blocks (`R_8..R_11, R_14`) and `premSpecPtr`s in bottom-up order!
        let mut cut_prem_spec_cache: Vec<u64> = vec![0; cut_fact_indices.len()];
        for cut_idx in 0..cut_fact_indices.len() {
            let hdr = 1u64 | ((cut_idx as u64) << 8); // `mode = 1` (`cutCertArr` lookup!)
            cut_prem_spec_cache[cut_idx] = ar.alloc_pair(hdr, 0);
        }

        let mut fact_reg_and_adv: Vec<(u64, u64)> = vec![(0, 0); nf];
        let mut direct_prem_spec: Vec<u64> = vec![0; nf];
        for i in 0..nf {
            if cut_slot_of[i].is_none() {
                direct_prem_spec[i] = ar.alloc_pair(0, 0);
            }
        }
        let prem_spec_of = |p_opt: Option<usize>| -> Result<u64, ZoleanError> {
            let Some(pi) = p_opt else { return Ok(0) };
            match cut_slot_of.get(pi) {
                Some(Some(ci)) => Ok(cut_prem_spec_cache[*ci]),
                Some(None) => Ok(direct_prem_spec[pi]),
                None => Err(ZoleanError::InvalidWitness("premise handle out of bounds".into())),
            }
        };

        for (i, f) in self.facts.iter().enumerate() {
            let fw = fact_words[i];
            let (reg_id, adv_ptr) = match &f.rule {
                ZoleanFactRule::CiteEnv { sub, decl_kind, env_idx, raw_hash, poly_prem } => {
                    let hdr = (*sub as u64) | ((*decl_kind as u64) << 8);
                    let env_pp = env_path(ar, *env_idx)?;
                    let raw_hp = quad(ar, *raw_hash);
                    let poly_src_adv = advice(poly_prem.is_some());
                    let ctor_adv = advice(*sub == 2);
                    let ptr = ar.alloc_even_words(&[
                        hdr,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(*poly_prem)?,
                        open_adv_ptr,
                        open_adv_ptr,
                        *env_idx as u64,
                        env_pp,
                        raw_hp,
                        open_adv_ptr,
                        poly_src_adv,
                        ctor_adv,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::CiteEnvCanon { sub, decl_kind, env_idx, raw_hash, canon_ulst } => {
                    let hdr = (*sub as u64)
                        | ((*decl_kind as u64) << 8)
                        | (((*canon_ulst as u64) + 1) << 16);
                    let env_pp = env_path(ar, *env_idx)?;
                    let raw_hp = quad(ar, *raw_hash);
                    let ctor_adv = advice(*sub == 2);
                    let ptr = ar.alloc_even_words(&[
                        hdr,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        0,
                        open_adv_ptr,
                        open_adv_ptr,
                        *env_idx as u64,
                        env_pp,
                        raw_hp,
                        open_adv_ptr,
                        0,
                        ctor_adv,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::BusImportHyp { port_idx, schema } => {
                    let hdr = 3u64 | (*schema << 16);
                    if *port_idx >= self.bus_ports.len() {
                        return Err(ZoleanError::InvalidWitness("port handle out of bounds".into()));
                    }
                    let port_pp = *port_paths.entry(*port_idx)
                        .or_insert_with(|| ar.alloc_merkle_path(&port_tree.path(*port_idx)));
                    let ptr = ar.alloc_even_words(&[
                        hdr,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        0,
                        0,
                        open_adv_ptr,
                        *port_idx as u64,
                        port_pp,
                        0,
                        0,
                        0,
                        0,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::CtxNil => {
                    let ptr = ar.alloc_even_words(&[4u64, fw[0], fw[1], fw[2], fw[3], 0, 0, 0, 0, 0, 0, 0, 0, 0]);
                    (8u64, ptr)
                }
                ZoleanFactRule::CtxDecl { parent_fact } => {
                    let ptr = ar.alloc_even_words(&[
                        5u64,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(Some(*parent_fact))?,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::MemHere { ctx_fact } => {
                    let ptr = ar.alloc_even_words(&[
                        6u64,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(Some(*ctx_fact))?,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::MemThere { ctx_fact, prev_mem } => {
                    let ptr = ar.alloc_even_words(&[
                        7u64,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(Some(*ctx_fact))?,
                        prem_spec_of(Some(*prev_mem))?,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                        0,
                    ]);
                    (8u64, ptr)
                }
                ZoleanFactRule::EqStruct { sub, p1, p2 } => {
                    let ptr = ar.alloc_even_words(&[
                        *sub as u64,
                        fw[0],
                        fw[1],
                        fw[2],
                        prem_spec_of(*p1)?,
                        prem_spec_of(*p2)?,
                    ]);
                    (9u64, ptr)
                }
                ZoleanFactRule::CongSubstApp {
                    sub,
                    lift_on_inst_eq,
                    p1,
                    p2,
                    p3,
                    e1: _,
                    e2,
                    e3,
                    l1,
                    l2,
                } => {
                    let hdr = (*sub as u64) | (u64::from(*lift_on_inst_eq) << 8);
                    let e1_adv = open_adv_ptr;
                    let e2_adv = advice(e2.is_some());
                    let e3_adv = advice(e3.is_some());
                    let l1_adv = advice(l1.is_some());
                    let l2_adv = advice(l2.is_some());
                    let ptr = ar.alloc_even_words(&[
                        hdr,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(*p1)?,
                        prem_spec_of(*p2)?,
                        prem_spec_of(*p3)?,
                        e1_adv,
                        e2_adv,
                        e3_adv,
                        l1_adv,
                        l2_adv,
                        0,
                    ]);
                    (10u64, ptr)
                }
                ZoleanFactRule::BindIota {
                    sub,
                    prems,
                    step_arg_expr,
                    e1,
                    e2,
                    e3,
                    l_or_e4,
                    imax_lvl: _,
                } => {
                    let e1_adv = advice(e1.is_some());
                    let e2_adv = advice(e2.is_some());
                    let e3_adv = advice(e3.is_some());
                    let l_adv = advice(l_or_e4.is_some());
                    let p3_word = if *sub == 11 {
                        step_arg_expr.unwrap_or(0) as u64
                    } else {
                        prem_spec_of(prems[2])?
                    };
                    let ptr = ar.alloc_even_words(&[
                        *sub as u64,
                        fw[0],
                        fw[1],
                        fw[2],
                        fw[3],
                        prem_spec_of(prems[0])?,
                        prem_spec_of(prems[1])?,
                        p3_word,
                        prem_spec_of(prems[3])?,
                        prem_spec_of(prems[4])?,
                        e1_adv,
                        e2_adv,
                        e3_adv,
                        l_adv,
                        prem_spec_of(prems[5])?,
                        prem_spec_of(prems[6])?,
                    ]);
                    (11u64, ptr)
                }
                ZoleanFactRule::NatArith { is_mul, lhs_ty } => {
                    let hdr = u64::from(*is_mul);
                    let ptr = ar.alloc_even_words(&[
                        hdr,
                        fw[0],
                        fw[1],
                        fw[2],
                        // lhs, rhs, a, b, nested application, function, universe list
                        open_adv_ptr,
                        open_adv_ptr,
                        open_adv_ptr,
                        open_adv_ptr,
                        open_adv_ptr,
                        open_adv_ptr,
                        open_adv_ptr,
                        prem_spec_of(*lhs_ty)?,
                    ]);
                    (14u64, ptr)
                }
            };
            fact_reg_and_adv[i] = (reg_id, adv_ptr);
            if cut_slot_of[i].is_none() {
                let c = direct_prem_spec[i] as usize;
                ar.words[2 * c] = reg_id << 8; // `mode = 0` (direct `SP.call`!)
                ar.words[2 * c + 1] = adv_ptr;
            }
        }

        let cut_elems: Vec<(u64, u64)> = cut_fact_indices
            .iter()
            .map(|&fi| fact_reg_and_adv[fi])
            .collect();
        let cut_arr = ar.alloc_pairs(&cut_elems);
        let arrs_ptr = ar.alloc_pairs(&[(lvl_arr, expr_arr), (cut_arr, port_arr)]);

        let nat_ids_ptr = match self.nat_env_idx {
            None => 0,
            Some((ei, [nat_id, zero_id, succ_id, add_id, mul_id])) => {
                let pp = env_path(ar, ei)?;
                let info_ptr = ar.alloc_pair(ei as u64, pp);
                ar.alloc_pairs(&[(nat_id, zero_id), (succ_id, add_id), (mul_id, info_ptr)])
            }
        };

        // Populate `bundlePtr` words:
        let depths_word = (env.depth() as u64)
            | ((tree_depth(lvls.len())) << 8)
            | ((tree_depth(exprs.len())) << 16)
            | ((tree_depth(cut_fact_indices.len())) << 24)
            | ((port_tree.depth as u64) << 32);
        let bw_off = (bundle_ptr as usize) * 2;
        let em = env.merkle_root();
        ar.words[bw_off..bw_off + 4].copy_from_slice(&em);
        ar.words[bw_off + 4] = lvl_cert_arr;
        ar.words[bw_off + 5] = expr_cert_arr;
        ar.words[bw_off + 6] = cut_cert_arr;
        ar.words[bw_off + 7] = 0;
        ar.words[bw_off + 16..bw_off + 20].copy_from_slice(&port_tree.root);
        ar.words[bw_off + 20] = depths_word;
        ar.words[bw_off + 21] = counts_word;
        ar.words[bw_off + 22] = arrs_ptr;
        ar.words[bw_off + 23] = nat_ids_ptr;

        let fact_prem_specs: Vec<u64> = (0..nf).map(|fi| prem_spec_of(Some(fi))).collect::<Result<_, _>>()?;
        Ok(PackedZkLeanBundle {
            bundle_ptr,
            open_adv_ptr,
            cut_slot_of,
            fact_prem_specs,
            port_arr,
            goal_hash48,
        })
    }

    /// Convert any Lean-exported `ZLWIT` v1 certificate (`DEFAULT_WIT`, `zklean_upgrade.zlwit`,
    /// `zklean_upgrade_floorref.zlwit`, `zklean_upgrade_weak.zlwit`) into a holographic 48-byte
    /// [`HolographicEnv`] + pruned [`ZoleanWitness`]!
    pub fn from_zlwit(
        wit: &ZkLeanTables,
        ctor_const_ids: &BTreeSet<u64>,
    ) -> Result<(HolographicEnv, Self), ZoleanError> {
        let (env_opt, witness) = Self::from_zlwit_inner(wit, None, ctor_const_ids)?;
        Ok((env_opt.expect("built env"), witness))
    }

    /// Convert a Lean-exported `ZLWIT` v1 certificate into a pruned [`ZoleanWitness`] pinned to an
    /// existing [`HolographicEnv`] (such as one built from a `ZLFACE` floor). Refuses any witness
    /// that cites a declaration absent from `env`.
    pub fn from_zlwit_in_env(
        wit: &ZkLeanTables,
        env: &HolographicEnv,
        ctor_const_ids: &BTreeSet<u64>,
    ) -> Result<Self, ZoleanError> {
        let (_, witness) = Self::from_zlwit_inner(wit, Some(env), ctor_const_ids)?;
        Ok(witness)
    }

    fn from_zlwit_inner(
        wit: &ZkLeanTables,
        pinned_env: Option<&HolographicEnv>,
        ctor_const_ids: &BTreeSet<u64>,
    ) -> Result<(Option<HolographicEnv>, Self), ZoleanError> {
        let l_raw = &wit.tables[0];
        let e_raw = &wit.tables[1];
        let f_raw = &wit.tables[2];
        if f_raw.is_empty() {
            return Err(ZoleanError::InvalidWitness("empty ZLWIT fact table".into()));
        }
        let goal_raw_idx = f_raw.len() - 1;

        // 1. Prune unreachable `F` and `E` padding rows via backward reachability from `goal_raw_idx`:
        let mut reach_f = vec![false; f_raw.len()];
        let mut stack_f = vec![goal_raw_idx];
        reach_f[goal_raw_idx] = true;
        while let Some(fi) = stack_f.pop() {
            let (kind_opt, row) = &f_raw[fi];
            if kind_opt.is_some() {
                for slot in 1..=8 {
                    let p = row[slot] as usize;
                    if p < fi && !reach_f[p] {
                        reach_f[p] = true;
                        stack_f.push(p);
                    }
                }
            }
        }

        let mut reach_e = vec![false; e_raw.len()];
        for (fi, &rf) in reach_f.iter().enumerate() {
            if !rf {
                continue;
            }
            let (_, row) = &f_raw[fi];
            for slot in 9..=12 {
                let ei = row[slot] as usize;
                if ei < e_raw.len() {
                    reach_e[ei] = true;
                }
            }
        }
        for ei in (0..e_raw.len()).rev() {
            if !reach_e[ei] {
                continue;
            }
            let r = &e_raw[ei].1;
            let mark_e = |slot: u64, reach_e: &mut [bool]| -> Result<(), ZoleanError> {
                let idx = usize::try_from(slot)
                    .map_err(|_| ZoleanError::InvalidWitness("ZLWIT expr child handle overflow".into()))?;
                if idx >= reach_e.len() {
                    return Err(ZoleanError::InvalidWitness(format!(
                        "ZLWIT expr child handle {idx} out of bounds ({})",
                        reach_e.len()
                    )));
                }
                reach_e[idx] = true;
                Ok(())
            };
            match r[0] {
                4..=6 => {
                    mark_e(r[2], &mut reach_e)?;
                    mark_e(r[3], &mut reach_e)?;
                }
                7 => {
                    mark_e(r[2], &mut reach_e)?;
                    mark_e(r[3], &mut reach_e)?;
                    mark_e(r[4], &mut reach_e)?;
                }
                9 => {
                    mark_e(r[2], &mut reach_e)?;
                }
                _ => {}
            }
        }

        // 2. Build `levels` table: all raw levels `0..l_raw.len()`, plus canonical `ListNil` & `ListCons` entries!
        let mut levels = Vec::new();
        for (_, lr) in l_raw {
            let lk = match lr[0] {
                0 => ZoleanLevelKind::Zero,
                1 => ZoleanLevelKind::Succ(lr[1] as u32),
                2 => ZoleanLevelKind::Max(lr[1] as u32, lr[2] as u32),
                3 => ZoleanLevelKind::Imax(lr[1] as u32, lr[2] as u32),
                t => return Err(ZoleanError::InvalidWitness(format!("unknown ZLWIT level tag {t}"))),
            };
            levels.push(lk);
        }
        let nil_ulst = levels.len() as u32;
        levels.push(ZoleanLevelKind::ListNil);
        let mut ulst1_cache: BTreeMap<u32, u32> = BTreeMap::new();
        let mut ulst2_cache: BTreeMap<(u32, u32), u32> = BTreeMap::new();
        let mut intern_ulst = |n: u64, l1: u32, l2: u32| -> u32 {
            match n {
                0 => nil_ulst,
                1 => *ulst1_cache.entry(l1).or_insert_with(|| {
                    let id = levels.len() as u32;
                    levels.push(ZoleanLevelKind::ListCons(l1, nil_ulst));
                    id
                }),
                _ => *ulst2_cache.entry((l1, l2)).or_insert_with(|| {
                    let tail = *ulst1_cache.entry(l2).or_insert_with(|| {
                        let id = levels.len() as u32;
                        levels.push(ZoleanLevelKind::ListCons(l2, nil_ulst));
                        id
                    });
                    let id = levels.len() as u32;
                    levels.push(ZoleanLevelKind::ListCons(l1, tail));
                    id
                }),
            }
        };

        // 3. Build `exprs` table and resolve/pre-register `ConstKind.ctor` entries!
        let mut env_entries: Vec<ZoleanEnvEntry> = Vec::new();
        let mut ctor_env_map: BTreeMap<u64, usize> = BTreeMap::new();
        if let Some(env) = pinned_env {
            for &cid in ctor_const_ids {
                let ei = env.find_ctor_zero_index(cid)?;
                ctor_env_map.insert(cid, ei);
            }
        } else {
            for &cid in ctor_const_ids {
                let ei = env_entries.len();
                env_entries.push(ZoleanEnvEntry::DeclTyping {
                    const_id: cid,
                    num_us: 0,
                    decl_kind: ZoleanDeclKind::Ctor,
                    raw_hash: [0; 4],
                });
                ctor_env_map.insert(cid, ei);
            }
        }

        let mut e_remap: Vec<u32> = vec![u32::MAX; e_raw.len()];
        let mut exprs: Vec<ZoleanExprKind> = Vec::new();
        for (ei, &re) in reach_e.iter().enumerate() {
            if !re {
                continue;
            }
            let r = &e_raw[ei].1;
            let lookup_e = |raw: u64, e_remap: &[u32]| -> Result<u32, ZoleanError> {
                let idx = usize::try_from(raw)
                    .map_err(|_| ZoleanError::InvalidWitness("ZLWIT expr handle overflow".into()))?;
                let mapped = *e_remap
                    .get(idx)
                    .ok_or_else(|| ZoleanError::InvalidWitness("ZLWIT expr handle out of bounds".into()))?;
                if mapped == u32::MAX {
                    return Err(ZoleanError::InvalidWitness(
                        "ZLWIT expr child out of topological order".into(),
                    ));
                }
                Ok(mapped)
            };
            let ek = match r[0] {
                0 => ZoleanExprKind::Bvar(r[1]),
                1 => ZoleanExprKind::Fvar(r[1]),
                2 => ZoleanExprKind::Sort(
                    u32::try_from(r[6])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLWIT sort level overflow".into()))?,
                ),
                3 => {
                    let l1 = u32::try_from(r[6])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLWIT const l1 overflow".into()))?;
                    let l2 = u32::try_from(r[7])
                        .map_err(|_| ZoleanError::InvalidWitness("ZLWIT const l2 overflow".into()))?;
                    let ulst = intern_ulst(r[5], l1, l2);
                    let is_ctor = r[5] == 0 && ctor_const_ids.contains(&r[1]);
                    ZoleanExprKind::Const {
                        const_id: r[1],
                        ulst,
                        is_ctor_nf: is_ctor,
                        ctor_env_idx: if is_ctor { ctor_env_map.get(&r[1]).copied() } else { None },
                    }
                }
                4 => ZoleanExprKind::App(lookup_e(r[2], &e_remap)?, lookup_e(r[3], &e_remap)?),
                5 => ZoleanExprKind::Lam(lookup_e(r[2], &e_remap)?, lookup_e(r[3], &e_remap)?),
                6 => ZoleanExprKind::ForallE(lookup_e(r[2], &e_remap)?, lookup_e(r[3], &e_remap)?),
                7 => ZoleanExprKind::LetE(
                    lookup_e(r[2], &e_remap)?,
                    lookup_e(r[3], &e_remap)?,
                    lookup_e(r[4], &e_remap)?,
                ),
                8 => ZoleanExprKind::LitNat(r[1]),
                9 => ZoleanExprKind::Proj {
                    struct_id: r[1],
                    field_idx: r[5],
                    expr: lookup_e(r[2], &e_remap)?,
                },
                t => return Err(ZoleanError::InvalidWitness(format!("unknown ZLWIT expr tag {t}"))),
            };
            e_remap[ei] = exprs.len() as u32;
            exprs.push(ek);
        }

        // Certify levels & exprs once so public `'p'` rows can populate `HolographicEnv`!
        let witness = ZoleanWitness {
            levels,
            exprs,
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: 0,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let cert_lvls = witness.certify_levels()?;
        let cert_exprs = witness.certify_exprs(&cert_lvls)?;

        // 4. Translate reachable `F` rows into `ZoleanFactStep`s!
        let mut f_remap: Vec<usize> = vec![usize::MAX; f_raw.len()];
        let mut facts: Vec<ZoleanFactStep> = Vec::new();
        let me = |old_e: u64| -> Result<u32, ZoleanError> {
            let idx = usize::try_from(old_e).map_err(|_| {
                ZoleanError::InvalidWitness(format!("ZLWIT expr handle {old_e} overflow"))
            })?;
            if idx < e_remap.len() && e_remap[idx] != u32::MAX {
                Ok(e_remap[idx])
            } else if old_e == 0 {
                Ok(0)
            } else {
                Err(ZoleanError::InvalidWitness(format!(
                    "ZLWIT expr handle {old_e} out of bounds ({})",
                    e_remap.len()
                )))
            }
        };

        for (fi, &rf) in reach_f.iter().enumerate() {
            if !rf {
                continue;
            }
            let (kind_opt, r) = &f_raw[fi];
            let my_new_idx = facts.len();
            f_remap[fi] = my_new_idx;
            let rank = (my_new_idx + 1) as u32;
            let cls = r[0] as u8;
            let a_e = me(r[9])?;
            let b_e = me(r[10])?;
            let c_e = me(r[11])?;

            if fi == goal_raw_idx {
                // `kGoal` (`cls == 9` in `Flat.lean`): `r[1]` is `CtxNil`, `r[2]` is `(TY, r[1], pf, goalTy)` -> `R_9` `sub = 4: CloseEmptyCtx`!
                let p_ty = f_remap[r[2] as usize];
                let p_nil = f_remap[r[1] as usize];
                facts.push(ZoleanFactStep {
                    rank,
                    cls: 1,
                    n3_or_cut: 0,
                    op_tag: 0,
                    g_ctx: EMPTY_CTX_SENTINEL,
                    c_field: 0,
                    a_expr: a_e,
                    b_expr: b_e,
                    f3_lo: 0,
                    f3_hi: 0,
                    force_cut: false,
                    rule: ZoleanFactRule::EqStruct {
                        sub: 4,
                        p1: Some(p_ty),
                        p2: Some(p_nil),
                    },
                });
                continue;
            }

            match kind_opt {
                None => {
                    // Public declaration citation (`cls ∈ {8=CiteTyping, 7=CiteDelta, 6=CiteRecSchema}`):
                    let ce_a = cert_exprs.get(a_e as usize).ok_or_else(|| {
                        ZoleanError::InvalidWitness("ZLWIT public fact a_e handle out of bounds".into())
                    })?;
                    let ce_b = cert_exprs.get(b_e as usize).ok_or_else(|| {
                        ZoleanError::InvalidWitness("ZLWIT public fact b_e handle out of bounds".into())
                    })?;
                    let ulst_a = (ce_a.aux >> 32) as usize;
                    let cl_a = cert_lvls.get(ulst_a).ok_or_else(|| {
                        ZoleanError::InvalidWitness("ZLWIT public fact ulst handle out of bounds".into())
                    })?;
                    let num_us = u8::try_from(cl_a.lval).map_err(|_| {
                        ZoleanError::InvalidWitness("ZLWIT public fact num_us exceeds u8".into())
                    })?;
                    let bh = ce_b.expr_hash;
                    let raw_hash = if num_us == 0 {
                        bh
                    } else {
                        inst_body_hash(cl_a.hash, bh)
                    };
                    let const_id = ce_a.d1;
                    let (sub, decl_kind, n3_or_cut, f3_lo, f3_hi) = match cls {
                        8 => {
                            let dk = if ctor_const_ids.contains(&const_id) {
                                ZoleanDeclKind::Ctor
                            } else {
                                ZoleanDeclKind::Axiom
                            };
                            (0u8, dk, 0u16, 0u32, 0u32)
                        }
                        7 => (1u8, ZoleanDeclKind::Defn, 0u16, 0u32, 0u32),
                        6 => {
                            let n_before = u16::try_from(r[13]).map_err(|_| {
                                ZoleanError::InvalidWitness("ZLWIT n_before_major exceeds u16".into())
                            })?;
                            let n_cargs = u16::try_from(r[14]).map_err(|_| {
                                ZoleanError::InvalidWitness("ZLWIT n_ctor_args exceeds u16".into())
                            })?;
                            let n_keep = u16::try_from(r[15]).map_err(|_| {
                                ZoleanError::InvalidWitness("ZLWIT n_keep_pre exceeds u16".into())
                            })?;
                            let n_drop = u16::try_from(r[16]).map_err(|_| {
                                ZoleanError::InvalidWitness("ZLWIT n_drop_params exceeds u16".into())
                            })?;
                            let lo = (n_before as u32) | ((n_cargs as u32) << 16);
                            let hi = (n_keep as u32) | ((n_drop as u32) << 16);
                            (2u8, ZoleanDeclKind::Rec, n_keep, lo, hi)
                        }
                        _ => {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "unexpected public fact cls {cls}"
                            )));
                        }
                    };
                    let env_entry = match sub {
                        0 => ZoleanEnvEntry::DeclTyping { const_id, num_us, decl_kind, raw_hash },
                        1 => ZoleanEnvEntry::DeclDelta { const_id, num_us, raw_hash },
                        _ => {
                            let ce_c = cert_exprs.get(c_e as usize).ok_or_else(|| {
                                ZoleanError::InvalidWitness("ZLWIT public fact c_e handle out of bounds".into())
                            })?;
                            ZoleanEnvEntry::RecRuleSchema {
                                rec_id: const_id,
                                ctor_id: ce_c.d1,
                                num_us,
                                n_before_major: r[13] as u16,
                                n_ctor_args: r[14] as u16,
                                n_keep_pre: r[15] as u16,
                                n_drop_params: r[16] as u16,
                                raw_rhs_hash: raw_hash,
                            }
                        }
                    };
                    let env_idx = if let Some(env) = pinned_env {
                        env.find_entry_index(&env_entry).ok_or_else(|| {
                            ZoleanError::InvalidWitness(
                                "public citation not present in pinned HolographicEnv".into(),
                            )
                        })?
                    } else {
                        let idx = env_entries.len();
                        env_entries.push(env_entry);
                        idx
                    };
                    facts.push(ZoleanFactStep {
                        rank,
                        cls,
                        n3_or_cut,
                        op_tag: 0,
                        g_ctx: EMPTY_CTX_SENTINEL,
                        c_field: c_e,
                        a_expr: a_e,
                        b_expr: b_e,
                        f3_lo,
                        f3_hi,
                        force_cut: false,
                        rule: ZoleanFactRule::CiteEnv {
                            sub,
                            decl_kind,
                            env_idx,
                            raw_hash,
                            poly_prem: None,
                        },
                    });
                }
                Some(k) => {
                    let g_new = if cls == 2 && r[15] == 0 {
                        EMPTY_CTX_SENTINEL
                    } else if cls == 2 {
                        f_remap[r[2] as usize] as u32
                    } else if matches!(cls, 4 | 5) {
                        if cls == 5 { f_remap[r[2] as usize] as u32 } else { EMPTY_CTX_SENTINEL }
                    } else {
                        f_remap[r[1] as usize] as u32
                    };
                    let fp = |slot: usize| -> usize { f_remap[r[slot + 1] as usize] };
                    // The type of an equation; the rows of class 1 have none.
                    let eq_ty = if cls == 0 { c_e } else { 0 };
                    // The substitution row `slot` of the codomain of `pi`, unless the codomain is
                    // closed and is itself the result type `res`.
                    let codomain = |pi: u32, res: u32, slot: usize| -> (u32, Option<usize>) {
                        let cod = (cert_exprs[pi as usize].kids >> 32) as u32;
                        let closed = (cert_exprs[cod as usize].mword >> 16) & 0xFFFF == 0;
                        (cod, (!closed || res != cod).then(|| fp(slot)))
                    };

                    let step = match *k {
                        // `R_9: EqStruct`
                        0 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::EqStruct { sub: 0, p1: Some(fp(1)), p2: None },
                        },
                        1 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::EqStruct { sub: 1, p1: Some(fp(1)), p2: None },
                        },
                        2 | 22 | 53 => ZoleanFactStep {
                            rank,
                            cls,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::EqStruct {
                                sub: match *k {
                                    2 => 2,
                                    22 => 3,
                                    _ => 7,
                                },
                                p1: Some(fp(1)),
                                p2: Some(fp(2)),
                            },
                        },
                        13 | 17 => ZoleanFactStep {
                            rank,
                            cls,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::EqStruct {
                                sub: if *k == 13 { 5 } else { 6 },
                                p1: Some(fp(1)),
                                p2: Some(if *k == 13 { fp(2) } else { g_new as usize }),
                            },
                        },
                        54 => ZoleanFactStep {
                            rank,
                            cls: 1,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: 0,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::EqStruct { sub: 8, p1: Some(fp(1)), p2: None },
                        },
                        // `R_8: Context & Membership`
                        23 => ZoleanFactStep {
                            rank,
                            cls: 2,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: EMPTY_CTX_SENTINEL,
                            c_field: 0,
                            a_expr: 0,
                            b_expr: 0,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: true,
                            rule: ZoleanFactRule::CtxNil,
                        },
                        24 | 25 => ZoleanFactStep {
                            rank,
                            cls: 2,
                            n3_or_cut: r[15] as u16,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: 0,
                            a_expr: a_e,
                            b_expr: if *k == 25 { b_e } else { 0 },
                            f3_lo: r[13] as u32,
                            f3_hi: r[14] as u32,
                            force_cut: true,
                            rule: ZoleanFactRule::CtxDecl { parent_fact: fp(1) },
                        },
                        26 => {
                            let ctx_f = f_remap[r[1] as usize];
                            let ctx_step = &facts[ctx_f];
                            ZoleanFactStep {
                                rank,
                                cls: 3,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: ctx_step.a_expr,
                                b_expr: ctx_step.b_expr,
                                f3_lo: r[13] as u32,
                                f3_hi: ctx_step.n3_or_cut as u32,
                                force_cut: false,
                                rule: ZoleanFactRule::MemHere { ctx_fact: ctx_f },
                            }
                        }
                        27 => {
                            let ctx_f = f_remap[r[1] as usize];
                            let prev_m = fp(2);
                            let pm_step = &facts[prev_m];
                            ZoleanFactStep {
                                rank,
                                cls: 3,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: pm_step.a_expr,
                                b_expr: pm_step.b_expr,
                                f3_lo: r[13] as u32,
                                f3_hi: pm_step.f3_hi,
                                force_cut: false,
                                rule: ZoleanFactRule::MemThere { ctx_fact: ctx_f, prev_mem: prev_m },
                            }
                        }
                        // `R_10: CongSubstApp`
                        6 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::CongSubstApp {
                                sub: 0,
                                lift_on_inst_eq: false,
                                p1: Some(fp(1)),
                                p2: Some(fp(2)),
                                p3: codomain(facts[fp(1)].c_field, c_e, 3).1,
                                e1: a_e,
                                e2: Some(b_e),
                                e3: None,
                                l1: None,
                                l2: None,
                            },
                        },
                        10 | 16 => {
                            let l1 = (cert_exprs[a_e as usize].aux >> 32) as u32;
                            let l2 = (cert_exprs[b_e as usize].aux >> 32) as u32;
                            ZoleanFactStep {
                                rank,
                                cls,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: eq_ty,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::CongSubstApp {
                                    sub: if *k == 10 { 2 } else { 3 },
                                    lift_on_inst_eq: false,
                                    p1: Some(if *k == 10 { fp(1) } else { g_new as usize }),
                                    p2: None,
                                    p3: None,
                                    e1: a_e,
                                    e2: Some(b_e),
                                    e3: None,
                                    l1: Some(l1),
                                    l2: Some(l2),
                                },
                            }
                        }
                        15 => ZoleanFactStep {
                            rank,
                            cls: 1,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: 0,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::CongSubstApp {
                                sub: 4,
                                lift_on_inst_eq: false,
                                p1: Some(fp(1)),
                                p2: None,
                                p3: None,
                                e1: a_e,
                                e2: None,
                                e3: None,
                                l1: None,
                                l2: None,
                            },
                        },
                        18 => {
                            let p1_f = fp(1);
                            let p2_f = fp(2);
                            let pi_e = facts[p1_f].b_expr;
                            let (pi_body, inst) = codomain(pi_e, b_e, 3);
                            ZoleanFactStep {
                                rank,
                                cls: 1,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::CongSubstApp {
                                    sub: 6,
                                    lift_on_inst_eq: false,
                                    p1: Some(p1_f),
                                    p2: Some(p2_f),
                                    p3: inst,
                                    e1: a_e,
                                    e2: Some(pi_body),
                                    e3: Some(pi_e),
                                    l1: None,
                                    l2: None,
                                },
                            }
                        }
                        51 | 52 => ZoleanFactStep {
                            rank,
                            cls: 4,
                            n3_or_cut: r[15] as u16,
                            op_tag: r[13] as u8,
                            g_ctx: EMPTY_CTX_SENTINEL,
                            c_field: c_e,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: r[14] as u32,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::CongSubstApp {
                                sub: 7,
                                lift_on_inst_eq: false,
                                p1: None,
                                p2: None,
                                p3: None,
                                e1: a_e,
                                e2: None,
                                e3: None,
                                l1: None,
                                l2: None,
                            },
                        },
                        28..=40 => {
                            let need_lift = *k == 34 && r[15] > 0;
                            ZoleanFactStep {
                                rank,
                                cls: 4,
                                n3_or_cut: r[15] as u16,
                                op_tag: r[13] as u8,
                                g_ctx: EMPTY_CTX_SENTINEL,
                                c_field: c_e,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: r[14] as u32,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::CongSubstApp {
                                    sub: 8,
                                    lift_on_inst_eq: need_lift,
                                    p1: if need_lift { Some(fp(1)) } else { None },
                                    p2: None,
                                    p3: None,
                                    e1: a_e,
                                    e2: Some(b_e),
                                    e3: None,
                                    l1: None,
                                    l2: None,
                                },
                            }
                        }
                        41..=45 => ZoleanFactStep {
                            rank,
                            cls: 4,
                            n3_or_cut: r[15] as u16,
                            op_tag: r[13] as u8,
                            g_ctx: EMPTY_CTX_SENTINEL,
                            c_field: c_e,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: r[14] as u32,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::CongSubstApp {
                                sub: 9,
                                lift_on_inst_eq: false,
                                p1: Some(fp(1)),
                                p2: if *k == 45 { None } else { Some(fp(2)) },
                                p3: if *k == 44 { Some(fp(3)) } else { None },
                                e1: a_e,
                                e2: Some(b_e),
                                e3: None,
                                l1: None,
                                l2: None,
                            },
                        },
                        // `R_11: BindIota`
                        3 => {
                            let ch1_l = (cert_exprs[a_e as usize].kids & 0xFFFF_FFFF) as u32;
                            ZoleanFactStep {
                                rank,
                                cls: 0,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: eq_ty,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 0,
                                    prems: [
                                        Some(fp(1)),
                                        Some(fp(2)),
                                        Some(fp(3)),
                                        codomain(facts[fp(2)].b_expr, c_e, 4).1,
                                        None,
                                        None,
                                        None,
                                    ],
                                    step_arg_expr: None,
                                    e1: Some(a_e),
                                    e2: Some(ch1_l),
                                    e3: None,
                                    l_or_e4: None,
                                    imax_lvl: None,
                                },
                            }
                        }
                        4 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 1,
                                prems: [
                                    Some(fp(1)),
                                    Some(fp(2)),
                                    None,
                                    None,
                                    None,
                                    None,
                                    None,
                                ],
                                step_arg_expr: None,
                                e1: Some(a_e),
                                e2: None,
                                e3: None,
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        },
                        5 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 2,
                                prems: [Some(fp(1)), None, None, None, None, None, None],
                                step_arg_expr: None,
                                e1: Some(a_e),
                                e2: None,
                                e3: None,
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        },
                        7 | 8 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 3,
                                prems: [
                                    Some(fp(1)),
                                    Some(fp(2)),
                                    Some(fp(3)),
                                    Some(fp(4)),
                                    Some(fp(5)),
                                    (*k == 7).then(|| fp(6)),
                                    None,
                                ],
                                step_arg_expr: None,
                                e1: Some(a_e),
                                e2: None,
                                e3: Some(b_e),
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        },
                        11 => {
                            let ch2_l = (cert_exprs[a_e as usize].kids >> 32) as u32;
                            ZoleanFactStep {
                                rank,
                                cls: 0,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: eq_ty,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 4,
                                    prems: [Some(fp(2)), Some(fp(1)), None, None, None, None, None],
                                    step_arg_expr: None,
                                    e1: Some(a_e),
                                    e2: Some(ch2_l),
                                    e3: None,
                                    l_or_e4: None,
                                    imax_lvl: None,
                                },
                            }
                        }
                        12 => {
                            let p1_f = fp(1);
                            let sort0_e = facts[p1_f].b_expr;
                            let lvl_s0 = (cert_exprs[sort0_e as usize].aux >> 32) as u32;
                            ZoleanFactStep {
                                rank,
                                cls: 0,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: eq_ty,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 5,
                                    prems: [Some(p1_f), Some(fp(2)), Some(fp(3)), None, None, None, None],
                                    step_arg_expr: None,
                                    e1: None,
                                    e2: Some(sort0_e),
                                    e3: None,
                                    l_or_e4: Some((lvl_s0, true)),
                                    imax_lvl: None,
                                },
                            }
                        }
                        19 => {
                            let p1_f = fp(1);
                            let sort_a = facts[p1_f].b_expr;
                            ZoleanFactStep {
                                rank,
                                cls: 1,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 7,
                                    prems: [
                                        Some(p1_f),
                                        Some(fp(2)),
                                        Some(fp(3)),
                                        Some(fp(4)),
                                        Some(fp(5)),
                                        None,
                                        None,
                                    ],
                                    step_arg_expr: None,
                                    e1: Some(a_e),
                                    e2: Some(sort_a),
                                    e3: Some(b_e),
                                    l_or_e4: None,
                                    imax_lvl: None,
                                },
                            }
                        }
                        20 => {
                            let p1_f = fp(1);
                            let p3_f = fp(3);
                            let sort_a = facts[p1_f].b_expr;
                            let sort_b = facts[p3_f].b_expr;
                            let imax_l = (cert_exprs[b_e as usize].aux >> 32) as u32;
                            ZoleanFactStep {
                                rank,
                                cls: 1,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 8,
                                    prems: [
                                        Some(p1_f),
                                        Some(fp(2)),
                                        Some(p3_f),
                                        Some(fp(4)),
                                        None,
                                        None,
                                        None,
                                    ],
                                    step_arg_expr: None,
                                    e1: Some(a_e),
                                    e2: Some(sort_a),
                                    e3: Some(b_e),
                                    l_or_e4: Some((sort_b, false)),
                                    imax_lvl: Some(imax_l),
                                },
                            }
                        }
                        21 => {
                            let p1_f = fp(1);
                            let sort_a = facts[p1_f].b_expr;
                            ZoleanFactStep {
                                rank,
                                cls: 1,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: 0,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: 0,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 9,
                                    prems: [
                                        Some(p1_f),
                                        Some(fp(2)),
                                        Some(fp(3)),
                                        Some(fp(4)),
                                        Some(fp(5)),
                                        Some(fp(6)),
                                        Some(fp(7)),
                                    ],
                                    step_arg_expr: None,
                                    e1: Some(a_e),
                                    e2: Some(sort_a),
                                    e3: None,
                                    l_or_e4: None,
                                    imax_lvl: None,
                                },
                            }
                        }
                        46 => ZoleanFactStep {
                            rank,
                            cls: 5,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: c_e,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 10,
                                prems: [Some(fp(1)), None, None, None, None, None, None],
                                step_arg_expr: None,
                                e1: None,
                                e2: None,
                                e3: None,
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        },
                        47..=50 => {
                            let arg_e = me(r[12]);
                            let in_cargs = matches!(*k, 49 | 50);
                            ZoleanFactStep {
                                rank,
                                cls: 5,
                                n3_or_cut: 0,
                                op_tag: 0,
                                g_ctx: g_new,
                                c_field: c_e,
                                a_expr: a_e,
                                b_expr: b_e,
                                f3_lo: r[13] as u32,
                                f3_hi: 0,
                                force_cut: false,
                                rule: ZoleanFactRule::BindIota {
                                    sub: 11,
                                    prems: [Some(fp(1)), Some(fp(2)), None, None, None, None, None],
                                    step_arg_expr: Some(arg_e?),
                                    e1: Some(a_e),
                                    e2: if in_cargs { Some(c_e) } else { None },
                                    e3: Some(b_e),
                                    l_or_e4: None,
                                    imax_lvl: None,
                                },
                            }
                        }
                        14 => ZoleanFactStep {
                            rank,
                            cls: 0,
                            n3_or_cut: 0,
                            op_tag: 0,
                            g_ctx: g_new,
                            c_field: eq_ty,
                            a_expr: a_e,
                            b_expr: b_e,
                            f3_lo: 0,
                            f3_hi: 0,
                            force_cut: false,
                            rule: ZoleanFactRule::BindIota {
                                sub: 12,
                                prems: [
                                    Some(fp(1)),
                                    Some(fp(2)),
                                    Some(fp(3)),
                                    None,
                                    None,
                                    None,
                                    None,
                                ],
                                step_arg_expr: None,
                                e1: Some(a_e),
                                e2: None,
                                e3: None,
                                l_or_e4: None,
                                imax_lvl: None,
                            },
                        },
                        other => {
                            return Err(ZoleanError::InvalidWitness(format!(
                                "unsupported ZLWIT fact kind {other}"
                            )));
                        }
                    };
                    facts.push(step);
                }
            }
        }

        let goal_fact_idx = facts.len() - 1;
        let goal_expr_idx = facts[goal_fact_idx].b_expr;
        let built_env = pinned_env.is_none().then(|| HolographicEnv::build(env_entries));
        Ok((
            built_env,
            ZoleanWitness {
                facts,
                goal_fact_idx,
                goal_expr_idx,
                ..witness
            },
        ))
    }
}

impl ZoleanFactStep {
    /// The facts this step's region opens, in the order it opens them (the context `g_ctx` is among
    /// them only where the rule takes it as a premise).
    pub(crate) fn referenced_premises(&self) -> impl Iterator<Item = usize> + use<> {
        let in_ctx = self.g_ctx != EMPTY_CTX_SENTINEL;
        let mut out = [None; 7];
        match self.rule {
            ZoleanFactRule::CiteEnv { poly_prem, .. } => out[0] = poly_prem,
            ZoleanFactRule::CiteEnvCanon { .. }
            | ZoleanFactRule::BusImportHyp { .. }
            | ZoleanFactRule::CtxNil => {}
            ZoleanFactRule::CtxDecl { parent_fact } => out[0] = Some(parent_fact),
            ZoleanFactRule::MemHere { ctx_fact } => out[0] = Some(ctx_fact),
            ZoleanFactRule::MemThere { ctx_fact, prev_mem } => {
                out[0] = Some(ctx_fact);
                out[1] = Some(prev_mem);
            }
            ZoleanFactRule::EqStruct { sub, p1, p2 } => {
                out[0] = p1;
                if matches!(sub, 2..=5 | 7) || (sub == 6 && in_ctx) {
                    out[1] = p2;
                }
            }
            ZoleanFactRule::CongSubstApp { p1, p2, p3, .. } => out[..3].copy_from_slice(&[p1, p2, p3]),
            ZoleanFactRule::BindIota { prems, .. } => out = prems,
            ZoleanFactRule::NatArith { lhs_ty, .. } => out[0] = lhs_ty,
        }
        out.into_iter().flatten()
    }
}

pub fn expr_hash_to_digest48(eh: [u64; 4]) -> BinDigest {
    extend_to_digest48(eh, DOM_ZOLEAN_GOAL ^ 1, 0, 0)
}

// ------------------------------------------------------------------------------------------------
// Universal Rule-Hiding `ZkHolSemVm` (`zkhol_semvm.sembook`)
// ------------------------------------------------------------------------------------------------

/// Public 48-byte `HolTheoryRoot` commitment over `(Tables, axs)` (`PanZk.ZkHol`).
#[derive(Clone, Debug)]
pub struct HolTheory {
    pub tables: HolTables,
    pub tables_digest: BinDigest,
    pub axiom_seq_hashes: Vec<[u64; 4]>,
    merkle: MerkleTable,
    pub theory_root: BinDigest,
}

/// The semantic hash of every arena row. Refuses a row whose child is not an earlier row.
pub fn hol_node_sem_hash(ar: &[HolNode]) -> Result<Vec<[u64; 4]>, ZoleanError> {
    #[cfg(feature = "lean-native")]
    { native::hol(ar) }
    #[cfg(not(feature = "lean-native"))]
    { hol_node_sem_hash_rust(ar) }
}

#[cfg(any(test, not(feature = "lean-native")))]
fn hol_node_sem_hash_rust(ar: &[HolNode]) -> Result<Vec<[u64; 4]>, ZoleanError> {
    let mut hashes: Vec<[u64; 4]> = Vec::with_capacity(ar.len());
    let child = |hashes: &[[u64; 4]], i: u32| {
        hashes
            .get(i as usize)
            .copied()
            .ok_or_else(|| ZoleanError::InvalidWitness("HOL child out of bounds/order".into()))
    };
    for n in ar {
        let tag = n.tag as u64;
        let a = n.a as u64;
        let ah = if matches!(n.tag, 7 | 8 | 10) { child(&hashes, n.a)? } else { [0; 4] };
        let bh = if matches!(n.tag, 2..=8 | 10) { child(&hashes, n.b)? } else { [0; 4] };
        let ch = if matches!(n.tag, 3 | 7 | 8) { child(&hashes, n.c)? } else { [0; 4] };
        let pab = if matches!(n.tag, 7 | 8 | 10) {
            ts12([ah[0], ah[1], ah[2], ah[3], bh[0], bh[1], bh[2], bh[3]])
        } else {
            [0; 4]
        };
        let pc = if n.tag == 3 {
            ts12([bh[0], bh[1], bh[2], bh[3], ch[0], ch[1], ch[2], ch[3]])
        } else if matches!(n.tag, 7 | 8) {
            ts12([pab[0], pab[1], pab[2], pab[3], ch[0], ch[1], ch[2], ch[3]])
        } else {
            [0; 4]
        };
        let scalar_a = if n.tag <= 6 { a } else { 0 };
        let sw = if matches!(n.tag, 2 | 4..=6) {
            bh
        } else if n.tag == 10 {
            pab
        } else if matches!(n.tag, 3 | 7 | 8) {
            pc
        } else {
            [0; 4]
        };
        hashes.push(ts12([DOM_HOL_SEM, tag, scalar_a, sw[0], sw[1], sw[2], sw[3], 0]));
    }
    Ok(hashes)
}

/// The goal hash of the sequent `hyps |- concl` over the caller's own arena.
///
/// # Panics
/// If a row's child is not an earlier row, or `hyps` or `concl` is not a row.
pub fn hol_sequent_hash48(ar: &[HolNode], hyps: u32, concl: u32) -> BinDigest {
    sequent_from_hashes(&hol_node_sem_hash(ar).expect("arena rows point backwards"), hyps, concl)
}

fn sequent_from_hashes(sem: &[[u64; 4]], hyps: u32, concl: u32) -> BinDigest {
    let hs = sem[hyps as usize];
    let cs = sem[concl as usize];
    let lo = ts12([hs[0], hs[1], hs[2], hs[3], cs[0], cs[1], cs[2], cs[3]]);
    expr_hash_to_digest48(lo)
}

/// Cryptographic 384-bit (`48`-byte [`BinDigest`]) `TurboShake128` digest over HOL name & string
/// symbol tables with injective length-prefixed framing (`H-01`, zero non-cryptographic FNV-1a).
pub fn hash_hol_tables(tb: &HolTables) -> BinDigest {
    let mut buf = Vec::new();
    buf.extend_from_slice(b"ZHOL/TABLES/TS128/v1");
    buf.extend_from_slice(&(tb.names.len() as u64).to_le_bytes());
    for comps in &tb.names {
        buf.extend_from_slice(&(comps.len() as u64).to_le_bytes());
        for s in comps {
            buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
            buf.extend_from_slice(s.as_bytes());
        }
    }
    buf.extend_from_slice(&(tb.strs.len() as u64).to_le_bytes());
    for s in &tb.strs {
        buf.extend_from_slice(&(s.len() as u64).to_le_bytes());
        buf.extend_from_slice(s.as_bytes());
    }
    let mut out = [0u8; BIN_DIGEST_BYTES];
    dsig_field::keccak::turboshake128(&buf, 0x1F, &mut out);
    out
}

impl HolTheory {
    /// The theory of the caller's own DAG.
    ///
    /// # Panics
    /// If an arena row's child is not an earlier row, or an axiom's handles are not rows.
    pub fn from_dag(dag: &HolDag) -> Self {
        Self::from_hashes(dag, &hol_node_sem_hash(&dag.w.ar).expect("arena rows point backwards"))
    }

    pub(crate) fn with_goal(dag: &HolDag, hyps: u32, concl: u32) -> Result<(Self, BinDigest), ZoleanError> {
        let sem = hol_node_sem_hash(&dag.w.ar)?;
        Ok((Self::from_hashes(dag, &sem), sequent_from_hashes(&sem, hyps, concl)))
    }

    fn from_hashes(dag: &HolDag, sem: &[[u64; 4]]) -> Self {
        let axiom_seq_hashes: Vec<[u64; 4]> = dag
            .axs
            .iter()
            .map(|&(ah, ac)| {
                let hs = sem[ah as usize];
                let cs = sem[ac as usize];
                ts12([hs[0], hs[1], hs[2], hs[3], cs[0], cs[1], cs[2], cs[3]])
            })
            .collect();
        let leaves: Vec<[u64; 4]> = if axiom_seq_hashes.is_empty() {
            vec![[0; 4]]
        } else {
            axiom_seq_hashes
                .iter()
                .enumerate()
                .map(|(i, sh)| ts12([DOM_HOL_LEAF, i as u64, sh[0], sh[1], sh[2], sh[3], 0, 0]))
                .collect()
        };
        let merkle = MerkleTable::build(&leaves);
        let tables_digest = hash_hol_tables(&dag.w.tb);
        let td = digest48_to_words(&tables_digest);
        let ns_packed = pack32(dag.w.tb.names.len() as u64, dag.w.tb.strs.len() as u64);
        let tf = ts12([DOM_HOL_ROOT ^ 2, ns_packed, td[0], td[1], td[2], td[3], td[4], td[5]]);
        let lo = ts12([
            DOM_HOL_ROOT,
            merkle.depth as u64,
            ns_packed,
            tf[0],
            merkle.root[0],
            merkle.root[1],
            merkle.root[2],
            merkle.root[3],
        ]);
        let hi = ts12([
            DOM_HOL_ROOT ^ 1,
            merkle.root[0],
            merkle.root[1],
            merkle.root[2],
            merkle.root[3],
            tf[1],
            tf[2],
            tf[3] ^ lo[0],
        ]);
        let w5 = (hi[1] & !0xFF) | ((merkle.depth as u64) & 0xFF);
        let theory_root = words_to_digest48([lo[0], lo[1], lo[2], lo[3], hi[0], w5]);
        Self {
            tables: dag.w.tb.clone(),
            tables_digest,
            axiom_seq_hashes,
            merkle,
            theory_root,
        }
    }
}

/// Build the `sem_vm` arena and execute `zkhol_semvm.sembook` natively on a `PanZk.ZkHol` [`HolDag`].
pub fn execute_hol_semvm(
    dag: &HolDag,
    theory: &HolTheory,
    target_step_idx: usize,
) -> Result<(SemExecution, BinDigest), ZoleanError> {
    execute_hol_semvm_with_bus(dag, theory, target_step_idx, &[])
}

/// Build the `sem_vm` arena and execute `zkhol_semvm.sembook` natively with optional
/// `DRGLINK/BUS/v1` [`BusPortDir::Export`] bus ports (`R_11: zhFoldBusSrc`).
pub fn execute_hol_semvm_with_bus(
    dag: &HolDag,
    theory: &HolTheory,
    target_step_idx: usize,
    bus_ports: &[ZoleanBusWitness],
) -> Result<(SemExecution, BinDigest), ZoleanError> {
    let image = hol_input_image(dag, theory, target_step_idx, bus_ports)?;
    let exec = zkhol_semvm_program().execute(0, image.header, 0, 1u64 << 30, image.pre, image.words)?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(ZoleanError::ExecutionTrapped(exec.statement.outcome));
    }
    debug_assert_eq!(exec.statement.settled_root, image.settled);
    Ok((exec, image.goal))
}

/// The most rows `zkhol_semvm` reads from each of a DAG's tables: the fields of the bundle's cell 13 that hold the
/// lengths (`PanZk.ZkLean.SemVmBook.holCountA` and its neighbours).
pub const HOL_ARENA_ROWS_MAX: usize = (1 << 20) - 1;
pub const HOL_MEMO_ROWS_MAX: usize = (1 << 24) - 1;
pub const HOL_STEP_ROWS_MAX: usize = (1 << 20) - 1;
/// The sorted environment entries, their two sentinels among them.
pub const HOL_ENV_ROWS_MAX: usize = (1 << 24) - 1;

/// Immutable input to the HOL book, before any execution. An environment
/// observation is relative to this image and is not a proof of the theorem.
pub struct HolInputImage {
    words: Vec<u64>,
    header: u64,
    pre: [u64; 4],
    settled: [u64; 4],
    goal: BinDigest,
    bundle: u64,
    entries: u64,
    certificates: u64,
    count: usize,
}

impl HolInputImage {
    /// Sorted non-sentinel entries, indexed from zero.
    pub fn environment_len(&self) -> usize {
        self.count - 2
    }

    /// The requested tuple comes from the certificate table independently
    /// of the region's item input. No region is evaluated to decide the goal.
    pub fn environment(&self, index: usize) -> Option<crate::word_ivc::arena::projection::ArenaQuery<'_>> {
        // R_0 and R_3 establish these bounds on a whole-book run.
        // Standalone observations take them from this immutable image.
        let encoded = self.words[2 * self.bundle as usize + 26] >> 40;
        if index >= self.environment_len() || encoded as usize != self.count {
            return None;
        }
        let ptr = |array: u64| self.words[2 * (array as usize + index + 1) + 1];
        let offset = 2 * ptr(self.certificates) as usize;
        Some(crate::word_ivc::arena::projection::ArenaQuery {
            program: zkhol_semvm_program(),
            entry: 9,
            args: [ptr(self.entries), self.bundle],
            image: &self.words,
            expected: self.words[offset..offset + 4].try_into().ok()?,
        })
    }
}

pub fn hol_input_image(
    dag: &HolDag,
    theory: &HolTheory,
    target_step_idx: usize,
    bus_ports: &[ZoleanBusWitness],
) -> Result<HolInputImage, ZoleanError> {
    if bus_ports.iter().any(|p| p.direction != BusPortDir::Export) {
        return Err(ZoleanError::InvalidWitness(
            "zkHolSemBook only permits BusPortDir::Export ports".into(),
        ));
    }
    if dag.w.ar.is_empty() || dag.steps.is_empty() || target_step_idx >= dag.steps.len() {
        return Err(ZoleanError::InvalidWitness("invalid HOL DAG sizes".into()));
    }
    let sem = hol_node_sem_hash(&dag.w.ar)?;
    let node_packed: Vec<[u64; 2]> = dag.w.ar.iter().map(HolNode::pack).collect();
    let memo_packed: Vec<(u64, u64, u64)> = dag
        .w
        .memo
        .iter()
        .map(|m| {
            let mw0 = pack32(m.kind as u64, m.cut as u64);
            let mw1 = pack32(m.src as u64, m.env as u64);
            (mw0, mw1, m.dst as u64)
        })
        .collect();

    // Build sentinel-bracketed strictly sorted `envCertArr` from `dag.w.ty_envs` and `dag.w.fv_envs`:
    let mut env_pairs: Vec<(u64, u32)> = Vec::new();
    for (eid, env_list) in dag.w.ty_envs.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for &(s, ty_h) in env_list {
            if seen.insert(s) {
                let hi = ((eid as u64) & 0x3FFF_FFFF) | 0x4000_0000;
                env_pairs.push((pack32(s as u64, hi), ty_h));
            }
        }
    }
    for (eid, env_list) in dag.w.fv_envs.iter().enumerate() {
        let mut seen = BTreeSet::new();
        for &(fv_h, tm_h) in env_list {
            if seen.insert(fv_h) {
                let hi = ((eid as u64) & 0x3FFF_FFFF) | 0x4000_0000 | 0x8000_0000;
                env_pairs.push((pack32(fv_h as u64, hi), tm_h));
            }
        }
    }
    env_pairs.sort_by_key(|&(k, _)| k);
    let mut all_env_rows: Vec<(u64, u64)> = Vec::with_capacity(env_pairs.len() + 2);
    all_env_rows.push((0, 0));
    for (k, v) in env_pairs {
        all_env_rows.push((k, v as u64));
    }
    all_env_rows.push((u64::MAX, 0));

    for (table, len, max) in [
        ("arena", dag.w.ar.len(), HOL_ARENA_ROWS_MAX),
        ("memo", dag.w.memo.len(), HOL_MEMO_ROWS_MAX),
        ("step", dag.steps.len(), HOL_STEP_ROWS_MAX),
        ("environment", all_env_rows.len(), HOL_ENV_ROWS_MAX),
    ] {
        if len > max {
            return Err(ZoleanError::InvalidWitness(format!(
                "HOL {table} table has {len} rows; zkhol_semvm takes at most {max}"
            )));
        }
    }

    let mut ar = ArenaBuilder::new();
    // Pre-allocate `hdrPtr` at fixed cell `2` so `entry_arg0` never leaks initial-arena size!
    let hdr_ptr = ar.alloc_even_words(&[0u64; 16]);
    let bundle_ptr = ar.alloc_even_words(&[0u64; 30]);

    // 0. Allocate `PointerLinkCo`-pinned certified tables (`nodeCertArr`, `memoCertArr`, `stepCertArr`, `envCertArr`):
    let mut node_cert_elems = Vec::with_capacity(dag.w.ar.len());
    for (i, &[w0, w1]) in node_packed.iter().enumerate() {
        let nh = sem[i];
        let rec = ar.alloc_even_words(&[w0, w1, 0, 0, nh[0], nh[1], nh[2], nh[3]]);
        node_cert_elems.push((0u64, rec));
    }
    let node_cert_arr = ar.alloc_pairs(&node_cert_elems);

    let mut memo_cert_elems = Vec::with_capacity(memo_packed.len());
    for &(mw0, mw1, dst) in &memo_packed {
        let rec = ar.alloc_even_words(&[mw0, mw1, dst, 0]);
        memo_cert_elems.push((0u64, rec));
    }
    let memo_cert_arr = ar.alloc_pairs(&memo_cert_elems);

    let mut step_cert_elems = Vec::with_capacity(dag.steps.len());
    for s in &dag.steps {
        let rec = ar.alloc_even_words(&[s.hyps as u64, s.concl as u64, 0, 0]);
        step_cert_elems.push((0u64, rec));
    }
    let step_cert_arr = ar.alloc_pairs(&step_cert_elems);

    let mut env_cert_elems = Vec::with_capacity(all_env_rows.len());
    for &(k64, val) in &all_env_rows {
        let rec = ar.alloc_even_words(&[k64, val, 0, 0]);
        env_cert_elems.push((0u64, rec));
    }
    let env_cert_arr = ar.alloc_pairs(&env_cert_elems);

    // 1. `nodeArr` (`R_4: hol_node`):
    let mut node_elems = Vec::with_capacity(dag.w.ar.len());
    for (i, witness) in dag.w.binder_witnesses().enumerate() {
        let [w0, w1] = node_packed[i];
        let bv_memo_idx = witness.unwrap_or(0) as u64;
        let item_ptr = ar.alloc_even_words(&[i as u64, w0, w1, bv_memo_idx]);
        node_elems.push((4u64, item_ptr));
    }
    let node_arr = ar.alloc_pairs(&node_elems);

    // 2. `nodeSortArr` (`R_5: hol_sort`): sort `(w0, w1)` in strictly increasing 128-bit lex order!
    let mut perm: Vec<usize> = (0..dag.w.ar.len()).collect();
    perm.sort_by_key(|&i| (node_packed[i][0], node_packed[i][1]));
    let node_sort_elems: Vec<(u64, u64)> = perm.iter().map(|&orig_idx| (0u64, orig_idx as u64)).collect();
    let node_sort_arr = ar.alloc_pairs(&node_sort_elems);

    // 3. `envArr` (`R_9: hol_env_entry`):
    let mut env_elems = Vec::with_capacity(all_env_rows.len());
    for (i, &(k64, val)) in all_env_rows.iter().enumerate() {
        let item_ptr = ar.alloc_even_words(&[i as u64, k64, val, 0]);
        env_elems.push((9u64, item_ptr));
    }
    let env_arr = ar.alloc_pairs(&env_elems);

    // 4. `memoArr` (`R_6: hol_memo`):
    let memo_uses = |w: &zkhol::Witness, m: &HolMRow| -> (bool, bool, bool) {
        let sv = w.view_at(m.src);
        let rng_gt = u64::from(w.rng_at(m.src)) > u64::from(m.cut);
        match m.kind {
            zkhol::K_TSUB | zkhol::K_BVOK => {
                if !rng_gt {
                    (false, false, false)
                } else {
                    match sv {
                        HolView::App(..) => (true, true, false),
                        HolView::Abs(..) => (true, false, false),
                        _ => (false, false, false),
                    }
                }
            }
            zkhol::K_CLOSE | zkhol::K_NFREE | zkhol::K_FSUB => match sv {
                HolView::App(..) => (true, true, false),
                HolView::Abs(..) => (true, false, false),
                _ => (false, false, false),
            },
            zkhol::K_TYINST => match sv {
                HolView::TyOp1(..) => (true, false, false),
                HolView::TyOp2(..) => (true, true, false),
                _ => (false, false, false),
            },
            zkhol::K_TMINST => match sv {
                HolView::Const(..) | HolView::Fvar(..) | HolView::Bvar(..) => (true, false, false),
                HolView::App(..) | HolView::Abs(..) => (true, true, true),
                _ => (false, false, false),
            },
            zkhol::K_MEM => match sv {
                HolView::HCons(hd, _) => (m.env != hd, false, false),
                _ => (false, false, false),
            },
            zkhol::K_SUB => match sv {
                HolView::HCons(hd, _) => {
                    let skip = m.cut != 0 && u64::from(hd) + 1 == u64::from(m.cut);
                    (!skip, true, false)
                }
                _ => (false, false, false),
            },
            zkhol::K_NFREEL => match sv {
                HolView::HCons(..) => (true, true, false),
                _ => (false, false, false),
            },
            zkhol::K_MAPSUB => match sv {
                HolView::HCons(..) => (true, true, true),
                _ => (false, false, false),
            },
            _ => (false, false, false),
        }
    };

    let mut memo_elems = Vec::with_capacity(dag.w.memo.len());
    for (j, m) in dag.w.memo.iter().enumerate() {
        let (u1, u2, u3) = memo_uses(&dag.w, m);
        let flags = (u64::from(u1)) | (u64::from(u2) << 1) | (u64::from(u3) << 2);
        let hdr = pack32(j as u64, flags);
        let (mw0, mw1, dst) = memo_packed[j];
        let mw2 = pack32(dst, m.m1 as u64);
        let env_look_word = if (m.kind == zkhol::K_TYINST && matches!(dag.w.view_at(m.src), HolView::TyVar(_)))
            || (m.kind == zkhol::K_FSUB && matches!(dag.w.view_at(m.src), HolView::Fvar(..)))
        {
            let is_fv = m.kind == zkhol::K_FSUB;
            let key32 = if is_fv { m.src as u64 } else { dag.w.ar[m.src as usize].a as u64 };
            let hi = ((m.env as u64) & 0x3FFF_FFFF)
                | 0x4000_0000
                | (if is_fv { 0x8000_0000 } else { 0 });
            let qk = pack32(key32, hi);
            match all_env_rows.binary_search_by_key(&qk, |&(k, _)| k) {
                Ok(e_idx) => pack32(e_idx as u64, 1),
                Err(ins_idx) => pack32((ins_idx - 1) as u64, 0),
            }
        } else {
            0
        };
        let item_ptr = ar.alloc_even_words(&[
            hdr,
            mw0,
            mw1,
            mw2,
            pack32(m.m2 as u64, m.m3 as u64),
            env_look_word,
            0,
            0,
        ]);
        memo_elems.push((6u64, item_ptr));
    }
    let memo_arr = ar.alloc_pairs(&memo_elems);

    // 5. `stepArr` (`R_7: hol_step`):
    let mut step_elems = Vec::with_capacity(dag.steps.len());
    for (k, s) in dag.steps.iter().enumerate() {
        let ax_path = if s.rule == 10 {
            ar.alloc_merkle_path(&theory.merkle.path((s.aux as usize).min((1usize << theory.merkle.depth) - 1)))
        } else {
            0
        };
        let item_ptr = ar.alloc_even_words(&[
            k as u64,
            pack32(s.rule as u64, s.aux as u64),
            pack32(s.p0 as u64, s.p1 as u64),
            pack32(s.hyps as u64, s.concl as u64),
            pack32(s.o1 as u64, s.o2 as u64),
            pack32(s.o3 as u64, s.o4 as u64),
            ax_path,
            0,
        ]);
        step_elems.push((7u64, item_ptr));
    }
    let step_arr = ar.alloc_pairs(&step_elems);

    let arrs_ptr = ar.alloc_pairs(&[(node_arr, memo_arr), (step_arr, env_arr)]);
    let sort_ptrs = ar.alloc_pairs(&[
        (node_sort_arr, 0),
        (dag.w.ty_envs.len() as u64, dag.w.fv_envs.len() as u64),
    ]);

    let depths_word = (theory.merkle.depth as u64)
        | (tree_depth(dag.w.ar.len()) << 8)
        | (tree_depth(dag.w.memo.len()) << 16)
        | (tree_depth(dag.steps.len()) << 24)
        | (tree_depth(all_env_rows.len()) << 32)
        | ((all_env_rows.len() as u64) << 40);
    let counts_word = (dag.w.ar.len() as u64)
        | ((dag.w.memo.len() as u64) << 20)
        | ((dag.steps.len() as u64) << 44);

    let port_arr = if bus_ports.is_empty() {
        0u64
    } else {
        let mut port_elems = Vec::with_capacity(bus_ports.len());
        for (slot, p) in bus_ports.iter().enumerate() {
            let dir_slot = p.direction.bit() | ((slot as u64) << 1);
            let c48 = digest48_to_words(&p.commit48());
            let p_ptr = ar.alloc_even_words(&[
                dir_slot,
                p.schema,
                c48[4],
                c48[5],
                p.payload_words[0],
                p.payload_words[1],
                p.payload_words[2],
                p.payload_words[3],
                p.salt[0],
                p.salt[1],
                p.salt[2],
                p.salt[3],
            ]);
            port_elems.push((0u64, p_ptr));
        }
        ar.alloc_pairs(&port_elems)
    };

    let bw_off = (bundle_ptr as usize) * 2;
    let td_w = digest48_to_words(&theory.tables_digest);
    ar.words[bw_off..bw_off + 4].copy_from_slice(&theory.merkle.root);
    ar.words[bw_off + 4] = node_cert_arr;
    ar.words[bw_off + 5] = memo_cert_arr;
    ar.words[bw_off + 6] = step_cert_arr;
    ar.words[bw_off + 7] = env_cert_arr;
    ar.words[bw_off + 8..bw_off + 12].copy_from_slice(&[0; 4]);
    ar.words[bw_off + 12..bw_off + 18].copy_from_slice(&td_w);
    ar.words[bw_off + 18..bw_off + 24].copy_from_slice(&[0; 6]);
    ar.words[bw_off + 20] = bus_ports.len() as u64;
    ar.words[bw_off + 21] = port_arr;
    ar.words[bw_off + 24] = dag.w.tb.names.len() as u64;
    ar.words[bw_off + 25] = dag.w.tb.strs.len() as u64;
    ar.words[bw_off + 26] = depths_word;
    ar.words[bw_off + 27] = counts_word;
    ar.words[bw_off + 28] = arrs_ptr;
    ar.words[bw_off + 29] = sort_ptrs;

    let t_step = &dag.steps[target_step_idx];
    let goal_hash48 = sequent_from_hashes(&sem, t_step.hyps, t_step.concl);

    let tr_w = digest48_to_words(&theory.theory_root);
    let gh_w = digest48_to_words(&goal_hash48);
    let th_ax_count = theory.axiom_seq_hashes.len().max(1) as u64;
    let hd_off = (hdr_ptr as usize) * 2;
    ar.words[hd_off..hd_off + 16].copy_from_slice(&[
        tr_w[0],
        tr_w[1],
        tr_w[2],
        tr_w[3],
        tr_w[4],
        tr_w[5],
        th_ax_count,
        bundle_ptr,
        gh_w[0],
        gh_w[1],
        gh_w[2],
        gh_w[3],
        gh_w[4],
        gh_w[5],
        target_step_idx as u64,
        0,
    ]);

    let pub_ports: Vec<ZoleanBusPort> = bus_ports.iter().map(ZoleanBusWitness::to_public).collect();
    let bus_acc = fold_bus_port_commits(&pub_ports);
    let (pre_root, expected_settled) =
        compute_zolean_roots(&theory.theory_root, bus_acc, &goal_hash48, 0);
    Ok(HolInputImage {
        words: ar.finish(),
        header: hdr_ptr,
        pre: pre_root,
        settled: expected_settled,
        goal: goal_hash48,
        bundle: bundle_ptr,
        entries: env_arr,
        certificates: env_cert_arr,
        count: all_env_rows.len(),
    })
}

// ------------------------------------------------------------------------------------------------
// First-Class `.zolean` Certificate (`ZoleanCert`) on `dsig_binfield::wire::{Writer, Reader}`
// ------------------------------------------------------------------------------------------------

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZoleanDomain {
    ZkLean = 0,
    ZkHol = 1,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZoleanEntryMode {
    Theorem,
    /// `R_15: reflect_goal` before the root: every argument of the goal is a closed constructor normal form.
    Reflected,
    /// In-circuit custom user inductive kernel checker + theorem proof (`R_23: custom_ind_root`,
    /// `mode_flag = 2`), authenticating against the verifier's base `EnvRoot` with zero pre-trusted
    /// custom inductive axioms!
    CustomInductive,
}

/// Optional `CondSClkEnvelope` smooth bucket padding envelope (Fable `T6`) hiding exact region
/// rule histograms across different private proofs in the same complexity bucket!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZoleanSmoothBucket {
    pub region_lane_vars: Vec<u8>,
    pub arena_log_k: u8,
    pub hash_log_instances: u8,
    pub fuel_bucket: u64,
}

/// The 2-bit capacity tier (even `log2`) that holds `lv`, at least `min_even`.
fn quant2(lv: u8, min_even: u8) -> u8 {
    lv.max(min_even).next_multiple_of(2)
}

/// [`quant2`] on the odd powers: steps of the same size, so a padded count shows as much, between other counts.
fn quant2_odd(lv: u8, min_odd: u8) -> u8 {
    quant2(lv + 1, min_odd + 1) - 1
}

/// Tiers of `R_8..R_11` in `zkLeanSemBook` from the `log2` of their padded counts. `R_11`, whose lane is as wide as the other three's
/// together, takes the odd powers: the certificates of the verifier keys run it 5,500 to 6,800 times, which the even ones pad to 16,384.
fn lean_rule_tiers(own: [u8; 4]) -> [u8; 4] {
    let largest = own.into_iter().fold(4, |m, lv| m.max(quant2(lv, 4)));
    let [a, b, c, widest] = own;
    let [a, b, c] = [a, b, c].map(|lv| quant2(lv, largest.saturating_sub(4).max(4)));
    [a, b, c, quant2_odd(widest, largest.saturating_sub(3).max(5))]
}

impl ZoleanSmoothBucket {
    pub fn to_envelope(&self) -> CondSClkEnvelope {
        CondSClkEnvelope {
            region_lane_vars: self.region_lane_vars.iter().map(|&v| v as usize).collect(),
            arena: Some(ArenaShape { log_k: self.arena_log_k as usize }),
            hash_log_instances: Some(self.hash_log_instances as usize),
            fuel_bucket: Some(EnvelopeBucket::new(self.fuel_bucket)),
        }
    }

    /// Standard smooth uniform-rule-hiding bucket for `ZkLean` / `ZkHol` theorem proofs (`Fable T6`
    /// + `M-01`): activates every region (`Some(lv)` with `lv >= 3`) so rule presence never leaks.
    ///
    /// The kernel rule regions of `zkHolSemBook` (`R_1..R_10`) share one tier. Those of
    /// `zkLeanSemBook` (`R_8..R_11`) each take their own 2-bit tier, at least a sixteenth of the
    /// largest (an eighth for `R_11`, on the odd powers): one row of `R_11` is five of `R_9`, and padding a
    /// region that ran 3,600 times to the 65,536 lanes of its neighbour was most of the committed trace.
    /// What a certificate shows of the rule histogram is therefore, per region, which of three sizes, each
    /// four times the one before, its padded count has.
    pub fn for_execution(prog: &SemVmProgram, exec: &SemExecution) -> Self {
        let raw_lv = |cnt: usize| -> u8 {
            let n = cnt.max(8).next_power_of_two();
            (n.trailing_zeros() as u8).max(3)
        };
        let quant3 = |lv: u8| -> u8 {
            let v = lv.max(3);
            v.div_ceil(3) * 3
        };
        let mut region_lane_vars: Vec<u8> =
            exec.activation_counts.iter().map(|&c| raw_lv(c)).collect();
        if region_lane_vars.len() == 25 {
            // `zkLeanSemBook` (25 regions `R_0..R_24`):
            // - Control/rare, custom-inductive & port regions `{0, 3, 14, 15, 16, 17..24}` quantized to coarse 3-bit tiers `{3, 6, 9, ...}`
            // - Judgement rule regions `{8, 9, 10, 11}` in 2-bit tiers, at most two tiers below the largest, `R_11` on the odd powers
            // - Table/AST/lookup regions `{1, 2, 4, 5, 6, 7, 12, 13}` in 2-bit tiers, `R_7` and `R_13` on the odd
            //   powers: the certificates of the verifier keys run them 19,000 to 26,000 and 101,000 to 128,000 times, which
            //   the even ones pad to 65,536 and 262,144.
            let own = [8usize, 9, 10, 11].map(|k| region_lane_vars[k]);
            region_lane_vars[8..12].copy_from_slice(&lean_rule_tiers(own));
            for k in [0usize, 3, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24] {
                region_lane_vars[k] = quant3(region_lane_vars[k]);
            }
            for k in [1usize, 2, 4, 5, 6, 12] {
                region_lane_vars[k] = quant2(region_lane_vars[k], 4);
            }
            for k in [7usize, 13] {
                region_lane_vars[k] = quant2_odd(region_lane_vars[k], 5);
            }
        } else if region_lane_vars.len() == 12 {
            // `zkHolSemBook`: `R_0` and `R_11` at 3-bit control tier; `R_1..R_10` unified to ONE shared tier!
            let hol_lv = quant2(
                (1usize..=10)
                    .map(|k| region_lane_vars[k])
                    .max()
                    .unwrap_or(4),
                4,
            );
            region_lane_vars[0] = quant3(region_lane_vars[0]);
            for lv in &mut region_lane_vars[1..=10] {
                *lv = hol_lv;
            }
            region_lane_vars[11] = quant3(region_lane_vars[11]);
        } else {
            for lv in &mut region_lane_vars {
                *lv = quant2(*lv, 4);
            }
        }
        let arena_words = exec.arena_words.len().max(64).next_power_of_two();
        let log_k = quant2(arena_words.trailing_zeros() as u8, 8);
        let hash_n = exec.hash_ops.len().max(16).next_power_of_two();
        let hash_log = quant2(hash_n.trailing_zeros() as u8, 6);
        let env_tmp = CondSClkEnvelope::new(
            region_lane_vars.iter().map(|&v| v as usize).collect(),
            Some(ArenaShape { log_k: log_k as usize }),
            Some(hash_log as usize),
        );
        let ceil_fuel = env_tmp.resolved_fuel_bucket(prog).fuel_envelope;
        Self {
            region_lane_vars,
            arena_log_k: log_k,
            hash_log_instances: hash_log,
            fuel_bucket: ceil_fuel,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZoleanProof {
    BinPcs(SemVmBinPcsProof),
    Zk(SemVmZkProof),
}

/// Proof-carrying `.zolean` theorem certificate bundle on [`dsig_binfield::wire`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZoleanCert {
    pub domain: ZoleanDomain,
    pub entry_mode: ZoleanEntryMode,
    pub book_digest: BinDigest,
    pub env_root: BinDigest,
    pub goal_expr_hash: BinDigest,
    pub bus_port_commits: Vec<ZoleanBusPort>,
    pub smooth_bucket: Option<ZoleanSmoothBucket>,
    pub entry_arg0: u64,
    pub fuel_limit: u64,
    pub ret0: u64,
    pub fuel_remaining: u64,
    pub proof: ZoleanProof,
}

impl ZoleanCert {
    pub fn prove_zklean_binpcs(
        env: &HolographicEnv,
        wit: &ZoleanWitness,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = wit.execute(env)?;
        let prog = zklean_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkLean,
            wit.entry_mode(),
            *prog.book_digest(),
            env.env_root,
            goal_hash,
            wit.public_bus_ports(),
            None,
            &exec.statement,
            ZoleanProof::BinPcs(pf),
        ))
    }

    // A kept certificate owns its witness. Retain just the public metadata and
    // execution when constructing the padded tables and proving the statement.
    fn prove_zklean_hiding(
        env: &HolographicEnv,
        witness: impl std::borrow::Borrow<ZoleanWitness>,
        profile: BinZkProfile,
        randomness: SemRandomness,
        padding: impl FnOnce(&SemVmProgram, &SemExecution) -> Option<ZoleanSmoothBucket>,
    ) -> Result<Self, ZoleanError> {
        let wit = witness.borrow();
        let (exec, goal_hash) = wit.execute(env)?;
        let mode = wit.entry_mode();
        let ports = wit.public_bus_ports();
        drop(witness);

        let prog = zklean_semvm_program();
        let bucket = padding(prog, &exec);
        let envelope = bucket.as_ref().map(ZoleanSmoothBucket::to_envelope);
        let dest = dsig_binfield::Destination::Offchain;
        let policy = match &envelope {
            Some(e) => SemHidingPolicy::oblivious(profile, dest, e),
            None => SemHidingPolicy::new(profile, dest),
        };
        let statement = envelope.as_ref().map(|e| e.quantize_statement(prog, &exec.statement));
        let pf = prog.prove(&exec, &SemProveOptions { policy, randomness, device: Default::default() })?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkLean,
            mode,
            *prog.book_digest(),
            env.env_root,
            goal_hash,
            ports,
            bucket,
            statement.as_ref().unwrap_or(&exec.statement),
            ZoleanProof::Zk(pf),
        ))
    }

    pub fn prove_zklean_zk(
        env: &HolographicEnv,
        wit: &ZoleanWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        Self::prove_zklean_hiding(env, wit, profile, SemRandomness::CallerEntropy(seed), |_, _| None)
    }

    /// Reproducible fixed-seed variant of [`Self::prove_zklean_zk`] for differential parity tests
    /// and deterministic benchmarks (never use in production).
    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn prove_zklean_zk_with_fixed_seed_for_testing(
        env: &HolographicEnv,
        wit: &ZoleanWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        Self::prove_zklean_hiding(env, wit, profile, SemRandomness::FixedSeedForTesting(seed), |_, _| None)
    }

    /// Prove in zero-knowledge WITH `CondSClkEnvelope` smooth-bucket padding (`Fable T6`),
    /// hiding exact rule activation histograms across private proofs inside `bucket`!
    pub fn prove_zklean_zk_oblivious(
        env: &HolographicEnv,
        wit: &ZoleanWitness,
        bucket: ZoleanSmoothBucket,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        Self::prove_zklean_hiding(env, wit, profile, SemRandomness::CallerEntropy(seed), |_, _| Some(bucket))
    }

    /// Prove in zero-knowledge WITH automatic uniform smooth-bucket padding (`M-01` / `Fable T6`),
    /// hiding rule presence and exact rule histograms across private proofs!
    pub fn prove_zklean_zk_padded(
        env: &HolographicEnv,
        wit: &ZoleanWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        Self::prove_zklean_hiding(env, wit, profile, SemRandomness::CallerEntropy(seed), |prog, exec| {
            Some(ZoleanSmoothBucket::for_execution(prog, exec))
        })
    }

    /// Prove an in-circuit custom user inductive block + theorem (`R_23: custom_ind_root`) via
    /// non-hiding BinPCS against `base_env.env_root` (`0` pre-trusted custom inductive axioms).
    pub fn prove_zklean_custom_inductive_binpcs(
        base_env: &HolographicEnv,
        wit: &CustomInductiveWitness,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = wit.execute(base_env)?;
        let prog = zklean_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkLean,
            ZoleanEntryMode::CustomInductive,
            *prog.book_digest(),
            base_env.env_root,
            goal_hash,
            wit.public_bus_ports(),
            None,
            &exec.statement,
            ZoleanProof::BinPcs(pf),
        ))
    }

    /// Prove an in-circuit custom user inductive block + theorem (`R_23: custom_ind_root`) in
    /// hiding zero-knowledge against `base_env.env_root` (`0` pre-trusted custom inductive axioms).
    pub fn prove_zklean_custom_inductive_zk(
        base_env: &HolographicEnv,
        wit: &CustomInductiveWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = wit.execute(base_env)?;
        let prog = zklean_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkLean,
            ZoleanEntryMode::CustomInductive,
            *prog.book_digest(),
            base_env.env_root,
            goal_hash,
            wit.public_bus_ports(),
            None,
            &exec.statement,
            ZoleanProof::Zk(pf),
        ))
    }

    /// Prove an in-circuit custom user inductive block + theorem (`R_23: custom_ind_root`) in
    /// hiding zero-knowledge WITH automatic uniform smooth-bucket padding (`Fable T6`).
    pub fn prove_zklean_custom_inductive_zk_padded(
        base_env: &HolographicEnv,
        wit: &CustomInductiveWitness,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = wit.execute(base_env)?;
        let prog = zklean_semvm_program();
        let bucket = ZoleanSmoothBucket::for_execution(prog, &exec);
        let env_cfg = bucket.to_envelope();
        let q_stmt = env_cfg.quantize_statement(prog, &exec.statement);
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &env_cfg), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkLean,
            ZoleanEntryMode::CustomInductive,
            *prog.book_digest(),
            base_env.env_root,
            goal_hash,
            wit.public_bus_ports(),
            Some(bucket),
            &q_stmt,
            ZoleanProof::Zk(pf),
        ))
    }

    pub fn prove_zkhol_binpcs(
        dag: &HolDag,
        theory: &HolTheory,
        target_step_idx: usize,
        target: BinTarget,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = execute_hol_semvm(dag, theory, target_step_idx)?;
        let prog = zkhol_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkHol,
            ZoleanEntryMode::Theorem,
            *prog.book_digest(),
            theory.theory_root,
            goal_hash,
            Vec::new(),
            None,
            &exec.statement,
            ZoleanProof::BinPcs(pf),
        ))
    }

    pub fn prove_zkhol_zk(
        dag: &HolDag,
        theory: &HolTheory,
        target_step_idx: usize,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = execute_hol_semvm(dag, theory, target_step_idx)?;
        let prog = zkhol_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkHol,
            ZoleanEntryMode::Theorem,
            *prog.book_digest(),
            theory.theory_root,
            goal_hash,
            Vec::new(),
            None,
            &exec.statement,
            ZoleanProof::Zk(pf),
        ))
    }

    /// Prove HOL derivation in zero-knowledge WITH explicit `CondSClkEnvelope` smooth-bucket padding.
    pub fn prove_zkhol_zk_oblivious(
        dag: &HolDag,
        theory: &HolTheory,
        target_step_idx: usize,
        bucket: ZoleanSmoothBucket,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = execute_hol_semvm(dag, theory, target_step_idx)?;
        let prog = zkhol_semvm_program();
        let env_cfg = bucket.to_envelope();
        let q_stmt = env_cfg.quantize_statement(prog, &exec.statement);
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &env_cfg), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkHol,
            ZoleanEntryMode::Theorem,
            *prog.book_digest(),
            theory.theory_root,
            goal_hash,
            Vec::new(),
            Some(bucket),
            &q_stmt,
            ZoleanProof::Zk(pf),
        ))
    }

    /// Prove HOL derivation in zero-knowledge WITH automatic uniform smooth-bucket padding (`M-01`),
    /// hiding exact region activation counts and fuel expenditure!
    pub fn prove_zkhol_zk_padded(
        dag: &HolDag,
        theory: &HolTheory,
        target_step_idx: usize,
        profile: BinZkProfile,
        seed: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = execute_hol_semvm(dag, theory, target_step_idx)?;
        let prog = zkhol_semvm_program();
        let bucket = ZoleanSmoothBucket::for_execution(prog, &exec);
        let env_cfg = bucket.to_envelope();
        let q_stmt = env_cfg.quantize_statement(prog, &exec.statement);
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &env_cfg), seed))?;
        Ok(Self::from_exec(
            ZoleanDomain::ZkHol,
            ZoleanEntryMode::Theorem,
            *prog.book_digest(),
            theory.theory_root,
            goal_hash,
            Vec::new(),
            Some(bucket),
            &q_stmt,
            ZoleanProof::Zk(pf),
        ))
    }

    /// Prove a HOL derivation in hiding zero-knowledge (`ZKU1`) while exporting its
    /// authenticated sequent hash on `DRGLINK/BUS/v1` [`BusPortDir::Export`] ports (`R_11: zhFoldBusSrc`).
    pub fn prove_zkhol_zk_with_bus(
        dag: &HolDag,
        theory: &HolTheory,
        target_step_idx: usize,
        bus_ports: &[ZoleanBusWitness],
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<Self, ZoleanError> {
        let (exec, goal_hash) = execute_hol_semvm_with_bus(dag, theory, target_step_idx, bus_ports)?;
        let prog = zkhol_semvm_program();
        let pf = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), caller_entropy))?;
        let pub_ports: Vec<ZoleanBusPort> =
            bus_ports.iter().map(ZoleanBusWitness::to_public).collect();
        Ok(Self::from_exec(
            ZoleanDomain::ZkHol,
            ZoleanEntryMode::Theorem,
            *prog.book_digest(),
            theory.theory_root,
            goal_hash,
            pub_ports,
            None,
            &exec.statement,
            ZoleanProof::Zk(pf),
        ))
    }

    #[allow(clippy::too_many_arguments)]
    fn from_exec(
        domain: ZoleanDomain,
        entry_mode: ZoleanEntryMode,
        book_digest: BinDigest,
        env_root: BinDigest,
        goal_expr_hash: BinDigest,
        bus_port_commits: Vec<ZoleanBusPort>,
        smooth_bucket: Option<ZoleanSmoothBucket>,
        stmt: &SemVmStatement,
        proof: ZoleanProof,
    ) -> Self {
        Self {
            domain,
            entry_mode,
            book_digest,
            env_root,
            goal_expr_hash,
            bus_port_commits,
            smooth_bucket,
            entry_arg0: stmt.arg0,
            fuel_limit: stmt.fuel_limit,
            ret0: stmt.ret0,
            fuel_remaining: stmt.fuel_out,
            proof,
        }
    }

    /// Check the proof against the statement the certificate itself carries: its `env_root`, its
    /// `goal_expr_hash` and its bus ports, under the embedded `SemBook`, with `SemOutcome::Ok`.
    ///
    /// This is NOT a theorem check. The environment root and the goal are whatever the prover
    /// wrote into the certificate, and `ImportHyp` ports are accepted, so the goal may rest on
    /// hypotheses nobody has proved. Use [`Self::verify_closed`] to check a theorem; use this only
    /// where the caller compares the statement and discharges every import itself.
    pub fn verify_with_open_imports(
        &self,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        let prog = match self.domain {
            ZoleanDomain::ZkLean => zklean_semvm_program(),
            ZoleanDomain::ZkHol => {
                if self
                    .bus_port_commits
                    .iter()
                    .any(|p| p.direction != BusPortDir::Export)
                    || !matches!(self.entry_mode, ZoleanEntryMode::Theorem)
                {
                    return Err(ZoleanError::Codec);
                }
                zkhol_semvm_program()
            }
        };
        if self.book_digest != *prog.book_digest() {
            return Err(ZoleanError::BookDigestMismatch);
        }
        let (entry_region, expected_entry_arg0, mode_flag) = match self.entry_mode {
            ZoleanEntryMode::Theorem => (0u64, 2u64, 0u64),
            ZoleanEntryMode::Reflected => (15u64, 10u64, 1u64),
            ZoleanEntryMode::CustomInductive => (23u64, 2u64, 2u64),
        };
        if self.entry_arg0 != expected_entry_arg0 {
            return Err(ZoleanError::StatementMismatch(
                "entry_arg0 does not match canonical header cell pointer",
            ));
        }
        let bus_acc = fold_bus_port_commits(&self.bus_port_commits);
        let (pre_root, settled_root) =
            compute_zolean_roots(&self.env_root, bus_acc, &self.goal_expr_hash, mode_flag);
        let stmt = SemVmStatement {
            entry_region,
            arg0: self.entry_arg0,
            arg1: 0,
            fuel_limit: self.fuel_limit,
            pre_root,
            ret0: self.ret0,
            fuel_out: self.fuel_remaining,
            outcome: SemOutcome::Ok,
            settled_root,
            args: Vec::new(),
            outs: Vec::new(),
        };
        match (&self.proof, &self.smooth_bucket) {
            (ZoleanProof::BinPcs(pf), None) => Ok(prog.verify(&stmt, pf, &SemBinPcsPolicy::new(target, dsig_binfield::Destination::Offchain))?),
            (ZoleanProof::BinPcs(_), Some(_)) => Err(ZoleanError::Codec),
            (ZoleanProof::Zk(pf), None) => Ok(prog.verify(&stmt, pf, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?),
            (ZoleanProof::Zk(pf), Some(b)) => {
                let env_cfg = b.to_envelope();
                if env_cfg.region_lane_vars.len() != prog.regions().len() {
                    return Err(ZoleanError::Codec);
                }
                let q_stmt = env_cfg.quantize_statement(prog, &stmt);
                if q_stmt.fuel_out != stmt.fuel_out {
                    return Err(ZoleanError::Codec);
                }
                Ok(prog.verify(&q_stmt, pf, &SemHidingPolicy::oblivious(profile, dsig_binfield::Destination::Offchain, &env_cfg))?)
            }
        }
    }

    /// Verify this `.zolean` certificate as a **closed** theorem: the goal
    /// `expected_goal_expr_hash` holds in the environment `expected_env_root`, with no imported
    /// hypothesis.
    ///
    /// Both expected values must come from the verifier's own knowledge of the statement (a pinned
    /// environment, a goal hash it computed or was given out of band), never from the certificate
    /// being checked. `Export` ports are allowed; any `ImportHyp` port is refused (`C-02`).
    ///
    /// A certificate that declares an inductive type of its own is refused: see [`Self::verify_with_declared_inductive`].
    pub fn verify_closed(
        &self,
        expected_env_root: &BinDigest,
        expected_goal_expr_hash: &BinDigest,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        if self.entry_mode == ZoleanEntryMode::CustomInductive {
            return Err(ZoleanError::StatementMismatch("the certificate declares an inductive type of its own"));
        }
        self.verify_expected(expected_env_root, expected_goal_expr_hash, profile, target)
    }

    /// Verify a certificate that enters at `R_23`: it declares an inductive type and proves the goal over the environment with it.
    ///
    /// Lean has a contract for each of the regions `R_17` to `R_23` (`ZkLeanInductiveSound`) and no theorem that puts them
    /// together: what an accepted run says of the block, or that the goal has a term, is proved for the other two entries alone
    /// (`ZkLeanWholeBook`). So a receiver that installs or pays by a theorem calls [`Self::verify_closed`].
    pub fn verify_with_declared_inductive(
        &self,
        expected_env_root: &BinDigest,
        expected_goal_expr_hash: &BinDigest,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        if self.entry_mode != ZoleanEntryMode::CustomInductive {
            return Err(ZoleanError::StatementMismatch("the certificate declares no inductive type"));
        }
        self.verify_expected(expected_env_root, expected_goal_expr_hash, profile, target)
    }

    fn verify_expected(
        &self,
        expected_env_root: &BinDigest,
        expected_goal_expr_hash: &BinDigest,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        if self.goal_expr_hash != *expected_goal_expr_hash {
            return Err(ZoleanError::StatementMismatch(
                "goal_expr_hash is not the expected goal",
            ));
        }
        if self.env_root != *expected_env_root {
            return Err(ZoleanError::StatementMismatch(
                "env_root is not the expected environment (or theory) root",
            ));
        }
        if self
            .bus_port_commits
            .iter()
            .any(|p| p.direction == BusPortDir::ImportHyp)
        {
            return Err(ZoleanError::UpgradeRefused(
                "closed theorem verification forbids BusPortDir::ImportHyp assumptions",
            ));
        }
        self.verify_with_open_imports(profile, target)
    }

    /// Verify that this certificate proves `goal` in the environment `expected_env_root` as [`Self::verify_closed`] does, and that every
    /// argument of the goal is a closed constructor normal form there. Both come from the verifier's own knowledge: `goal` names
    /// the statement former and the digest of each argument it expects.
    pub fn verify_reflected(
        &self,
        expected_env_root: &BinDigest,
        goal: &Reflection,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<(), ZoleanError> {
        if self.domain != ZoleanDomain::ZkLean || self.entry_mode != ZoleanEntryMode::Reflected {
            return Err(ZoleanError::StatementMismatch("the certificate does not reflect its goal"));
        }
        self.verify_closed(expected_env_root, &goal.goal_hash(), profile, target)
    }

    /// Encode this `.zolean` certificate onto [`dsig_binfield::wire::Writer`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(ZOLEAN_WIRE_MAGIC);
        w.flag(self.domain as u8);
        match self.entry_mode {
            ZoleanEntryMode::Theorem => w.flag(0),
            ZoleanEntryMode::Reflected => w.flag(1),
            ZoleanEntryMode::CustomInductive => w.flag(2),
        }
        w.digest(&self.book_digest);
        w.digest(&self.env_root);
        w.digest(&self.goal_expr_hash);
        w.count(self.bus_port_commits.len());
        for bp in &self.bus_port_commits {
            w.flag(bp.direction as u8);
            w.word(bp.schema);
            w.digest(&bp.commit);
        }
        match &self.smooth_bucket {
            None => w.flag(0),
            Some(b) => {
                w.flag(1);
                w.count(b.region_lane_vars.len());
                for &lv in &b.region_lane_vars {
                    w.flag(lv);
                }
                w.flag(b.arena_log_k);
                w.flag(b.hash_log_instances);
                w.word(b.fuel_bucket);
            }
        }
        w.word(self.entry_arg0);
        w.word(self.fuel_limit);
        w.word(self.ret0);
        w.word(self.fuel_remaining);
        match &self.proof {
            ZoleanProof::BinPcs(pf) => {
                w.flag(0);
                let pb = pf.to_bytes();
                w.count(pb.len());
                w.part(&pb);
            }
            ZoleanProof::Zk(pf) => {
                w.flag(1);
                let pb = pf.to_bytes();
                w.count(pb.len());
                w.part(&pb);
            }
        }
        w.finish()
    }

    /// Decode a `.zolean` certificate encoded by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(ZOLEAN_WIRE_MAGIC)?;
        let domain = match r.flag()? {
            0 => ZoleanDomain::ZkLean,
            1 => ZoleanDomain::ZkHol,
            _ => return None,
        };
        let entry_mode = match r.flag()? {
            0 => ZoleanEntryMode::Theorem,
            1 => ZoleanEntryMode::Reflected,
            2 => ZoleanEntryMode::CustomInductive,
            _ => return None,
        };
        let book_digest = r.digest()?;
        let env_root = r.digest()?;
        let goal_expr_hash = r.digest()?;
        let n_ports = r.count_within(256, 8 + 8 + BIN_DIGEST_BYTES)?;
        let mut bus_port_commits = Vec::with_capacity(n_ports);
        for _ in 0..n_ports {
            let direction = match r.flag()? {
                0 => BusPortDir::Export,
                1 => BusPortDir::ImportHyp,
                _ => return None,
            };
            let schema = r.word()?;
            let commit = r.digest()?;
            bus_port_commits.push(ZoleanBusPort { direction, schema, commit });
        }
        let smooth_bucket = match r.flag()? {
            0 => None,
            1 => {
                let n_reg = r.count_within(64, 8)?;
                let mut region_lane_vars = Vec::with_capacity(n_reg);
                for _ in 0..n_reg {
                    region_lane_vars.push(r.flag()?);
                }
                let arena_log_k = r.flag()?;
                let hash_log_instances = r.flag()?;
                let fuel_bucket = r.word()?;
                Some(ZoleanSmoothBucket {
                    region_lane_vars,
                    arena_log_k,
                    hash_log_instances,
                    fuel_bucket,
                })
            }
            _ => return None,
        };
        let entry_arg0 = r.word()?;
        let fuel_limit = r.word()?;
        let ret0 = r.word()?;
        let fuel_remaining = r.word()?;
        let proof = match r.flag()? {
            0 => {
                let plen = r.count_within(usize::MAX, 1)?;
                let pb = r.part(plen)?;
                ZoleanProof::BinPcs(SemVmBinPcsProof::from_bytes(pb)?)
            }
            1 => {
                let plen = r.count_within(usize::MAX, 1)?;
                let pb = r.part(plen)?;
                ZoleanProof::Zk(SemVmZkProof::from_bytes(pb)?)
            }
            _ => return None,
        };
        r.finish()?;
        Some(Self {
            domain,
            entry_mode,
            book_digest,
            env_root,
            goal_expr_hash,
            bus_port_commits,
            smooth_bucket,
            entry_arg0,
            fuel_limit,
            ret0,
            fuel_remaining,
            proof,
        })
    }
}

/// Wire magic tag for a topologically ordered `DRGLINK/BUS/v1` sharded `.zolean` certificate DAG.
pub const ZOLEAN_DAG_WIRE_MAGIC: &[u8; 8] = b"ZOLDAG01";

/// Maximum number of shards permitted in one [`ZoleanCertDag`].
pub const MAX_ZOLEAN_DAG_SHARDS: usize = 256;

/// A topologically ordered acyclic DAG of `.zolean` theorem shards sharing one pinned `env_root`
/// and linked by salted `DRGLINK/BUS/v1` proposition ports (`PanZk.ZkLean.ShardedProof`).
///
/// Every non-final shard must export at least one proposition port; every import of every shard
/// must be discharged by an earlier shard's export; the final shard proves the requested closed
/// goal. Verification delegates to [`crate::dag_pcd::TheoremDag`].
#[derive(Clone, Debug)]
pub struct ZoleanCertDag {
    pub shards: Vec<ZoleanCert>,
}

impl ZoleanCertDag {
    /// Goal digest proved by the terminal shard of this DAG.
    pub fn goal_expr_hash(&self) -> Option<&BinDigest> {
        self.shards.last().map(|c| &c.goal_expr_hash)
    }

    /// Encode this sharded certificate DAG onto [`dsig_binfield::wire::Writer`].
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.tag(ZOLEAN_DAG_WIRE_MAGIC);
        w.count(self.shards.len());
        for shard in &self.shards {
            let sb = shard.to_bytes();
            w.count(sb.len());
            w.part(&sb);
        }
        w.finish()
    }

    /// Validate the entire outer frame before checking any proofs. Keep only
    /// slices into the wire so a receiver can drop each decoded shard in turn.
    pub(crate) fn shard_bytes(bytes: &[u8]) -> Option<Vec<&[u8]>> {
        let mut r = Reader::new(bytes);
        r.tag(ZOLEAN_DAG_WIRE_MAGIC)?;
        let n = r.count_within(MAX_ZOLEAN_DAG_SHARDS, 8)?;
        if n == 0 {
            return None;
        }
        let mut shards = Vec::with_capacity(n);
        for _ in 0..n {
            let len = r.count_within(usize::MAX, 1)?;
            shards.push(r.part(len)?);
        }
        r.finish()?;
        Some(shards)
    }

    /// Decode a sharded certificate DAG encoded by [`Self::to_bytes`].
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let shards = Self::shard_bytes(bytes)?.into_iter().map(ZoleanCert::from_bytes).collect::<Option<_>>()?;
        Some(Self { shards })
    }

    /// Verify every shard in topological order against `expected_env_root` and
    /// `expected_goal_expr_hash`, enforcing `DRGLINK/BUS/v1` proposition discharge via
    /// [`crate::dag_pcd::TheoremDag`].
    pub fn verify_closed(
        &self,
        expected_env_root: &BinDigest,
        expected_goal_expr_hash: &BinDigest,
        padded: bool,
        profile: BinZkProfile,
        transparent_target: Option<BinTarget>,
    ) -> Result<(), ZoleanError> {
        if self.shards.is_empty() {
            return Err(ZoleanError::InvalidWitness(
                "certificate DAG contains no shards".into(),
            ));
        }
        let mut dag = match transparent_target {
            Some(target) => crate::dag_pcd::TheoremDag::linker(*expected_env_root, profile, target),
            None => crate::dag_pcd::TheoremDag::hiding(*expected_env_root, profile),
        };
        if padded {
            dag = dag.require_padded();
        }
        let last = self.shards.len() - 1;
        for (i, shard) in self.shards.iter().enumerate() {
            dag.verify_shard_with(shard, (i == last).then_some(expected_goal_expr_hash), |c, prof, target| {
                c.verify_with_open_imports(prof, target)
            })?;
        }
        Ok(())
    }
}

impl ZoleanWitness {
    fn entry_mode(&self) -> ZoleanEntryMode {
        match self.reflect {
            None => ZoleanEntryMode::Theorem,
            Some(_) => ZoleanEntryMode::Reflected,
        }
    }

    fn public_bus_ports(&self) -> Vec<ZoleanBusPort> {
        self.bus_ports.iter().map(ZoleanBusWitness::to_public).collect()
    }
}

// ------------------------------------------------------------------------------------------------
// Live Composition #1: Multi-ZKP `ModusPonens` Linking Without Revealing Private Proof Witnesses!
// ------------------------------------------------------------------------------------------------

/// Build a linker `.zolean` witness proving `⊢ Q` from two salted `DRGLINK/BUS/v1` imports:
/// * Slot `0` (`BusImportHyp`): `⊢ P -> Q` with `salt_imp`;
/// * Slot `1` (`BusImportHyp`): `⊢ P` with `salt_hyp`;
/// using `R_10` (`sub = 6`: $O(1)$ `bvarRange == 0` `ModusPonens` fast path!) — **zero knowledge of
/// Party 1's or Party 2's private proof terms**!
pub fn build_modus_ponens_linker_witness(
    mut levels: Vec<ZoleanLevelKind>,
    mut exprs: Vec<ZoleanExprKind>,
    p_expr_idx: u32,
    q_expr_idx: u32,
    salt_imp: [u64; 4],
    salt_hyp: [u64; 4],
) -> Result<ZoleanWitness, ZoleanError> {
    if levels.is_empty() {
        levels.push(ZoleanLevelKind::ListNil);
    }
    let imp_expr_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::ForallE(p_expr_idx, q_expr_idx));
    // The variables of the two import ports, `h_imp : P -> Q` and `h_p : P`:
    let h_imp_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE)));
    let h_p_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Fvar(u64::from(IMPORT_FVAR_BASE) + 1));
    let app_expr = exprs.len() as u32;
    exprs.push(ZoleanExprKind::App(h_imp_expr, h_p_expr));

    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: q_expr_idx,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let cl = tmp.certify_levels()?;
    let ce = tmp.certify_exprs(&cl)?;
    if ((ce[q_expr_idx as usize].mword >> 16) & 0xFFFF) != 0 {
        return Err(ZoleanError::InvalidWitness(
            "consequent Q must be closed (bvarRange == 0) for ModusPonens".into(),
        ));
    }

    let bus_ports = vec![
        ZoleanBusWitness {
            direction: BusPortDir::ImportHyp,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: ce[imp_expr_idx as usize].expr_hash,
            salt: salt_imp,
        },
        ZoleanBusWitness {
            direction: BusPortDir::ImportHyp,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: ce[p_expr_idx as usize].expr_hash,
            salt: salt_hyp,
        },
    ];

    let facts = vec![
        ZoleanFactStep {
            rank: 1,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: h_imp_expr,
            b_expr: imp_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BusImportHyp { port_idx: 0, schema: ZOLEAN_PROP_BUS_SCHEMA },
        },
        ZoleanFactStep {
            rank: 2,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: h_p_expr,
            b_expr: p_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::BusImportHyp { port_idx: 1, schema: ZOLEAN_PROP_BUS_SCHEMA },
        },
        ZoleanFactStep {
            rank: 3,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: app_expr,
            b_expr: q_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CongSubstApp {
                sub: 6,
                lift_on_inst_eq: false,
                p1: Some(0),
                p2: Some(1),
                p3: None,
                e1: app_expr,
                e2: Some(q_expr_idx),
                e3: Some(imp_expr_idx),
                l1: None,
                l2: None,
            },
        },
    ];

    Ok(ZoleanWitness {
        levels,
        exprs,
        facts,
        goal_fact_idx: 2,
        goal_expr_idx: q_expr_idx,
        bus_ports,
        nat_env_idx: None,
        reflect: None,
    })
}

/// Verify a 3-certificate multi-ZKP `ModusPonens` chain (`cert_imp: ⊢ P -> Q`, `cert_hyp: ⊢ P`,
/// `cert_q: ⊢ Q`) as a proof of the goal `expected_goal_expr_hash` (the hash of `Q`) in the
/// environment `expected_env_root`. It checks all three `.zolean` proofs, that all three are in
/// that environment, that `cert_imp` and `cert_hyp` are closed, and that `cert_q`'s two imports
/// are exactly their exported 48-byte `DRGLINK/BUS/v1` commitments. The verifier needs only the
/// three bundles: neither private proof witness nor the intermediate proposition `P`.
///
/// What this establishes is `⊢ Q` in that environment, including whatever axioms the environment
/// holds. A `cert_imp` or `cert_hyp` that merely cites an environment axiom is accepted, so the
/// meaning of the result is exactly the meaning of `expected_env_root`.
pub fn verify_linked_modus_ponens_chain(
    cert_imp: &ZoleanCert,
    cert_hyp: &ZoleanCert,
    cert_q: &ZoleanCert,
    expected_env_root: &BinDigest,
    expected_goal_expr_hash: &BinDigest,
    profile: BinZkProfile,
    target: BinTarget,
) -> Result<(), ZoleanError> {
    let [imp, hyp] = cert_q.bus_port_commits.as_slice() else {
        return Err(ZoleanError::LinkMismatch("cert_q must carry exactly 2 ImportHyp bus ports"));
    };
    let mut dag = crate::dag_pcd::TheoremDag::linker(*expected_env_root, profile, target);
    dag.closed_parent(imp, cert_imp)?;
    dag.closed_parent(hyp, cert_hyp)?;
    dag.verify(expected_goal_expr_hash, cert_q)
}

// ------------------------------------------------------------------------------------------------
// Live Composition #2: Computation <-> Theorem Reflection (`UpgradeFloor` Execution Gate)
// ------------------------------------------------------------------------------------------------

/// Constant IDs in Lean's `PanZk.ZkLean.UpgradeFloor` (`zklean_floor.zlface`).
pub const UPGRADE_FLOOR_HEAD_ID: u64 = 53; // `FloorStatement`
pub const UPGRADE_WEAK_HEAD_ID: u64 = 54; // `WeakFloorStatement` (missing liveness!)
pub const UPGRADE_CODE_MK_ID: u64 = 40; // `Code.mk`
pub const UPGRADE_ACT_IDS: [u64; 5] = [
    33, // 0: `Act.refuse`
    34, // 1: `Act.close`
    35, // 2: `Act.spendOne`
    36, // 3: `Act.spendBatch`
    37, // 4: `Act.spendIter`
];

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum UpgradeAct {
    Refuse = 0,
    Close = 1,
    SpendOne = 2,
    SpendBatch = 3,
    SpendIter = 4,
}

impl UpgradeAct {
    pub const fn from_u8(v: u8) -> Option<Self> {
        match v {
            0 => Some(Self::Refuse),
            1 => Some(Self::Close),
            2 => Some(Self::SpendOne),
            3 => Some(Self::SpendBatch),
            4 => Some(Self::SpendIter),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct UpgradeCode {
    pub on_spend: UpgradeAct,
    pub on_expire: UpgradeAct,
    pub on_spend_n: UpgradeAct,
    pub on_expired: UpgradeAct,
}

impl UpgradeCode {
    pub const FLOOR_CODE: Self = Self {
        on_spend: UpgradeAct::SpendOne,
        on_expire: UpgradeAct::Close,
        on_spend_n: UpgradeAct::SpendIter,
        on_expired: UpgradeAct::Refuse,
    };

    pub const NEW_CODE: Self = Self {
        on_spend: UpgradeAct::SpendOne,
        on_expire: UpgradeAct::Close,
        on_spend_n: UpgradeAct::SpendBatch,
        on_expired: UpgradeAct::Refuse,
    };

    pub const DEAD_CODE: Self = Self {
        on_spend: UpgradeAct::Refuse,
        on_expire: UpgradeAct::Refuse,
        on_spend_n: UpgradeAct::Refuse,
        on_expired: UpgradeAct::Refuse,
    };

    pub const BAD_CODE: Self = Self {
        on_spend: UpgradeAct::SpendOne,
        on_expire: UpgradeAct::Close,
        on_spend_n: UpgradeAct::SpendBatch,
        on_expired: UpgradeAct::SpendOne,
    };

    /// Every code of the language.
    pub fn all() -> impl Iterator<Item = Self> {
        (0..5u64.pow(4)).map(|n| {
            let act = |i: u32| UpgradeAct::from_u8((n / 5u64.pow(i) % 5) as u8).expect("five acts");
            Self { on_spend: act(0), on_expire: act(1), on_spend_n: act(2), on_expired: act(3) }
        })
    }

    /// The command word that names this code (`optimize = false`) or its optimized form ([`Self::from_cmd_effective`]).
    pub const fn pack_cmd(self, optimize: bool) -> u64 {
        (if optimize { 1u64 } else { 0u64 })
            | ((self.on_spend as u64) << 8)
            | ((self.on_expire as u64) << 16)
            | ((self.on_spend_n as u64) << 24)
            | ((self.on_expired as u64) << 32)
    }

    /// The code a command word asks for: the one it names, or under mode `1` that one with an iterated spend made a batched
    /// one and an expired tab refused.
    pub fn from_cmd_effective(cmd_word: u64) -> Option<Self> {
        let op = cmd_word & 0xFF;
        let s = UpgradeAct::from_u8(((cmd_word >> 8) & 0xFF) as u8)?;
        let e = UpgradeAct::from_u8(((cmd_word >> 16) & 0xFF) as u8)?;
        let n_in = UpgradeAct::from_u8(((cmd_word >> 24) & 0xFF) as u8)?;
        let x_in = UpgradeAct::from_u8(((cmd_word >> 32) & 0xFF) as u8)?;
        match op {
            0 => Some(Self { on_spend: s, on_expire: e, on_spend_n: n_in, on_expired: x_in }),
            1 => {
                let eff_n = if n_in == UpgradeAct::SpendIter {
                    UpgradeAct::SpendBatch
                } else {
                    n_in
                };
                Some(Self {
                    on_spend: s,
                    on_expire: e,
                    on_spend_n: eff_n,
                    on_expired: UpgradeAct::Refuse,
                })
            }
            _ => None,
        }
    }

    /// The goal `head (Code.mk aS aE aN aX)` about this code.
    pub fn statement(self, head: u64) -> Reflection {
        let acts = [self.on_spend, self.on_expire, self.on_spend_n, self.on_expired];
        let code = acts.into_iter().fold(expr_const_hash(UPGRADE_CODE_MK_ID, true), |f, act| {
            expr_app_hash(f, expr_const_hash(UPGRADE_ACT_IDS[act as usize], true), true)
        });
        Reflection { former: head, args: vec![code] }
    }
}

/// `PanZk.ZkLean.UpgradeFloor.Tab`: a phase and a budget.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TabState {
    pub expired: bool,
    pub budget: u64,
}

/// `PanZk.ZkLean.UpgradeFloor.Op`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TabCall {
    Spend,
    Expire,
    SpendN(u64),
}

/// `PanZk.ZkLean.UpgradeFloor.evalStep` on `code`. An expired tab runs its act with batch size zero.
pub fn eval_upgrade_code_step(code: UpgradeCode, st: TabState, call: TabCall) -> TabState {
    let (act, k) = match (st.expired, call) {
        (true, _) => (code.on_expired, 0),
        (false, TabCall::Spend) => (code.on_spend, 0),
        (false, TabCall::Expire) => (code.on_expire, 0),
        (false, TabCall::SpendN(k)) => (code.on_spend_n, k),
    };
    match act {
        UpgradeAct::Refuse => st,
        UpgradeAct::Close => TabState { expired: true, ..st },
        UpgradeAct::SpendOne => TabState { budget: st.budget.saturating_sub(1), ..st },
        UpgradeAct::SpendBatch | UpgradeAct::SpendIter => TabState { budget: st.budget.saturating_sub(k), ..st },
    }
}

pub fn upgrade_ctor_set() -> BTreeSet<u64> {
    let mut s = BTreeSet::new();
    s.insert(UPGRADE_CODE_MK_ID);
    for id in UPGRADE_ACT_IDS {
        s.insert(id);
    }
    s
}

/// Reflect the goal of `wit` as `floor_head_id` applied to the code that `cmd_word` asks for. The run traps when the goal is another.
pub fn attach_upgrade_reflection(
    wit: &mut ZoleanWitness,
    cmd_word: u64,
    floor_head_id: u64,
) -> Result<(), ZoleanError> {
    let code = UpgradeCode::from_cmd_effective(cmd_word)
        .ok_or_else(|| ZoleanError::InvalidWitness("malformed upgrade command".into()))?;
    wit.reflect = Some(code.statement(floor_head_id));
    Ok(())
}

/// Host execution gate for `UpgradeFloor`: it runs an [`UpgradeCode`] only after verifying a reflected certificate of
/// `FloorStatement` about that code, in the environment it was given. Any code will do that has such a certificate.
#[derive(Clone, Debug)]
pub struct UpgradeFloorGate {
    pub expected_env_root: BinDigest,
    /// The statement former.
    pub floor_head_id: u64,
}

impl UpgradeFloorGate {
    pub fn verify_and_install(
        &self,
        cert: &ZoleanCert,
        profile: BinZkProfile,
        target: BinTarget,
    ) -> Result<UpgradeCode, ZoleanError> {
        let (code, goal) = UpgradeCode::all()
            .map(|code| (code, code.statement(self.floor_head_id)))
            .find(|(_, goal)| goal.goal_hash() == cert.goal_expr_hash)
            .ok_or(ZoleanError::UpgradeRefused("the goal is FloorStatement of no code"))?;
        cert.verify_reflected(&self.expected_env_root, &goal, profile, target)?;
        Ok(code)
    }

    pub fn verify_and_execute_step(
        &self,
        cert: &ZoleanCert,
        profile: BinZkProfile,
        target: BinTarget,
        st: TabState,
        call: TabCall,
    ) -> Result<(UpgradeCode, TabState), ZoleanError> {
        let code = self.verify_and_install(cert, profile, target)?;
        Ok((code, eval_upgrade_code_step(code, st, call)))
    }
}

#[cfg(test)]
#[path = "zolean_tests.rs"]
mod tests;
