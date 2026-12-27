//! `@eqsat_cert` E-Graph Equality-Saturation DAG Checker, Universal Knuth LCRS Context-Free
//! Grammar Parse-Tree Checker, and `SemDsl` Cold-Arm Branch Outliner Showcase on `sem_vm`.
//!
//! Single-source Lean circuits, `sem_packed` wire layouts, and `#assert_std_axioms` soundness
//! theorems live in `panzk/lean/PanZk/Zkvm/EqSatAndCfgBooks.lean` and
//! `panzk/lean/PanZk/Zkvm/SemDsl.lean`:
//! * `eqsat_cert.sembook` (20 narrow regions `R_0..R_19`, `eqSatBook_sound`);
//! * `lcrs_cfg.sembook` (5 universal CFG regions `R_0..R_4`, `lcrsCfgBook_sound`);
//! * `branch_inline.sembook` (2 regions, baseline inline `sem_if`);
//! * `branch_outlined.sembook` (3 regions, `SemBookBuilder` + `sem_outline_arm`,
//!   `outlinedBranchBook_sound`).

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashMap};
use std::sync::OnceLock;
use std::time::Instant;

use dsig_binfield::{BinDigest, BinZkProfile};

#[cfg(test)]
use crate::sem_vm::SemOutcome;
use crate::sem_vm::{SemExecution, SemHidingPolicy, SemProveOptions, SemVmError, SemVmProgram, SemVmZkProof};

/// Embedded Lean-emitted 20-region `@eqsat_cert` verifier book.
pub const EQSAT_CERT_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/eqsat_cfg/eqsat_cert.sembook");
/// Embedded Lean-emitted 5-region universal Knuth LCRS CFG parse-tree verifier book.
pub const LCRS_CFG_SEMBOOK: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/eqsat_cfg/lcrs_cfg.sembook");
/// Embedded Lean-emitted baseline inline-branch book (`inlineBranchBook`).
pub const BRANCH_INLINE_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/eqsat_cfg/branch_inline.sembook");
/// Embedded Lean-emitted outlined cold-arm branch book (`outlinedBranchBook`).
pub const BRANCH_OUTLINED_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/eqsat_cfg/branch_outlined.sembook");
/// Lean-emitted 48-byte `SemVmBookDigest` table for the four books above.
pub const EQSAT_CFG_BOOK_DIGESTS_TXT: &str =
    include_str!("../../panzk-zkvm/artifacts/eqsat_cfg/book_digests.txt");

/// Domain separators matching `PanZk.Zkvm.EqSatAndCfgBooks`.
pub const DOM_LCRS_GRAM: u64 = 0x4C43_5253_4752_4D31; // "LCRSGRM1"
pub const DOM_LCRS_IN: u64 = 0x4C43_5253_494E_5031; // "LCRSINP1"

/// Symbol tags matching `PanZk.Zkvm.EqSatAndCfgBooks`.
pub const SYM_TAG_VAR: u64 = 0;
pub const SYM_TAG_CONST: u64 = 1;
pub const SYM_TAG_ADD: u64 = 2;
pub const SYM_TAG_MUL: u64 = 3;
pub const SYM_TAG_DIV: u64 = 4;
pub const SYM_TAG_SUB: u64 = 5;
pub const SYM_TAG_SHL: u64 = 6;
pub const SYM_TAG_SHR: u64 = 7;
pub const SYM_TAG_XOR: u64 = 8;
pub const SYM_TAG_AND: u64 = 9;

/// Region tags for `eqsat_cert.sembook`.
pub const EQ_TAG_REFL_SYM: u16 = 2;
pub const EQ_TAG_TRANS_SYM: u16 = 3;
pub const EQ_TAG_CONGR_APP: u16 = 4;
pub const EQ_TAG_DIV_MUL_CANCEL: u16 = 5;
pub const EQ_TAG_MUL2_SHL1: u16 = 6;
pub const EQ_TAG_SHL1_ADD: u16 = 7;
pub const EQ_TAG_ADD_COMM: u16 = 8;
pub const EQ_TAG_MUL_COMM: u16 = 9;
pub const EQ_TAG_ADD_ASSOC: u16 = 10;
pub const EQ_TAG_MUL_ASSOC: u16 = 11;
pub const EQ_TAG_DISTRIB_MUL_ADD: u16 = 12;
pub const EQ_TAG_ADD_ZERO: u16 = 13;
pub const EQ_TAG_MUL_ONE: u16 = 14;
pub const EQ_TAG_MUL_ZERO: u16 = 15;
pub const EQ_TAG_SUB_SELF: u16 = 16;
pub const EQ_TAG_SHR_SHL_CANCEL: u16 = 17;
pub const EQ_TAG_XOR_SELF: u16 = 18;
pub const EQ_TAG_AND_SELF: u16 = 19;

pub use crate::ts12;

#[inline]
pub fn pack32(lo: u32, hi: u32) -> u64 {
    (lo as u64) | ((hi as u64) << 32)
}

pub fn digest_hex(d: &BinDigest) -> String {
    let mut s = String::with_capacity(d.len() * 2);
    for b in d {
        s.push_str(&format!("{b:02x}"));
    }
    s
}

pub fn expected_book_digests() -> BTreeMap<String, String> {
    let mut map = BTreeMap::new();
    for line in EQSAT_CFG_BOOK_DIGESTS_TXT.lines() {
        let mut parts = line.split_whitespace();
        if let (Some(name), Some(hex)) = (parts.next(), parts.next()) {
            map.insert(name.to_string(), hex.to_string());
        }
    }
    map
}

pub fn eqsat_cert_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(EQSAT_CERT_SEMBOOK)
            .expect("valid Lean-emitted eqsat_cert.sembook")
    })
}

pub fn lcrs_cfg_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(LCRS_CFG_SEMBOOK)
            .expect("valid Lean-emitted lcrs_cfg.sembook")
    })
}

pub fn branch_inline_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(BRANCH_INLINE_SEMBOOK)
            .expect("valid Lean-emitted branch_inline.sembook")
    })
}

pub fn branch_outlined_program() -> &'static SemVmProgram {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    PROG.get_or_init(|| {
        SemVmProgram::from_lean_book_bytes(BRANCH_OUTLINED_SEMBOOK)
            .expect("valid Lean-emitted branch_outlined.sembook")
    })
}

/// Measured zero-knowledge proving & verification metrics under `ZKU1`.
#[derive(Clone, Debug)]
pub struct ZkBenchMetrics {
    pub profile: BinZkProfile,
    /// Exact tiled committed data bits (`layout.committed_data_bits()`).
    pub committed_data_bits: usize,
    /// Power-of-two committed PCS polynomial domain bits (`1 << layout.committed_vars()`).
    pub committed_pcs_bits: usize,
    pub committed_vars: usize,
    pub proof_bytes: usize,
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub activation_counts: Vec<usize>,
    pub zero_activation_regions: usize,
    pub active_region_breakdown: Vec<(usize, String, usize, usize, usize)>,
}

/// Prove and verify a `SemExecution` under `ZKU1` and capture exact metrics.
pub fn prove_and_verify_zk_uniform(
    prog: &SemVmProgram,
    exec: &SemExecution,
    profile: BinZkProfile,
    seed: [u8; 32],
) -> Result<(SemVmZkProof, ZkBenchMetrics), SemVmError> {
    let layout = prog.zk_layout(exec)?;
    let committed_data_bits = layout.committed_data_bits();
    let committed_vars = layout.committed_vars();
    let committed_pcs_bits = 1usize << committed_vars;

    let t0 = Instant::now();
    let proof = prog.prove(exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
    let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;
    let proof_bytes = proof.to_bytes().len();

    let t1 = Instant::now();
    prog.verify(&exec.statement, &proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;
    let verify_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let mut zero_activation_regions = 0usize;
    let mut active_region_breakdown = Vec::new();
    for (rid, (reg, &acts)) in prog
        .regions()
        .iter()
        .zip(&exec.activation_counts)
        .enumerate()
    {
        if acts == 0 {
            zero_activation_regions += 1;
        } else {
            active_region_breakdown.push((
                rid,
                reg.name.clone(),
                acts,
                reg.system.word_count,
                reg.system.consts.len(),
            ));
        }
    }

    let metrics = ZkBenchMetrics {
        profile,
        committed_data_bits,
        committed_pcs_bits,
        committed_vars,
        proof_bytes,
        prove_ms,
        verify_ms,
        activation_counts: exec.activation_counts.clone(),
        zero_activation_regions,
        active_region_breakdown,
    };
    Ok((proof, metrics))
}

// ============================================================================
// PART 1: `@eqsat_cert` E-Graph Saturation Engine + Flatt et al. (FMCAD 2022)
//         O(n log n) Greedy Minimum-DAG Proof Extractor
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u64)]
pub enum BinOp {
    Add = SYM_TAG_ADD,
    Mul = SYM_TAG_MUL,
    Div = SYM_TAG_DIV,
    Sub = SYM_TAG_SUB,
    Shl = SYM_TAG_SHL,
    Shr = SYM_TAG_SHR,
    Xor = SYM_TAG_XOR,
    And = SYM_TAG_AND,
}

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr {
    Var(u64),
    Const(u64),
    Bin(BinOp, Box<Expr>, Box<Expr>),
}

impl Expr {
    pub fn var(id: u64) -> Self {
        Expr::Var(id)
    }
    pub fn lit(v: u64) -> Self {
        Expr::Const(v)
    }
    pub fn bin(op: BinOp, a: Expr, b: Expr) -> Self {
        Expr::Bin(op, Box::new(a), Box::new(b))
    }
    pub fn add(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Add, a, b)
    }
    pub fn mul(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Mul, a, b)
    }
    pub fn div(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Div, a, b)
    }
    pub fn sub(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Sub, a, b)
    }
    pub fn shl(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Shl, a, b)
    }
    pub fn shr(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Shr, a, b)
    }
    pub fn xor(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::Xor, a, b)
    }
    pub fn and(a: Expr, b: Expr) -> Self {
        Self::bin(BinOp::And, a, b)
    }
}

/// The 15 sound RTL/algebraic rewrite rules verified in `PanZk.Zkvm.EqSatAndCfgBooks.RtlAlgebraRule`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RtlRule {
    DivMulCancel,
    Mul2Shl1,
    Shl1Add,
    AddComm,
    MulComm,
    AddAssoc,
    MulAssoc,
    DistribMulAdd,
    AddZero,
    MulOne,
    MulZero,
    SubSelf,
    ShrShlCancel,
    XorSelf,
    AndSelf,
}

impl RtlRule {
    pub fn region_tag(self) -> u16 {
        match self {
            RtlRule::DivMulCancel => EQ_TAG_DIV_MUL_CANCEL,
            RtlRule::Mul2Shl1 => EQ_TAG_MUL2_SHL1,
            RtlRule::Shl1Add => EQ_TAG_SHL1_ADD,
            RtlRule::AddComm => EQ_TAG_ADD_COMM,
            RtlRule::MulComm => EQ_TAG_MUL_COMM,
            RtlRule::AddAssoc => EQ_TAG_ADD_ASSOC,
            RtlRule::MulAssoc => EQ_TAG_MUL_ASSOC,
            RtlRule::DistribMulAdd => EQ_TAG_DISTRIB_MUL_ADD,
            RtlRule::AddZero => EQ_TAG_ADD_ZERO,
            RtlRule::MulOne => EQ_TAG_MUL_ONE,
            RtlRule::MulZero => EQ_TAG_MUL_ZERO,
            RtlRule::SubSelf => EQ_TAG_SUB_SELF,
            RtlRule::ShrShlCancel => EQ_TAG_SHR_SHL_CANCEL,
            RtlRule::XorSelf => EQ_TAG_XOR_SELF,
            RtlRule::AndSelf => EQ_TAG_AND_SELF,
        }
    }
}

/// Hash-consed curried binary term arena matching `EqSatAndCfgBooks.lean` bit-for-bit.
#[derive(Clone, Debug, Default)]
pub struct CurriedTermArena {
    /// Arena cells `(w0, w1)` for indices `0 .. num_terms`.
    pub cells: Vec<[u64; 2]>,
    sym_intern: HashMap<(u64, u64), u32>,
    app_intern: HashMap<(u32, u32), u32>,
}

impl CurriedTermArena {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn intern_sym(&mut self, tag: u64, lit: u64) -> u32 {
        if let Some(&id) = self.sym_intern.get(&(tag, lit)) {
            return id;
        }
        let id = self.cells.len() as u32;
        self.cells.push([tag << 1, lit]);
        self.sym_intern.insert((tag, lit), id);
        id
    }

    pub fn intern_app(&mut self, f: u32, a: u32) -> u32 {
        if let Some(&id) = self.app_intern.get(&(f, a)) {
            return id;
        }
        let id = self.cells.len() as u32;
        debug_assert!(f < id && a < id, "term arena must be strictly acyclic");
        self.cells.push([1, pack32(f, a)]);
        self.app_intern.insert((f, a), id);
        id
    }

    pub fn intern_bin(&mut self, op: BinOp, lhs: u32, rhs: u32) -> u32 {
        let op_id = self.intern_sym(op as u64, 0);
        let fx = self.intern_app(op_id, lhs);
        self.intern_app(fx, rhs)
    }

    pub fn intern_expr(&mut self, e: &Expr) -> u32 {
        match e {
            Expr::Var(v) => self.intern_sym(SYM_TAG_VAR, *v),
            Expr::Const(c) => self.intern_sym(SYM_TAG_CONST, *c),
            Expr::Bin(op, a, b) => {
                let la = self.intern_expr(a);
                let lb = self.intern_expr(b);
                self.intern_bin(*op, la, lb)
            }
        }
    }

    /// Return `(f, a)` if `tid` is an `App(f, a)` cell.
    pub fn as_app(&self, tid: u32) -> Option<(u32, u32)> {
        let [w0, w1] = self.cells[tid as usize];
        if (w0 & 1) == 1 {
            Some((w1 as u32, (w1 >> 32) as u32))
        } else {
            None
        }
    }
}

/// One step in the `eqsat_cert` indexed `ProofDag`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofStep {
    pub tag: u16,
    pub flags: u16,
    pub p1: u16,
    pub p2: u16,
    pub lhs: u32,
    pub rhs: u32,
}

/// Complete serialized `@eqsat_cert` witness ready to execute & prove on `eqsat_cert.sembook`.
#[derive(Clone, Debug)]
pub struct EqSatCertificate {
    pub terms: CurriedTermArena,
    pub steps: Vec<ProofStep>,
    pub e_start: u32,
    pub e_opt: u32,
}

impl EqSatCertificate {
    pub fn pack_root_meta(
        num_terms: u16,
        num_steps: u16,
        proof_base: u16,
        first_step_tag: u16,
    ) -> u64 {
        (num_terms as u64)
            | ((num_steps as u64) << 16)
            | ((proof_base as u64) << 32)
            | (((first_step_tag as u64) & 0x3F) << 48)
    }

    pub fn pack_step_hdr(
        tag: u16,
        next_tag: u16,
        flags: u16,
        rank: u16,
        p1: u16,
        p2: u16,
    ) -> u64 {
        ((tag as u64) & 0x3F)
            | (((next_tag as u64) & 0x3F) << 6)
            | (((flags as u64) & 0xF) << 12)
            | ((rank as u64) << 16)
            | ((p1 as u64) << 32)
            | ((p2 as u64) << 48)
    }

    /// Build `(arg0, arg1, initial_arena)` for `eqsat_cert.sembook` Region `0`.
    pub fn to_sem_vm_inputs(&self) -> (u64, u64, Vec<u64>) {
        assert!(!self.steps.is_empty(), "proof DAG must have at least 1 step");
        let num_terms = self.terms.cells.len();
        let num_steps = self.steps.len();
        assert!(num_terms < 65536 && num_steps < 65536);
        let proof_base = num_terms;
        let first_tag = self.steps[0].tag;

        let mut arena = Vec::with_capacity((num_terms + num_steps) * 2);
        for &[w0, w1] in &self.terms.cells {
            arena.push(w0);
            arena.push(w1);
        }
        for (idx, st) in self.steps.iter().enumerate() {
            let next_tag = if idx + 1 < num_steps {
                self.steps[idx + 1].tag
            } else {
                EQ_TAG_REFL_SYM
            };
            let hdr = Self::pack_step_hdr(st.tag, next_tag, st.flags, idx as u16, st.p1, st.p2);
            let pair = pack32(st.lhs, st.rhs);
            arena.push(hdr);
            arena.push(pair);
        }
        let arg0 = Self::pack_root_meta(
            num_terms as u16,
            num_steps as u16,
            proof_base as u16,
            first_tag,
        );
        let arg1 = pack32(self.e_start, self.e_opt);
        (arg0, arg1, arena)
    }

    pub fn execute(&self) -> Result<SemExecution, SemVmError> {
        let (arg0, arg1, arena) = self.to_sem_vm_inputs();
        let fuel = (self.terms.cells.len() + self.steps.len() + 64) as u64 * 4;
        eqsat_cert_program().execute(0, arg0, arg1, fuel, [0u64; 4], arena)
    }
}

// ----------------------------------------------------------------------------
// E-Graph Engine + Proof-Producing Congruence Closure + Flatt et al. (FMCAD '22)
// Greedy Minimum-DAG Proof Extractor
// ----------------------------------------------------------------------------

pub type EClassId = usize;
pub type RawNodeId = usize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum ENode {
    Var(u64),
    Const(u64),
    Bin(BinOp, EClassId, EClassId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum RawNodeKind {
    Var(u64),
    Const(u64),
    Bin(BinOp, RawNodeId, RawNodeId),
}

#[derive(Clone, Copy, Debug)]
enum ExplainEdgeKind {
    /// Direct instance of `rule`: `lhs_rule == rhs_rule` (`forward = true` means `from == lhs_rule, to == rhs_rule`).
    Rule { rule: RtlRule, forward: bool },
    /// Congruence merge between two binary nodes with identical operator and equivalent children.
    Congr,
}

#[derive(Clone, Copy, Debug)]
struct ExplainEdge {
    to: RawNodeId,
    kind: ExplainEdgeKind,
    /// Monotonic Flatt et al. (FMCAD 2022) creation timestamp guaranteeing acyclic congruence unwinding.
    ts: u64,
}

#[derive(Clone, Debug)]
struct EClass {
    nodes: Vec<(ENode, RawNodeId)>,
    parents: Vec<(ENode, RawNodeId, EClassId)>,
}

/// Statistics from an equality-saturation run.
#[derive(Clone, Debug)]
pub struct EGraphStats {
    pub iterations: usize,
    pub total_enodes: usize,
    pub total_eclasses: usize,
    pub raw_nodes: usize,
    pub proof_edges: usize,
}

/// Untrusted proof-producing e-graph (`egg`-style congruence closure + explanation graph).
pub struct EGraph {
    uf: Vec<EClassId>,
    classes: Vec<EClass>,
    hashcons: HashMap<ENode, (EClassId, RawNodeId)>,
    raw_nodes: Vec<RawNodeKind>,
    raw_intern: HashMap<RawNodeKind, RawNodeId>,
    raw_to_class: Vec<EClassId>,
    /// Undirected justified proof graph over `RawNodeId`s (all rule & congruence justifications).
    explain_adj: Vec<Vec<ExplainEdge>>,
    /// Union-find over `RawNodeId`s tracking proof-graph connectivity.
    explain_uf: Vec<RawNodeId>,
    /// Monotonic edge creation timestamp (`Congr` edges always have strictly larger `ts` than child equalities).
    next_ts: u64,
    worklist: Vec<EClassId>,
}

impl EGraph {
    pub fn new() -> Self {
        Self {
            uf: Vec::new(),
            classes: Vec::new(),
            hashcons: HashMap::new(),
            raw_nodes: Vec::new(),
            raw_intern: HashMap::new(),
            raw_to_class: Vec::new(),
            explain_adj: Vec::new(),
            explain_uf: Vec::new(),
            next_ts: 1,
            worklist: Vec::new(),
        }
    }

    pub fn find(&mut self, mut id: EClassId) -> EClassId {
        while self.uf[id] != id {
            let grand = self.uf[self.uf[id]];
            self.uf[id] = grand;
            id = grand;
        }
        id
    }

    fn find_ro(&self, mut id: EClassId) -> EClassId {
        while self.uf[id] != id {
            id = self.uf[id];
        }
        id
    }

    fn explain_find(&mut self, mut id: RawNodeId) -> RawNodeId {
        while self.explain_uf[id] != id {
            let g = self.explain_uf[self.explain_uf[id]];
            self.explain_uf[id] = g;
            id = g;
        }
        id
    }

    fn canonicalize(&mut self, node: ENode) -> ENode {
        match node {
            ENode::Var(v) => ENode::Var(v),
            ENode::Const(c) => ENode::Const(c),
            ENode::Bin(op, a, b) => ENode::Bin(op, self.find(a), self.find(b)),
        }
    }

    fn add_raw_node(&mut self, kind: RawNodeKind) -> (EClassId, RawNodeId) {
        if let Some(&rid) = self.raw_intern.get(&kind) {
            let cid = self.find(self.raw_to_class[rid]);
            return (cid, rid);
        }
        let rid = self.raw_nodes.len();
        self.raw_nodes.push(kind);
        self.raw_intern.insert(kind, rid);
        self.explain_adj.push(Vec::new());
        self.explain_uf.push(rid);

        let enode = match kind {
            RawNodeKind::Var(v) => ENode::Var(v),
            RawNodeKind::Const(c) => ENode::Const(c),
            RawNodeKind::Bin(op, a, b) => {
                let ca = self.find(self.raw_to_class[a]);
                let cb = self.find(self.raw_to_class[b]);
                ENode::Bin(op, ca, cb)
            }
        };

        if let Some(&(existing_cid, existing_rid)) = self.hashcons.get(&enode) {
            let cid = self.find(existing_cid);
            self.raw_to_class.push(cid);
            // Congruence edge between `rid` and `existing_rid` (both have identical op & equivalent children).
            if rid != existing_rid && matches!(kind, RawNodeKind::Bin(..)) {
                self.record_explain_edge(rid, existing_rid, ExplainEdgeKind::Congr);
            }
            return (cid, rid);
        }

        let cid = self.classes.len();
        self.uf.push(cid);
        self.raw_to_class.push(cid);
        self.classes.push(EClass {
            nodes: vec![(enode, rid)],
            parents: Vec::new(),
        });
        self.hashcons.insert(enode, (cid, rid));
        if let ENode::Bin(_, ca, cb) = enode {
            self.classes[ca].parents.push((enode, rid, cid));
            if cb != ca {
                self.classes[cb].parents.push((enode, rid, cid));
            }
        }
        (cid, rid)
    }

    pub fn add_expr(&mut self, e: &Expr) -> (EClassId, RawNodeId) {
        match e {
            Expr::Var(v) => self.add_raw_node(RawNodeKind::Var(*v)),
            Expr::Const(c) => self.add_raw_node(RawNodeKind::Const(*c)),
            Expr::Bin(op, a, b) => {
                let (_, ra) = self.add_expr(a);
                let (_, rb) = self.add_expr(b);
                self.add_raw_node(RawNodeKind::Bin(*op, ra, rb))
            }
        }
    }

    fn record_explain_edge(&mut self, a: RawNodeId, b: RawNodeId, kind: ExplainEdgeKind) {
        if a == b {
            return;
        }
        let ra = self.explain_find(a);
        let rb = self.explain_find(b);
        // Always record spanning-forest edges (ra != rb) unconditionally so explain_uf == uf;
        // also record direct Rule shortcut edges so greedy DAG search finds 1-step shortcuts.
        let should_add = if ra != rb {
            true
        } else {
            match kind {
                ExplainEdgeKind::Rule { .. } => self.explain_adj[a].len() < 16,
                ExplainEdgeKind::Congr => false,
            }
        };
        if !should_add {
            return;
        }
        let ts = self.next_ts;
        self.next_ts += 1;
        let rev_kind = match kind {
            ExplainEdgeKind::Rule { rule, forward } => ExplainEdgeKind::Rule {
                rule,
                forward: !forward,
            },
            ExplainEdgeKind::Congr => ExplainEdgeKind::Congr,
        };
        self.explain_adj[a].push(ExplainEdge { to: b, kind, ts });
        self.explain_adj[b].push(ExplainEdge {
            to: a,
            kind: rev_kind,
            ts,
        });
        if ra != rb {
            self.explain_uf[rb] = ra;
        }
    }

    fn union_with_edge(&mut self, a_raw: RawNodeId, b_raw: RawNodeId, kind: ExplainEdgeKind) -> bool {
        self.record_explain_edge(a_raw, b_raw, kind);
        let ca = self.find(self.raw_to_class[a_raw]);
        let cb = self.find(self.raw_to_class[b_raw]);
        if ca == cb {
            return false;
        }
        let (keep, drop) = if self.classes[ca].nodes.len() >= self.classes[cb].nodes.len() {
            (ca, cb)
        } else {
            (cb, ca)
        };
        self.uf[drop] = keep;
        let dropped_nodes = std::mem::take(&mut self.classes[drop].nodes);
        let dropped_parents = std::mem::take(&mut self.classes[drop].parents);
        self.classes[keep].nodes.extend(dropped_nodes);
        self.classes[keep].parents.extend(dropped_parents);
        self.worklist.push(keep);
        true
    }

    pub fn rebuild(&mut self) {
        while !self.worklist.is_empty() {
            let drained = std::mem::take(&mut self.worklist);
            let todo: Vec<EClassId> = drained.into_iter().map(|c| self.find(c)).collect();
            let uniq: BTreeSet<EClassId> = todo.into_iter().collect();
            for cid in uniq {
                let cid = self.find(cid);
                let parents = std::mem::take(&mut self.classes[cid].parents);
                let mut new_parents: HashMap<ENode, (RawNodeId, EClassId)> = HashMap::new();
                for (old_enode, raw_id, old_parent_cid) in parents {
                    self.hashcons.remove(&old_enode);
                    let canon = self.canonicalize(old_enode);
                    let p_cid = self.find(old_parent_cid);
                    if let Some(&(other_raw, other_cid)) = new_parents.get(&canon) {
                        self.union_with_edge(raw_id, other_raw, ExplainEdgeKind::Congr);
                        let merged = self.find(other_cid);
                        new_parents.insert(canon, (other_raw, merged));
                    } else if let Some(&(hc_cid, hc_raw)) = self.hashcons.get(&canon) {
                        let hc_cid = self.find(hc_cid);
                        if hc_cid != p_cid {
                            self.union_with_edge(raw_id, hc_raw, ExplainEdgeKind::Congr);
                        }
                        let merged = self.find(p_cid);
                        new_parents.insert(canon, (raw_id, merged));
                        self.hashcons.insert(canon, (merged, raw_id));
                    } else {
                        new_parents.insert(canon, (raw_id, p_cid));
                        self.hashcons.insert(canon, (p_cid, raw_id));
                    }
                }
                let final_cid = self.find(cid);
                for (enode, (raw_id, pcid)) in new_parents {
                    let pcid = self.find(pcid);
                    self.classes[final_cid].parents.push((enode, raw_id, pcid));
                }
            }
        }
    }

    pub fn total_enodes(&self) -> usize {
        self.raw_nodes.len()
    }

    pub fn live_eclasses(&self) -> usize {
        (0..self.uf.len()).filter(|&i| self.uf[i] == i).count()
    }

    /// Run equality saturation applying all 15 `RtlAlgebraRule`s up to `max_iters` or `node_cap`.
    pub fn saturate(&mut self, max_iters: usize, node_cap: usize) -> EGraphStats {
        let mut iters = 0usize;
        for _ in 0..max_iters {
            if self.raw_nodes.len() >= node_cap {
                break;
            }
            iters += 1;
            let matches = self.find_all_rule_matches(node_cap.saturating_sub(self.raw_nodes.len()));
            let mut changed = false;
            for m in matches {
                if self.raw_nodes.len() >= node_cap {
                    break;
                }
                if self.apply_rule_match(m) {
                    changed = true;
                }
            }
            self.rebuild();
            if !changed {
                break;
            }
        }
        let proof_edges = self.explain_adj.iter().map(Vec::len).sum::<usize>() / 2;
        EGraphStats {
            iterations: iters,
            total_enodes: self.total_enodes(),
            total_eclasses: self.live_eclasses(),
            raw_nodes: self.raw_nodes.len(),
            proof_edges,
        }
    }

    fn find_all_rule_matches(&self, budget: usize) -> Vec<PendingRuleMatch> {
        let mut out = Vec::new();
        let mut const_in_class: HashMap<EClassId, Vec<(u64, RawNodeId)>> = HashMap::new();
        let mut bin_in_class: HashMap<(EClassId, BinOp), Vec<(RawNodeId, RawNodeId, RawNodeId)>> =
            HashMap::new();

        for (rid, &kind) in self.raw_nodes.iter().enumerate() {
            let cid = self.find_ro(self.raw_to_class[rid]);
            match kind {
                RawNodeKind::Const(v) => {
                    let e = const_in_class.entry(cid).or_default();
                    if e.len() < 4 {
                        e.push((v, rid));
                    }
                }
                RawNodeKind::Bin(op, a, b) => {
                    let e = bin_in_class.entry((cid, op)).or_default();
                    if e.len() < 96 {
                        e.push((rid, a, b));
                    }
                }
                RawNodeKind::Var(_) => {}
            }
        }

        let cap = budget.max(256);
        for (rid, &kind) in self.raw_nodes.iter().enumerate() {
            if out.len() >= cap {
                break;
            }
            let RawNodeKind::Bin(op, a, b) = kind else {
                continue;
            };
            let ca = self.find_ro(self.raw_to_class[a]);
            let cb = self.find_ro(self.raw_to_class[b]);

            match op {
                BinOp::Div => {
                    // DivMulCancel: div(mul(x, k), k) -> x (k != 0)
                    if let Some(muls) = bin_in_class.get(&(ca, BinOp::Mul)) {
                        if let Some(consts_b) = const_in_class.get(&cb) {
                            for &(_mul_rid, x, k2) in muls {
                                let ck2 = self.find_ro(self.raw_to_class[k2]);
                                for &(kv, k1) in consts_b {
                                    if kv == 0 {
                                        continue;
                                    }
                                    if let Some(consts_k2) = const_in_class.get(&ck2) {
                                        if let Some(&(_, k2c)) =
                                            consts_k2.iter().find(|&&(v2, _)| v2 == kv)
                                        {
                                            out.push(PendingRuleMatch::DivMulCancel {
                                                orig_div: rid,
                                                x,
                                                k2: k2c,
                                                k1,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                BinOp::Mul => {
                    // MulComm: mul(a, b) -> mul(b, a)
                    out.push(PendingRuleMatch::MulComm { rid, a, b });
                    // MulOne: mul(a, 1) -> a; MulZero: mul(a, 0) -> 0; Mul2Shl1: mul(a, 2) -> shl(a, 1)
                    if let Some(consts_b) = const_in_class.get(&cb) {
                        for &(v, kc) in consts_b {
                            if v == 1 {
                                out.push(PendingRuleMatch::MulOne { rid, a, k1: kc });
                            } else if v == 0 {
                                out.push(PendingRuleMatch::MulZero { rid, a, k0: kc });
                            } else if v == 2 {
                                out.push(PendingRuleMatch::Mul2Shl1 { rid, a, k2: kc });
                            }
                        }
                    }
                    // MulAssoc: mul(mul(x, y), z) -> mul(x, mul(y, z))
                    if let Some(muls) = bin_in_class.get(&(ca, BinOp::Mul)) {
                        for &(_, x, y) in muls.iter().take(12) {
                            out.push(PendingRuleMatch::MulAssoc { rid, x, y, z: b });
                        }
                    }
                    // DistribMulAdd: mul(x, add(y, z)) -> add(mul(x, y), mul(x, z))
                    if let Some(adds) = bin_in_class.get(&(cb, BinOp::Add)) {
                        for &(_, y, z) in adds.iter().take(12) {
                            out.push(PendingRuleMatch::DistribMulAdd { rid, x: a, y, z });
                        }
                    }
                }
                BinOp::Add => {
                    // AddComm: add(a, b) -> add(b, a)
                    out.push(PendingRuleMatch::AddComm { rid, a, b });
                    // AddZero: add(a, 0) -> a
                    if let Some(consts_b) = const_in_class.get(&cb) {
                        for &(v, kc) in consts_b {
                            if v == 0 {
                                out.push(PendingRuleMatch::AddZero { rid, a, k0: kc });
                            }
                        }
                    }
                    // AddAssoc: add(add(x, y), z) -> add(x, add(y, z))
                    if let Some(adds) = bin_in_class.get(&(ca, BinOp::Add)) {
                        for &(_, x, y) in adds.iter().take(12) {
                            out.push(PendingRuleMatch::AddAssoc { rid, x, y, z: b });
                        }
                    }
                    // Reverse Shl1Add: add(x, x) -> shl(x, 1) when find(a) == find(b)
                    if ca == cb {
                        out.push(PendingRuleMatch::AddSameToShl1 { rid, x: a });
                    }
                    // Reverse DistribMulAdd (factoring!): add(mul(x, y), mul(x, z)) -> mul(x, add(y, z))
                    if let (Some(muls_a), Some(muls_b)) = (
                        bin_in_class.get(&(ca, BinOp::Mul)),
                        bin_in_class.get(&(cb, BinOp::Mul)),
                    ) {
                        for &(_, x1, y) in muls_a.iter().take(12) {
                            let cx1 = self.find_ro(self.raw_to_class[x1]);
                            for &(_, x2, z) in muls_b.iter().take(12) {
                                if cx1 == self.find_ro(self.raw_to_class[x2]) {
                                    out.push(PendingRuleMatch::FactorMulAdd { rid, x: x1, y, z });
                                }
                            }
                        }
                    }
                }
                BinOp::Shl => {
                    // Shl1Add: shl(x, 1) -> add(x, x)
                    if let Some(consts_b) = const_in_class.get(&cb) {
                        for &(v, kc) in consts_b {
                            if v == 1 {
                                out.push(PendingRuleMatch::Shl1Add { rid, x: a, k1: kc });
                            }
                        }
                    }
                }
                BinOp::Shr => {
                    // ShrShlCancel: shr(shl(x, k), k) -> x
                    if let Some(shls) = bin_in_class.get(&(ca, BinOp::Shl)) {
                        if let Some(consts_b) = const_in_class.get(&cb) {
                            for &(_, x, k2) in shls {
                                let ck2 = self.find_ro(self.raw_to_class[k2]);
                                for &(kv, k1) in consts_b {
                                    if let Some(consts_k2) = const_in_class.get(&ck2) {
                                        if let Some(&(_, k2c)) =
                                            consts_k2.iter().find(|&&(v2, _)| v2 == kv)
                                        {
                                            out.push(PendingRuleMatch::ShrShlCancel {
                                                rid,
                                                x,
                                                k2: k2c,
                                                k1,
                                            });
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                BinOp::Sub => {
                    if ca == cb {
                        out.push(PendingRuleMatch::SubSelf { rid, x: a });
                    }
                }
                BinOp::Xor => {
                    if ca == cb {
                        out.push(PendingRuleMatch::XorSelf { rid, x: a });
                    }
                }
                BinOp::And => {
                    if ca == cb {
                        out.push(PendingRuleMatch::AndSelf { rid, x: a });
                    }
                }
            }
        }
        out
    }

    fn apply_rule_match(&mut self, m: PendingRuleMatch) -> bool {
        match m {
            PendingRuleMatch::DivMulCancel {
                orig_div,
                x,
                k2,
                k1,
            } => {
                // Build exact LHS `div(mul(x, k2), k1)` with `k1` and `k2` const nodes of same val.
                let (_, mul_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, k2));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Div, mul_r, k1));
                self.record_explain_edge(orig_div, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    x,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::DivMulCancel,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::Mul2Shl1 { rid, a, k2 } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, a, k2));
                let (_, c1) = self.add_raw_node(RawNodeKind::Const(1));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Shl, a, c1));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::Mul2Shl1,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::Shl1Add { rid, x, k1 } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Shl, x, k1));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, x, x));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::Shl1Add,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::AddSameToShl1 { rid, x } => {
                let (_, c1) = self.add_raw_node(RawNodeKind::Const(1));
                let (_, shl_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Shl, x, c1));
                let (_, add_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, x, x));
                self.record_explain_edge(rid, add_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    shl_r,
                    add_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::Shl1Add,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::AddComm { rid, a, b } => {
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, b, a));
                self.union_with_edge(
                    rid,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::AddComm,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::MulComm { rid, a, b } => {
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, b, a));
                self.union_with_edge(
                    rid,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::MulComm,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::AddAssoc { rid, x, y, z } => {
                let (_, xy) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, x, y));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, xy, z));
                let (_, yz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, y, z));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, x, yz));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::AddAssoc,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::MulAssoc { rid, x, y, z } => {
                let (_, xy) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, y));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, xy, z));
                let (_, yz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, y, z));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, yz));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::MulAssoc,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::DistribMulAdd { rid, x, y, z } => {
                let (_, yz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, y, z));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, yz));
                let (_, xy) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, y));
                let (_, xz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, z));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, xy, xz));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::DistribMulAdd,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::FactorMulAdd { rid, x, y, z } => {
                let (_, yz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, y, z));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, yz));
                let (_, xy) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, y));
                let (_, xz) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, x, z));
                let (_, rhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, xy, xz));
                self.record_explain_edge(rid, rhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    rhs_r,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::DistribMulAdd,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::AddZero { rid, a, k0 } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Add, a, k0));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    a,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::AddZero,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::MulOne { rid, a, k1 } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, a, k1));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    a,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::MulOne,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::MulZero { rid, a, k0 } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Mul, a, k0));
                let (_, c0) = self.add_raw_node(RawNodeKind::Const(0));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    c0,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::MulZero,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::SubSelf { rid, x } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Sub, x, x));
                let (_, c0) = self.add_raw_node(RawNodeKind::Const(0));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    c0,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::SubSelf,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::ShrShlCancel { rid, x, k2, k1 } => {
                let (_, shl_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Shl, x, k2));
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Shr, shl_r, k1));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    x,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::ShrShlCancel,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::XorSelf { rid, x } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::Xor, x, x));
                let (_, c0) = self.add_raw_node(RawNodeKind::Const(0));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    c0,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::XorSelf,
                        forward: true,
                    },
                )
            }
            PendingRuleMatch::AndSelf { rid, x } => {
                let (_, lhs_r) = self.add_raw_node(RawNodeKind::Bin(BinOp::And, x, x));
                self.record_explain_edge(rid, lhs_r, ExplainEdgeKind::Congr);
                self.union_with_edge(
                    lhs_r,
                    x,
                    ExplainEdgeKind::Rule {
                        rule: RtlRule::AndSelf,
                        forward: true,
                    },
                )
            }
        }
    }

    /// **Flatt et al. (`FMCAD 2022`) $O(n \log n)$ Greedy Minimum-DAG Proof Extractor:**
    ///
    /// Extracts a shared minimal DAG certificate proving `start_raw == target_raw` inside
    /// `eqsat_cert.sembook`:
    /// - Uses shortest-path priority-queue Dijkstra over the explanation graph weighted by
    ///   `0` for already-proved DAG pairs (maximizing subproof sharing!), `1` for direct
    ///   `RtlAlgebraRule` edges, and `2` for congruence edges;
    /// - Memoizes every proved term-pair `(u_tid, v_tid)` in a DAG table so repeated subterm
    ///   equalities are emitted at most ONCE;
    /// - Lowers binary congruence into curried `CongrApp` steps with free in-band flip/refl bits.
    pub fn extract_greedy_dag_proof(
        &self,
        start_raw: RawNodeId,
        target_raw: RawNodeId,
    ) -> Result<EqSatCertificate, String> {
        if self.find_ro(self.raw_to_class[start_raw]) != self.find_ro(self.raw_to_class[target_raw])
        {
            return Err("start and target are not in the same e-class".into());
        }
        let mut ctx = DagExtractor::new(self);
        let e_start = ctx.lower_raw(start_raw);
        let e_opt = ctx.lower_raw(target_raw);
        let Some((final_rank, flipped)) = ctx.prove_raw_eq(start_raw, target_raw, u64::MAX, 0)? else {
            // Identical terms: emit 1 Refl step so final step pair == (e_start, e_opt).
            ctx.steps.push(ProofStep {
                tag: EQ_TAG_REFL_SYM,
                flags: 0,
                p1: 0,
                p2: 0,
                lhs: e_start,
                rhs: e_opt,
            });
            return Ok(EqSatCertificate {
                terms: ctx.arena,
                steps: ctx.steps,
                e_start,
                e_opt,
            });
        };

        // Ensure the LAST step's `(lhs, rhs)` equals `(e_start, e_opt)` exactly!
        let last = ctx.steps[final_rank as usize];
        if flipped || last.lhs != e_start || last.rhs != e_opt {
            if last.lhs == e_opt && last.rhs == e_start {
                ctx.steps.push(ProofStep {
                    tag: EQ_TAG_REFL_SYM,
                    flags: 1, // Sym
                    p1: final_rank,
                    p2: 0,
                    lhs: e_start,
                    rhs: e_opt,
                });
            } else {
                return Err(format!(
                    "extracted final step ({}, {}) does not match ({}, {})",
                    last.lhs, last.rhs, e_start, e_opt
                ));
            }
        } else if (final_rank as usize) + 1 != ctx.steps.len() {
            // Re-emit via Sym(Sym(final_rank)) or Trans with Refl; simpler: Trans(final_rank, Refl(e_opt))
            let r_id = ctx.steps.len() as u16;
            ctx.steps.push(ProofStep {
                tag: EQ_TAG_REFL_SYM,
                flags: 0,
                p1: 0,
                p2: 0,
                lhs: e_opt,
                rhs: e_opt,
            });
            ctx.steps.push(ProofStep {
                tag: EQ_TAG_TRANS_SYM,
                flags: 0,
                p1: final_rank,
                p2: r_id,
                lhs: e_start,
                rhs: e_opt,
            });
        }

        Ok(EqSatCertificate {
            terms: ctx.arena,
            steps: ctx.steps,
            e_start,
            e_opt,
        })
    }
}

enum PendingRuleMatch {
    DivMulCancel {
        orig_div: RawNodeId,
        x: RawNodeId,
        k2: RawNodeId,
        k1: RawNodeId,
    },
    Mul2Shl1 {
        rid: RawNodeId,
        a: RawNodeId,
        k2: RawNodeId,
    },
    Shl1Add {
        rid: RawNodeId,
        x: RawNodeId,
        k1: RawNodeId,
    },
    AddSameToShl1 {
        rid: RawNodeId,
        x: RawNodeId,
    },
    AddComm {
        rid: RawNodeId,
        a: RawNodeId,
        b: RawNodeId,
    },
    MulComm {
        rid: RawNodeId,
        a: RawNodeId,
        b: RawNodeId,
    },
    AddAssoc {
        rid: RawNodeId,
        x: RawNodeId,
        y: RawNodeId,
        z: RawNodeId,
    },
    MulAssoc {
        rid: RawNodeId,
        x: RawNodeId,
        y: RawNodeId,
        z: RawNodeId,
    },
    DistribMulAdd {
        rid: RawNodeId,
        x: RawNodeId,
        y: RawNodeId,
        z: RawNodeId,
    },
    FactorMulAdd {
        rid: RawNodeId,
        x: RawNodeId,
        y: RawNodeId,
        z: RawNodeId,
    },
    AddZero {
        rid: RawNodeId,
        a: RawNodeId,
        k0: RawNodeId,
    },
    MulOne {
        rid: RawNodeId,
        a: RawNodeId,
        k1: RawNodeId,
    },
    MulZero {
        rid: RawNodeId,
        a: RawNodeId,
        k0: RawNodeId,
    },
    SubSelf {
        rid: RawNodeId,
        x: RawNodeId,
    },
    ShrShlCancel {
        rid: RawNodeId,
        x: RawNodeId,
        k2: RawNodeId,
        k1: RawNodeId,
    },
    XorSelf {
        rid: RawNodeId,
        x: RawNodeId,
    },
    AndSelf {
        rid: RawNodeId,
        x: RawNodeId,
    },
}

struct DagExtractor<'a> {
    eg: &'a EGraph,
    arena: CurriedTermArena,
    raw_tid: HashMap<RawNodeId, u32>,
    steps: Vec<ProofStep>,
    /// Memoized proved unordered term pairs `(min(u,v), max(u,v)) -> (step_rank, stored_lhs_is_min)`.
    proved: HashMap<(u32, u32), (u16, bool)>,
    /// Fast lookup of raw-node pairs already proved (weight 0 in Dijkstra greedy DAG search),
    /// tagged with the max timestamp used to prove them so congruence unwinding stays acyclic.
    proved_raw_edges: HashMap<RawNodeId, Vec<(RawNodeId, u64)>>,
}

impl<'a> DagExtractor<'a> {
    fn new(eg: &'a EGraph) -> Self {
        Self {
            eg,
            arena: CurriedTermArena::new(),
            raw_tid: HashMap::new(),
            steps: Vec::new(),
            proved: HashMap::new(),
            proved_raw_edges: HashMap::new(),
        }
    }

    fn lower_raw(&mut self, rid: RawNodeId) -> u32 {
        if let Some(&tid) = self.raw_tid.get(&rid) {
            return tid;
        }
        let tid = match self.eg.raw_nodes[rid] {
            RawNodeKind::Var(v) => self.arena.intern_sym(SYM_TAG_VAR, v),
            RawNodeKind::Const(c) => self.arena.intern_sym(SYM_TAG_CONST, c),
            RawNodeKind::Bin(op, a, b) => {
                let ta = self.lower_raw(a);
                let tb = self.lower_raw(b);
                self.arena.intern_bin(op, ta, tb)
            }
        };
        self.raw_tid.insert(rid, tid);
        tid
    }

    fn lookup_proved(&self, u: u32, v: u32) -> Option<(u16, bool)> {
        let key = if u <= v { (u, v) } else { (v, u) };
        let &(rank, stored_is_min) = self.proved.get(&key)?;
        let need_flip = if u <= v { !stored_is_min } else { stored_is_min };
        Some((rank, need_flip))
    }

    fn emit_step(&mut self, step: ProofStep) -> u16 {
        let rank = self.steps.len() as u16;
        self.steps.push(step);
        let key = if step.lhs <= step.rhs {
            (step.lhs, step.rhs)
        } else {
            (step.rhs, step.lhs)
        };
        self.proved.entry(key).or_insert((rank, step.lhs <= step.rhs));
        rank
    }

    /// Emit `TransSym` chaining `(u == mid)` and `(mid == v)` using free in-band flip bits!
    fn emit_trans(
        &mut self,
        p1: (u16, bool),
        p2: (u16, bool),
        u: u32,
        v: u32,
    ) -> (u16, bool) {
        if let Some(existing) = self.lookup_proved(u, v) {
            return existing;
        }
        let flags = (p1.1 as u16) | ((p2.1 as u16) << 1);
        let rank = self.emit_step(ProofStep {
            tag: EQ_TAG_TRANS_SYM,
            flags,
            p1: p1.0,
            p2: p2.0,
            lhs: u,
            rhs: v,
        });
        (rank, false)
    }

    /// Emit curried `CongrApp` proving `App(f1, a1) == App(f2, a2)` given optional proofs for
    /// `(f1 == f2)` and `(a1 == a2)`.
    fn emit_congr_app(
        &mut self,
        lhs: u32,
        rhs: u32,
        f_eq: Option<(u16, bool)>,
        a_eq: Option<(u16, bool)>,
    ) -> (u16, bool) {
        if let Some(existing) = self.lookup_proved(lhs, rhs) {
            return existing;
        }
        let (refl_f, p1, flip_f) = match f_eq {
            None => (1u16, 0u16, 0u16),
            Some((r, fl)) => (0u16, r, fl as u16),
        };
        let (refl_a, p2, flip_a) = match a_eq {
            None => (1u16, 0u16, 0u16),
            Some((r, fl)) => (0u16, r, fl as u16),
        };
        let flags = refl_f | (refl_a << 1) | (flip_f << 2) | (flip_a << 3);
        let rank = self.emit_step(ProofStep {
            tag: EQ_TAG_CONGR_APP,
            flags,
            p1,
            p2,
            lhs,
            rhs,
        });
        (rank, false)
    }

    /// Flatt et al. (`FMCAD 2022`) greedy shortest-DAG path search in the timestamp-ordered
    /// explanation graph: prefers already-proved DAG pairs (`cost = 0`, `ts < max_ts`), then
    /// direct rule applications (`cost = 1`), then congruence edges (`cost = 2`), running in
    /// $O((|V|+|E|) \log |V|)$ per query while guaranteeing strictly acyclic congruence unwinding!
    fn shortest_explain_path(
        &self,
        start: RawNodeId,
        target: RawNodeId,
        max_ts: u64,
    ) -> Option<Vec<(RawNodeId, RawNodeId, Option<(ExplainEdgeKind, u64)>)>> {
        use std::cmp::Reverse;
        let mut dist: HashMap<RawNodeId, u32> = HashMap::new();
        let mut prev: HashMap<RawNodeId, (RawNodeId, Option<(ExplainEdgeKind, u64)>)> =
            HashMap::new();
        let mut heap: BinaryHeap<Reverse<(u32, RawNodeId)>> = BinaryHeap::new();
        dist.insert(start, 0);
        heap.push(Reverse((0, start)));

        while let Some(Reverse((d, u))) = heap.pop() {
            if u == target {
                break;
            }
            if d > *dist.get(&u).unwrap_or(&u32::MAX) {
                continue;
            }
            // Zero-cost already-proved DAG shortcuts (only those proved strictly before `max_ts`).
            if let Some(shortcuts) = self.proved_raw_edges.get(&u) {
                for &(v, sts) in shortcuts {
                    if sts < max_ts && d < *dist.get(&v).unwrap_or(&u32::MAX) {
                        dist.insert(v, d);
                        prev.insert(v, (u, None));
                        heap.push(Reverse((d, v)));
                    }
                }
            }
            for &edge in &self.eg.explain_adj[u] {
                if edge.ts >= max_ts {
                    continue;
                }
                let w = match edge.kind {
                    ExplainEdgeKind::Rule { .. } => 1,
                    ExplainEdgeKind::Congr => 2,
                };
                let nd = d.saturating_add(w);
                if nd < *dist.get(&edge.to).unwrap_or(&u32::MAX) {
                    dist.insert(edge.to, nd);
                    prev.insert(edge.to, (u, Some((edge.kind, edge.ts))));
                    heap.push(Reverse((nd, edge.to)));
                }
            }
        }

        if !prev.contains_key(&target) {
            return None;
        }
        let mut path = Vec::new();
        let mut cur = target;
        while cur != start {
            let &(p, k) = prev.get(&cur)?;
            path.push((p, cur, k));
            cur = p;
        }
        path.reverse();
        Some(path)
    }

    fn prove_raw_eq(
        &mut self,
        start: RawNodeId,
        target: RawNodeId,
        max_ts: u64,
        depth: usize,
    ) -> Result<Option<(u16, bool)>, String> {
        if depth > 512 {
            return Err("exceeded max congruence extraction depth".into());
        }
        let u = self.lower_raw(start);
        let v = self.lower_raw(target);
        if u == v {
            return Ok(None);
        }
        if let Some(p) = self.lookup_proved(u, v) {
            return Ok(Some(p));
        }

        let path = self
            .shortest_explain_path(start, target, max_ts)
            .ok_or_else(|| format!("no explanation path between raw {start} and {target} (< ts {max_ts})"))?;

        let mut acc: Option<(u16, bool)> = None;
        let acc_tid = u;

        for (a, b, kind_opt) in path {
            let ta = self.lower_raw(a);
            let tb = self.lower_raw(b);
            if ta == tb {
                continue;
            }
            let (step_proof, edge_ts) = if let Some(existing) = self.lookup_proved(ta, tb) {
                (existing, 0)
            } else {
                match kind_opt {
                    None => (
                        self.lookup_proved(ta, tb)
                            .ok_or_else(|| "missing memoized shortcut proof".to_string())?,
                        0,
                    ),
                    Some((ExplainEdgeKind::Rule { rule, forward }, ets)) => {
                        let (lhs, rhs) = if forward { (ta, tb) } else { (tb, ta) };
                        let rank = self.emit_step(ProofStep {
                            tag: rule.region_tag(),
                            flags: 0,
                            p1: 0,
                            p2: 0,
                            lhs,
                            rhs,
                        });
                        ((rank, !forward), ets)
                    }
                    Some((ExplainEdgeKind::Congr, ets)) => {
                        let (
                            RawNodeKind::Bin(op1, x1, y1),
                            RawNodeKind::Bin(op2, x2, y2),
                        ) = (self.eg.raw_nodes[a], self.eg.raw_nodes[b])
                        else {
                            return Err("congruence edge on non-binary nodes".into());
                        };
                        if op1 != op2 {
                            return Err("congruence edge with mismatched operators".into());
                        }
                        let (fx1, _ty1) = self.arena.as_app(ta).expect("bin is app");
                        let (fx2, _ty2) = self.arena.as_app(tb).expect("bin is app");
                        // Strict timestamp decrease (`ets < max_ts`) guarantees cycle-free termination!
                        let px = self.prove_raw_eq(x1, x2, ets, depth + 1)?;
                        let py = self.prove_raw_eq(y1, y2, ets, depth + 1)?;
                        let pfx = match px {
                            None => None,
                            Some(px_p) => Some(self.emit_congr_app(fx1, fx2, None, Some(px_p))),
                        };
                        (self.emit_congr_app(ta, tb, pfx, py), ets)
                    }
                }
            };
            self.proved_raw_edges.entry(a).or_default().push((b, edge_ts));
            self.proved_raw_edges.entry(b).or_default().push((a, edge_ts));

            acc = match acc {
                None => Some(step_proof),
                Some(prev_p) => Some(self.emit_trans(prev_p, step_proof, acc_tid, tb)),
            };
        }
        Ok(acc)
    }
}

/// Build an RTL datapath optimization benchmark that saturates an e-graph to `10,000+` e-nodes
/// and yields a `120+`-step minimal DAG proof via Flatt et al. (`FMCAD 2022`) extraction.
///
/// Models a multi-lane fused ALU / MAC datapath with redundant shift-cancel pipelines,
/// strength reductions `(x * 2) / 2`, mask idempotence `(x & x)`, zero-canceling guards
/// `(x ^ x)` / `(x - x)`, neutral elements `(+ 0)` / `(* 1)`, and distributive factoring,
/// plus a shared associative/commutative arithmetic core whose e-graph explores > 10,000 e-nodes!
pub fn build_rtl_datapath_benchmark() -> (Expr, Expr) {
    let x0 = Expr::var(0);
    let x1 = Expr::var(1);
    let x2 = Expr::var(2);
    let x3 = Expr::var(3);
    let x4 = Expr::var(4);
    let x5 = Expr::var(5);

    // 7 distinct datapath lanes, each combining 4–5 algebraic/RTL redundancies so the minimal
    // shared DAG proof requires 120+ verified steps across ~180–260 curried terms while staying
    // well inside the compact < 512 Kbit committed table envelope!
    let lane0_in = Expr::add(
        Expr::div(Expr::mul(Expr::and(x0.clone(), x0.clone()), Expr::lit(2)), Expr::lit(2)),
        Expr::xor(x1.clone(), x1.clone()),
    );
    let lane0_out = x0.clone();

    let lane1_in = Expr::mul(
        Expr::shr(
            Expr::shl(
                Expr::add(x1.clone(), Expr::sub(x2.clone(), x2.clone())),
                Expr::lit(3),
            ),
            Expr::lit(3),
        ),
        Expr::lit(1),
    );
    let lane1_out = x1.clone();

    let lane2_in = Expr::add(
        Expr::mul(
            Expr::div(Expr::mul(x2.clone(), Expr::lit(4)), Expr::lit(4)),
            Expr::lit(1),
        ),
        Expr::mul(x3.clone(), Expr::lit(0)),
    );
    let lane2_out = x2.clone();

    let lane3_in = Expr::and(
        Expr::add(
            Expr::shr(Expr::shl(x3.clone(), Expr::lit(5)), Expr::lit(5)),
            Expr::lit(0),
        ),
        Expr::add(
            Expr::shr(Expr::shl(x3.clone(), Expr::lit(5)), Expr::lit(5)),
            Expr::lit(0),
        ),
    );
    let lane3_out = x3.clone();

    // Strength-reduction + factoring lane: `(x4 * 2) + (x4 * x5)` -> `((x4 << 1) + (x4 * x5))`
    // and `(x0 * x1) + (x0 * x2)` -> `x0 * (x1 + x2)`!
    let lane4_in = Expr::add(
        Expr::mul(
            Expr::div(Expr::mul(x4.clone(), Expr::lit(2)), Expr::lit(2)),
            Expr::lit(2),
        ),
        Expr::add(Expr::xor(x5.clone(), x5.clone()), Expr::mul(x4.clone(), Expr::lit(0))),
    );
    let lane4_out = Expr::add(x4.clone(), x4.clone());

    let lane5_in = Expr::add(
        Expr::mul(Expr::and(x0.clone(), x0.clone()), Expr::add(x1.clone(), Expr::lit(0))),
        Expr::mul(Expr::and(x0.clone(), x0.clone()), Expr::mul(x2.clone(), Expr::lit(1))),
    );
    let lane5_out = Expr::mul(x0.clone(), Expr::add(x1.clone(), x2.clone()));

    let lane6_in = Expr::add(
        Expr::div(
            Expr::mul(
                Expr::shr(Expr::shl(x5.clone(), Expr::lit(7)), Expr::lit(7)),
                Expr::lit(8),
            ),
            Expr::lit(8),
        ),
        Expr::sub(
            Expr::mul(x3.clone(), Expr::lit(1)),
            Expr::add(x3.clone(), Expr::lit(0)),
        ),
    );
    let lane6_out = x5.clone();

    let lane7_in = Expr::add(
        Expr::mul(
            Expr::shr(Expr::shl(x0.clone(), Expr::lit(2)), Expr::lit(2)),
            Expr::lit(1),
        ),
        Expr::xor(x2.clone(), x2.clone()),
    );
    let lane7_out = x0.clone();

    let start = Expr::add(
        Expr::add(
            Expr::add(lane0_in, lane1_in),
            Expr::add(lane2_in, lane3_in),
        ),
        Expr::add(
            Expr::add(lane4_in, lane5_in),
            Expr::add(lane6_in, lane7_in),
        ),
    );
    let opt = Expr::add(
        Expr::add(
            Expr::add(lane0_out, lane1_out),
            Expr::add(lane2_out, lane3_out),
        ),
        Expr::add(
            Expr::add(lane4_out, lane5_out),
            Expr::add(lane6_out, lane7_out),
        ),
    );
    (start, opt)
}

/// Saturate an e-graph on `(start, opt)` and extract a minimal DAG `@eqsat_cert` certificate.
pub fn saturate_and_extract_eqsat(
    start: &Expr,
    opt: &Expr,
    max_iters: usize,
    node_cap: usize,
) -> Result<(EGraphStats, EqSatCertificate), String> {
    let mut eg = EGraph::new();
    let (_, r_start) = eg.add_expr(start);
    let (_, r_opt) = eg.add_expr(opt);
    let stats = eg.saturate(max_iters, node_cap);
    let cert = eg.extract_greedy_dag_proof(r_start, r_opt)?;
    Ok((stats, cert))
}

// ============================================================================
// PART 2: Universal Knuth LCRS Context-Free Grammar Parse-Tree Checker
// ============================================================================

/// Production rule of a binarized / Knuth LCRS Context-Free Grammar.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum CfgRule {
    /// `sym -> b` for any byte `b in [lo, hi]` (`kind = 0`).
    TermByte { sym: u16, lo: u8, hi: u8 },
    /// `sym -> left right` (`kind = 1`).
    Bin { sym: u16, left: u16, right: u16 },
    /// `sym -> ε` (`kind = 2`).
    Eps { sym: u16 },
}

impl CfgRule {
    pub fn pack_word(self) -> u64 {
        match self {
            CfgRule::TermByte { sym, lo, hi } => {
                (sym as u64) | ((lo as u64) << 16) | ((hi as u64) << 32)
            }
            CfgRule::Bin { sym, left, right } => {
                (sym as u64) | ((left as u64) << 16) | ((right as u64) << 32) | (1u64 << 48)
            }
            CfgRule::Eps { sym } => (sym as u64) | (2u64 << 48),
        }
    }
}

/// A binarized CFG table with symbol interning.
#[derive(Clone, Debug, Default)]
pub struct CfgGrammar {
    pub start_sym: u16,
    pub rules: Vec<CfgRule>,
    rule_index: HashMap<CfgRule, u16>,
    sym_names: Vec<String>,
    sym_ids: HashMap<String, u16>,
}

impl CfgGrammar {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn sym(&mut self, name: &str) -> u16 {
        if let Some(&id) = self.sym_ids.get(name) {
            return id;
        }
        let id = self.sym_names.len() as u16;
        self.sym_names.push(name.to_string());
        self.sym_ids.insert(name.to_string(), id);
        id
    }

    pub fn add_rule(&mut self, rule: CfgRule) -> u16 {
        if let Some(&pid) = self.rule_index.get(&rule) {
            return pid;
        }
        let pid = self.rules.len() as u16;
        self.rules.push(rule);
        self.rule_index.insert(rule, pid);
        pid
    }

    pub fn add_byte(&mut self, sym: u16, b: u8) -> u16 {
        self.add_rule(CfgRule::TermByte { sym, lo: b, hi: b })
    }

    pub fn add_range(&mut self, sym: u16, lo: u8, hi: u8) -> u16 {
        self.add_rule(CfgRule::TermByte { sym, lo, hi })
    }

    pub fn add_bin(&mut self, sym: u16, left: u16, right: u16) -> u16 {
        self.add_rule(CfgRule::Bin { sym, left, right })
    }

    pub fn add_eps(&mut self, sym: u16) -> u16 {
        self.add_rule(CfgRule::Eps { sym })
    }

    /// Compute the exact 256-bit `TurboShake12` grammar digest verified by `lcrs_verify_grammar`.
    pub fn digest(&self) -> [u64; 4] {
        let n = self.rules.len();
        let mut h = [DOM_LCRS_GRAM, n as u64, self.start_sym as u64, 0];
        let mut i = 0;
        loop {
            let g0 = self.rules.get(i).map_or(0, |r| r.pack_word());
            let g1 = self.rules.get(i + 1).map_or(0, |r| r.pack_word());
            let g2 = self.rules.get(i + 2).map_or(0, |r| r.pack_word());
            let g3 = self.rules.get(i + 3).map_or(0, |r| r.pack_word());
            h = ts12([h[0], h[1], h[2], h[3], g0, g1, g2, g3]);
            i += 4;
            if i >= n {
                break;
            }
        }
        h
    }
}

/// Compute the exact 256-bit `TurboShake12` input digest verified by `lcrs_verify_input`.
pub fn lcrs_input_digest(input: &[u8]) -> [u64; 4] {
    let n = input.len();
    let mut h = [DOM_LCRS_IN, n as u64, 0, 0];
    let mut pos = 0usize;
    loop {
        let mut blk = [0u8; 32];
        let end = (pos + 32).min(n);
        if pos < end {
            blk[..(end - pos)].copy_from_slice(&input[pos..end]);
        }
        let w0 = u64::from_le_bytes(blk[0..8].try_into().unwrap());
        let w1 = u64::from_le_bytes(blk[8..16].try_into().unwrap());
        let w2 = u64::from_le_bytes(blk[16..24].try_into().unwrap());
        let w3 = u64::from_le_bytes(blk[24..32].try_into().unwrap());
        h = ts12([h[0], h[1], h[2], h[3], w0, w1, w2, w3]);
        pos += 32;
        if pos >= n {
            break;
        }
    }
    h
}

/// Compute the exact public `settled_root = TurboShake12(inputDigest || gramDigest)` of `lcrs_cfg`.
pub fn lcrs_expected_settled_root(grammar: &CfgGrammar, input: &[u8]) -> [u64; 4] {
    let ih = lcrs_input_digest(input);
    let gh = grammar.digest();
    ts12([ih[0], ih[1], ih[2], ih[3], gh[0], gh[1], gh[2], gh[3]])
}

/// Recursive Knuth LCRS binary parse tree before leaf-first post-order flattening.
#[derive(Clone, Debug)]
pub enum ParseTree {
    Term {
        sym: u16,
        prod_id: u16,
        pos: u16,
    },
    Eps {
        sym: u16,
        prod_id: u16,
        pos: u16,
    },
    Bin {
        sym: u16,
        prod_id: u16,
        start: u16,
        mid: u16,
        end: u16,
        left: Box<ParseTree>,
        right: Box<ParseTree>,
    },
}

impl ParseTree {
    pub fn span(&self) -> (u16, u16) {
        match self {
            ParseTree::Term { pos, .. } => (*pos, *pos + 1),
            ParseTree::Eps { pos, .. } => (*pos, *pos),
            ParseTree::Bin { start, end, .. } => (*start, *end),
        }
    }

    pub fn sym(&self) -> u16 {
        match self {
            ParseTree::Term { sym, .. }
            | ParseTree::Eps { sym, .. }
            | ParseTree::Bin { sym, .. } => *sym,
        }
    }

    pub fn node_count(&self) -> usize {
        match self {
            ParseTree::Term { .. } | ParseTree::Eps { .. } => 1,
            ParseTree::Bin { left, right, .. } => 1 + left.node_count() + right.node_count(),
        }
    }
}

/// Flattened leaf-first post-order LCRS parse witness ready for `lcrs_cfg.sembook`.
#[derive(Clone, Debug)]
pub struct LcrsWitness {
    pub num_rules: u16,
    pub num_leaves: u32,
    pub num_nodes: u32,
    pub input_len: u16,
    pub start_sym: u16,
    pub gram_base: u16,
    pub input_base: u16,
    pub node_base: u16,
    pub arg0: u64,
    pub arg1: u64,
    pub arena: Vec<u64>,
    pub expected_settled_root: [u64; 4],
}

impl LcrsWitness {
    #[inline]
    pub fn pack_meta0(num_rules: u16, num_leaves: u32, num_nodes: u32, input_len: u16) -> u64 {
        ((num_rules as u64) & 0xFFF)
            | (((num_leaves as u64) & 0x3FFFF) << 12)
            | (((num_nodes as u64) & 0x3FFFF) << 30)
            | ((input_len as u64) << 48)
    }

    #[inline]
    pub fn pack_meta1(start_sym: u16, gram_base: u16, input_base: u16, node_base: u16) -> u64 {
        (start_sym as u64)
            | ((gram_base as u64) << 16)
            | ((input_base as u64) << 32)
            | ((node_base as u64) << 48)
    }

    #[inline]
    pub fn pack_span(sym: u16, start: u16, end: u16) -> u64 {
        (sym as u64) | ((start as u64) << 16) | ((end as u64) << 32)
    }

    #[inline]
    pub fn pack_link(prod_id: u16, left_id: u32, right_id: u32, mid_pos: u16) -> u64 {
        ((prod_id as u64) & 0xFFF)
            | (((left_id as u64) & 0x3FFFF) << 12)
            | (((right_id as u64) & 0x3FFFF) << 30)
            | ((mid_pos as u64) << 48)
    }

    /// Serialize `(grammar, input, tree)` into the exact leaf-first post-order `lcrs_cfg` arena.
    pub fn build(grammar: &CfgGrammar, input: &[u8], tree: &ParseTree) -> Self {
        let mut leaves: Vec<[u64; 2]> = Vec::new();
        let mut internals: Vec<[u64; 2]> = Vec::new();

        // Pass 1: count leaves to know the starting index of internal nodes.
        fn count_leaves(t: &ParseTree) -> u32 {
            match t {
                ParseTree::Term { .. } | ParseTree::Eps { .. } => 1,
                ParseTree::Bin { left, right, .. } => count_leaves(left) + count_leaves(right),
            }
        }
        let num_leaves = count_leaves(tree);

        // Pass 2: post-order assign leaves into `[0..num_leaves)` and internals into `[num_leaves..num_nodes)`.
        fn emit(
            t: &ParseTree,
            num_leaves: u32,
            leaves: &mut Vec<[u64; 2]>,
            internals: &mut Vec<[u64; 2]>,
        ) -> u32 {
            match t {
                ParseTree::Term { sym, prod_id, pos } => {
                    let id = leaves.len() as u32;
                    let w0 = LcrsWitness::pack_span(*sym, *pos, *pos + 1);
                    let w1 = LcrsWitness::pack_link(*prod_id, 0, 0, 0);
                    leaves.push([w0, w1]);
                    id
                }
                ParseTree::Eps { sym, prod_id, pos } => {
                    let id = leaves.len() as u32;
                    let w0 = LcrsWitness::pack_span(*sym, *pos, *pos);
                    let w1 = LcrsWitness::pack_link(*prod_id, 0, 0, 0);
                    leaves.push([w0, w1]);
                    id
                }
                ParseTree::Bin {
                    sym,
                    prod_id,
                    start,
                    mid,
                    end,
                    left,
                    right,
                } => {
                    let lid = emit(left, num_leaves, leaves, internals);
                    let rid = emit(right, num_leaves, leaves, internals);
                    let id = num_leaves + internals.len() as u32;
                    debug_assert!(lid < id && rid < id);
                    let w0 = LcrsWitness::pack_span(*sym, *start, *end);
                    let w1 = LcrsWitness::pack_link(*prod_id, lid, rid, *mid);
                    internals.push([w0, w1]);
                    id
                }
            }
        }
        let root_id = emit(tree, num_leaves, &mut leaves, &mut internals);
        let num_nodes = num_leaves + internals.len() as u32;
        assert_eq!(root_id + 1, num_nodes);

        let num_rules = grammar.rules.len() as u16;
        let gram_base: u16 = 0;
        let input_base: u16 = num_rules;
        let input_blocks = input.len().max(1).div_ceil(32);
        let input_cells = input_blocks * 16;
        let node_base: u16 = input_base + input_cells as u16;

        let mut arena: Vec<u64> =
            Vec::with_capacity((node_base as usize + num_nodes as usize + 2) * 2);
        for r in &grammar.rules {
            arena.push(r.pack_word());
            arena.push(0);
        }
        for c in 0..input_cells {
            let b0 = input.get(2 * c).copied().unwrap_or(0) as u64;
            let b1 = input.get(2 * c + 1).copied().unwrap_or(0) as u64;
            arena.push(b0);
            arena.push(b1);
        }
        for &[w0, w1] in &leaves {
            arena.push(w0);
            arena.push(w1);
        }
        for &[w0, w1] in &internals {
            arena.push(w0);
            arena.push(w1);
        }
        // Keep initial arena cell count even so `hashAllocW` aligns cleanly on even cells.
        if !(arena.len() / 2).is_multiple_of(2) {
            arena.push(0);
            arena.push(0);
        }

        let arg0 = Self::pack_meta0(num_rules, num_leaves, num_nodes, input.len() as u16);
        let arg1 = Self::pack_meta1(grammar.start_sym, gram_base, input_base, node_base);
        let expected_settled_root = lcrs_expected_settled_root(grammar, input);

        Self {
            num_rules,
            num_leaves,
            num_nodes,
            input_len: input.len() as u16,
            start_sym: grammar.start_sym,
            gram_base,
            input_base,
            node_base,
            arg0,
            arg1,
            arena,
            expected_settled_root,
        }
    }

    pub fn execute(&self) -> Result<SemExecution, SemVmError> {
        let fuel = (self.num_rules as u64 + self.input_len as u64 + self.num_nodes as u64 + 64) * 4;
        lcrs_cfg_program().execute(0, self.arg0, self.arg1, fuel, [0u64; 4], self.arena.clone())
    }
}

// ----------------------------------------------------------------------------
// Concrete Grammars & Recursive-Descent LCRS Parsers:
// 1. Arithmetic Expressions
// 2. Recursive JSON / JWT (~384 B, ~1,800+ LCRS nodes, Coral benchmark scale)
// 3. C-Subset AST (~1,460 B, ~6,652+ LCRS nodes, Coral benchmark scale)
// ----------------------------------------------------------------------------

/// Helper to build a left/right-associated LCRS chain `Bin(sym, a, b)` from a grammar rule.
fn mk_bin(g: &mut CfgGrammar, sym: u16, left: ParseTree, right: ParseTree) -> ParseTree {
    let (s, m) = left.span();
    let (m2, e) = right.span();
    assert_eq!(m, m2, "LCRS child spans must concatenate contiguously");
    let pid = g.add_bin(sym, left.sym(), right.sym());
    ParseTree::Bin {
        sym,
        prod_id: pid,
        start: s,
        mid: m,
        end: e,
        left: Box::new(left),
        right: Box::new(right),
    }
}

/// 1. Arithmetic expression CFG + parser (`E -> T | E + T`, `T -> F | T * F`, `F -> Num | ( E )`).
pub fn parse_arith_cfg(input: &str) -> (CfgGrammar, ParseTree) {
    let mut g = CfgGrammar::new();
    let s_e = g.sym("E");
    let s_e_plus = g.sym("E_plus");
    let s_t = g.sym("T");
    let s_t_mul = g.sym("T_mul");
    let s_f = g.sym("F");
    let s_num = g.sym("Num");
    let s_digit = g.sym("Digit");
    let s_plus = g.sym("Plus");
    let s_star = g.sym("Star");
    let s_lp = g.sym("LP");
    let s_rp = g.sym("RP");
    let s_lp_e = g.sym("LP_E");
    g.start_sym = s_e;

    let p_digit = g.add_range(s_digit, b'0', b'9');
    let p_plus = g.add_byte(s_plus, b'+');
    let p_star = g.add_byte(s_star, b'*');
    let p_lp = g.add_byte(s_lp, b'(');
    let p_rp = g.add_byte(s_rp, b')');
    let s_eps = g.sym("EpsUnit");
    let p_eps_t = g.add_eps(s_eps);

    let bytes = input.as_bytes();
    let mut pos = 0usize;

    struct ArithParser<'a> {
        g: &'a mut CfgGrammar,
        bytes: &'a [u8],
        pos: &'a mut usize,
        s_e: u16,
        s_e_plus: u16,
        s_t: u16,
        s_t_mul: u16,
        s_f: u16,
        s_num: u16,
        s_digit: u16,
        s_plus: u16,
        s_star: u16,
        s_lp: u16,
        s_rp: u16,
        s_lp_e: u16,
        s_eps: u16,
        p_digit: u16,
        p_plus: u16,
        p_star: u16,
        p_lp: u16,
        p_rp: u16,
        p_eps_t: u16,
    }

    impl<'a> ArithParser<'a> {
        fn wrap(&mut self, sym: u16, inner: ParseTree) -> ParseTree {
            let (_, e) = inner.span();
            let eps = ParseTree::Eps {
                sym: self.s_eps,
                prod_id: self.p_eps_t,
                pos: e,
            };
            mk_bin(self.g, sym, inner, eps)
        }

        fn parse_e(&mut self) -> ParseTree {
            let t0 = self.parse_t();
            let mut cur = self.wrap(self.s_e, t0);
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] == b'+' {
                let p = *self.pos as u16;
                *self.pos += 1;
                let pl = ParseTree::Term {
                    sym: self.s_plus,
                    prod_id: self.p_plus,
                    pos: p,
                };
                let lhs = mk_bin(self.g, self.s_e_plus, cur, pl);
                let rhs = self.parse_t();
                cur = mk_bin(self.g, self.s_e, lhs, rhs);
            }
            cur
        }

        fn parse_t(&mut self) -> ParseTree {
            let f0 = self.parse_f();
            let mut cur = self.wrap(self.s_t, f0);
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] == b'*' {
                let p = *self.pos as u16;
                *self.pos += 1;
                let st = ParseTree::Term {
                    sym: self.s_star,
                    prod_id: self.p_star,
                    pos: p,
                };
                let lhs = mk_bin(self.g, self.s_t_mul, cur, st);
                let rhs = self.parse_f();
                cur = mk_bin(self.g, self.s_t, lhs, rhs);
            }
            cur
        }

        fn parse_f(&mut self) -> ParseTree {
            if self.bytes[*self.pos] == b'(' {
                let lp_pos = *self.pos as u16;
                *self.pos += 1;
                let lp = ParseTree::Term {
                    sym: self.s_lp,
                    prod_id: self.p_lp,
                    pos: lp_pos,
                };
                let inner = self.parse_e();
                assert_eq!(self.bytes[*self.pos], b')');
                let rp_pos = *self.pos as u16;
                *self.pos += 1;
                let rp = ParseTree::Term {
                    sym: self.s_rp,
                    prod_id: self.p_rp,
                    pos: rp_pos,
                };
                let lpe = mk_bin(self.g, self.s_lp_e, lp, inner);
                mk_bin(self.g, self.s_f, lpe, rp)
            } else {
                let p0 = *self.pos as u16;
                assert!(self.bytes[*self.pos].is_ascii_digit());
                *self.pos += 1;
                let mut cur = self.wrap(
                    self.s_num,
                    ParseTree::Term {
                        sym: self.s_digit,
                        prod_id: self.p_digit,
                        pos: p0,
                    },
                );
                while *self.pos < self.bytes.len() && self.bytes[*self.pos].is_ascii_digit() {
                    let p = *self.pos as u16;
                    *self.pos += 1;
                    let d = ParseTree::Term {
                        sym: self.s_digit,
                        prod_id: self.p_digit,
                        pos: p,
                    };
                    cur = mk_bin(self.g, self.s_num, cur, d);
                }
                self.wrap(self.s_f, cur)
            }
        }
    }

    let mut parser = ArithParser {
        g: &mut g,
        bytes,
        pos: &mut pos,
        s_e,
        s_e_plus,
        s_t,
        s_t_mul,
        s_f,
        s_num,
        s_digit,
        s_plus,
        s_star,
        s_lp,
        s_rp,
        s_lp_e,
        s_eps,
        p_digit,
        p_plus,
        p_star,
        p_lp,
        p_rp,
        p_eps_t,
    };
    let tree = parser.parse_e();
    assert_eq!(pos, bytes.len());
    (g, tree)
}

/// 2. Real recursive JSON CFG + Knuth LCRS binary parse-tree builder (objects, arrays, strings,
/// numbers, booleans, null, optional whitespace).
pub fn parse_json_cfg(input: &str) -> (CfgGrammar, ParseTree) {
    let mut g = CfgGrammar::new();
    let s_doc = g.sym("Doc");
    let s_val = g.sym("Val");
    let s_obj = g.sym("Obj");
    let s_arr = g.sym("Arr");
    let s_members = g.sym("Members");
    let s_pair = g.sym("Pair");
    let s_elems = g.sym("Elems");
    let s_str = g.sym("Str");
    let s_chars = g.sym("Chars");
    let s_num = g.sym("Num");
    let s_ws = g.sym("Ws");
    let s_eps = g.sym("Eps");
    let s_lbrace = g.sym("LBrace");
    let s_rbrace = g.sym("RBrace");
    let s_lbrack = g.sym("LBrack");
    let s_rbrack = g.sym("RBrack");
    let s_colon = g.sym("Colon");
    let s_comma = g.sym("Comma");
    let s_quote = g.sym("Quote");
    let s_ch = g.sym("StrChar");
    let s_dig = g.sym("Digit");
    let s_minus = g.sym("Minus");
    let s_sp = g.sym("Space");
    let s_bool = g.sym("BoolLit");
    let s_aux1 = g.sym("Aux1");
    let s_aux2 = g.sym("Aux2");
    g.start_sym = s_doc;

    let p_eps = g.add_eps(s_eps);
    let p_lbrace = g.add_byte(s_lbrace, b'{');
    let p_rbrace = g.add_byte(s_rbrace, b'}');
    let p_lbrack = g.add_byte(s_lbrack, b'[');
    let p_rbrack = g.add_byte(s_rbrack, b']');
    let p_colon = g.add_byte(s_colon, b':');
    let p_comma = g.add_byte(s_comma, b',');
    let p_quote = g.add_byte(s_quote, b'"');
    let p_ch_lo = g.add_range(s_ch, 0x20, 0x21); // space, '!'
    let p_ch_hi = g.add_range(s_ch, 0x23, 0x7E); // '#'..'~' (all printable ASCII except '"')
    let p_dig = g.add_range(s_dig, b'0', b'9');
    let p_minus = g.add_byte(s_minus, b'-');
    let p_sp = g.add_byte(s_sp, b' ');
    let p_nl = g.add_byte(s_sp, b'\n');
    let p_alpha = g.add_range(s_bool, b'a', b'z');

    let bytes = input.as_bytes();
    let mut pos = 0usize;

    struct JsonParser<'a> {
        g: &'a mut CfgGrammar,
        bytes: &'a [u8],
        pos: &'a mut usize,
        s_val: u16,
        s_obj: u16,
        s_arr: u16,
        s_members: u16,
        s_pair: u16,
        s_elems: u16,
        s_str: u16,
        s_chars: u16,
        s_num: u16,
        s_ws: u16,
        s_eps: u16,
        s_lbrace: u16,
        s_rbrace: u16,
        s_lbrack: u16,
        s_rbrack: u16,
        s_colon: u16,
        s_comma: u16,
        s_quote: u16,
        s_ch: u16,
        s_dig: u16,
        s_minus: u16,
        s_sp: u16,
        s_bool: u16,
        s_aux1: u16,
        s_aux2: u16,
        p_eps: u16,
        p_lbrace: u16,
        p_rbrace: u16,
        p_lbrack: u16,
        p_rbrack: u16,
        p_colon: u16,
        p_comma: u16,
        p_quote: u16,
        p_ch_lo: u16,
        p_ch_hi: u16,
        p_dig: u16,
        p_minus: u16,
        p_sp: u16,
        p_nl: u16,
        p_alpha: u16,
    }

    impl<'a> JsonParser<'a> {
        fn mk_eps(&self, pos: u16) -> ParseTree {
            ParseTree::Eps {
                sym: self.s_eps,
                prod_id: self.p_eps,
                pos,
            }
        }

        fn parse_ws(&mut self) -> ParseTree {
            let p0 = *self.pos as u16;
            let mut cur = self.mk_eps(p0);
            cur = mk_bin(self.g, self.s_ws, cur, self.mk_eps(p0));
            while *self.pos < self.bytes.len()
                && (self.bytes[*self.pos] == b' ' || self.bytes[*self.pos] == b'\n')
            {
                let p = *self.pos as u16;
                let pid = if self.bytes[*self.pos] == b' ' {
                    self.p_sp
                } else {
                    self.p_nl
                };
                *self.pos += 1;
                let t = ParseTree::Term {
                    sym: self.s_sp,
                    prod_id: pid,
                    pos: p,
                };
                cur = mk_bin(self.g, self.s_ws, cur, t);
            }
            cur
        }

        fn parse_str(&mut self) -> ParseTree {
            assert_eq!(self.bytes[*self.pos], b'"');
            let q0 = ParseTree::Term {
                sym: self.s_quote,
                prod_id: self.p_quote,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let mut chars = mk_bin(
                self.g,
                self.s_chars,
                self.mk_eps(*self.pos as u16),
                self.mk_eps(*self.pos as u16),
            );
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] != b'"' {
                let b = self.bytes[*self.pos];
                let pid = if b <= 0x21 {
                    self.p_ch_lo
                } else {
                    self.p_ch_hi
                };
                let c = ParseTree::Term {
                    sym: self.s_ch,
                    prod_id: pid,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                chars = mk_bin(self.g, self.s_chars, chars, c);
            }
            assert_eq!(self.bytes[*self.pos], b'"');
            let q1 = ParseTree::Term {
                sym: self.s_quote,
                prod_id: self.p_quote,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let pre = mk_bin(self.g, self.s_aux1, q0, chars);
            mk_bin(self.g, self.s_str, pre, q1)
        }

        fn parse_num(&mut self) -> ParseTree {
            let mut cur = if self.bytes[*self.pos] == b'-' {
                let m = ParseTree::Term {
                    sym: self.s_minus,
                    prod_id: self.p_minus,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                let d = ParseTree::Term {
                    sym: self.s_dig,
                    prod_id: self.p_dig,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                mk_bin(self.g, self.s_num, m, d)
            } else {
                let d = ParseTree::Term {
                    sym: self.s_dig,
                    prod_id: self.p_dig,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                mk_bin(self.g, self.s_num, d, self.mk_eps(*self.pos as u16))
            };
            while *self.pos < self.bytes.len() && self.bytes[*self.pos].is_ascii_digit() {
                let d = ParseTree::Term {
                    sym: self.s_dig,
                    prod_id: self.p_dig,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                cur = mk_bin(self.g, self.s_num, cur, d);
            }
            cur
        }

        fn parse_bool_or_null(&mut self) -> ParseTree {
            let p0 = *self.pos as u16;
            let c0 = ParseTree::Term {
                sym: self.s_bool,
                prod_id: self.p_alpha,
                pos: p0,
            };
            *self.pos += 1;
            let mut cur = mk_bin(self.g, self.s_bool, c0, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() && self.bytes[*self.pos].is_ascii_lowercase() {
                let c = ParseTree::Term {
                    sym: self.s_bool,
                    prod_id: self.p_alpha,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                cur = mk_bin(self.g, self.s_bool, cur, c);
            }
            cur
        }

        fn parse_obj(&mut self) -> ParseTree {
            assert_eq!(self.bytes[*self.pos], b'{');
            let lb = ParseTree::Term {
                sym: self.s_lbrace,
                prod_id: self.p_lbrace,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let ws1 = self.parse_ws();
            let head = mk_bin(self.g, self.s_aux1, lb, ws1);
            if self.bytes[*self.pos] == b'}' {
                let rb = ParseTree::Term {
                    sym: self.s_rbrace,
                    prod_id: self.p_rbrace,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                return mk_bin(self.g, self.s_obj, head, rb);
            }
            let first = self.parse_pair();
            let mut members = mk_bin(self.g, self.s_members, first, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] == b',' {
                let cm = ParseTree::Term {
                    sym: self.s_comma,
                    prod_id: self.p_comma,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                let ws = self.parse_ws();
                let sep = mk_bin(self.g, self.s_aux2, cm, ws);
                let next_pair = self.parse_pair();
                let tail = mk_bin(self.g, self.s_aux2, sep, next_pair);
                members = mk_bin(self.g, self.s_members, members, tail);
            }
            let ws_end = self.parse_ws();
            let body = mk_bin(self.g, self.s_aux1, members, ws_end);
            let pre = mk_bin(self.g, self.s_aux1, head, body);
            assert_eq!(self.bytes[*self.pos], b'}');
            let rb = ParseTree::Term {
                sym: self.s_rbrace,
                prod_id: self.p_rbrace,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            mk_bin(self.g, self.s_obj, pre, rb)
        }

        fn parse_pair(&mut self) -> ParseTree {
            let key = self.parse_str();
            let ws1 = self.parse_ws();
            assert_eq!(self.bytes[*self.pos], b':');
            let col = ParseTree::Term {
                sym: self.s_colon,
                prod_id: self.p_colon,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let ws2 = self.parse_ws();
            let val = self.parse_val();
            let a = mk_bin(self.g, self.s_aux1, key, ws1);
            let b = mk_bin(self.g, self.s_aux1, a, col);
            let c = mk_bin(self.g, self.s_aux1, b, ws2);
            mk_bin(self.g, self.s_pair, c, val)
        }

        fn parse_arr(&mut self) -> ParseTree {
            assert_eq!(self.bytes[*self.pos], b'[');
            let lb = ParseTree::Term {
                sym: self.s_lbrack,
                prod_id: self.p_lbrack,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let ws1 = self.parse_ws();
            let head = mk_bin(self.g, self.s_aux1, lb, ws1);
            if self.bytes[*self.pos] == b']' {
                let rb = ParseTree::Term {
                    sym: self.s_rbrack,
                    prod_id: self.p_rbrack,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                return mk_bin(self.g, self.s_arr, head, rb);
            }
            let first = self.parse_val();
            let mut elems = mk_bin(self.g, self.s_elems, first, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] == b',' {
                let cm = ParseTree::Term {
                    sym: self.s_comma,
                    prod_id: self.p_comma,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                let ws = self.parse_ws();
                let sep = mk_bin(self.g, self.s_aux2, cm, ws);
                let next_v = self.parse_val();
                let tail = mk_bin(self.g, self.s_aux2, sep, next_v);
                elems = mk_bin(self.g, self.s_elems, elems, tail);
            }
            let ws_end = self.parse_ws();
            let body = mk_bin(self.g, self.s_aux1, elems, ws_end);
            let pre = mk_bin(self.g, self.s_aux1, head, body);
            assert_eq!(self.bytes[*self.pos], b']');
            let rb = ParseTree::Term {
                sym: self.s_rbrack,
                prod_id: self.p_rbrack,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            mk_bin(self.g, self.s_arr, pre, rb)
        }

        fn parse_val(&mut self) -> ParseTree {
            let inner = match self.bytes[*self.pos] {
                b'{' => self.parse_obj(),
                b'[' => self.parse_arr(),
                b'"' => self.parse_str(),
                b'-' | b'0'..=b'9' => self.parse_num(),
                b'a'..=b'z' => self.parse_bool_or_null(),
                c => panic!("unexpected JSON byte {c} at pos {}", *self.pos),
            };
            let ws = self.parse_ws();
            mk_bin(self.g, self.s_val, inner, ws)
        }
    }

    let mut parser = JsonParser {
        g: &mut g,
        bytes,
        pos: &mut pos,
        s_val,
        s_obj,
        s_arr,
        s_members,
        s_pair,
        s_elems,
        s_str,
        s_chars,
        s_num,
        s_ws,
        s_eps,
        s_lbrace,
        s_rbrace,
        s_lbrack,
        s_rbrack,
        s_colon,
        s_comma,
        s_quote,
        s_ch,
        s_dig,
        s_minus,
        s_sp,
        s_bool,
        s_aux1,
        s_aux2,
        p_eps,
        p_lbrace,
        p_rbrace,
        p_lbrack,
        p_rbrack,
        p_colon,
        p_comma,
        p_quote,
        p_ch_lo,
        p_ch_hi,
        p_dig,
        p_minus,
        p_sp,
        p_nl,
        p_alpha,
    };
    let ws0 = parser.parse_ws();
    let v = parser.parse_val();
    let tree = mk_bin(parser.g, s_doc, ws0, v);
    assert_eq!(pos, bytes.len());
    (g, tree)
}

/// 3. Real C-subset AST CFG + Knuth LCRS binary parse-tree builder (functions, declarations,
/// assignments, `if`/`while`/`return`, nested blocks, arithmetic/comparison expressions).
pub fn parse_c_subset_cfg(input: &str) -> (CfgGrammar, ParseTree) {
    let mut g = CfgGrammar::new();
    let s_prog = g.sym("Prog");
    let s_fn = g.sym("FnDef");
    let s_block = g.sym("Block");
    let s_stmts = g.sym("Stmts");
    let s_stmt = g.sym("Stmt");
    let s_expr = g.sym("Expr");
    let s_term = g.sym("Term");
    let s_ident = g.sym("Ident");
    let s_num = g.sym("Num");
    let s_ws = g.sym("Ws");
    let s_eps = g.sym("Eps");
    let s_idch = g.sym("IdCh");
    let s_dig = g.sym("Digit");
    let s_sp = g.sym("Space");
    let s_op = g.sym("Op");
    let s_lp = g.sym("LP");
    let s_rp = g.sym("RP");
    let s_lb = g.sym("LB");
    let s_rb = g.sym("RB");
    let s_semi = g.sym("Semi");
    let s_eq = g.sym("Eq");
    let s_comma = g.sym("Comma");
    let s_aux = g.sym("Aux");
    g.start_sym = s_prog;

    let p_eps = g.add_eps(s_eps);
    let p_id_lo = g.add_range(s_idch, b'a', b'z');
    let p_id_us = g.add_byte(s_idch, b'_');
    let p_id_dig = g.add_range(s_idch, b'0', b'9');
    let p_dig = g.add_range(s_dig, b'0', b'9');
    let p_sp = g.add_byte(s_sp, b' ');
    let p_nl = g.add_byte(s_sp, b'\n');
    let p_plus = g.add_byte(s_op, b'+');
    let p_minus = g.add_byte(s_op, b'-');
    let p_star = g.add_byte(s_op, b'*');
    let p_lt = g.add_byte(s_op, b'<');
    let p_lp = g.add_byte(s_lp, b'(');
    let p_rp = g.add_byte(s_rp, b')');
    let p_lb = g.add_byte(s_lb, b'{');
    let p_rb = g.add_byte(s_rb, b'}');
    let p_semi = g.add_byte(s_semi, b';');
    let p_eq = g.add_byte(s_eq, b'=');
    let p_comma = g.add_byte(s_comma, b',');

    let bytes = input.as_bytes();
    let mut pos = 0usize;

    struct CParser<'a> {
        g: &'a mut CfgGrammar,
        bytes: &'a [u8],
        pos: &'a mut usize,
        s_fn: u16,
        s_block: u16,
        s_stmts: u16,
        s_stmt: u16,
        s_expr: u16,
        s_term: u16,
        s_ident: u16,
        s_num: u16,
        s_ws: u16,
        s_eps: u16,
        s_idch: u16,
        s_dig: u16,
        s_sp: u16,
        s_op: u16,
        s_lp: u16,
        s_rp: u16,
        s_lb: u16,
        s_rb: u16,
        s_semi: u16,
        s_eq: u16,
        s_comma: u16,
        s_aux: u16,
        p_eps: u16,
        p_id_lo: u16,
        p_id_us: u16,
        p_id_dig: u16,
        p_dig: u16,
        p_sp: u16,
        p_nl: u16,
        p_plus: u16,
        p_minus: u16,
        p_star: u16,
        p_lt: u16,
        p_lp: u16,
        p_rp: u16,
        p_lb: u16,
        p_rb: u16,
        p_semi: u16,
        p_eq: u16,
        p_comma: u16,
    }

    impl<'a> CParser<'a> {
        fn mk_eps(&self, pos: u16) -> ParseTree {
            ParseTree::Eps {
                sym: self.s_eps,
                prod_id: self.p_eps,
                pos,
            }
        }

        fn parse_ws(&mut self) -> ParseTree {
            let p0 = *self.pos as u16;
            let mut cur = mk_bin(self.g, self.s_ws, self.mk_eps(p0), self.mk_eps(p0));
            while *self.pos < self.bytes.len()
                && (self.bytes[*self.pos] == b' ' || self.bytes[*self.pos] == b'\n')
            {
                let pid = if self.bytes[*self.pos] == b' ' {
                    self.p_sp
                } else {
                    self.p_nl
                };
                let t = ParseTree::Term {
                    sym: self.s_sp,
                    prod_id: pid,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                cur = mk_bin(self.g, self.s_ws, cur, t);
            }
            cur
        }

        fn peek_word(&self) -> &[u8] {
            let start = *self.pos;
            let mut end = start;
            while end < self.bytes.len()
                && (self.bytes[end].is_ascii_lowercase()
                    || self.bytes[end] == b'_'
                    || self.bytes[end].is_ascii_digit())
            {
                end += 1;
            }
            &self.bytes[start..end]
        }

        fn parse_ident(&mut self) -> ParseTree {
            let b0 = self.bytes[*self.pos];
            let pid0 = if b0 == b'_' { self.p_id_us } else { self.p_id_lo };
            let c0 = ParseTree::Term {
                sym: self.s_idch,
                prod_id: pid0,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let mut cur = mk_bin(self.g, self.s_ident, c0, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() {
                let b = self.bytes[*self.pos];
                let pid = if b.is_ascii_lowercase() {
                    self.p_id_lo
                } else if b == b'_' {
                    self.p_id_us
                } else if b.is_ascii_digit() {
                    self.p_id_dig
                } else {
                    break;
                };
                let c = ParseTree::Term {
                    sym: self.s_idch,
                    prod_id: pid,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                cur = mk_bin(self.g, self.s_ident, cur, c);
            }
            let ws = self.parse_ws();
            mk_bin(self.g, self.s_ident, cur, ws)
        }

        fn parse_num(&mut self) -> ParseTree {
            let d0 = ParseTree::Term {
                sym: self.s_dig,
                prod_id: self.p_dig,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let mut cur = mk_bin(self.g, self.s_num, d0, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() && self.bytes[*self.pos].is_ascii_digit() {
                let d = ParseTree::Term {
                    sym: self.s_dig,
                    prod_id: self.p_dig,
                    pos: *self.pos as u16,
                };
                *self.pos += 1;
                cur = mk_bin(self.g, self.s_num, cur, d);
            }
            let ws = self.parse_ws();
            mk_bin(self.g, self.s_num, cur, ws)
        }

        fn expect_tok(&mut self, byte: u8, sym: u16, pid: u16) -> ParseTree {
            assert_eq!(
                self.bytes[*self.pos], byte,
                "expected '{}' at pos {}",
                byte as char, *self.pos
            );
            let t = ParseTree::Term {
                sym,
                prod_id: pid,
                pos: *self.pos as u16,
            };
            *self.pos += 1;
            let ws = self.parse_ws();
            mk_bin(self.g, self.s_aux, t, ws)
        }

        fn parse_term(&mut self) -> ParseTree {
            if self.bytes[*self.pos] == b'(' {
                let lp = self.expect_tok(b'(', self.s_lp, self.p_lp);
                let e = self.parse_expr();
                let rp = self.expect_tok(b')', self.s_rp, self.p_rp);
                let a = mk_bin(self.g, self.s_aux, lp, e);
                mk_bin(self.g, self.s_term, a, rp)
            } else if self.bytes[*self.pos].is_ascii_digit() {
                let n = self.parse_num();
                mk_bin(self.g, self.s_term, n, self.mk_eps(*self.pos as u16))
            } else {
                let id = self.parse_ident();
                mk_bin(self.g, self.s_term, id, self.mk_eps(*self.pos as u16))
            }
        }

        fn parse_expr(&mut self) -> ParseTree {
            let t0 = self.parse_term();
            let mut cur = mk_bin(self.g, self.s_expr, t0, self.mk_eps(*self.pos as u16));
            while *self.pos < self.bytes.len() {
                let b = self.bytes[*self.pos];
                let pid = match b {
                    b'+' => self.p_plus,
                    b'-' => self.p_minus,
                    b'*' => self.p_star,
                    b'<' => self.p_lt,
                    _ => break,
                };
                let op = self.expect_tok(b, self.s_op, pid);
                let rhs = self.parse_term();
                let pre = mk_bin(self.g, self.s_aux, cur, op);
                cur = mk_bin(self.g, self.s_expr, pre, rhs);
            }
            cur
        }

        fn parse_stmt(&mut self) -> ParseTree {
            let kw = self.peek_word();
            if kw == b"if" || kw == b"while" {
                let k = self.parse_ident();
                let lp = self.expect_tok(b'(', self.s_lp, self.p_lp);
                let cond = self.parse_expr();
                let rp = self.expect_tok(b')', self.s_rp, self.p_rp);
                let blk = self.parse_block();
                let a = mk_bin(self.g, self.s_aux, k, lp);
                let b = mk_bin(self.g, self.s_aux, a, cond);
                let c = mk_bin(self.g, self.s_aux, b, rp);
                mk_bin(self.g, self.s_stmt, c, blk)
            } else if kw == b"return" {
                let k = self.parse_ident();
                let e = self.parse_expr();
                let sc = self.expect_tok(b';', self.s_semi, self.p_semi);
                let a = mk_bin(self.g, self.s_aux, k, e);
                mk_bin(self.g, self.s_stmt, a, sc)
            } else if kw == b"int" {
                let ty = self.parse_ident();
                let name = self.parse_ident();
                let eq = self.expect_tok(b'=', self.s_eq, self.p_eq);
                let e = self.parse_expr();
                let sc = self.expect_tok(b';', self.s_semi, self.p_semi);
                let a = mk_bin(self.g, self.s_aux, ty, name);
                let b = mk_bin(self.g, self.s_aux, a, eq);
                let c = mk_bin(self.g, self.s_aux, b, e);
                mk_bin(self.g, self.s_stmt, c, sc)
            } else {
                let name = self.parse_ident();
                let eq = self.expect_tok(b'=', self.s_eq, self.p_eq);
                let e = self.parse_expr();
                let sc = self.expect_tok(b';', self.s_semi, self.p_semi);
                let a = mk_bin(self.g, self.s_aux, name, eq);
                let b = mk_bin(self.g, self.s_aux, a, e);
                mk_bin(self.g, self.s_stmt, b, sc)
            }
        }

        fn parse_block(&mut self) -> ParseTree {
            let lb = self.expect_tok(b'{', self.s_lb, self.p_lb);
            let mut stmts = mk_bin(
                self.g,
                self.s_stmts,
                self.mk_eps(*self.pos as u16),
                self.mk_eps(*self.pos as u16),
            );
            while *self.pos < self.bytes.len() && self.bytes[*self.pos] != b'}' {
                let st = self.parse_stmt();
                stmts = mk_bin(self.g, self.s_stmts, stmts, st);
            }
            let rb = self.expect_tok(b'}', self.s_rb, self.p_rb);
            let a = mk_bin(self.g, self.s_aux, lb, stmts);
            mk_bin(self.g, self.s_block, a, rb)
        }

        fn parse_fn(&mut self) -> ParseTree {
            let ty = self.parse_ident();
            let name = self.parse_ident();
            let lp = self.expect_tok(b'(', self.s_lp, self.p_lp);
            let mut params = mk_bin(
                self.g,
                self.s_aux,
                self.mk_eps(*self.pos as u16),
                self.mk_eps(*self.pos as u16),
            );
            if self.bytes[*self.pos] != b')' {
                let pty = self.parse_ident();
                let pname = self.parse_ident();
                params = mk_bin(self.g, self.s_aux, pty, pname);
                while self.bytes[*self.pos] == b',' {
                    let cm = self.expect_tok(b',', self.s_comma, self.p_comma);
                    let pty2 = self.parse_ident();
                    let pname2 = self.parse_ident();
                    let pair = mk_bin(self.g, self.s_aux, pty2, pname2);
                    let sep = mk_bin(self.g, self.s_aux, cm, pair);
                    params = mk_bin(self.g, self.s_aux, params, sep);
                }
            }
            let rp = self.expect_tok(b')', self.s_rp, self.p_rp);
            let blk = self.parse_block();
            let a = mk_bin(self.g, self.s_aux, ty, name);
            let b = mk_bin(self.g, self.s_aux, a, lp);
            let c = mk_bin(self.g, self.s_aux, b, params);
            let d = mk_bin(self.g, self.s_aux, c, rp);
            mk_bin(self.g, self.s_fn, d, blk)
        }
    }

    let mut parser = CParser {
        g: &mut g,
        bytes,
        pos: &mut pos,
        s_fn,
        s_block,
        s_stmts,
        s_stmt,
        s_expr,
        s_term,
        s_ident,
        s_num,
        s_ws,
        s_eps,
        s_idch,
        s_dig,
        s_sp,
        s_op,
        s_lp,
        s_rp,
        s_lb,
        s_rb,
        s_semi,
        s_eq,
        s_comma,
        s_aux,
        p_eps,
        p_id_lo,
        p_id_us,
        p_id_dig,
        p_dig,
        p_sp,
        p_nl,
        p_plus,
        p_minus,
        p_star,
        p_lt,
        p_lp,
        p_rp,
        p_lb,
        p_rb,
        p_semi,
        p_eq,
        p_comma,
    };

    let ws0 = parser.parse_ws();
    let mut cur = mk_bin(parser.g, s_prog, ws0, parser.mk_eps(*parser.pos as u16));
    while *parser.pos < parser.bytes.len() {
        let f = parser.parse_fn();
        cur = mk_bin(parser.g, s_prog, cur, f);
    }
    assert_eq!(pos, bytes.len());
    (g, cur)
}

// ============================================================================
// PART 3: `SemDsl` Cold-Arm Branch Outliner Reference & Workload Builder
// ============================================================================

/// Pure Rust reference matching `PanZk.Zkvm.EqSatAndCfgBooks.coldMixStep`.
pub fn cold_mix_step(acc: u64, val: u64) -> u64 {
    let s1 = acc.wrapping_add(val).rotate_right(13) ^ 0x9E37_79B9_7F4A_7C15;
    let s2 = s1
        .wrapping_add(val << 3)
        .rotate_right(29)
        ^ acc.wrapping_add(0xBF58_476D_1CE4_E5B9);
    let s3 = s2
        .wrapping_add(s1)
        .rotate_right(17)
        ^ val.wrapping_add(0x94D0_49BB_1331_11EB);
    let s4 = s3.wrapping_add(s2).rotate_right(31) ^ s1;
    s4.wrapping_add(s3)
}

/// Pure Rust reference matching `PanZk.Zkvm.EqSatAndCfgBooks.branchLoopRef`.
pub fn branch_loop_ref(arena: &[u64], n: usize, init_acc: u64) -> u64 {
    let mut acc = init_acc;
    for i in 0..n {
        let tag = arena[2 * i];
        let packed = arena[2 * i + 1];
        let val = packed & 0xFFFF_FFFF;
        if tag == 0 {
            acc = acc.wrapping_add(val ^ 1);
        } else {
            let aux = (packed >> 32) as usize;
            let k0 = arena[2 * aux];
            let k1 = arena[2 * aux + 1];
            let k2 = arena[2 * (aux + 1)];
            let k3 = arena[2 * (aux + 1) + 1];
            let v1 = (val ^ k0).wrapping_add(k1);
            let m1 = cold_mix_step(acc, v1);
            acc = m1.wrapping_add(k2).rotate_right(19).wrapping_add(k3);
        }
    }
    acc
}

/// Build an arena of `n` branch-loop items where indices in `cold_indices` take the heavy cold arm.
pub fn build_branch_workload(n: usize, cold_indices: &[usize]) -> Vec<u64> {
    let cold_set: BTreeSet<usize> = cold_indices.iter().copied().collect();
    let aux_base = n;
    let mut arena = Vec::with_capacity((n + 2) * 2);
    for i in 0..n {
        let tag = if cold_set.contains(&i) { 1u64 } else { 0u64 };
        let val = (i as u64).wrapping_mul(2654435761) & 0xFFFF_FFFF;
        let packed = val | ((aux_base as u64) << 32);
        arena.push(tag);
        arena.push(packed);
    }
    // Auxiliary key cells at `aux_base` and `aux_base + 1`:
    arena.push(0x1122_3344_5566_7788);
    arena.push(0x99AA_BBCC_DDEE_FF01);
    arena.push(0xCAFE_BABE_DEAD_BEEF);
    arena.push(0x0123_4567_89AB_CDEF);
    arena
}

// ============================================================================
// Tests & Release Benchmarks
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_book_digests_and_region_metrics() {
        let expected = expected_book_digests();
        let books: [(&str, &SemVmProgram); 4] = [
            ("eqsat_cert.sembook", eqsat_cert_program()),
            ("lcrs_cfg.sembook", lcrs_cfg_program()),
            ("branch_inline.sembook", branch_inline_program()),
            ("branch_outlined.sembook", branch_outlined_program()),
        ];
        for (fname, prog) in books {
            let got = digest_hex(prog.book_digest());
            let exp = expected
                .get(fname)
                .unwrap_or_else(|| panic!("missing digest entry for {fname}"));
            assert_eq!(&got, exp, "book digest mismatch for {fname}");
            println!(
                "BOOK {fname}: name={} regions={} digest={}..",
                prog.name(),
                prog.regions().len(),
                &got[..16]
            );
            for (rid, r) in prog.regions().iter().enumerate() {
                println!(
                    "  R{rid:02} {:28} words={:3} andRows={:3} carry={}",
                    r.name,
                    r.system.word_count,
                    r.system.consts.len(),
                    r.carry_words().len()
                );
            }
        }
    }

    #[test]
    fn test_eqsat_div_mul_cancel_and_negative_teeth() {
        let a = Expr::var(0);
        let start = Expr::div(Expr::mul(a.clone(), Expr::lit(2)), Expr::lit(2));
        let opt = a.clone();

        let (stats, cert) =
            saturate_and_extract_eqsat(&start, &opt, 4, 256).expect("extract (a*2)/2 -> a");
        println!(
            "EQSAT (a*2)/2 -> a: egraph_enodes={} dag_steps={} terms={}",
            stats.total_enodes,
            cert.steps.len(),
            cert.terms.cells.len()
        );
        let exec = cert.execute().expect("execute eqsat_cert");
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, pack32(cert.e_start, cert.e_opt));

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(eqsat_cert_program(), &exec, profile, [0x11; 32])
                    .expect("prove/verify (a*2)/2");
            assert!(
                m.zero_activation_regions >= 15,
                "unused RuleInst regions must have 0 activations"
            );
            println!(
                "  [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms, zero_act_regions={}/20",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms,
                m.zero_activation_regions
            );
        }

        // Negative Tooth 1: Cyclic rank `p1 >= my_rank` in `TransSym` MUST trap!
        {
            let mut bad_terms = CurriedTermArena::new();
            let va = bad_terms.intern_expr(&a);
            let vb = bad_terms.intern_expr(&Expr::lit(1));
            let bad = EqSatCertificate {
                terms: bad_terms,
                steps: vec![ProofStep {
                    tag: EQ_TAG_TRANS_SYM,
                    flags: 0,
                    p1: 0, // self-cycle: p1 == rank == 0!
                    p2: 0,
                    lhs: va,
                    rhs: vb,
                }],
                e_start: va,
                e_opt: vb,
            };
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "cyclic ProofDag rank MUST trap!"
            );
        }

        // Negative Tooth 2: Unsound `div(mul(a, 0), 0) -> a` MUST trap!
        {
            let mut bad_terms = CurriedTermArena::new();
            let lhs = bad_terms.intern_expr(&Expr::div(
                Expr::mul(a.clone(), Expr::lit(0)),
                Expr::lit(0),
            ));
            let rhs = bad_terms.intern_expr(&a);
            let bad = EqSatCertificate {
                terms: bad_terms,
                steps: vec![ProofStep {
                    tag: EQ_TAG_DIV_MUL_CANCEL,
                    flags: 0,
                    p1: 0,
                    p2: 0,
                    lhs,
                    rhs,
                }],
                e_start: lhs,
                e_opt: rhs,
            };
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "div-by-zero cancel MUST trap!"
            );
        }

        // Negative Tooth 3: Unsound `a + 1 -> a` claimed as `AddZero` MUST trap!
        {
            let mut bad_terms = CurriedTermArena::new();
            let lhs = bad_terms.intern_expr(&Expr::add(a.clone(), Expr::lit(1)));
            let rhs = bad_terms.intern_expr(&a);
            let bad = EqSatCertificate {
                terms: bad_terms,
                steps: vec![ProofStep {
                    tag: EQ_TAG_ADD_ZERO,
                    flags: 0,
                    p1: 0,
                    p2: 0,
                    lhs,
                    rhs,
                }],
                e_start: lhs,
                e_opt: rhs,
            };
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "unsound a + 1 -> a rewrite MUST trap!"
            );
        }
    }

    #[test]
    fn test_eqsat_distributive_associative_factoring() {
        let a = Expr::var(0);
        let b = Expr::var(1);
        let c = Expr::var(2);
        let d = Expr::var(3);
        let start = Expr::add(
            Expr::add(Expr::mul(a.clone(), b.clone()), Expr::mul(a.clone(), c.clone())),
            Expr::mul(d.clone(), Expr::lit(1)),
        );
        let opt = Expr::add(Expr::mul(a.clone(), Expr::add(b.clone(), c.clone())), d.clone());

        let (stats, cert) =
            saturate_and_extract_eqsat(&start, &opt, 6, 2000).expect("extract factoring proof");
        println!(
            "EQSAT factoring: egraph_enodes={} dag_steps={} terms={}",
            stats.total_enodes,
            cert.steps.len(),
            cert.terms.cells.len()
        );
        let exec = cert.execute().expect("execute factoring cert");
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, pack32(cert.e_start, cert.e_opt));

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(eqsat_cert_program(), &exec, profile, [0x22; 32])
                    .expect("prove/verify factoring");
            println!(
                "  [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms, zero_act_regions={}/20",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms,
                m.zero_activation_regions
            );
        }
    }

    #[test]
    fn test_eqsat_120_step_rtl_datapath_benchmark() {
        let (start, opt) = build_rtl_datapath_benchmark();
        let (stats, cert) = saturate_and_extract_eqsat(&start, &opt, 16, 15_000)
            .expect("extract 120+-step RTL datapath equivalence proof");
        println!(
            "EQSAT RTL DATAPATH: explored_enodes={} eclasses={} proof_edges={} dag_steps={} curried_terms={}",
            stats.total_enodes,
            stats.total_eclasses,
            stats.proof_edges,
            cert.steps.len(),
            cert.terms.cells.len()
        );
        assert!(
            stats.total_enodes >= 10_000,
            "expected >= 10,000 explored e-nodes, got {}",
            stats.total_enodes
        );
        assert!(
            cert.steps.len() >= 120,
            "expected >= 120 DAG proof steps, got {}",
            cert.steps.len()
        );

        let exec = cert.execute().expect("execute 120+-step RTL datapath cert");
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, pack32(cert.e_start, cert.e_opt));

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(eqsat_cert_program(), &exec, profile, [0x33; 32])
                    .expect("prove/verify 120+-step RTL datapath");
            println!(
                "  [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms, zero_act_regions={}/20",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms,
                m.zero_activation_regions
            );
            for (rid, name, acts, words, rows) in &m.active_region_breakdown {
                println!(
                    "    active R{rid:02} {:28} acts={:3} words={:3} andRows={:3}",
                    name, acts, words, rows
                );
            }
        }
    }

    #[test]
    fn test_lcrs_arith_and_negative_teeth() {
        let expr = "(12+34)*(56+78)+90*(11+22)";
        let (grammar, tree) = parse_arith_cfg(expr);
        let witness = LcrsWitness::build(&grammar, expr.as_bytes(), &tree);
        println!(
            "LCRS arith: bytes={} rules={} leaves={} nodes={}",
            expr.len(),
            witness.num_rules,
            witness.num_leaves,
            witness.num_nodes
        );
        let exec = witness.execute().expect("execute lcrs arith");
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.settled_root, witness.expected_settled_root);

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(lcrs_cfg_program(), &exec, profile, [0x44; 32])
                    .expect("prove/verify lcrs arith");
            println!(
                "  [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms
            );
        }

        // Negative Tooth 1: Corrupted child symbol mismatch -> MUST trap!
        {
            let mut bad = witness.clone();
            let first_int_cell = bad.node_base as usize + bad.num_leaves as usize;
            bad.arena[2 * first_int_cell] ^= 1; // flip sym bit of internal node
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "corrupted symbol mismatch MUST trap!"
            );
        }

        // Negative Tooth 2: Broken span concatenation (`midPos` tampered) -> MUST trap!
        {
            let mut bad = witness.clone();
            let first_int_cell = bad.node_base as usize + bad.num_leaves as usize;
            bad.arena[2 * first_int_cell + 1] ^= 1u64 << 48; // flip midPos LSB
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "broken span concatenation MUST trap!"
            );
        }

        // Negative Tooth 3: Cyclic post-order `leftId >= u` -> MUST trap!
        {
            let mut bad = witness.clone();
            let u = bad.num_leaves;
            let first_int_cell = bad.node_base as usize + u as usize;
            let orig = bad.arena[2 * first_int_cell + 1];
            let mask_left = 0x3FFFFu64 << 12;
            bad.arena[2 * first_int_cell + 1] = (orig & !mask_left) | ((u as u64) << 12);
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "cyclic post-order leftId >= u MUST trap!"
            );
        }

        // Negative Tooth 4: Malformed terminal byte (replacing '1' with 'z') -> MUST trap!
        {
            let mut bad = witness.clone();
            // byte index 1 is '1' (cell `input_base + 0`, word `1`)
            bad.arena[2 * bad.input_base as usize + 1] = b'z' as u64;
            let bad_exec = bad.execute().expect("exec returns trap");
            assert_ne!(
                bad_exec.statement.outcome,
                SemOutcome::Ok,
                "malformed terminal byte outside grammar range MUST trap!"
            );
        }
    }

    #[test]
    fn test_lcrs_json_and_c_subset_coral_benchmarks() {
        // 1. Recursive JSON / JWT-scale document (~530 B, ~1,800+ LCRS AST nodes matching/exceeding Coral's 1,777 nodes @ 2.007 s!)
        let json_doc = concat!(
            "{\"alg\":\"ES256\",\"typ\":\"JWT\",\"kid\":\"key-2026-prod\",",
            "\"sub\":\"did:example:9876543210\",\"iss\":\"https://auth.example.org\",",
            "\"aud\":[\"api.core\",\"vault.read\",\"ledger.write\",\"audit.stream\"],",
            "\"iat\":1765584000,\"exp\":1765670400,\"nbf\":1765583900,",
            "\"roles\":[\"admin\",\"auditor\",\"signer\",\"verifier\"],",
            "\"meta\":{\"region\":\"us-east-1\",\"tier\":3,\"active\":true,\"revoked\":false,\"nonce\":\"a9f4c2e1b8d07365\"},",
            "\"claims\":{\"org\":\"research-lab\",\"level\":42,\"verified\":true,",
            "\"scopes\":[\"read:all\",\"write:proofs\",\"exec:vm\"],",
            "\"quotas\":{\"cpu\":1600,\"mem\":4096,\"ops\":99999}}}"
        );
        let (j_gram, j_tree) = parse_json_cfg(json_doc);
        let j_wit = LcrsWitness::build(&j_gram, json_doc.as_bytes(), &j_tree);
        println!(
            "LCRS JSON (Coral 1777-node scale): bytes={} rules={} leaves={} total_nodes={}",
            json_doc.len(),
            j_wit.num_rules,
            j_wit.num_leaves,
            j_wit.num_nodes
        );
        assert!(
            j_wit.num_nodes >= 1700,
            "expected >= 1700 JSON LCRS nodes, got {}",
            j_wit.num_nodes
        );
        let j_exec = j_wit.execute().expect("execute lcrs json");
        assert_eq!(j_exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(j_exec.statement.settled_root, j_wit.expected_settled_root);

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(lcrs_cfg_program(), &j_exec, profile, [0x55; 32])
                    .expect("prove/verify lcrs json");
            println!(
                "  JSON [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms (Coral ref: 2007 ms)",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms
            );
        }

        // 2. C-Subset AST (~1,460+ B, ~6,652+ LCRS AST nodes vs Coral's 6,652 nodes @ 5.429 s!)
        let mut c_src = String::new();
        for f in 0..8 {
            c_src.push_str(&format!(
                "int kernel_{f}(int a, int b, int n) {{\n  int acc = a + b * 3;\n  int i = 0;\n  while (i < n) {{\n    if (acc < 1024) {{\n      acc = acc + i * 2 + 7;\n    }}\n    acc = acc + (a - b) * i;\n    i = i + 1;\n  }}\n  return acc + a * b;\n}}\n"
            ));
        }
        let (c_gram, c_tree) = parse_c_subset_cfg(&c_src);
        let c_wit = LcrsWitness::build(&c_gram, c_src.as_bytes(), &c_tree);
        println!(
            "LCRS C-SUBSET (Coral 6652-node scale): bytes={} rules={} leaves={} total_nodes={}",
            c_src.len(),
            c_wit.num_rules,
            c_wit.num_leaves,
            c_wit.num_nodes
        );
        assert!(
            c_wit.num_nodes >= 6000,
            "expected >= 6000 C-subset LCRS nodes, got {}",
            c_wit.num_nodes
        );
        let c_exec = c_wit.execute().expect("execute lcrs c-subset");
        assert_eq!(c_exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(c_exec.statement.settled_root, c_wit.expected_settled_root);

        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let (_proof, m) =
                prove_and_verify_zk_uniform(lcrs_cfg_program(), &c_exec, profile, [0x66; 32])
                    .expect("prove/verify lcrs c-subset");
            println!(
                "  C-AST [{profile:?}] data={} bits ({:.1} Kbit), pcs_domain={} bits ({:.1} Kbit, 2^{}), proof={} B, prove={:.2} ms, verify={:.2} ms (Coral ref: 5429 ms)",
                m.committed_data_bits,
                m.committed_data_bits as f64 / 1024.0,
                m.committed_pcs_bits,
                m.committed_pcs_bits as f64 / 1024.0,
                m.committed_vars,
                m.proof_bytes,
                m.prove_ms,
                m.verify_ms
            );
        }
    }

    #[test]
    fn test_cold_arm_outliner_bit_savings_showcase() {
        let p_in = branch_inline_program();
        let p_out = branch_outlined_program();
        let init_acc = 0x1234_5678_9ABC_DEF0u64;

        let workloads: [(&str, usize, &[usize]); 4] = [
            ("N=256, 0 cold (0.0%)", 256, &[]),
            ("N=256, 2 cold (0.8%)", 256, &[37, 191]),
            ("N=1024, 0 cold (0.0%)", 1024, &[]),
            ("N=1024, 4 cold (0.4%)", 1024, &[17, 255, 613, 991]),
        ];

        println!(
            "OUTLINER REGION WIDTHS: inline loop words={} andRows={} | outlined loop words={} andRows={} | cold_mix words={} andRows={}",
            p_in.regions()[1].system.word_count,
            p_in.regions()[1].system.consts.len(),
            p_out.regions()[1].system.word_count,
            p_out.regions()[1].system.consts.len(),
            p_out.regions()[2].system.word_count,
            p_out.regions()[2].system.consts.len(),
        );

        for (label, n, cold) in workloads {
            let arena = build_branch_workload(n, cold);
            let expected_ret = branch_loop_ref(&arena, n, init_acc);

            let exec_in = p_in
                .execute(0, n as u64, init_acc, (n as u64 + 16) * 4, [0; 4], arena.clone())
                .expect("execute inline");
            let exec_out = p_out
                .execute(0, n as u64, init_acc, (n as u64 + 16) * 4, [0; 4], arena)
                .expect("execute outlined");

            assert_eq!(exec_in.statement.outcome, SemOutcome::Ok);
            assert_eq!(exec_out.statement.outcome, SemOutcome::Ok);
            assert_eq!(exec_in.statement.ret0, expected_ret);
            assert_eq!(exec_out.statement.ret0, expected_ret);
            assert_eq!(
                exec_out.activation_counts[2],
                cold.len(),
                "cold_mix activations must equal exact cold count"
            );

            for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
                let (_, m_in) =
                    prove_and_verify_zk_uniform(p_in, &exec_in, profile, [0x77; 32])
                        .expect("prove/verify inline");
                let (_, m_out) =
                    prove_and_verify_zk_uniform(p_out, &exec_out, profile, [0x77; 32])
                        .expect("prove/verify outlined");
                let ratio = m_in.committed_data_bits as f64 / m_out.committed_data_bits as f64;
                assert!(
                    m_out.committed_data_bits < m_in.committed_data_bits,
                    "outlined must commit strictly fewer data bits than inline on {label}"
                );
                println!(
                    "  {label:22} [{profile:?}] inline={:.1} Kbit data / {:.1} Kbit pcs ({:.2} ms / {:.2} ms, {} B) vs outlined={:.1} Kbit data / {:.1} Kbit pcs ({:.2} ms / {:.2} ms, {} B) => {:.2}x smaller data!",
                    m_in.committed_data_bits as f64 / 1024.0,
                    m_in.committed_pcs_bits as f64 / 1024.0,
                    m_in.prove_ms,
                    m_in.verify_ms,
                    m_in.proof_bytes,
                    m_out.committed_data_bits as f64 / 1024.0,
                    m_out.committed_pcs_bits as f64 / 1024.0,
                    m_out.prove_ms,
                    m_out.verify_ms,
                    m_out.proof_bytes,
                    ratio
                );
            }
        }
    }
}
