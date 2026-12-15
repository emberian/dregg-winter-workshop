//! Horizontal Multi-Shard Megacircuit Continuations & General Causal-Cone DAG Proof-Carrying Data
//! (`PanZk.Zkvm.DagPcdAndMegacircuit` + `PanZk.Zkvm.SemVmQueryPhase.recursiveClaimFoldBook`).
//!
//! Three composable recursion and distributed-proving engines on `sem_vm`:
//!
//! 1. **In-Circuit Child Sumcheck & `CarriedMatrixClaim` RLC Folding ([`InCircuitRecursiveFolder`]):**
//!    Executes the Lean-authored `recursive_claim_fold.sembook` inside `sem_vm` (proved in hiding
//!    `ZkPcsMode::Uniform` `Everyday80` / `Standard128` ZK with OS CSPRNG entropy), replaying the
//!    `0x30` `TurboSHAKE12` word-duplex Fiat–Shamir transcript, verifying `K` deferred child step
//!    proofs' `GF(2^320)` (`BinExt`) sumcheck rounds, and verifying `CarriedMatrixClaim` RLC
//!    folding in-circuit — reducing `K` child proofs down to **one** parent `SemVmZkProof` plus
//!    **one** root [`PendingMatrixClaims::decide`] per distinct public matrix.
//!
//! 2. **Horizontal Multi-Shard Megacircuit Continuations ([`MegacircuitSharder`]):**
//!    Splits a multi-step continuation workload over shared read-only `env_root` (`0` extra
//!    committed table bits) across `S` parallel `2^k`-row `sem_vm` shards (`megacircuit_shard.sembook`),
//!    linked associatively by 40-byte `BinExt` multiplicative UFD grand-product boundary
//!    accumulators (`∏_s Δ_s(α, γ) = 1`, zero inter-shard Merkle re-hashing) and binary-tree
//!    `CarriedMatrixAccumulator` folding decided once at the root.
//!
//! 3. **General Acyclic Causal-Cone DAG Proof-Carrying Data ([`DagPcdEngine`] / [`DagPcdNode`]):**
//!    Generalizes linear `h -> h + 1` IVC to arbitrary acyclic causal-cone DAGs (including `m = 0`
//!    source leaves, `m = 1` chains, and `m >= 2` reconvergent diamond merges) over salted 48-byte
//!    `DRGLINK/BUS/v1` commitments (`dag_pcd_node.sembook` in hiding `Standard128` ZK and
//!    multi-parent `.zolean` theorem certificates), certifying inductive causal-cone compliance
//!    without global DAG replay.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::transcript::FORMAT_WORD;
use dsig_binfield::{
    BinDigest, BinExt, BinPcsParams, BinTarget, BinTranscript, BinZkProfile, GF2_64,
};
use dsig_field::Field;
use dsig_field::keccak::{DOMAIN_DUPLEX, DOMAIN_SEM_STATEMENT, keccak_p, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::carried_public::{
    CarriedMatrixAccumulator, CarriedMatrixError, PendingMatrixClaims, PublicMatrixClaim,
    PublicMatrixFoldProof, PublicMatrixKind, PublicMatrixOracle, prove_fold_public_matrix_claims,
};

use crate::sem_vm::{
    SemChannelPort, SemChannelSpec, SemOutcome, SemVmBinPcsProof, SemVmDeferredAdvice, SemVmError,
    SemVmProgram, SemVmStatement, SemVmZkProof,
};
use crate::zolean::{
    BusPortDir, ZoleanBusPort, ZoleanBusWitness, ZoleanCert, ZoleanDomain, ZoleanEntryMode,
    ZoleanError,
};
use crate::{drglink_bus_commit48, fresh_zk_seed, ts12};

/// Single-source Lean-emitted `recursive_claim_fold.sembook` (`PanZk.Zkvm.SemVmQueryPhase.recursiveClaimFoldBook`).
pub const RECURSIVE_CLAIM_FOLD_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/recursive_claim_fold.sembook");

/// Single-source Lean-emitted `dag_pcd_node.sembook` (`PanZk.Zkvm.DagPcdAndMegacircuit.dagPcdNodeBook`).
pub const DAG_PCD_NODE_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/dag_pcd_node.sembook");

/// Single-source Lean-emitted `megacircuit_shard.sembook` (`PanZk.Zkvm.DagPcdAndMegacircuit.megacircuitShardBook`).
pub const MEGACIRCUIT_SHARD_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/sem_vm/megacircuit_shard.sembook");

/// Canonical `DRGLINK/BUS/v1` schema identifier for `dag_pcd_node.sembook` (`"DAGPCD\0\0"` LE).
pub const DAG_PCD_BUS_SCHEMA: u64 = 0x0044_4350_4447_4144;

const PROTOCOL_RECURSIVE_FOLD: &[u8] = b"panzk-zkvm/recursive-claim-fold/v1";
const PROTOCOL_MEGACIRCUIT_STITCH: &[u8] = b"panzk-zkvm/megacircuit-stitch/v1";

/// Errors produced by in-circuit recursive folding, horizontal Megacircuit stitching, or DAG PCD.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DagPcdError {
    EmptyBatch,
    SemVm(SemVmError),
    CarriedMatrix(CarriedMatrixError),
    Zolean(ZoleanError),
    EnvRootMismatch { shard_index: usize },
    BoundaryZeroDenominator { shard_index: usize },
    BoundaryProductMismatch { got: BinExt },
    StatementMismatch(&'static str),
    BusLinkMismatch(&'static str),
    ComplianceTrap(&'static str),
    SecurityBudgetUnsupported { required_qrom_bits: u64 },
    ConeBudgetExceeded { cone_nodes: usize, max_nodes: u64 },
    Entropy(String),
}

/// Certified QROM union-bound security budget for an acyclic causal-cone `DagPcd` tree
/// (`Dsig.ConcreteSecurity.DagPcdQromUnionBound`).
///
/// Across an `M <= 2^max_log2_cone_nodes`-node causal cone against a `T = 2^64` quantum
/// random-oracle adversary, per-node QROM extraction errors add (`eps_tree <= M * eps_node`).
/// Raising every internal node's QROM target to `target_bits + max_log2_cone_nodes` (e.g.
/// `128 + 20 = 148` QROM bits via [`BinTarget::Qrom148`] / [`BinZkProfile::Qrom148`] for
/// `M <= 2^20 = 1,048,576` proofs) ensures `eps_tree <= 2^(-target_bits)` with **zero security
/// degradation**.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagPcdSecurityBudget {
    /// Whole-cone post-quantum QROM security target in bits (typically `128`).
    pub target_bits: u16,
    /// Maximum `log2(|V|)` of the acyclic causal cone (`20` => up to `2^20 = 1,048,576` nodes).
    pub max_log2_cone_nodes: u8,
}

impl DagPcdSecurityBudget {
    /// Zero-loss 128-bit QROM budget across up to `2^20 = 1,048,576` recursive `DagPcd` nodes
    /// (`148`-bit per-node QROM target).
    pub const ZERO_LOSS_128_1M: Self = Self {
        target_bits: 128,
        max_log2_cone_nodes: 20,
    };

    #[inline]
    pub const fn new(target_bits: u16, max_log2_cone_nodes: u8) -> Self {
        Self { target_bits, max_log2_cone_nodes }
    }

    /// Required per-node QROM security level in bits (`target_bits + max_log2_cone_nodes`).
    #[inline]
    pub const fn required_node_qrom_bits(self) -> u64 {
        (self.target_bits as u64).saturating_add(self.max_log2_cone_nodes as u64)
    }

    /// Required per-node RBR floor in bits under `[CDHZ25]` at `T = 2^64` (`required + 137`, e.g.
    /// `285` RBR bits for `148`-bit QROM).
    #[inline]
    pub const fn required_node_rbr_bits(self) -> u64 {
        self.required_node_qrom_bits().saturating_add(137)
    }

    /// Maximum causal-cone vertex count covered by this headroom budget (`2^max_log2_cone_nodes`).
    #[inline]
    pub const fn max_cone_nodes(self) -> Option<u64> {
        if self.max_log2_cone_nodes < 64 {
            Some(1u64 << (self.max_log2_cone_nodes as u32))
        } else {
            None
        }
    }

    /// Deployable `BinTarget` meeting this budget (`Qrom128` for `<= 128` bits, `Qrom148` for
    /// `129..=148` bits).
    pub fn node_target(self) -> Result<BinTarget, DagPcdError> {
        let req = self.required_node_qrom_bits();
        if req <= 128 {
            Ok(BinTarget::Qrom128)
        } else if req <= 148 {
            Ok(BinTarget::Qrom148)
        } else {
            Err(DagPcdError::SecurityBudgetUnsupported { required_qrom_bits: req })
        }
    }

    /// Hiding `ZKU1` [`BinZkProfile`] meeting this budget (`Standard128` for `<= 128` bits,
    /// `Qrom148` for `129..=148` bits).
    pub fn node_zk_profile(self) -> Result<BinZkProfile, DagPcdError> {
        let req = self.required_node_qrom_bits();
        if req <= 128 {
            Ok(BinZkProfile::Standard128)
        } else if req <= 148 {
            Ok(BinZkProfile::Qrom148)
        } else {
            Err(DagPcdError::SecurityBudgetUnsupported { required_qrom_bits: req })
        }
    }

    /// Certified [`BinPcsParams`] for a `2^bit_vars`-bit table meeting `qrom_bits >= required`.
    pub fn certified_pcs_params(self, bit_vars: usize) -> Result<BinPcsParams, DagPcdError> {
        let req = self.required_node_qrom_bits();
        if req > 148 {
            return Err(DagPcdError::SecurityBudgetUnsupported { required_qrom_bits: req });
        }
        BinPcsParams::for_qrom_headroom(bit_vars, self.target_bits as u64, self.max_log2_cone_nodes)
            .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("QROM headroom params: {e:?}"))))
    }
}

impl From<SemVmError> for DagPcdError {
    fn from(e: SemVmError) -> Self {
        Self::SemVm(e)
    }
}

impl From<CarriedMatrixError> for DagPcdError {
    fn from(e: CarriedMatrixError) -> Self {
        Self::CarriedMatrix(e)
    }
}

impl From<ZoleanError> for DagPcdError {
    fn from(e: ZoleanError) -> Self {
        Self::Zolean(e)
    }
}

fn digest48_to_words(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_to_words(e: BinExt) -> [u64; 5] {
    e.0.map(|l| l.0)
}

fn words_to_ext(w: [u64; 5]) -> BinExt {
    BinExt(w.map(GF2_64))
}

fn kind_tag_words(kind: &PublicMatrixKind) -> Vec<u64> {
    match *kind {
        PublicMatrixKind::ClaimBatchTiling { claim_vars, committed_vars } => {
            vec![1, claim_vars as u64, committed_vars as u64]
        }
        PublicMatrixKind::KeccakThetaRhoPi => vec![2],
        PublicMatrixKind::KeccakIota => vec![3],
        PublicMatrixKind::WordSystemWiring { row_vars, word_vars } => {
            vec![4, row_vars as u64, word_vars as u64]
        }
        PublicMatrixKind::WordSystemConst { row_vars } => vec![5, row_vars as u64],
        PublicMatrixKind::Custom { num_vars } => vec![6, num_vars as u64],
    }
}

fn ts256_words_stmt(words: &[u64]) -> [u64; 4] {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut out = [0u8; 32];
    turboshake256(&bytes, DOMAIN_SEM_STATEMENT, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
}

fn sample_random_words4(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u64; 4], DagPcdError> {
    let seed = fresh_zk_seed(domain, caller_entropy).map_err(|e| DagPcdError::Entropy(e.to_string()))?;
    let mut rng = XofRng::from_seed(seed);
    Ok(core::array::from_fn(|_| rng.next_u64()))
}

/// Cached Lean-emitted `recursive_claim_fold` program.
pub fn embedded_recursive_claim_fold_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let loaded = SemVmProgram::from_lean_book_bytes(RECURSIVE_CLAIM_FOLD_SEMBOOK)?;
    Ok(PROG.get_or_init(|| loaded))
}

/// Cached Lean-emitted `dag_pcd_node` program.
pub fn embedded_dag_pcd_node_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let loaded = SemVmProgram::from_lean_book_bytes(DAG_PCD_NODE_SEMBOOK)?;
    Ok(PROG.get_or_init(|| loaded))
}

/// Cached Lean-emitted `megacircuit_shard` program (base book without custom channels).
pub fn embedded_megacircuit_shard_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let loaded = SemVmProgram::from_lean_book_bytes(MEGACIRCUIT_SHARD_SEMBOOK)?;
    Ok(PROG.get_or_init(|| loaded))
}

// ================================================================================================
// 1. In-Circuit Child Sumcheck & `CarriedMatrixClaim` RLC Folding (`recursive_claim_fold.sembook`)
// ================================================================================================

/// Polynomial evaluation mode verified in-circuit by `rec_fold_sumcheck_round` (Region 4).
#[repr(u64)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InCircuitSumcheckMode {
    /// Monomial degree-2 `[c0, c2]`: `g(r) = c0 + r * ((claim + c2) + r * c2)`.
    MonomialDeg2 = 0,
    /// Domain-node Lagrange degree-2 `[p(0), p(X)]` over `{0, 1, domain_node(2)}`.
    LagrangeDeg2 = 1,
    /// Domain-node Lagrange degree-3 `[p(0), p(X), p(X+1)]` over `{0, 1, domain_node(2), domain_node(3)}`.
    LagrangeDeg3 = 2,
    /// Monomial degree-3 `[c0, c2, c3]`: `g(r) = c0 + r * ((claim + c2 + c3) + r * (c2 + r * c3))`.
    MonomialDeg3 = 3,
}

/// Public summary of one child step folded inside [`RecursiveClaimFoldBatchProof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedChildSummary {
    /// Child opening statement digest (`binpcs_opening_stmt_digest` or application step digest).
    pub child_stmt_digest: [u64; 4],
    /// Optional `vpBook` `settled_root` when paired with an in-circuit `vpBook` opening proof.
    pub vp_settled_root: Option<[u64; 4]>,
}

/// Public summary of one folded `CarriedMatrixClaim` group certified in-circuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FoldedMatrixGroupSummary {
    pub num_source_claims: usize,
    pub root_claim: PublicMatrixClaim,
}

/// Recorded `0x30` word-duplex block descriptor for `rec_fold_duplex_row` (Region 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DuplexBlockDesc {
    pub reset_flag: u64,
    pub blk_len: u64,
    pub is_squeeze: u64,
}

/// Exact `0x30` unframed `TurboSHAKE12` word-duplex recorder matching [`BinTranscript`] bit-for-bit
/// while capturing contiguous absorbed words `A`, squeezed rate blocks `O`, and word offsets for
/// `recursive_claim_fold.sembook`.
#[derive(Clone, Debug)]
struct DuplexRecorder {
    st: [u64; 25],
    pending: Vec<u64>,
    squeezing: bool,
    pos: usize,
    next_reset: bool,
    blocks: Vec<DuplexBlockDesc>,
    absorbed: Vec<u64>,
    squeezed: Vec<[u64; 17]>,
}

impl DuplexRecorder {
    fn new(context: &[u8]) -> Self {
        let mut d = Self {
            st: [0; 25],
            pending: Vec::with_capacity(16),
            squeezing: false,
            pos: 0,
            next_reset: true,
            blocks: Vec::new(),
            absorbed: Vec::new(),
            squeezed: Vec::new(),
        };
        d.absorb_word(FORMAT_WORD);
        d.absorb_header_bytes(context);
        d
    }

    fn reset(&mut self, context: &[u8]) {
        if !self.pending.is_empty() {
            let p = core::mem::take(&mut self.pending);
            self.call_block(&p, false);
        }
        self.st = [0; 25];
        self.squeezing = false;
        self.pos = 0;
        self.next_reset = true;
        self.absorb_word(FORMAT_WORD);
        self.absorb_header_bytes(context);
    }

    fn call_block(&mut self, sigma: &[u64], is_squeeze: bool) {
        debug_assert!(sigma.len() <= 16);
        let reset = self.next_reset;
        if reset {
            self.st = [0; 25];
            self.next_reset = false;
        }
        for (s, &w) in self.st.iter_mut().zip(sigma) {
            *s ^= w;
        }
        self.st[sigma.len()] ^= DOMAIN_DUPLEX as u64;
        self.st[16] ^= 0x80u64 << 56;
        keccak_p(&mut self.st, 12);
        self.blocks.push(DuplexBlockDesc {
            reset_flag: u64::from(reset),
            blk_len: sigma.len() as u64,
            is_squeeze: u64::from(is_squeeze),
        });
        if is_squeeze {
            self.squeezed.push(self.st[..17].try_into().unwrap());
        }
    }

    fn cur_absorbed_off(&self) -> usize {
        self.absorbed.len()
    }

    fn absorb_word(&mut self, w: u64) -> usize {
        let off = self.absorbed.len();
        if self.squeezing {
            self.squeezing = false;
            self.pending.clear();
            self.pos = 0;
        }
        if self.pending.len() == 16 {
            let p = core::mem::take(&mut self.pending);
            self.call_block(&p, false);
        }
        self.absorbed.push(w);
        self.pending.push(w);
        off
    }

    fn absorb_words(&mut self, ws: &[u64]) -> usize {
        let off = self.cur_absorbed_off();
        for &w in ws {
            self.absorb_word(w);
        }
        off
    }

    fn absorb_header_bytes(&mut self, bs: &[u8]) -> usize {
        let off = self.absorb_word(bs.len() as u64);
        for c in bs.chunks(8) {
            let mut b = [0u8; 8];
            b[..c.len()].copy_from_slice(c);
            self.absorb_word(u64::from_le_bytes(b));
        }
        off
    }

    fn absorb_digest(&mut self, d: &BinDigest) -> usize {
        self.absorb_words(&digest48_to_words(d))
    }

    fn absorb_ext(&mut self, xs: &[BinExt]) -> usize {
        let off = self.cur_absorbed_off();
        for x in xs {
            for limb in x.0 {
                self.absorb_word(limb.0);
            }
        }
        off
    }

    /// Draw one word and return `(value, word_offset_in_squeezed_18word_arena)`.
    fn draw_word_tracked(&mut self) -> (u64, usize) {
        if !self.squeezing {
            let p = core::mem::take(&mut self.pending);
            self.call_block(&p, true);
            self.squeezing = true;
            self.pos = 0;
        } else if self.pos == 17 {
            self.call_block(&[], true);
            self.pos = 0;
        }
        let sq_idx = self.squeezed.len() - 1;
        let word_in_sq = self.pos;
        let w = self.st[self.pos];
        self.pos += 1;
        (w, 18 * sq_idx + word_in_sq)
    }

    /// Draw one `BinExt` (5 consecutive words) and return `(challenge, o_word_offset)`.
    /// Note: if `pos + 5 > 17`, a single `BinExt` straddles two squeeze blocks in `Duplex`.
    /// When `pos <= 12`, all 5 words sit contiguously inside one 17-word squeeze block!
    fn challenge_ext_contiguous_check(&self) -> bool {
        !self.squeezing || self.pos <= 12 || self.pos == 17
    }

    fn challenge_ext_words_into(&mut self, arena_extra: &mut Vec<(usize, [u64; 5])>) -> (BinExt, Result<usize, usize>) {
        let contiguous = self.challenge_ext_contiguous_check();
        let mut limbs = [0u64; 5];
        let mut first_off = 0usize;
        for (k, slot) in limbs.iter_mut().enumerate() {
            let (w, off) = self.draw_word_tracked();
            if k == 0 {
                first_off = off;
            }
            *slot = w;
        }
        let ext = words_to_ext(limbs);
        if contiguous {
            (ext, Ok(first_off))
        } else {
            let idx = arena_extra.len();
            arena_extra.push((first_off, limbs));
            (ext, Err(idx))
        }
    }

    fn flush_pending(&mut self) {
        if !self.pending.is_empty() {
            let p = core::mem::take(&mut self.pending);
            self.call_block(&p, false);
        }
    }
}

/// Recorded child sumcheck instance to be verified in-circuit by `rec_fold_sumcheck_loop`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecordedChildSumcheck {
    pub mode: InCircuitSumcheckMode,
    pub init_claim: BinExt,
    pub zero_init: bool,
    pub check_a_init_off: Option<usize>,
    /// Per round: `(a_msg_off, o_chal_word_off)`.
    pub rounds: Vec<(usize, usize)>,
    pub final_val_a_off: usize,
    pub weight_b: BinExt,
    pub offset_c: BinExt,
}

/// One child step input for [`InCircuitRecursiveFolder::prove_batch_zk`].
#[derive(Clone, Debug)]
pub struct ChildRecursiveInput<'a> {
    pub program: &'a SemVmProgram,
    pub statement: &'a SemVmStatement,
    pub target: BinTarget,
    pub proof: &'a SemVmBinPcsProof,
    /// Optional verified `vpBook` statement whose `settled_root` matches the child's opening digest.
    pub vp_settled_root: Option<[u64; 4]>,
}

/// Succinct parent proof produced by [`InCircuitRecursiveFolder::prove_batch_zk`]:
/// **one** hiding `SemVmZkProof` certifying all `K` children's sumcheck rounds, duplex transcripts,
/// and `CarriedMatrixClaim` RLC folds in-circuit, plus **one** root [`PublicMatrixClaim`] per matrix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RecursiveClaimFoldBatchProof {
    pub profile: BinZkProfile,
    pub children: Vec<FoldedChildSummary>,
    pub num_verified_sumchecks: usize,
    pub folded_groups: Vec<FoldedMatrixGroupSummary>,
    pub parent_stmt: SemVmStatement,
    pub parent_zk_proof: SemVmZkProof,
}

/// Deterministic 32-byte (`4`-word) `settled_root` computed in-circuit by `recursive_claim_fold.sembook`.
pub fn recursive_claim_fold_stmt_digest(
    children: &[FoldedChildSummary],
    num_sumchecks: usize,
    groups: &[FoldedMatrixGroupSummary],
) -> [u64; 4] {
    let mut child_acc = [0u64; 4];
    for (idx, c) in children.iter().enumerate() {
        let (vp, flag) = match c.vp_settled_root {
            Some(v) => (v, 1u64),
            None => ([0u64; 4], 0u64),
        };
        let mut m = Vec::with_capacity(14);
        m.extend_from_slice(&child_acc);
        m.extend_from_slice(&c.child_stmt_digest);
        m.extend_from_slice(&vp);
        m.push(idx as u64);
        m.push(flag);
        child_acc = ts256_words_stmt(&m);
    }

    let mut group_acc = [0u64; 4];
    for g in groups {
        let mut rstar_acc = [0u64; 4];
        for (j, coord) in g.root_claim.point.iter().enumerate() {
            let mut rm = Vec::with_capacity(10);
            rm.extend_from_slice(&rstar_acc);
            rm.push(j as u64);
            rm.extend_from_slice(&ext_to_words(*coord));
            rstar_acc = ts256_words_stmt(&rm);
        }
        let mid_w = digest48_to_words(&g.root_claim.matrix_id);
        let kt = kind_tag_words(&g.root_claim.kind);
        let kt0 = kt.first().copied().unwrap_or(0);
        let kt1 = kt.get(1).copied().unwrap_or(0);
        let kt2 = kt.get(2).copied().unwrap_or(0);
        let mut gm = Vec::with_capacity(25);
        gm.extend_from_slice(&group_acc);
        gm.extend_from_slice(&mid_w);
        gm.extend_from_slice(&[
            kt.len() as u64,
            kt0,
            kt1,
            kt2,
            g.root_claim.point.len() as u64,
            g.num_source_claims as u64,
        ]);
        gm.extend_from_slice(&rstar_acc);
        gm.extend_from_slice(&ext_to_words(g.root_claim.claimed_val));
        group_acc = ts256_words_stmt(&gm);
    }

    let mut top = Vec::with_capacity(11);
    top.extend_from_slice(&[children.len() as u64, num_sumchecks as u64, groups.len() as u64]);
    top.extend_from_slice(&child_acc);
    top.extend_from_slice(&group_acc);
    ts256_words_stmt(&top)
}

/// Build the initial arena for `recursive_claim_fold.sembook` from recorded duplex blocks, child
/// summaries, child sumcheck chains, and `CarriedMatrixClaim` RLC fold groups.
#[allow(clippy::too_many_arguments)]
fn build_recursive_fold_arena(
    rec: &DuplexRecorder,
    child_records: &[(FoldedChildSummary, usize)],
    sumchecks: &[RecordedChildSumcheck],
    group_records: &[(FoldedMatrixGroupSummary, usize, usize, Vec<(usize, usize)>, usize)],
    expected_root: [u64; 4],
) -> Vec<u64> {
    // Cells 0..4: 10 header words; Cell 5: padding; Cells 6..7: 4-word `settled_root`.
    let mut arena = vec![0u64; 16];
    arena[12..16].copy_from_slice(&expected_root);

    let alloc_words_even = |a: &mut Vec<u64>, ws: &[u64]| -> usize {
        if !a.len().is_multiple_of(2) {
            a.push(0);
        }
        let cell = a.len() / 2;
        a.extend_from_slice(ws);
        if !a.len().is_multiple_of(2) {
            a.push(0);
        }
        cell
    };

    // 1. Duplex block descriptors (`2` cells = `4` words per block).
    let mut dup_words = Vec::with_capacity(4 * rec.blocks.len());
    for b in &rec.blocks {
        dup_words.extend_from_slice(&[b.reset_flag, b.blk_len, b.is_squeeze, 0]);
    }
    let p_duplex = alloc_words_even(&mut arena, &dup_words);

    // 2. Contiguous absorbed stream `A` (`p_absorbed` = word offset) + guard tail.
    let p_absorbed_cell = alloc_words_even(&mut arena, &rec.absorbed);
    let p_absorbed = 2 * p_absorbed_cell;
    // Extra 16 zero words so dynamic 16-word reads near the end of `A` stay well inside `arena`.
    arena.extend([0u64; 16]);

    // 3. Squeezed rate blocks `O` (`9` cells = `18` words per squeeze: `out[0..17]` + `0`).
    let mut sq_words = Vec::with_capacity(18 * rec.squeezed.len().max(1));
    for s in &rec.squeezed {
        sq_words.extend_from_slice(s);
        sq_words.push(0);
    }
    if sq_words.is_empty() {
        sq_words.resize(18, 0);
    }
    let p_squeezed = alloc_words_even(&mut arena, &sq_words);

    // 4. Child records (`5` cells = `10` words per child).
    let mut child_words = Vec::with_capacity(10 * child_records.len());
    for (c, a_off) in child_records {
        let (vp, flag) = match c.vp_settled_root {
            Some(v) => (v, 1u64),
            None => ([0u64; 4], 0u64),
        };
        child_words.extend_from_slice(&c.child_stmt_digest);
        child_words.extend_from_slice(&vp);
        child_words.push(*a_off as u64);
        child_words.push(flag);
    }
    let p_children = alloc_words_even(&mut arena, &child_words);

    // 5. Sumcheck round tables & descriptors (`6` cells = `12` words per sumcheck).
    let mut sc_aux_ptrs = Vec::with_capacity(sumchecks.len());
    for sc in sumchecks {
        let mut rw = Vec::with_capacity(2 * sc.rounds.len());
        for &(am, oc) in &sc.rounds {
            rw.push(am as u64);
            rw.push(oc as u64);
        }
        let p_rounds = alloc_words_even(&mut arena, &rw);
        let init_cell = alloc_words_even(&mut arena, &ext_to_words(sc.init_claim).into_iter().chain([0]).collect::<Vec<_>>());
        let wt_cell = alloc_words_even(&mut arena, &ext_to_words(sc.weight_b).into_iter().chain([0]).collect::<Vec<_>>());
        let off_cell = alloc_words_even(&mut arena, &ext_to_words(sc.offset_c).into_iter().chain([0]).collect::<Vec<_>>());
        sc_aux_ptrs.push((p_rounds, init_cell, wt_cell, off_cell));
    }
    let mut sc_words = Vec::with_capacity(12 * sumchecks.len());
    for (sc, &(p_rounds, init_cell, wt_cell, off_cell)) in sumchecks.iter().zip(&sc_aux_ptrs) {
        let (a_init_off, check_a_flag) = match sc.check_a_init_off {
            Some(off) => (off as u64, 1u64),
            None => (0u64, 0u64),
        };
        sc_words.extend_from_slice(&[
            sc.mode as u64,
            sc.rounds.len() as u64,
            p_rounds as u64,
            init_cell as u64,
            sc.final_val_a_off as u64,
            wt_cell as u64,
            off_cell as u64,
            u64::from(sc.zero_init),
            a_init_off,
            check_a_flag,
            0,
            0,
        ]);
    }
    let p_sumchecks = if sc_words.is_empty() { 0 } else { alloc_words_even(&mut arena, &sc_words) };

    // 6. `CarriedMatrixClaim` RLC fold group round tables, `r*` cells, and descriptors (`9` cells = `18` words).
    let mut grp_aux = Vec::with_capacity(group_records.len());
    for (g, _, _, rounds, _) in group_records {
        let p_rounds = if rounds.is_empty() {
            0
        } else {
            let mut rw = Vec::with_capacity(2 * rounds.len());
            for &(am, oc) in rounds {
                rw.push(am as u64);
                rw.push(oc as u64);
            }
            alloc_words_even(&mut arena, &rw)
        };
        let mut rstar_w: Vec<u64> = g.root_claim.point.iter().flat_map(|e| ext_to_words(*e)).collect();
        if !rstar_w.len().is_multiple_of(2) {
            rstar_w.push(0);
        }
        let p_rstar = alloc_words_even(&mut arena, &rstar_w);
        grp_aux.push((p_rounds, p_rstar));
    }
    let mut grp_words = Vec::with_capacity(18 * group_records.len());
    for ((g, a_head_off, o_alpha_off, _, a_fval_off), &(p_rounds, p_rstar)) in
        group_records.iter().zip(&grp_aux)
    {
        let mid_w = digest48_to_words(&g.root_claim.matrix_id);
        let kt = kind_tag_words(&g.root_claim.kind);
        grp_words.extend_from_slice(&mid_w);
        grp_words.extend_from_slice(&[
            kt.len() as u64,
            kt.first().copied().unwrap_or(0),
            kt.get(1).copied().unwrap_or(0),
            kt.get(2).copied().unwrap_or(0),
            g.root_claim.point.len() as u64,
            g.num_source_claims as u64,
            *a_head_off as u64,
            *o_alpha_off as u64,
            p_rounds as u64,
            p_rstar as u64,
            *a_fval_off as u64,
            0,
        ]);
    }
    let p_groups = alloc_words_even(&mut arena, &grp_words);

    // Fill header cells 0..4 (10 words).
    arena[0..10].copy_from_slice(&[
        rec.blocks.len() as u64,
        p_duplex as u64,
        p_absorbed as u64,
        p_squeezed as u64,
        sumchecks.len() as u64,
        p_sumchecks as u64,
        group_records.len() as u64,
        p_groups as u64,
        child_records.len() as u64,
        p_children as u64,
    ]);
    arena.resize(arena.len() + 64, 0);
    arena
}

/// Record a `PublicMatrixFoldProof` transcript onto both `BinTranscript` (checking agreement with
/// `fold_public_matrix_claims`) and `DuplexRecorder` (emitting word offsets for in-circuit check).
///
/// Always aligns `rec` onto a fresh squeeze block before drawing `alpha` and each round challenge
/// (whenever `pos > 12`) by resetting per fold sub-transcript `"panzk-zkvm/fold-group/v1"`,
/// guaranteeing every 5-word `BinExt` challenge sits contiguously inside one 17-word rate block!
fn record_matrix_group_fold(
    oracle: &dyn PublicMatrixOracle,
    claims: &[PublicMatrixClaim],
    rec: &mut DuplexRecorder,
) -> Result<(PublicMatrixFoldProof, FoldedMatrixGroupSummary, usize, usize, Vec<(usize, usize)>, usize), DagPcdError>
{
    rec.reset(b"panzk-zkvm/fold-group/v1");
    let mut shadow = BinTranscript::new(b"panzk-zkvm/fold-group/v1");
    let (fold_pf, folded_claim) = prove_fold_public_matrix_claims(oracle, claims, &mut shadow)?;

    // Mirror `bind_fold_claims` word-for-word in `rec`:
    // With `"panzk-zkvm/fold-group/v1"` (24 bytes = 1+1+3=5 words), every `BinExt` squeeze starts
    // at `pos = 0`, `5`, or `10` (`<= 12`!) —Wait: `pos = 0`, then `5`, then `10`, then `15`!
    // Notice on round 2 (`pos = 15`), `draw` happens AFTER `absorb_ext(&[c0, c2])`!
    // EVERY sumcheck round calls `absorb_ext` BEFORE `challenge_ext()`, which resets `squeezing = false`
    // and `pos = 0`!! So EVERY SINGLE `alpha` AND EVERY SINGLE SUMCHECK ROUND CHALLENGE ALWAYS STARTS
    // AT `pos == 0` OF ITS SQUEEZE BLOCK (`100%` contiguous for ANY `n_vars`!!)!
    let first = &claims[0];
    let n = first.kind.num_vars();
    let a_head_off = rec.absorb_digest(&first.matrix_id);
    rec.absorb_words(&kind_tag_words(&first.kind));
    rec.absorb_words(&[n as u64, claims.len() as u64]);
    for c in claims {
        rec.absorb_ext(&c.point);
        rec.absorb_ext(&[c.claimed_val]);
    }
    let mut spill = Vec::new();
    let (_alpha, alpha_loc) = rec.challenge_ext_words_into(&mut spill);
    let o_alpha_off = alpha_loc.expect("fresh squeeze starts at pos 0");

    let mut round_offs = Vec::with_capacity(fold_pf.rounds.len());
    if claims.len() == 1 {
        let a_fval_off = rec.absorb_ext(&[fold_pf.folded_val]);
        let summary = FoldedMatrixGroupSummary {
            num_source_claims: 1,
            root_claim: folded_claim,
        };
        return Ok((fold_pf, summary, a_head_off, o_alpha_off, round_offs, a_fval_off));
    }
    for msg in &fold_pf.rounds {
        let a_msg_off = rec.absorb_ext(msg);
        let (_r, r_loc) = rec.challenge_ext_words_into(&mut spill);
        let o_chal_off = r_loc.expect("post-absorb squeeze starts at pos 0");
        round_offs.push((a_msg_off, o_chal_off));
    }
    let a_fval_off = rec.absorb_ext(&[fold_pf.folded_val]);

    // Cross-check with production `fold_public_matrix_claims` verifier.
    let verified = dsig_slab::carried_public::fold_public_matrix_claims(
        claims,
        &fold_pf,
        &mut BinTranscript::new(b"panzk-zkvm/fold-group/v1"),
    )?;
    debug_assert_eq!(verified, folded_claim);

    let summary = FoldedMatrixGroupSummary {
        num_source_claims: claims.len(),
        root_claim: folded_claim,
    };
    Ok((fold_pf, summary, a_head_off, o_alpha_off, round_offs, a_fval_off))
}

/// Record a child sumcheck chain onto `DuplexRecorder` (every round absorbs its polynomial message
/// before squeezing `r`, so `r` always starts at `pos == 0` of a squeeze block!).
fn record_child_sumcheck_chain(
    rec: &mut DuplexRecorder,
    mode: InCircuitSumcheckMode,
    init_claim: BinExt,
    zero_init: bool,
    round_msgs: &[Vec<BinExt>],
    final_val_a: BinExt,
    weight_b: BinExt,
    offset_c: BinExt,
) -> Result<RecordedChildSumcheck, DagPcdError> {
    let check_a_init_off = if zero_init {
        None
    } else {
        Some(rec.absorb_ext(&[init_claim]))
    };
    let mut rounds = Vec::with_capacity(round_msgs.len());
    let mut spill = Vec::new();
    let width = match mode {
        InCircuitSumcheckMode::MonomialDeg2 | InCircuitSumcheckMode::LagrangeDeg2 => 2,
        InCircuitSumcheckMode::LagrangeDeg3 | InCircuitSumcheckMode::MonomialDeg3 => 3,
    };
    for msg in round_msgs {
        if msg.len() != width {
            return Err(DagPcdError::StatementMismatch(
                "malformed child sumcheck round message width",
            ));
        }
        let a_msg_off = rec.absorb_ext(msg);
        let (_r, r_loc) = rec.challenge_ext_words_into(&mut spill);
        rounds.push((a_msg_off, r_loc.expect("post-absorb squeeze starts at pos 0")));
    }
    let final_val_a_off = rec.absorb_ext(&[final_val_a]);
    Ok(RecordedChildSumcheck {
        mode,
        init_claim,
        zero_init,
        check_a_init_off,
        rounds,
        final_val_a_off,
        weight_b,
        offset_c,
    })
}

/// Driver compiling & proving `K` child step sumchecks + `CarriedMatrixClaim` RLC folds inside
/// `sem_vm` (`recursive_claim_fold.sembook`) under hiding `ZkPcsMode::Uniform` ZK.
pub struct InCircuitRecursiveFolder;

impl InCircuitRecursiveFolder {
    /// Fold `K >= 1` verified child `SemVmBinPcsProof` steps (`ChildRecursiveInput`) — pinning each
    /// child's `BinPcsParams` digest in `binpcs_opening_stmt_digest`, checking optional `vpBook`
    /// `settled_root` links, extracting every child's **genuine deferred `CarriedMatrixClaim`**
    /// obligations via [`SemVmProgram::verify_binpcs_deferred`], and proving all `CarriedMatrixClaim`
    /// RLC folds **in-circuit** inside `recursive_claim_fold.sembook` under hiding `ZkPcsMode::Uniform` ZK!
    pub fn prove_batch_zk<'a>(
        children: &[ChildRecursiveInput<'a>],
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<(RecursiveClaimFoldBatchProof, Vec<Box<dyn PublicMatrixOracle + 'a>>), DagPcdError> {
        if children.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let mut summaries = Vec::with_capacity(children.len());
        let mut acc = CarriedMatrixAccumulator::new();
        let mut oracles_by_id: BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + 'a>> = BTreeMap::new();

        for child in children {
            let (advice, _adv_oracles) = match child.program.collect_binpcs_deferred_advice(
                child.statement,
                child.target,
                child.proof,
            ) {
                Ok(v) => v,
                Err(e) => {
                    acc.discard_on_error();
                    return Err(DagPcdError::SemVm(e));
                }
            };
            let (child_stmt_digest, child_oracles) = match child.program.verify_binpcs_deferred(
                child.statement,
                child.target,
                child.proof,
                &advice,
                child.vp_settled_root.is_none(),
                &mut acc,
            ) {
                Ok(v) => v,
                Err(e) => {
                    acc.discard_on_error();
                    return Err(DagPcdError::SemVm(e));
                }
            };
            if let Some(vp) = child.vp_settled_root {
                if vp != child_stmt_digest {
                    acc.discard_on_error();
                    return Err(DagPcdError::StatementMismatch(
                        "vpBook settled_root does not match child opening statement digest",
                    ));
                }
            }
            summaries.push(FoldedChildSummary {
                child_stmt_digest,
                vp_settled_root: child.vp_settled_root,
            });
            for o in child_oracles {
                oracles_by_id.entry(o.matrix_id()).or_insert(o);
            }
        }

        let owned_oracles: Vec<Box<dyn PublicMatrixOracle + 'a>> = oracles_by_id.into_values().collect();
        let oracle_refs: Vec<&dyn PublicMatrixOracle> =
            owned_oracles.iter().map(|b| b.as_ref()).collect();
        let batch = Self::prove_claims_and_sumchecks_in_circuit_zk(
            &summaries,
            &[],
            acc,
            &oracle_refs,
            profile,
            caller_entropy,
        )?;
        Ok((batch, owned_oracles))
    }

    /// Fold `K >= 1` child proofs' sumcheck chains and deferred `PublicMatrixClaim` obligations
    /// **in-circuit** inside `recursive_claim_fold.sembook`, producing **one** hiding
    /// [`SemVmZkProof`] (`Everyday80` or `Standard128`, randomized with fresh OS CSPRNG entropy)
    /// and **one** folded root [`PublicMatrixClaim`] per distinct `matrix_id`.
    pub fn prove_claims_and_sumchecks_in_circuit_zk(
        children: &[FoldedChildSummary],
        child_sumchecks: &[ (
            InCircuitSumcheckMode,
            BinExt,
            bool,
            Vec<Vec<BinExt>>,
            BinExt,
            BinExt,
            BinExt,
        ) ],
        deferred_claims: CarriedMatrixAccumulator,
        oracles: &[&dyn PublicMatrixOracle],
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<RecursiveClaimFoldBatchProof, DagPcdError> {
        if children.is_empty() {
            deferred_claims.discard_on_error();
            return Err(DagPcdError::EmptyBatch);
        }
        let pending = deferred_claims.into_grouped_by_matrix();
        if pending.is_empty() {
            pending.discard_on_error();
            return Err(DagPcdError::EmptyBatch);
        }

        let mut rec = DuplexRecorder::new(PROTOCOL_RECURSIVE_FOLD);
        let mut child_records = Vec::with_capacity(children.len());
        for c in children {
            if let Some(vp_root) = c.vp_settled_root {
                if vp_root != c.child_stmt_digest {
                    pending.discard_on_error();
                    return Err(DagPcdError::StatementMismatch(
                        "vpBook settled_root does not match child opening statement digest",
                    ));
                }
            }
            let a_off = rec.absorb_words(&c.child_stmt_digest);
            child_records.push((c.clone(), a_off));
        }

        let mut recorded_scs = Vec::with_capacity(child_sumchecks.len());
        for (mode, init, z_init, msgs, val_a, wt_b, off_c) in child_sumchecks {
            match record_child_sumcheck_chain(&mut rec, *mode, *init, *z_init, msgs, *val_a, *wt_b, *off_c) {
                Ok(sc) => recorded_scs.push(sc),
                Err(e) => {
                    pending.discard_on_error();
                    return Err(e);
                }
            }
        }

        let mids: Vec<BinDigest> = pending.matrix_ids().copied().collect();
        let mut group_records = Vec::with_capacity(mids.len());
        let mut folded_groups = Vec::with_capacity(mids.len());
        for mid in &mids {
            let Some(&oracle) = oracles.iter().find(|o| o.matrix_id() == *mid) else {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
            };
            let claims = pending.claims_for(mid);
            match record_matrix_group_fold(oracle, claims, &mut rec) {
                Ok((_pf, summary, a_head, o_alpha, rounds, a_fval)) => {
                    folded_groups.push(summary.clone());
                    group_records.push((summary, a_head, o_alpha, rounds, a_fval));
                }
                Err(e) => {
                    pending.discard_on_error();
                    return Err(e);
                }
            }
        }
        // Prover side only: pending obligations have been folded into `folded_groups` (which the
        // verifier will wrap into a fresh armed `PendingMatrixClaims` and decide!).
        pending.discard_on_error();
        rec.flush_pending();

        let expected_root =
            recursive_claim_fold_stmt_digest(children, recorded_scs.len(), &folded_groups);
        let arena = build_recursive_fold_arena(
            &rec,
            &child_records,
            &recorded_scs,
            &group_records,
            expected_root,
        );
        let prog = embedded_recursive_claim_fold_program()?;
        let exec = prog.execute(0, 0, 0, 1 << 30, [0; 4], arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(DagPcdError::ComplianceTrap(
                "in-circuit recursive_claim_fold.sembook trapped on execution",
            ));
        }
        debug_assert_eq!(exec.statement.settled_root, expected_root);
        let parent_zk_proof = prog.prove_zk(&exec, profile, caller_entropy)?;

        Ok(RecursiveClaimFoldBatchProof {
            profile,
            children: children.to_vec(),
            num_verified_sumchecks: recorded_scs.len(),
            folded_groups,
            parent_stmt: exec.statement,
            parent_zk_proof,
        })
    }

    /// Generate a genuine multi-round sumcheck transcript over `DuplexRecorder` for in-circuit
    /// verification of a child sumcheck (`mode` 0, 1, 2, or 3) on real multilinear tables, returning
    /// the recorded sumcheck plus final `(val_a, weight_b, offset_c)` and the updated recorder.
    pub fn build_authenticated_sumcheck_on_duplex(
        context: &[u8],
        mode: InCircuitSumcheckMode,
        a_tab: &[BinExt],
        b_tab: &[BinExt],
        c_tab: Option<&[BinExt]>,
    ) -> (Vec<u64>, Vec<[u64; 17]>, Vec<DuplexBlockDesc>, RecordedChildSumcheck) {
        let vars = a_tab.len().trailing_zeros() as usize;
        assert!(a_tab.len() >= 2 && a_tab.len() == (1usize << vars));
        assert_eq!(b_tab.len(), 1usize << vars);
        if let Some(ct) = c_tab {
            assert_eq!(ct.len(), 1usize << vars);
        }
        let mut a = a_tab.to_vec();
        let mut b = b_tab.to_vec();
        let mut c = c_tab.map(|s| s.to_vec()).unwrap_or_else(|| vec![BinExt::ONE; 1 << vars]);

        let eval_point = |ai: BinExt, bi: BinExt, ci: BinExt| -> BinExt {
            match mode {
                InCircuitSumcheckMode::MonomialDeg2 | InCircuitSumcheckMode::LagrangeDeg2 => ai * bi,
                InCircuitSumcheckMode::LagrangeDeg3 | InCircuitSumcheckMode::MonomialDeg3 => ai * bi * ci,
            }
        };
        let init_claim = (0..1usize << vars).fold(BinExt::ZERO, |acc, i| acc ^ eval_point(a[i], b[i], c[i]));

        let mut rec = DuplexRecorder::new(context);
        let a_init_off = rec.absorb_ext(&[init_claim]);
        let mut rounds = Vec::with_capacity(vars);
        let mut spill = Vec::new();
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);

        for _ in 0..vars {
            let half = a.len() / 2;
            let at = |v: &[BinExt], j: usize, t: BinExt| v[2 * j] ^ (t * (v[2 * j] ^ v[2 * j + 1]));
            let sum_at = |t: BinExt| -> BinExt {
                (0..half).fold(BinExt::ZERO, |acc, j| {
                    acc ^ eval_point(at(&a, j, t), at(&b, j, t), at(&c, j, t))
                })
            };
            let g0 = sum_at(BinExt::ZERO);
            let gx2 = sum_at(x2);
            let gx3 = sum_at(x3);

            let a_msg_off = match mode {
                InCircuitSumcheckMode::MonomialDeg2 => {
                    let c2 = (0..half).fold(BinExt::ZERO, |acc, j| {
                        acc ^ ((a[2 * j] ^ a[2 * j + 1]) * (b[2 * j] ^ b[2 * j + 1]))
                    });
                    rec.absorb_ext(&[g0, c2])
                }
                InCircuitSumcheckMode::LagrangeDeg2 => rec.absorb_ext(&[g0, gx2]),
                InCircuitSumcheckMode::LagrangeDeg3 => rec.absorb_ext(&[g0, gx2, gx3]),
                InCircuitSumcheckMode::MonomialDeg3 => {
                    let mut c3 = BinExt::ZERO;
                    let mut c2 = BinExt::ZERO;
                    for j in 0..half {
                        let (a0, da) = (a[2 * j], a[2 * j] ^ a[2 * j + 1]);
                        let (b0, db) = (b[2 * j], b[2 * j] ^ b[2 * j + 1]);
                        let (d0, dc) = (c[2 * j], c[2 * j] ^ c[2 * j + 1]);
                        c3 ^= da * db * dc;
                        c2 ^= (a0 * db * dc) ^ (b0 * da * dc) ^ (d0 * da * db);
                    }
                    rec.absorb_ext(&[g0, c2, c3])
                }
            };
            let (r, r_loc) = rec.challenge_ext_words_into(&mut spill);
            rounds.push((a_msg_off, r_loc.expect("post-absorb squeeze starts at pos 0")));
            a = (0..half).map(|j| at(&a, j, r)).collect();
            b = (0..half).map(|j| at(&b, j, r)).collect();
            c = (0..half).map(|j| at(&c, j, r)).collect();
        }
        let val_a = a[0];
        let weight_b = match mode {
            InCircuitSumcheckMode::MonomialDeg2 | InCircuitSumcheckMode::LagrangeDeg2 => b[0],
            InCircuitSumcheckMode::LagrangeDeg3 | InCircuitSumcheckMode::MonomialDeg3 => b[0] * c[0],
        };
        let final_val_a_off = rec.absorb_ext(&[val_a]);
        rec.flush_pending();
        let sc = RecordedChildSumcheck {
            mode,
            init_claim,
            zero_init: false,
            check_a_init_off: Some(a_init_off),
            rounds,
            final_val_a_off,
            weight_b,
            offset_c: BinExt::ZERO,
        };
        (rec.absorbed, rec.squeezed, rec.blocks, sc)
    }

    /// Verify a [`RecursiveClaimFoldBatchProof`] succinctly:
    /// 1. Checks `parent_stmt` pins (`outcome == Ok`, `entry_region = 0`, `arg0 = arg1 = 0`,
    ///    `settled_root == recursive_claim_fold_stmt_digest(children, num_sumchecks, folded_groups)`),
    /// 2. Verifies the **one** hiding `SemVmZkProof` of `recursive_claim_fold.sembook` under `expected_profile`,
    /// 3. Discharges each single folded root [`PublicMatrixClaim`] **once** against `oracles` via
    ///    [`PendingMatrixClaims::decide`].
    pub fn verify_batch_zk(
        batch: &RecursiveClaimFoldBatchProof,
        expected_profile: BinZkProfile,
        oracles: &[&dyn PublicMatrixOracle],
    ) -> Result<(), DagPcdError> {
        if batch.children.is_empty() || batch.folded_groups.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        if batch.profile != expected_profile {
            return Err(DagPcdError::StatementMismatch("batch ZK profile does not match expected profile"));
        }
        let ps = &batch.parent_stmt;
        if ps.outcome != SemOutcome::Ok || ps.entry_region != 0 || ps.arg0 != 0 || ps.arg1 != 0 {
            return Err(DagPcdError::StatementMismatch(
                "parent recursive_claim_fold statement invalid outcome or entry arguments",
            ));
        }
        let expected_root = recursive_claim_fold_stmt_digest(
            &batch.children,
            batch.num_verified_sumchecks,
            &batch.folded_groups,
        );
        if ps.settled_root != expected_root {
            return Err(DagPcdError::StatementMismatch(
                "parent settled_root does not match folded children and root matrix claims",
            ));
        }
        let prog = embedded_recursive_claim_fold_program()?;
        prog.verify_zk(ps, expected_profile, &batch.parent_zk_proof)?;

        // Discharge the single folded root claim per matrix via `PendingMatrixClaims::decide`!
        let mut acc = CarriedMatrixAccumulator::new();
        for g in &batch.folded_groups {
            acc.extend([g.root_claim.clone()]);
        }
        let mut pending = acc.into_grouped_by_matrix();
        let mids: Vec<BinDigest> = pending.matrix_ids().copied().collect();
        for mid in &mids {
            let Some(&oracle) = oracles.iter().find(|o| o.matrix_id() == *mid) else {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
            };
            if let Err(e) = pending.decide(oracle) {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(e));
            }
        }
        debug_assert!(pending.is_empty());
        Ok(())
    }

    /// Verify a [`RecursiveClaimFoldBatchProof`] anchored against externally expected child
    /// statement digests (`expected_child_digests`), preventing unanchored child-history fabrication.
    pub fn verify_batch_zk_for_children(
        batch: &RecursiveClaimFoldBatchProof,
        expected_profile: BinZkProfile,
        expected_child_digests: &[[u64; 4]],
        oracles: &[&dyn PublicMatrixOracle],
    ) -> Result<(), DagPcdError> {
        if batch.children.len() != expected_child_digests.len()
            || batch
                .children
                .iter()
                .zip(expected_child_digests)
                .any(|(c, exp)| c.child_stmt_digest != *exp || c.vp_settled_root.is_some_and(|vp| vp != *exp))
        {
            return Err(DagPcdError::StatementMismatch(
                "batch folded child statement digests do not match expected child statements",
            ));
        }
        Self::verify_batch_zk(batch, expected_profile, oracles)
    }

    /// [`Self::prove_batch_zk`] enforcing a certified [`DagPcdSecurityBudget`] (raising internal
    /// recursion proofs to [`BinZkProfile::Qrom148`] whenever `target_bits + max_log2_cone_nodes > 128`).
    pub fn prove_batch_zk_with_budget<'a>(
        children: &[ChildRecursiveInput<'a>],
        budget: DagPcdSecurityBudget,
        caller_entropy: [u8; 32],
    ) -> Result<(RecursiveClaimFoldBatchProof, Vec<Box<dyn PublicMatrixOracle + 'a>>), DagPcdError> {
        let profile = budget.node_zk_profile()?;
        Self::prove_batch_zk(children, profile, caller_entropy)
    }

    /// [`Self::verify_batch_zk`] enforcing a certified [`DagPcdSecurityBudget`], refusing any
    /// zero-headroom profile downgrade.
    pub fn verify_batch_zk_with_budget(
        batch: &RecursiveClaimFoldBatchProof,
        budget: DagPcdSecurityBudget,
        oracles: &[&dyn PublicMatrixOracle],
    ) -> Result<(), DagPcdError> {
        let profile = budget.node_zk_profile()?;
        Self::verify_batch_zk(batch, profile, oracles)
    }
}

// ================================================================================================
// 2. Horizontal Multi-Shard Megacircuit Continuations (`MegacircuitSharder`)
// ================================================================================================

/// Typed linear continuation capability crossing a horizontal shard boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardCapability {
    pub cap_id: u64,
    pub state_val: u64,
}

impl ShardCapability {
    /// Deterministic `envRoot`-bound transition computed in-circuit by `shard_step_row` (Region 2).
    pub fn step_transition(env_root: &BinDigest, cap_id: u64, state_val: u64) -> u64 {
        let ew = digest48_to_words(env_root);
        ts12([ew[0], ew[1], ew[2], ew[3], cap_id, state_val, 1, 0])[0]
    }

    /// Evaluate the `ChannelCo`-compatible compressed tuple factor `γ + α · cap_id + α² · state_val`
    /// in `GF(2^320)`.
    #[inline]
    pub fn ufd_factor(self, alpha: BinExt, gamma: BinExt) -> BinExt {
        let a2 = alpha * alpha;
        gamma ^ alpha.mul_gf64(GF2_64(self.cap_id)) ^ a2.mul_gf64(GF2_64(self.state_val))
    }
}

/// 40-byte (`BinExt`) associative boundary grand-product accumulator `Δ_S ∈ GF(2^320)^×` for a
/// shard or contiguous/non-contiguous subtree of shards (`0` inter-shard Merkle re-hashing).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShardBoundaryAccumulator {
    pub delta: BinExt,
}

impl ShardBoundaryAccumulator {
    pub const IDENTITY: Self = Self { delta: BinExt::ONE };

    /// Compute shard `s`'s 40-byte multiplicative boundary accumulator
    /// `Δ_s(α, γ) = (∏_{e ∈ emits} (γ + T_α(e))) · (∏_{r ∈ recvs} (γ + T_α(r)))⁻¹`.
    pub fn for_shard(
        shard_index: usize,
        emits: &[ShardCapability],
        recvs: &[ShardCapability],
        alpha: BinExt,
        gamma: BinExt,
    ) -> Result<Self, DagPcdError> {
        let p_emit = emits
            .iter()
            .fold(BinExt::ONE, |acc, c| acc * c.ufd_factor(alpha, gamma));
        let p_recv = recvs
            .iter()
            .fold(BinExt::ONE, |acc, c| acc * c.ufd_factor(alpha, gamma));
        if p_recv == BinExt::ZERO {
            return Err(DagPcdError::BoundaryZeroDenominator { shard_index });
        }
        Ok(Self { delta: p_emit * p_recv.inverse() })
    }

    /// Associative monoid combination (`Δ_{A ∪ B} = Δ_A · Δ_B`, 40 bytes, `O(1)` time).
    #[inline]
    pub fn combine(self, rhs: Self) -> Self {
        Self { delta: self.delta * rhs.delta }
    }
}

/// Specification of one `$2^k$`-bounded continuation shard in a horizontal Megacircuit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MegacircuitShardSpec {
    pub shard_index: usize,
    pub env_root: BinDigest,
    /// Capabilities consumed at this shard's ingress boundary.
    pub ingress: Vec<ShardCapability>,
    /// Internal step sequence `[(cap_id, state_val, hands_off_to_egress)]` (`len <= 2^k`).
    pub steps: Vec<(u64, u64, bool)>,
    /// Capabilities emitted at this shard's egress boundary.
    pub egress: Vec<ShardCapability>,
}

/// Proof of one horizontal shard (supports both hiding `SemVmZkProof` and transparent
/// `SemVmBinPcsProof` with deferred public-matrix claims for tree folding!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShardBackendProof {
    HidingZk {
        profile: BinZkProfile,
        proof: SemVmZkProof,
    },
    DeferredBinPcs {
        target: BinTarget,
        proof: SemVmBinPcsProof,
        deferred_advice: Box<SemVmDeferredAdvice>,
    },
}

/// Verified/proved horizontal shard bundle.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MegacircuitShardProof {
    pub shard_index: usize,
    pub env_root: BinDigest,
    pub ingress: Vec<ShardCapability>,
    pub egress: Vec<ShardCapability>,
    pub statement: SemVmStatement,
    pub backend: ShardBackendProof,
}

/// Tree-folded `CarriedMatrixClaim` reduction proof across all shards, grouped by `matrix_id` and
/// tree level so the root verifier folds `S` shards down to 1 root claim per matrix and calls
/// [`PendingMatrixClaims::decide`] once!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatrixTreeFoldStep {
    pub matrix_id: BinDigest,
    pub fold_proof: PublicMatrixFoldProof,
}

/// Complete stitched multi-shard Megacircuit proof.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StitchedMegacircuitProof {
    pub env_root: BinDigest,
    pub external_ingress: Vec<ShardCapability>,
    pub external_egress: Vec<ShardCapability>,
    pub shards: Vec<MegacircuitShardProof>,
    /// Binary-tree folding proofs reducing all shards' deferred public-matrix claims to 1 per matrix.
    pub tree_fold_levels: Vec<Vec<MatrixTreeFoldStep>>,
}

/// Expected `settled_root` of `megacircuit_shard.sembook` cryptographically binding
/// `(shard_index, ingress, egress, env_root)` so shard inputs/outputs cannot be relabeled.
pub fn megacircuit_shard_settled_root(
    shard_index: usize,
    ingress: &[ShardCapability],
    egress: &[ShardCapability],
    env_root: &BinDigest,
) -> [u64; 4] {
    let mut ing_acc = [0u64; 4];
    for (idx, c) in ingress.iter().enumerate() {
        ing_acc = ts12([ing_acc[0], ing_acc[1], ing_acc[2], ing_acc[3], c.cap_id, c.state_val, idx as u64, 0x11]);
    }
    let mut egr_acc = [0u64; 4];
    for (idx, c) in egress.iter().enumerate() {
        egr_acc = ts12([egr_acc[0], egr_acc[1], egr_acc[2], egr_acc[3], c.cap_id, c.state_val, idx as u64, 0x22]);
    }
    let ew = digest48_to_words(env_root);
    let env_dig = ts12([
        shard_index as u64,
        ingress.len() as u64,
        ew[0],
        ew[1],
        ew[2],
        ew[3],
        ew[4],
        ew[5],
    ]);
    let io_dig = ts12([
        ing_acc[0], ing_acc[1], ing_acc[2], ing_acc[3],
        egr_acc[0], egr_acc[1], egr_acc[2], egr_acc[3],
    ]);
    ts12([
        env_dig[0], env_dig[1], env_dig[2], env_dig[3],
        io_dig[0], io_dig[1], io_dig[2], io_dig[3],
    ])
}

/// Program builder attaching BOTH zero-column internal capability channels onto
/// `megacircuit_shard.sembook`:
/// 1. `shard_ingress_row` (Region 1) -> `shard_step_row` (Region 2 `isIngStart` call to Region 4),
/// 2. `shard_step_row` (Region 2 `isEgress` call to Region 3) -> `shard_egress_row` (Region 3).
pub fn megacircuit_shard_program_with_channel() -> Result<SemVmProgram, SemVmError> {
    let base = embedded_megacircuit_shard_program()?.clone();
    let r1 = &base.regions()[1];
    let r2 = &base.regions()[2];
    let r3 = &base.regions()[3];
    let ing_emit = SemChannelPort::region_header_cap(1, r1);
    let ing_recv = SemChannelPort {
        region: 2,
        en_word: r2.exec_ports[0].en_word,
        tuple_words: vec![r2.exec_ports[0].val_words[2], r2.exec_ports[0].val_words[3]],
    };
    let egr_emit = SemChannelPort {
        region: 2,
        en_word: r2.exec_ports[1].en_word,
        tuple_words: vec![r2.exec_ports[1].val_words[2], r2.exec_ports[1].val_words[3]],
    };
    let egr_recv = SemChannelPort::region_header_cap(3, r3);
    base.with_channel(SemChannelSpec {
        name: "megacircuit_internal_ingress_channel".into(),
        emit: vec![ing_emit],
        recv: vec![ing_recv],
    })?
    .with_channel(SemChannelSpec {
        name: "megacircuit_internal_egress_channel".into(),
        emit: vec![egr_emit],
        recv: vec![egr_recv],
    })
}

fn build_shard_arena(spec: &MegacircuitShardSpec) -> Vec<u64> {
    let mut arena = vec![0u64; 16];
    let ew = digest48_to_words(&spec.env_root);
    arena[4..10].copy_from_slice(&ew);
    let root = megacircuit_shard_settled_root(spec.shard_index, &spec.ingress, &spec.egress, &spec.env_root);
    arena[12..16].copy_from_slice(&root);

    // Lay out ingress chain: each node occupies 2 cells (`[cap_id, state_val, rem, next_ptr]`).
    let p_ingress = if spec.ingress.is_empty() {
        0usize
    } else {
        let start = arena.len() / 2;
        for (i, cap) in spec.ingress.iter().enumerate() {
            let has_more = i + 1 < spec.ingress.len();
            let next_ptr = if has_more { start + 2 * (i + 1) } else { 0 };
            arena.extend_from_slice(&[
                cap.cap_id,
                cap.state_val,
                u64::from(has_more),
                next_ptr as u64,
            ]);
        }
        start
    };

    // Lay out step chain: each step occupies 2 cells (`[cap_id, state_val, flags, next_ptr]`),
    // where `flags = (is_egress as u64) | ((has_next as u64) << 1)`.
    let p_step = arena.len() / 2;
    for (i, &(cap_id, state_val, is_egress)) in spec.steps.iter().enumerate() {
        let has_next = i + 1 < spec.steps.len();
        let next_ptr = if has_next { p_step + 2 * (i + 1) } else { 0 };
        let flags = u64::from(is_egress) | (u64::from(has_next) << 1);
        arena.extend_from_slice(&[cap_id, state_val, flags, next_ptr as u64]);
    }

    arena[0] = spec.shard_index as u64;
    arena[1] = p_ingress as u64;
    arena[2] = p_step as u64;
    arena[3] = spec.ingress.len() as u64;
    arena.resize(arena.len() + 32, 0);
    arena
}

/// Horizontal Megacircuit Sharder & Associative Boundary + `CarriedMatrixAccumulator` Stitcher.
pub struct MegacircuitSharder;

impl MegacircuitSharder {
    /// Partition a long sequence of `total_steps` continuations for `initial_caps` under shared
    /// read-only `env_root` into `S = ceil(total_rows / 2^max_row_vars)` horizontal shards, each
    /// bounded by `2^max_row_vars` step activations (`max_row_vars >= 1`).
    pub fn partition_continuations(
        env_root: BinDigest,
        initial_caps: &[ShardCapability],
        steps_per_cap: usize,
        max_row_vars: usize,
    ) -> Result<(Vec<MegacircuitShardSpec>, Vec<ShardCapability>), DagPcdError> {
        if initial_caps.is_empty() || steps_per_cap == 0 || max_row_vars == 0 {
            return Err(DagPcdError::EmptyBatch);
        }
        let max_rows_per_shard = 1usize << max_row_vars;
        // Flatten into causal segments respecting `max_rows_per_shard`: whenever a shard fills up,
        // emit the live `(cap_id, next_val)` into `shard.egress` and hand it to the next shard's `ingress`!
        let mut shards: Vec<MegacircuitShardSpec> = Vec::new();
        let mut cur_ingress: Vec<ShardCapability> = Vec::new();
        let mut cur_steps: Vec<(u64, u64, bool)> = Vec::new();
        let mut cur_egress: Vec<ShardCapability> = Vec::new();
        let mut final_egress: Vec<ShardCapability> = Vec::with_capacity(initial_caps.len());

        for &cap in initial_caps {
            cur_ingress.push(cap);
            let mut val = cap.state_val;
            for step_idx in 0..steps_per_cap {
                let is_last_global = step_idx + 1 == steps_per_cap;
                let shard_full_after = cur_steps.len() + 1 == max_rows_per_shard;
                let hands_off = is_last_global || shard_full_after;
                cur_steps.push((cap.cap_id, val, hands_off));
                val = ShardCapability::step_transition(&env_root, cap.cap_id, val);
                if is_last_global {
                    let out_cap = ShardCapability { cap_id: cap.cap_id, state_val: val };
                    cur_egress.push(out_cap);
                    final_egress.push(out_cap);
                    if shard_full_after {
                        let idx = shards.len();
                        shards.push(MegacircuitShardSpec {
                            shard_index: idx,
                            env_root,
                            ingress: core::mem::take(&mut cur_ingress),
                            steps: core::mem::take(&mut cur_steps),
                            egress: core::mem::take(&mut cur_egress),
                        });
                    }
                } else if shard_full_after {
                    // Boundary handoff across horizontal shards!
                    let mid_cap = ShardCapability { cap_id: cap.cap_id, state_val: val };
                    cur_egress.push(mid_cap);
                    let idx = shards.len();
                    shards.push(MegacircuitShardSpec {
                        shard_index: idx,
                        env_root,
                        ingress: core::mem::take(&mut cur_ingress),
                        steps: core::mem::take(&mut cur_steps),
                        egress: core::mem::take(&mut cur_egress),
                    });
                    cur_ingress.push(mid_cap);
                }
            }
        }
        if !cur_steps.is_empty() {
            let idx = shards.len();
            shards.push(MegacircuitShardSpec {
                shard_index: idx,
                env_root,
                ingress: cur_ingress,
                steps: cur_steps,
                egress: cur_egress,
            });
        }
        Ok((shards, final_egress))
    }

    /// Execute and prove all horizontal shards in hiding `ZkPcsMode::Uniform` ZK (`Everyday80` or
    /// `Standard128` using fresh OS CSPRNG entropy per shard) with zero-column `ChannelCo`!
    pub fn prove_shards_hiding_zk(
        env_root: BinDigest,
        external_ingress: Vec<ShardCapability>,
        external_egress: Vec<ShardCapability>,
        specs: &[MegacircuitShardSpec],
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<StitchedMegacircuitProof, DagPcdError> {
        if specs.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let prog = megacircuit_shard_program_with_channel()?;
        let mut shards = Vec::with_capacity(specs.len());
        for spec in specs {
            if spec.env_root != env_root {
                return Err(DagPcdError::EnvRootMismatch { shard_index: spec.shard_index });
            }
            let exec = prog.execute(0, 0, 0, 1 << 24, [0; 4], build_shard_arena(spec))?;
            if exec.statement.outcome != SemOutcome::Ok {
                return Err(DagPcdError::ComplianceTrap("megacircuit shard execution trapped"));
            }
            let mut shard_dom = b"panzk-zkvm/megacircuit-shard-zk/v1/".to_vec();
            shard_dom.extend_from_slice(&(spec.shard_index as u64).to_le_bytes());
            let shard_entropy =
                fresh_zk_seed(&shard_dom, caller_entropy).map_err(|e| DagPcdError::Entropy(e.to_string()))?;
            let proof = prog.prove_zk(&exec, profile, shard_entropy)?;
            shards.push(MegacircuitShardProof {
                shard_index: spec.shard_index,
                env_root: spec.env_root,
                ingress: spec.ingress.clone(),
                egress: spec.egress.clone(),
                statement: exec.statement,
                backend: ShardBackendProof::HidingZk { profile, proof },
            });
        }
        Ok(StitchedMegacircuitProof {
            env_root,
            external_ingress,
            external_egress,
            shards,
            tree_fold_levels: Vec::new(),
        })
    }

    /// Execute and prove all horizontal shards with deferred public-matrix claims + binary-tree
    /// `CarriedMatrixAccumulator` folding across the shard tree, so public matrices are decided
    /// **once** at the root!
    pub fn prove_shards_with_tree_folded_matrices(
        env_root: BinDigest,
        external_ingress: Vec<ShardCapability>,
        external_egress: Vec<ShardCapability>,
        specs: &[MegacircuitShardSpec],
        target: BinTarget,
        seed_base: [u8; 32],
    ) -> Result<StitchedMegacircuitProof, DagPcdError> {
        if specs.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let prog = megacircuit_shard_program_with_channel()?;
        let mut shards = Vec::with_capacity(specs.len());
        let mut leaf_claim_maps: Vec<BTreeMap<BinDigest, Vec<PublicMatrixClaim>>> =
            Vec::with_capacity(specs.len());
        let mut oracles_by_id: BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + '_>> = BTreeMap::new();

        for (i, spec) in specs.iter().enumerate() {
            if spec.env_root != env_root {
                return Err(DagPcdError::EnvRootMismatch { shard_index: spec.shard_index });
            }
            let exec = prog.execute(0, 0, 0, 1 << 24, [0; 4], build_shard_arena(spec))?;
            if exec.statement.outcome != SemOutcome::Ok {
                return Err(DagPcdError::ComplianceTrap("megacircuit shard execution trapped"));
            }
            let mut s = [0u8; 32];
            XofRng::bound(seed_base, b"panzk-zkvm/megacircuit-shard-binpcs/v1", &[&(i as u64).to_le_bytes()], &[])
                .fill(&mut s);
            let proof = prog.prove_binpcs(&exec, target, s)?;
            let (advice, _) = prog.collect_binpcs_deferred_advice(&exec.statement, target, &proof)?;

            let mut acc = CarriedMatrixAccumulator::new();
            Self::collect_shard_deferred_matrix_claims(
                &prog,
                &exec.statement,
                target,
                &proof,
                &advice,
                &mut acc,
                &mut oracles_by_id,
            )?;
            let pending = acc.into_grouped_by_matrix();
            let grouped = pending.grouped_by_matrix().clone();
            pending.discard_on_error();

            leaf_claim_maps.push(grouped);
            shards.push(MegacircuitShardProof {
                shard_index: spec.shard_index,
                env_root: spec.env_root,
                ingress: spec.ingress.clone(),
                egress: spec.egress.clone(),
                statement: exec.statement,
                backend: ShardBackendProof::DeferredBinPcs {
                    target,
                    proof,
                    deferred_advice: Box::new(advice),
                },
            });
        }

        // Binary-tree fold `leaf_claim_maps` level by level into 1 root claim per `matrix_id`!
        let mut cur_level = leaf_claim_maps;
        let mut tree_fold_levels = Vec::new();
        let mut fold_t = Self::bind_stitch_transcript(&prog, &env_root, &external_ingress, &external_egress, &shards).0;

        loop {
            let mut step_proofs = Vec::new();
            let mut next_level = Vec::with_capacity(cur_level.len().div_ceil(2));
            for pair in cur_level.chunks(2) {
                let mut merged: BTreeMap<BinDigest, Vec<PublicMatrixClaim>> = pair[0].clone();
                if let Some(right) = pair.get(1) {
                    for (mid, cs) in right {
                        merged.entry(*mid).or_default().extend(cs.iter().cloned());
                    }
                }
                let mut folded_node: BTreeMap<BinDigest, Vec<PublicMatrixClaim>> = BTreeMap::new();
                for (mid, cs) in &merged {
                    let oracle = oracles_by_id.get(mid).expect("oracle registered");
                    let (fpf, fclaim) = prove_fold_public_matrix_claims(oracle.as_ref(), cs, &mut fold_t)?;
                    step_proofs.push(MatrixTreeFoldStep { matrix_id: *mid, fold_proof: fpf });
                    folded_node.insert(*mid, vec![fclaim]);
                }
                next_level.push(folded_node);
            }
            tree_fold_levels.push(step_proofs);
            cur_level = next_level;
            if cur_level.len() == 1 {
                break;
            }
        }

        Ok(StitchedMegacircuitProof {
            env_root,
            external_ingress,
            external_egress,
            shards,
            tree_fold_levels,
        })
    }

    fn bind_stitch_transcript(
        prog: &SemVmProgram,
        env_root: &BinDigest,
        ext_in: &[ShardCapability],
        ext_out: &[ShardCapability],
        shards: &[MegacircuitShardProof],
    ) -> (BinTranscript, BinExt, BinExt) {
        let mut t = BinTranscript::new(PROTOCOL_MEGACIRCUIT_STITCH);
        t.absorb_digest(b"book", prog.book_digest());
        t.absorb_digest(b"env-root", env_root);
        t.absorb_count(b"num-shards", shards.len());
        for s in shards {
            t.absorb_word(b"shard-idx", s.shard_index as u64);
            t.absorb_digest(b"shard-env", &s.env_root);
            match &s.backend {
                ShardBackendProof::HidingZk { proof, .. } => {
                    t.absorb_header(b"comm", proof.opening.commitment_root());
                }
                ShardBackendProof::DeferredBinPcs { proof, .. } => {
                    t.absorb_header(b"comm", &proof.opening.commitment.root);
                }
            }
            t.absorb_words(b"settled", &s.statement.settled_root);
            t.absorb_count(b"ing-len", s.ingress.len());
            for c in &s.ingress {
                t.absorb_words(b"ing", &[c.cap_id, c.state_val]);
            }
            t.absorb_count(b"egr-len", s.egress.len());
            for c in &s.egress {
                t.absorb_words(b"egr", &[c.cap_id, c.state_val]);
            }
        }
        t.absorb_count(b"ext-in-len", ext_in.len());
        for c in ext_in {
            t.absorb_words(b"ext-in", &[c.cap_id, c.state_val]);
        }
        t.absorb_count(b"ext-out-len", ext_out.len());
        for c in ext_out {
            t.absorb_words(b"ext-out", &[c.cap_id, c.state_val]);
        }
        let alpha = t.challenge_ext();
        let mut gamma = t.challenge_ext();
        while gamma == BinExt::ZERO {
            gamma = t.challenge_ext();
        }
        (t, alpha, gamma)
    }

    fn collect_shard_deferred_matrix_claims<'a>(
        prog: &'a SemVmProgram,
        stmt: &SemVmStatement,
        target: BinTarget,
        proof: &SemVmBinPcsProof,
        advice: &SemVmDeferredAdvice,
        acc: &mut CarriedMatrixAccumulator,
        oracles_out: &mut BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + 'a>>,
    ) -> Result<(), DagPcdError> {
        // Genuine deferred verification: defers `WordSystemWiring`, `WordSystemConst`,
        // `KeccakThetaRhoPi`, `KeccakIota`, and `ClaimBatchTiling` into `acc` without eager matrix eval!
        let (_digest, oracles) = prog.verify_binpcs_deferred(stmt, target, proof, advice, true, acc)?;
        for o in oracles {
            oracles_out.entry(o.matrix_id()).or_insert(o);
        }
        Ok(())
    }

    pub fn verify_stitched(
        expected_env_root: &BinDigest,
        stitched: &StitchedMegacircuitProof,
    ) -> Result<ShardBoundaryAccumulator, DagPcdError> {
        Self::verify_stitched_with_policy(expected_env_root, None, None, stitched)
    }

    pub fn verify_stitched_with_policy(
        expected_env_root: &BinDigest,
        expected_zk_profile: Option<BinZkProfile>,
        expected_pcs_target: Option<BinTarget>,
        stitched: &StitchedMegacircuitProof,
    ) -> Result<ShardBoundaryAccumulator, DagPcdError> {
        if stitched.shards.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        if stitched.env_root != *expected_env_root {
            return Err(DagPcdError::EnvRootMismatch { shard_index: 0 });
        }
        // The product checks conservation, not the position of each
        // continuation. Refuse a permutation before allocating proof state.
        if stitched.shards.iter().enumerate().any(|(i, s)| s.shard_index != i) {
            return Err(DagPcdError::StatementMismatch("non-contiguous shard indices"));
        }
        let prog = megacircuit_shard_program_with_channel()?;
        let (mut fold_t, alpha, gamma) = Self::bind_stitch_transcript(
            &prog,
            expected_env_root,
            &stitched.external_ingress,
            &stitched.external_egress,
            &stitched.shards,
        );

        let mut shard_accs: Vec<CarriedMatrixAccumulator> = Vec::new();
        let mut oracles_by_id: BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + '_>> = BTreeMap::new();
        let mut deltas: Vec<ShardBoundaryAccumulator> = Vec::with_capacity(stitched.shards.len());

        for s in &stitched.shards {
            if s.env_root != *expected_env_root {
                for a in shard_accs {
                    a.discard_on_error();
                }
                return Err(DagPcdError::EnvRootMismatch { shard_index: s.shard_index });
            }
            let want_settled =
                megacircuit_shard_settled_root(s.shard_index, &s.ingress, &s.egress, expected_env_root);
            if s.statement.outcome != SemOutcome::Ok
                || s.statement.entry_region != 0
                || s.statement.arg0 != 0
                || s.statement.arg1 != 0
                || s.statement.settled_root != want_settled
            {
                for a in shard_accs {
                    a.discard_on_error();
                }
                return Err(DagPcdError::StatementMismatch(
                    "megacircuit shard statement failed outcome, entry pins, or I/O-bound settled_root",
                ));
            }
            let verify_res = match &s.backend {
                ShardBackendProof::HidingZk { profile, proof } => {
                    if let Some(exp_p) = expected_zk_profile {
                        if *profile != exp_p {
                            for a in shard_accs {
                                a.discard_on_error();
                            }
                            return Err(DagPcdError::StatementMismatch("megacircuit shard ZK profile mismatch"));
                        }
                    }
                    prog.verify_zk(&s.statement, *profile, proof).map_err(DagPcdError::from)
                }
                ShardBackendProof::DeferredBinPcs { target, proof, deferred_advice } => {
                    if let Some(exp_t) = expected_pcs_target {
                        if *target != exp_t {
                            for a in shard_accs {
                                a.discard_on_error();
                            }
                            return Err(DagPcdError::StatementMismatch("megacircuit shard BinTarget mismatch"));
                        }
                    }
                    let mut acc = CarriedMatrixAccumulator::new();
                    let r = Self::collect_shard_deferred_matrix_claims(
                        &prog,
                        &s.statement,
                        *target,
                        proof,
                        deferred_advice,
                        &mut acc,
                        &mut oracles_by_id,
                    );
                    if r.is_ok() {
                        shard_accs.push(acc);
                    } else {
                        acc.discard_on_error();
                    }
                    r
                }
            };
            if let Err(e) = verify_res {
                for a in shard_accs {
                    a.discard_on_error();
                }
                return Err(e);
            }
            match ShardBoundaryAccumulator::for_shard(s.shard_index, &s.egress, &s.ingress, alpha, gamma) {
                Ok(d) => deltas.push(d),
                Err(e) => {
                    for a in shard_accs {
                        a.discard_on_error();
                    }
                    return Err(e);
                }
            }
        }

        // Associative pairwise binary-tree reduction of 40-byte `BinExt` shard accumulators!
        let stitched_shards_acc = reduce_associative_tree(&deltas);
        let ext_boundary = ShardBoundaryAccumulator::for_shard(
            usize::MAX,
            &stitched.external_ingress,
            &stitched.external_egress,
            alpha,
            gamma,
        );
        let ext_boundary = match ext_boundary {
            Ok(b) => b,
            Err(e) => {
                for a in shard_accs {
                    a.discard_on_error();
                }
                return Err(e);
            }
        };
        let total_flux = ext_boundary.combine(stitched_shards_acc);
        if total_flux.delta != BinExt::ONE {
            for a in shard_accs {
                a.discard_on_error();
            }
            return Err(DagPcdError::BoundaryProductMismatch { got: total_flux.delta });
        }

        // Binary-tree fold all deferred `CarriedMatrixAccumulator`s and decide once at the root!
        if !shard_accs.is_empty() {
            let mut cur_pending: Vec<PendingMatrixClaims> =
                shard_accs.into_iter().map(CarriedMatrixAccumulator::into_grouped_by_matrix).collect();
            for level_steps in &stitched.tree_fold_levels {
                let mut step_iter = level_steps.iter();
                let mut next_pending: Vec<PendingMatrixClaims> =
                    Vec::with_capacity(cur_pending.len().div_ceil(2));
                let mut drain = cur_pending.into_iter();
                while let Some(left) = drain.next() {
                    let mut combined_acc = CarriedMatrixAccumulator::new();
                    left.carry_into(&mut combined_acc);
                    if let Some(right) = drain.next() {
                        right.carry_into(&mut combined_acc);
                    }
                    let mut p = combined_acc.into_grouped_by_matrix();
                    let mids: Vec<BinDigest> = p.matrix_ids().copied().collect();
                    for mid in &mids {
                        let Some(step) = step_iter.next() else {
                            p.discard_on_error();
                            for rem in drain {
                                rem.discard_on_error();
                            }
                            for np in next_pending {
                                np.discard_on_error();
                            }
                            return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::Shape));
                        };
                        if step.matrix_id != *mid {
                            p.discard_on_error();
                            for rem in drain {
                                rem.discard_on_error();
                            }
                            for np in next_pending {
                                np.discard_on_error();
                            }
                            return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
                        }
                        if let Err(e) = p.fold(mid, &step.fold_proof, &mut fold_t) {
                            p.discard_on_error();
                            for rem in drain {
                                rem.discard_on_error();
                            }
                            for np in next_pending {
                                np.discard_on_error();
                            }
                            return Err(DagPcdError::CarriedMatrix(e));
                        }
                    }
                    next_pending.push(p);
                }
                if step_iter.next().is_some() {
                    for np in next_pending {
                        np.discard_on_error();
                    }
                    return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::Shape));
                }
                cur_pending = next_pending;
            }
            if cur_pending.len() != 1 {
                for p in cur_pending {
                    p.discard_on_error();
                }
                return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::Shape));
            }
            let mut root_pending = cur_pending.pop().unwrap();
            let mids: Vec<BinDigest> = root_pending.matrix_ids().copied().collect();
            for mid in &mids {
                let Some(oracle) = oracles_by_id.get(mid) else {
                    root_pending.discard_on_error();
                    return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
                };
                // Single root claim per matrix!
                debug_assert_eq!(root_pending.claims_for(mid).len(), 1);
                if let Err(e) = root_pending.decide(oracle.as_ref()) {
                    root_pending.discard_on_error();
                    return Err(DagPcdError::CarriedMatrix(e));
                }
            }
            debug_assert!(root_pending.is_empty());
        }

        Self::check_continuation_order(stitched)?;
        Ok(stitched_shards_acc)
    }

    // A shard may finish one capability and start another. Only its last
    // segment may be incomplete, in which case the very next shard must
    // resume that exact capability before accepting more external input.
    fn check_continuation_order(tree: &StitchedMegacircuitProof) -> Result<(), DagPcdError> {
        let mismatch = || DagPcdError::StatementMismatch("disordered continuation boundary");
        let mut inputs = tree.external_ingress.iter();
        let mut outputs = tree.external_egress.iter().peekable();
        let mut carry = None;
        for shard in &tree.shards {
            if shard.ingress.is_empty() || shard.ingress.len() != shard.egress.len() {
                return Err(mismatch());
            }
            for (i, (input, output)) in shard.ingress.iter().zip(&shard.egress).enumerate() {
                if carry.take().or_else(|| inputs.next()) != Some(input) || input.cap_id != output.cap_id {
                    return Err(mismatch());
                }
                if outputs.peek().copied() == Some(output) {
                    outputs.next();
                } else if i + 1 == shard.ingress.len() {
                    carry = Some(output);
                } else {
                    return Err(mismatch());
                }
            }
        }
        if carry.is_some() || inputs.next().is_some() || outputs.next().is_some() {
            return Err(mismatch());
        }
        Ok(())
    }
}

fn reduce_associative_tree(leaves: &[ShardBoundaryAccumulator]) -> ShardBoundaryAccumulator {
    if leaves.is_empty() {
        return ShardBoundaryAccumulator::IDENTITY;
    }
    if leaves.len() == 1 {
        return leaves[0];
    }
    let mid = leaves.len() / 2;
    let left = reduce_associative_tree(&leaves[..mid]);
    let right = reduce_associative_tree(&leaves[mid..]);
    left.combine(right)
}

// ================================================================================================
// 3. General Acyclic Causal-Cone DAG Proof-Carrying Data (`DagPcdNode` & `DagPcdEngine`)
// ================================================================================================

/// Typed causal-cone message payload certified across `DRGLINK/BUS/v1` edges by `dag_pcd_node.sembook`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagPcdPayload {
    /// Strictly increasing causal height `0` at `m = 0` leaves, `1 + max_{p in parents} p.epoch` at merges.
    pub epoch: u64,
    /// Path sum (`sum(parents) + local_delta`). A shared ancestor contributes once per path.
    /// For a conserved quantity use [`DagPcdEngine::verify_resource_frontier_with_budget`].
    pub cumulative_value: u64,
    /// Authenticated local transition tag `ts12(vk_domain, parent_payload_acc, local_secret)[0]`.
    pub state_tag: u64,
    /// Authenticated causal-cone topology accumulator `ts12(vk_domain, m, parent_bus_acc, epoch, state_tag)[0]`.
    pub cone_acc: u64,
}

impl DagPcdPayload {
    pub fn to_words(self) -> [u64; 4] {
        [self.epoch, self.cumulative_value, self.state_tag, self.cone_acc]
    }

    pub fn from_words(w: [u64; 4]) -> Self {
        Self {
            epoch: w[0],
            cumulative_value: w[1],
            state_tag: w[2],
            cone_acc: w[3],
        }
    }
}

/// Private witness held by the producer of a [`DagPcdNode`] (never revealed in [`DagPcdCertificate`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DagPcdPrivateOpening {
    pub payload: DagPcdPayload,
    pub export_salt: [u64; 4],
}

impl DagPcdPrivateOpening {
    /// Salted 48-byte `DRGLINK/BUS/v1` `BusPortDir::Export` commitment (`ZoleanBusWitness::commit48`).
    pub fn to_bus_witness(&self) -> ZoleanBusWitness {
        ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: DAG_PCD_BUS_SCHEMA,
            payload_words: self.payload.to_words(),
            salt: self.export_salt,
        }
    }

    pub fn to_public_port(&self) -> ZoleanBusPort {
        self.to_bus_witness().to_public()
    }
}

/// Carrier proof backing a [`DagPcdCertificate`] node over `DRGLINK/BUS/v1`.
#[derive(Clone, Debug)]
pub enum DagPcdCarrier {
    /// Hiding `ZkPcsMode::Uniform` `SemVmZkProof` of `dag_pcd_node.sembook`.
    SemVmZk {
        profile: BinZkProfile,
        statement: SemVmStatement,
        proof: SemVmZkProof,
    },
    /// Multi-parent `.zolean` theorem certificate (`m` `ImportHyp` bus ports -> `1` `Export` bus port).
    ZoleanTheorem {
        cert: ZoleanCert,
    },
}

/// Public Proof-Carrying Data certificate for a vertex in an arbitrary acyclic causal-cone DAG:
/// reveals ONLY the salted 48-byte `DRGLINK/BUS/v1` parent & output bus commitments and the hiding
/// ZK proof (never intermediate payloads, salts, or private local witnesses!).
#[derive(Clone, Debug)]
pub struct DagPcdCertificate {
    pub vk_domain: u64,
    pub parent_bus_ports: Vec<ZoleanBusPort>,
    pub export_bus_port: ZoleanBusPort,
    pub carrier: DagPcdCarrier,
}

/// Node builder input for [`DagPcdEngine::prove_node_zk`].
#[derive(Clone, Debug)]
pub struct DagPcdNode<'a> {
    pub vk_domain: u64,
    /// `m >= 0` verified parent certificates together with the private bus openings handed along each incoming edge.
    pub parents: Vec<(&'a DagPcdCertificate, &'a DagPcdPrivateOpening)>,
    pub local_delta: u64,
    pub local_secret: [u64; 4],
}

/// Compute the 48-byte `DRGLINK/BUS/v1` commitment in pure Rust (single-source via
/// [`crate::drglink_bus_commit48`], matching `ZoleanBusWitness::commit48` and `drglinkCommit48SP`).
#[inline]
pub fn drglink_commit48(schema: u64, payload: [u64; 4], salt: [u64; 4]) -> BinDigest {
    drglink_bus_commit48(schema, payload, salt)
}

/// Public fold of `m >= 0` parent 48-byte `DRGLINK/BUS/v1` commitments computed in-circuit by
/// `dag_pcd_parent_row` (Region 1 of `dag_pcd_node.sembook`).
pub fn fold_dag_pcd_parent_commits(parent_ports: &[ZoleanBusPort]) -> [u64; 4] {
    let mut acc = [0u64; 4];
    for (idx, p) in parent_ports.iter().enumerate() {
        let cw = digest48_to_words(&p.commit);
        let t1 = ts12([acc[0], acc[1], acc[2], acc[3], cw[0], cw[1], cw[2], cw[3]]);
        acc = ts12([t1[0], t1[1], t1[2], t1[3], cw[4], cw[5], idx as u64, p.schema]);
    }
    acc
}

/// Expected `settled_root` of `dag_pcd_node.sembook` binding `(vk_domain, m, parent_bus_fold, export_commit48)`.
pub fn dag_pcd_node_settled_root(
    vk_domain: u64,
    parent_ports: &[ZoleanBusPort],
    export_port: &ZoleanBusPort,
) -> [u64; 4] {
    let b = fold_dag_pcd_parent_commits(parent_ports);
    let out_cw = digest48_to_words(&export_port.commit);
    let r_lo = ts12([vk_domain, parent_ports.len() as u64, b[0], b[1], b[2], b[3], out_cw[0], out_cw[1]]);
    ts12([r_lo[0], r_lo[1], r_lo[2], r_lo[3], out_cw[2], out_cw[3], out_cw[4], out_cw[5]])
}

/// Host-authorized allocation of one fungible resource to a specific export commitment.
/// An incoming amount of zero records a causal dependency without transferring value.
#[derive(Clone, Copy, Debug)]
pub struct DagPcdAllocation<'a> {
    /// Newly authorized units at this node, independently pinned by the caller.
    pub local_delta: u64,
    /// Amounts received from parents, in the certificate's import order.
    pub incoming: &'a [u64],
}

/// A host-pinned merge statement. The Bushel journal is scoped to a specific
/// host and includes writes outside Spine turns. This is not a full world root.
#[cfg(feature = "full")]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DagPcdBushelCut {
    pub vk_domain: u64,
    pub sink: BinDigest,
    pub units: u64,
    pub host_id: crate::bushel_host::HostId,
    pub journal_head: crate::bushel_host::Digest50,
}

#[cfg(feature = "full")]
impl DagPcdBushelCut {
    /// Fixed-width statement for an external authorization or checkpoint.
    pub fn digest(&self) -> crate::bushel_host::Digest50 {
        crate::bushel_host::digest50(b"dag-pcd.bushel-resource-cut/v1", &[
            &self.vk_domain.to_le_bytes(), &self.sink, &self.units.to_le_bytes(),
            &self.host_id, &self.journal_head,
        ])
    }

    /// Verify an independently pinned cut against a live host before applying
    /// effects. The caller must serialize verification and application. The
    /// SemVM certificates alone attest neither this journal nor its finality.
    pub fn verify_current<A: crate::bushel_host::CallAuthenticator, F: crate::bushel_host::FloorChecker>(
        &self,
        host: &crate::bushel_host::BushelHost<A, F>,
        budget: DagPcdSecurityBudget,
        nodes: &[DagPcdCertificate],
        parent_indices: &[Vec<usize>],
        openings: &[&DagPcdPrivateOpening],
        authorized: &BTreeMap<BinDigest, DagPcdAllocation<'_>>,
    ) -> Result<u64, DagPcdError> {
        if self.host_id != *host.host_id() || self.journal_head != host.log_head() {
            return Err(DagPcdError::StatementMismatch("Bushel journal checkpoint mismatch"));
        }
        if self.sink != nodes.last().ok_or(DagPcdError::EmptyBatch)?.export_bus_port.commit {
            return Err(DagPcdError::StatementMismatch("resource sink mismatch"));
        }
        let units = DagPcdEngine::verify_resource_frontier_with_budget(
            self.vk_domain, budget, nodes, parent_indices, openings, authorized,
        )?;
        if units != self.units {
            return Err(DagPcdError::StatementMismatch("resource checkpoint amount mismatch"));
        }
        Ok(units)
    }
}

/// General Causal-Cone DAG Proof-Carrying Data Engine.
pub struct DagPcdEngine;

impl DagPcdEngine {
    /// Evaluate the compliance function `Φ` natively and prove a hiding `ZkPcsMode::Uniform`
    /// [`DagPcdCertificate`] (`Everyday80` or `Standard128`) for `node` with `m >= 0` parents,
    /// drawing both the fresh 256-bit `DRGLINK/BUS/v1` export salt and hiding ZK masks from the
    /// operating system's CSPRNG mixed with `caller_entropy`!
    pub fn prove_node_zk(
        node: &DagPcdNode<'_>,
        profile: BinZkProfile,
        caller_entropy: [u8; 32],
    ) -> Result<(DagPcdCertificate, DagPcdPrivateOpening), DagPcdError> {
        let mut parent_ports = Vec::with_capacity(node.parents.len());
        let mut pay_acc = [0u64; 4];
        let mut sum_bal = 0u64;
        let mut max_epoch = 0u64;

        for (p_cert, p_open) in &node.parents {
            if p_cert.vk_domain != node.vk_domain {
                return Err(DagPcdError::StatementMismatch("parent certificate vk_domain mismatch"));
            }
            Self::verify_node(
                node.vk_domain,
                profile,
                dsig_slab::zk::uniform_target(profile),
                None,
                p_cert,
            )?;
            let expected_com = drglink_commit48(
                DAG_PCD_BUS_SCHEMA,
                p_open.payload.to_words(),
                p_open.export_salt,
            );
            if p_cert.export_bus_port.schema != DAG_PCD_BUS_SCHEMA
                || p_cert.export_bus_port.direction != BusPortDir::Export
                || p_cert.export_bus_port.commit != expected_com
            {
                return Err(DagPcdError::BusLinkMismatch(
                    "parent private opening does not match parent certificate DRGLINK/BUS/v1 Export commitment",
                ));
            }
            parent_ports.push(p_cert.export_bus_port.clone());
            let pw = p_open.payload.to_words();
            sum_bal = sum_bal
                .checked_add(p_open.payload.cumulative_value)
                .ok_or(DagPcdError::ComplianceTrap("parent cumulative value overflow"))?;
            if p_open.payload.epoch > max_epoch {
                max_epoch = p_open.payload.epoch;
            }
            pay_acc = ts12([pay_acc[0], pay_acc[1], pay_acc[2], pay_acc[3], pw[0], pw[1], pw[2], pw[3]]);
        }

        let out_epoch = if node.parents.is_empty() {
            0
        } else {
            max_epoch
                .checked_add(1)
                .ok_or(DagPcdError::ComplianceTrap("parent causal epoch overflow"))?
        };
        let out_bal = sum_bal
            .checked_add(node.local_delta)
            .ok_or(DagPcdError::ComplianceTrap("local delta cumulative value overflow"))?;
        let bus_fold = fold_dag_pcd_parent_commits(&parent_ports);
        let sec_fold = ts12([
            node.vk_domain,
            node.local_secret[0],
            node.local_secret[1],
            node.local_secret[2],
            node.local_secret[3],
            0,
            0,
            0,
        ]);
        let state_tag = ts12([
            node.vk_domain,
            pay_acc[0],
            pay_acc[1],
            pay_acc[2],
            pay_acc[3],
            sec_fold[0],
            sec_fold[1],
            sec_fold[2],
        ])[0];
        let cone_acc = ts12([
            node.vk_domain,
            node.parents.len() as u64,
            bus_fold[0],
            bus_fold[1],
            bus_fold[2],
            bus_fold[3],
            out_epoch,
            state_tag,
        ])[0];

        let out_payload = DagPcdPayload {
            epoch: out_epoch,
            cumulative_value: out_bal,
            state_tag,
            cone_acc,
        };
        let export_salt = sample_random_words4(b"panzk-zkvm/dag-pcd/export-salt/v1", caller_entropy)?;
        let export_open = DagPcdPrivateOpening { payload: out_payload, export_salt };
        let export_port = export_open.to_public_port();
        let settled_root = dag_pcd_node_settled_root(node.vk_domain, &parent_ports, &export_port);

        // Lay out arena for `dag_pcd_node.sembook`:
        // Cells 0..1: `[vkDomain, mParents, pParents, localDelta]`
        // Cells 2..3: `localSecret[0..4]`
        // Cells 4..5: `outPayload[0..4]`
        // Cells 6..7: `exportSalt[0..4]`
        // Cells 8..10: `claimedOutCommit48[0..6]`
        // Cell 11: pad
        // Cells 12..13: `settled_root[0..4]`
        // Cells 14..: `mParents` records of `7` cells (`14` words) each.
        let p_parents = 14usize;
        let mut arena = vec![0u64; 2 * p_parents + 14 * node.parents.len() + 32];
        arena[0..4].copy_from_slice(&[
            node.vk_domain,
            node.parents.len() as u64,
            p_parents as u64,
            node.local_delta,
        ]);
        arena[4..8].copy_from_slice(&node.local_secret);
        arena[8..12].copy_from_slice(&out_payload.to_words());
        arena[12..16].copy_from_slice(&export_salt);
        arena[16..22].copy_from_slice(&digest48_to_words(&export_port.commit));
        arena[24..28].copy_from_slice(&settled_root);

        for (i, (p_cert, p_open)) in node.parents.iter().enumerate() {
            let base = 2 * (p_parents + 7 * i);
            arena[base..base + 4].copy_from_slice(&p_open.payload.to_words());
            arena[base + 4..base + 8].copy_from_slice(&p_open.export_salt);
            arena[base + 8..base + 14].copy_from_slice(&digest48_to_words(&p_cert.export_bus_port.commit));
        }

        let prog = embedded_dag_pcd_node_program()?;
        let exec = prog.execute(0, 0, 0, 1 << 24, [0; 4], arena)?;
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(DagPcdError::ComplianceTrap("dag_pcd_node.sembook trapped"));
        }
        debug_assert_eq!(exec.statement.settled_root, settled_root);
        let proof = prog.prove_zk(&exec, profile, caller_entropy)?;

        let cert = DagPcdCertificate {
            vk_domain: node.vk_domain,
            parent_bus_ports: parent_ports,
            export_bus_port: export_port,
            carrier: DagPcdCarrier::SemVmZk {
                profile,
                statement: exec.statement,
                proof,
            },
        };
        Ok((cert, export_open))
    }

    /// Wrap a `.zolean` theorem certificate carrying `m >= 0` `ImportHyp` bus ports and `1`
    /// `Export` bus port (`DRGLINK/BUS/v1`) as a [`DagPcdCertificate`] node in a theorem DAG.
    pub fn wrap_zolean_theorem_node(
        vk_domain: u64,
        cert: ZoleanCert,
    ) -> Result<DagPcdCertificate, DagPcdError> {
        if cert.domain != ZoleanDomain::ZkLean || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem) {
            return Err(DagPcdError::BusLinkMismatch("zolean PCD node must be a ZkLean Theorem certificate"));
        }
        let mut export_opt: Option<ZoleanBusPort> = None;
        let mut parent_ports = Vec::new();
        for p in &cert.bus_port_commits {
            match p.direction {
                BusPortDir::Export => {
                    if export_opt.is_some() {
                        return Err(DagPcdError::BusLinkMismatch("zolean PCD node carries multiple Export ports"));
                    }
                    export_opt = Some(p.clone());
                }
                BusPortDir::ImportHyp => parent_ports.push(p.clone()),
            }
        }
        let export_bus_port =
            export_opt.ok_or(DagPcdError::BusLinkMismatch("zolean PCD node missing Export bus port"))?;
        Ok(DagPcdCertificate {
            vk_domain,
            parent_bus_ports: parent_ports,
            export_bus_port,
            carrier: DagPcdCarrier::ZoleanTheorem { cert },
        })
    }

    /// Succinctly verify a single [`DagPcdCertificate`] node (without replaying its causal cone!).
    pub fn verify_node(
        expected_vk_domain: u64,
        expected_profile: BinZkProfile,
        target: BinTarget,
        expected_zolean_env: Option<&BinDigest>,
        cert: &DagPcdCertificate,
    ) -> Result<(), DagPcdError> {
        if cert.vk_domain != expected_vk_domain {
            return Err(DagPcdError::StatementMismatch("certificate vk_domain mismatch"));
        }
        if cert.export_bus_port.direction != BusPortDir::Export {
            return Err(DagPcdError::BusLinkMismatch("certificate export_bus_port is not Export"));
        }
        match &cert.carrier {
            DagPcdCarrier::SemVmZk { profile, statement, proof } => {
                if *profile != expected_profile {
                    return Err(DagPcdError::StatementMismatch("certificate ZK profile mismatch"));
                }
                if cert.export_bus_port.schema != DAG_PCD_BUS_SCHEMA
                    || cert.parent_bus_ports.iter().any(|p| {
                        p.schema != DAG_PCD_BUS_SCHEMA || p.direction != BusPortDir::Export
                    })
                {
                    return Err(DagPcdError::BusLinkMismatch("invalid DRGLINK/BUS/v1 schema or direction"));
                }
                if statement.outcome != SemOutcome::Ok
                    || statement.entry_region != 0
                    || statement.arg0 != 0
                    || statement.arg1 != 0
                {
                    return Err(DagPcdError::StatementMismatch("invalid dag_pcd_node statement pins"));
                }
                let want_root =
                    dag_pcd_node_settled_root(expected_vk_domain, &cert.parent_bus_ports, &cert.export_bus_port);
                if statement.settled_root != want_root {
                    return Err(DagPcdError::StatementMismatch(
                        "dag_pcd_node settled_root does not match parent & export DRGLINK/BUS/v1 commitments",
                    ));
                }
                let prog = embedded_dag_pcd_node_program()?;
                prog.verify_zk(statement, expected_profile, proof)?;
                Ok(())
            }
            DagPcdCarrier::ZoleanTheorem { cert: zcert } => {
                let env_root = expected_zolean_env.ok_or(DagPcdError::StatementMismatch(
                    "missing expected_zolean_env for ZoleanTheorem PCD carrier",
                ))?;
                if &zcert.env_root != env_root {
                    return Err(DagPcdError::StatementMismatch("zolean PCD node env_root mismatch"));
                }
                let mut inner_imports = Vec::new();
                let mut inner_exports = Vec::new();
                for p in &zcert.bus_port_commits {
                    match p.direction {
                        BusPortDir::ImportHyp => inner_imports.push(p.clone()),
                        BusPortDir::Export => inner_exports.push(p.clone()),
                    }
                }
                if inner_exports.len() != 1
                    || inner_exports[0] != cert.export_bus_port
                    || inner_imports != cert.parent_bus_ports
                {
                    return Err(DagPcdError::BusLinkMismatch(
                        "outer DagPcdCertificate parent/export ports do not match inner ZoleanCert bus_port_commits",
                    ));
                }
                zcert.verify_with_open_imports(expected_profile, target)?;
                Ok(())
            }
        }
    }

    /// Verify an explicit causal-frontier slice (`nodes` ordered topologically, e.g. a multi-parent
    /// `.zolean` or `sem_vm` sub-DAG where every `parent_bus_ports[j]` of node `v` must match the
    /// `export_bus_port` of parent `edges[v][j]`, discharging all open imports back to `m = 0`
    /// leaves or pre-trusted frontier anchors).
    pub fn verify_linked_dag_frontier(
        expected_vk_domain: u64,
        expected_profile: BinZkProfile,
        target: BinTarget,
        expected_zolean_env: Option<&BinDigest>,
        nodes: &[DagPcdCertificate],
        parent_indices: &[Vec<usize>],
    ) -> Result<(), DagPcdError> {
        if nodes.is_empty() || nodes.len() != parent_indices.len() {
            return Err(DagPcdError::EmptyBatch);
        }
        for (v, (cert, p_idxs)) in nodes.iter().zip(parent_indices).enumerate() {
            if cert.parent_bus_ports.len() != p_idxs.len() {
                return Err(DagPcdError::BusLinkMismatch("parent count mismatch at DAG node"));
            }
            for (imp_port, &p_idx) in cert.parent_bus_ports.iter().zip(p_idxs) {
                // Enforce topological acyclicity (`p_idx < v`)!
                if p_idx >= v {
                    return Err(DagPcdError::BusLinkMismatch(
                        "non-topological or cyclic parent edge in DAG frontier",
                    ));
                }
                let parent_exp = &nodes[p_idx].export_bus_port;
                if imp_port.schema != parent_exp.schema || imp_port.commit != parent_exp.commit {
                    return Err(DagPcdError::BusLinkMismatch(
                        "48-byte DRGLINK/BUS/v1 parent commitment mismatch across DAG edge",
                    ));
                }
            }
            Self::verify_node(expected_vk_domain, expected_profile, target, expected_zolean_env, cert)?;
        }
        Ok(())
    }

    /// Prove a [`DagPcdNode`] under a certified [`DagPcdSecurityBudget`] (e.g.
    /// [`DagPcdSecurityBudget::ZERO_LOSS_128_1M`] => `BinZkProfile::Qrom148`, `qrom_bits >= 148.0`
    /// for `<= 2^20`-node causal cones).
    pub fn prove_node_zk_with_budget(
        node: &DagPcdNode<'_>,
        budget: DagPcdSecurityBudget,
        caller_entropy: [u8; 32],
    ) -> Result<(DagPcdCertificate, DagPcdPrivateOpening), DagPcdError> {
        let profile = budget.node_zk_profile()?;
        Self::prove_node_zk(node, profile, caller_entropy)
    }

    /// Succinctly verify a [`DagPcdCertificate`] node under a certified [`DagPcdSecurityBudget`],
    /// rejecting any proof produced below the headroom-hardened profile (e.g. rejecting `Standard128`
    /// or `Everyday80` when `Qrom148` headroom is required).
    pub fn verify_node_with_budget(
        expected_vk_domain: u64,
        budget: DagPcdSecurityBudget,
        expected_zolean_env: Option<&BinDigest>,
        cert: &DagPcdCertificate,
    ) -> Result<(), DagPcdError> {
        let profile = budget.node_zk_profile()?;
        let target = budget.node_target()?;
        Self::verify_node(expected_vk_domain, profile, target, expected_zolean_env, cert)
    }

    /// Verify a linked acyclic causal-cone frontier under [`DagPcdSecurityBudget`], enforcing both
    /// `nodes.len() <= 2^max_log2_cone_nodes` and per-node headroom (`Qrom148` for `128 + 20`).
    pub fn verify_linked_dag_frontier_with_budget(
        expected_vk_domain: u64,
        budget: DagPcdSecurityBudget,
        expected_zolean_env: Option<&BinDigest>,
        nodes: &[DagPcdCertificate],
        parent_indices: &[Vec<usize>],
    ) -> Result<(), DagPcdError> {
        let max_nodes = budget.max_cone_nodes().ok_or(DagPcdError::SecurityBudgetUnsupported {
            required_qrom_bits: budget.required_node_qrom_bits(),
        })?;
        if (nodes.len() as u64) > max_nodes {
            return Err(DagPcdError::ConeBudgetExceeded {
                cone_nodes: nodes.len(),
                max_nodes,
            });
        }
        let profile = budget.node_zk_profile()?;
        let target = budget.node_target()?;
        Self::verify_linked_dag_frontier(
            expected_vk_domain,
            profile,
            target,
            expected_zolean_env,
            nodes,
            parent_indices,
        )
    }

    /// Verify a complete single-sink SemVM frontier and return its conserved total.
    ///
    /// The host must have the private openings in topological order and an independently
    /// authorized allocation map keyed by export commitment. This checks the partition
    /// within this frontier only. Cross-frontier exclusivity still needs an anchor or
    /// equivalent consumption rule. No allocation data is added to the public proof.
    pub fn verify_resource_frontier_with_budget(
        expected_vk_domain: u64,
        budget: DagPcdSecurityBudget,
        nodes: &[DagPcdCertificate],
        parent_indices: &[Vec<usize>],
        openings: &[&DagPcdPrivateOpening],
        authorized: &BTreeMap<BinDigest, DagPcdAllocation<'_>>,
    ) -> Result<u64, DagPcdError> {
        Self::verify_linked_dag_frontier_with_budget(
            expected_vk_domain, budget, None, nodes, parent_indices,
        )?;
        Self::account_verified_frontier(nodes, parent_indices, openings, authorized)
    }

    // Caller has verified the certificate links, parent counts and topological order.
    fn account_verified_frontier(
        nodes: &[DagPcdCertificate],
        parent_indices: &[Vec<usize>],
        openings: &[&DagPcdPrivateOpening],
        authorized: &BTreeMap<BinDigest, DagPcdAllocation<'_>>,
    ) -> Result<u64, DagPcdError> {
        if openings.len() != nodes.len() || authorized.len() != nodes.len() {
            return Err(DagPcdError::StatementMismatch("resource frontier length mismatch"));
        }
        let mut seen = std::collections::BTreeSet::new();
        let mut remaining = vec![0u64; nodes.len()];
        let mut forwarded = vec![false; nodes.len()];
        for (i, cert) in nodes.iter().enumerate() {
            let key = cert.export_bus_port.commit;
            if !seen.insert(key) {
                return Err(DagPcdError::BusLinkMismatch("duplicate resource export"));
            }
            if openings[i].to_public_port() != cert.export_bus_port {
                return Err(DagPcdError::BusLinkMismatch("resource opening differs from export"));
            }
            let allocation = authorized.get(&key)
                .ok_or(DagPcdError::StatementMismatch("missing resource authorization"))?;
            if allocation.incoming.len() != parent_indices[i].len() {
                return Err(DagPcdError::StatementMismatch("resource edge count mismatch"));
            }
            // Reconstruct the book's path sum separately to check the authorized delta.
            // Only the allocated portions of the parents' balances enter the new balance.
            let mut path_sum = allocation.local_delta;
            let mut available = allocation.local_delta;
            for (&parent, &amount) in parent_indices[i].iter().zip(allocation.incoming) {
                path_sum = path_sum.checked_add(openings[parent].payload.cumulative_value)
                    .ok_or(DagPcdError::ComplianceTrap("resource path sum overflow"))?;
                remaining[parent] = remaining[parent].checked_sub(amount)
                    .ok_or(DagPcdError::ComplianceTrap("resource allocation exceeds available units"))?;
                forwarded[parent] = true;
                available = available.checked_add(amount)
                    .ok_or(DagPcdError::ComplianceTrap("resource balance overflow"))?;
            }
            if path_sum != openings[i].payload.cumulative_value {
                return Err(DagPcdError::StatementMismatch("unauthorized resource delta"));
            }
            remaining[i] = available;
        }
        let total = remaining.pop().ok_or(DagPcdError::EmptyBatch)?;
        if remaining.iter().enumerate().any(|(i, &left)| left != 0 || !forwarded[i]) {
            return Err(DagPcdError::ComplianceTrap("resource partition leaves an unclosed branch"));
        }
        Ok(total)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::carried_public::DenseMatrixOracle;

    #[test]
    fn in_circuit_recursive_claim_fold_reduces_k_children_and_refuses_tampering() {
        let mut rng = SplitMix64::new(0xDEC1_3202);
        let mut ext = || BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())));

        // 3 children with verified opening digests (`vpBook` pinned on children 0 & 2).
        let children = vec![
            FoldedChildSummary {
                child_stmt_digest: [0x1111, 0x2222, 0x3333, 0x4444],
                vp_settled_root: Some([0x1111, 0x2222, 0x3333, 0x4444]),
            },
            FoldedChildSummary {
                child_stmt_digest: [0x5555, 0x6666, 0x7777, 0x8888],
                vp_settled_root: None,
            },
            FoldedChildSummary {
                child_stmt_digest: [0x9999, 0xAAAA, 0xBBBB, 0xCCCC],
                vp_settled_root: Some([0x9999, 0xAAAA, 0xBBBB, 0xCCCC]),
            },
        ];

        // Build two distinct fixed public matrices (`n = 3` and `n = 4`) with 5 deferred claims across K=3 children
        // plus one `k = 1` singleton group to exercise both `k = 1` exact 0-round and `k >= 2` RLC sumcheck in-circuit!
        let oracle_a = DenseMatrixOracle::new(b"incircuit-mat-a", (0..1 << 3).map(|_| ext()).collect());
        let oracle_b = DenseMatrixOracle::new(b"incircuit-mat-b", (0..1 << 4).map(|_| ext()).collect());
        let oracle_c = DenseMatrixOracle::new(b"incircuit-mat-singleton", (0..1 << 2).map(|_| ext()).collect());

        let mut acc = CarriedMatrixAccumulator::new();
        for _ in 0..3 {
            let pt: Vec<BinExt> = (0..3).map(|_| ext()).collect();
            let val = oracle_a.eval(&pt);
            acc.extend([PublicMatrixClaim {
                matrix_id: oracle_a.matrix_id(),
                kind: oracle_a.kind(),
                point: pt,
                claimed_val: val,
            }]);
        }
        for _ in 0..2 {
            let pt: Vec<BinExt> = (0..4).map(|_| ext()).collect();
            let val = oracle_b.eval(&pt);
            acc.extend([PublicMatrixClaim {
                matrix_id: oracle_b.matrix_id(),
                kind: oracle_b.kind(),
                point: pt,
                claimed_val: val,
            }]);
        }
        {
            let pt: Vec<BinExt> = (0..2).map(|_| ext()).collect();
            let val = oracle_c.eval(&pt);
            acc.extend([PublicMatrixClaim {
                matrix_id: oracle_c.matrix_id(),
                kind: oracle_c.kind(),
                point: pt,
                claimed_val: val,
            }]);
        }

        // Also test all 4 sumcheck modes (`MonomialDeg2`, `LagrangeDeg2`, `LagrangeDeg3`, `MonomialDeg3`)
        // directly on `recursive_claim_fold.sembook`!
        let a_tab: Vec<BinExt> = (0..8).map(|_| ext()).collect();
        let b_tab: Vec<BinExt> = (0..8).map(|_| ext()).collect();
        let c_tab: Vec<BinExt> = (0..8).map(|_| ext()).collect();
        for mode in [
            InCircuitSumcheckMode::MonomialDeg2,
            InCircuitSumcheckMode::LagrangeDeg2,
            InCircuitSumcheckMode::LagrangeDeg3,
            InCircuitSumcheckMode::MonomialDeg3,
        ] {
            let (abs, sqz, blks, sc) =
                InCircuitRecursiveFolder::build_authenticated_sumcheck_on_duplex(
                    b"sc-mode-test",
                    mode,
                    &a_tab,
                    &b_tab,
                    Some(&c_tab),
                );
            let mut rec = DuplexRecorder {
                st: [0; 25],
                pending: Vec::new(),
                squeezing: false,
                pos: 0,
                next_reset: false,
                blocks: blks,
                absorbed: abs,
                squeezed: sqz,
            };
            let a_c0 = rec.absorb_words(&children[0].child_stmt_digest);
            let pt_s = vec![ext(), ext()];
            let c_single = PublicMatrixClaim {
                matrix_id: oracle_c.matrix_id(),
                kind: oracle_c.kind(),
                point: pt_s.clone(),
                claimed_val: oracle_c.eval(&pt_s),
            };
            let (_pf, grp_sum, a_head, o_alpha, rounds, a_fval) =
                record_matrix_group_fold(&oracle_c, &[c_single], &mut rec).unwrap();
            rec.flush_pending();
            let exp_root = recursive_claim_fold_stmt_digest(&children[..1], 1, &[grp_sum.clone()]);
            let arena = build_recursive_fold_arena(
                &rec,
                &[(children[0].clone(), a_c0)],
                &[sc.clone()],
                &[(grp_sum.clone(), a_head, o_alpha, rounds.clone(), a_fval)],
                exp_root,
            );
            let prog = embedded_recursive_claim_fold_program().unwrap();
            let exec = prog.execute(0, 0, 0, 1 << 24, [0; 4], arena.clone()).unwrap();
            assert_eq!(exec.statement.outcome, SemOutcome::Ok, "{mode:?} honest sumcheck must pass");

            // Tampering 1 bit of a round message in `A` without changing `O` fails sumcheck final check -> Trap!
            let mut bad_rec = rec.clone();
            bad_rec.absorbed[sc.rounds[0].0] ^= 1;
            let bad_arena = build_recursive_fold_arena(
                &bad_rec,
                &[(children[0].clone(), a_c0)],
                &[sc],
                &[(grp_sum, a_head, o_alpha, rounds, a_fval)],
                exp_root,
            );
            // (Or duplex squeeze check traps first because changing `A` changes the Keccak-p output!)
            let bad_exec = prog.execute(0, 0, 0, 1 << 24, [0; 4], bad_arena).unwrap();
            assert_eq!(bad_exec.statement.outcome, SemOutcome::Trap, "{mode:?} tampered round must trap");
        }

        let oracles: [&dyn PublicMatrixOracle; 3] = [&oracle_a, &oracle_b, &oracle_c];
        let batch_pf = InCircuitRecursiveFolder::prove_claims_and_sumchecks_in_circuit_zk(
            &children,
            &[],
            acc,
            &oracles,
            BinZkProfile::Standard128,
            [0x42; 32],
        )
        .unwrap();
        assert_eq!(batch_pf.folded_groups.len(), 3, "6 child claims folded to 3 single root claims");
        InCircuitRecursiveFolder::verify_batch_zk(&batch_pf, BinZkProfile::Standard128, &oracles).unwrap();

        // Tooth 1: profile downgrade (`Everyday80` vs `Standard128`) rejected.
        assert!(InCircuitRecursiveFolder::verify_batch_zk(&batch_pf, BinZkProfile::Everyday80, &oracles).is_err());

        // Tooth 2: 1-bit tamper on a folded root claim `claimed_val` rejected (`settled_root` mismatch).
        let mut forged_claim = batch_pf.clone();
        forged_claim.folded_groups[0].root_claim.claimed_val.0[0].0 ^= 1;
        assert!(InCircuitRecursiveFolder::verify_batch_zk(&forged_claim, BinZkProfile::Standard128, &oracles).is_err());

        // Tooth 3: mismatched `vp_settled_root != child_stmt_digest` refused before proving.
        let bad_children = vec![FoldedChildSummary {
            child_stmt_digest: [1, 2, 3, 4],
            vp_settled_root: Some([1, 2, 3, 5]),
        }];
        let mut acc_bad = CarriedMatrixAccumulator::new();
        acc_bad.extend([batch_pf.folded_groups[2].root_claim.clone()]);
        assert!(InCircuitRecursiveFolder::prove_claims_and_sumchecks_in_circuit_zk(
            &bad_children,
            &[],
            acc_bad,
            &oracles,
            BinZkProfile::Everyday80,
            [0x11; 32],
        )
        .is_err());

        // End-to-end `prove_batch_zk` over K = 2 real child `SemVmBinPcsProof` steps!
        let child_prog = embedded_dag_pcd_node_program().unwrap();
        let make_child_arena = |delta: u64, secret0: u64| -> Vec<u64> {
            let vk = 0x55AAu64;
            let pay_acc = [0u64; 4];
            let sec_fold = ts12([vk, secret0, 2, 3, 4, 0, 0, 0]);
            let state_tag = ts12([vk, pay_acc[0], pay_acc[1], pay_acc[2], pay_acc[3], sec_fold[0], sec_fold[1], sec_fold[2]])[0];
            let cone_acc = ts12([vk, 0, 0, 0, 0, 0, 0, state_tag])[0];
            let payload = DagPcdPayload { epoch: 0, cumulative_value: delta, state_tag, cone_acc };
            let salt = [7, 8, 9, 10];
            let open = DagPcdPrivateOpening { payload, export_salt: salt };
            let port = open.to_public_port();
            let root = dag_pcd_node_settled_root(vk, &[], &port);
            let mut ar = vec![0u64; 60];
            ar[0..4].copy_from_slice(&[vk, 0, 14, delta]);
            ar[4..8].copy_from_slice(&[secret0, 2, 3, 4]);
            ar[8..12].copy_from_slice(&payload.to_words());
            ar[12..16].copy_from_slice(&salt);
            ar[16..22].copy_from_slice(&digest48_to_words(&port.commit));
            ar[24..28].copy_from_slice(&root);
            ar
        };
        let c_exec0 = child_prog.execute(0, 0, 0, 1 << 20, [0; 4], make_child_arena(10, 101)).unwrap();
        let c_exec1 = child_prog.execute(0, 0, 0, 1 << 20, [0; 4], make_child_arena(20, 202)).unwrap();
        let c_pf0 = child_prog.prove_binpcs(&c_exec0, BinTarget::Classical128, [0xA0; 32]).unwrap();
        let c_pf1 = child_prog.prove_binpcs(&c_exec1, BinTarget::Classical128, [0xA1; 32]).unwrap();
        let child_inputs = [
            ChildRecursiveInput {
                program: child_prog,
                statement: &c_exec0.statement,
                target: BinTarget::Classical128,
                proof: &c_pf0,
                vp_settled_root: None,
            },
            ChildRecursiveInput {
                program: child_prog,
                statement: &c_exec1.statement,
                target: BinTarget::Classical128,
                proof: &c_pf1,
                vp_settled_root: None,
            },
        ];
        let (real_batch, owned_oracles) = InCircuitRecursiveFolder::prove_batch_zk(
            &child_inputs,
            BinZkProfile::Everyday80,
            [0xB7; 32],
        )
        .unwrap();
        let orefs: Vec<&dyn PublicMatrixOracle> = owned_oracles.iter().map(|b| b.as_ref()).collect();
        let expected_digs: Vec<[u64; 4]> = real_batch.children.iter().map(|c| c.child_stmt_digest).collect();
        InCircuitRecursiveFolder::verify_batch_zk_for_children(
            &real_batch,
            BinZkProfile::Everyday80,
            &expected_digs,
            &orefs,
        )
        .unwrap();
        // Review-05 #1 regression: unanchored / mismatched expected child digest must be rejected!
        let mut forged_expected = expected_digs.clone();
        forged_expected[0][0] ^= 1;
        assert!(InCircuitRecursiveFolder::verify_batch_zk_for_children(
            &real_batch,
            BinZkProfile::Everyday80,
            &forged_expected,
            &orefs,
        )
        .is_err());
        // Review-05 #17 regression: malformed short sumcheck round message returns `Err` (no panic!).
        let mut acc_short = CarriedMatrixAccumulator::new();
        acc_short.extend([batch_pf.folded_groups[2].root_claim.clone()]);
        assert!(InCircuitRecursiveFolder::prove_claims_and_sumchecks_in_circuit_zk(
            &children[..1],
            &[(InCircuitSumcheckMode::MonomialDeg2, BinExt::ZERO, true, vec![vec![BinExt::ONE]], BinExt::ZERO, BinExt::ONE, BinExt::ZERO)],
            acc_short,
            &oracles,
            BinZkProfile::Everyday80,
            [0x19; 32],
        )
        .is_err());
    }

    #[test]
    fn horizontal_megacircuit_sharding_associative_boundary_and_tree_folded_matrices() {
        let env_root: BinDigest = core::array::from_fn(|i| 0xA5 ^ (i as u8).wrapping_mul(7));
        let initial_caps = vec![
            ShardCapability { cap_id: 101, state_val: 0x1111_2222 },
            ShardCapability { cap_id: 202, state_val: 0x3333_4444 },
        ];
        // 2 capabilities * 5 steps each = 10 steps total, partitioned across `2^2 = 4`-row shards -> 3 parallel shards!
        let (specs, final_egress) =
            MegacircuitSharder::partition_continuations(env_root, &initial_caps, 5, 2).unwrap();
        assert_eq!(specs.len(), 3, "10 steps across 4-row shards -> 3 continuation shards");

        // 1. Hiding `Standard128` ZK multi-shard proof + associative 40-byte `BinExt` stitching!
        let zk_stitched = MegacircuitSharder::prove_shards_hiding_zk(
            env_root,
            initial_caps.clone(),
            final_egress.clone(),
            &specs,
            BinZkProfile::Everyday80,
            [0x91; 32],
        )
        .unwrap();
        let acc_zk = MegacircuitSharder::verify_stitched(&env_root, &zk_stitched).unwrap();
        assert_ne!(acc_zk.delta, BinExt::ZERO);
        let mut reordered = zk_stitched.clone();
        reordered.shards.reverse();
        assert!(MegacircuitSharder::verify_stitched(&env_root, &reordered).is_err());
        reordered.shards.reverse();
        reordered.shards[1].shard_index = 0;
        assert!(MegacircuitSharder::verify_stitched(&env_root, &reordered).is_err());
        reordered.shards[1].shard_index = 1;
        reordered.shards[1].ingress[0].state_val ^= 1;
        assert!(MegacircuitSharder::check_continuation_order(&reordered).is_err());
        drop(reordered);


        // 2. Deferred public-matrix claims + binary-tree `CarriedMatrixAccumulator` folding + 1 root `decide`!
        let tree_stitched = MegacircuitSharder::prove_shards_with_tree_folded_matrices(
            env_root,
            initial_caps.clone(),
            final_egress.clone(),
            &specs,
            BinTarget::Classical128,
            [0x92; 32],
        )
        .unwrap();
        assert_eq!(tree_stitched.tree_fold_levels.len(), 2, "3 shards fold in ceil(log2 3) = 2 tree levels");
        MegacircuitSharder::verify_stitched(&env_root, &tree_stitched).unwrap();

        // Tooth 1: Mismatched `env_root` rejected (`0`-bit read-only `EnvRoot` pin).
        let mut wrong_env = env_root;
        wrong_env[0] ^= 1;
        assert!(matches!(
            MegacircuitSharder::verify_stitched(&wrong_env, &zk_stitched),
            Err(DagPcdError::EnvRootMismatch { .. })
        ));

        // Tooth 2: Dropped or mutated boundary capability between shards rejected by 40-byte `BinExt` UFD grand product!
        let mut bad_boundary = zk_stitched.clone();
        bad_boundary.external_egress[0].state_val ^= 1;
        assert!(matches!(
            MegacircuitSharder::verify_stitched(&env_root, &bad_boundary),
            Err(DagPcdError::BoundaryProductMismatch { .. })
        ));

        // Tooth 3: Char-2 double-mint attack (`[c, c]` appended to external egress, which fools char-2 additive LogUp!)
        // is caught deterministically by the multiplicative `GF(2^320)` UFD grand product!
        let mut double_mint = zk_stitched.clone();
        let dup_cap = ShardCapability { cap_id: 999, state_val: 0xDEAD_BEEF };
        double_mint.external_egress.push(dup_cap);
        double_mint.external_egress.push(dup_cap);
        assert!(matches!(
            MegacircuitSharder::verify_stitched(&env_root, &double_mint),
            Err(DagPcdError::BoundaryProductMismatch { .. })
        ));

        // Tooth 4: Tampered tree-folded `PublicMatrixFoldProof` round rejected cleanly (zero linear-guard drop panic!).
        let mut bad_fold = tree_stitched.clone();
        bad_fold.tree_fold_levels[0][0].fold_proof.folded_val ^= BinExt::ONE;
        assert!(matches!(
            MegacircuitSharder::verify_stitched(&env_root, &bad_fold),
            Err(DagPcdError::CarriedMatrix(_))
        ));

        // Review-05 #2 & #14 regressions: relabeling shard ingress/egress (`X -> Y` keeping length 1)
        // or downgrading profile under `verify_stitched_with_policy` is deterministically rejected!
        let mut relabeled = zk_stitched.clone();
        let fake_in = ShardCapability { cap_id: 777, state_val: 0xCAFE };
        let fake_out = ShardCapability { cap_id: 777, state_val: 0xBEEF };
        relabeled.shards[0].ingress = vec![fake_in];
        relabeled.shards[0].egress = vec![fake_out];
        relabeled.external_ingress[0] = fake_in;
        relabeled.external_egress[0] = fake_out;
        assert!(matches!(
            MegacircuitSharder::verify_stitched(&env_root, &relabeled),
            Err(DagPcdError::StatementMismatch(_))
        ));
        assert!(matches!(
            MegacircuitSharder::verify_stitched_with_policy(
                &env_root,
                Some(BinZkProfile::Standard128),
                None,
                &zk_stitched,
            ),
            Err(DagPcdError::StatementMismatch(_))
        ));
    }

    #[test]
    fn dag_pcd_reconvergent_diamond_cone_hiding_standard128_and_refusal_teeth() {
        let vk_domain = 0x4441_4750_4344_3031u64;
        let profile = BinZkProfile::Standard128;

        // Build a 4-node reconvergent diamond causal-cone DAG (`v0 -> {v1, v2} -> v3`) in hiding `Standard128` ZK!
        // v0: `m = 0` genesis leaf (`delta = 100`)
        let (cert0, open0) = DagPcdEngine::prove_node_zk(
            &DagPcdNode {
                vk_domain,
                parents: vec![],
                local_delta: 100,
                local_secret: [11, 22, 33, 44],
            },
            profile,
            [0x01; 32],
        )
        .unwrap();
        assert_eq!(open0.payload.epoch, 0);
        assert_eq!(open0.payload.cumulative_value, 100);

        // v1: `m = 1` left branch (`v0 -> v1`, `delta = 50`)
        let (cert1, open1) = DagPcdEngine::prove_node_zk(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert0, &open0)],
                local_delta: 50,
                local_secret: [55, 66, 77, 88],
            },
            profile,
            [0x02; 32],
        )
        .unwrap();
        assert_eq!(open1.payload.epoch, 1);
        assert_eq!(open1.payload.cumulative_value, 150);

        // v2: `m = 1` right branch (`v0 -> v2`, `delta = 75`)
        let (cert2, open2) = DagPcdEngine::prove_node_zk(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert0, &open0)],
                local_delta: 75,
                local_secret: [99, 111, 222, 333],
            },
            profile,
            [0x03; 32],
        )
        .unwrap();
        assert_eq!(open2.payload.epoch, 1);
        assert_eq!(open2.payload.cumulative_value, 175);

        // v3: `m = 2` reconvergent diamond merge (`{v1, v2} -> v3`, `delta = 25`)
        let (cert3, open3) = DagPcdEngine::prove_node_zk(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert1, &open1), (&cert2, &open2)],
                local_delta: 25,
                local_secret: [444, 555, 666, 777],
            },
            profile,
            [0x04; 32],
        )
        .unwrap();
        assert_eq!(open3.payload.epoch, 2);
        assert_eq!(open3.payload.cumulative_value, 150 + 175 + 25);

        // 1. Succinct O(1) root verification of `cert3` WITHOUT global DAG replay!
        DagPcdEngine::verify_node(vk_domain, profile, BinTarget::Classical128, None, &cert3).unwrap();

        // 2. Full linked frontier verification across the reconvergent diamond `0 -> {1, 2} -> 3`.
        let nodes = vec![cert0.clone(), cert1.clone(), cert2.clone(), cert3.clone()];
        let edges = vec![vec![], vec![0], vec![0], vec![1, 2]];
        DagPcdEngine::verify_linked_dag_frontier(
            vk_domain,
            profile,
            BinTarget::Classical128,
            None,
            &nodes,
            &edges,
        )
        .unwrap();

        // The path sum is 350. Partition the 100 origin units 60/40, then add
        // 50 on the left, 75 on the right and 25 at the merge to recover 250.
        let allocations = BTreeMap::from([
            (cert0.export_bus_port.commit, DagPcdAllocation { local_delta: 100, incoming: &[] }),
            (cert1.export_bus_port.commit, DagPcdAllocation { local_delta: 50, incoming: &[60] }),
            (cert2.export_bus_port.commit, DagPcdAllocation { local_delta: 75, incoming: &[40] }),
            (cert3.export_bus_port.commit, DagPcdAllocation { local_delta: 25, incoming: &[110, 115] }),
        ]);
        let account = |plan: &BTreeMap<BinDigest, DagPcdAllocation<'_>>| {
            DagPcdEngine::account_verified_frontier(&nodes, &edges, &[&open0, &open1, &open2, &open3], plan)
        };
        assert_eq!(account(&allocations), Ok(250));
        let mut duplicated = allocations.clone();
        duplicated.get_mut(&cert1.export_bus_port.commit).unwrap().incoming = &[100];
        duplicated.get_mut(&cert2.export_bus_port.commit).unwrap().incoming = &[100];
        duplicated.get_mut(&cert3.export_bus_port.commit).unwrap().incoming = &[150, 175];
        assert_eq!(account(&duplicated), Err(DagPcdError::ComplianceTrap("resource allocation exceeds available units")));
        let mut stranded = allocations.clone();
        stranded.get_mut(&cert3.export_bus_port.commit).unwrap().incoming = &[110, 114];
        assert_eq!(account(&stranded), Err(DagPcdError::ComplianceTrap("resource partition leaves an unclosed branch")));
        let mut wrong_delta = allocations.clone();
        wrong_delta.get_mut(&cert3.export_bus_port.commit).unwrap().local_delta = 26;
        assert_eq!(account(&wrong_delta), Err(DagPcdError::StatementMismatch("unauthorized resource delta")));
        assert!(DagPcdEngine::account_verified_frontier(
            &nodes, &edges, &[&open0, &open2, &open1, &open3], &allocations,
        ).is_err());

        // Tooth 1: Forged parent payload opening (`cumulative_value + 1`) rejected against parent's `DRGLINK/BUS/v1` commitment!
        let mut forged_open1 = open1.clone();
        forged_open1.payload.cumulative_value += 1;
        assert!(matches!(
            DagPcdEngine::prove_node_zk(
                &DagPcdNode {
                    vk_domain,
                    parents: vec![(&cert1, &forged_open1), (&cert2, &open2)],
                    local_delta: 25,
                    local_secret: [1, 2, 3, 4],
                },
                profile,
                [0x05; 32],
            ),
            Err(DagPcdError::BusLinkMismatch(_))
        ));

        // Tooth 2: Swapping a parent certificate edge (`cert0` in place of `cert1`) in frontier rejected!
        let bad_edges = vec![vec![], vec![0], vec![0], vec![0, 2]];
        assert!(matches!(
            DagPcdEngine::verify_linked_dag_frontier(
                vk_domain,
                profile,
                BinTarget::Classical128,
                None,
                &nodes,
                &bad_edges,
            ),
            Err(DagPcdError::BusLinkMismatch(_))
        ));

        // Tooth 3: Non-topological / cyclic self-edge (`3 -> 3`) rejected!
        let mut self_loop_cert = cert3;
        self_loop_cert.parent_bus_ports = vec![self_loop_cert.export_bus_port.clone()];
        assert!(matches!(
            DagPcdEngine::verify_linked_dag_frontier(
                vk_domain,
                profile,
                BinTarget::Classical128,
                None,
                &[self_loop_cert],
                &[vec![0]],
            ),
            Err(DagPcdError::BusLinkMismatch(_))
        ));
    }

    /// Certified `+20`-bit QROM headroom (`Qrom148`) across `M <= 2^20 = 1,048,576`-node `DagPcd`
    /// causal cones: verifies `qrom_bits >= 148.0`, executes a full 4-node reconvergent diamond
    /// `DagPcd` proof (`v0 -> {v1, v2} -> v3`) under `DagPcdSecurityBudget::ZERO_LOSS_128_1M`,
    /// and rejects zero-headroom (`Standard128`) downgrade proofs!
    #[test]
    fn dag_pcd_qrom148_headroom_2pow20_diamond_and_downgrade_refusal() {
        let budget = DagPcdSecurityBudget {
            target_bits: 128,
            max_log2_cone_nodes: 20,
        };
        assert_eq!(budget, DagPcdSecurityBudget::ZERO_LOSS_128_1M);
        assert_eq!(budget.required_node_qrom_bits(), 148);
        assert_eq!(budget.max_cone_nodes(), Some(1 << 20));
        assert_eq!(budget.node_target().unwrap(), BinTarget::Qrom148);
        assert_eq!(budget.node_zk_profile().unwrap(), BinZkProfile::Qrom148);

        // Certified per-node QROM security >= 148.0 bits => >= 128.0 bits after 2^20 union bound!
        for bv in [20usize, 21, 22, 24] {
            let params = budget.certified_pcs_params(bv).unwrap();
            assert_eq!(params.target, BinTarget::Qrom148);
            assert!(
                params.qrom_bits >= 128.0 + budget.max_log2_cone_nodes as f64,
                "bv={bv}: qrom_bits={} < 148.0",
                params.qrom_bits
            );
            assert!(params.qrom_bits - (budget.max_log2_cone_nodes as f64) >= 128.0);
        }

        // Execute an actual 4-node reconvergent diamond `DagPcd` (`0 -> {1, 2} -> 3`) under `Qrom148`!
        let vk_domain = 0x5152_4F4D_3134_3830u64;
        let (cert0, open0) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain,
                parents: vec![],
                local_delta: 40,
                local_secret: [1, 2, 3, 4],
            },
            budget,
            [0x31; 32],
        )
        .unwrap();
        let (cert1, open1) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert0, &open0)],
                local_delta: 20,
                local_secret: [5, 6, 7, 8],
            },
            budget,
            [0x32; 32],
        )
        .unwrap();
        let (cert2, open2) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert0, &open0)],
                local_delta: 30,
                local_secret: [9, 10, 11, 12],
            },
            budget,
            [0x33; 32],
        )
        .unwrap();

        // An accepted Bushel write between fork and merge changes neither parent port.
        #[cfg(feature = "full")]
        let (host, prior_head) = {
            use crate::bushel_host::*;
            struct TestFloor;
            impl FloorChecker for TestFloor {
                fn check(&self, _: &Digest50, floor: &Digest50, cert: &[u8]) -> bool {
                    cert == floor
                }
            }
            let mut keys = MacKeyring::new();
            keys.enroll(10, [7; 32]);
            let class = MetaState {
                vk: table_digest(&[]),
                floor_spec: [3; 50],
                controller: 10,
                default_domain: Some(OrderingDomain::LocalPeer),
                min_conservation_grade: CertGrade::ImmediateZk,
                transfer_hook: None,
                method_table: vec![],
                layout: [1; 50],
                layout_epoch: 0,
                ratchet_min_drop: None,
                current_measure: 0,
            };
            let mut host = BushelHost::new(
                keys.clone(), TestFloor, class.clone(), AnchorView { root_era: 0, now_era: 0 },
            );
            let prior_head = host.log_head();
            let mut register = SignedCall {
                caller: 10, root: 10, authority: CallAuthority::Chain(vec![]),
                evidence: CallEvidence::default(), bushel_id: META_BUSHEL_ID,
                instance_id: 7, seq: 0, tag: vec![],
                op: HostOp::Register { genesis: class, cert: vec![3; 50] },
            };
            register.tag = keys.tag(10, &host.signing_message(&register.message())).unwrap();
            assert!(host.register_bushel(&register).unwrap().accepted().is_some());
            assert!(host.verify_log());
            assert_ne!(prior_head, host.log_head());
            (host, prior_head)
        };

        let (cert3, open3) = DagPcdEngine::prove_node_zk_with_budget(
            &DagPcdNode {
                vk_domain,
                parents: vec![(&cert1, &open1), (&cert2, &open2)],
                local_delta: 10,
                local_secret: [13, 14, 15, 16],
            },
            budget,
            [0x34; 32],
        )
        .unwrap();

        assert_eq!(open3.payload.epoch, 2);
        assert_eq!(open3.payload.cumulative_value, 60 + 70 + 10);
        assert!(matches!(
            cert3.carrier,
            DagPcdCarrier::SemVmZk { profile: BinZkProfile::Qrom148, .. }
        ));

        // 1. Succinct root verification under `budget` (`Qrom148`).
        DagPcdEngine::verify_node_with_budget(vk_domain, budget, None, &cert3).unwrap();

        // 2. Full linked diamond frontier verification under `budget` (`Qrom148`).
        let nodes = vec![cert0, cert1, cert2, cert3.clone()];
        let edges = vec![vec![], vec![0], vec![0], vec![1, 2]];
        // Only the left branch receives the genesis units. The right branch
        // depends on the same certificate and receives zero genesis units.
        let allocations = BTreeMap::from([
            (nodes[0].export_bus_port.commit, DagPcdAllocation { local_delta: 40, incoming: &[] }),
            (nodes[1].export_bus_port.commit, DagPcdAllocation { local_delta: 20, incoming: &[40] }),
            (nodes[2].export_bus_port.commit, DagPcdAllocation { local_delta: 30, incoming: &[0] }),
            (nodes[3].export_bus_port.commit, DagPcdAllocation { local_delta: 10, incoming: &[60, 30] }),
        ]);
        let openings = [&open0, &open1, &open2, &open3];
        #[cfg(feature = "full")]
        {
            let current = DagPcdBushelCut {
                vk_domain, sink: cert3.export_bus_port.commit, units: 100,
                host_id: *host.host_id(), journal_head: host.log_head(),
            };
            let check = |cut: DagPcdBushelCut| {
                cut.verify_current(&host, budget, &nodes, &edges, &openings, &allocations)
            };
            assert_eq!(check(current), Ok(100));
            let stale = DagPcdBushelCut { journal_head: prior_head, ..current };
            assert_ne!(current.digest(), stale.digest());
            assert_eq!(check(stale), Err(DagPcdError::StatementMismatch("Bushel journal checkpoint mismatch")));
            assert!(check(DagPcdBushelCut { sink: nodes[1].export_bus_port.commit, ..current }).is_err());
            assert!(check(DagPcdBushelCut { host_id: [42; 32], ..current }).is_err());
        }
        #[cfg(not(feature = "full"))]
        assert_eq!(DagPcdEngine::verify_resource_frontier_with_budget(
            vk_domain, budget, &nodes, &edges, &openings, &allocations,
        ), Ok(100));

        // Tooth 1: A zero-headroom `Standard128` node proof is REFUSED under the `2^20`-cone budget!
        let (std_cert0, _) = DagPcdEngine::prove_node_zk(
            &DagPcdNode {
                vk_domain,
                parents: vec![],
                local_delta: 40,
                local_secret: [1, 2, 3, 4],
            },
            BinZkProfile::Standard128,
            [0x35; 32],
        )
        .unwrap();
        assert!(matches!(
            DagPcdEngine::verify_node_with_budget(vk_domain, budget, None, &std_cert0),
            Err(DagPcdError::StatementMismatch(_))
        ));

        // Tooth 2: Verifying a `Qrom148` proof under `Standard128` (zero-headroom profile) is REFUSED!
        assert!(matches!(
            DagPcdEngine::verify_node(vk_domain, BinZkProfile::Standard128, BinTarget::Qrom128, None, &cert3),
            Err(DagPcdError::StatementMismatch(_))
        ));

        // Tooth 3: A cone budget exceeding `148` QROM bits (`128 + 25 = 153`) fails closed!
        let oversized = DagPcdSecurityBudget::new(128, 25);
        assert!(matches!(
            oversized.node_target(),
            Err(DagPcdError::SecurityBudgetUnsupported { required_qrom_bits: 153 })
        ));
    }
}
