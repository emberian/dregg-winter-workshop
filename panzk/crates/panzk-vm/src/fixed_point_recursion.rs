//! A fixed-point book over child `SemVmZkProof`s: transcripts, plans and matrix claims in the book, openings outside it
//! (`PanZk.Zkvm.FixedPointSemVmVerifier` -> `fixed_point_semvm_verifier.sembook`).
//!
//! Moves multi-coprocessor word-duplex Fiat–Shamir transcript orchestration, `UniformPlan` shape &
//! hiding validation (`J == 16`, `2^pad_bits - queries >= 5`, `check_shape(1, queries)`, and
//! `Qrom148` `[CDHZ25]` headroom), child `SemVmStatement` & `BinPcs` opening statement digest
//! reconstruction, salted 48-byte `DRGLINK/BUS/v1` `vpBook` port linking, and `CarriedMatrixClaim`
//! RLC folding **single-source into Lean 4 `SemDsl`** — producing **one** hiding `Qrom148`
//! [`SemVmZkProof`] whose public statement has constant fixed arity independent of recursion depth.
//!
//! **What a receipt does not prove.** The prover checks its children's openings and their Twist proofs in its own process before
//! the book runs, and derives the ragged side queries there. A receiver of the receipt alone cannot tell whether it did. The book
//! that checks an opening in the guest is loaded in tests only (`inline_pcs_dir`). So a receipt is evidence between parties who
//! trust the prover for that, and nothing settles by one; no theorem says what an accepted receipt implies.

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinExt, BinTarget, BinTranscript, BinZkProfile, GF2_64};
use dsig_field::duplex::{DuplexTap, duplex_tap_cursor, with_duplex_tap};
use dsig_field::keccak::{DOMAIN_SEM_STATEMENT, turboshake256};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::carried_public::{
    CarriedMatrixAccumulator, CarriedMatrixError, KeccakIotaOracle,
    KeccakThetaRhoPiOracle, PublicMatrixClaim, PublicMatrixKind,
    PublicMatrixOracle, WordSystemConstOracle, WordSystemWiringOracle,
    prove_fold_public_matrix_claims,
};
use dsig_slab::hidden::{Coprocessor, run_coprocessor_verifier};
use dsig_slab::twist::{UmemTurnProof, params as twist_params, segments as twist_segments, UmemTwistCo};
use dsig_twist::{Init, TwistParams, UmemBoundaryClaims};

use crate::dag_pcd::{DagPcdError, DagPcdSecurityBudget, FoldedMatrixGroupSummary};
use crate::sem_vm::{
    ExtractedChildZkTrace, ExtractedCoprocessorStep, SemChannelPort, SemChannelSpec, SemOutcome,
    SemVmError, SemVmProgram, SemVmStatement, SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};
use crate::sem_vm::pcs_advice::PcsAdviceSelection;
use crate::zolean::{BusPortDir, ZoleanBusPort, ZoleanBusWitness};
use crate::{drglink_bus_commit48, fresh_zk_seed, ts12};

#[path = "fp_checkpoint.rs"]
pub mod checkpoint;
#[path = "fp_leaf_source.rs"]
mod fp_leaf_source;
pub use fp_leaf_source::registered_leaf_files;

/// Receiver's ordered commitment to successful SemVM claims. Retain this
/// independently of the receipt. It does not authorize a state transition.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StatementHead {
    count: u32,
    digest: [u64; 4],
}

impl StatementHead {
    pub fn count(self) -> u32 { self.count }
    pub fn digest(self) -> [u64; 4] { self.digest }

    /// Begin a journal or extend a previously pinned head. Every digest
    /// commits to the actual program, sponge, statement and trace shape.
    pub fn extend(
        previous: Option<Self>,
        program: &SemVmProgram,
        statement: &SemVmStatement,
        shape: &crate::sem_vm::SemTraceShape,
    ) -> Result<Self, SemVmError> {
        let y = program.statement_commitment(statement, shape)?;
        let Some(prior) = previous else { return Ok(Self { count: 1, digest: y }); };
        let count = prior.count.checked_add(1)
            .ok_or_else(|| SemVmError::InvalidStatement("statement count exhausted".into()))?;
        let x = prior.digest;
        Ok(Self { count, digest: ts12([x[0],x[1],x[2],x[3],y[0],y[1],y[2],y[3]]) })
    }

    pub fn to_bytes(self) -> [u8; 36] {
        let mut bytes = [0; 36];
        bytes[..4].copy_from_slice(&self.count.to_le_bytes());
        for (chunk, word) in bytes[4..].chunks_exact_mut(8).zip(self.digest) {
            chunk.copy_from_slice(&word.to_le_bytes());
        }
        bytes
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let bytes: &[u8; 36] = bytes.try_into().ok()?;
        let count = u32::from_le_bytes(bytes[..4].try_into().ok()?);
        let digest = core::array::from_fn(|i| u64::from_le_bytes(bytes[4 + 8*i..12 + 8*i].try_into().unwrap()));
        (count != 0).then_some(Self { count, digest })
    }
}

/// Single-source Lean-emitted `fixed_point_semvm_verifier.sembook`
/// (`PanZk.Zkvm.FixedPointSemVmVerifier.fixedPointSemVmVerifierBook`).
pub const FIXED_POINT_SEMVM_VERIFIER_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/sem_vm/fixed_point_semvm_verifier.sembook");

/// Domain constant `"SEMFPVK1"`, Lean `PanZk.Zkvm.FixedPointSemVmVerifier.domFpVk` ([`lean_ties`]).
pub const DOM_FP_VK: u64 = u64::from_le_bytes(*b"SEMFPVK1");
/// Domain constant `"SEMFPST1"`, Lean `PanZk.Zkvm.FixedPointSemVmVerifier.domFpSettled`.
pub const DOM_FP_SETTLED: u64 = u64::from_le_bytes(*b"SEMFPST1");
/// `DRGLINK/BUS/v1` schema `"FPVPBUS1"` linking reconstructed `BinPcs` opening digests to `vpBook`
/// (Lean `schemaFpVpBus`).
pub const SCHEMA_FP_VP_BUS: u64 = u64::from_le_bytes(*b"FPVPBUS1");

fn digest48_to_words(d: &BinDigest) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().unwrap()))
}

fn ext_to_words(e: BinExt) -> [u64; 5] {
    e.0.map(|l| l.0)
}

fn words_to_ext(w: [u64; 5]) -> BinExt {
    BinExt(w.map(GF2_64))
}

fn ts256_words(words: &[u64], domain: u8) -> [u64; 4] {
    let bytes: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
    let mut out = [0u8; 32];
    turboshake256(&bytes, domain, &mut out);
    core::array::from_fn(|i| u64::from_le_bytes(out[8 * i..8 * i + 8].try_into().unwrap()))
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

fn sample_salt4(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u64; 4], DagPcdError> {
    let seed = fresh_zk_seed(domain, caller_entropy).map_err(|e| DagPcdError::Entropy(e.to_string()))?;
    let mut rng = XofRng::from_seed(seed);
    Ok(core::array::from_fn(|_| rng.next_u64()))
}

/// Pack `(target_bits, max_log2_cone_nodes, req_profile_id, req_target_tag)` matching `fpEntrySrc`.
pub fn encode_budget_word(budget: DagPcdSecurityBudget) -> Result<(u64, BinZkProfile, BinTarget), DagPcdError> {
    let profile = budget.node_zk_profile()?;
    let target = budget.node_target()?;
    let bw = (budget.target_bits as u64)
        | ((budget.max_log2_cone_nodes as u64) << 16)
        | ((profile.id() as u64) << 32)
        | ((target.transcript_tag() as u64) << 40);
    Ok((bw, profile, target))
}

/// Compute `vkPair` (`4` words) binding `(self_book_digest, leaf_book_digest, budget_word)`.
pub fn fixed_point_vk_pair(
    self_book_digest: &BinDigest,
    leaf_book_digest: &BinDigest,
    budget_word: u64,
) -> [u64; 4] {
    let sb = digest48_to_words(self_book_digest);
    let lb = digest48_to_words(leaf_book_digest);
    let sv = ts12([DOM_FP_VK, budget_word, sb[0], sb[1], sb[2], sb[3], sb[4], sb[5]]);
    let lv = ts12([DOM_FP_VK ^ 1, budget_word, lb[0], lb[1], lb[2], lb[3], lb[4], lb[5]]);
    ts12([sv[0], sv[1], sv[2], sv[3], lv[0], lv[1], lv[2], lv[3]])
}

/// Deterministic 32-byte (`4`-word) accumulator of folded root `PublicMatrixClaim` groups,
/// matching `fpGroupLoopSrc` (Region 9 of `fixed_point_semvm_verifier.sembook`).
pub fn compute_matrix_groups_digest(groups: &[FoldedMatrixGroupSummary]) -> [u64; 4] {
    let mut group_acc = [0u64; 4];
    for g in groups {
        let mut rstar_acc = [0u64; 4];
        for (j, coord) in g.root_claim.point.iter().enumerate() {
            let mut rm = Vec::with_capacity(10);
            rm.extend_from_slice(&rstar_acc);
            rm.push(j as u64);
            rm.extend_from_slice(&ext_to_words(*coord));
            rstar_acc = ts256_words(&rm, DOMAIN_SEM_STATEMENT);
        }
        let mid_w = digest48_to_words(&g.root_claim.matrix_id);
        let kt = kind_tag_words(&g.root_claim.kind);
        let mut gm = Vec::with_capacity(25);
        gm.extend_from_slice(&group_acc);
        gm.extend_from_slice(&mid_w);
        gm.extend_from_slice(&[
            kt.len() as u64,
            kt.first().copied().unwrap_or(0),
            kt.get(1).copied().unwrap_or(0),
            kt.get(2).copied().unwrap_or(0),
            g.root_claim.point.len() as u64,
            g.num_source_claims as u64,
        ]);
        gm.extend_from_slice(&rstar_acc);
        gm.extend_from_slice(&ext_to_words(g.root_claim.claimed_val));
        group_acc = ts256_words(&gm, DOMAIN_SEM_STATEMENT);
    }
    group_acc
}

/// Constant-arity fixed-point `settled_root` (`4` words) matching `fpSettledRootAlSP` bit-for-bit.
pub fn fixed_point_settled_root(
    self_book_digest: &BinDigest,
    leaf_book_digest: &BinDigest,
    budget: DagPcdSecurityBudget,
    pre_state: [u64; 4],
    post_state: [u64; 4],
    vp_bus_commit48: &BinDigest,
    matrix_acc: [u64; 4],
    steps: u64,
) -> Result<[u64; 4], DagPcdError> {
    let (bw, _, _) = encode_budget_word(budget)?;
    let vk_pair = fixed_point_vk_pair(self_book_digest, leaf_book_digest, bw);
    let frontier = ts12([
        pre_state[0], pre_state[1], pre_state[2], pre_state[3],
        post_state[0], post_state[1], post_state[2], post_state[3],
    ]);
    let vb = digest48_to_words(vp_bus_commit48);
    let bus_dig = ts12([DOM_FP_SETTLED ^ steps, bw, vb[0], vb[1], vb[2], vb[3], vb[4], vb[5]]);
    let m1 = ts12([
        vk_pair[0], vk_pair[1], vk_pair[2], vk_pair[3],
        frontier[0], frontier[1], frontier[2], frontier[3],
    ]);
    let m2 = ts12([
        m1[0], m1[1], m1[2], m1[3],
        matrix_acc[0], matrix_acc[1], matrix_acc[2], matrix_acc[3],
    ]);
    Ok(ts12([
        m2[0], m2[1], m2[2], m2[3],
        bus_dig[0], bus_dig[1], bus_dig[2], bus_dig[3],
    ]))
}

// One test process registers exactly one fixed-point verifier book. The
// consumer independently selects the same book before reading any receipt.
#[cfg(test)]
fn inline_pcs_dir() -> Option<&'static std::path::Path> {
    static DIR: OnceLock<Option<std::path::PathBuf>> = OnceLock::new();
    DIR.get_or_init(|| std::env::var_os("DWW_FP_PCS_INLINE").map(std::path::PathBuf::from)).as_deref()
}

/// Cached Lean-emitted `fixed_point_semvm_verifier` program with its zero-column `ChannelCo`
/// conserving verified child opening tokens from `fp_child_plan_row` (Region 3) to
/// `fp_vp_token_sink` (Region 7).
pub fn fixed_point_semvm_verifier_program() -> Result<&'static SemVmProgram, SemVmError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let book = FIXED_POINT_SEMVM_VERIFIER_SEMBOOK;
    #[cfg(test)]
    let experimental = inline_pcs_dir().map(|dir| std::fs::read(dir.join("fp_with_leaf.sembook")))
        .transpose().map_err(|e| SemVmError::InvalidProgram(format!("inline PCS book: {e}")))?;
    #[cfg(test)]
    let book = experimental.as_deref().unwrap_or(book);
    let base = SemVmProgram::from_lean_book_bytes(book)?;
    #[cfg(test)]
    if experimental.is_some() && !matches!(base.name(),
        "fixed_point_with_leaf_opening" | "fixed_point_with_both_openings"
        | "fixed_point_with_upgrade_opening" | "fixed_point_with_hol_pair" | "fixed_point_statement_journal"
        | "fixed_point_with_parallel_opening"
    ) {
        return Err(SemVmError::InvalidProgram("unexpected inline verifier book".into()));
    }
    let wired = attach_fixed_point_channel(base)?;
    Ok(PROG.get_or_init(|| wired))
}

/// Receiver-selected recursive verifier. The book digest enters every
/// settled root. PCS plan files are prover advice only; the book verifies
/// their emitted witness against its own fixed statement and transcript.
pub struct FixedPointRegistration {
    program: SemVmProgram,
    advice: Option<PcsAdviceSelection>,
}

impl FixedPointRegistration {
    pub fn from_book(
        book_bytes: &[u8],
        expected_digest: &BinDigest,
        advice_dir: Option<std::path::PathBuf>,
    ) -> Result<Self, SemVmError> {
        let base = SemVmProgram::from_lean_book_bytes(book_bytes)?;
        if base.book_digest() != expected_digest {
            return Err(SemVmError::InvalidProgram("receiver-pinned recursive book digest mismatch".into()));
        }
        if base.name() == "fixed_point_with_parallel_opening" {
            return Err(SemVmError::InvalidProgram("parallel book requires leaf source registration".into()));
        }
        if advice_dir.is_some() && base.name() != "fixed_point_with_parallel_opening" {
            return Err(SemVmError::InvalidProgram("opening advice for the wrong recursive book".into()));
        }
        let advice = advice_dir.as_deref().map(PcsAdviceSelection::registered).transpose()?;
        Ok(Self { program: attach_fixed_point_channel(base)?, advice })
    }

    /// Register the parallel book together with the receiver's source table.
    /// The table is checked against the selected leaf program before the key
    /// is used; the emitted book digest pins the same table in its relation.
    pub fn from_parallel_book(
        book_bytes: &[u8],
        expected_digest: &BinDigest,
        advice_dir: Option<std::path::PathBuf>,
        leaf_program: &SemVmProgram,
        source_table: &[u8],
    ) -> Result<Self, SemVmError> {
        fp_leaf_source::check_receiver_source_table(leaf_program, source_table)?;
        let base = SemVmProgram::from_lean_book_bytes(book_bytes)?;
        if base.name() != "fixed_point_with_parallel_opening"
            || base.book_digest() != expected_digest {
            return Err(SemVmError::InvalidProgram("receiver-pinned parallel book mismatch".into()));
        }
        let advice = advice_dir.as_deref().map(PcsAdviceSelection::registered).transpose()?;
        Ok(Self { program: attach_fixed_point_channel(base)?, advice })
    }

    pub fn program(&self) -> &SemVmProgram { &self.program }
}

/// Add the verifier's opening token channel to its compiled regions.
/// This also lets a capacity probe reproduce a registration without
/// changing the cached verifier or its independently pinned book.
pub fn attach_fixed_point_channel(base: SemVmProgram) -> Result<SemVmProgram, SemVmError> {
    let r3 = base.regions().get(3).filter(|r| r.name == "fp_child_plan_row")
        .ok_or_else(|| SemVmError::InvalidProgram("missing fp_child_plan_row".into()))?;
    let r7 = base.regions().get(7).filter(|r| r.name == "fp_vp_token_sink")
        .ok_or_else(|| SemVmError::InvalidProgram("missing fp_vp_token_sink".into()))?;
    let zero_carry_port = r3
        .exec_ports
        .iter()
        .find(|p| p.val_words.len() == 8)
        .ok_or_else(|| SemVmError::InvalidProgram("missing fp_vp_token_sink exec port in Region 3".into()))?;
    let emit_port = SemChannelPort {
        region: 3,
        en_word: zero_carry_port.en_word,
        tuple_words: vec![zero_carry_port.val_words[2], zero_carry_port.val_words[3]],
    };
    let recv_port = SemChannelPort::region_header_cap(7, r7);
    base.with_channel(SemChannelSpec {
        name: "fixed_point_vp_opening_token_channel".into(),
        emit: vec![emit_port],
        recv: vec![recv_port],
    })
}

/// Optional companion hiding `UmemTwistCo` (`Twist` coprocessor, `familyTag = 10`) turn proof
/// verified in-circuit alongside a child leaf `SemVmZkProof`.
#[derive(Clone, Debug)]
pub struct ChildTwistTurnInput<'a> {
    pub log_k: usize,
    pub log_t: usize,
    pub turn_idx: usize,
    pub turn_proof: &'a UmemTurnProof,
}

/// Child proof input to [`ClosedFixedPointRecursiveProver::prove_step_zk`]: either a base leaf
/// `SemVmZkProof` (with optional `UmemTwistCo` `Twist` turn proof) or a previously produced
/// recursive [`ClosedFixedPointProof`] (`self_book_digest` self-verification at depth `d >= 2`!).
#[derive(Clone, Debug)]
pub enum FixedPointChildInput<'a> {
    Leaf {
        program: &'a SemVmProgram,
        statement: &'a SemVmStatement,
        zk_proof: &'a SemVmZkProof,
        pre_state: [u64; 4],
        post_state: [u64; 4],
        vp_settled_root: Option<[u64; 4]>,
        twist_turn: Option<ChildTwistTurnInput<'a>>,
    },
    Recursive {
        child_fixed_point: &'a ClosedFixedPointProof,
        vp_settled_root: Option<[u64; 4]>,
    },
}

/// Constant-arity closed fixed-point proof produced by [`ClosedFixedPointRecursiveProver`]:
/// **one** hiding `Qrom148` (or budget-certified) [`SemVmZkProof`] of
/// `fixed_point_semvm_verifier.sembook` whose public statement size is completely independent of
/// recursion depth `d` or fan-in `K`.
#[derive(Clone, Debug)]
pub struct ClosedFixedPointProof {
    /// Zero denotes a parallel frontier. Positive values count linked transitions.
    pub steps: u64,
    pub budget: DagPcdSecurityBudget,
    pub leaf_book_digest: BinDigest,
    pub pre_state: [u64; 4],
    pub post_state: [u64; 4],
    pub vp_link_bus_port: ZoleanBusPort,
    pub root_matrix_claims: Vec<FoldedMatrixGroupSummary>,
    pub statement: SemVmStatement,
    pub zk_proof: SemVmZkProof,
}

/// Private `DRGLINK/BUS/v1` `vpBook` port opening accompanying [`ClosedFixedPointProof`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClosedFixedPointVpOpening {
    pub vp_opening_acc: [u64; 4],
    pub vp_export_salt: [u64; 4],
}

impl ClosedFixedPointVpOpening {
    pub fn to_public_port(&self) -> ZoleanBusPort {
        ZoleanBusWitness {
            direction: BusPortDir::Export,
            schema: SCHEMA_FP_VP_BUS,
            payload_words: self.vp_opening_acc,
            salt: self.vp_export_salt,
        }
        .to_public()
    }
}

struct ExtractedTwistTrace {
    step: ExtractedCoprocessorStep,
    a_num_masks_off: usize,
    a_bit_vars_off: usize,
}

fn extract_twist_turn_trace(
    inp: &ChildTwistTurnInput<'_>,
    profile: BinZkProfile,
) -> Result<ExtractedTwistTrace, DagPcdError> {
    let tp: TwistParams = twist_params(inp.log_k, inp.log_t)
        .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("twist params: {e:?}"))))?;
    let segs: Vec<(String, usize)> = twist_segments(&tp)
        .iter()
        .map(|(s, v)| (format!("ram/{s}"), *v))
        .collect();
    let seg_refs: Vec<(&str, usize)> = segs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&seg_refs)
        .map_err(|e| DagPcdError::SemVm(SemVmError::Layout(format!("twist layout: {e:?}"))))?;
    let turn = inp.turn_proof;
    if turn.twist.final_root != turn.boundary.final_root {
        return Err(DagPcdError::StatementMismatch("Twist turn final_root mismatch"));
    }
    let expected_claims = UmemBoundaryClaims {
        init: turn.twist.init_claim.clone(),
        final_mem: turn.twist.final_claim.clone(),
    };
    let co = UmemTwistCo::for_verifier(
        &layout,
        "ram",
        tp,
        Init::Committed(turn.boundary.init_root),
        turn.boundary.final_root,
        expected_claims,
    )
    .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("twist co: {e:?}"))))?;

    let hs = co.hidden_shape(&layout);
    let shapes = vec![hs.mask_shape()];
    let dsig_slab::zk::ZkSlabOpening::Uniform(opening) = &turn.opening;
    if opening.profile != profile {
        return Err(DagPcdError::StatementMismatch("Twist turn ZK profile mismatch"));
    }
    let target = dsig_slab::zk::uniform_target(profile);
    let cop_slots = hs.slots().max(1);
    let (uplan, reserved) = dsig_slab::zk::resolve_uniform_plan(&layout, cop_slots, target, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Chain))
        .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("twist plan: {e:?}"))))?;
    let num_masks = cop_slots + 2 * uplan.params.bit_vars;
    let cur_a = |tr: &BinTranscript| duplex_tap_cursor().0 + tr.pending_len();

    let mut t = BinTranscript::new(b"dsig-slab/umem-twist-turn/v2");
    t.absorb_word(b"turn-idx", inp.turn_idx as u64);
    turn.boundary.absorb(&mut t);

    let mut a_params_off = 0usize;
    let mut a_uniform_off = 0usize;
    let stmt_bytes = turn.boundary.to_bytes();
    let _bound = dsig_binfield::pcs::BoundStatement::bind_with(
        &uplan.params,
        &opening.commitment,
        &mut t,
        b"dsig-spine/zk/statement",
        b"dsig-spine/zk/roots",
        |tr| {
            tr.absorb_header(b"dsig-spine/zk/statement", b"dsig-spine/zk/pcs/uniform/v1");
            a_params_off = cur_a(tr);
        },
        |tr| {
            a_uniform_off = cur_a(tr);
            tr.absorb_words(
                b"dsig-spine/zk/statement",
                &[uplan.uniform_rows as u64, uplan.pad_bits as u64, num_masks as u64],
            );
            let mut shape_words = Vec::new();
            shape_words.push(shapes.len() as u64);
            for cop in &shapes {
                shape_words.push(cop.len() as u64);
                for degs in cop {
                    shape_words.push(degs.len() as u64);
                    for &d in degs {
                        shape_words.push(d as u64);
                    }
                }
            }
            tr.absorb_words(b"dsig-spine/zk/statement", &shape_words);
            tr.absorb_words(b"dsig-spine/zk/statement", &layout.descriptor_words());
            tr.absorb_header(b"dsig-spine/zk/statement", &stmt_bytes);
            tr.absorb_small(b"dsig-spine/zk/statement", &[profile.id()]);
        },
    );
    let a_run_off = cur_a(&t);
    t.absorb_word(b"dsig-spine/zk/coprocessor", 0);
    let (hid, mut sparse) = run_coprocessor_verifier(&co, &layout, &turn.twist.twist, 0, &mut t)
        .map_err(|e| DagPcdError::SemVm(SemVmError::Rejected {
            coprocessor: "twist".into(),
            reason: format!("{e:?}"),
        }))?;
    let (a_cross_off, seal_squeeze) = if hs.products > 0 {
        let (_, n_sq, _) = duplex_tap_cursor();
        (cur_a(&t) - 10 * hs.products, n_sq - 1)
    } else {
        (0, 0)
    };
    let (_reduced, batch_q) = dsig_slab::claim_batch::verify_claim_batch_hidden(
        &reserved,
        &hid,
        cop_slots,
        &opening.batch,
        &mut t,
    )
    .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("twist batch: {e:?}"))))?;
    if let Some(q) = batch_q {
        sparse.push(q);
    }
    if !sparse.is_empty() {
        let _lambda = t.challenge_ext();
    }
    t.align();
    Ok(ExtractedTwistTrace {
        step: ExtractedCoprocessorStep {
            family_tag: 10,
            sends: hs.sends,
            products: hs.products,
            a_run_off,
            a_cross_off,
            seal_squeeze,
        },
        a_num_masks_off: a_uniform_off + 2,
        a_bit_vars_off: a_params_off + 1,
    })
}

struct ChildArenaEntry {
    is_recursive: bool,
    steps: u64,
    trace: ExtractedChildZkTrace,
    commitment_root: BinDigest,
    certified_qrom_bits: u64,
    certified_rbr_bits: u64,
    vp_settled_root: Option<[u64; 4]>,
    pre_state: [u64; 4],
    post_state: [u64; 4],
    rec_vp_bus48: [u64; 6],
    source_counts: BTreeMap<BinDigest, usize>,
    twist_trace: Option<ExtractedTwistTrace>,
}

// One extension element plus one word for cell alignment. SemVM
// records squeeze indices, so the physical stride lives only here.
const DRAW_WORDS: usize = 6;

struct RecordedFpGroup {
    summary: FoldedMatrixGroupSummary,
    a_head_off: usize,
    alpha_cell: usize,
    a_fval_off: usize,
}

fn compute_certified_bits(params: &dsig_binfield::BinPcsParams) -> (u64, u64) {
    let qrom_f = params.qrom_bits;
    let rbr_f = params.rbr_bits;
    (qrom_f.floor() as u64, rbr_f.floor() as u64)
}

#[allow(clippy::too_many_arguments)]
fn build_fixed_point_arena(
    budget: DagPcdSecurityBudget,
    self_book: &BinDigest,
    leaf_book: &BinDigest,
    vp_export_salt: [u64; 4],
    vp_bus_commit48: &BinDigest,
    steps: u64,
    pre_state: [u64; 4],
    post_state: [u64; 4],
    settled_root: [u64; 4],
    tap: &DuplexTap,
    children: &[ChildArenaEntry],
    groups: &[RecordedFpGroup],
    leaf_sources: &[fp_leaf_source::LeafSourceDescriptor],
) -> Vec<u64> {
    let (_, profile, target) = encode_budget_word(budget).expect("validated budget");
    // Cells 0..25 (`52` words): fixed-point verifier header (`rootCell = 24`, words `48..52`).
    let mut arena = vec![0u64; 52];
    arena[16..22].copy_from_slice(&digest48_to_words(self_book));
    arena[22..28].copy_from_slice(&digest48_to_words(leaf_book));
    arena[28..32].copy_from_slice(&vp_export_salt);
    arena[32..38].copy_from_slice(&digest48_to_words(vp_bus_commit48));
    arena[38] = u64::from(steps != 0);
    arena[39] = steps;
    arena[40..44].copy_from_slice(&pre_state);
    arena[44..48].copy_from_slice(&post_state);
    arena[48..52].copy_from_slice(&settled_root);

    let alloc_even = |a: &mut Vec<u64>, ws: &[u64]| -> usize {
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

    // 1. Allocate aligned 25-word `DuplexState` snapshot cells per child (`13` cells = `26` words).
    let mut snap_by_call: BTreeMap<usize, usize> = BTreeMap::new();
    let mut child_snap_cells = Vec::with_capacity(children.len());
    for c in children {
        let mut sw = Vec::with_capacity(26);
        sw.extend_from_slice(&c.trace.aligned_duplex_state);
        // Sequential transcripts start with format/context and uniform
        // mode (ten words), then first squeeze after entry run + segment.
        let bounds = if steps != 0 {
            let start = c.trace.a_params_off.checked_sub(10).expect("SemVM prefix");
            start as u64 | (((c.trace.a_root_off + 8) as u64) << 32)
        } else {
            0
        };
        sw.push(bounds);
        let sc = alloc_even(&mut arena, &sw);
        snap_by_call.insert(c.trace.snapshot_call_idx, sc);
        child_snap_cells.push(sc);
    }

    // 2. One descriptor cell per child duplex call.
    // The low two bits are reset and squeeze, with length above them.
    let mut dup_words = Vec::with_capacity(2 * tap.calls.len());
    let mut locators = Vec::new();
    let absorbed_base = arena.len() + 2 * tap.calls.len();
    let mut draw_end = absorbed_base;
    for (idx, call) in tap.calls.iter().enumerate() {
        let snap = snap_by_call.get(&idx).copied().unwrap_or(0);
        dup_words.extend_from_slice(&[
            (call.blk_len as u64) << 2 | u64::from(call.is_squeeze) << 1 | u64::from(call.reset),
            snap as u64,
        ]);
        draw_end += call.blk_len;
        if call.is_squeeze {
            // Optional reset bit, call ordinal, then absolute end of the
            // absorbed interval. The matrix suffix derives its own schedule.
            locators.push((u64::from(call.reset) << 63) | ((idx as u64) << 32) | draw_end as u64);
        }
    }
    let p_duplex = alloc_even(&mut arena, &dup_words);

    // 3. Absorbed word stream `A` (`p_absorbed` = word offset) + 32-word guard tail.
    let p_abs_cell = alloc_even(&mut arena, &tap.absorbed);
    let p_absorbed = 2 * p_abs_cell;
    debug_assert_eq!(p_absorbed, absorbed_base);
    arena.extend([0u64; 32]);

    // 4. Only the first extension element of each squeeze has consumers.
    let mut sq_words = Vec::with_capacity(DRAW_WORDS * tap.squeezed.len().max(1));
    for (idx, s) in tap.squeezed.iter().enumerate() {
        sq_words.extend_from_slice(&s[..5]);
        sq_words.push(locators.get(idx).copied().unwrap_or(0));
    }
    if sq_words.is_empty() {
        sq_words.resize(DRAW_WORDS, 0);
    }
    let p_squeezed = alloc_even(&mut arena, &sq_words);

    // 5. Per-child `ClaimBatch` scalar inputs, opening message buffers, descriptors (`18` cells = `36` words),
    //    and flattened coprocessor steps (`5` cells = `10` words per coprocessor).
    let mut child_words = Vec::with_capacity(36 * children.len());
    let mut cop_words = Vec::new();
    let mut total_cops = 0usize;
    for (c, &snap_cell) in children.iter().zip(&child_snap_cells) {
        // The book derives the fixed-stride stream addresses and checks the
        // same rho in both the quadratic recurrence and UniformPlan point.
        let mut batch = [0; 12];
        batch[0] = c.trace.a_cb_start as u64;
        batch[1..6].copy_from_slice(&ext_to_words(c.trace.batch_weight));
        batch[6..11].copy_from_slice(&ext_to_words(c.trace.batch_offset_c));
        if let Some((digest, view)) = &c.trace.pcs_view {
            arena.resize(arena.len().next_multiple_of(4), 0);
            arena.extend(digest);
            batch[11] = alloc_even(&mut arena, view) as u64;
        }
        let batch_cell = alloc_even(&mut arena, &batch);

        let params_dig = crate::sem_vm::binpcs_params_digest(&c.trace.uniform_plan.params);
        let root_w = digest48_to_words(&c.commitment_root);
        let bv = c.trace.uniform_plan.params.bit_vars;
        #[cfg(test)]
        eprintln!("fp child recursive={} bit_vars={bv} fold_schedule={:?} queries={}",
            c.is_recursive, c.trace.uniform_plan.params.fold_schedule, c.trace.uniform_plan.params.queries);
        let mut open_msg = Vec::with_capacity(40 + 5 * bv);
        open_msg.extend_from_slice(&params_dig);
        open_msg.extend_from_slice(&c.trace.aligned_duplex_state);
        open_msg.extend_from_slice(&root_w);
        for e in &c.trace.code_point_rho {
            open_msg.extend_from_slice(&ext_to_words(*e));
        }
        open_msg.extend_from_slice(&ext_to_words(c.trace.batch_final_val));
        debug_assert_eq!(open_msg.len(), 40 + 5 * bv);
        let open_msg_cell = alloc_even(&mut arena, &open_msg);
        let open_msg_word_base = 2 * open_msg_cell;

        let f0 = c.trace.uniform_plan.f0() as u64;
        let multiples = (344 + 20 * f0).div_ceil(11);
        let child_cops = c.trace.coprocessors.len() + usize::from(c.twist_trace.is_some());
        total_cops += child_cops;

        let (vp_w, has_vp) = match c.vp_settled_root {
            Some(v) => (v, 1u64),
            None => ([0u64; 4], 0u64),
        };
        child_words.extend_from_slice(&[
            u64::from(c.is_recursive),
            c.trace.a_params_off as u64,
            c.trace.a_uniform_off as u64,
            c.trace.a_stmt_hdr_off as u64,
            c.trace.stmt_total_words as u64,
            c.trace.a_profile_off as u64,
            c.trace.a_root_off as u64,
            snap_cell as u64,
            c.trace.first_rho_squeeze as u64,
            c.trace.a_batch_final_val_off as u64,
            open_msg_word_base as u64,
            multiples,
            c.certified_qrom_bits,
            c.certified_rbr_bits,
            child_cops as u64,
            has_vp,
        ]);
        child_words.extend_from_slice(&vp_w);
        child_words.extend_from_slice(&c.pre_state);
        child_words.extend_from_slice(&c.post_state);
        child_words.extend_from_slice(&c.rec_vp_bus48);
        child_words.extend_from_slice(&[batch_cell as u64, c.steps]);

        let a_nm = (c.trace.a_uniform_off + 2) as u64;
        let a_bv = (c.trace.a_params_off + 1) as u64;
        let n_sem_cops = c.trace.coprocessors.len();
        for (k, step) in c.trace.coprocessors.iter().enumerate() {
            cop_words.extend_from_slice(&[
                u64::from(k == 0),
                u64::from(k + 1 == n_sem_cops),
                step.family_tag,
                step.sends as u64,
                step.products as u64,
                step.a_run_off as u64,
                step.a_cross_off as u64,
                step.seal_squeeze as u64,
                a_nm,
                a_bv,
            ]);
        }
        if let Some(tw) = &c.twist_trace {
            cop_words.extend_from_slice(&[
                1,
                1,
                tw.step.family_tag,
                tw.step.sends as u64,
                tw.step.products as u64,
                tw.step.a_run_off as u64,
                tw.step.a_cross_off as u64,
                tw.step.seal_squeeze as u64,
                tw.a_num_masks_off as u64,
                tw.a_bit_vars_off as u64,
            ]);
        }
    }
    let p_children = alloc_even(&mut arena, &child_words);
    let p_cops = alloc_even(&mut arena, &cop_words);

    // The book reads ID, kind arguments and dimensions from the absorbed
    // header. The point is the singleton claim or the strided round draws.
    // Each recursive source consumes exactly one (point, value) in the
    // group. Neighbours share a cursor, so the book checks a partition
    // without a variable-width multiplication or a copy of the claims.
    let recursive: Vec<_> = children.iter().filter(|c| c.is_recursive).collect();
    let mut grp_words = Vec::with_capacity(4 * groups.len());
    for g in groups {
        let mut off = 0;
        let mut grid = Vec::with_capacity(2 * (recursive.len() + 1));
        for c in &recursive {
            let count = c.source_counts.get(&g.summary.root_claim.matrix_id).copied().unwrap_or(0);
            grid.extend([off, count as u64]);
            if count != 0 {
                off += 5 * (g.summary.root_claim.point.len() as u64 + 1);
            }
        }
        grid.extend([off, 0]);
        let grid_cell = alloc_even(&mut arena, &grid);
        grp_words.extend_from_slice(&[
            g.a_head_off as u64,
            g.alpha_cell as u64,
            g.a_fval_off as u64,
            grid_cell as u64,
        ]);
    }
    let p_groups = alloc_even(&mut arena, &grp_words);

    // The next word after the fixed-stride group table is the leaf source
    // section. Its address follows from the group pointer and count. The
    // registered parallel book reads it in `fp_ragged_leaf_source`; the
    // other books ignore it.
    debug_assert_eq!(arena.len(), 2 * p_groups + 4 * groups.len());
    arena.extend_from_slice(&[
        leaf_sources.len() as u64,
        leaf_sources.iter().map(|d| d.words.len()).sum::<usize>() as u64,
    ]);
    for descriptor in leaf_sources {
        arena.extend_from_slice(&descriptor.words);
    }

    arena[0..16].copy_from_slice(&[
        budget.target_bits as u64,
        budget.max_log2_cone_nodes as u64,
        profile.id() as u64,
        target.transcript_tag() as u64,
        tap.calls.len() as u64,
        p_duplex as u64,
        p_absorbed as u64,
        p_squeezed as u64,
        children.len() as u64,
        p_children as u64,
        total_cops as u64,
        p_cops as u64,
        recursive.len() as u64,
        locators.len() as u64,
        groups.len() as u64,
        p_groups as u64,
    ]);
    arena.resize(arena.len() + 64, 0);
    arena
}

// Index once across all children. Some draws span several native blocks
// without absorbing another word, so several squeezes can share one end.
fn squeeze_ends(tap: &DuplexTap) -> Vec<usize> {
    let mut words = 0;
    tap.calls.iter().filter_map(|call| {
        words += call.blk_len;
        call.is_squeeze.then_some(words)
    }).collect()
}

// Follow the bound RaggedSimdWordAndCo transcript forward, matching every
// message and squeeze boundary. A schedule change must fail here rather than
// silently turning a different draw into a valid but unrelated matrix probe.
pub(super) fn ragged_points(
    tap: &DuplexTap,
    ends: &[usize],
    step: &ExtractedCoprocessorStep,
    proof: &dsig_slab::hidden::HiddenProof<dsig_slab::word_ops::RaggedSimdWordAndProof>,
) -> Result<(Vec<BinExt>, Vec<BinExt>, BinExt), DagPcdError> {
    let bad = || DagPcdError::StatementMismatch("invalid ragged matrix transcript");
    let ragged = proof.inner();
    // SemVM's regions batch is run 0. Its bound descriptor absorbs only the count
    // before tau and alpha, which can occupy multiple squeeze blocks.
    let mut at = step.a_run_off;
    if tap.absorbed.get(at..at + 2) != Some(&[0, ragged.finals.len() as u64][..]) {
        return Err(bad());
    }
    at += 2;
    let mut sq = ends.partition_point(|&end| end <= at);
    if sq == 0 || ends[sq - 1] != at {
        return Err(bad());
    }
    let absorb = |values: &[BinExt], at: &mut usize| -> Result<(), DagPcdError> {
        for &v in values {
            if tap.absorbed.get(*at..*at + 5) != Some(&ext_to_words(v)[..]) {
                return Err(bad());
            }
            *at += 5;
        }
        Ok(())
    };
    let mut draw = |at| {
        if ends.get(sq) != Some(&at) {
            return Err(bad());
        }
        let block = tap.squeezed.get(sq).ok_or_else(bad)?;
        sq += 1;
        Ok(words_to_ext(block[..5].try_into().unwrap()))
    };
    let mut outer = Vec::with_capacity(ragged.outer.len());
    for msg in &ragged.outer {
        absorb(msg, &mut at)?;
        outer.push(draw(at)?);
    }
    for finals in &ragged.finals {
        absorb(finals, &mut at)?;
    }
    let gamma = draw(at)?;
    // One inner sum-check for all regions, then each region's value.
    let mut inner = Vec::with_capacity(ragged.inner.len());
    for msg in &ragged.inner {
        absorb(msg, &mut at)?;
        inner.push(draw(at)?);
    }
    absorb(&ragged.seg_vals, &mut at)?;
    absorb(proof.products(), &mut at)?;
    if at != step.a_cross_off {
        return Err(bad());
    }
    absorb(proof.cross(), &mut at)?;
    let _seal = draw(at)?;
    if step.seal_squeeze != sq - 1 {
        return Err(bad());
    }
    Ok((outer, inner, gamma))
}

pub(super) fn side_selectors(gamma: BinExt) -> Vec<[BinExt; 2]> {
    // The fourth side is identically zero. At (x,x²), x=γ/(1+γ),
    // multiplying either oracle by (1+γ)³ recovers its 1,γ,γ² contraction.
    // At the pole keep all three Boolean sides, without drawing again.
    if gamma == BinExt::ONE {
        vec![[BinExt::ZERO, BinExt::ZERO], [BinExt::ONE, BinExt::ZERO], [BinExt::ZERO, BinExt::ONE]]
    } else {
        let x = gamma * (BinExt::ONE ^ gamma).inverse();
        vec![[x, x * x]]
    }
}

pub(super) fn append_word_claims(
    claims: &mut Vec<PublicMatrixClaim>,
    system: &dsig_slab::word_ops::WordSystem,
    row: &[BinExt],
    rho: &[BinExt],
    selectors: &[[BinExt; 2]],
) {
    let wiring = WordSystemWiringOracle::new(system);
    let constants = WordSystemConstOracle::new(system);
    for selector in selectors {
        let c = [row, selector.as_slice()].concat();
        let w = [rho, c.as_slice()].concat();
        for (oracle, point) in [(&wiring as &dyn PublicMatrixOracle, w), (&constants, c)] {
            claims.push(PublicMatrixClaim {
                matrix_id: oracle.matrix_id(),
                kind: oracle.kind(),
                claimed_val: oracle.eval(&point),
                point,
            });
        }
    }
}

// Contract RaggedSimdWordAndCo::verify_deferred's side queries at the hidden
// verifier's actual points. Lane variables select the witness segment only.
// These are still derived on the host. The book must ultimately constrain the
// source claims to these points and consume their values in the child checks.
fn leaf_word_claims(
    program: &SemVmProgram,
    proof: &SemVmZkProof,
    trace: &ExtractedChildZkTrace,
    tap: &DuplexTap,
    ends: &[usize],
) -> Result<Vec<PublicMatrixClaim>, DagPcdError> {
    let bad = || DagPcdError::StatementMismatch("invalid ragged matrix layout");
    let step = trace.coprocessors.first().filter(|s| s.family_tag == 1 && s.products > 0).ok_or_else(bad)?;
    let ragged = proof.regions.inner();
    let (outer, inner, gamma) = ragged_points(tap, ends, step, &proof.regions)?;
    let selectors = side_selectors(gamma);
    let mut claims = Vec::with_capacity(2 * selectors.len() * ragged.finals.len());
    let systems = program.regions_batch_systems(&proof.trace_shape, true);
    if systems.len() != ragged.finals.len() || systems.iter().map(|s| s.transparent_segment_vars()).max() != Some(inner.len()) {
        return Err(bad());
    }
    // Every region's inner point is a prefix of the one inner point.
    for &system in &systems {
        let row = outer.get(..6 + system.transparent_row_vars()).ok_or_else(bad)?;
        append_word_claims(&mut claims, system, row, &inner[..system.transparent_segment_vars()], &selectors);
    }
    Ok(claims)
}

#[test]
fn zero_child_opening_retains_query_weight() {
    use dsig_slab::claim_batch::{ClaimBatchProof, Identity, verify_claim_batch_hidden_with_weights};
    use dsig_slab::hidden::Hid;

    // One claim at Boolean index zero on the all-zero table. All sends
    // and pads are zero, so the weight cannot be inferred from the product.
    let claims = [(vec![BinExt::ZERO; 7], Hid::from(BinExt::ZERO))];
    let proof = ClaimBatchProof { rounds: vec![[BinExt::ZERO; 2]; 7], value: BinExt::ZERO };
    let mut t = BinTranscript::new(b"panzk-zkvm/fixed-point/zero-child");
    let ((rho, value), residual, init, weight) =
        verify_claim_batch_hidden_with_weights(&Identity(7), &claims, 0, &proof, &mut t).unwrap();
    assert_eq!(init, BinExt::ZERO);
    assert_eq!(value, BinExt::ZERO);
    assert_eq!(residual.unwrap().value, BinExt::ZERO);
    assert_ne!(weight, BinExt::ZERO);
    assert_eq!(weight, rho.iter().fold(BinExt::ONE, |acc, &r| acc * (BinExt::ONE ^ r)));
}

#[test]
fn ragged_points_follow_hidden_round_draws() {
    check_ragged_draws(BinExt::ONE);
    check_ragged_draws(BinExt::ZERO);
}

#[cfg(test)]
fn check_ragged_draws(pad: BinExt) {
    use dsig_slab::hidden::run_coprocessor_prover;
    use dsig_slab::word_ops::{BitAndEntry, RaggedRegionSpec, RaggedSimdWordAndCo, WordLin, WordSystem};
    let system = WordSystem::from_entries(3, [BitAndEntry {
        a: WordLin::word(0).xor_with(&WordLin::from_const(0x35)),
        b: WordLin::word(1).xor_with(&WordLin::from_const(0x53)),
        c: WordLin::word(2).xor_with(&WordLin::from_const(0x11)),
    }]);
    let width = system.transparent_segment_vars();
    let layout = Layout::new(&[("a", width), ("b", width + 2)]).unwrap();
    let regions = [
        RaggedRegionSpec::new(layout.id("a").unwrap(), 0, &system),
        RaggedRegionSpec::new(layout.id("b").unwrap(), 2, &system),
    ];
    let co = RaggedSimdWordAndCo::bound(&layout, &regions).unwrap();
    let shape = co.hidden_shape(&layout);
    let words = vec![0; layout.words()];
    let bits = dsig_slab::Bits { layout: &layout, words: &words };
    let mut rng = XofRng::from_seed([7; 32]);
    let pads = vec![pad; shape.slots()];
    let transcript = || {
        let mut t = BinTranscript::new(b"ragged-replay-test");
        t.absorb_word(b"run", 0);
        t
    };
    let mut t = transcript();
    let (proof, _, _) = run_coprocessor_prover(&co, &bits, 0, &pads, &mut rng, &mut t).unwrap();
    let ((claims, step), mut tap) = with_duplex_tap(|| {
        let mut t = BinTranscript::new(b"ragged-replay-test");
        let a_run_off = duplex_tap_cursor().0 + t.pending_len();
        t.absorb_word(b"run", 0);
        let (claims, _) = run_coprocessor_verifier(&co, &layout, &proof, 0, &mut t).unwrap();
        let (words, sq, _) = duplex_tap_cursor();
        (claims, ExtractedCoprocessorStep {
            family_tag: 1, sends: shape.sends, products: shape.products, a_run_off,
            a_cross_off: words + t.pending_len() - 10 * shape.products,
            seal_squeeze: sq - 1,
        })
    });
    let ends = squeeze_ends(&tap);
    let (outer, inner, gamma) = ragged_points(&tap, &ends, &step, &proof).unwrap();
    assert_eq!(inner.len(), width);
    let row = 6 + system.transparent_row_vars();
    let mut extracted = Vec::new();
    for (idx, region) in regions.iter().enumerate() {
        // Every region's inner point is a prefix of the one inner point.
        let mut point = inner[..width].to_vec();
        append_word_claims(&mut extracted, &system, &outer[..row], &point, &side_selectors(gamma));
        point.extend_from_slice(&outer[row..row + region.lane_vars]);
        assert_eq!(claims[idx].0, layout.lift(region.seg, &point));
    }
    // Zero message pads also let the independent transparent verifier
    // consume these exact rounds. Compare all three sides and all coordinates.
    if pad == BinExt::ZERO {
        let (_, advice) = co.collect_deferred_advice(&layout, proof.inner(), &mut transcript()).unwrap();
        let mut expected = CarriedMatrixAccumulator::new();
        co.verify_deferred(
            &layout, proof.inner(), &co.matrix_ids(), &advice, &mut expected, &mut transcript(),
        ).unwrap();
        let scale = BinExt::ONE ^ gamma;
        assert_eq!(extracted.len(), 2 * regions.len());
        for (sides, pair) in expected.claims().chunks_exact(6).zip(extracted.chunks_exact(2)) {
            for i in 0..2 {
                let contracted = sides[i].claimed_val ^ gamma * sides[i + 2].claimed_val
                    ^ gamma * gamma * sides[i + 4].claimed_val;
                assert_eq!(pair[i].matrix_id, sides[i].matrix_id);
                assert_eq!(pair[i].claimed_val * scale * scale * scale, contracted);
                let n = pair[i].point.len() - 2;
                assert_eq!(pair[i].point[..n], sides[i].point[..n]);
            }
        }
        let mut pole = Vec::new();
        append_word_claims(&mut pole, &system, &outer[..row], &inner[..width], &side_selectors(BinExt::ONE));
        assert_eq!(pole, &expected.claims()[..6]);
        let mut pending = expected.into_claims();
        pending.decide(&WordSystemWiringOracle::new(&system)).unwrap();
        pending.decide(&WordSystemConstOracle::new(&system)).unwrap();
    }
    tap.absorbed[step.a_run_off + 2] ^= 1;
    assert!(ragged_points(&tap, &ends, &step, &proof).is_err());
}

/// Validator-owned public matrices. Prepare once from the registered leaf book
/// and the embedded verifier book. No child executions or prover objects are
/// required to decide the terminal matrix claims for the built-in families.
pub struct FixedPointVerifier<'a> {
    pub(crate) leaf_book: BinDigest,
    pub(crate) matrices: BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + 'a>>,
    verifier: &'a SemVmProgram,
}

impl<'a> FixedPointVerifier<'a> {
    pub fn new(leaf: &'a SemVmProgram) -> Result<Self, DagPcdError> {
        Self::new_registered(leaf, fixed_point_semvm_verifier_program()?)
    }

    /// The receiver chooses the exact recursive book before seeing a proof.
    pub fn new_registered(leaf: &'a SemVmProgram, verifier: &'a SemVmProgram) -> Result<Self, DagPcdError> {
        let mut matrices: BTreeMap<BinDigest, Box<dyn PublicMatrixOracle + 'a>> = BTreeMap::new();
        let linear = KeccakThetaRhoPiOracle::new();
        let iota = KeccakIotaOracle::new();
        matrices.insert(linear.matrix_id(), Box::new(linear));
        matrices.insert(iota.matrix_id(), Box::new(iota));
        // The regions batch carries a wiring and a constants claim for each of its systems.
        for system in leaf.batch_word_systems().chain(verifier.batch_word_systems()) {
            let wiring = WordSystemWiringOracle::new(system);
            let constants = WordSystemConstOracle::new(system);
            matrices.entry(wiring.matrix_id()).or_insert_with(|| Box::new(wiring));
            matrices.entry(constants.matrix_id()).or_insert_with(|| Box::new(constants));
        }
        Ok(Self { leaf_book: *leaf.book_digest(), matrices, verifier })
    }

    /// Check a parallel frontier supplied independently of the receipt.
    pub fn verify(
        &self,
        proof: &ClosedFixedPointProof,
        budget: DagPcdSecurityBudget,
        pre: [u64; 4],
        post: [u64; 4],
    ) -> Result<(), DagPcdError> {
        self.verify_at(proof, budget, 0, pre, post)
    }

    /// Pin a nonzero sequential count or zero for a parallel frontier.
    pub fn verify_at(
        &self, proof: &ClosedFixedPointProof, budget: DagPcdSecurityBudget,
        steps: u64, pre: [u64; 4], post: [u64; 4],
    ) -> Result<(), DagPcdError> {
        if proof.steps != steps {
            return Err(DagPcdError::StatementMismatch("wrong fixed-point mode or step count"));
        }
        ClosedFixedPointRecursiveProver::verify_with_lookup(
            proof, &self.leaf_book, budget, pre, post, self.verifier,
            |id| self.matrices.get(id).map(Box::as_ref),
        )
    }
}

/// Closed fixed-point recursive prover & constant-arity verifier driving
/// `fixed_point_semvm_verifier.sembook` in hiding `ZKU1` (`Qrom148` / `Standard128`) ZK.
pub struct ClosedFixedPointRecursiveProver;

// One leaf proof and one wrapper proof per transition. This is a
// structural count, not a bound on the soundness of unfinished obligations.
fn check_steps(steps: u64, budget: DagPcdSecurityBudget) -> Result<(), DagPcdError> {
    if steps > u32::MAX as u64 || steps * 2 > budget.max_cone_nodes().unwrap_or(0) {
        return Err(DagPcdError::StatementMismatch("transition count exceeds proof budget"));
    }
    Ok(())
}

impl ClosedFixedPointRecursiveProver {
    pub fn prove_step_zk<'a>(
        leaf_program: &'a SemVmProgram,
        budget: DagPcdSecurityBudget,
        chain_transitions: bool,
        children: &[FixedPointChildInput<'_>],
        extra_oracles: &[&'a dyn PublicMatrixOracle],
        caller_entropy: [u8; 32],
    ) -> Result<(ClosedFixedPointProof, ClosedFixedPointVpOpening), DagPcdError> {
        Self::prove_step_zk_with_registration(
            leaf_program, budget, chain_transitions, children, extra_oracles, caller_entropy, None,
        )
    }

    /// Issue against the same receiver-selected book used by the later
    /// cold verifier. The opening-plan directory supplies witness advice,
    /// and never supplies an accepted child verdict.
    pub fn prove_step_zk_registered<'a>(
        leaf_program: &'a SemVmProgram,
        budget: DagPcdSecurityBudget,
        chain_transitions: bool,
        children: &[FixedPointChildInput<'_>],
        extra_oracles: &[&'a dyn PublicMatrixOracle],
        caller_entropy: [u8; 32],
        registration: &FixedPointRegistration,
    ) -> Result<(ClosedFixedPointProof, ClosedFixedPointVpOpening), DagPcdError> {
        let parallel = registration.program().name() == "fixed_point_with_parallel_opening";
        if parallel && registration.advice.is_none() {
            return Err(DagPcdError::StatementMismatch("registered parallel PCS advice is missing"));
        }
        if parallel && chain_transitions {
            return Err(DagPcdError::StatementMismatch("parallel PCS book requires nonchain children"));
        }
        if parallel && children.len() != 2 {
            return Err(DagPcdError::StatementMismatch("parallel PCS book requires two children"));
        }
        Self::prove_step_zk_with_registration(
            leaf_program, budget, chain_transitions, children, extra_oracles, caller_entropy,
            Some(registration),
        )
    }

    /// Fold `K >= 1` child hiding [`SemVmZkProof`]s (either base leaf proofs with optional
    /// `UmemTwistCo` `Twist` turn proofs, or recursive [`ClosedFixedPointProof`]s at depth `d >= 2`).
    /// Use one endpoint-committing leaf, then predecessor + leaf, for a chain.
    /// This uses host child verification and the fixed-point book. The public frontier
    /// has fixed arity. Proof bytes and the number of matrix groups can vary.
    fn prove_step_zk_with_registration<'a>(
        leaf_program: &'a SemVmProgram,
        budget: DagPcdSecurityBudget,
        chain_transitions: bool,
        children: &[FixedPointChildInput<'_>],
        extra_oracles: &[&'a dyn PublicMatrixOracle],
        caller_entropy: [u8; 32],
        registration: Option<&FixedPointRegistration>,
    ) -> Result<(ClosedFixedPointProof, ClosedFixedPointVpOpening), DagPcdError> {
        if children.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        let (_, profile, _target) = encode_budget_word(budget)?;
        let self_prog = if let Some(registration) = registration {
            registration.program()
        } else {
            fixed_point_semvm_verifier_program()?
        };
        let registered_advice = registration.and_then(|r| r.advice.as_ref());
        let self_book = *self_prog.book_digest();
        let leaf_book = *leaf_program.book_digest();

        // Positive counts encode a nonempty sequential history. Each append
        // consumes exactly one predecessor and one fresh transition.
        use FixedPointChildInput::{Leaf, Recursive};
        // The experimental pair registration uses the two-child transcript
        // framing with a common theory and two ordered goals. Only this
        // verifier accepts two leaves in that framing.
        #[cfg(test)]
        let pair = self_prog.name() == "fixed_point_with_hol_pair";
        #[cfg(not(test))]
        let pair = false;
        #[cfg(test)]
        let journal = self_prog.name() == "fixed_point_statement_journal";
        #[cfg(not(test))]
        let journal = false;
        let steps = match (chain_transitions, children) {
            #[cfg(test)]
            (true, [Leaf { twist_turn: None, .. }, Leaf { twist_turn: None, .. }]) if pair => 2,
            (false, _) => {
                if children.iter().any(|c| matches!(c, Recursive { child_fixed_point: p, .. } if p.steps != 0)) {
                    return Err(DagPcdError::StatementMismatch("parallel fold of sequential receipt"));
                }
                0
            }
            (true, [Leaf { twist_turn: None, .. }]) => 1,
            (true, [Recursive { child_fixed_point: p, .. }, Leaf { twist_turn: None, .. }])
                if p.steps > 0 && p.steps < u32::MAX as u64 => p.steps + 1,
            _ => return Err(DagPcdError::StatementMismatch("expected one transition or predecessor + transition")),
        };
        check_steps(steps, budget)?;
        #[cfg(test)]
        if pair {
            if !chain_transitions || steps != 2 || leaf_book != *crate::zolean::zkhol_semvm_program().book_digest() {
                return Err(DagPcdError::StatementMismatch("expected two HOL leaves"));
            }
            for child in children {
                let Leaf { statement: st, pre_state: a, post_state: b, .. } = child else {
                    return Err(DagPcdError::StatementMismatch("expected a HOL proof"));
                };
                if (st.entry_region, st.arg0, st.arg1) != (0, 2, 0) || st.pre_root != *a
                    || st.settled_root != ts12([a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3]]) {
                    return Err(DagPcdError::StatementMismatch("HOL theorem frontier"));
                }
            }
        }
        if journal {
            let Some(Leaf { program, statement, zk_proof, pre_state, post_state, .. }) = children.last() else {
                return Err(DagPcdError::StatementMismatch("journal must end in a statement"));
            };
            if !chain_transitions || *pre_state != [0; 4]
                || *post_state != program.statement_commitment(statement, &zk_proof.trace_shape)? {
                return Err(DagPcdError::StatementMismatch("journal statement mismatch"));
            }
        }
        if chain_transitions && !pair && !journal {
            if let Some(Leaf { statement: st, pre_state: a, post_state: b, .. }) = children.last() {
                let expected_entry = (0, 0, 0);
                #[cfg(test)]
                let expected_entry = if self_prog.name() == "fixed_point_with_upgrade_opening" {
                    if steps != 1 || leaf_book != *crate::zolean::zklean_semvm_program().book_digest()
                        || st.pre_root != *a
                    {
                        return Err(DagPcdError::StatementMismatch("reflected upgrade leaf"));
                    }
                    (15, 10, 0)
                } else {
                    expected_entry
                };
                if (st.entry_region, st.arg0, st.arg1) != expected_entry
                    || st.settled_root != ts12([a[0],a[1],a[2],a[3],b[0],b[1],b[2],b[3]]) {
                    return Err(DagPcdError::StatementMismatch("leaf must settle the transition endpoints"));
                }
            }
        }
        // Check public pins, matrix decisions and Twist before tapping SemVM.
        let host_start = std::time::Instant::now();
        let registry = FixedPointVerifier::new_registered(leaf_program, self_prog)?;
        // Registered matrices take precedence. Preserve first-match semantics
        // for caller-supplied extensions without rebuilding a Vec per child.
        let lookup = |id: &BinDigest| registry.matrices.get(id).map(Box::as_ref)
            .or_else(|| extra_oracles.iter().copied().find(|o| o.matrix_id() == *id));
        for child in children {
            match child {
                FixedPointChildInput::Leaf {
                    program,
                    twist_turn,
                    ..
                } => {
                    if *program.book_digest() != leaf_book {
                        return Err(DagPcdError::StatementMismatch("leaf child book_digest mismatch"));
                    }
                    if let Some(tw) = twist_turn {
                        let tp = twist_params(tw.log_k, tw.log_t)
                            .map_err(|e| DagPcdError::SemVm(SemVmError::Opening(format!("{e:?}"))))?;
                        let segs: Vec<(String, usize)> = twist_segments(&tp)
                            .iter()
                            .map(|(s, v)| (format!("ram/{s}"), *v))
                            .collect();
                        let seg_refs: Vec<(&str, usize)> = segs.iter().map(|(n, v)| (n.as_str(), *v)).collect();
                        let layout = Layout::new(&seg_refs)
                            .map_err(|e| DagPcdError::SemVm(SemVmError::Layout(format!("{e:?}"))))?;
                        if let Err(e) = dsig_slab::twist::verify_umem_turn(
                            &layout,
                            "ram",
                            &tp,
                            tw.turn_idx,
                            tw.turn_proof,
                            profile, dsig_binfield::Destination::Chain,
                        ) {
                            return Err(DagPcdError::SemVm(SemVmError::Opening(format!("Twist verify: {e:?}"))));
                        }
                    }
                }
                FixedPointChildInput::Recursive { child_fixed_point, .. } => {
                    if child_fixed_point.root_matrix_claims.iter().any(|g| g.num_source_claims == 0)
                        || child_fixed_point.root_matrix_claims.windows(2)
                            .any(|w| w[0].root_claim.matrix_id >= w[1].root_claim.matrix_id)
                    {
                        return Err(DagPcdError::StatementMismatch("noncanonical child matrix groups"));
                    }
                    Self::check_public_claims(
                        child_fixed_point,
                        &leaf_book,
                        budget,
                        child_fixed_point.pre_state,
                        child_fixed_point.post_state,
                        self_prog,
                        &lookup,
                    )?;
                }
            }
        }

        let preflight_elapsed = host_start.elapsed();
        let record_start = std::time::Instant::now();
        // Verify and record children once, then append the independent fold transcripts
        // with rebased offsets. This avoids a second child replay for points.
        let (tap_res, mut tap) = with_duplex_tap(|| -> Result<Vec<ChildArenaEntry>, DagPcdError> {
            let mut entries = Vec::with_capacity(children.len());
            for child in children {
                match child {
                    FixedPointChildInput::Leaf {
                        program,
                        statement,
                        zk_proof,
                        pre_state,
                        post_state,
                        vp_settled_root,
                        twist_turn,
                    } => {
                        #[cfg(test)]
                        let test_advice = if registration.is_none()
                            && (chain_transitions || self_prog.name() == "fixed_point_with_parallel_opening") {
                            inline_pcs_dir().map(PcsAdviceSelection::test_dir)
                        } else { None };
                        let inline = registered_advice.or_else(|| {
                            #[cfg(test)]
                            { test_advice.as_ref() }
                            #[cfg(not(test))]
                            { None }
                        });
                        let trace = program.record_zk_child(statement, profile, zk_proof, inline)?;
                        if let Some(vp) = vp_settled_root {
                            if *vp != trace.opening_stmt_digest {
                                return Err(DagPcdError::StatementMismatch(
                                    "vpBook settled_root does not match child opening statement digest",
                                ));
                            }
                        }
                        let tw_tr = match twist_turn {
                            Some(tw) => Some(extract_twist_turn_trace(tw, profile)?),
                            None => None,
                        };
                        let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &zk_proof.opening;
                        let (cert_qrom, cert_rbr) = compute_certified_bits(&trace.uniform_plan.params);
                        entries.push(ChildArenaEntry {
                            is_recursive: false,
                            steps: 0,
                            commitment_root: op.commitment.root,
                            certified_qrom_bits: cert_qrom,
                            certified_rbr_bits: cert_rbr,
                            vp_settled_root: *vp_settled_root,
                            pre_state: *pre_state,
                            post_state: *post_state,
                            rec_vp_bus48: [0; 6],
                            source_counts: BTreeMap::new(),
                            trace,
                            twist_trace: tw_tr,
                        });
                    }
                    FixedPointChildInput::Recursive { child_fixed_point, vp_settled_root } => {
                        let statement = &child_fixed_point.statement;
                        let proof = &child_fixed_point.zk_proof;
                        #[cfg(test)]
                        let inline = chain_transitions && (journal || self_prog.name() == "fixed_point_with_both_openings");
                        #[cfg(not(test))]
                        let inline = false;
                        #[cfg(test)]
                        let test_advice = if inline {
                            inline_pcs_dir().map(PcsAdviceSelection::test_dir)
                        } else { None };
                        let trace = if inline {
                            self_prog.record_zk_child(statement, profile, proof, {
                                #[cfg(test)] { test_advice.as_ref() }
                                #[cfg(not(test))] { None }
                            })?
                        } else {
                            self_prog.verify_zk_and_record(statement, profile, proof)?
                        };
                        if let Some(vp) = vp_settled_root {
                            if *vp != trace.opening_stmt_digest {
                                return Err(DagPcdError::StatementMismatch(
                                    "vpBook settled_root does not match recursive child opening digest",
                                ));
                            }
                        }
                        let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &child_fixed_point.zk_proof.opening;
                        let (cert_qrom, cert_rbr) = compute_certified_bits(&trace.uniform_plan.params);
                        entries.push(ChildArenaEntry {
                            is_recursive: true,
                            steps: child_fixed_point.steps,
                            commitment_root: op.commitment.root,
                            certified_qrom_bits: cert_qrom,
                            certified_rbr_bits: cert_rbr,
                            vp_settled_root: *vp_settled_root,
                            pre_state: child_fixed_point.pre_state,
                            post_state: child_fixed_point.post_state,
                            rec_vp_bus48: digest48_to_words(&child_fixed_point.vp_link_bus_port.commit),
                            source_counts: child_fixed_point.root_matrix_claims.iter()
                                .map(|g| (g.root_claim.matrix_id, g.num_source_claims)).collect(),
                            trace,
                            twist_trace: None,
                        });
                    }
                }
            }

            Ok(entries)
        });
        let child_entries = tap_res?;
        let record_elapsed = record_start.elapsed();
        let matrix_start = std::time::Instant::now();
        let ends = squeeze_ends(&tap);
        let registered_source_row = registration.is_some()
            && self_prog.name() == "fixed_point_with_parallel_opening";
        let mut acc = CarriedMatrixAccumulator::new();
        // Stable recursive prefix within each matrix, even at mixed levels.
        // Keep the original order for frontier and VP commitments.
        let pairs = children.iter().zip(&child_entries);
        for (child, entry) in pairs.clone().filter(|(_, e)| e.is_recursive)
            .chain(pairs.filter(|(_, e)| !e.is_recursive))
        {
            match child {
                FixedPointChildInput::Leaf { program, zk_proof, .. } => {
                    // Keccak is checked eagerly. Do not add unrelated random probes.
                    let sources = if registered_source_row {
                        fp_leaf_source::registered_leaf_word_claims(
                            program, zk_proof, &entry.trace, &tap, &ends)
                    } else {
                        leaf_word_claims(program, zk_proof, &entry.trace, &tap, &ends)
                    };
                    match sources {
                        Ok(cs) => acc.extend(cs),
                        Err(e) => {
                            acc.discard_on_error();
                            return Err(e);
                        }
                    }
                }
                FixedPointChildInput::Recursive { child_fixed_point, .. } => {
                    // Carry the recursive child's folded `root_matrix_claims` linearly into this node!
                    for g in &child_fixed_point.root_matrix_claims {
                        acc.extend([g.root_claim.clone()]);
                    }
                }
            }
        }

        let pending = acc.into_grouped_by_matrix();
        let mids: Vec<BinDigest> = pending.matrix_ids().copied().collect();
        // The book now replays the exact matrix grammar. Take the messages
        // directly from the prover and keep no per-call descriptors. The
        // ordinary fold verifier remains an independent test oracle.
        let mut recorded_groups = Vec::with_capacity(mids.len());
        for mid in &mids {
            let Some(oracle) = lookup(mid) else {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
            };
            let cs = pending.claims_for(mid);
            let (result, fold) = with_duplex_tap(|| {
                let mut t = BinTranscript::new(crate::dag_pcd::FOLD_GROUP_LABEL);
                let head = t.pending_len();
                let result = prove_fold_public_matrix_claims(oracle, cs, &mut t);
                t.align();
                result.map(|(proof, claim)| (head, proof, claim))
            });
            let (head, _proof, root_claim) = match result {
                Ok(r) => r,
                Err(e) => {
                    pending.discard_on_error();
                    return Err(DagPcdError::CarriedMatrix(e));
                }
            };
            #[cfg(test)]
            {
                let mut t = BinTranscript::new(crate::dag_pcd::FOLD_GROUP_LABEL);
                let expected = dsig_slab::carried_public::fold_public_matrix_claims(cs, &_proof, &mut t).unwrap();
                assert_eq!(expected, root_claim);
            }
            let rounds = if cs.len() == 1 { 0 } else { root_claim.point.len() };
            let words = head + 8 + kind_tag_words(&root_claim.kind).len()
                + 5 * (1 + root_claim.point.len()) * cs.len() + 10 * rounds + 5;
            if fold.absorbed.len() != words || fold.squeezed.len() != rounds + 1 {
                pending.discard_on_error();
                return Err(DagPcdError::StatementMismatch("unexpected matrix transcript shape"));
            }
            recorded_groups.push(RecordedFpGroup {
                summary: FoldedMatrixGroupSummary { num_source_claims: cs.len(), root_claim },
                a_head_off: tap.absorbed.len() + head,
                alpha_cell: (DRAW_WORDS / 2) * tap.squeezed.len(),
                a_fval_off: tap.absorbed.len() + words - 5,
            });
            tap.absorbed.extend(fold.absorbed);
            if rounds != 0 {
                tap.squeezed.extend(fold.squeezed);
            }
        }
        pending.discard_on_error();

        let matrix_elapsed = matrix_start.elapsed();
        if cfg!(test) || std::env::var_os("PANZK_FP_LEAF_SOURCE_METRICS").is_some() {
            let child_opening_bytes: usize = children.iter().map(|child| match child {
                Leaf { zk_proof, .. } => zk_proof.opening.byte_len(),
                Recursive { child_fixed_point, .. } => child_fixed_point.zk_proof.opening.byte_len(),
            }).sum();
            eprintln!("fp host preflight={preflight_elapsed:?} child_verify_and_record={record_elapsed:?} matrix_sources_and_folds={matrix_elapsed:?} child_opening_bytes={child_opening_bytes}");
        }

        // 3. Compute the frontier and `vpBook` `DRGLINK/BUS/v1`
        //    commitment + constant-arity `settled_root`, execute `fixed_point_semvm_verifier.sembook`,
        //    and prove in hiding `ZKU1` ZK!
        let mut vp_acc = [0u64; 4];
        let mut front_pre = [0u64; 4];
        let mut front_post = [0u64; 4];

        for (idx, c) in child_entries.iter().enumerate() {
            let st_slice = &tap.absorbed[c.trace.a_stmt_hdr_off + 1..c.trace.a_stmt_hdr_off + 1 + c.trace.stmt_total_words];
            let child_stmt_dig = ts256_words(st_slice, DOMAIN_SEM_STATEMENT);
            let vp_mid = ts12([
                vp_acc[0], vp_acc[1], vp_acc[2], vp_acc[3],
                child_stmt_dig[0], child_stmt_dig[1], child_stmt_dig[2], child_stmt_dig[3],
            ]);
            let od = c.trace.opening_stmt_digest;
            vp_acc = ts12([vp_mid[0], vp_mid[1], vp_mid[2], vp_mid[3], od[0], od[1], od[2], od[3]]);
            if let Some((digest, _)) = &c.trace.pcs_view {
                vp_acc = ts12([vp_acc[0], vp_acc[1], vp_acc[2], vp_acc[3],
                    digest[0], digest[1], digest[2], digest[3]]);
            }

            if idx == 0 {
                front_pre = c.pre_state;
                front_post = c.post_state;
            } else if chain_transitions && !pair && !journal {
                if front_post != c.pre_state {
                    return Err(DagPcdError::StatementMismatch(
                        "non-contiguous child frontier pre/post transition",
                    ));
                }
                front_post = c.post_state;
            } else {
                if (pair || journal) && front_pre != c.pre_state {
                    return Err(DagPcdError::StatementMismatch("incompatible statement frontiers"));
                }
                front_post = ts12([
                    front_post[0], front_post[1], front_post[2], front_post[3],
                    c.post_state[0], c.post_state[1], c.post_state[2], c.post_state[3],
                ]);
            }
        }

        let vp_export_salt = sample_salt4(b"panzk-zkvm/fixed-point/vp-bus-salt/v1", caller_entropy)?;
        let vp_open = ClosedFixedPointVpOpening { vp_opening_acc: vp_acc, vp_export_salt };
        let vp_port = vp_open.to_public_port();
        let root_matrix_claims: Vec<FoldedMatrixGroupSummary> =
            recorded_groups.iter().map(|g| g.summary.clone()).collect();
        let mut source_ordinals: BTreeMap<BinDigest, usize> = BTreeMap::new();
        for entry in child_entries.iter().filter(|e| e.is_recursive) {
            for &mid in entry.source_counts.keys() {
                // A recursive child contributes one folded root claim for
                // this matrix, regardless of its inherited multiplicity.
                *source_ordinals.entry(mid).or_default() += 1;
            }
        }
        let mut leaf_sources = Vec::new();
        for (child_ordinal, (child, entry)) in children.iter().zip(&child_entries).enumerate() {
            if let FixedPointChildInput::Leaf { program, zk_proof, .. } = child {
                let native_claims = if registered_source_row {
                    fp_leaf_source::registered_leaf_word_claims(
                        program, zk_proof, &entry.trace, &tap, &ends)?
                } else {
                    leaf_word_claims(program, zk_proof, &entry.trace, &tap, &ends)?
                };
                leaf_sources.push(fp_leaf_source::build_leaf_source_descriptor(
                    child_ordinal, program, zk_proof, &entry.trace, &tap, &ends,
                    &root_matrix_claims, &mut source_ordinals, &native_claims,
                )?);
            }
        }
        for group in &root_matrix_claims {
            if source_ordinals.get(&group.root_claim.matrix_id).copied().unwrap_or(0)
                != group.num_source_claims {
                return Err(DagPcdError::StatementMismatch("leaf source ordinal mismatch"));
            }
        }
        let matrix_acc = compute_matrix_groups_digest(&root_matrix_claims);
        let settled_root = fixed_point_settled_root(
            &self_book,
            &leaf_book,
            budget,
            front_pre,
            front_post,
            &vp_port.commit,
            matrix_acc,
            steps,
        )?;

        let arena = build_fixed_point_arena(
            budget,
            &self_book,
            &leaf_book,
            vp_export_salt,
            &vp_port.commit,
            steps,
            front_pre,
            front_post,
            settled_root,
            &tap,
            &child_entries,
            &recorded_groups,
            &leaf_sources,
        );
        if std::env::var_os("PANZK_FP_LEAF_SOURCE_METRICS").is_some() {
            let descriptor_words = 2 + leaf_sources.iter().map(|d| d.words.len()).sum::<usize>();
            eprintln!("fp leaf_source_descriptors={} extra_arena_words={} arena_words={}",
                leaf_sources.len(), descriptor_words, arena.len());
        }
        #[cfg(test)]
        if registered_source_row && leaf_sources.len() == 2 {
            // Change one descriptor word at a time. No other region of the
            // book reads this section, so the transcript replay, the folds
            // and both openings still hold: the section count, the first
            // leaf's outer squeeze ordinal, its first wiring source ordinal,
            // and the second leaf's first wiring group. The unchanged
            // arena runs, so each trap is the changed word's.
            let honest = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], arena.clone())?;
            assert_eq!(honest.statement.outcome, SemOutcome::Ok, "honest registered run, activations {:?}", honest.activation_counts);
            let section = 2 * arena[15] as usize + 4 * arena[14] as usize;
            let second = section + 2 + leaf_sources[0].words.len();
            for word in [section, section + 2 + 10, section + 2 + 16 + 6, second + 16 + 4] {
                let mut changed = arena.clone();
                changed[word] ^= 1;
                let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                assert_eq!(bad.statement.outcome, SemOutcome::Trap, "leaf source word {word}");
            }
            fp_leaf_source::SOURCE_PROBES.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        }
        #[cfg(test)]
        if steps != 0 {
            // Probe the emitted relation itself, bypassing the Rust preflight.
            let first = 2 * arena[9] as usize;
            let last = first + 36 * (children.len() - 1);
            let snapshot = 2 * arena[last + 7] as usize;
            let first_cop = 2 * arena[11] as usize;
            // Change only a descriptor. The authenticated slot count and
            // the first run's uniform base must still agree with the child.
            for i in [38, 39, first + 35, last + 20, snapshot + 25, last + 1, last + 5,
                first_cop + 8, first_cop + 13] {
                let mut changed = arena.clone();
                changed[i] ^= 1;
                let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                assert_eq!(bad.statement.outcome, SemOutcome::Trap, "arena word {i}");
            }
        }
        // Exercise the emitted relation itself with a changed child residual,
        // keeping all transcript, opening and frontier words fixed. Only run
        // once per process to avoid repeating the full execution at every node.
        #[cfg(test)]
        {
            static CHECK: std::sync::Once = std::sync::Once::new();
            CHECK.call_once(|| {
                let child = 2 * arena[9] as usize;
                let batch = 2 * arena[child + 34] as usize;
                let rho = 2 * arena[7] as usize + DRAW_WORDS * arena[child + 8] as usize;
                for word in [13, child + 8, batch + 6, rho - 1, rho + 5, rho + DRAW_WORDS + 5] {
                    let mut changed = arena.clone();
                    changed[word] ^= 1;
                    let rejected = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed).unwrap();
                    assert_eq!(rejected.statement.outcome, SemOutcome::Trap, "child word {word}");
                }
            });
        }
        #[cfg(test)]
        if let Some((i, group)) = recorded_groups.iter().enumerate().find(|(_, g)| g.summary.num_source_claims > 1) {
            // No legacy duplex descriptors cover the fold. Changing only
            // its context leaves every arithmetic operand intact.
            let desc = 2 * arena[15] as usize + 4 * i;
            let context = arena[6] as usize + group.a_head_off - 1;
            let alpha = 2 * (arena[7] as usize + group.alpha_cell);
            for word in [context, alpha, alpha + DRAW_WORDS, desc + 2] {
                let mut changed = arena.clone();
                changed[word] ^= 1;
                let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                assert_eq!(bad.statement.outcome, SemOutcome::Trap, "matrix word {word}");
            }
        }
        #[cfg(test)]
        if child_entries.iter().any(|c| c.is_recursive) {
            let group = 2 * arena[15] as usize;
            let grid = 2 * arena[group + 3] as usize;
            // Only alter the child's multiplicity. All parent folds, child
            // statements, absorbed words and challenges remain valid.
            for word in [grid + 1, grid + 2] {
                let mut changed = arena.clone();
                changed[word] ^= 1;
                let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                assert_eq!(bad.statement.outcome, SemOutcome::Trap);
            }
        }
        #[cfg(test)]
        eprintln!("fp children={} host_openings={} guest_openings={} twist={} absorbed={} draws={} arena_words={} recursive_sources={} leaf_sources={}",
            children.len(), child_entries.iter().filter(|c| c.trace.pcs_view.is_none()).count(),
            child_entries.iter().filter(|c| c.trace.pcs_view.is_some()).count(),
            child_entries.iter().filter(|c| c.twist_trace.is_some()).count(),
            tap.absorbed.len(), tap.squeezed.len(), arena.len(),
            child_entries.iter().map(|c| c.source_counts.len()).sum::<usize>(),
            recorded_groups.iter().map(|g| g.summary.num_source_claims).sum::<usize>()
                - child_entries.iter().map(|c| c.source_counts.len()).sum::<usize>());
        #[cfg(test)]
        if steps > 0 && inline_pcs_dir().is_some() {
            // The changes below are measured against an honest run that ends `Ok`.
            let honest = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], arena.clone())?;
            assert_eq!(honest.statement.outcome, SemOutcome::Ok, "honest inline run, activations {:?}", honest.activation_counts);
            for (i, child) in child_entries.iter().enumerate() {
                let desc = 2 * arena[9] as usize + 36 * i;
                let batch = 2 * arena[desc + 34] as usize;
                let vp = 2 * arena[batch + 11] as usize;
                if child.is_recursive && self_prog.name() == "fixed_point_with_leaf_opening" {
                    assert_eq!(vp, 0);
                    continue;
                }
                assert!(vp >= 4);
                // Change the final c2 in the actual bank view. The tail
                // relation must fail before this child's PCS entry runs.
                let masks = tap.absorbed[child.trace.a_uniform_off + 2] as usize;
                let view = &child.trace.pcs_view.as_ref().unwrap().1;
                let last = vp + view.len() - 65 - (masks & 1);
                let mut changed = arena.clone();
                changed[last] ^= 1;
                let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                assert_eq!(bad.statement.outcome, SemOutcome::Trap, "child {i} batch tail");
                let previous: usize = child_entries[..i].iter().filter(|c| c.trace.pcs_view.is_some())
                    .map(|c| c.trace.uniform_plan.params.bit_vars).sum();
                assert_eq!(bad.activation_counts.last(), Some(&(previous + 1)),
                    "child {i} batch tail: activations {:?}, honest {:?}", bad.activation_counts, honest.activation_counts);
                // The new schedule must catch an inconsistent product
                // weight before the shared reverse walk or the PCS digest.
                let bits = child.trace.uniform_plan.params.bit_vars;
                if child.is_recursive || bits == 20 || pair || self_prog.name() == "fixed_point_with_upgrade_opening" {
                    let end = last + 1;
                    let slot = if child.is_recursive {
                        // Final channel's alpha immediately precedes its cross pad.
                        masks - 2 * bits - 2
                    } else {
                        // FpBank.checkRegistered reads, for each run with products,
                        // the pair of slots that closes the run: the last product's
                        // alpha and its cross pad (a run holds its sends, then pad,
                        // alpha, cross per product). The first such run's alpha.
                        let mut before = 0;
                        child.trace.coprocessors.iter().find_map(|c| {
                            let slots = (c.sends + 3 * c.products).max(1);
                            before += slots;
                            (c.products > 0).then(|| before - 2)
                        }).expect("a registered leaf has a run with products")
                    };
                    let mut changed = arena.clone();
                    changed[end - 5 * (masks - slot)] ^= 1;
                    let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                    assert_eq!(bad.statement.outcome, SemOutcome::Trap, "child {i} product weight");
                    assert_eq!(bad.activation_counts.last(), Some(&previous));
                }
                // Perturb each role independently.
                for word in [vp - 1, vp + 13, batch + 11] {
                    let mut changed = arena.clone();
                    changed[word] ^= 1;
                    let bad = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], changed)?;
                    assert_eq!(bad.statement.outcome, SemOutcome::Trap, "child {i} PCS word {word}");
                }
            }
        }
        #[cfg(test)]
        let guest_start = std::time::Instant::now();
        let exec = self_prog.execute(0, 0, 0, 1 << 30, [0; 4], arena)?;
        #[cfg(test)]
        if inline_pcs_dir().is_some() {
            eprintln!("inline PCS arena={} activations={:?} elapsed={:?}",
                exec.arena_words.len(), exec.activation_counts, guest_start.elapsed());
            if exec.statement.outcome == SemOutcome::Ok {
                let runs = self_prog.zk_mask_slots(&exec)?;
                let slots = runs.iter().map(|c| c.slots).sum::<usize>();
                let layout = self_prog.zk_layout(&exec)?;
                let per_run: Vec<String> = runs.iter().map(|c| format!("{} {}", c.family, c.slots)).collect();
                eprintln!("inline PCS data_words={} cop_slots={slots}: {}", layout.committed_data_bits() / 64, per_run.join(", "));
            }
        }
        if exec.statement.outcome != SemOutcome::Ok {
            return Err(DagPcdError::ComplianceTrap(
                "fixed_point_semvm_verifier.sembook trapped on execution",
            ));
        }
        if exec.statement.settled_root != settled_root {
            return Err(DagPcdError::StatementMismatch("emitted fold root differs from prover"));
        }
        // Compare standalone terminal schedules on exactly the same execution.
        // The causal-cone budget still selects the real proof below.
        #[cfg(test)]
        if children.iter().all(|c| matches!(c, FixedPointChildInput::Recursive { .. }))
            && std::env::var_os("DSIG_FP_EVERYDAY80").is_some_and(|v| v == "1")
        {
            let seed = fresh_zk_seed(b"panzk-zkvm/fixed-point/terminal-demo/v1", caller_entropy)
                .map_err(|e| DagPcdError::Entropy(e.to_string()))?;
            let start = std::time::Instant::now();
            let demo = self_prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Chain), seed))?;
            let prove = start.elapsed();
            let start = std::time::Instant::now();
            self_prog.verify(&exec.statement, &demo, &SemHidingPolicy::new(BinZkProfile::Everyday80, dsig_binfield::Destination::Chain))?;
            let verify = start.elapsed();
            assert!(self_prog.verify(&exec.statement, &demo, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain)).is_err());
            let wire = demo.encode_with_sizes(|_, _| {});
            eprintln!("standalone terminal Everyday80 semvm_wire={} opening={} prove={prove:?} verify={verify:?} (outside recursive budget)",
                wire.len(), demo.opening.byte_len());
        }
        let step_entropy = fresh_zk_seed(b"panzk-zkvm/fixed-point/prove-zk/v1", caller_entropy)
            .map_err(|e| DagPcdError::Entropy(e.to_string()))?;
        #[cfg(test)]
        let prove_start = std::time::Instant::now();
        let zk_proof = self_prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain), step_entropy))?;
        #[cfg(test)]
        if inline_pcs_dir().is_some() {
            let dsig_slab::zk::ZkSlabOpening::Uniform(op) = &zk_proof.opening;
            eprintln!("inline PCS parent bits={} opening={} prove={:?}",
                op.batch.rounds.len(), zk_proof.opening.byte_len(), prove_start.elapsed());
        }

        Ok((
            ClosedFixedPointProof {
                steps,
                budget,
                leaf_book_digest: leaf_book,
                pre_state: front_pre,
                post_state: front_post,
                vp_link_bus_port: vp_port,
                root_matrix_claims,
                statement: exec.statement,
                zk_proof,
            },
            vp_open,
        ))
    }

    /// Verify a constant-arity [`ClosedFixedPointProof`] against `(expected_leaf_book, expected_budget,
    /// expected_pre_state, expected_post_state)` without walking the child tree.
    /// Work still depends on the proof, matrix groups and oracle evaluations.
    pub fn verify_fixed_point_zk(
        proof: &ClosedFixedPointProof,
        expected_leaf_book: &BinDigest,
        expected_budget: DagPcdSecurityBudget,
        expected_pre_state: [u64; 4],
        expected_post_state: [u64; 4],
        oracles: &[&dyn PublicMatrixOracle],
    ) -> Result<(), DagPcdError> {
        if proof.steps != 0 {
            return Err(DagPcdError::StatementMismatch("use verify_at for a chain"));
        }
        Self::verify_with_lookup(
            proof, expected_leaf_book, expected_budget, expected_pre_state, expected_post_state,
            fixed_point_semvm_verifier_program()?,
            |id| oracles.iter().copied().find(|o| o.matrix_id() == *id),
        )
    }

    fn verify_with_lookup<'a>(
        proof: &ClosedFixedPointProof,
        expected_leaf_book: &BinDigest,
        expected_budget: DagPcdSecurityBudget,
        expected_pre_state: [u64; 4],
        expected_post_state: [u64; 4],
        verifier: &SemVmProgram,
        lookup: impl Fn(&BinDigest) -> Option<&'a dyn PublicMatrixOracle>,
    ) -> Result<(), DagPcdError> {
        Self::check_public_claims(proof, expected_leaf_book, expected_budget,
            expected_pre_state, expected_post_state, verifier, lookup)?;
        let (_, profile, _) = encode_budget_word(expected_budget)?;
        verifier.verify(&proof.statement, &proof.zk_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Chain))?;
        Ok(())
    }

    // Both callers must additionally verify the SemVM proof. The recursive
    // prover does that while recording the pre-opening transcript.
    fn check_public_claims<'a>(
        proof: &ClosedFixedPointProof,
        expected_leaf_book: &BinDigest,
        expected_budget: DagPcdSecurityBudget,
        expected_pre_state: [u64; 4],
        expected_post_state: [u64; 4],
        verifier: &SemVmProgram,
        lookup: impl Fn(&BinDigest) -> Option<&'a dyn PublicMatrixOracle>,
    ) -> Result<(), DagPcdError> {
        check_steps(proof.steps, expected_budget)?;
        if proof.root_matrix_claims.is_empty() {
            return Err(DagPcdError::EmptyBatch);
        }
        if proof.budget != expected_budget
            || proof.leaf_book_digest != *expected_leaf_book
            || proof.pre_state != expected_pre_state
            || proof.post_state != expected_post_state
        {
            return Err(DagPcdError::StatementMismatch(
                "fixed-point proof public claim mismatch (budget, leaf_book, or pre/post state)",
            ));
        }
        if proof.vp_link_bus_port.direction != BusPortDir::Export
            || proof.vp_link_bus_port.schema != SCHEMA_FP_VP_BUS
        {
            return Err(DagPcdError::BusLinkMismatch("invalid FPVPBUS1 DRGLINK/BUS/v1 port"));
        }
        let st = &proof.statement;
        if st.outcome != SemOutcome::Ok || st.entry_region != 0 || st.arg0 != 0 || st.arg1 != 0 {
            return Err(DagPcdError::StatementMismatch("invalid fixed-point statement pins or outcome"));
        }
        let matrix_acc = compute_matrix_groups_digest(&proof.root_matrix_claims);
        let want_settled = fixed_point_settled_root(
            verifier.book_digest(),
            expected_leaf_book,
            expected_budget,
            expected_pre_state,
            expected_post_state,
            &proof.vp_link_bus_port.commit,
            matrix_acc,
            proof.steps,
        )?;
        if st.settled_root != want_settled {
            return Err(DagPcdError::StatementMismatch(
                "fixed-point statement settled_root does not match self_vk, leaf_vk, budget, frontier, vp_bus, and matrix_acc",
            ));
        }

        let mut acc = CarriedMatrixAccumulator::new();
        for g in &proof.root_matrix_claims {
            acc.extend([g.root_claim.clone()]);
        }
        let mut pending = acc.into_grouped_by_matrix();
        let mids: Vec<BinDigest> = pending.matrix_ids().copied().collect();
        for mid in &mids {
            let Some(oracle) = lookup(mid) else {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(CarriedMatrixError::MatrixMismatch));
            };
            if let Err(e) = pending.decide(oracle) {
                pending.discard_on_error();
                return Err(DagPcdError::CarriedMatrix(e));
            }
        }
        let _ = drglink_bus_commit48;
        Ok(())
    }
}


#[cfg(test)]
#[path = "fp_upgrade.rs"]
mod upgrade;

#[cfg(test)]
#[path = "fp_hol.rs"]
mod hol_pair;

#[cfg(test)]
#[path = "fp_journal.rs"]
pub(crate) mod journal;

#[cfg(test)]
#[path = "fp_lean_ties.rs"]
pub(crate) mod lean_ties;
