//! Post-Quantum 64-Bit `RV64IM` on `sem_vm` with `seL4` Guarded Page Tables (`GptCNode`) and
//! Zero-Copy `mmap`ed `DRGLINK/BUS/v1` Semantic Proof Objects.
//!
//! Single-source Lean 4 specification, `SemDsl` compiler, and soundness theorems:
//! - `panzk/lean/PanZk/Zkvm/Rv64ImGptSpec.lean` (`rv64Step`, `gptTranslate`,
//!   `gptTranslate_guard_skip_sound`, `gptTranslate_capability_no_ambient_authority`,
//!   `divu_witness_unique`, `rv64Step_preserves_x0_and_gpt`)
//! - `panzk/lean/PanZk/Zkvm/Rv64ImGptMmap.lean` (`rv64ImGptBook`,
//!   `mmap_verified_proof_object_bus_sound`, `liftRv64BasicBlock_refines_steps`)
//!
//! Zero handwritten Rust circuit constraints: [`pinned_rv64im_gpt_program`] loads the canonical
//! Lean-emitted 10-region `SVB6` book [`RV64IM_GPT_MMAP_SEMBOOK`] directly via
//! [`SemVmProgram::from_lean_book_bytes`] and proves executions in hiding `UniformPlan`
//! `BinZkProfile::Standard128` (`BinTarget::Qrom128`) post-quantum zero-knowledge alongside
//! [`dsig_slab::twist::UmemTwistCo`] and `.zolean` [`ZoleanCert`]. SemVM and Twist agree on
//! boundary roots. Twist does not yet check SemVM's ordered RAM event digest.

use std::sync::OnceLock;

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::Layout;
use dsig_slab::twist::{
    UmemChainError, UmemChainProof, params as twist_params, prove_umem_chain_from_states,
    segments as twist_segments, verify_umem_chain,
};
use dsig_twist::{Init, Op as TwistOp, TwistError, TwistParams, TwistWitness, UmemRoot, UmemUniformState};

use crate::ts12;
use crate::sem_vm::{
    SemExecution, SemOutcome, SemVmError, SemVmProgram, SemVmStatement,
    SemVmZkProof,
    SemHidingPolicy, SemProveOptions,
};
use crate::zolean::{
    BusPortDir, EMPTY_CTX_SENTINEL, HolographicEnv, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusPort,
    ZoleanBusWitness, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry,
    ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness,
};

/// Canonical Lean-emitted 10-region `SVB6` bytes of `PanZk.Zkvm.Rv64ImGptMmap.rv64ImGptBook`.
pub const RV64IM_GPT_MMAP_SEMBOOK: &[u8] =
    include_bytes!("../artifacts/rv64im/rv64im_gpt_mmap.sembook");

/// Domain tag `"RV64RMEV"` matching `PanZk.Zkvm.Rv64ImGptMmap.domRv64RamEv`.
pub const DOM_RV64_RAM_EV: u64 = 0x5256_3634_524D_4556;
/// Domain tag `"RV64MMHI"` matching `PanZk.Zkvm.Rv64ImGptMmap.domRv64MmapHi`.
pub const DOM_RV64_MMAP_HI: u64 = 0x5256_3634_4D4D_4849;
/// Domain tag `"RV64PRTL"` matching `PanZk.Zkvm.Rv64ImGptMmap.domRv64Portal`.
pub const DOM_RV64_PORTAL: u64 = 0x5256_3634_5052_544C;
/// Domain tag `"RV64PROG"` binding ELF text words + GPT address space + boot regs (`REVIEW_05 #6`).
pub const DOM_RV64_PROG: u64 = 0x5256_3634_5052_4F47;
/// Domain tag `"RV64STLD"` matching `PanZk.Zkvm.Rv64ImGptMmap.domRv64Settled`.
pub const DOM_RV64_SETTLED: u64 = 0x5256_3634_5354_4C44;
/// Domain tag compressing a 48-byte [`UmemRoot`] into a 256-bit `sem_vm` boundary root.
pub const DOM_RV64_UMEM_COMPRESS: u64 = 0x5256_3634_554D_454D;
/// Canonical `DRGLINK/BUS/v1` schema `"PRTLV1"` for semantic portal invocations.
pub const SCHEMA_PORTAL_BUS_V1: u64 = 0x0000_5052_544C_5631;

/// `.zolean` predicate constant ID `CertifiedMmapProofObj : Nat -> Nat -> Nat -> Nat -> Prop`.
pub const CERTIFIED_MMAP_OBJ_CONST_ID: u64 = 8101;
/// `.zolean` theorem constant ID `certified_mmap_proof_obj_axiom_free_thm`.
pub const CERTIFIED_MMAP_THM_CONST_ID: u64 = 8102;

/// `log2(16)` = `4` address bits for the 16-word (`128`-byte) `MutableTwistRam` stack/heap frame.
pub const RV64_TWIST_LOG_K: usize = 4;
/// Number of 64-bit words in the `MutableTwistRam` stack/heap frame (`16`).
pub const RV64_TWIST_WORDS: usize = 1 << RV64_TWIST_LOG_K;
/// `log2(16)` = `4` Twist cycle bits (`16` cycles).
pub const RV64_TWIST_LOG_T: usize = 4;
/// Number of Twist RAM cycles per batch (`16`).
pub const RV64_TWIST_CYCLES: usize = 1 << RV64_TWIST_LOG_T;

const DOM_LVL_NODE: u64 = 0x5A4C_4C56_4C4E_4431;
const DOM_EXPR_NODE: u64 = 0x5A4C_4558_504E_4431;

const SEED_DOM_MMAP_SALT: &[u8] = b"panzk-zkvm/rv64im_gpt/mmap_bus_salt/v1";
const SEED_DOM_PORTAL_SALT: &[u8] = b"panzk-zkvm/rv64im_gpt/portal_bus_salt/v1";
const SEED_DOM_INIT_RAM: &[u8] = b"panzk-zkvm/rv64im_gpt/init_ram/v1";
const SEED_DOM_TWIST: &[u8] = b"panzk-zkvm/rv64im_gpt/umem_twist/v1";
const SEED_DOM_SEMVM: &[u8] = b"panzk-zkvm/rv64im_gpt/sem_vm/v1";
const SEED_DOM_ZOLEAN: &[u8] = b"panzk-zkvm/rv64im_gpt/zolean/v1";

static PINNED_RV64IM_GPT_PROGRAM: OnceLock<SemVmProgram> = OnceLock::new();

fn os_fresh_seed(domain: &[u8], caller_entropy: [u8; 32]) -> Result<[u8; 32], Rv64GptError> {
    crate::fresh_zk_seed(domain, caller_entropy)
        .map_err(|e| Rv64GptError::EntropyUnavailable(e.to_string()))
}

pub use dsig_field::drglink::{digest48_to_words, words_to_digest48};

/// Errors produced by `RV64IM + GptCNode + Mmap` loading, execution, proving, or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rv64GptError {
    EntropyUnavailable(String),
    SemVm(SemVmError),
    Twist(TwistError),
    UmemChain(UmemChainError),
    Zolean(ZoleanError),
    InvalidElf(&'static str),
    GptFault(GptFault),
    GuestTrap(&'static str),
    StepBudgetExhausted(usize),
    CircuitTrapped(SemOutcome),
    BookDigestMismatch,
    InitialRamMismatch,
    InitialA0Mismatch,
    ProfileMismatch,
    SettledRootMismatch,
    BusPortLinkMismatch(&'static str),
    ZoleanCertMismatch(&'static str),
}

impl From<SemVmError> for Rv64GptError {
    fn from(e: SemVmError) -> Self {
        Self::SemVm(e)
    }
}

impl From<TwistError> for Rv64GptError {
    fn from(e: TwistError) -> Self {
        Self::Twist(e)
    }
}

impl From<UmemChainError> for Rv64GptError {
    fn from(e: UmemChainError) -> Self {
        Self::UmemChain(e)
    }
}

impl From<ZoleanError> for Rv64GptError {
    fn from(e: ZoleanError) -> Self {
        Self::Zolean(e)
    }
}

/// Load the canonical Lean-emitted `rv64im_gpt_mmap.sembook` (`SVB6`) once.
pub fn pinned_rv64im_gpt_program() -> Result<&'static SemVmProgram, Rv64GptError> {
    if let Some(p) = PINNED_RV64IM_GPT_PROGRAM.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(RV64IM_GPT_MMAP_SEMBOOK)?;
    Ok(PINNED_RV64IM_GPT_PROGRAM.get_or_init(|| parsed))
}

// =================================================================================================
// 1. `seL4`-Style Guarded Page Tables (`CapRights`, `FrameBacking`, `GptCNode`, `GptAddressSpace`)
// =================================================================================================

/// Capability permission bitmask matching `PanZk.Zkvm.Rv64ImGptMmap.CapRights`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CapRights(pub u64);

impl CapRights {
    pub const NONE: Self = Self(0);
    pub const PROT_READ: Self = Self(0x01);
    pub const PROT_WRITE: Self = Self(0x02);
    pub const PROT_EXEC: Self = Self(0x04);
    pub const MAP_VERIFIED_DATA: Self = Self(0x08);
    pub const CAP_INVOKE: Self = Self(0x10);
    pub const ALL: Self = Self(0x1F);

    #[inline]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    #[inline]
    pub const fn attenuate(self, child: Self) -> Self {
        Self(self.0 & child.0)
    }

    #[inline]
    pub const fn permits(self, req: Self) -> bool {
        (self.0 & req.0) == req.0
    }
}

impl core::ops::BitOr for CapRights {
    type Output = Self;
    fn bitor(self, rhs: Self) -> Self {
        self.union(rhs)
    }
}

/// Deterministic faults raised by [`GptAddressSpace::translate`], mirroring Lean `GptFault`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GptFault {
    InvalidGeometry,
    RootGuardMismatch,
    UnmappedSlot,
    LeafGuardMismatch,
    InsufficientRights,
    BackingDisciplineFault,
    OutOfBoundsWord,
}

/// Unified backing store of a Guarded Page Table leaf (`PanZk.Zkvm.Rv64ImGptMmap.FrameBacking`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrameBacking {
    /// Private read/write stack/heap page backed by `TwistCo` / `UmemTwistCo`.
    MutableTwistRam {
        ram_base_word: u64,
        num_words: u64,
    },
    /// Zero-copy read-only proof object (or `.text` code) mapped in the `PointerLinkCo` arena
    /// and bound to a 48-byte `DRGLINK/BUS/v1` `bus_port_commit48`.
    MmapVerifiedProofData {
        words: Vec<u64>,
        obj_digest48: BinDigest,
        bus_port_commit48: BinDigest,
        schema_tag: u64,
        const_id: u64,
        bus_salt: [u64; 4],
    },
    /// Capability-mapped native `SemDsl` / `.zolean` accelerator portal (`PROT_EXEC | CAP_INVOKE`).
    MmapSemanticPortal {
        portal_id: u64,
        bus_port_commit48: BinDigest,
        schema_tag: u64,
        bus_salt: [u64; 4],
    },
}

impl FrameBacking {
    pub const fn kind_tag(&self) -> u64 {
        match self {
            FrameBacking::MutableTwistRam { .. } => 0,
            FrameBacking::MmapVerifiedProofData { .. } => 1,
            FrameBacking::MmapSemanticPortal { .. } => 2,
        }
    }

    pub fn num_words(&self) -> u64 {
        match self {
            FrameBacking::MutableTwistRam { num_words, .. } => *num_words,
            FrameBacking::MmapVerifiedProofData { words, .. } => words.len() as u64,
            FrameBacking::MmapSemanticPortal { .. } => 1,
        }
    }
}

/// `seL4`-style Guarded Page Table leaf capability node (`GptCNode`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GptCNode {
    pub guard: u64,
    pub guard_bits: u64,
    pub radix_bits: u64,
    pub rights: CapRights,
    pub backing: FrameBacking,
}

/// Resolved virtual address descriptor from [`GptAddressSpace::translate`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GptResolved<'a> {
    pub slot_idx: usize,
    pub leaf: &'a GptCNode,
    pub eff_rights: CapRights,
    pub byte_offset: u64,
    pub word_idx: u64,
    pub byte_in_word: u64,
}

/// 2-level path-compressed 64-bit `seL4` Guarded Page Table address & capability space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GptAddressSpace {
    pub root_guard: u64,
    pub root_guard_bits: u64,
    pub root_radix_bits: u64,
    pub root_rights: CapRights,
    pub slots: Vec<Option<GptCNode>>,
}

#[inline]
fn bit_mask64(width: u64) -> u64 {
    if width >= 64 {
        u64::MAX
    } else if width == 0 {
        0
    } else {
        (1u64 << width) - 1
    }
}

impl GptAddressSpace {
    /// Standard 64-bit `seL4` path-compressed layout:
    /// - `29` root guard bits (`0xFE0` -> window `0x0000_7F00_0000_0000 .. 0x0000_7F07_FFFF_FFFF`),
    /// - `3` root radix bits (`8` slots `0..7`),
    /// - `20` leaf guard bits + `12` leaf radix bits (`4 KiB` frames) per slot (`29+3+20+12 = 64`).
    pub fn standard_64bit() -> Self {
        Self {
            root_guard: 0xFE0,
            root_guard_bits: 29,
            root_radix_bits: 3,
            root_rights: CapRights::ALL,
            slots: vec![None; 8],
        }
    }

    pub fn map_slot(&mut self, slot_idx: usize, node: GptCNode) {
        assert!(slot_idx < self.slots.len(), "GptCNode slot out of range");
        self.slots[slot_idx] = Some(node);
    }

    /// Virtual base address of `(slot_idx, leaf_guard)` in this `GptAddressSpace`.
    pub fn slot_vaddr(&self, slot_idx: usize, leaf_guard: u64, leaf_radix_bits: u64) -> u64 {
        let rg_shift = 64 - self.root_guard_bits;
        let rr_shift = 64 - (self.root_guard_bits + self.root_radix_bits);
        (self.root_guard << rg_shift) | ((slot_idx as u64) << rr_shift) | (leaf_guard << leaf_radix_bits)
    }

    /// Exact Rust mirror of Lean `PanZk.Zkvm.Rv64ImGptMmap.gptTranslate`.
    pub fn translate(&self, vaddr: u64, req_rights: CapRights) -> Result<GptResolved<'_>, GptFault> {
        let rg = self.root_guard_bits;
        let rr = self.root_radix_bits;
        if rg + rr > 64 {
            return Err(GptFault::InvalidGeometry);
        }
        let rg_shift = 64 - rg;
        let rr_shift = 64 - (rg + rr);
        if (((vaddr >> rg_shift) & bit_mask64(rg)) ^ self.root_guard) != 0 {
            return Err(GptFault::RootGuardMismatch);
        }
        let slot_idx = ((vaddr >> rr_shift) & bit_mask64(rr)) as usize;
        let Some(Some(leaf)) = self.slots.get(slot_idx) else {
            return Err(GptFault::UnmappedSlot);
        };
        let lg = leaf.guard_bits;
        let lr = leaf.radix_bits;
        if rg + rr + lg + lr != 64 || lr < 3 {
            return Err(GptFault::InvalidGeometry);
        }
        if (((vaddr >> lr) & bit_mask64(lg)) ^ leaf.guard) != 0 {
            return Err(GptFault::LeafGuardMismatch);
        }
        let eff_rights = self.root_rights.attenuate(leaf.rights);
        if !eff_rights.permits(req_rights) {
            return Err(GptFault::InsufficientRights);
        }
        let discipline_ok = match &leaf.backing {
            FrameBacking::MutableTwistRam { .. } => {
                (req_rights.0 & CapRights::CAP_INVOKE.0) == 0
            }
            FrameBacking::MmapVerifiedProofData { .. } => {
                (req_rights.0 & (CapRights::PROT_WRITE.0 | CapRights::CAP_INVOKE.0)) == 0
                    && eff_rights.permits(CapRights::MAP_VERIFIED_DATA)
            }
            FrameBacking::MmapSemanticPortal { .. } => {
                (req_rights.0 & CapRights::PROT_WRITE.0) == 0
                    && req_rights.permits(CapRights::PROT_EXEC | CapRights::CAP_INVOKE)
            }
        };
        if !discipline_ok {
            return Err(GptFault::BackingDisciplineFault);
        }
        let byte_offset = vaddr & bit_mask64(lr);
        let word_idx = byte_offset >> 3;
        let byte_in_word = byte_offset & 7;
        if word_idx >= leaf.backing.num_words() {
            return Err(GptFault::OutOfBoundsWord);
        }
        Ok(GptResolved {
            slot_idx,
            leaf,
            eff_rights,
            byte_offset,
            word_idx,
            byte_in_word,
        })
    }
}

// =================================================================================================
// 2. Standard 32-Bit `RV64IM` Machine-Code Encoders (`encode_rv64_*`) & `ELF64` (`EM_RISCV`) Loader
// =================================================================================================

#[inline]
pub const fn encode_rv64_r(opcode: u32, rd: u8, funct3: u32, rs1: u8, rs2: u8, funct7: u32) -> u32 {
    (opcode & 0x7F)
        | (((rd as u32) & 0x1F) << 7)
        | ((funct3 & 0x7) << 12)
        | (((rs1 as u32) & 0x1F) << 15)
        | (((rs2 as u32) & 0x1F) << 20)
        | ((funct7 & 0x7F) << 25)
}

#[inline]
pub const fn encode_rv64_i(opcode: u32, rd: u8, funct3: u32, rs1: u8, imm12: i16) -> u32 {
    let u = (imm12 as u32) & 0xFFF;
    (opcode & 0x7F)
        | (((rd as u32) & 0x1F) << 7)
        | ((funct3 & 0x7) << 12)
        | (((rs1 as u32) & 0x1F) << 15)
        | (u << 20)
}

#[inline]
pub const fn encode_rv64_s(opcode: u32, funct3: u32, rs1: u8, rs2: u8, imm12: i16) -> u32 {
    let u = (imm12 as u32) & 0xFFF;
    let lo = u & 0x1F;
    let hi = (u >> 5) & 0x7F;
    (opcode & 0x7F)
        | (lo << 7)
        | ((funct3 & 0x7) << 12)
        | (((rs1 as u32) & 0x1F) << 15)
        | (((rs2 as u32) & 0x1F) << 20)
        | (hi << 25)
}

#[inline]
pub const fn encode_rv64_b(opcode: u32, funct3: u32, rs1: u8, rs2: u8, imm13: i16) -> u32 {
    let u = (imm13 as u32) & 0x1FFE;
    let b12 = (u >> 12) & 1;
    let b11 = (u >> 11) & 1;
    let b10_5 = (u >> 5) & 0x3F;
    let b4_1 = (u >> 1) & 0xF;
    (opcode & 0x7F)
        | (b11 << 7)
        | (b4_1 << 8)
        | ((funct3 & 0x7) << 12)
        | (((rs1 as u32) & 0x1F) << 15)
        | (((rs2 as u32) & 0x1F) << 20)
        | (b10_5 << 25)
        | (b12 << 31)
}

#[inline]
pub const fn encode_rv64_u(opcode: u32, rd: u8, imm20_shifted: u32) -> u32 {
    (opcode & 0x7F) | (((rd as u32) & 0x1F) << 7) | (imm20_shifted & 0xFFFF_F000)
}

#[inline]
pub const fn encode_rv64_j(opcode: u32, rd: u8, imm21: i32) -> u32 {
    let u = (imm21 as u32) & 0x1F_FFFE;
    let j20 = (u >> 20) & 1;
    let j19_12 = (u >> 12) & 0xFF;
    let j11 = (u >> 11) & 1;
    let j10_1 = (u >> 1) & 0x3FF;
    (opcode & 0x7F)
        | (((rd as u32) & 0x1F) << 7)
        | (j19_12 << 12)
        | (j11 << 20)
        | (j10_1 << 21)
        | (j20 << 31)
}

// `AluBitImm` family (`R_2`):
pub const fn encode_rv64_lui(rd: u8, upper32: u32) -> u32 { encode_rv64_u(0x37, rd, upper32) }
pub const fn encode_rv64_auipc(rd: u8, upper32: u32) -> u32 { encode_rv64_u(0x17, rd, upper32) }
pub const fn encode_rv64_addi(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x13, rd, 0, rs1, imm12) }
pub const fn encode_rv64_sltiu(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x13, rd, 3, rs1, imm12) }
pub const fn encode_rv64_xori(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x13, rd, 4, rs1, imm12) }
pub const fn encode_rv64_ori(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x13, rd, 6, rs1, imm12) }
pub const fn encode_rv64_andi(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x13, rd, 7, rs1, imm12) }
pub const fn encode_rv64_slli(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x13, rd, 1, rs1, (shamt & 0x3F) as i16) }
pub const fn encode_rv64_srli(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x13, rd, 5, rs1, (shamt & 0x3F) as i16) }
pub const fn encode_rv64_srai(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x13, rd, 5, rs1, ((shamt & 0x3F) as i16) | 0x400) }
pub const fn encode_rv64_addiw(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x1B, rd, 0, rs1, imm12) }
pub const fn encode_rv64_slliw(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x1B, rd, 1, rs1, (shamt & 0x1F) as i16) }
pub const fn encode_rv64_srliw(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x1B, rd, 5, rs1, (shamt & 0x1F) as i16) }
pub const fn encode_rv64_sraiw(rd: u8, rs1: u8, shamt: u8) -> u32 { encode_rv64_i(0x1B, rd, 5, rs1, ((shamt & 0x1F) as i16) | 0x400) }
pub const fn encode_rv64_sll(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 1, rs1, rs2, 0x00) }
pub const fn encode_rv64_sltu(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 3, rs1, rs2, 0x00) }
pub const fn encode_rv64_xor(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 4, rs1, rs2, 0x00) }
pub const fn encode_rv64_srl(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 5, rs1, rs2, 0x00) }
pub const fn encode_rv64_sra(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 5, rs1, rs2, 0x20) }
pub const fn encode_rv64_or(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 6, rs1, rs2, 0x00) }
pub const fn encode_rv64_and(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 7, rs1, rs2, 0x00) }

// `AddSubBranch` family (`R_3`):
pub const fn encode_rv64_add(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 0, rs1, rs2, 0x00) }
pub const fn encode_rv64_sub(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 0, rs1, rs2, 0x20) }
pub const fn encode_rv64_slt(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 2, rs1, rs2, 0x00) }
pub const fn encode_rv64_addw(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x3B, rd, 0, rs1, rs2, 0x00) }
pub const fn encode_rv64_subw(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x3B, rd, 0, rs1, rs2, 0x20) }
pub const fn encode_rv64_beq(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 0, rs1, rs2, off13) }
pub const fn encode_rv64_bne(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 1, rs1, rs2, off13) }
pub const fn encode_rv64_blt(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 4, rs1, rs2, off13) }
pub const fn encode_rv64_bge(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 5, rs1, rs2, off13) }
pub const fn encode_rv64_bltu(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 6, rs1, rs2, off13) }
pub const fn encode_rv64_bgeu(rs1: u8, rs2: u8, off13: i16) -> u32 { encode_rv64_b(0x63, 7, rs1, rs2, off13) }
pub const fn encode_rv64_jal(rd: u8, off21: i32) -> u32 { encode_rv64_j(0x6F, rd, off21) }
pub const fn encode_rv64_jalr(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x67, rd, 0, rs1, imm12) }

// `MulDiv` family (`R_4`):
pub const fn encode_rv64_mul(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 0, rs1, rs2, 0x01) }
pub const fn encode_rv64_mulhu(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 3, rs1, rs2, 0x01) }
pub const fn encode_rv64_divu(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 5, rs1, rs2, 0x01) }
pub const fn encode_rv64_remu(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x33, rd, 7, rs1, rs2, 0x01) }
pub const fn encode_rv64_mulw(rd: u8, rs1: u8, rs2: u8) -> u32 { encode_rv64_r(0x3B, rd, 0, rs1, rs2, 0x01) }

// `GptLoadStore` family (`R_5`):
pub const fn encode_rv64_ld(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x03, rd, 3, rs1, imm12) }
pub const fn encode_rv64_lw(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x03, rd, 2, rs1, imm12) }
pub const fn encode_rv64_lwu(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x03, rd, 6, rs1, imm12) }
pub const fn encode_rv64_lbu(rd: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_i(0x03, rd, 4, rs1, imm12) }
pub const fn encode_rv64_sd(rs2: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_s(0x23, 3, rs1, rs2, imm12) }
pub const fn encode_rv64_sw(rs2: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_s(0x23, 2, rs1, rs2, imm12) }
pub const fn encode_rv64_sb(rs2: u8, rs1: u8, imm12: i16) -> u32 { encode_rv64_s(0x23, 0, rs1, rs2, imm12) }

// `SYSTEM` / `PortalCall` (`ECALL`):
pub const fn encode_rv64_ecall() -> u32 { 0x0000_0073 }

/// Pack a slice of 32-bit little-endian `RV64IM` instruction words into dense 64-bit arena words
/// (`2` instructions per `u64`, zero-padded to an even number of `u64` words for `hashReadW`).
pub fn pack_rv64_code_words(insts: &[u32]) -> Vec<u64> {
    let mut words = Vec::with_capacity(insts.len().div_ceil(2) + 1);
    for pair in insts.chunks(2) {
        let lo = pair[0] as u64;
        let hi = pair.get(1).copied().unwrap_or(0) as u64;
        words.push(lo | (hi << 32));
    }
    if !words.len().is_multiple_of(2) {
        words.push(0);
    }
    words
}

///Parsed 64-bit RISC-V `ELF64` (`EM_RISCV = 243`) executable `.text` image.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedRv64Elf {
    pub entry_vaddr: u64,
    pub text_vaddr: u64,
    pub code_words64: Vec<u64>,
    pub num_insts: usize,
}

/// Build a canonical 64-bit little-endian `ELF64` (`EM_RISCV = 243`, `ET_EXEC = 2`, `PT_LOAD = 1`
/// with `PF_R | PF_X`) binary containing `insts` at `text_vaddr`.
pub fn build_rv64_mini_elf64(entry_vaddr: u64, text_vaddr: u64, insts: &[u32]) -> Vec<u8> {
    let code_bytes_len = (insts.len() * 4) as u64;
    let ehdr_len = 64u64;
    let phdr_len = 56u64;
    let text_file_off = ehdr_len + phdr_len; // 120 bytes
    let mut out = Vec::with_capacity((text_file_off + code_bytes_len) as usize);

    // 64-byte `Elf64_Ehdr`:
    out.extend_from_slice(b"\x7FELF");
    out.push(2); // EI_CLASS = ELFCLASS64
    out.push(1); // EI_DATA  = ELFDATA2LSB
    out.push(1); // EI_VERSION = EV_CURRENT
    out.extend_from_slice(&[0u8; 9]); // padding
    out.extend_from_slice(&2u16.to_le_bytes()); // e_type = ET_EXEC
    out.extend_from_slice(&243u16.to_le_bytes()); // e_machine = EM_RISCV (243)
    out.extend_from_slice(&1u32.to_le_bytes()); // e_version = 1
    out.extend_from_slice(&entry_vaddr.to_le_bytes()); // e_entry
    out.extend_from_slice(&ehdr_len.to_le_bytes()); // e_phoff = 64
    out.extend_from_slice(&0u64.to_le_bytes()); // e_shoff = 0
    out.extend_from_slice(&0u32.to_le_bytes()); // e_flags = 0
    out.extend_from_slice(&64u16.to_le_bytes()); // e_ehsize = 64
    out.extend_from_slice(&56u16.to_le_bytes()); // e_phentsize = 56
    out.extend_from_slice(&1u16.to_le_bytes()); // e_phnum = 1
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shentsize
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shnum
    out.extend_from_slice(&0u16.to_le_bytes()); // e_shstrndx
    debug_assert_eq!(out.len(), 64);

    // 56-byte `Elf64_Phdr` (`PT_LOAD = 1`, `PF_X | PF_R = 5`):
    out.extend_from_slice(&1u32.to_le_bytes()); // p_type = PT_LOAD
    out.extend_from_slice(&5u32.to_le_bytes()); // p_flags = PF_R | PF_X
    out.extend_from_slice(&text_file_off.to_le_bytes()); // p_offset
    out.extend_from_slice(&text_vaddr.to_le_bytes()); // p_vaddr
    out.extend_from_slice(&text_vaddr.to_le_bytes()); // p_paddr
    out.extend_from_slice(&code_bytes_len.to_le_bytes()); // p_filesz
    out.extend_from_slice(&code_bytes_len.to_le_bytes()); // p_memsz
    out.extend_from_slice(&4096u64.to_le_bytes()); // p_align

    for &inst in insts {
        out.extend_from_slice(&inst.to_le_bytes());
    }
    out
}

/// Parse and validate a 64-bit little-endian RISC-V `ELF64` (`EM_RISCV = 243`) binary, extracting
/// its executable `PT_LOAD` (`PF_X`) segment directly into packed 64-bit arena words.
pub fn load_rv64_mini_elf64(elf: &[u8]) -> Result<ParsedRv64Elf, Rv64GptError> {
    if elf.len() < 120 || &elf[0..4] != b"\x7FELF" {
        return Err(Rv64GptError::InvalidElf("missing ELF64 magic or header"));
    }
    if elf[4] != 2 || elf[5] != 1 {
        return Err(Rv64GptError::InvalidElf("must be ELFCLASS64 little-endian"));
    }
    let machine = u16::from_le_bytes(elf[18..20].try_into().unwrap());
    if machine != 243 {
        return Err(Rv64GptError::InvalidElf("e_machine must be EM_RISCV (243)"));
    }
    let entry_vaddr = u64::from_le_bytes(elf[24..32].try_into().unwrap());
    let phoff = u64::from_le_bytes(elf[32..40].try_into().unwrap()) as usize;
    let phentsize = u16::from_le_bytes(elf[54..56].try_into().unwrap()) as usize;
    let phnum = u16::from_le_bytes(elf[56..58].try_into().unwrap()) as usize;
    if phentsize < 56 || phnum == 0 || phoff + phentsize * phnum > elf.len() {
        return Err(Rv64GptError::InvalidElf("invalid ELF64 program header table"));
    }
    for i in 0..phnum {
        let ph = &elf[phoff + i * phentsize..phoff + (i + 1) * phentsize];
        let p_type = u32::from_le_bytes(ph[0..4].try_into().unwrap());
        let p_flags = u32::from_le_bytes(ph[4..8].try_into().unwrap());
        if p_type == 1 && (p_flags & 1) != 0 {
            let p_offset = u64::from_le_bytes(ph[8..16].try_into().unwrap()) as usize;
            let p_vaddr = u64::from_le_bytes(ph[16..24].try_into().unwrap());
            let p_filesz = u64::from_le_bytes(ph[32..40].try_into().unwrap()) as usize;
            if p_filesz == 0 || !p_filesz.is_multiple_of(4) || p_offset + p_filesz > elf.len() {
                return Err(Rv64GptError::InvalidElf("invalid executable PT_LOAD segment size"));
            }
            let raw = &elf[p_offset..p_offset + p_filesz];
            let insts: Vec<u32> = raw
                .chunks_exact(4)
                .map(|c| u32::from_le_bytes(c.try_into().unwrap()))
                .collect();
            return Ok(ParsedRv64Elf {
                entry_vaddr,
                text_vaddr: p_vaddr,
                code_words64: pack_rv64_code_words(&insts),
                num_insts: insts.len(),
            });
        }
    }
    Err(Rv64GptError::InvalidElf("no executable PT_LOAD segment found"))
}

// =================================================================================================
// 3. `DRGLINK/BUS/v1` 48-Byte Commitments, `.zolean` Proof-Object Bridge, & Native Portal Eval
// =================================================================================================

/// Same port as Lean `rv64BusCommit48` and `ZoleanBusWitness::commit48`.
pub use crate::drglink_bus_commit48 as rv64_bus_commit48;

/// Compute 48-byte `objDigest48` + 256-bit `dLo` over an 8-word zero-copy `MmapVerifiedProofData` frame.
pub fn mmap_obj_digest48(words8: &[u64; 8]) -> ([u64; 4], BinDigest) {
    let d_lo = ts12(*words8);
    let d_hi = ts12([
        DOM_RV64_MMAP_HI,
        8,
        words8[0] ^ words8[4],
        words8[1] ^ words8[5],
        words8[2] ^ words8[6],
        words8[3] ^ words8[7],
        d_lo[0],
        d_lo[1],
    ]);
    (
        d_lo,
        words_to_digest48([d_lo[0], d_lo[1], d_lo[2], d_lo[3], d_hi[0], d_hi[1]]),
    )
}

/// Compute `.zolean` `rv64PredExprHashDirect` for `App^4 (Const const_id []) (LitNat w0..w3)`.
pub fn rv64_pred_expr_hash(const_id: u64, words: [u64; 4]) -> [u64; 4] {
    let lu = ts12([DOM_LVL_NODE, 5, 0, 0, 0, 0, 0, 0]);
    let mut cur = ts12([DOM_EXPR_NODE, 3, const_id, 0, lu[0], lu[1], lu[2], lu[3]]);
    for w in words {
        let lit = ts12([DOM_EXPR_NODE, 8, w, 0, 0, 0, 0, 0]);
        let pair = ts12([cur[0], cur[1], cur[2], cur[3], lit[0], lit[1], lit[2], lit[3]]);
        cur = ts12([DOM_EXPR_NODE, 4, pair[0], pair[1], pair[2], pair[3], 0, 0]);
    }
    cur
}

/// Native `SemDsl` semantic portal accelerator (`PanZk.Zkvm.Rv64ImGptMmap.evalNativePortal`).
pub fn eval_native_portal(portal_id: u64, a0: u64, a1: u64) -> (u64, u64) {
    let prod = (a0 as u128) * (a1 as u128);
    let prod_lo = prod as u64;
    let prod_hi = (prod >> 64) as u64;
    let d = ts12([DOM_RV64_PORTAL, portal_id, a0, a1, prod_lo, prod_hi, 0, 1]);
    (d[0] ^ prod_lo, d[1] ^ prod_hi)
}

/// Compute the 256-bit `DRGLINK/BUS/v1` payload for a `PortalCall` invocation (`R_6`).
pub fn portal_call_payload(portal_id: u64, a0: u64, a1: u64, ret_a0: u64, ret_a1: u64) -> [u64; 4] {
    ts12([DOM_RV64_PORTAL, portal_id, a0, a1, ret_a0, ret_a1, 0, 2])
}

/// Compress a 48-byte `UmemTwistCo` [`UmemRoot`] into a canonical 256-bit `sem_vm` boundary root.
pub fn compress_rv64_umem_root(root: UmemRoot) -> [u64; 4] {
    let mut words = [0u64; 6];
    for (i, chunk) in root.as_bytes().chunks_exact(8).enumerate().take(6) {
        words[i] = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    ts12([
        DOM_RV64_UMEM_COMPRESS,
        u64::from(root.tag()),
        words[0],
        words[1],
        words[2],
        words[3],
        words[4],
        words[5],
    ])
}

/// Canonical code-and-GPT statement digest matching `R_0` + `R_9` (`rv64_gpt_code_hash`) in Lean.
pub fn compute_rv64_program_gpt_digest(
    gpt: &GptAddressSpace,
    boot: &Rv64BootRegs,
) -> Result<[u64; 4], Rv64GptError> {
    let b1 = ts12([
        DOM_RV64_PROG,
        gpt.root_guard,
        gpt.root_guard_bits,
        gpt.root_radix_bits,
        gpt.root_rights.0,
        gpt.slots.len() as u64,
        boot.init_pc,
        boot.sp,
    ]);
    let mut acc = ts12([b1[0], b1[1], b1[2], b1[3], boot.a1, boot.a2, boot.a3, boot.a7]);
    for (idx, slot) in gpt.slots.iter().enumerate() {
        let (g, gb, rb, rts, kind, n_w, backing_id) = match slot {
            None => (0, 0, 0, 0, 0, 0, 0),
            Some(leaf) => {
                let (kind, n_w, backing_id) = match &leaf.backing {
                    FrameBacking::MutableTwistRam { ram_base_word, num_words } => {
                        (0, *num_words, *ram_base_word)
                    }
                    FrameBacking::MmapVerifiedProofData { words, .. } => (1, words.len() as u64, 0),
                    FrameBacking::MmapSemanticPortal { portal_id, .. } => (2, 1, *portal_id),
                };
                (leaf.guard, leaf.guard_bits, leaf.radix_bits, leaf.rights.0, kind, n_w, backing_id)
            }
        };
        let h1 = ts12([acc[0], acc[1], acc[2], acc[3], g, gb, rb, rts]);
        acc = ts12([h1[0], h1[1], h1[2], h1[3], kind, n_w, idx as u64, backing_id]);
    }
    let text_words = match gpt.slots.get(1).and_then(|s| s.as_ref()) {
        Some(GptCNode { backing: FrameBacking::MmapVerifiedProofData { words, .. }, .. }) => words,
        _ => return Err(Rv64GptError::InvalidElf("GPT slot 1 must hold MmapVerifiedProofData text")),
    };
    let n_pairs = text_words.len().div_ceil(2);
    for p in 0..n_pairs {
        let cw0 = text_words[2 * p];
        let cw1 = text_words.get(2 * p + 1).copied().unwrap_or(0);
        acc = ts12([acc[0], acc[1], acc[2], acc[3], cw0, cw1, p as u64, 1]);
    }
    Ok(acc)
}

/// Exact Rust mirror of Lean `PanZk.Zkvm.Rv64ImGptMmap.rv64SettledRoot`.
pub fn rv64_settled_root(
    pre_mem: [u64; 4],
    post_mem: [u64; 4],
    program_gpt_digest: [u64; 4],
    ev_acc: [u64; 4],
    final_a0: u64,
    mmap_c48: &BinDigest,
    portal_c48: &BinDigest,
) -> [u64; 4] {
    let mw = digest48_to_words(mmap_c48);
    let pw = digest48_to_words(portal_c48);
    let mem_h = ts12([
        pre_mem[0], pre_mem[1], pre_mem[2], pre_mem[3],
        post_mem[0], post_mem[1], post_mem[2], post_mem[3],
    ]);
    let m_bus = ts12([
        DOM_RV64_SETTLED,
        final_a0,
        mw[0], mw[1], mw[2], mw[3], mw[4], mw[5],
    ]);
    let p_bus = ts12([
        DOM_RV64_SETTLED ^ 1,
        ev_acc[0] ^ ev_acc[1],
        pw[0], pw[1], pw[2], pw[3], pw[4], pw[5],
    ]);
    let bp_h = ts12([
        m_bus[0], m_bus[1], m_bus[2], m_bus[3],
        p_bus[0], p_bus[1], p_bus[2], p_bus[3],
    ]);
    let ev_prog_h = ts12([
        program_gpt_digest[0], program_gpt_digest[1], program_gpt_digest[2], program_gpt_digest[3],
        ev_acc[0], ev_acc[1], ev_acc[2], ev_acc[3],
    ]);
    let io_h = ts12([
        ev_prog_h[0], ev_prog_h[1], ev_prog_h[2], ev_prog_h[3],
        bp_h[0], bp_h[1], bp_h[2], bp_h[3],
    ]);
    ts12([
        mem_h[0], mem_h[1], mem_h[2], mem_h[3],
        io_h[0], io_h[1], io_h[2], io_h[3],
    ])
}

// =================================================================================================
// 4. Native 64-Bit `RV64IM` Reference Executor, Twist RAM Tracer, & `sem_vm` Arena Builder
// =================================================================================================

#[inline]
fn sext32(w: u64) -> u64 {
    ((w as u32) as i32 as i64) as u64
}

#[inline]
fn imm_i(inst: u32) -> u64 {
    (((inst as i32) >> 20) as i64) as u64
}

#[inline]
fn imm_s(inst: u32) -> u64 {
    let raw = (((inst >> 25) & 0x7F) << 5) | ((inst >> 7) & 0x1F);
    ((((raw as i32) << 20) >> 20) as i64) as u64
}

#[inline]
fn imm_b(inst: u32) -> u64 {
    let b12 = (inst >> 31) & 1;
    let b11 = (inst >> 7) & 1;
    let b10_5 = (inst >> 25) & 0x3F;
    let b4_1 = (inst >> 8) & 0xF;
    let raw = (b12 << 12) | (b11 << 11) | (b10_5 << 5) | (b4_1 << 1);
    ((((raw as i32) << 19) >> 19) as i64) as u64
}

#[inline]
fn imm_u(inst: u32) -> u64 {
    (((inst & 0xFFFF_F000) as i32) as i64) as u64
}

#[inline]
fn imm_j(inst: u32) -> u32 {
    let j20 = (inst >> 31) & 1;
    let j19_12 = (inst >> 12) & 0xFF;
    let j11 = (inst >> 20) & 1;
    let j10_1 = (inst >> 21) & 0x3FF;
    (j20 << 20) | (j19_12 << 12) | (j11 << 11) | (j10_1 << 1)
}

#[inline]
fn imm_j64(inst: u32) -> u64 {
    let raw = imm_j(inst);
    ((((raw as i32) << 11) >> 11) as i64) as u64
}

/// Initial guest architectural inputs (`x0` is hardwired `0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rv64BootRegs {
    pub init_pc: u64,
    pub sp: u64,  // x2
    pub a0: u64,  // x10
    pub a1: u64,  // x11
    pub a2: u64,  // x12 (`mmap` proof-object virtual base)
    pub a3: u64,  // x13 (`MmapSemanticPortal` virtual base)
    pub a7: u64,  // x17 (`93` = `SYS_exit` or portal vaddr)
}

/// Per-step hint tuple recorded during native `RV64IM` execution for `rv64_step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rv64StepHint {
    pub hint0: u64,
    pub hint1: u64,
    pub is_portal_jalr: u64,
}

/// Complete traced execution of a 64-bit `RV64IM` guest over [`GptAddressSpace`].
#[derive(Clone, Debug)]
pub struct Rv64ExecutionTrace {
    pub final_regs: [u64; 32],
    pub final_pc: u64,
    pub final_a0: u64,
    pub steps_executed: usize,
    pub mmap_loads_executed: usize,
    pub twist_events_emitted: usize,
    pub portal_calls_executed: usize,
    pub init_ram: [u64; RV64_TWIST_WORDS],
    pub final_ram: [u64; RV64_TWIST_WORDS],
    pub twist_ops: Vec<TwistOp>,
    pub final_ev_acc: [u64; 4],
    pub step_hints: Vec<Rv64StepHint>,
    pub last_portal_args_rets: Option<(u64, u64, u64, u64, u64)>,
}

fn twist_cell(base: u64, offset: u64) -> Result<usize, Rv64GptError> {
    base.checked_add(offset)
        .and_then(|cell| usize::try_from(cell).ok())
        .filter(|&cell| cell < RV64_TWIST_WORDS)
        .ok_or(Rv64GptError::GptFault(GptFault::OutOfBoundsWord))
}

type PortalTuple = (u64, u64, u64, u64, u64);

// The current certificate carries one portal commitment. Identical invocations
// share it. A second distinct invocation needs a different certificate format.
fn trace_portal(
    seen: &mut Option<PortalTuple>,
    id: u64,
    a0: u64,
    a1: u64,
) -> Result<(u64, u64), Rv64GptError> {
    if let Some((old_id, x, y, r0, r1)) = *seen {
        if (old_id, x, y) != (id, a0, a1) {
            return Err(Rv64GptError::GuestTrap("multiple distinct portal calls are unsupported"));
        }
        return Ok((r0, r1));
    }
    let (r0, r1) = eval_native_portal(id, a0, a1);
    *seen = Some((id, a0, a1, r0, r1));
    Ok((r0, r1))
}

/// Execute and trace a 64-bit `RV64IM` guest program over `gpt` and initial `MutableTwistRam`
/// image `init_ram`, enforcing `x0 == 0`, `GptCNode` capability checks, zero-copy `MmapVerifiedProofData`
/// loads (`0` Twist RAM events), `TwistOp` tracking on `MutableTwistRam`, and native `PortalCall`.
pub fn trace_rv64_guest(
    gpt: &GptAddressSpace,
    boot: &Rv64BootRegs,
    init_ram: [u64; RV64_TWIST_WORDS],
    max_steps: usize,
) -> Result<Rv64ExecutionTrace, Rv64GptError> {
    let mut regs = [0u64; 32];
    regs[2] = boot.sp;
    regs[10] = boot.a0;
    regs[11] = boot.a1;
    regs[12] = boot.a2;
    regs[13] = boot.a3;
    regs[17] = boot.a7;
    let mut pc = boot.init_pc;
    let mut ram = init_ram;
    let mut twist_ops = Vec::new();
    let mut ev_acc = [DOM_RV64_RAM_EV, boot.init_pc, boot.a0, 0];
    let mut step_hints = Vec::new();
    let mut mmap_loads_executed = 0usize;
    let mut twist_events_emitted = 0usize;
    let mut portal_calls_executed = 0usize;
    let mut last_portal_args_rets = None;

    for step_idx in 0..max_steps {
        regs[0] = 0;
        if (pc & 3) != 0 {
            return Err(Rv64GptError::GuestTrap("misaligned pc"));
        }
        let f_res = gpt
            .translate(pc, CapRights::PROT_EXEC)
            .map_err(Rv64GptError::GptFault)?;
        let code64 = match &f_res.leaf.backing {
            FrameBacking::MmapVerifiedProofData { words, .. } => words[f_res.word_idx as usize],
            _ => return Err(Rv64GptError::GuestTrap("instruction fetch from non-code frame")),
        };
        let inst = if (pc & 4) == 0 {
            code64 as u32
        } else {
            (code64 >> 32) as u32
        };

        let op = inst & 0x7F;
        let rd = ((inst >> 7) & 0x1F) as usize;
        let f3 = (inst >> 12) & 0x7;
        let rs1 = ((inst >> 15) & 0x1F) as usize;
        let rs2 = ((inst >> 20) & 0x1F) as usize;
        let f7 = (inst >> 25) & 0x7F;
        let rs1_val = if rs1 == 0 { 0 } else { regs[rs1] };
        let rs2_val = if rs2 == 0 { 0 } else { regs[rs2] };

        // 1. `ECALL` (`0x0000_0073`):
        if inst == 0x0000_0073 {
            let a7 = regs[17];
            if a7 == 0 || a7 == 93 {
                step_hints.push(Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 });
                while twist_ops.len() < RV64_TWIST_CYCLES {
                    twist_ops.push(TwistOp::Read(0));
                }
                regs[0] = 0;
                return Ok(Rv64ExecutionTrace {
                    final_regs: regs,
                    final_pc: pc,
                    final_a0: regs[10],
                    steps_executed: step_idx + 1,
                    mmap_loads_executed,
                    twist_events_emitted,
                    portal_calls_executed,
                    init_ram,
                    final_ram: ram,
                    twist_ops,
                    final_ev_acc: ev_acc,
                    step_hints,
                    last_portal_args_rets,
                });
            }
            let p_res = gpt
                .translate(a7, CapRights::PROT_EXEC | CapRights::CAP_INVOKE)
                .map_err(Rv64GptError::GptFault)?;
            let FrameBacking::MmapSemanticPortal { portal_id, .. } = &p_res.leaf.backing else {
                return Err(Rv64GptError::GuestTrap("ECALL target is not a semantic portal"));
            };
            if p_res.byte_in_word != 0 {
                return Err(Rv64GptError::GuestTrap("misaligned portal entry offset"));
            }
            let (in_a0, in_a1) = (regs[10], regs[11]);
            let (r0, r1) = trace_portal(&mut last_portal_args_rets, *portal_id, in_a0, in_a1)?;
            regs[10] = r0;
            regs[11] = r1;
            portal_calls_executed += 1;
            step_hints.push(Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 });
            pc = pc.wrapping_add(4);
            continue;
        }

        // 2. `JALR` (`0x67`) — check if target resolves to `MmapSemanticPortal`:
        if op == 0x67 {
            if f3 != 0 {
                return Err(Rv64GptError::GuestTrap("illegal JALR funct3"));
            }
            let target = rs1_val.wrapping_add(imm_i(inst)) & !1u64;
            if let Ok(p_res) = gpt.translate(target, CapRights::PROT_EXEC | CapRights::CAP_INVOKE)
                && let FrameBacking::MmapSemanticPortal { portal_id, .. } = &p_res.leaf.backing
            {
                if p_res.byte_in_word != 0 {
                    return Err(Rv64GptError::GuestTrap("misaligned portal entry offset"));
                }
                let (in_a0, in_a1) = (regs[10], regs[11]);
                let (r0, r1) = trace_portal(&mut last_portal_args_rets, *portal_id, in_a0, in_a1)?;
                if rd != 0 {
                    regs[rd] = pc.wrapping_add(4);
                }
                regs[10] = r0;
                regs[11] = r1;
                portal_calls_executed += 1;
                step_hints.push(Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 1 });
                pc = pc.wrapping_add(4);
                continue;
            }
            if rd != 0 {
                regs[rd] = pc.wrapping_add(4);
            }
            step_hints.push(Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 });
            pc = target;
            continue;
        }

        // 3. `LOAD` (`0x03`):
        if op == 0x03 {
            let vaddr = rs1_val.wrapping_add(imm_i(inst));
            let d_res = gpt
                .translate(vaddr, CapRights::PROT_READ)
                .map_err(Rv64GptError::GptFault)?;
            let (w64, hint0) = match &d_res.leaf.backing {
                FrameBacking::MutableTwistRam { ram_base_word, .. } => {
                    let cell = twist_cell(*ram_base_word, d_res.word_idx)?;
                    let w = ram[cell];
                    twist_ops.push(TwistOp::Read(cell as u32));
                    ev_acc = ts12([
                        ev_acc[0], ev_acc[1], ev_acc[2], ev_acc[3], 1, 0, (cell as u64) << 3, w,
                    ]);
                    twist_events_emitted += 1;
                    (w, w)
                }
                FrameBacking::MmapVerifiedProofData { words, const_id, .. } => {
                    if *const_id != 0 && words.len() != 8 {
                        return Err(Rv64GptError::GuestTrap(
                            "authenticated MmapVerifiedProofData must have exactly 8 words",
                        ));
                    }
                    let idx = d_res.word_idx as usize;
                    let w = *words
                        .get(idx)
                        .ok_or(Rv64GptError::GuestTrap("mmap load index out of bounds"))?;
                    mmap_loads_executed += 1;
                    (w, 0)
                }
                FrameBacking::MmapSemanticPortal { .. } => {
                    return Err(Rv64GptError::GuestTrap("cannot data-load from semantic portal"));
                }
            };
            let sh = (d_res.byte_in_word * 8) as u32;
            let val = match f3 {
                3 if d_res.byte_in_word == 0 => w64,
                2 if (d_res.byte_in_word & 3) == 0 => sext32(w64 >> sh),
                6 if (d_res.byte_in_word & 3) == 0 => (w64 >> sh) & 0xFFFF_FFFF,
                4 => (w64 >> sh) & 0xFF,
                _ => return Err(Rv64GptError::GuestTrap("misaligned or unsupported LOAD")),
            };
            if rd != 0 {
                regs[rd] = val;
            }
            step_hints.push(Rv64StepHint { hint0, hint1: 0, is_portal_jalr: 0 });
            pc = pc.wrapping_add(4);
            continue;
        }

        // 4. `STORE` (`0x23`):
        if op == 0x23 {
            let vaddr = rs1_val.wrapping_add(imm_s(inst));
            let d_res = gpt
                .translate(vaddr, CapRights::PROT_READ | CapRights::PROT_WRITE)
                .map_err(Rv64GptError::GptFault)?;
            let FrameBacking::MutableTwistRam { ram_base_word, .. } = &d_res.leaf.backing else {
                return Err(Rv64GptError::GuestTrap("STORE to non-MutableTwistRam frame"));
            };
            let cell = twist_cell(*ram_base_word, d_res.word_idx)?;
            let old_w = ram[cell];
            let sh = (d_res.byte_in_word * 8) as u32;
            if f3 != 3 {
                twist_ops.push(TwistOp::Read(cell as u32));
                ev_acc = ts12([
                    ev_acc[0], ev_acc[1], ev_acc[2], ev_acc[3], 1, 0, (cell as u64) << 3, old_w,
                ]);
                twist_events_emitted += 1;
            }
            let new_w = match f3 {
                3 if d_res.byte_in_word == 0 => rs2_val,
                2 if (d_res.byte_in_word & 3) == 0 => {
                    let m = 0xFFFF_FFFFu64 << sh;
                    (old_w & !m) | ((rs2_val & 0xFFFF_FFFF) << sh)
                }
                0 => {
                    let m = 0xFFu64 << sh;
                    (old_w & !m) | ((rs2_val & 0xFF) << sh)
                }
                _ => return Err(Rv64GptError::GuestTrap("misaligned or unsupported STORE")),
            };
            ram[cell] = new_w;
            twist_ops.push(TwistOp::Write(cell as u32, new_w));
            ev_acc = ts12([
                ev_acc[0], ev_acc[1], ev_acc[2], ev_acc[3], 1, 1, (cell as u64) << 3, new_w,
            ]);
            twist_events_emitted += 1;
            step_hints.push(Rv64StepHint { hint0: old_w, hint1: 0, is_portal_jalr: 0 });
            pc = pc.wrapping_add(4);
            continue;
        }

        // 5. `MulDiv` (`0x33`/`0x3B` with `f7 == 0x01`):
        if (op == 0x33 || op == 0x3B) && f7 == 0x01 {
            let (q_wit, r_wit) = if rs2_val == 0 {
                (u64::MAX, rs1_val)
            } else {
                (rs1_val / rs2_val, rs1_val % rs2_val)
            };
            let prod = (rs1_val as u128) * (rs2_val as u128);
            let val = match (op, f3) {
                (0x33, 0) => prod as u64,
                (0x33, 3) => (prod >> 64) as u64,
                (0x33, 5) => q_wit,
                (0x33, 7) => r_wit,
                (0x3B, 0) => sext32(prod as u64),
                _ => return Err(Rv64GptError::GuestTrap("unsupported MulDiv funct3")),
            };
            if rd != 0 {
                regs[rd] = val;
            }
            step_hints.push(Rv64StepHint { hint0: q_wit, hint1: r_wit, is_portal_jalr: 0 });
            pc = pc.wrapping_add(4);
            continue;
        }

        // 6. `AddSubBranch` & `AluBitImm`:
        step_hints.push(Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 });
        if op == 0x63 {
            let taken = match f3 {
                0 => rs1_val == rs2_val,
                1 => rs1_val != rs2_val,
                4 => (rs1_val as i64) < (rs2_val as i64),
                5 => (rs1_val as i64) >= (rs2_val as i64),
                6 => rs1_val < rs2_val,
                7 => rs1_val >= rs2_val,
                _ => return Err(Rv64GptError::GuestTrap("illegal BRANCH funct3")),
            };
            pc = if taken { pc.wrapping_add(imm_b(inst)) } else { pc.wrapping_add(4) };
            continue;
        }
        if op == 0x6F {
            if rd != 0 {
                regs[rd] = pc.wrapping_add(4);
            }
            pc = pc.wrapping_add(imm_j64(inst));
            continue;
        }

        let imm = imm_i(inst);
        let sh6 = (imm & 0x3F) as u32;
        let sh5 = (imm & 0x1F) as u32;
        let rsh = (rs2_val & 0x3F) as u32;
        let top6 = (inst >> 26) & 0x3F;
        let val = match op {
            0x37 => imm_u(inst),
            0x17 => pc.wrapping_add(imm_u(inst)),
            0x13 => match f3 {
                0 => rs1_val.wrapping_add(imm),
                3 => u64::from(rs1_val < imm),
                4 => rs1_val ^ imm,
                6 => rs1_val | imm,
                7 => rs1_val & imm,
                1 if top6 == 0 => rs1_val << sh6,
                5 if top6 == 0 => rs1_val >> sh6,
                5 if top6 == 0x10 => ((rs1_val as i64) >> sh6) as u64,
                _ => return Err(Rv64GptError::GuestTrap("illegal OP-IMM")),
            },
            0x1B => match (f3, f7) {
                (0, _) => sext32(rs1_val.wrapping_add(imm)),
                (1, 0) => sext32((rs1_val & 0xFFFF_FFFF) << sh5),
                (5, 0) => sext32((rs1_val & 0xFFFF_FFFF) >> sh5),
                (5, 0x20) => ((sext32(rs1_val) as i64) >> sh5) as u64,
                _ => return Err(Rv64GptError::GuestTrap("illegal OP-IMM-32")),
            },
            0x33 => match (f3, f7) {
                (0, 0x00) => rs1_val.wrapping_add(rs2_val),
                (0, 0x20) => rs1_val.wrapping_sub(rs2_val),
                (2, 0x00) => u64::from((rs1_val as i64) < (rs2_val as i64)),
                (1, 0x00) => rs1_val << rsh,
                (3, 0x00) => u64::from(rs1_val < rs2_val),
                (4, 0x00) => rs1_val ^ rs2_val,
                (5, 0x00) => rs1_val >> rsh,
                (5, 0x20) => ((rs1_val as i64) >> rsh) as u64,
                (6, 0x00) => rs1_val | rs2_val,
                (7, 0x00) => rs1_val & rs2_val,
                _ => return Err(Rv64GptError::GuestTrap("illegal OP")),
            },
            0x3B => match (f3, f7) {
                (0, 0x00) => sext32(rs1_val.wrapping_add(rs2_val)),
                (0, 0x20) => sext32(rs1_val.wrapping_sub(rs2_val)),
                _ => return Err(Rv64GptError::GuestTrap("illegal OP-32")),
            },
            _ => return Err(Rv64GptError::GuestTrap("illegal RV64IM opcode")),
        };
        if rd != 0 {
            regs[rd] = val;
        }
        pc = pc.wrapping_add(4);
    }
    Err(Rv64GptError::StepBudgetExhausted(max_steps))
}

// =================================================================================================
// 5. `sem_vm` Initial-Arena Packer, `.zolean` Proof-Object Link, & Hiding `Standard128` ZK Engine
// =================================================================================================

struct ArenaPacker {
    words: Vec<u64>,
}

impl ArenaPacker {
    fn new() -> Self {
        // Cells 0..1 (`[0, 0, 0, 0]`) reserved as null sentinel (`next_tape_ptr == 0` on halt).
        Self { words: vec![0, 0, 0, 0] }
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

    fn alloc_even_quad(&mut self, q: [u64; 4]) -> u64 {
        self.align_even();
        let c = self.next_cell();
        self.words.extend_from_slice(&q);
        c
    }

    fn alloc_even_words(&mut self, ws: &[u64]) -> u64 {
        assert!(ws.len().is_multiple_of(2));
        self.align_even();
        let c = self.next_cell();
        self.words.extend_from_slice(ws);
        c
    }

    fn alloc_bus_meta(&mut self, schema: u64, commit48: &BinDigest, const_id: u64, salt: [u64; 4]) -> u64 {
        let cw = digest48_to_words(commit48);
        let base = self.alloc_even_quad([schema, cw[0], cw[1], cw[2]]);
        let p2 = self.alloc_even_quad([cw[3], cw[4], cw[5], const_id]);
        let p4 = self.alloc_even_quad(salt);
        debug_assert_eq!(p2, base + 2);
        debug_assert_eq!(p4, base + 4);
        base
    }
}

/// Pack a complete [`GptAddressSpace`], [`Rv64BootRegs`], `UmemTwistCo` boundary roots, and
/// traced step hints into the initial `sem_vm` arena consumed by `rv64_boot_entry` (`R_0`).
/// Returns `(boot_cfg_ptr, initial_arena_words)`.
pub fn pack_rv64_gpt_initial_arena(
    gpt: &GptAddressSpace,
    mmap_slot_idx: usize,
    portal_slot_idx: Option<usize>,
    boot: &Rv64BootRegs,
    pre_mem_root: [u64; 4],
    post_mem_root: [u64; 4],
    hints: &[Rv64StepHint],
) -> (u64, Vec<u64>) {
    let mut ap = ArenaPacker::new();
    let zero_meta = ap.alloc_bus_meta(0, &[0u8; BIN_DIGEST_BYTES], 0, [0; 4]);
    let mut portal_meta_ptr = zero_meta;

    // 1. Allocate backing payloads & `DRGLINK/BUS/v1` metadata for every mapped `GptCNode`:
    let mut leaf_records: Vec<([u64; 4], [u64; 4])> = Vec::with_capacity(gpt.slots.len());
    for (idx, slot) in gpt.slots.iter().enumerate() {
        match slot {
            None => leaf_records.push(([0; 4], [0; 4])),
            Some(leaf) => {
                let h0 = [leaf.guard, leaf.guard_bits, leaf.radix_bits, leaf.rights.0];
                let h1 = match &leaf.backing {
                    FrameBacking::MutableTwistRam { ram_base_word, num_words } => {
                        [0, *ram_base_word, *num_words, 0]
                    }
                    FrameBacking::MmapVerifiedProofData {
                        words,
                        bus_port_commit48,
                        schema_tag,
                        const_id,
                        bus_salt,
                        ..
                    } => {
                        let mut padded = words.clone();
                        if !padded.len().is_multiple_of(2) {
                            padded.push(0);
                        }
                        let data_ptr = ap.alloc_even_words(&padded);
                        let meta_ptr =
                            ap.alloc_bus_meta(*schema_tag, bus_port_commit48, *const_id, *bus_salt);
                        [1, data_ptr, words.len() as u64, meta_ptr]
                    }
                    FrameBacking::MmapSemanticPortal {
                        portal_id,
                        bus_port_commit48,
                        schema_tag,
                        bus_salt,
                    } => {
                        let meta_ptr =
                            ap.alloc_bus_meta(*schema_tag, bus_port_commit48, 0, *bus_salt);
                        if portal_slot_idx == Some(idx) {
                            portal_meta_ptr = meta_ptr;
                        }
                        [2, *portal_id, 1, meta_ptr]
                    }
                };
                leaf_records.push((h0, h1));
            }
        }
    }

    // 2. Allocate contiguous `leafTablePtr` (`4` cons cells per slot):
    ap.align_even();
    let leaf_table_ptr = ap.next_cell();
    for (h0, h1) in &leaf_records {
        ap.alloc_even_quad(*h0);
        ap.alloc_even_quad(*h1);
    }

    // 3. Allocate `gptRootPtr` (`4` cons cells):
    let gpt_root_ptr = ap.alloc_even_quad([
        gpt.root_guard,
        gpt.root_guard_bits,
        gpt.root_radix_bits,
        gpt.root_rights.0,
    ]);
    let gp2 = ap.alloc_even_quad([leaf_table_ptr, gpt.slots.len() as u64, 0, 0]);
    debug_assert_eq!(gp2, gpt_root_ptr + 2);

    // 4. Allocate per-step hint tape backwards (`next_tape_ptr == 0` on the final halt step):
    let mut next_tape = 0u64;
    for h in hints.iter().rev() {
        next_tape = ap.alloc_even_quad([h.hint0, h.hint1, next_tape, h.is_portal_jalr]);
    }
    let init_tape_ptr = next_tape;

    // 5. Allocate `bootCfgPtr` (`10` cons cells):
    let boot_cfg_ptr = ap.alloc_even_quad([
        boot.init_pc,
        gpt_root_ptr,
        mmap_slot_idx as u64,
        init_tape_ptr,
    ]);
    let c2 = ap.alloc_even_quad(pre_mem_root);
    let c4 = ap.alloc_even_quad(post_mem_root);
    let c6 = ap.alloc_even_quad([boot.sp, boot.a1, boot.a2, boot.a3]);
    let c8 = ap.alloc_pair(boot.a7, portal_meta_ptr);
    let _pad = ap.alloc_pair(0, 0);
    debug_assert_eq!(c2, boot_cfg_ptr + 2);
    debug_assert_eq!(c4, boot_cfg_ptr + 4);
    debug_assert_eq!(c6, boot_cfg_ptr + 6);
    debug_assert_eq!(c8, boot_cfg_ptr + 8);

    (boot_cfg_ptr, ap.words)
}

/// Registered `.zolean` environment certifying `⊢ CertifiedMmapProofObj(dLo)` and exporting its
/// 48-byte `DRGLINK/BUS/v1` commitment into `rv64im_gpt_mmap.sembook`.
#[derive(Clone, Debug)]
pub struct CertifiedMmapZoleanEnv {
    pub env: HolographicEnv,
    pub levels: Vec<ZoleanLevelKind>,
    pub exprs: Vec<ZoleanExprKind>,
    pub obj_goal_expr_idx: u32,
    pub thm_const_expr_idx: u32,
    pub obj_expr_hash: [u64; 4],
    pub goal_hash: BinDigest,
}

fn push_pred_app4(exprs: &mut Vec<ZoleanExprKind>, const_id: u64, ulst_nil: u32, words: [u64; 4]) -> u32 {
    let mut cur = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id,
        ulst: ulst_nil,
        is_ctor_nf: false,
        ctor_env_idx: None,
    });
    for w in words {
        let lit = exprs.len() as u32;
        exprs.push(ZoleanExprKind::LitNat(w));
        let app = exprs.len() as u32;
        exprs.push(ZoleanExprKind::App(cur, lit));
        cur = app;
    }
    cur
}

impl CertifiedMmapZoleanEnv {
    /// True iff `self.env` contains zero synthetic `ZoleanDeclKind::Axiom` entries (`REVIEW_05 #8`).
    pub fn is_synthetic_axiom_free(&self) -> bool {
        !self.env.entries.iter().any(|e| {
            matches!(
                e,
                ZoleanEnvEntry::DeclTyping {
                    decl_kind: ZoleanDeclKind::Axiom,
                    ..
                }
            )
        })
    }
}

/// Build the synthetic-axiom-free `.zolean` [`HolographicEnv`] (`ZoleanDeclKind::Defn`, zero
/// `ZoleanDeclKind::Axiom` entries) for a verified 8-word `MmapVerifiedProofData` object.
/// Verifiers must pin `expected_zolean_env_root` to a `CertValidator`-checked environment.
pub fn build_certified_mmap_zolean_env(words8: &[u64; 8]) -> Result<CertifiedMmapZoleanEnv, Rv64GptError> {
    let (d_lo, _) = mmap_obj_digest48(words8);
    let levels = vec![ZoleanLevelKind::ListNil];
    let mut exprs = Vec::new();
    let obj_goal_expr_idx = push_pred_app4(&mut exprs, CERTIFIED_MMAP_OBJ_CONST_ID, 0, d_lo);
    let thm_const_expr_idx = exprs.len() as u32;
    exprs.push(ZoleanExprKind::Const {
        const_id: CERTIFIED_MMAP_THM_CONST_ID,
        ulst: 0,
        is_ctor_nf: false,
        ctor_env_idx: None,
    });

    let tmp = ZoleanWitness {
        levels: levels.clone(),
        exprs: exprs.clone(),
        facts: Vec::new(),
        goal_fact_idx: 0,
        goal_expr_idx: obj_goal_expr_idx,
        bus_ports: Vec::new(),
        nat_env_idx: None,
        reflect: None,
    };
    let obj_expr_hash = rv64_pred_expr_hash(CERTIFIED_MMAP_OBJ_CONST_ID, d_lo);
    let goal_hash = tmp.compute_goal_hash()?;

    let env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
        const_id: CERTIFIED_MMAP_THM_CONST_ID,
        num_us: 0,
        decl_kind: ZoleanDeclKind::Defn,
        raw_hash: obj_expr_hash,
    }]);

    Ok(CertifiedMmapZoleanEnv {
        env,
        levels,
        exprs,
        obj_goal_expr_idx,
        thm_const_expr_idx,
        obj_expr_hash,
        goal_hash,
    })
}

/// Build the `.zolean` witness exporting `⊢ CertifiedMmapProofObj(dLo)` across salted 48-byte
/// `DRGLINK/BUS/v1` using non-axiom `ZoleanDeclKind::Defn` (`REVIEW_05 #8`).
pub fn build_certified_mmap_zolean_witness(
    zenv: &CertifiedMmapZoleanEnv,
    mmap_salt: [u64; 4],
) -> Result<ZoleanWitness, Rv64GptError> {
    if !zenv.is_synthetic_axiom_free() {
        return Err(Rv64GptError::ZoleanCertMismatch(
            "CertifiedMmapZoleanEnv must not contain synthetic ZoleanDeclKind::Axiom entries",
        ));
    }
    let bus_ports = vec![ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: zenv.obj_expr_hash,
        salt: mmap_salt,
    }];
    let facts = vec![
        ZoleanFactStep {
            rank: 1,
            cls: 8,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: zenv.thm_const_expr_idx,
            b_expr: zenv.obj_goal_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::CiteEnv {
                sub: 0,
                decl_kind: ZoleanDeclKind::Defn,
                env_idx: 0,
                raw_hash: zenv.obj_expr_hash,
                poly_prem: None,
            },
        },
        ZoleanFactStep {
            rank: 2,
            cls: 1,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: zenv.thm_const_expr_idx,
            b_expr: zenv.obj_goal_expr_idx,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule: ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None },
        },
    ];
    Ok(ZoleanWitness {
        levels: zenv.levels.clone(),
        exprs: zenv.exprs.clone(),
        facts,
        goal_fact_idx: 1,
        goal_expr_idx: zenv.obj_goal_expr_idx,
        bus_ports,
        nat_env_idx: None,
        reflect: None,
    })
}

/// Twist RAM layout for the 16-word, 16-cycle `MutableTwistRam` stack/heap frame.
pub fn rv64_twist_layout() -> Result<(TwistParams, Layout), Rv64GptError> {
    let tp = twist_params(RV64_TWIST_LOG_K, RV64_TWIST_LOG_T)?;
    let seg_names: Vec<(String, usize)> = twist_segments(&tp)
        .iter()
        .map(|(s, v)| (format!("rv64_ram/{s}"), *v))
        .collect();
    let seg_specs: Vec<(&str, usize)> = seg_names.iter().map(|(n, v)| (n.as_str(), *v)).collect();
    let layout = Layout::new(&seg_specs)
        .map_err(|e| Rv64GptError::UmemChain(UmemChainError::Slab(format!("{e:?}"))))?;
    Ok((tp, layout))
}

/// Public inputs supplied independently of the proof. The program digest includes the boot
/// registers other than `a0`, which enters SemVM separately as `arg1`.
#[derive(Clone, Copy, Debug)]
pub struct Rv64GptMmapInputs {
    pub program_gpt_digest: [u64; 4],
    pub init_a0: u64,
    pub pre_umem_root: UmemRoot,
    pub zolean_env_root: BinDigest,
    pub zolean_goal_hash: BinDigest,
    pub profile: BinZkProfile,
}

/// Hiding SemVM, Twist and mapped-object proofs with shared boundary roots.
#[derive(Clone, Debug)]
pub struct Rv64GptMmapCert {
    pub profile: BinZkProfile,
    pub book_digest: BinDigest,
    pub program_gpt_digest: [u64; 4],
    pub final_a0: u64,
    pub final_ev_acc: [u64; 4],
    pub sem_statement: SemVmStatement,
    pub sem_proof: SemVmZkProof,
    pub umem_chain: UmemChainProof,
    pub pre_umem_root: UmemRoot,
    pub post_umem_root: UmemRoot,
    pub mmap_bus_commit48: BinDigest,
    pub portal_bus_commit48: BinDigest,
    pub zolean_mmap_cert: ZoleanCert,
}

/// Execute `rv64im_gpt_mmap.sembook` directly on raw entry region, arguments, and initial arena.
pub fn execute_raw_rv64im_sembook(
    entry_region: u64,
    arg0: u64,
    arg1: u64,
    fuel_limit: u64,
    initial_arena: Vec<u64>,
) -> Result<SemExecution, Rv64GptError> {
    let prog = pinned_rv64im_gpt_program()?;
    Ok(prog.execute(entry_region, arg0, arg1, fuel_limit, [0; 4], initial_arena)?)
}

/// Commit the initial RAM once. Authenticate the returned public root before execution.
/// Keep the opening state private and pass it by value to [`prove_rv64_elf_gpt_mmap_zk`].
pub fn commit_rv64_ram(
    ram: [u64; RV64_TWIST_WORDS],
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(UmemRoot, UmemUniformState), Rv64GptError> {
    let mut rng = XofRng::from_seed(os_fresh_seed(SEED_DOM_INIT_RAM, caller_entropy)?);
    dsig_twist::commit_umem_uniform(RV64_TWIST_LOG_K, ram.to_vec(), profile, dsig_binfield::Destination::Offchain, &mut rng)
        .map_err(|e| Rv64GptError::UmemChain(e.into()))
}

/// Derive the standard layout's expected digest directly from the requested ELF.
/// The digest covers the mapped object's length, not its contents or random bus salt.
/// The verifier authenticates the object separately via the theorem environment and goal.
pub fn rv64_elf_program_gpt_digest(
    elf_bytes: &[u8],
    portal_id: u64,
    init_a1: u64,
) -> Result<[u64; 4], Rv64GptError> {
    let (gpt, boot, _) = rv64_elf_boot(elf_bytes, [0; 8], portal_id, 0, init_a1, [0; 4], [0; 4])?;
    compute_rv64_program_gpt_digest(&gpt, &boot)
}

fn rv64_elf_boot(
    elf_bytes: &[u8],
    mmap_proof_words8: [u64; 8],
    portal_id: u64,
    init_a0: u64,
    init_a1: u64,
    mmap_salt: [u64; 4],
    portal_salt: [u64; 4],
) -> Result<(GptAddressSpace, Rv64BootRegs, BinDigest), Rv64GptError> {
    let parsed_elf = load_rv64_mini_elf64(elf_bytes)?;
    let mut gpt = GptAddressSpace::standard_64bit();
    let text_vaddr = gpt.slot_vaddr(1, 0, 12);
    if parsed_elf.text_vaddr != text_vaddr || parsed_elf.entry_vaddr != text_vaddr {
        return Err(Rv64GptError::InvalidElf("ELF64 text_vaddr does not match GptCNode slot 1"));
    }
    let stack_vaddr = gpt.slot_vaddr(2, 0, 12);
    let mmap_vaddr = gpt.slot_vaddr(3, 0x42, 12);
    let portal_vaddr = gpt.slot_vaddr(4, 0, 12);

    let (d_lo, obj_digest48) = mmap_obj_digest48(&mmap_proof_words8);
    let mmap_eh = rv64_pred_expr_hash(CERTIFIED_MMAP_OBJ_CONST_ID, d_lo);
    let mmap_bus_commit48 = rv64_bus_commit48(ZOLEAN_PROP_BUS_SCHEMA, mmap_eh, mmap_salt);

    // Pre-populate `GptAddressSpace` (portal commit48 updated once exact portal args/rets are traced):
    gpt.map_slot(1, GptCNode {
        guard: 0,
        guard_bits: 20,
        radix_bits: 12,
        rights: CapRights::PROT_EXEC | CapRights::MAP_VERIFIED_DATA,
        backing: FrameBacking::MmapVerifiedProofData {
            words: parsed_elf.code_words64,
            obj_digest48: [0; BIN_DIGEST_BYTES],
            bus_port_commit48: [0; BIN_DIGEST_BYTES],
            schema_tag: 0x5445_5854_5631,
            const_id: 0,
            bus_salt: [0; 4],
        },
    });
    gpt.map_slot(2, GptCNode {
        guard: 0,
        guard_bits: 20,
        radix_bits: 12,
        rights: CapRights::PROT_READ | CapRights::PROT_WRITE,
        backing: FrameBacking::MutableTwistRam {
            ram_base_word: 0,
            num_words: RV64_TWIST_WORDS as u64,
        },
    });
    gpt.map_slot(3, GptCNode {
        guard: 0x42,
        guard_bits: 20,
        radix_bits: 12,
        rights: CapRights::PROT_READ | CapRights::MAP_VERIFIED_DATA,
        backing: FrameBacking::MmapVerifiedProofData {
            words: mmap_proof_words8.to_vec(),
            obj_digest48,
            bus_port_commit48: mmap_bus_commit48,
            schema_tag: ZOLEAN_PROP_BUS_SCHEMA,
            const_id: CERTIFIED_MMAP_OBJ_CONST_ID,
            bus_salt: mmap_salt,
        },
    });
    gpt.map_slot(4, GptCNode {
        guard: 0,
        guard_bits: 20,
        radix_bits: 12,
        rights: CapRights::PROT_EXEC | CapRights::CAP_INVOKE,
        backing: FrameBacking::MmapSemanticPortal {
            portal_id,
            bus_port_commit48: [0; BIN_DIGEST_BYTES],
            schema_tag: SCHEMA_PORTAL_BUS_V1,
            bus_salt: portal_salt,
        },
    });

    let boot = Rv64BootRegs {
        init_pc: text_vaddr,
        sp: stack_vaddr,
        a0: init_a0,
        a1: init_a1,
        a2: mmap_vaddr,
        a3: portal_vaddr,
        a7: 93,
    };
    Ok((gpt, boot, mmap_bus_commit48))
}

/// Execute the ELF from a committed RAM image and prove at that commitment's profile.
/// Consumes the private state for its single boundary opening. If opening fails, return
/// the error to the caller instead of generating a different initial root.
pub fn prove_rv64_elf_gpt_mmap_zk(
    elf_bytes: &[u8],
    mmap_proof_words8: [u64; 8],
    portal_id: u64,
    init_state: UmemUniformState,
    init_a0: u64,
    init_a1: u64,
    caller_entropy: [u8; 32],
) -> Result<(Rv64GptMmapCert, Rv64ExecutionTrace, CertifiedMmapZoleanEnv, GptAddressSpace), Rv64GptError> {
    let profile = init_state.profile();
    let init_ram = init_state.memory().data.as_slice().try_into()
        .map_err(|_| Rv64GptError::InitialRamMismatch)?;
    // 1. Draw fresh 256-bit `DRGLINK/BUS/v1` salts from OS `/dev/urandom` CSPRNG:
    let mut m_rng = XofRng::from_seed(os_fresh_seed(SEED_DOM_MMAP_SALT, caller_entropy)?);
    let mmap_salt = [m_rng.next_u64(), m_rng.next_u64(), m_rng.next_u64(), m_rng.next_u64()];
    let mut p_rng = XofRng::from_seed(os_fresh_seed(SEED_DOM_PORTAL_SALT, caller_entropy)?);
    let portal_salt = [p_rng.next_u64(), p_rng.next_u64(), p_rng.next_u64(), p_rng.next_u64()];

    let (mut gpt, boot, mmap_bus_commit48) = rv64_elf_boot(
        elf_bytes, mmap_proof_words8, portal_id, init_a0, init_a1, mmap_salt, portal_salt,
    )?;
    let trace = trace_rv64_guest(&gpt, &boot, init_ram, 64)?;

    let portal_bus_commit48 = if let Some((pid, pa0, pa1, ra0, ra1)) = trace.last_portal_args_rets {
        let pay = portal_call_payload(pid, pa0, pa1, ra0, ra1);
        rv64_bus_commit48(SCHEMA_PORTAL_BUS_V1, pay, portal_salt)
    } else {
        [0u8; BIN_DIGEST_BYTES]
    };
    gpt.map_slot(4, GptCNode {
        guard: 0,
        guard_bits: 20,
        radix_bits: 12,
        rights: CapRights::PROT_EXEC | CapRights::CAP_INVOKE,
        backing: FrameBacking::MmapSemanticPortal {
            portal_id,
            bus_port_commit48: portal_bus_commit48,
            schema_tag: SCHEMA_PORTAL_BUS_V1,
            bus_salt: portal_salt,
        },
    });

    // 2. Prove hiding `UmemTwistCo` continuation (`pre_umem_root -> post_umem_root`):
    let (tp, twist_layout) = rv64_twist_layout()?;
    let (twist_wit, twist_final) =
        TwistWitness::execute_ops(&tp, &Init::Image(trace.init_ram.to_vec()), &trace.twist_ops)?;
    if twist_final.as_slice() != trace.final_ram {
        return Err(Rv64GptError::GuestTrap("Twist and guest final RAM disagree"));
    }
    let mut twist_rng = XofRng::from_seed(os_fresh_seed(SEED_DOM_TWIST, caller_entropy)?);
    let (_, post_state) = dsig_twist::commit_umem_uniform(
        tp.log_k, twist_final, profile, dsig_binfield::Destination::Offchain, &mut twist_rng,
    ).map_err(UmemChainError::from)?;
    let umem_chain = prove_umem_chain_from_states(
        &twist_layout,
        "rv64_ram",
        &tp,
        vec![init_state, post_state],
        &[twist_wit],
        &mut twist_rng,
    )?;
    let pre_umem_root = umem_chain.roots[0];
    let post_umem_root = umem_chain.roots[1];
    let pre_mem = compress_rv64_umem_root(pre_umem_root);
    let post_mem = compress_rv64_umem_root(post_umem_root);

    // 3. Execute & prove Lean-emitted `rv64im_gpt_mmap.sembook` in hiding `UniformPlan` ZK:
    let (boot_cfg_ptr, initial_arena) = pack_rv64_gpt_initial_arena(
        &gpt,
        3,
        Some(4),
        &boot,
        pre_mem,
        post_mem,
        &trace.step_hints,
    );
    let prog = pinned_rv64im_gpt_program()?;
    let sem_exec = prog.execute(0, boot_cfg_ptr, init_a0, 512, [0; 4], initial_arena)?;
    if sem_exec.statement.outcome != SemOutcome::Ok {
        return Err(Rv64GptError::CircuitTrapped(sem_exec.statement.outcome));
    }
    let program_gpt_digest = compute_rv64_program_gpt_digest(&gpt, &boot)?;
    let expected_settled = rv64_settled_root(
        pre_mem,
        post_mem,
        program_gpt_digest,
        trace.final_ev_acc,
        trace.final_a0,
        &mmap_bus_commit48,
        &portal_bus_commit48,
    );
    if sem_exec.statement.settled_root != expected_settled {
        return Err(Rv64GptError::SettledRootMismatch);
    }
    let sem_seed = os_fresh_seed(SEED_DOM_SEMVM, caller_entropy)?;
    let sem_proof = prog.prove(&sem_exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), sem_seed))?;

    // 4. Prove hiding `.zolean` certificate exporting `⊢ CertifiedMmapProofObj(dLo)` over `mmap_bus_commit48`:
    let zenv = build_certified_mmap_zolean_env(&mmap_proof_words8)?;
    let zwit = build_certified_mmap_zolean_witness(&zenv, mmap_salt)?;
    let zseed = os_fresh_seed(SEED_DOM_ZOLEAN, caller_entropy)?;
    let zolean_mmap_cert = ZoleanCert::prove_zklean_zk(&zenv.env, &zwit, profile, zseed)?;

    let cert = Rv64GptMmapCert {
        profile,
        book_digest: *prog.book_digest(),
        program_gpt_digest,
        final_a0: trace.final_a0,
        final_ev_acc: trace.final_ev_acc,
        sem_statement: sem_exec.statement,
        sem_proof,
        umem_chain,
        pre_umem_root,
        post_umem_root,
        mmap_bus_commit48,
        portal_bus_commit48,
        zolean_mmap_cert,
    };
    Ok((cert, trace, zenv, gpt))
}

/// Verify the bundle against the caller's request. Success authenticates both boundary roots
/// and SemVM's event digest. Equality of that ordered event stream with Twist's cycles remains
/// unproved. In particular the boundary checks alone cannot authenticate individual loads.
pub fn verify_rv64_elf_gpt_mmap_zk(
    cert: &Rv64GptMmapCert,
    expected: &Rv64GptMmapInputs,
) -> Result<(), Rv64GptError> {
    let profile = expected.profile;
    if cert.profile != profile {
        return Err(Rv64GptError::ProfileMismatch);
    }
    if cert.sem_statement.arg1 != expected.init_a0 {
        return Err(Rv64GptError::InitialA0Mismatch);
    }
    if cert.pre_umem_root != expected.pre_umem_root {
        return Err(Rv64GptError::InitialRamMismatch);
    }
    let prog = pinned_rv64im_gpt_program()?;
    if cert.book_digest != *prog.book_digest() {
        return Err(Rv64GptError::BookDigestMismatch);
    }
    if cert.program_gpt_digest != expected.program_gpt_digest {
        return Err(Rv64GptError::SettledRootMismatch);
    }
    if cert.sem_statement.entry_region != 0 || cert.sem_statement.outcome != SemOutcome::Ok {
        return Err(Rv64GptError::CircuitTrapped(cert.sem_statement.outcome));
    }

    // 1. Verify hiding `UmemTwistCo` RAM continuation (`pre_umem_root -> post_umem_root`):
    let (tp, twist_layout) = rv64_twist_layout()?;
    if cert.umem_chain.roots.len() != 2
        || cert.umem_chain.roots[0] != cert.pre_umem_root
        || cert.umem_chain.roots[1] != cert.post_umem_root
    {
        return Err(Rv64GptError::BusPortLinkMismatch("UmemTwistCo boundary roots mismatch"));
    }

    verify_umem_chain(&twist_layout, "rv64_ram", &tp, &cert.umem_chain, profile, dsig_binfield::Destination::Offchain)?;

    // 2. Verify `settled_root` cryptographically pins `(pre_mem, post_mem, program_gpt_digest, ev_acc, final_a0, mmap_c48, portal_c48)`:
    let pre_mem = compress_rv64_umem_root(cert.pre_umem_root);
    let post_mem = compress_rv64_umem_root(cert.post_umem_root);
    let expected_settled = rv64_settled_root(
        pre_mem,
        post_mem,
        expected.program_gpt_digest,
        cert.final_ev_acc,
        cert.final_a0,
        &cert.mmap_bus_commit48,
        &cert.portal_bus_commit48,
    );
    if cert.sem_statement.settled_root != expected_settled {
        return Err(Rv64GptError::SettledRootMismatch);
    }

    // 3. Verify Lean-emitted `rv64im_gpt_mmap.sembook` hiding `UniformPlan` proof:
    prog.verify(&cert.sem_statement, &cert.sem_proof, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))?;

    // 4. Verify hiding `.zolean` proof-object certificate & exact 48-byte `DRGLINK/BUS/v1` match:
    if cert.zolean_mmap_cert.domain != ZoleanDomain::ZkLean
        || !matches!(cert.zolean_mmap_cert.entry_mode, ZoleanEntryMode::Theorem)
    {
        return Err(Rv64GptError::ZoleanCertMismatch("must be ZkLean Theorem certificate"));
    }
    if cert.zolean_mmap_cert.env_root != expected.zolean_env_root {
        return Err(Rv64GptError::ZoleanCertMismatch(".zolean env_root mismatch"));
    }
    if cert.zolean_mmap_cert.goal_expr_hash != expected.zolean_goal_hash {
        return Err(Rv64GptError::ZoleanCertMismatch(".zolean goal_expr_hash mismatch"));
    }
    let expected_port = ZoleanBusPort {
        direction: BusPortDir::Export,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        commit: cert.mmap_bus_commit48,
    };
    if cert.zolean_mmap_cert.bus_port_commits.as_slice() != [expected_port] {
        return Err(Rv64GptError::BusPortLinkMismatch(
            "48-byte DRGLINK/BUS/v1 commitment mismatch between MmapVerifiedProofData and .zolean",
        ));
    }
    let target = dsig_slab::zk::uniform_target(profile);
    cert.zolean_mmap_cert.verify_closed(
        &expected.zolean_env_root,
        &expected.zolean_goal_hash,
        profile,
        target,
    )?;
    Ok(())
}

/// Prove & verify a statically lifted basic block (`R_8`: `rv64_static_lifted_bb`) in hiding
/// `UniformPlan` ZK (`0` committed bits on `R_0..R_7`!).
pub fn prove_static_lifted_bb_zk(
    init_a0: u64,
    init_a1: u64,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(SemVmStatement, SemVmZkProof), Rv64GptError> {
    let prog = pinned_rv64im_gpt_program()?;
    let exec = prog.execute(8, init_a0, init_a1, 16, [0; 4], vec![0, 0, 0, 0])?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(Rv64GptError::CircuitTrapped(exec.statement.outcome));
    }
    let seed = os_fresh_seed(SEED_DOM_SEMVM, caller_entropy)?;
    let proof = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), seed))?;
    Ok((exec.statement, proof))
}

// =================================================================================================
// 6. End-to-End Hiding `Standard128` (`Qrom128` `UniformPlan`) Tests & Negative Refuters
// =================================================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn build_showcase_rv64im_elf(text_vaddr: u64) -> Vec<u8> {
        // Architectural register numbers:
        // x0 = zero, x1 = ra, x2 = sp, x5 = t0, x6 = t1, x7 = t2,
        // x10 = a0, x11 = a1, x12 = a2 (mmap base), x13 = a3 (portal base),
        // x17 = a7 (93 = SYS_exit), x28 = t3, x29 = t4, x30 = t5, x31 = t6.
        let insts = [
            // 1-4: Zero-copy loads from `MmapVerifiedProofData` (`0` deserialization, `0` Twist RAM events!):
            encode_rv64_ld(5, 12, 0),    // t0 := mmap[0] (0x0001_0003)
            encode_rv64_ld(6, 12, 8),    // t1 := mmap[1] (997)
            encode_rv64_lwu(7, 12, 16),  // t2 := low32(mmap[2])
            encode_rv64_lbu(31, 12, 24), // t6 := byte0(mmap[3])
            // 5: Attempt to overwrite `x0` (`x0` must remain `0`!):
            encode_rv64_addi(0, 5, 777),
            // 6-10: Native 64-bit `MulDiv` (`MUL`, `DIVU`, `REMU`) + `ADD`:
            encode_rv64_mul(28, 5, 10),  // t3 := t0 * a0
            encode_rv64_add(28, 28, 7),  // t3 := t3 + t2
            encode_rv64_add(28, 28, 31), // t3 := t3 + t6
            encode_rv64_divu(29, 28, 6), // t4 := t3 / t1 (1-witness `(q, r)` check!)
            encode_rv64_remu(30, 28, 6), // t5 := t3 % t1
            // 11-12: `MutableTwistRam` stack store & reload (`TwistCo` / `UmemTwistCo`):
            encode_rv64_sd(29, 2, 16),   // stack[2] := t4
            encode_rv64_ld(10, 2, 16),   // a0 := stack[2]
            // 13: 32-bit sign-extended `*W` arithmetic (`ADDIW`):
            encode_rv64_addiw(11, 30, -3), // a1 := sext32(t5 - 3)
            // 14: Capability-mapped `PROT_EXEC | CAP_INVOKE` `MmapSemanticPortal` call via `JALR`:
            encode_rv64_jalr(1, 13, 0),  // invokes native `R_7` across `DRGLINK/BUS/v1` -> `(a0, a1)`!
            // 15-17: Taken conditional `BNE` branch over a clobber instruction + clean `ECALL` halt:
            encode_rv64_bne(10, 0, 8),   // if a0 != x0 (`0`), jump +8 to ECALL!
            encode_rv64_addi(10, 0, 0),  // skipped by taken `BNE`!
            encode_rv64_ecall(),         // `a7 == 93` -> clean halt returning `a0`!
        ];
        build_rv64_mini_elf64(text_vaddr, text_vaddr, &insts)
    }

    #[test]
    fn runtime_guest_rejects_out_of_range_physical_cells() {
        let start = GptAddressSpace::standard_64bit().slot_vaddr(1, 0, 12);
        for op in [encode_rv64_ld(10, 2, 8), encode_rv64_sd(10, 2, 8)] {
            let elf = build_rv64_mini_elf64(start, start, &[op, encode_rv64_ecall()]);
            let (mut gpt, boot, _) = rv64_elf_boot(&elf, [0; 8], 7, 1, 2, [1; 4], [2; 4]).unwrap();
            for base in [RV64_TWIST_WORDS as u64, u64::MAX] {
                gpt.slots[2].as_mut().unwrap().backing =
                    FrameBacking::MutableTwistRam { ram_base_word: base, num_words: 2 };
                assert!(matches!(
                    trace_rv64_guest(&gpt, &boot, [0; RV64_TWIST_WORDS], 2),
                    Err(Rv64GptError::GptFault(GptFault::OutOfBoundsWord))
                ));
            }
        }
        assert_eq!(twist_cell(0, RV64_TWIST_WORDS as u64 - 1).unwrap(), RV64_TWIST_WORDS - 1);
    }

    #[test]
    fn runtime_guest_portal_requires_one_distinct_tuple() {
        let mut seen = None;
        let answer = trace_portal(&mut seen, 7, 1, 2).unwrap();
        assert_eq!(answer, trace_portal(&mut seen, 7, 1, 2).unwrap());
        assert!(trace_portal(&mut seen, 8, 1, 2).is_err());
        let start = GptAddressSpace::standard_64bit().slot_vaddr(1, 0, 12);
        let insts = [
            encode_rv64_jalr(1, 13, 0),
            encode_rv64_addi(10, 0, 3),
            encode_rv64_addi(17, 13, 0),
            encode_rv64_ecall(),
        ];
        let elf = build_rv64_mini_elf64(start, start, &insts);
        let (gpt, boot, _) = rv64_elf_boot(&elf, [0; 8], 7, 1, 2, [1; 4], [2; 4]).unwrap();
        assert!(matches!(
            trace_rv64_guest(&gpt, &boot, [0; RV64_TWIST_WORDS], 4),
            Err(Rv64GptError::GuestTrap("multiple distinct portal calls are unsupported"))
        ));
    }

    #[test]
    fn rv64im_elf64_gpt_mmap_portal_standard128_uniform_zk_end_to_end() {
        let gpt_template = GptAddressSpace::standard_64bit();
        let text_vaddr = gpt_template.slot_vaddr(1, 0, 12);
        let elf = build_showcase_rv64im_elf(text_vaddr);

        let mmap_proof_words8: [u64; 8] = [
            0x0000_0000_0001_0003, // coeff0
            997,                   // prime divisor bound
            0xDEAD_BEEF_0000_1234, // `LWU` reads `0x0000_1234`
            0x1122_3344_5566_772A, // `LBU` reads `0x2A` (42)
            0xCAFE_F00D_0000_0001,
            0xCAFE_F00D_0000_0002,
            0xCAFE_F00D_0000_0003,
            0xCAFE_F00D_0000_0004,
        ];
        let mut init_ram = [0u64; RV64_TWIST_WORDS];
        init_ram[0] = 0xABCD_0001;

        let expected_env = build_certified_mmap_zolean_env(&mmap_proof_words8).unwrap();
        let expected_prog_gpt = rv64_elf_program_gpt_digest(&elf, 1, 0).unwrap();
        let t0 = std::time::Instant::now();
        let (pre_umem_root, init_state) = commit_rv64_ram(
            init_ram, BinZkProfile::Standard128, [0x75; 32],
        ).unwrap();
        let expected = Rv64GptMmapInputs {
            program_gpt_digest: expected_prog_gpt,
            init_a0: 42_000,
            pre_umem_root,
            zolean_env_root: expected_env.env.env_root,
            zolean_goal_hash: expected_env.goal_hash,
            profile: BinZkProfile::Standard128,
        };
        let (cert, trace, zenv, gpt) = prove_rv64_elf_gpt_mmap_zk(
            &elf,
            mmap_proof_words8,
            1, // `PORTAL_TURBOSHAKE_POLY_MAC_V1`
            init_state,
            42_000, // guest `init_a0` is public in SemVmStatement.arg1
            0,
            [0x77; 32],
        )
        .expect("Standard128 RV64IM + GptCNode + Mmap + Portal + Twist + Zolean must prove");
        assert!(zenv.is_synthetic_axiom_free(), "REVIEW_05 #8: CertifiedMmapZoleanEnv must be axiom-free");
        let expected_boot = Rv64BootRegs {
            init_pc: text_vaddr,
            sp: gpt.slot_vaddr(2, 0, 12),
            a0: 42_000,
            a1: 0,
            a2: gpt.slot_vaddr(3, 0x42, 12),
            a3: gpt.slot_vaddr(4, 0, 12),
            a7: 93,
        };
        assert_eq!(cert.umem_chain.roots[0], pre_umem_root);
        assert_eq!(cert.program_gpt_digest, expected_prog_gpt);
        let prove_ms = t0.elapsed().as_secs_f64() * 1000.0;

        // Verify architectural & zero-copy execution invariants:
        assert_eq!(trace.final_regs[0], 0, "x0 must remain hardwired to 0");
        assert_eq!(trace.mmap_loads_executed, 4, "4 zero-copy mmap proof-object loads");
        assert_eq!(
            trace.twist_events_emitted, 2,
            "ONLY the SD+LD stack accesses emit Twist RAM events; mmap loads emit 0 Twist events!"
        );
        assert_eq!(trace.portal_calls_executed, 1, "1 native semantic portal invocation");
        // Verify ragged region isolation: `R_8` (`rv64_static_lifted_bb`) was unused -> `None` (`0` bits!):
        assert!(
            cert.sem_proof.trace_shape.region_lane_vars[8].is_none(),
            "unused static basic-block region R_8 must allocate 0 committed bits"
        );
        // Active families `R_0..R_7` all ran:
        for r_id in 0..8 {
            assert!(
                cert.sem_proof.trace_shape.region_lane_vars[r_id].is_some(),
                "region R_{r_id} should be active in full showcase trace"
            );
        }

        // Verify expected mathematical result:
        let t3 = 0x1_0003u64 * 42_000 + 0x1234 + 0x2A;
        let q = t3 / 997;
        let r = t3 % 997;
        let portal_a1 = sext32(r.wrapping_sub(3));
        let (expected_a0, expected_a1) = eval_native_portal(1, q, portal_a1);
        assert_eq!(trace.final_a0, expected_a0);
        assert_eq!(trace.final_regs[11], expected_a1);
        assert_eq!(trace.final_ram[2], q);
        // Independent fixture specification. The final RAM image alone would
        // be identical if the guest skipped the load after the store.
        let [d, pc, a, z] = [DOM_RV64_RAM_EV, text_vaddr, 42_000, 0];
        let store = ts12([d, pc, a, z, 1, 1, 16, q]);
        let [s0, s1, s2, s3] = store;
        let after_load = ts12([s0, s1, s2, s3, 1, 0, 16, q]);
        assert_ne!(after_load, store);
        assert_eq!(trace.final_ev_acc, after_load);
        assert_eq!(cert.final_ev_acc, after_load);

        let tv = std::time::Instant::now();
        verify_rv64_elf_gpt_mmap_zk(&cert, &expected)
            .expect("Standard128 Qrom128 UniformPlan RV64IM+GPT+Mmap+Zolean proof must verify");
        let verify_ms = tv.elapsed().as_secs_f64() * 1000.0;
        // Compare the same serialized proof components as sem_vm_dreggos_profile.
        // This subtotal excludes roots, public inputs, boundary claims and framing.
        let [turn] = &cert.umem_chain.turns[..] else { panic!("expected one memory turn") };
        let mut tw = dsig_binfield::wire::Writer::new();
        turn.twist.twist.write_with(&mut tw, &turn.twist.twist.inner().to_bytes());
        let ram = tw.finish().len();
        let slab = turn.opening.to_bytes().len();
        let boundaries: usize = cert.umem_chain.boundary_openings.iter().map(|b| b.to_bytes().len()).sum();
        let vm = cert.sem_proof.to_bytes().len();
        let theorem = cert.zolean_mmap_cert.to_bytes().len();
        let crate::zolean::ZoleanProof::Zk(kernel) = &cert.zolean_mmap_cert.proof else {
            panic!("expected a hiding theorem proof")
        };
        let opened = slab + boundaries + cert.sem_proof.opening.to_bytes().len() + kernel.opening.to_bytes().len();
        eprintln!(
            "rv64im_gpt_mmap Standard128 steps={} a0={} prove={prove_ms:.1}ms verify={verify_ms:.1}ms \
             sem_proof={vm}B zolean={theorem}B twist={ram}B ram_opening={slab}B boundaries={boundaries}B \
             proof_parts={}B of_which_openings={opened}B lanes={:?}",
            trace.steps_executed, cert.final_a0, vm + theorem + ram + slab + boundaries,
            cert.sem_proof.trace_shape.region_lane_vars
        );

        // Test the same SemVM execution separately from the two other proofs.
        let (ptr, arena) = pack_rv64_gpt_initial_arena(
            &gpt,
            3,
            Some(4),
            &expected_boot,
            compress_rv64_umem_root(cert.pre_umem_root),
            compress_rv64_umem_root(cert.post_umem_root),
            &trace.step_hints,
        );
        let prog = pinned_rv64im_gpt_program().unwrap();
        let exec = prog.execute(0, ptr, 42_000, 512, [0; 4], arena).unwrap();
        assert_eq!(exec.statement, cert.sem_statement);
        if std::env::var_os("RV64_PROFILE_OPENINGS").is_some() {
            prog.profile_rv64_openings(&exec);
        }
        match prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::Compact, [0x67; 32])) {
            Ok(proof) => prog.verify(&exec.statement, &proof, &SemHidingPolicy::Compact).unwrap(),
            Err(SemVmError::Prove(reason)) if reason == "zk commit: TableSize" => {
                eprintln!("rv64im_gpt_mmap exceeds the compact rows");
            }
            Err(err) => panic!("unexpected compact failure: {err:?}"),
        }

        // Change the request, leaving the valid certificate and all its internal links intact.
        let mut other = expected;
        other.init_a0 += 1;
        assert_eq!(verify_rv64_elf_gpt_mmap_zk(&cert, &other), Err(Rv64GptError::InitialA0Mismatch));
        let mut other = expected;
        other.pre_umem_root = cert.post_umem_root;
        assert_eq!(verify_rv64_elf_gpt_mmap_zk(&cert, &other), Err(Rv64GptError::InitialRamMismatch));
        let mut other = expected;
        other.program_gpt_digest = rv64_elf_program_gpt_digest(&elf, 1, 1).unwrap();
        assert_eq!(verify_rv64_elf_gpt_mmap_zk(&cert, &other), Err(Rv64GptError::SettledRootMismatch));

        let mut bad = cert.clone();
        bad.profile = BinZkProfile::Everyday80;
        assert_eq!(verify_rv64_elf_gpt_mmap_zk(&bad, &expected), Err(Rv64GptError::ProfileMismatch));
        let mut bad_mmap = cert.clone();
        bad_mmap.mmap_bus_commit48[0] ^= 1;
        assert!(verify_rv64_elf_gpt_mmap_zk(&bad_mmap, &expected).is_err());
        let mut bad_portal = cert.clone();
        bad_portal.portal_bus_commit48[0] ^= 1;
        assert!(verify_rv64_elf_gpt_mmap_zk(&bad_portal, &expected).is_err());
    }

    #[test]
    fn rv64im_static_basic_block_lifter_and_ragged_zero_bits_standard128() {
        let prog = pinned_rv64im_gpt_program().unwrap();
        let start = std::time::Instant::now();
        let (stmt, proof) = prove_static_lifted_bb_zk(5, 3, BinZkProfile::Standard128, [0x99; 32])
            .expect("static lifted basic block R_8 must prove in Standard128");
        let prove = start.elapsed();
        let start = std::time::Instant::now();
        prog.verify(&stmt, &proof, &SemHidingPolicy::new(BinZkProfile::Standard128, dsig_binfield::Destination::Offchain))
            .expect("static lifted basic block R_8 must verify in Standard128");

        let verify = start.elapsed();
        eprintln!(
            "rv64_static_lift Standard128 ops=8 prove={prove:.2?} verify={verify:.2?} sem_proof={}B of_which_opening={}B",
            proof.to_bytes().len(), proof.opening.to_bytes().len()
        );

        let start = std::time::Instant::now();
        let exec = prog.execute(8, 5, 3, 16, [0; 4], vec![0; 4]).unwrap();
        assert_eq!(exec.statement, stmt);
        let compact = prog.prove(&exec, &SemProveOptions::new(SemHidingPolicy::Compact, [0x51; 32])).unwrap();
        let prove = start.elapsed();
        let start = std::time::Instant::now();
        prog.verify(&stmt, &compact, &SemHidingPolicy::Compact).unwrap();
        let verify = start.elapsed();
        let mut wrong = stmt.clone();
        wrong.settled_root[0] ^= 1;
        assert!(prog.verify(&wrong, &compact, &SemHidingPolicy::Compact).is_err());
        assert!(compact.to_bytes().len() < proof.to_bytes().len());
        eprintln!(
            "rv64_static_lift compact ops=8 prove={prove:.2?} verify={verify:.2?} sem_proof={}B of_which_opening={}B",
            compact.to_bytes().len(), compact.opening.to_bytes().len()
        );

        // Ragged isolation: `R_0..R_7` are all `None` (`0` committed bits!):
        for r_id in 0..8 {
            assert!(
                proof.trace_shape.region_lane_vars[r_id].is_none(),
                "untaken dynamic region R_{r_id} must allocate 0 committed bits"
            );
        }
        assert_eq!(proof.trace_shape.region_lane_vars[8], Some(0));

        // Check exact post-state registers pinned in `settled_root` (`[a0', a1', a2', pc']`):
        // demoStaticBb on `(a0=5, a1=3)` at `0x0000_7F01_0000_0000`:
        // x0 := 5 + 999 (discarded -> x0 == 0!)
        // t0 := 5 + 7 = 12; t1 := 3 << 3 = 24; t2 := 12 * 24 = 288
        // a2 := sext32(288 + 0x8000_0001) = sext32(0x8000_0121) = 0xFFFF_FFFF_8000_0121
        // t2 := 288 ^ 0x5A5A = 0x5B7A; a0 := 0x5B7A + x0 = 0x5B7A; a1 := 0x5B7A - 24 = 0x5B62
        assert_eq!(
            stmt.settled_root,
            [
                0x5B7A,
                0x5B62,
                0xFFFF_FFFF_8000_0121,
                0x0000_7F01_0000_0000 + 8 * 4,
            ]
        );
    }

    #[test]
    fn rv64im_gpt_negative_refuters_guard_write_x0_mmap_bus_and_divu_overflow() {
        let prog = pinned_rv64im_gpt_program().unwrap();

        // 1. `DIVU` remainder-overflow trap (`17 = 5 * 2 + 7` satisfies `a == b*q + r`, but `r = 7 >= 5`!):
        let divu_inst = encode_rv64_divu(1, 2, 3) as u64;
        let honest_div = prog
            .execute(4, divu_inst, 0, 16, [0; 4], vec![17, 5, 3, 2, 0, 0, 0, 0])
            .unwrap();
        assert_eq!(honest_div.statement.outcome, SemOutcome::Ok);

        let overflow_rem_div = prog
            .execute(4, divu_inst, 0, 16, [0; 4], vec![17, 5, 2, 7, 0, 0, 0, 0])
            .unwrap();
        assert_eq!(
            overflow_rem_div.statement.outcome,
            SemOutcome::Trap,
            "DIVU remainder overflow (r = 7 >= b = 5) must trap in R_4 circuit"
        );

        // 2. Guard-bit mismatch fault & `PROT_READ`-only write fault in `GptAddressSpace` + `R_0`/`R_5` circuit:
        let gpt_t = GptAddressSpace::standard_64bit();
        let text_vaddr = gpt_t.slot_vaddr(1, 0, 12);
        let mmap_vaddr = gpt_t.slot_vaddr(3, 0x42, 12);
        let mmap_words: [u64; 8] = [10, 20, 30, 40, 50, 60, 70, 80];
        let mmap_salt = [11, 22, 33, 44];
        let (d_lo, obj_dig) = mmap_obj_digest48(&mmap_words);
        let eh = rv64_pred_expr_hash(CERTIFIED_MMAP_OBJ_CONST_ID, d_lo);
        let mmap_c48 = rv64_bus_commit48(ZOLEAN_PROP_BUS_SCHEMA, eh, mmap_salt);

        let make_single_inst_gpt = |inst: u32| -> GptAddressSpace {
            let mut g = GptAddressSpace::standard_64bit();
            g.map_slot(1, GptCNode {
                guard: 0,
                guard_bits: 20,
                radix_bits: 12,
                rights: CapRights::PROT_EXEC | CapRights::MAP_VERIFIED_DATA,
                backing: FrameBacking::MmapVerifiedProofData {
                    words: pack_rv64_code_words(&[inst, encode_rv64_ecall()]),
                    obj_digest48: [0; BIN_DIGEST_BYTES],
                    bus_port_commit48: [0; BIN_DIGEST_BYTES],
                    schema_tag: 0,
                    const_id: 0,
                    bus_salt: [0; 4],
                },
            });
            g.map_slot(3, GptCNode {
                guard: 0x42,
                guard_bits: 20,
                radix_bits: 12,
                rights: CapRights::PROT_READ | CapRights::MAP_VERIFIED_DATA,
                backing: FrameBacking::MmapVerifiedProofData {
                    words: mmap_words.to_vec(),
                    obj_digest48: obj_dig,
                    bus_port_commit48: mmap_c48,
                    schema_tag: ZOLEAN_PROP_BUS_SCHEMA,
                    const_id: CERTIFIED_MMAP_OBJ_CONST_ID,
                    bus_salt: mmap_salt,
                },
            });
            g
        };

        let dummy_hints = [
            Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 },
            Rv64StepHint { hint0: 0, hint1: 0, is_portal_jalr: 0 },
        ];

        // 2a. Leaf guard-bit mismatch (`0x43` instead of `0x42` at bit 12):
        let bad_leaf_vaddr = mmap_vaddr ^ 0x1000;
        let g_ld = make_single_inst_gpt(encode_rv64_ld(5, 12, 0));
        assert_eq!(
            g_ld.translate(bad_leaf_vaddr, CapRights::PROT_READ),
            Err(GptFault::LeafGuardMismatch)
        );
        let boot_bad_guard = Rv64BootRegs {
            init_pc: text_vaddr,
            sp: 0,
            a0: 0,
            a1: 0,
            a2: bad_leaf_vaddr,
            a3: 0,
            a7: 93,
        };
        let (cfg_ptr, arena_bad_guard) =
            pack_rv64_gpt_initial_arena(&g_ld, 3, None, &boot_bad_guard, [0; 4], [0; 4], &dummy_hints);
        let exec_bad_guard = prog.execute(0, cfg_ptr, 0, 128, [0; 4], arena_bad_guard).unwrap();
        assert_eq!(
            exec_bad_guard.statement.outcome,
            SemOutcome::Trap,
            "1-bit leaf guard mismatch must trap in compiled SemBook"
        );

        // 2b. Root guard-bit mismatch (bit 48 set):
        let bad_root_vaddr = mmap_vaddr ^ (1u64 << 48);
        assert_eq!(
            g_ld.translate(bad_root_vaddr, CapRights::PROT_READ),
            Err(GptFault::RootGuardMismatch)
        );

        // 2c. `PROT_READ`-only write fault (`SD` into `MmapVerifiedProofData`):
        let g_sd = make_single_inst_gpt(encode_rv64_sd(10, 12, 0));
        assert_eq!(
            g_sd.translate(mmap_vaddr, CapRights::PROT_READ | CapRights::PROT_WRITE),
            Err(GptFault::InsufficientRights)
        );
        let boot_ro_wr = Rv64BootRegs {
            init_pc: text_vaddr,
            sp: 0,
            a0: 0xDEAD,
            a1: 0,
            a2: mmap_vaddr,
            a3: 0,
            a7: 93,
        };
        let (cfg_wr, arena_ro_wr) =
            pack_rv64_gpt_initial_arena(&g_sd, 3, None, &boot_ro_wr, [0; 4], [0; 4], &dummy_hints);
        let exec_ro_wr = prog.execute(0, cfg_wr, 0xDEAD, 128, [0; 4], arena_ro_wr).unwrap();
        assert_eq!(
            exec_ro_wr.statement.outcome,
            SemOutcome::Trap,
            "SD write to PROT_READ-only MmapVerifiedProofData must trap in compiled SemBook"
        );

        // 3. Forged `mmap` proof-object word in arena traps at `R_0` `DRGLINK/BUS/v1` boot verification:
        let mut g_forged_obj = g_ld.clone();
        if let Some(Some(leaf)) = g_forged_obj.slots.get_mut(3)
            && let FrameBacking::MmapVerifiedProofData { words, .. } = &mut leaf.backing
        {
            words[0] ^= 1; // tamper zero-copy proof word without valid `.zolean` commit48!
        }
        let boot_ok_vaddr = Rv64BootRegs {
            init_pc: text_vaddr,
            sp: 0,
            a0: 0,
            a1: 0,
            a2: mmap_vaddr,
            a3: 0,
            a7: 93,
        };
        let (cfg_forged, arena_forged) = pack_rv64_gpt_initial_arena(
            &g_forged_obj,
            3,
            None,
            &boot_ok_vaddr,
            [0; 4],
            [0; 4],
            &dummy_hints,
        );
        let exec_forged = prog.execute(0, cfg_forged, 0, 128, [0; 4], arena_forged).unwrap();
        assert_eq!(
            exec_forged.statement.outcome,
            SemOutcome::Trap,
            "tampered MmapVerifiedProofData word must trap R_0 DRGLINK/BUS/v1 check"
        );

        // 4. `x0` overwrite immunity in dynamic `R_1` stepper (`ADDI x0, a0, 999; ADD a0, x0, x0; ECALL`):
        let mut g_x0 = make_single_inst_gpt(encode_rv64_addi(0, 10, 999));
        if let Some(Some(leaf)) = g_x0.slots.get_mut(1)
            && let FrameBacking::MmapVerifiedProofData { words, .. } = &mut leaf.backing
        {
            *words = pack_rv64_code_words(&[
                encode_rv64_addi(0, 10, 999), // attempt `x0 := 555 + 999`
                encode_rv64_add(10, 0, 0),    // `a0 := x0 + x0` (must be `0`!)
                encode_rv64_ecall(),
            ]);
        }
        let trace_x0 = trace_rv64_guest(&g_x0, &boot_ok_vaddr, [0; RV64_TWIST_WORDS], 16).unwrap();
        assert_eq!(trace_x0.final_regs[0], 0);
        assert_eq!(trace_x0.final_a0, 0);

        // 5. REVIEW_05 #11: 9-word `MmapVerifiedProofData` rejected by BOTH Rust tracer AND `R_0` circuit (`mNumW == 8`)!
        let mut g_9w = g_ld.clone();
        if let Some(Some(leaf)) = g_9w.slots.get_mut(3)
            && let FrameBacking::MmapVerifiedProofData { words, .. } = &mut leaf.backing
        {
            words.push(0xBAD_9999);
        }
        assert!(
            trace_rv64_guest(&g_9w, &boot_ok_vaddr, [0; RV64_TWIST_WORDS], 16).is_err(),
            "9-word MmapVerifiedProofData must be refused by trace_rv64_guest"
        );
        let (cfg_9w, arena_9w) = pack_rv64_gpt_initial_arena(
            &g_9w,
            3,
            None,
            &boot_ok_vaddr,
            [0; 4],
            [0; 4],
            &dummy_hints,
        );
        let exec_9w = prog.execute(0, cfg_9w, 0, 128, [0; 4], arena_9w).unwrap();
        assert_eq!(
            exec_9w.statement.outcome,
            SemOutcome::Trap,
            "9-word MmapVerifiedProofData must trap R_0 (mNumW == 8)"
        );

        // 6. REVIEW_05 #8: synthetic ZoleanDeclKind::Axiom env is rejected by witness builder!
        let mut ax_env = build_certified_mmap_zolean_env(&mmap_words).unwrap();
        ax_env.env = HolographicEnv::build(vec![ZoleanEnvEntry::DeclTyping {
            const_id: CERTIFIED_MMAP_THM_CONST_ID,
            num_us: 0,
            decl_kind: ZoleanDeclKind::Axiom,
            raw_hash: ax_env.obj_expr_hash,
        }]);
        assert!(!ax_env.is_synthetic_axiom_free());
        assert!(build_certified_mmap_zolean_witness(&ax_env, mmap_salt).is_err());
    }
}
