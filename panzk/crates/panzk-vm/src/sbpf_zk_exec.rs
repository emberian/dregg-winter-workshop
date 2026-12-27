// SPDX-License-Identifier: AGPL-3.0-or-later
//! Full Stateful Solana `sBPF v0..v3` Execution Zero-Knowledge Pipeline (`PanZk.Zkvm.SbpfZkExec`).
//!
//! Single-source Lean 4 specification and circuit emitters:
//! - `panzk/lean/PanZk/Zkvm/SbpfCallRegions.lean` (`callBook` -> `sbpf_zk_exec.sembook`: the instruction
//!   families of `SbpfChiplets.lean`, the syscalls of `SbpfSyscalls.lean` and recorded invocations)
//! - `panzk/lean/PanZk/Zkvm/SbpfSparse.lean` (`sparseCallBook` -> `sbpf_zk_exec_sparse.sembook`: the same families over the
//!   part of a program a run touches, which is what [`cpi`] proves runs on; `sbpf_zk_exec/sparse.rs`)
//! - `panzk/lean/PanZk/Zkvm/SbpfZkExec.lean` (`sbpfLiftedSettlementCircuit` ->
//!   `sbpf_lifted_token_settlement.wprog`, `sbpfSettledRoot_inj`)
//! - `panzk/lean/PanZk/Zkvm/GigacircuitShardOps.lean` & `GigacircuitSparseRam.lean`
//!   (`opRowOk`, `dictRowOk`, `tree_cancelled_sparse_ram_sound` ->
//!   `gigacircuit_sparse_ram_merge.sembook`)
//!
//! Architecture:
//! 1. **Universal `sBPF v0..v3` Bytecode Execution (`sbpf_zk_exec.sembook`)**:
//!    One region per instruction family. Executes `sBPF v0..v3` programs whose syscalls are the memory, unit
//!    and stack-height ones, with cross-program invocations as call records ([`cpi`]) (64-bit & 32-bit ALU, `v2` PQR
//!    `UHMUL64`/`SHMUL64`/`SDIV`/`SMOD`/`HOR64`, barrel shifts, `LE`/`BE` endianness, `LDDW`,
//!    `JA`/`JCC64`/`v3` `JCC32` branches, 64-frame internal `CALL_IMM`/`CALLX`/`EXIT` subroutine
//!    call stack, read-only `.rodata`, and 1/2/4/8-byte aligned & cross-word mutable Stack/Heap/
//!    Account RAM `LDX`/`STX`/`ST_IMM`), proving execution via `simd_jit::CompiledWordWitness` +
//!    `dsig_slab` (`RaggedSimdWordAndCo`, `IntMulCo`, `PointerLinkCo`, `AdjacentLinkCo`,
//!    `SimdBinExtMulCo`, `ZkSlab` `UniformPlan` `ZKU1`) on CPU or Vulkan GPU.
//! 2. **Sharded Conflict-DAG Parallel Multi-Tx Waves (`GigacircuitSparseRam` $O(|D_L|+|D_R|)$)**:
//!    Every access names its record and the previous one of its word, checked in the lane that makes it;
//!    the entry region checks that the run used every record, and emits
//!    an in-circuit salted 48-byte `DRGLINK/BUS/v1` `"GIGARAM1"` boundary commitment. Across $P$
//!    parallel execution shards, `gigacircuit_sparse_ram_merge.sembook` merges `(L, R)` boundary
//!    dictionaries in $O(|D_L| + |D_R|)$ time with **zero global `(addr, timestamp)` sort**,
//!    proving multiplicative `GF(2^320)` boundary cancellation (`Acc_N = Acc_L * Acc_R`).
//! 3. **Lifted Basic-Block `WPRG` Kernel & On-Chain `SBPFv3` Settlement**:
//!    Evaluates `sbpf_lifted_token_settlement.wprog` via `simd_jit::CompiledWordWitness::eval_batch`
//!    and proves both in `dsig_slab` (`SimdWordAndCo` + `ZkSlabProver` `UniformPlan`) and in
//!    `dsig_solana_wire` (`SLAB` v2 `Everyday80` & `Standard128`) for direct on-chain verification
//!    by `dsig_solana_sbf.so` (`SBPFv3`).

use std::collections::BTreeMap;
use std::sync::OnceLock;

use dsig_binfield::{BinDigest, BinExt, BinTranscript, BinZkProfile, Destination, GF2_64};
use dsig_field::drglink::digest48_to_words;
use dsig_field::keccak::keccak_p;
use dsig_field::rng::XofRng;
use dsig_slab::hidden::{Coprocessor, HiddenProof};
use dsig_slab::wiring::{Wiring, WiringProof};
use dsig_slab::word_ops::{
    SimdWordAndCo, SimdWordAndProof, WordCircuitBundle,
};
use dsig_slab::zk::{PlanChoice, ZkSlabProver, ZkSlabVerifier, ZkUniformOpening};
use dsig_slab::Layout;

use crate::dag_pcd::DagPcdError;
use crate::gigacircuit_ram::{
    GigacircuitNodeWitness, SCHEMA_GIGA_RAM_BUS, SparseBoundarySlot, SparseRamOp,
    embedded_gigacircuit_merge_program, giga_summary_256, merge_sparse_boundaries, ram_ufd_factor,
    sparse_dict_digests,
};
use crate::sem_vm::{
    SemEffect, SemExecution, SemHidingPolicy, SemOutcome, SemProveOptions, SemVmError, SemVmProgram,
    SemVmStatement, SemVmZkProof,
};
use crate::simd_jit::{CompiledWordWitness, SimdJitError};
use crate::zolean::{BusPortDir, ZoleanBusPort, ZoleanBusWitness};
use crate::{fresh_zk_seed, ts12};

pub mod address;
pub mod cpi;
mod curve;
#[cfg(feature = "sbpf-loader")]
pub mod elf;
mod sparse;
pub mod host;
mod syscalls;
mod token_leaf;

pub use sparse::{
    SBPF_ZK_EXEC_SPARSE_SEMBOOK, SparsePublicIo, SparseProgramImage, SparseRunProof, execute_padded_run, execute_sparse_run, pinned_sbpf_zk_exec_sparse_program,
    prove_sparse_run, tape_digest, touched_digest, verify_sparse_run,
};
use syscalls::{GuestRam, Machine};
pub use syscalls::{
    SYSVAR_CLOCK_ID, SYSVAR_RENT_ID, SbpfSliceAccess, SbpfSysCfg, SbpfSyscall, number as syscall_number,
    syscall_ram_ops,
};

/// The book of `PanZk.Zkvm.SbpfCallRegions.callBook`, `sbpf_zk_exec.sembook` (`SVB7`).
pub const SBPF_ZK_EXEC_SEMBOOK: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/sbpf/sbpf_zk_exec.sembook");

/// Single-source Lean-emitted lifted settlement word circuit `sbpf_lifted_token_settlement.wprog` (`WPRG` v1).
pub const SBPF_LIFTED_TOKEN_SETTLEMENT_WPROG: &[u8] =
    include_bytes!("../../panzk-zkvm/artifacts/sbpf/sbpf_lifted_token_settlement.wprog");

/// Domain tag `"SBPFPROG"` matching `PanZk.Zkvm.SbpfZkExec.domSbpfProg`.
pub const DOM_SBPF_PROG: u64 = 0x5342_5046_5052_4F47;
/// Domain tag `"SBPFREGS"` matching `PanZk.Zkvm.SbpfZkExec.domSbpfRegs`.
pub const DOM_SBPF_REGS: u64 = 0x5342_5046_5245_4753;
/// Domain tag `"SBPFSTLD"` matching `PanZk.Zkvm.SbpfZkExec.domSbpfSettled`.
pub const DOM_SBPF_SETTLED: u64 = 0x5342_5046_5354_4C44;

/// Guest virtual base of read-only `.rodata` (`0x1_0000_0000`).
pub const SBPF_MM_RODATA_START: u64 = 0x0000_0001_0000_0000;
/// Guest virtual base of stack frames (`0x2_0000_0000`).
pub const SBPF_MM_STACK_START: u64 = 0x0000_0002_0000_0000;
/// Guest virtual base of heap (`0x3_0000_0000`).
pub const SBPF_MM_HEAP_START: u64 = 0x0000_0003_0000_0000;
/// Guest virtual base of serialized Solana account / instruction input (`0x4_0000_0000`).
pub const SBPF_MM_INPUT_START: u64 = 0x0000_0004_0000_0000;
/// Bytes in one stack frame.
pub const SBPF_FRAME_SIZE: u64 = 4096;

const LIFTED_PROTOCOL_TAG: &[u8] = b"panzk-zkvm/sbpf-lifted-settlement/zk/v1";

/// Load the canonical Lean-emitted `sbpf_zk_exec.sembook` once.
pub fn pinned_sbpf_zk_exec_program() -> Result<&'static SemVmProgram, SbpfZkError> {
    static PROG: OnceLock<SemVmProgram> = OnceLock::new();
    if let Some(p) = PROG.get() {
        return Ok(p);
    }
    let parsed = SemVmProgram::from_lean_book_bytes(SBPF_ZK_EXEC_SEMBOOK)?;
    Ok(PROG.get_or_init(|| parsed))
}

/// Load and SIMD-JIT-compile `sbpf_lifted_token_settlement.wprog` once.
pub fn pinned_lifted_settlement_kernel() -> Result<&'static (WordCircuitBundle, CompiledWordWitness), SbpfZkError> {
    static KERNEL: OnceLock<(WordCircuitBundle, CompiledWordWitness)> = OnceLock::new();
    if let Some(k) = KERNEL.get() {
        return Ok(k);
    }
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(SBPF_LIFTED_TOKEN_SETTLEMENT_WPROG)
        .map_err(|e| SbpfZkError::Slab(format!("decode WPRG: {e:?}")))?;
    // `SemReg` fixed header words `[wEn=0, wArg0=1, wArg1=2, wFuelIn=3]` + `wCarry 0..11 = 7..=18`:
    let mut inputs = vec![0usize, 1, 2, 3];
    inputs.extend(7..19);
    let jit = CompiledWordWitness::compile(&bundle.and_system, &inputs)?;
    Ok(KERNEL.get_or_init(|| (bundle, jit)))
}

/// Errors produced during `sBPF v0..v3` tracing, proving, or cryptographic verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SbpfZkError {
    Entropy(String),
    SemVm(SemVmError),
    DagPcd(DagPcdError),
    SimdJit(SimdJitError),
    Slab(String),
    InvalidBytecode(&'static str),
    ExecutionFault(&'static str),
    CircuitTrapped(SemOutcome),
    PublicIoMismatch(&'static str),
    BusLinkMismatch(&'static str),
    /// The run reached a syscall whose record it does not have.
    NeedsRecord(Box<cpi::CallSite>),
    Cpi(cpi::CpiError),
}

impl From<SemVmError> for SbpfZkError {
    fn from(e: SemVmError) -> Self {
        Self::SemVm(e)
    }
}

impl From<DagPcdError> for SbpfZkError {
    fn from(e: DagPcdError) -> Self {
        Self::DagPcd(e)
    }
}

impl From<SimdJitError> for SbpfZkError {
    fn from(e: SimdJitError) -> Self {
        Self::SimdJit(e)
    }
}

// =================================================================================================
// 1. `sBPF v0..v3` ISA Version, Bytecode Assembler & Reference Tracer
// =================================================================================================

/// Solana `sBPF` ISA version (`e_flags` `0..=3` in ELF64 header, matching `Trjitt.Sbpf.Version`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SbpfVersion {
    V0 = 0,
    V1 = 1,
    V2 = 2,
    V3 = 3,
}

impl SbpfVersion {
    #[inline]
    pub const fn as_u64(self) -> u64 {
        self as u64
    }

    #[inline]
    pub const fn move_mem_classes(self) -> bool {
        matches!(self, Self::V2)
    }

    #[inline]
    pub const fn enable_pqr(self) -> bool {
        matches!(self, Self::V2)
    }

    #[inline]
    pub const fn explicit_sign_ext(self) -> bool {
        matches!(self, Self::V2)
    }

    #[inline]
    pub const fn swap_sub_imm(self) -> bool {
        matches!(self, Self::V2)
    }

    /// Whether the program moves its own frame pointer, so that a call leaves `r10` alone.
    #[inline]
    pub const fn manual_stack_frame_bump(self) -> bool {
        matches!(self, Self::V1 | Self::V2)
    }
}

/// Where a run's text, read-only data, stack, heap and input lie in guest memory: the six layout
/// words in arena cells `18..=20` (`PanZk.Zkvm.SbpfZkExec.sbpfCfgCell`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SbpfLayout {
    /// Address `callx` counts 8-byte slots from.
    pub text_vaddr: u64,
    /// Address of the read-only data.
    pub ro_vaddr: u64,
    /// Whether every stack frame is followed by an unmapped frame.
    pub gaps: bool,
    /// Byte lengths of the stack, heap and input regions.
    pub stack_len: u64,
    pub heap_len: u64,
    pub input_len: u64,
}

impl SbpfLayout {
    /// 64 stack frames without gaps, a 32 KiB heap, text at `text_vaddr`, and read-only data at
    /// `0x1_0000_0000` in `v0..v2` and at `0` in `v3`.
    pub const fn for_program(version: SbpfVersion, text_vaddr: u64, input_len: u64) -> Self {
        Self {
            text_vaddr,
            ro_vaddr: if matches!(version, SbpfVersion::V3) { 0 } else { SBPF_MM_RODATA_START },
            gaps: false,
            stack_len: 64 * SBPF_FRAME_SIZE,
            heap_len: 32 * 1024,
            input_len,
        }
    }

    /// 64 stack frames without gaps, a 32 KiB heap, text at `0x1_0000_0000`, and read-only data at
    /// the same address in `v0..v2` and at `0` in `v3`.
    pub const fn for_version(version: SbpfVersion, input_len: u64) -> Self {
        Self::for_program(version, SBPF_MM_RODATA_START, input_len)
    }

    /// The advance of `r10` on an internal call.
    pub const fn call_frame_bump(&self, version: SbpfVersion) -> u64 {
        if version.manual_stack_frame_bump() {
            0
        } else if self.gaps {
            2 * SBPF_FRAME_SIZE
        } else {
            SBPF_FRAME_SIZE
        }
    }

    /// The size bounds the entry region `R_0` puts on the layout.
    fn check(&self, num_slots: usize, ro_len: usize) -> Result<(), SbpfZkError> {
        let stack_cap = if self.gaps { 1u64 << 31 } else { 1 << 32 };
        let ro_cap = 1u64 << 33;
        if num_slots as u64 >= 1 << 32
            || self.stack_len > stack_cap
            || (self.gaps && !self.stack_len.is_multiple_of(SBPF_FRAME_SIZE))
            || self.heap_len > 1 << 32
            || self.input_len > 1 << 32
            || self.ro_vaddr > ro_cap
            || ro_len as u64 > ro_cap
            || self.ro_vaddr + ro_len as u64 > ro_cap
        {
            return Err(SbpfZkError::InvalidBytecode("sBPF memory layout out of range"));
        }
        Ok(())
    }

    /// Whether the `width > 0` bytes at `vaddr` lie in the stack, the heap or the input
    /// (`SbpfWordSem.ramOk`).
    fn in_ram(&self, vaddr: u64, width: u64) -> bool {
        let lo32 = vaddr & 0xFFFF_FFFF;
        match vaddr >> 32 {
            2 if self.gaps => {
                lo32 < 2 * self.stack_len
                    && lo32 & SBPF_FRAME_SIZE == 0
                    && width <= SBPF_FRAME_SIZE - lo32 % SBPF_FRAME_SIZE
            }
            2 => lo32.saturating_add(width) <= self.stack_len,
            3 => lo32.saturating_add(width) <= self.heap_len,
            4 => lo32.saturating_add(width) <= self.input_len,
            _ => false,
        }
    }

    /// The offset into the read-only data of `width` bytes at `vaddr`, if they lie in it
    /// (`SbpfWordSem.roOk`).
    fn ro_offset(&self, vaddr: u64, width: u64, ro_len: usize) -> Option<usize> {
        let off = vaddr.checked_sub(self.ro_vaddr)?;
        (off.checked_add(width)? <= ro_len as u64).then_some(off as usize)
    }
}

/// Pack a raw 8-byte little-endian `sBPF` instruction slot (`opc | dst<<8 | src<<12 | off<<16 | imm<<32`).
#[inline]
pub const fn sbpf_raw(opc: u8, dst: u8, src: u8, off: i16, imm: i32) -> u64 {
    (opc as u64)
        | (((dst & 0x0F) as u64) << 8)
        | (((src & 0x0F) as u64) << 12)
        | (((off as u16) as u64) << 16)
        | (((imm as u32) as u64) << 32)
}

/// Version-aware `sBPF v0..v3` instruction encoders matching `Trjitt.Sbpf`.
pub mod insn {
    use super::{SbpfVersion, sbpf_raw};

    pub const fn add64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x07, dst, 0, 0, imm) }
    pub const fn add64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x0f, dst, src, 0, 0) }
    pub const fn sub64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x17, dst, 0, 0, imm) }
    pub const fn sub64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x1f, dst, src, 0, 0) }
    pub const fn or64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x47, dst, 0, 0, imm) }
    pub const fn or64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x4f, dst, src, 0, 0) }
    pub const fn and64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x57, dst, 0, 0, imm) }
    pub const fn and64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x5f, dst, src, 0, 0) }
    pub const fn lsh64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x67, dst, 0, 0, imm) }
    pub const fn lsh64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x6f, dst, src, 0, 0) }
    pub const fn rsh64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x77, dst, 0, 0, imm) }
    pub const fn rsh64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x7f, dst, src, 0, 0) }
    pub const fn neg64(dst: u8) -> u64 { sbpf_raw(0x87, dst, 0, 0, 0) }
    pub const fn xor64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xa7, dst, 0, 0, imm) }
    pub const fn xor64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xaf, dst, src, 0, 0) }
    pub const fn mov64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xb7, dst, 0, 0, imm) }
    pub const fn mov64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xbf, dst, src, 0, 0) }
    pub const fn arsh64_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xc7, dst, 0, 0, imm) }
    pub const fn arsh64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xcf, dst, src, 0, 0) }
    pub const fn hor64_imm(dst: u8, imm: u32) -> u64 { sbpf_raw(0xf7, dst, 0, 0, imm as i32) }

    pub const fn add32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x04, dst, 0, 0, imm) }
    pub const fn add32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x0c, dst, src, 0, 0) }
    pub const fn sub32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x14, dst, 0, 0, imm) }
    pub const fn sub32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x1c, dst, src, 0, 0) }
    pub const fn or32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x44, dst, 0, 0, imm) }
    pub const fn or32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x4c, dst, src, 0, 0) }
    pub const fn and32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x54, dst, 0, 0, imm) }
    pub const fn and32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x5c, dst, src, 0, 0) }
    pub const fn lsh32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x64, dst, 0, 0, imm) }
    pub const fn lsh32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x6c, dst, src, 0, 0) }
    pub const fn rsh32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0x74, dst, 0, 0, imm) }
    pub const fn rsh32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x7c, dst, src, 0, 0) }
    pub const fn xor32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xa4, dst, 0, 0, imm) }
    pub const fn xor32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xac, dst, src, 0, 0) }
    pub const fn mov32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xb4, dst, 0, 0, imm) }
    pub const fn mov32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xbc, dst, src, 0, 0) }
    pub const fn arsh32_imm(dst: u8, imm: i32) -> u64 { sbpf_raw(0xc4, dst, 0, 0, imm) }
    pub const fn arsh32_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xcc, dst, src, 0, 0) }

    pub const fn mul64_imm(ver: SbpfVersion, dst: u8, imm: i32) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x96 } else { 0x27 }, dst, 0, 0, imm)
    }
    pub const fn mul64_reg(ver: SbpfVersion, dst: u8, src: u8) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x9e } else { 0x2f }, dst, src, 0, 0)
    }
    pub const fn div64_imm(ver: SbpfVersion, dst: u8, imm: i32) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x56 } else { 0x37 }, dst, 0, 0, imm)
    }
    pub const fn div64_reg(ver: SbpfVersion, dst: u8, src: u8) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x5e } else { 0x3f }, dst, src, 0, 0)
    }
    pub const fn mod64_imm(ver: SbpfVersion, dst: u8, imm: i32) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x76 } else { 0x97 }, dst, 0, 0, imm)
    }
    pub const fn mod64_reg(ver: SbpfVersion, dst: u8, src: u8) -> u64 {
        sbpf_raw(if ver.enable_pqr() { 0x7e } else { 0x9f }, dst, src, 0, 0)
    }
    pub const fn uhmul64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0x3e, dst, src, 0, 0) }
    pub const fn shmul64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xbe, dst, src, 0, 0) }
    pub const fn sdiv64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xde, dst, src, 0, 0) }
    pub const fn smod64_reg(dst: u8, src: u8) -> u64 { sbpf_raw(0xfe, dst, src, 0, 0) }

    pub const fn be16(dst: u8) -> u64 { sbpf_raw(0xdc, dst, 0, 0, 16) }
    pub const fn be32(dst: u8) -> u64 { sbpf_raw(0xdc, dst, 0, 0, 32) }
    pub const fn be64(dst: u8) -> u64 { sbpf_raw(0xdc, dst, 0, 0, 64) }
    pub const fn le16(dst: u8) -> u64 { sbpf_raw(0xd4, dst, 0, 0, 16) }
    pub const fn le32(dst: u8) -> u64 { sbpf_raw(0xd4, dst, 0, 0, 32) }
    pub const fn le64(dst: u8) -> u64 { sbpf_raw(0xd4, dst, 0, 0, 64) }

    pub const fn lddw(dst: u8, val: u64) -> [u64; 2] {
        [sbpf_raw(0x18, dst, 0, 0, val as u32 as i32), sbpf_raw(0x00, 0, 0, 0, (val >> 32) as u32 as i32)]
    }

    pub const fn ldxb(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x2c } else { 0x71 }, dst, src, off, 0)
    }
    pub const fn ldxh(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x3c } else { 0x69 }, dst, src, off, 0)
    }
    pub const fn ldxw(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x8c } else { 0x61 }, dst, src, off, 0)
    }
    pub const fn ldxdw(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x9c } else { 0x79 }, dst, src, off, 0)
    }

    pub const fn stxb(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x2f } else { 0x73 }, dst, src, off, 0)
    }
    pub const fn stxh(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x3f } else { 0x6b }, dst, src, off, 0)
    }
    pub const fn stxw(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x8f } else { 0x63 }, dst, src, off, 0)
    }
    pub const fn stxdw(ver: SbpfVersion, dst: u8, src: u8, off: i16) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x9f } else { 0x7b }, dst, src, off, 0)
    }

    pub const fn stb(ver: SbpfVersion, dst: u8, off: i16, imm: i32) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x27 } else { 0x72 }, dst, 0, off, imm)
    }
    pub const fn sth(ver: SbpfVersion, dst: u8, off: i16, imm: i32) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x37 } else { 0x6a }, dst, 0, off, imm)
    }
    pub const fn stw(ver: SbpfVersion, dst: u8, off: i16, imm: i32) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x87 } else { 0x62 }, dst, 0, off, imm)
    }
    pub const fn stdw(ver: SbpfVersion, dst: u8, off: i16, imm: i32) -> u64 {
        sbpf_raw(if ver.move_mem_classes() { 0x97 } else { 0x7a }, dst, 0, off, imm)
    }

    pub const fn ja(off: i16) -> u64 { sbpf_raw(0x05, 0, 0, off, 0) }
    pub const fn jeq_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x15, dst, 0, off, imm) }
    pub const fn jeq_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x1d, dst, src, off, 0) }
    pub const fn jgt_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x25, dst, 0, off, imm) }
    pub const fn jgt_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x2d, dst, src, off, 0) }
    pub const fn jge_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x35, dst, 0, off, imm) }
    pub const fn jge_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x3d, dst, src, off, 0) }
    pub const fn jset_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x45, dst, 0, off, imm) }
    pub const fn jset_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x4d, dst, src, off, 0) }
    pub const fn jne_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x55, dst, 0, off, imm) }
    pub const fn jne_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x5d, dst, src, off, 0) }
    pub const fn jsgt_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x65, dst, 0, off, imm) }
    pub const fn jsgt_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x6d, dst, src, off, 0) }
    pub const fn jsge_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x75, dst, 0, off, imm) }
    pub const fn jsge_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0x7d, dst, src, off, 0) }
    pub const fn jlt_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0xa5, dst, 0, off, imm) }
    pub const fn jlt_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0xad, dst, src, off, 0) }
    pub const fn jle_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0xb5, dst, 0, off, imm) }
    pub const fn jle_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0xbd, dst, src, off, 0) }
    pub const fn jslt_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0xc5, dst, 0, off, imm) }
    pub const fn jslt_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0xcd, dst, src, off, 0) }
    pub const fn jsle_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0xd5, dst, 0, off, imm) }
    pub const fn jsle_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0xdd, dst, src, off, 0) }

    /// V3 32-bit conditional branches (`BPF_JMP32`, class `0x06`).
    pub const fn jeq32_imm(dst: u8, imm: i32, off: i16) -> u64 { sbpf_raw(0x16, dst, 0, off, imm) }
    pub const fn jlt32_reg(dst: u8, src: u8, off: i16) -> u64 { sbpf_raw(0xae, dst, src, off, 0) }

    /// Internal PC-relative call (`0x85, src = 1`, `target_pc = pc + 1 + rel_off`).
    pub const fn call_rel(rel_off: i32) -> u64 { sbpf_raw(0x85, 0, 1, 0, rel_off) }
    /// Indirect register call (`0x8d`, encoding register per `v0..v3`).
    pub const fn callx(ver: SbpfVersion, reg: u8) -> u64 {
        match ver {
            SbpfVersion::V0 | SbpfVersion::V1 => sbpf_raw(0x8d, 0, 0, 0, reg as i32),
            SbpfVersion::V2 => sbpf_raw(0x8d, 0, reg, 0, 0),
            SbpfVersion::V3 => sbpf_raw(0x8d, reg, 0, 0, 0),
        }
    }
    /// Syscall by number (`0x85`, source field `0`).
    pub const fn syscall(number: u32) -> u64 { sbpf_raw(0x85, 0, 0, 0, number as i32) }
    pub const fn exit() -> u64 { sbpf_raw(0x95, 0, 0, 0, 0) }
}

/// Decode raw `.text` bytes (`8`-byte little-endian `sBPF` instruction slots) into `[u64]`.
pub fn decode_sbpf_text_bytes(bytes: &[u8]) -> Result<Vec<u64>, SbpfZkError> {
    if bytes.is_empty() || !bytes.len().is_multiple_of(8) {
        return Err(SbpfZkError::InvalidBytecode("sBPF text must be non-empty and 8-byte aligned"));
    }
    Ok(bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

/// Input specification for one `sBPF v0..v3` execution shard.
#[derive(Clone, Debug)]
pub struct SbpfShardInput {
    pub shard_index: usize,
    pub version: SbpfVersion,
    pub code_slots: Vec<u64>,
    pub entry_pc: usize,
    pub rodata: Vec<u8>,
    /// Initial registers `r1..r10` (`r0` starts at `0`, `r1` typically `SBPF_MM_INPUT_START`,
    /// `r10` typically `SBPF_MM_STACK_START + 0x1000`).
    pub initial_regs: [u64; 10],
    /// Initial mutable 64-bit aligned RAM words (`addr & 7 == 0`, `addr >= SBPF_MM_STACK_START`).
    pub initial_ram: BTreeMap<u64, u64>,
    pub layout: SbpfLayout,
    pub sys: SbpfSysCfg,
    /// Compute-unit limit.
    pub fuel_budget: u64,
}

/// Deterministic trace and witness material produced by [`trace_sbpf_shard`].
#[derive(Clone, Debug)]
pub struct SbpfExecutionTrace {
    pub shard_index: usize,
    pub version: SbpfVersion,
    pub prog_digest: [u64; 4],
    pub init_regs_digest: [u64; 4],
    pub final_regs: [u64; 11],
    pub exit_code: u64,
    pub cu_used: u64,
    /// Advice tape: one `(quotient, remainder)` entry per executed instruction, zero where unused.
    pub div_hints: Vec<[u64; 2]>,
    /// The slot of each executed instruction.
    pub pcs: Vec<u32>,
    /// The least interval of offsets that holds every read-only byte an instruction loads.
    pub ro_loads: Option<(usize, usize)>,
    /// Word accesses of loads and stores. A syscall's are in `syscalls`.
    pub ram_ops: Vec<SparseRamOp>,
    pub syscalls: Vec<SbpfSyscall>,
    /// The return data the run leaves.
    pub return_data: Vec<u8>,
    /// Every word touched by a load, a store or a syscall.
    pub slots: Vec<SparseBoundarySlot>,
    pub post_ram: BTreeMap<u64, u64>,
    pub pre_dict_digest: [u64; 4],
    pub post_dict_digest: [u64; 4],
}

/// The read-only data as little-endian 64-bit words, zero padded to a whole number of 2-word cells.
fn rodata_words(rodata: &[u8]) -> Vec<u64> {
    let mut words: Vec<u64> = rodata
        .chunks(8)
        .map(|chunk| {
            let mut buf = [0u8; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(buf)
        })
        .collect();
    if !words.len().is_multiple_of(2) {
        words.push(0);
    }
    words
}

/// Compute `prog_digest` matching `PanZk.Zkvm.SbpfZkExec` (`R_0` + `R_7`): version, sizes, entry
/// slot, the layout's addresses and `gaps`, then one hash chain over the code's cells and the
/// read-only data's.
pub fn compute_sbpf_prog_digest(
    version: SbpfVersion,
    code_slots: &[u64],
    entry_pc: usize,
    rodata: &[u8],
    layout: &SbpfLayout,
) -> [u64; 4] {
    let seed = ts12([
        DOM_SBPF_PROG,
        version.as_u64(),
        code_slots.len() as u64,
        entry_pc as u64,
        rodata.len() as u64,
        layout.text_vaddr,
        layout.ro_vaddr,
        layout.gaps as u64,
    ]);
    code_slots
        .chunks(2)
        .chain(rodata_words(rodata).chunks(2))
        .enumerate()
        .fold(seed, |h, (idx, cell)| {
            let w1 = cell.get(1).copied().unwrap_or(0);
            ts12([h[0], h[1], h[2], h[3], cell[0], w1, idx as u64, 1])
        })
}

/// Compute `init_regs_digest` over `r1..r10`, the stack, heap and input lengths and the invocation depth, matching
/// `PanZk.Zkvm.SbpfZkExec`.
pub fn compute_sbpf_init_regs_digest(r1_10: &[u64; 10], layout: &SbpfLayout, stack_height: u64) -> [u64; 4] {
    let h0 = ts12([
        DOM_SBPF_REGS,
        r1_10[0],
        r1_10[1],
        r1_10[2],
        r1_10[3],
        r1_10[4],
        r1_10[5],
        r1_10[6],
    ]);
    let h1 = ts12([h0[0], h0[1], h0[2], h0[3], r1_10[7], r1_10[8], r1_10[9], 0]);
    ts12([
        h1[0], h1[1], h1[2], h1[3],
        layout.stack_len, layout.heap_len, layout.input_len, stack_height,
    ])
}

/// Compute `sbpfSettledRoot` matching `PanZk.Zkvm.SbpfZkExec.sbpfSettledRoot`.
pub fn compute_sbpf_settled_root(
    prog_digest: [u64; 4],
    init_regs_digest: [u64; 4],
    pre_dict_digest: [u64; 4],
    post_dict_digest: [u64; 4],
    version: SbpfVersion,
    exit_code: u64,
    cu_used: u64,
    bus_commit: &BinDigest,
    calls_digest: [u64; 4],
) -> [u64; 4] {
    let bw = digest48_to_words(bus_commit);
    let prog_regs_h = ts12([
        prog_digest[0], prog_digest[1], prog_digest[2], prog_digest[3],
        init_regs_digest[0], init_regs_digest[1], init_regs_digest[2], init_regs_digest[3],
    ]);
    let ram_h = ts12([
        pre_dict_digest[0], pre_dict_digest[1], pre_dict_digest[2], pre_dict_digest[3],
        post_dict_digest[0], post_dict_digest[1], post_dict_digest[2], post_dict_digest[3],
    ]);
    let left_h = ts12([
        prog_regs_h[0], prog_regs_h[1], prog_regs_h[2], prog_regs_h[3],
        ram_h[0], ram_h[1], ram_h[2], ram_h[3],
    ]);
    let meta_lo = ts12([
        DOM_SBPF_SETTLED,
        version.as_u64(),
        exit_code,
        cu_used,
        bw[0],
        bw[1],
        bw[2],
        bw[3],
    ]);
    let meta_hi = ts12([
        DOM_SBPF_SETTLED ^ 1,
        bw[4],
        bw[5],
        0,
        meta_lo[0],
        meta_lo[1],
        meta_lo[2],
        meta_lo[3],
    ]);
    let run = ts12([
        left_h[0], left_h[1], left_h[2], left_h[3],
        meta_hi[0], meta_hi[1], meta_hi[2], meta_hi[3],
    ]);
    ts12([
        run[0], run[1], run[2], run[3],
        calls_digest[0], calls_digest[1], calls_digest[2], calls_digest[3],
    ])
}

#[inline]
fn sext32(x: u32) -> u64 {
    (x as i32 as i64) as u64
}

#[inline]
fn eval_jcc64(hi4: u8, a: u64, b: u64) -> Result<bool, SbpfZkError> {
    Ok(match hi4 {
        0x1 => a == b,
        0x2 => a > b,
        0x3 => a >= b,
        0x4 => (a & b) != 0,
        0x5 => a != b,
        0x6 => (a as i64) > (b as i64),
        0x7 => (a as i64) >= (b as i64),
        0xa => a < b,
        0xb => a <= b,
        0xc => (a as i64) < (b as i64),
        0xd => (a as i64) <= (b as i64),
        _ => return Err(SbpfZkError::InvalidBytecode("invalid JCC64 condition")),
    })
}

#[inline]
fn eval_jcc32(hi4: u8, a: u64, b: u64) -> Result<bool, SbpfZkError> {
    let (a32, b32) = (a as u32, b as u32);
    Ok(match hi4 {
        0x1 => a32 == b32,
        0x2 => a32 > b32,
        0x3 => a32 >= b32,
        0x4 => (a32 & b32) != 0,
        0x5 => a32 != b32,
        0x6 => (a32 as i32) > (b32 as i32),
        0x7 => (a32 as i32) >= (b32 as i32),
        0xa => a32 < b32,
        0xb => a32 <= b32,
        0xc => (a32 as i32) < (b32 as i32),
        0xd => (a32 as i32) <= (b32 as i32),
        _ => return Err(SbpfZkError::InvalidBytecode("invalid JCC32 condition")),
    })
}

/// Trace an `sBPF v0..v3` shard deterministically (`PanZk.Zkvm.SbpfWordSem.run`), recording all
/// division/modulo magnitude hints and local mutable-RAM RMW operations (`0` global
/// `(addr, timestamp)` sort).
pub fn trace_sbpf_shard(input: &SbpfShardInput) -> Result<SbpfExecutionTrace, SbpfZkError> {
    let mut trace = trace_run(input)?;
    trace.prog_digest =
        compute_sbpf_prog_digest(input.version, &input.code_slots, input.entry_pc, &input.rodata, &input.layout);
    Ok(trace)
}

/// [`trace_sbpf_shard`] without the program's digest, which is left zero.
pub fn trace_run(input: &SbpfShardInput) -> Result<SbpfExecutionTrace, SbpfZkError> {
    if input.code_slots.is_empty() || input.entry_pc >= input.code_slots.len() {
        return Err(SbpfZkError::InvalidBytecode("empty sBPF bytecode or entry_pc out of bounds"));
    }
    if input.initial_ram.keys().any(|&a| (a & 7) != 0 || a < SBPF_MM_STACK_START) {
        return Err(SbpfZkError::ExecutionFault("initial_ram keys must be 8-byte aligned >= 0x2_0000_0000"));
    }
    let layout = &input.layout;
    layout.check(input.code_slots.len(), input.rodata.len())?;

    let ver = input.version;
    let mut regs = [0u64; 11];
    regs[1..11].copy_from_slice(&input.initial_regs);
    let mut pc = input.entry_pc;
    let mut frames: Vec<([u64; 5], usize)> = Vec::new();
    let mut ram = GuestRam::new(input.initial_ram.clone());
    let mut syscalls: Vec<SbpfSyscall> = Vec::new();
    let mut return_data: Vec<u8> = Vec::new();
    let mut calls = input.sys.calls.iter();
    let mut ram_ops: Vec<SparseRamOp> = Vec::new();
    let mut div_hints: Vec<[u64; 2]> = Vec::new();
    let mut pcs: Vec<u32> = Vec::new();
    let mut ro_loads: Option<(usize, usize)> = None;
    // Compute units consumed; the advice tape is indexed by instructions executed (`div_hints.len()`).
    let mut cu = 0u64;

    loop {
        if cu >= input.fuel_budget {
            return Err(SbpfZkError::ExecutionFault("out of compute fuel budget"));
        }
        if pc >= input.code_slots.len() {
            return Err(SbpfZkError::ExecutionFault("PC out of bounds"));
        }
        let raw = input.code_slots[pc];
        let opc = (raw & 0xFF) as u8;
        let dst = ((raw >> 8) & 0x0F) as usize;
        let src = ((raw >> 12) & 0x0F) as usize;
        let off = ((raw >> 16) & 0xFFFF) as u16 as i16;
        let imm32u = (raw >> 32) as u32;
        let imm64s = sext32(imm32u);
        let off64s = (off as i64) as u64;
        if dst > 10 || src > 10 {
            return Err(SbpfZkError::InvalidBytecode("register index > 10"));
        }

        let cls = opc & 0x07;
        let is_reg = ((opc >> 3) & 1) == 1;
        let hi4 = (opc >> 4) & 0x0F;
        let dst_val = regs[dst];
        let src_val = regs[src];
        let rhs = if is_reg { src_val } else { imm64s };
        cu += 1;
        div_hints.push([0, 0]);
        pcs.push(pc as u32);
        let step_hint = div_hints.last_mut().expect("just pushed");

        // 1. EXIT (0x95):
        if opc == 0x95 {
            if let Some((saved, ret_pc)) = frames.pop() {
                regs[6..11].copy_from_slice(&saved);
                pc = ret_pc;
                continue;
            } else {
                break;
            }
        }

        // 2. LDDW (0x18, disabled in V2):
        if opc == 0x18 {
            if ver == SbpfVersion::V2 || dst >= 10 || pc + 1 >= input.code_slots.len() {
                return Err(SbpfZkError::InvalidBytecode("invalid LDDW"));
            }
            let raw2 = input.code_slots[pc + 1];
            if (raw2 & 0xFF) != 0 {
                return Err(SbpfZkError::InvalidBytecode("invalid LDDW second slot"));
            }
            regs[dst] = (imm32u as u64) | (raw2 & 0xFFFF_FFFF_0000_0000);
            pc += 2;
            continue;
        }

        // 3. Internal CALL_IMM (0x85, src == 1) and CALLX (0x8d):
        if (opc == 0x85 && src == 1) || opc == 0x8d {
            let target_pc = if opc == 0x85 {
                (pc as u64).wrapping_add(1).wrapping_add(imm64s) as usize
            } else {
                let r_idx = match ver {
                    SbpfVersion::V0 | SbpfVersion::V1 => imm32u as usize,
                    SbpfVersion::V2 => src,
                    SbpfVersion::V3 => dst,
                };
                if r_idx >= 10 {
                    return Err(SbpfZkError::InvalidBytecode("invalid CALLX register"));
                }
                let slot = regs[r_idx]
                    .checked_sub(layout.text_vaddr)
                    .ok_or(SbpfZkError::ExecutionFault("CALLX target below the text"))?
                    >> 3;
                slot as usize
            };
            if target_pc >= input.code_slots.len() || frames.len() + 1 >= 64 {
                return Err(SbpfZkError::ExecutionFault("call target OOB or call depth >= 64"));
            }
            frames.push(([regs[6], regs[7], regs[8], regs[9], regs[10]], pc + 1));
            regs[10] = regs[10].wrapping_add(layout.call_frame_bump(ver));
            pc = target_pc;
            continue;
        }

        // 3b. Syscall (0x85 with source field 0, or any but 1 before V3):
        if opc == 0x85 && (src == 0 || ver != SbpfVersion::V3) {
            let number = imm32u;
            let args: [u64; 5] = regs[1..6].try_into().expect("five registers");
            if matches!(
                number,
                syscall_number::MEMCPY
                    | syscall_number::MEMMOVE
                    | syscall_number::MEMSET
                    | syscall_number::MEMCMP
            ) {
                *step_hint = [args[2] / 250, args[2] % 250];
            }
            let before = cu;
            let mut machine = Machine {
                layout,
                cfg: &input.sys,
                rodata: &input.rodata,
                budget: input.fuel_budget,
                args,
                cu: &mut cu,
                ram: &mut ram,
                return_data: &mut return_data,
                accesses: Vec::new(),
                curve: &mut |h| Some(syscalls::on_curve(h)),
            };
            let r0 = if matches!(number, cpi::INVOKE_SIGNED_C | cpi::INVOKE_SIGNED_RUST) {
                match (calls.next(), input.sys.hosted) {
                    (Some(r), _) => machine.recorded(number, r)?,
                    (None, true) => {
                        let read = |va, n| cpi::guest_slice(layout, &input.rodata, &machine.ram.words, va, n);
                        let (reads, writes) = host::answer(&args, &read).ok_or(SbpfZkError::ExecutionFault("an invocation that the host does not answer"))?;
                        machine.recorded(number, &cpi::SbpfCallRecord { number, args, spent: before, units: 0, reads, writes, r0: 0 })?
                    }
                    (None, false) => {
                        let site = cpi::CallSite { number, args, spent: before, ram: machine.ram.words.clone() };
                        return Err(SbpfZkError::NeedsRecord(Box::new(site)));
                    }
                }
            } else {
                machine.run(number)?
            };
            let accesses = machine.accesses;
            regs[0] = r0;
            syscalls.push(SbpfSyscall {
                insn: div_hints.len() - 1,
                ram_ops_before: ram_ops.len(),
                number,
                args,
                charge: cu - before,
                r0,
                accesses,
            });
            pc += 1;
            continue;
        }

        // 4. Memory Load / Store (classic V0/V1/V3 and moved V2):
        let mem_decode: Option<(bool, bool, usize)> = if !ver.move_mem_classes() {
            match opc {
                0x71 => Some((false, false, 1)),
                0x69 => Some((false, false, 2)),
                0x61 => Some((false, false, 4)),
                0x79 => Some((false, false, 8)),
                0x73 => Some((true, true, 1)),
                0x6b => Some((true, true, 2)),
                0x63 => Some((true, true, 4)),
                0x7b => Some((true, true, 8)),
                0x72 => Some((true, false, 1)),
                0x6a => Some((true, false, 2)),
                0x62 => Some((true, false, 4)),
                0x7a => Some((true, false, 8)),
                _ => None,
            }
        } else {
            match opc {
                0x2c => Some((false, false, 1)),
                0x3c => Some((false, false, 2)),
                0x8c => Some((false, false, 4)),
                0x9c => Some((false, false, 8)),
                0x2f => Some((true, true, 1)),
                0x3f => Some((true, true, 2)),
                0x8f => Some((true, true, 4)),
                0x9f => Some((true, true, 8)),
                0x27 => Some((true, false, 1)),
                0x37 => Some((true, false, 2)),
                0x87 => Some((true, false, 4)),
                0x97 => Some((true, false, 8)),
                _ => None,
            }
        };
        if let Some((is_store, is_stx, width_bytes)) = mem_decode {
            if !is_store && dst >= 10 {
                return Err(SbpfZkError::InvalidBytecode("LDX to r10"));
            }
            let base = if !is_store { src_val } else { dst_val };
            let vaddr = base.wrapping_add(off64s);
            let store_val = if is_stx { src_val } else { imm64s };
            let width_mask = if width_bytes == 8 { u64::MAX } else { (1u64 << (8 * width_bytes)) - 1 };

            if matches!(vaddr >> 32, 2..=4) {
                if !layout.in_ram(vaddr, width_bytes as u64) {
                    return Err(SbpfZkError::ExecutionFault("access outside the stack, heap and input"));
                }
                let aligned = vaddr & !7;
                let byte_off = (vaddr & 7) as usize;
                let sh = 8 * byte_off;
                let crosses = byte_off + width_bytes > 8;
                let masked_store = store_val & width_mask;

                let cur0 = ram.read_word(aligned);
                if is_store {
                    let lo_mask = width_mask << sh;
                    let new0 = (cur0 & !lo_mask) | ((masked_store << sh) & lo_mask);
                    ram.write_word(aligned, new0);
                    ram_ops.push(SparseRamOp::Write { addr: aligned, val: new0 });
                } else {
                    ram_ops.push(SparseRamOp::Read { addr: aligned, val: cur0 });
                }

                let mut cur1 = 0u64;
                if crosses {
                    let aligned1 = aligned.wrapping_add(8);
                    let hi_sh = 64 - sh;
                    cur1 = ram.read_word(aligned1);
                    if is_store {
                        let hi_mask = width_mask >> hi_sh;
                        let new1 = (cur1 & !hi_mask) | ((masked_store >> hi_sh) & hi_mask);
                        ram.write_word(aligned1, new1);
                        ram_ops.push(SparseRamOp::Write { addr: aligned1, val: new1 });
                    } else {
                        ram_ops.push(SparseRamOp::Read { addr: aligned1, val: cur1 });
                    }
                }

                if !is_store {
                    let lo_read = cur0 >> sh;
                    let hi_read = if crosses { cur1 << (64 - sh) } else { 0 };
                    regs[dst] = (lo_read | hi_read) & width_mask;
                }
            } else {
                if is_store {
                    return Err(SbpfZkError::ExecutionFault("store to read-only memory"));
                }
                let ro_off = layout
                    .ro_offset(vaddr, width_bytes as u64, input.rodata.len())
                    .ok_or(SbpfZkError::ExecutionFault("load outside mapped memory"))?;
                let mut buf = [0u8; 8];
                buf[..width_bytes].copy_from_slice(&input.rodata[ro_off..ro_off + width_bytes]);
                regs[dst] = u64::from_le_bytes(buf);
                let end = ro_off + width_bytes;
                ro_loads = Some(ro_loads.map_or((ro_off, end), |(a, b)| (a.min(ro_off), b.max(end))));
            }
            pc += 1;
            continue;
        }

        // 5. Branches (JA 0x05, JCC64 cls == 5, V3 JCC32 cls == 6):
        if opc == 0x05 || (cls == 0x05 && hi4 != 0 && hi4 != 8 && hi4 != 9 && hi4 <= 0xd)
            || (ver == SbpfVersion::V3 && cls == 0x06 && hi4 != 0 && hi4 != 8 && hi4 != 9 && hi4 <= 0xd)
        {
            let taken = if opc == 0x05 {
                true
            } else if cls == 0x05 {
                eval_jcc64(hi4, dst_val, rhs)?
            } else {
                eval_jcc32(hi4, dst_val, rhs)?
            };
            pc = if taken {
                (pc as u64).wrapping_add(1).wrapping_add(off64s) as usize
            } else {
                pc + 1
            };
            continue;
        }

        // Remaining instructions write `regs[dst]`: check `r10` protection!
        let allow_r10 = (ver == SbpfVersion::V1 || ver == SbpfVersion::V2)
            && opc == 0x07
            && (imm32u & 63) == 0;
        if dst == 10 && !allow_r10 {
            return Err(SbpfZkError::InvalidBytecode("illegal write to r10"));
        }

        // 6. Endianness (LE 0xd4, BE 0xdc):
        if opc == 0xd4 || opc == 0xdc {
            if opc == 0xd4 && ver == SbpfVersion::V2 {
                return Err(SbpfZkError::InvalidBytecode("LE disabled in V2"));
            }
            regs[dst] = match (opc == 0xdc, imm32u) {
                (false, 16) => dst_val & 0xFFFF,
                (false, 32) => dst_val & 0xFFFF_FFFF,
                (false, 64) => dst_val,
                (true, 16) => (dst_val as u16).swap_bytes() as u64,
                (true, 32) => (dst_val as u32).swap_bytes() as u64,
                (true, 64) => dst_val.swap_bytes(),
                _ => return Err(SbpfZkError::InvalidBytecode("invalid endian immediate")),
            };
            pc += 1;
            continue;
        }

        // 7. V2 PQR class (cls == 0x06 in V2):
        if ver == SbpfVersion::V2 && cls == 0x06 {
            let res = match hi4 {
                0x3 => {
                    let d = if !is_reg { imm32u as u64 } else { rhs };
                    ((dst_val as u128 * d as u128) >> 64) as u64
                }
                0xb => (((dst_val as i64 as i128) * (rhs as i64 as i128)) >> 64) as u64,
                0x9 => dst_val.wrapping_mul(rhs),
                0x8 => (dst_val as u32).wrapping_mul(rhs as u32) as u64,
                0x5 | 0x7 => {
                    let d = if !is_reg { imm32u as u64 } else { rhs };
                    if d == 0 {
                        return Err(SbpfZkError::ExecutionFault("DIV64/MOD64 by zero"));
                    }
                    *step_hint = [dst_val / d, dst_val % d];
                    if hi4 == 0x5 { step_hint[0] } else { step_hint[1] }
                }
                0x4 | 0x6 => {
                    let (a32, b32) = (dst_val as u32 as u64, rhs as u32 as u64);
                    if b32 == 0 {
                        return Err(SbpfZkError::ExecutionFault("DIV32/MOD32 by zero"));
                    }
                    *step_hint = [a32 / b32, a32 % b32];
                    if hi4 == 0x4 { step_hint[0] } else { step_hint[1] }
                }
                0xd | 0xf => {
                    if rhs == 0 || (dst_val == 0x8000_0000_0000_0000 && rhs == u64::MAX) {
                        return Err(SbpfZkError::ExecutionFault("SDIV64/SMOD64 fault"));
                    }
                    let abs_a = (dst_val as i64).unsigned_abs();
                    let abs_b = (rhs as i64).unsigned_abs();
                    *step_hint = [abs_a / abs_b, abs_a % abs_b];
                    if hi4 == 0xd {
                        ((dst_val as i64).wrapping_div(rhs as i64)) as u64
                    } else {
                        ((dst_val as i64).wrapping_rem(rhs as i64)) as u64
                    }
                }
                0xc | 0xe => {
                    let (a32, b32) = (dst_val as u32, rhs as u32);
                    if b32 == 0 || (a32 == 0x8000_0000 && b32 == u32::MAX) {
                        return Err(SbpfZkError::ExecutionFault("SDIV32/SMOD32 fault"));
                    }
                    let abs_a = (a32 as i32).unsigned_abs() as u64;
                    let abs_b = (b32 as i32).unsigned_abs() as u64;
                    *step_hint = [abs_a / abs_b, abs_a % abs_b];
                    if hi4 == 0xc {
                        ((a32 as i32).wrapping_div(b32 as i32) as u32) as u64
                    } else {
                        ((a32 as i32).wrapping_rem(b32 as i32) as u32) as u64
                    }
                }
                _ => return Err(SbpfZkError::InvalidBytecode("invalid V2 PQR opcode")),
            };
            regs[dst] = res;
            pc += 1;
            continue;
        }

        // 8. ALU64 (cls == 0x07) & ALU32 (cls == 0x04):
        if opc == 0xf7 && ver == SbpfVersion::V2 {
            regs[dst] = dst_val | ((imm32u as u64) << 32);
            pc += 1;
            continue;
        }
        if cls == 0x07 {
            let res = match hi4 {
                0x0 => dst_val.wrapping_add(rhs),
                0x1 => {
                    if !is_reg && ver.swap_sub_imm() {
                        rhs.wrapping_sub(dst_val)
                    } else {
                        dst_val.wrapping_sub(rhs)
                    }
                }
                0x2 if !ver.enable_pqr() => dst_val.wrapping_mul(rhs),
                0x3 | 0x9 if !ver.enable_pqr() => {
                    if rhs == 0 {
                        return Err(SbpfZkError::ExecutionFault("DIV64/MOD64 by zero"));
                    }
                    *step_hint = [dst_val / rhs, dst_val % rhs];
                    if hi4 == 0x3 { step_hint[0] } else { step_hint[1] }
                }
                0x4 => dst_val | rhs,
                0x5 => dst_val & rhs,
                0x6 => dst_val.wrapping_shl((rhs & 63) as u32),
                0x7 => dst_val.wrapping_shr((rhs & 63) as u32),
                0x8 if !is_reg && ver != SbpfVersion::V2 => 0u64.wrapping_sub(dst_val),
                0xa => dst_val ^ rhs,
                0xb => rhs,
                0xc => ((dst_val as i64).wrapping_shr((rhs & 63) as u32)) as u64,
                _ => return Err(SbpfZkError::InvalidBytecode("invalid ALU64 opcode")),
            };
            regs[dst] = res;
            pc += 1;
            continue;
        }
        if cls == 0x04 {
            let (a32, b32) = (dst_val as u32, rhs as u32);
            let ext = |r: u32| -> u64 {
                if ver.explicit_sign_ext() { r as u64 } else { sext32(r) }
            };
            let res = match hi4 {
                0x0 => ext(a32.wrapping_add(b32)),
                0x1 => {
                    let r = if !is_reg && ver.swap_sub_imm() {
                        b32.wrapping_sub(a32)
                    } else {
                        a32.wrapping_sub(b32)
                    };
                    ext(r)
                }
                0x2 if !ver.enable_pqr() => ext(a32.wrapping_mul(b32)),
                0x3 | 0x9 if !ver.enable_pqr() => {
                    if b32 == 0 {
                        return Err(SbpfZkError::ExecutionFault("DIV32/MOD32 by zero"));
                    }
                    *step_hint = [(a32 / b32) as u64, (a32 % b32) as u64];
                    if hi4 == 0x3 { step_hint[0] } else { step_hint[1] }
                }
                0x4 => (a32 | b32) as u64,
                0x5 => (a32 & b32) as u64,
                0x6 => a32.wrapping_shl(b32 & 31) as u64,
                0x7 => a32.wrapping_shr(b32 & 31) as u64,
                0x8 if !is_reg && ver != SbpfVersion::V2 => (0u32.wrapping_sub(a32)) as u64,
                0xa => (a32 ^ b32) as u64,
                0xb => {
                    if is_reg && ver.explicit_sign_ext() {
                        sext32(b32)
                    } else {
                        b32 as u64
                    }
                }
                0xc => ((a32 as i32).wrapping_shr(b32 & 31) as u32) as u64,
                _ => return Err(SbpfZkError::InvalidBytecode("invalid ALU32 opcode")),
            };
            regs[dst] = res;
            pc += 1;
            continue;
        }

        return Err(SbpfZkError::InvalidBytecode("unrecognized sBPF opcode"));
    }

    if calls.next().is_some() {
        return Err(SbpfZkError::ExecutionFault("a call record the run does not use"));
    }
    let GuestRam { words: post_ram, touched } = ram;
    let mut slots = Vec::with_capacity(touched.len());
    for (&addr, &pre_val) in &touched {
        let post_val = post_ram.get(&addr).copied().unwrap_or(0);
        slots.push(SparseBoundarySlot { addr, pre_val, post_val });
    }
    let (pre_dict_digest, post_dict_digest) = if slots.is_empty() {
        ([0; 4], [0; 4])
    } else {
        sparse_dict_digests(&slots)
    };

    Ok(SbpfExecutionTrace {
        shard_index: input.shard_index,
        version: input.version,
        prog_digest: [0; 4],
        init_regs_digest: compute_sbpf_init_regs_digest(&input.initial_regs, layout, input.sys.stack_height),
        final_regs: regs,
        exit_code: regs[0],
        cu_used: cu,
        div_hints,
        pcs,
        ro_loads,
        ram_ops,
        syscalls,
        return_data,
        slots,
        post_ram,
        pre_dict_digest,
        post_dict_digest,
    })
}

// =================================================================================================
// 2. Arena Builder, Public IO, Single-Shard & Multi-Shard Conflict-DAG Prover / Verifier
// =================================================================================================

#[inline]
fn words_to_ext(w: [u64; 5]) -> BinExt {
    BinExt([GF2_64(w[0]), GF2_64(w[1]), GF2_64(w[2]), GF2_64(w[3]), GF2_64(w[4])])
}

#[inline]
fn ext_to_words(e: BinExt) -> [u64; 5] {
    [e.0[0].0, e.0[1].0, e.0[2].0, e.0[3].0, e.0[4].0]
}

#[inline]
fn pad_even_cell(arena: &mut Vec<u64>) -> usize {
    while !arena.len().is_multiple_of(4) {
        arena.push(0);
    }
    arena.len() / 2
}

/// The RAM table (Lean `touchW`, `dictSrc`): record `i` is `[addr, after, prev, next]`. The first
/// records are the touched words, `after` their value before the run and `prev` their last access;
/// the others are the accesses in order, `prev` the previous record of the same address. `next` is
/// the index of the following access of that address, `0` when there is none. A last input word that
/// the input's length cuts has the address of its records tagged with bit 0.
pub fn build_shard_rmw_records(
    slots: &[SparseBoundarySlot],
    ram_ops: &[SparseRamOp],
    layout: &SbpfLayout,
) -> Result<Vec<[u64; 4]>, SbpfZkError> {
    let cut_word = SBPF_MM_INPUT_START + (layout.input_len & !7);
    let tag = |addr: u64| addr | u64::from(addr == cut_word && layout.input_len & 7 != 0);
    let mut last = BTreeMap::new();
    let mut recs: Vec<[u64; 4]> = Vec::with_capacity(slots.len() + ram_ops.len());
    for (i, s) in slots.iter().enumerate() {
        last.insert(s.addr, i);
        recs.push([tag(s.addr), s.pre_val, i as u64, 0]);
    }
    for op in ram_ops {
        let (addr, after, read) = match *op {
            SparseRamOp::Read { addr, val } => (addr, val, true),
            SparseRamOp::Write { addr, val } => (addr, val, false),
        };
        let me = recs.len();
        let prev = last
            .insert(addr, me)
            .ok_or(SbpfZkError::ExecutionFault("ram_op address missing from sparse dictionary"))?;
        if read && recs[prev][1] != after {
            return Err(SbpfZkError::ExecutionFault("stale RAM read in build_shard_rmw_records"));
        }
        recs[prev][3] = me as u64;
        recs.push([tag(addr), after, prev as u64, 0]);
    }
    for (i, s) in slots.iter().enumerate() {
        recs[i][2] = last[&s.addr] as u64;
        if recs[last[&s.addr]][1] != s.post_val {
            return Err(SbpfZkError::ExecutionFault("post_val mismatch"));
        }
    }
    Ok(recs)
}

/// The run's invocations, and its questions about sysvars and for addresses, as call records: the tape its statement names.
pub fn recorded_calls(trace: &SbpfExecutionTrace) -> Vec<cpi::SbpfCallRecord> {
    let mut charged = 0;
    let mut tape = Vec::new();
    for s in &trace.syscalls {
        if cpi::is_recorded(s.number) {
            let side = |w: bool| s.accesses.iter().filter(|a| a.write == w).map(|a| (a.vaddr, a.bytes.clone())).collect();
            tape.push(cpi::SbpfCallRecord {
                number: s.number,
                args: s.args,
                spent: s.insn as u64 + 1 + charged,
                units: s.charge,
                reads: side(false),
                writes: side(true),
                r0: s.r0,
            });
        }
        charged += s.charge;
    }
    tape
}

/// The word accesses of the whole run in order, each syscall's among the loads' and stores'.
fn all_ram_ops(input: &SbpfShardInput, trace: &SbpfExecutionTrace) -> Result<Vec<SparseRamOp>, SbpfZkError> {
    let mut words: BTreeMap<u64, u64> = trace.slots.iter().map(|s| (s.addr, s.pre_val)).collect();
    let mut out = Vec::new();
    let mut plain = trace.ram_ops.iter().copied();
    let mut taken = 0;
    let push = |ops: &mut dyn Iterator<Item = SparseRamOp>, words: &mut BTreeMap<u64, u64>, out: &mut Vec<SparseRamOp>| {
        for op in ops {
            if let SparseRamOp::Write { addr, val } = op {
                words.insert(addr, val);
            }
            out.push(op);
        }
    };
    for s in &trace.syscalls {
        push(&mut plain.by_ref().take(s.ram_ops_before - taken), &mut words, &mut out);
        taken = s.ram_ops_before;
        let ops = syscall_ram_ops(s, input.layout.ro_vaddr, |a| words.get(&a).copied().unwrap_or(0))
            .ok_or(SbpfZkError::InvalidBytecode("the execution book has no region for a syscall"))?;
        push(&mut ops.into_iter(), &mut words, &mut out);
    }
    push(&mut plain, &mut words, &mut out);
    Ok(out)
}

/// The control words of the book's public opcode table (Lean `opTable`) at `version`.
fn opcode_controls(version: SbpfVersion) -> Result<Vec<u64>, SbpfZkError> {
    let prog = pinned_sbpf_zk_exec_program()?;
    prog.regions()
        .iter()
        .flat_map(|r| &r.effects)
        .find_map(|e| match e {
            SemEffect::TableRead(p) => Some(p.rows().map(|r| r[version as usize]).collect()),
            _ => None,
        })
        .ok_or(SbpfZkError::InvalidBytecode("the book has no opcode table"))
}

/// The decoded cell `(d, imm)` of slot `i` of `n` (Lean `slotD`) under the opcode control words `ctl`: `raw` and `raw2` are
/// its word and the next slot's, `dec` the cell of slot `0`. The flag says that the high half of `d` is an offset and no
/// successor.
fn decode_slot(ctl: &[u64], raw: u64, raw2: u64, i: u64, n: u64, dec: u64) -> (bool, [u64; 2]) {
    // A call opcode with another source field is a syscall (Lean `routeW`): region 15, zero-extended
    // immediate, fall-through successor.
    let c = match (ctl[(raw & 0xFF) as usize], raw >> 12 & 15) {
        (c, src) if c >> 42 & 1 == 1 && src != 1 && (src == 0 || c >> 45 & 1 == 1) => 15 << 1 | 1 << 32 | 1 << 38,
        (c, _) => c,
    };
    let f = |k: u32| c >> k & 1 == 1;
    let (dst, src, zx) = (raw >> 8 & 15, raw >> 12 & 15, raw >> 32);
    let sx = sext32(zx as u32);
    let hi = raw & 0xFFFF_FFFF_0000_0000;
    let i1 = i + 1;
    let a_reg = if f(6) { src } else if f(43) { zx & 15 } else { dst };
    let a = if f(7) { 11 } else { a_reg };
    let b = if f(9) { 11 } else if f(8) { src } else { dst };
    let imm = match () {
        _ if f(35) => 0,
        _ if f(34) => zx | raw2 & 0xFFFF_FFFF_0000_0000,
        _ if f(33) => hi,
        _ if f(32) => zx,
        _ => sx,
    };
    let fall = i1 + u64::from(f(34));
    let off = (raw >> 16) as u16 as i16 as i64 as u64;
    let to = i1.wrapping_add(if f(40) { sx } else { off });
    let jumps = f(39) || f(40);
    let high = if f(41) { off } else { dec.wrapping_add(if jumps { to } else { fall }) };
    let bad = dst > 10
        || src > 10
        || f(36) && dst == 10 && !(f(37) && zx & 63 == 0)
        || f(38) && fall >= n
        || jumps && to >= n
        || f(34) && raw2 & 0xFF != 0
        || f(42) && src != 1
        || f(44) && a_reg >= 10
        || f(43) && zx >= 16;
    (f(41), [if bad { 62 } else { c & 0xFFFF_C03F | a << 6 | b << 10 | high << 32 }, imm])
}

/// The decoded table (Lean `decodeProg`, which checks every cell of it): `(d, imm)` per slot, `dec`
/// the cell the table starts at and `after` the word that follows the code.
fn decode_slots(version: SbpfVersion, slots: &[u64], after: u64, dec: u64) -> Result<Vec<[u64; 2]>, SbpfZkError> {
    let ctl = opcode_controls(version)?;
    let next = slots.iter().skip(1).copied().chain([after]);
    Ok(slots.iter().zip(next).enumerate().map(|(i, (&raw, raw2))| decode_slot(&ctl, raw, raw2, i as u64, slots.len() as u64, dec).1).collect())
}

/// Public input/output statement of an `sBPF v0..v3` execution shard. `prog_digest` covers the
/// code, the read-only data, their addresses and `gaps`; `init_regs_digest` covers `r1..r10` and the
/// stack, heap and input lengths.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfPublicIo {
    pub shard_index: usize,
    pub version: SbpfVersion,
    pub prog_digest: [u64; 4],
    pub init_regs_digest: [u64; 4],
    pub pre_state_commitment: [u64; 4],
    pub post_state_commitment: [u64; 4],
    pub exit_code: u64,
    pub cu_used: u64,
    pub export_bus_port: ZoleanBusPort,
    /// The digest of the run's call records ([`cpi::calls_digest`]).
    pub calls_digest: [u64; 4],
}

/// Zero-knowledge proof of one `sBPF v0..v3` execution shard (`sbpf_zk_exec.sembook`).
#[derive(Clone, Debug)]
pub struct SbpfShardProof {
    pub profile: BinZkProfile,
    pub public_io: SbpfPublicIo,
    pub statement: SemVmStatement,
    pub zk_proof: SemVmZkProof,
}

impl SbpfShardProof {
    /// Exact serialized proof size in bytes (`SemVmZkProof` wire bytes).
    pub fn proof_byte_len(&self) -> usize {
        self.zk_proof.to_bytes().len()
    }
}

pub struct BuiltSbpfArena {
    pub arena: Vec<u64>,
    pub public_io: SbpfPublicIo,
    pub export_salt: [u64; 4],
    pub expected_settled_root: [u64; 4],
}

pub(crate) fn build_sbpf_shard_arena(
    input: &SbpfShardInput,
    trace: &SbpfExecutionTrace,
    records: &[[u64; 4]],
    export_salt: [u64; 4],
) -> Result<BuiltSbpfArena, SbpfZkError> {
    let mut fs_st = [0u64; 25];
    let mut acc_s = BinExt::ONE;
    if !trace.slots.is_empty() {
        fs_st[0] = input.shard_index as u64;
        fs_st[1] = trace.slots.len() as u64;
        fs_st[2..6].copy_from_slice(&trace.prog_digest);
        fs_st[6..10].copy_from_slice(&trace.init_regs_digest);
        fs_st[10..14].copy_from_slice(&trace.pre_dict_digest);
        fs_st[14..18].copy_from_slice(&trace.post_dict_digest);
        fs_st[18] = 0x1F;
        fs_st[19] = 0x8000_0000_0000_0000;
        keccak_p(&mut fs_st, 12);
        let alpha = words_to_ext(fs_st[0..5].try_into().unwrap());
        let gamma = words_to_ext(fs_st[5..10].try_into().unwrap());
        let mut pre_p = BinExt::ONE;
        let mut post_p = BinExt::ONE;
        for s in &trace.slots {
            pre_p *= ram_ufd_factor(alpha, gamma, s.addr, s.pre_val);
            post_p *= ram_ufd_factor(alpha, gamma, s.addr, s.post_val);
        }
        if pre_p == BinExt::ZERO {
            return Err(SbpfZkError::DagPcd(DagPcdError::BoundaryZeroDenominator {
                shard_index: input.shard_index,
            }));
        }
        acc_s = post_p * pre_p.inverse();
    }

    let summary = giga_summary_256(
        input.shard_index as u64,
        (input.shard_index + 1) as u64,
        trace.pre_dict_digest,
        trace.post_dict_digest,
    );
    let export_bus_port = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: SCHEMA_GIGA_RAM_BUS,
        payload_words: summary,
        salt: export_salt,
    }
    .to_public();

    let tape = recorded_calls(trace);
    let calls_digest = cpi::calls_digest(&tape);
    let expected_settled_root = compute_sbpf_settled_root(
        trace.prog_digest,
        trace.init_regs_digest,
        trace.pre_dict_digest,
        trace.post_dict_digest,
        input.version,
        trace.exit_code,
        trace.cu_used,
        &export_bus_port.commit,
        calls_digest,
    );

    // Header words `0..46` (cells `0..=22`).
    let mut arena = vec![0u64; 46];

    let code_base = pad_even_cell(&mut arena);
    for &slot in &input.code_slots {
        arena.push(slot);
    }
    if !input.code_slots.len().is_multiple_of(2) {
        arena.push(0);
    }

    // The read-only data's cells follow the code's: `R_7` hashes both in one chain.
    let ro_base = arena.len() / 2;
    arena.extend(rodata_words(&input.rodata));
    // The last slot's decoder and a load of the last bytes read the cell after theirs.
    arena.extend_from_slice(&[0; 4]);
    let after_code = arena[2 * code_base + input.code_slots.len()];

    let tape_base = pad_even_cell(&mut arena);
    for &[q, r] in &trace.div_hints {
        arena.extend_from_slice(&[q, r]);
    }

    let p_chal = pad_even_cell(&mut arena);
    arena.extend_from_slice(&fs_st[0..10]);
    arena.extend_from_slice(&[0, 0]);

    let p_acc = pad_even_cell(&mut arena);
    arena.extend_from_slice(&ext_to_words(acc_s));
    arena.extend_from_slice(&[0, 0, 0]);

    let rec_base = pad_even_cell(&mut arena);
    for &[addr, after, prev, next] in records {
        let next = if next == 0 { 0 } else { rec_base as u64 + 2 * next };
        arena.extend_from_slice(&[addr, after, prev, next]);
    }

    let tab = pad_even_cell(&mut arena);
    for c in opcode_controls(input.version)? {
        arena.extend_from_slice(&[c, 0]);
    }

    let dec = pad_even_cell(&mut arena);
    for cell in decode_slots(input.version, &input.code_slots, after_code, dec as u64)? {
        arena.extend_from_slice(&cell);
    }

    // The run's call records (Lean `callTapeCell`).
    let calls = pad_even_cell(&mut arena);
    let cells = cpi::tape_cells(&tape);
    arena.extend(cells.iter().flatten());
    arena[42..46].copy_from_slice(&[input.sys.stack_height, 0, calls as u64, cells.len() as u64]);

    arena[0..8].copy_from_slice(&[
        input.shard_index as u64,
        input.version.as_u64(),
        input.entry_pc as u64,
        input.code_slots.len() as u64,
        code_base as u64,
        ro_base as u64,
        input.rodata.len() as u64,
        tape_base as u64,
    ]);
    arena[8..18].copy_from_slice(&input.initial_regs);
    arena[18..26].copy_from_slice(&[
        trace.slots.len() as u64,
        rec_base as u64,
        (records.len() - trace.slots.len()) as u64,
        dec as u64,
        p_chal as u64,
        p_acc as u64,
        input.fuel_budget,
        tab as u64,
    ]);
    arena[26..30].copy_from_slice(&export_salt);
    arena[30..36].copy_from_slice(&digest48_to_words(&export_bus_port.commit));
    arena[36..42].copy_from_slice(&[
        input.layout.text_vaddr,
        input.layout.ro_vaddr,
        input.layout.gaps as u64,
        input.layout.stack_len,
        input.layout.heap_len,
        input.layout.input_len,
    ]);
    arena.resize(arena.len() + 32, 0);

    let public_io = SbpfPublicIo {
        shard_index: input.shard_index,
        version: input.version,
        prog_digest: trace.prog_digest,
        init_regs_digest: trace.init_regs_digest,
        pre_state_commitment: trace.pre_dict_digest,
        post_state_commitment: trace.post_dict_digest,
        exit_code: trace.exit_code,
        cu_used: trace.cu_used,
        export_bus_port,
        calls_digest,
    };
    Ok(BuiltSbpfArena {
        arena,
        public_io,
        export_salt,
        expected_settled_root,
    })
}

fn derive_sbpf_seed(domain: &[u8], tag: u64, caller_entropy: [u8; 32]) -> Result<[u8; 32], SbpfZkError> {
    let mut full = Vec::with_capacity(domain.len() + 8);
    full.extend_from_slice(domain);
    full.extend_from_slice(&tag.to_le_bytes());
    fresh_zk_seed(&full, caller_entropy).map_err(|e| SbpfZkError::Entropy(e.to_string()))
}

fn derive_sbpf_salt4(domain: &[u8], tag: u64, caller_entropy: [u8; 32]) -> Result<[u64; 4], SbpfZkError> {
    let seed = derive_sbpf_seed(domain, tag, caller_entropy)?;
    let mut rng = XofRng::from_seed(seed);
    Ok(core::array::from_fn(|_| rng.next_u64()))
}

/// Execute `sbpf_zk_exec.sembook` natively on `input` without generating a ZK proof (fast witness &
/// constraint satisfaction check).
pub fn execute_sbpf_shard_semvm(
    input: &SbpfShardInput,
    export_salt: [u64; 4],
) -> Result<(SbpfExecutionTrace, BuiltSbpfArena, SemExecution), SbpfZkError> {
    let trace = trace_sbpf_shard(input)?;
    let ram_ops = all_ram_ops(input, &trace)?;
    let records = build_shard_rmw_records(&trace.slots, &ram_ops, &input.layout)?;
    let built = build_sbpf_shard_arena(input, &trace, &records, export_salt)?;
    let prog = pinned_sbpf_zk_exec_program()?;
    let sem_fuel = (trace.div_hints.len() as u64 * 2
        + trace.slots.len() as u64
        + 256
        + trace.syscalls.iter().flat_map(|s| &s.accesses).map(|a| a.bytes.len() as u64 / 4 + 8).sum::<u64>()
        + trace.syscalls.len() as u64 * 32
        + input.code_slots.len() as u64 * 2
        + input.rodata.len() as u64 / 8
        + 1024)
        .max(1 << 16);
    let exec = prog.execute(0, 0, 0, sem_fuel, [0; 4], built.arena.clone())?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(SbpfZkError::CircuitTrapped(exec.statement.outcome));
    }
    if exec.statement.settled_root != built.expected_settled_root {
        return Err(SbpfZkError::PublicIoMismatch("settled_root diverged from Lean specification"));
    }
    Ok((trace, built, exec))
}

/// Prove one stateful `sBPF v0..v3` execution shard in post-quantum zero-knowledge (`ZKU1` `UniformPlan`).
pub fn prove_sbpf_shard_zk(
    input: &SbpfShardInput,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<(SbpfShardProof, SbpfExecutionTrace, GigacircuitNodeWitness), SbpfZkError> {
    let export_salt = derive_sbpf_salt4(
        b"panzk-zkvm/sbpf-zk-exec/shard-bus-salt/v1",
        input.shard_index as u64,
        caller_entropy,
    )?;
    let (trace, built, exec) = execute_sbpf_shard_semvm(input, export_salt)?;
    let prog = pinned_sbpf_zk_exec_program()?;
    let prove_seed = derive_sbpf_seed(
        b"panzk-zkvm/sbpf-zk-exec/shard-semvm/v1",
        input.shard_index as u64,
        caller_entropy,
    )?;
    let opts = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), prove_seed);
    let zk_proof = prog.prove(&exec, &opts)?;
    let node_wit = GigacircuitNodeWitness {
        start_idx: input.shard_index,
        end_idx: input.shard_index + 1,
        slots: trace.slots.clone(),
        pre_dict_digest: trace.pre_dict_digest,
        post_dict_digest: trace.post_dict_digest,
        export_bus_port: built.public_io.export_bus_port.clone(),
        export_salt: built.export_salt,
    };
    Ok((
        SbpfShardProof {
            profile,
            public_io: built.public_io,
            statement: exec.statement,
            zk_proof,
        },
        trace,
        node_wit,
    ))
}

/// Prove one stateful `sBPF v0..v3` execution shard on a Vulkan GPU (`dsig_slab::gpu::GpuClient`),
/// returning `(proof, trace, node_wit, gpu_stats)`. Proofs are byte-identical to CPU given fixed seed.
#[cfg(feature = "vulkan")]
pub fn prove_sbpf_shard_zk_vulkan(
    input: &SbpfShardInput,
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
    gpu: dsig_slab::gpu::GpuClient,
) -> Result<(SbpfShardProof, SbpfExecutionTrace, GigacircuitNodeWitness, dsig_slab::gpu::GpuScopeStats), SbpfZkError> {
    let export_salt = derive_sbpf_salt4(
        b"panzk-zkvm/sbpf-zk-exec/shard-bus-salt/v1",
        input.shard_index as u64,
        caller_entropy,
    )?;
    let (trace, built, exec) = execute_sbpf_shard_semvm(input, export_salt)?;
    let prog = pinned_sbpf_zk_exec_program()?;
    let prove_seed = derive_sbpf_seed(
        b"panzk-zkvm/sbpf-zk-exec/shard-semvm/v1",
        input.shard_index as u64,
        caller_entropy,
    )?;
    let opts = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), prove_seed)
        .on_vulkan(gpu);
    let zk_proof = prog.prove(&exec, &opts)?;
    let stats = opts.vulkan_stats().unwrap_or_default();
    let node_wit = GigacircuitNodeWitness {
        start_idx: input.shard_index,
        end_idx: input.shard_index + 1,
        slots: trace.slots.clone(),
        pre_dict_digest: trace.pre_dict_digest,
        post_dict_digest: trace.post_dict_digest,
        export_bus_port: built.public_io.export_bus_port.clone(),
        export_salt: built.export_salt,
    };
    Ok((
        SbpfShardProof {
            profile,
            public_io: built.public_io,
            statement: exec.statement,
            zk_proof,
        },
        trace,
        node_wit,
        stats,
    ))
}

/// The least fuel limit a proof is refused at. The book counts compute units in half a word, and a
/// lane pays one unit of fuel, so below this the count cannot wrap: `hFuel` of
/// `PanZk.Zkvm.SbpfChipletSound.callBook_trace_sound`.
pub const SBPF_MAX_SEM_FUEL: u64 = 1 << 31;

/// Cryptographically verify an [`SbpfShardProof`] against `expected_io` and `expected_profile`.
pub fn verify_sbpf_shard_zk(
    expected_io: &SbpfPublicIo,
    proof: &SbpfShardProof,
    expected_profile: BinZkProfile,
) -> Result<(), SbpfZkError> {
    if proof.profile != expected_profile {
        return Err(SbpfZkError::PublicIoMismatch("security profile mismatch"));
    }
    if &proof.public_io != expected_io {
        return Err(SbpfZkError::PublicIoMismatch("public IO struct mismatch"));
    }
    if expected_io.export_bus_port.direction != BusPortDir::Export
        || expected_io.export_bus_port.schema != SCHEMA_GIGA_RAM_BUS
    {
        return Err(SbpfZkError::BusLinkMismatch("invalid GIGARAM1 export_bus_port header"));
    }
    let want_settled = compute_sbpf_settled_root(
        expected_io.prog_digest,
        expected_io.init_regs_digest,
        expected_io.pre_state_commitment,
        expected_io.post_state_commitment,
        expected_io.version,
        expected_io.exit_code,
        expected_io.cu_used,
        &expected_io.export_bus_port.commit,
        expected_io.calls_digest,
    );
    let st = &proof.statement;
    if st.outcome != SemOutcome::Ok
        || st.entry_region != 0
        || st.arg0 != 0
        || st.arg1 != 0
        || !st.args.is_empty()
        || !st.outs.is_empty()
        || st.settled_root != want_settled
    {
        return Err(SbpfZkError::PublicIoMismatch("SemVmStatement pins or settled_root mismatch"));
    }
    if st.fuel_limit >= SBPF_MAX_SEM_FUEL {
        return Err(SbpfZkError::PublicIoMismatch("fuel limit at or above 2^31 lanes"));
    }
    let prog = pinned_sbpf_zk_exec_program()?;
    prog.verify(st, &proof.zk_proof, &SemHidingPolicy::new(expected_profile, Destination::Offchain))?;
    Ok(())
}

// =================================================================================================
// 3. Sharded $P$-Tx Conflict-DAG Wave Prover & Verifier (`GigacircuitSparseRam` Boundary Merge)
// =================================================================================================

/// Internal binary-tree merge proof at any `BinZkProfile` (`gigacircuit_sparse_ram_merge.sembook`).
#[derive(Clone, Debug)]
pub struct SbpfWaveMergeNode {
    pub profile: BinZkProfile,
    pub start_idx: usize,
    pub end_idx: usize,
    pub left_bus_port: ZoleanBusPort,
    pub right_bus_port: ZoleanBusPort,
    pub export_bus_port: ZoleanBusPort,
    pub pre_dict_digest: [u64; 4],
    pub post_dict_digest: [u64; 4],
    pub sem_statement: SemVmStatement,
    pub sem_zk_proof: SemVmZkProof,
}

/// Complete $P$-shard `sBPF v0..v3` conflict-DAG wave proof (`0` global `(addr, timestamp)` sort).
#[derive(Clone, Debug)]
pub struct SbpfWaveProof {
    pub profile: BinZkProfile,
    pub shards: Vec<SbpfShardProof>,
    pub merge_levels: Vec<Vec<SbpfWaveMergeNode>>,
    pub wave_slots: Vec<SparseBoundarySlot>,
    pub wave_pre_state_commitment: [u64; 4],
    pub wave_post_state_commitment: [u64; 4],
    pub root_bus_port: ZoleanBusPort,
    pub root_export_salt: [u64; 4],
}

impl SbpfWaveProof {
    /// Total cryptographic proof wire bytes across all $P$ leaf shards and $P - 1$ merge nodes.
    pub fn total_proof_bytes(&self) -> usize {
        let leaf_bytes: usize = self.shards.iter().map(SbpfShardProof::proof_byte_len).sum();
        let merge_bytes: usize = self
            .merge_levels
            .iter()
            .flatten()
            .map(|m| m.sem_zk_proof.to_bytes().len())
            .sum();
        leaf_bytes + merge_bytes
    }

    /// Total `sBPF` instructions (`cu_used`) proved across the wave.
    pub fn total_cu_used(&self) -> u64 {
        self.shards.iter().map(|s| s.public_io.cu_used).sum()
    }
}

fn wave_merge_settled_root(
    l_start: u64,
    r_end: u64,
    l_bus: &BinDigest,
    r_bus: &BinDigest,
    out_bus: &BinDigest,
) -> [u64; 4] {
    let lb = digest48_to_words(l_bus);
    let rb = digest48_to_words(r_bus);
    let ob = digest48_to_words(out_bus);
    let b_l = ts12([l_start, r_end, lb[0], lb[1], lb[2], lb[3], lb[4], lb[5]]);
    let b_r = ts12([b_l[0], b_l[1], b_l[2], b_l[3], rb[0], rb[1], rb[2], rb[3]]);
    let b_mid = ts12([b_r[0], b_r[1], b_r[2], b_r[3], rb[4], rb[5], ob[0], ob[1]]);
    ts12([b_mid[0], b_mid[1], b_mid[2], b_mid[3], ob[2], ob[3], ob[4], ob[5]])
}

/// Prove one $O(|D_L| + |D_R|)$ sparse-RAM boundary merge node in `gigacircuit_sparse_ram_merge.sembook`
/// at any `BinZkProfile` (`Everyday80`, `Standard128`, or `Qrom148`).
pub fn prove_sbpf_merge_node_zk(
    left: &GigacircuitNodeWitness,
    right: &GigacircuitNodeWitness,
    profile: BinZkProfile,
    node_tag: u64,
    caller_entropy: [u8; 32],
    #[cfg(feature = "vulkan")] gpu: Option<dsig_slab::gpu::GpuClient>,
) -> Result<(SbpfWaveMergeNode, GigacircuitNodeWitness), SbpfZkError> {
    if left.start_idx >= left.end_idx || left.end_idx != right.start_idx || right.start_idx >= right.end_idx {
        return Err(SbpfZkError::DagPcd(DagPcdError::StatementMismatch(
            "non-contiguous left/right shard intervals in wave merge",
        )));
    }
    let (merged_slots, merge_rows) = merge_sparse_boundaries(&left.slots, &right.slots)?;
    if merge_rows.is_empty() {
        return Err(SbpfZkError::DagPcd(DagPcdError::EmptyBatch));
    }
    let (out_pre_d, out_post_d) = sparse_dict_digests(&merged_slots);
    let lb_w = digest48_to_words(&left.export_bus_port.commit);
    let rb_w = digest48_to_words(&right.export_bus_port.commit);

    let mut fs_st = [0u64; 25];
    fs_st[0..6].copy_from_slice(&lb_w);
    fs_st[6..12].copy_from_slice(&rb_w);
    fs_st[12..16].copy_from_slice(&left.pre_dict_digest);
    fs_st[16..20].copy_from_slice(&right.post_dict_digest);
    fs_st[20] = 0x1F;
    fs_st[21] = 0x8000_0000_0000_0000;
    keccak_p(&mut fs_st, 12);
    let alpha = words_to_ext(fs_st[0..5].try_into().unwrap());
    let gamma = words_to_ext(fs_st[5..10].try_into().unwrap());

    let eval_acc = |slots: &[SparseBoundarySlot]| -> Result<BinExt, SbpfZkError> {
        let mut pre = BinExt::ONE;
        let mut post = BinExt::ONE;
        for s in slots {
            pre *= ram_ufd_factor(alpha, gamma, s.addr, s.pre_val);
            post *= ram_ufd_factor(alpha, gamma, s.addr, s.post_val);
        }
        if pre == BinExt::ZERO {
            return Err(SbpfZkError::DagPcd(DagPcdError::BoundaryZeroDenominator {
                shard_index: left.start_idx,
            }));
        }
        Ok(post * pre.inverse())
    };
    let acc_l = eval_acc(&left.slots)?;
    let acc_r = eval_acc(&right.slots)?;
    let acc_n = eval_acc(&merged_slots)?;
    debug_assert_eq!(acc_l * acc_r, acc_n);

    let out_salt = derive_sbpf_salt4(b"panzk-zkvm/sbpf-wave/merge-salt/v1", node_tag, caller_entropy)?;
    let out_summary = giga_summary_256(left.start_idx as u64, right.end_idx as u64, out_pre_d, out_post_d);
    let out_port = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: SCHEMA_GIGA_RAM_BUS,
        payload_words: out_summary,
        salt: out_salt,
    }
    .to_public();
    let settled_root = wave_merge_settled_root(
        left.start_idx as u64,
        right.end_idx as u64,
        &left.export_bus_port.commit,
        &right.export_bus_port.commit,
        &out_port.commit,
    );

    let mut arena = vec![0u64; 72];
    arena[8..12].copy_from_slice(&left.pre_dict_digest);
    arena[12..16].copy_from_slice(&left.post_dict_digest);
    arena[16..20].copy_from_slice(&right.pre_dict_digest);
    arena[20..24].copy_from_slice(&right.post_dict_digest);
    arena[24..28].copy_from_slice(&left.export_salt);
    arena[28..32].copy_from_slice(&right.export_salt);
    arena[32..36].copy_from_slice(&out_salt);
    arena[36..42].copy_from_slice(&lb_w);
    arena[42..48].copy_from_slice(&rb_w);
    arena[48..54].copy_from_slice(&digest48_to_words(&out_port.commit));
    arena[68..72].copy_from_slice(&settled_root);

    let p_chal = arena.len() / 2;
    arena.extend_from_slice(&fs_st[0..10]);
    let p_accs = arena.len() / 2;
    arena.extend_from_slice(&ext_to_words(acc_l));
    arena.extend_from_slice(&ext_to_words(acc_r));
    arena.extend_from_slice(&ext_to_words(acc_n));
    arena.push(0);
    let p_rows = arena.len() / 2;
    for row in &merge_rows {
        arena.extend_from_slice(row);
    }
    arena[0..8].copy_from_slice(&[
        left.start_idx as u64,
        left.end_idx as u64,
        right.start_idx as u64,
        right.end_idx as u64,
        merge_rows.len() as u64,
        p_rows as u64,
        p_chal as u64,
        p_accs as u64,
    ]);
    arena.resize(arena.len() + 32, 0);

    let prog = embedded_gigacircuit_merge_program()?;
    let exec = prog.execute(0, 0, 0, 1 << 26, [0; 4], arena)?;
    if exec.statement.outcome != SemOutcome::Ok {
        return Err(SbpfZkError::CircuitTrapped(exec.statement.outcome));
    }
    let sem_seed = derive_sbpf_seed(b"panzk-zkvm/sbpf-wave/merge-semvm/v1", node_tag, caller_entropy)?;
    let opts = SemProveOptions::new(SemHidingPolicy::new(profile, Destination::Offchain), sem_seed);
    #[cfg(feature = "vulkan")]
    let opts = if let Some(dev) = gpu { opts.on_vulkan(dev) } else { opts };
    let sem_zk_proof = prog.prove(&exec, &opts)?;

    let out_wit = GigacircuitNodeWitness {
        start_idx: left.start_idx,
        end_idx: right.end_idx,
        slots: merged_slots,
        pre_dict_digest: out_pre_d,
        post_dict_digest: out_post_d,
        export_bus_port: out_port.clone(),
        export_salt: out_salt,
    };
    Ok((
        SbpfWaveMergeNode {
            profile,
            start_idx: left.start_idx,
            end_idx: right.end_idx,
            left_bus_port: left.export_bus_port.clone(),
            right_bus_port: right.export_bus_port.clone(),
            export_bus_port: out_port,
            pre_dict_digest: out_pre_d,
            post_dict_digest: out_post_d,
            sem_statement: exec.statement,
            sem_zk_proof,
        },
        out_wit,
    ))
}

/// Prove a $P$-shard `sBPF v0..v3` conflict-DAG transaction wave + `GigacircuitSparseRam`
/// $O(|D_L| + |D_R|)$ binary boundary-cancellation tree on CPU.
pub fn prove_sbpf_wave_zk(
    shard_inputs: &[SbpfShardInput],
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<SbpfWaveProof, SbpfZkError> {
    if shard_inputs.is_empty() {
        return Err(SbpfZkError::DagPcd(DagPcdError::EmptyBatch));
    }
    for (i, s) in shard_inputs.iter().enumerate() {
        if s.shard_index != i {
            return Err(SbpfZkError::PublicIoMismatch("shard_inputs must have contiguous shard_index 0..P"));
        }
    }

    let leaf_results = dsig_field::par::map_range(shard_inputs.len(), 1, |i| {
        prove_sbpf_shard_zk(&shard_inputs[i], profile, caller_entropy)
    });
    let mut shards = Vec::with_capacity(shard_inputs.len());
    let mut cur_wits = Vec::with_capacity(shard_inputs.len());
    for res in leaf_results {
        let (pf, _tr, wit) = res?;
        shards.push(pf);
        cur_wits.push(wit);
    }

    let mut merge_levels = Vec::new();
    let mut node_tag_base = 20_000u64;
    while cur_wits.len() > 1 {
        let num_pairs = cur_wits.len() / 2;
        let pair_results = dsig_field::par::map_range(num_pairs, 1, |k| {
            prove_sbpf_merge_node_zk(
                &cur_wits[2 * k],
                &cur_wits[2 * k + 1],
                profile,
                node_tag_base + k as u64,
                caller_entropy,
                #[cfg(feature = "vulkan")]
                None,
            )
        });
        node_tag_base += num_pairs as u64;
        let mut level_nodes = Vec::with_capacity(num_pairs);
        let mut next_wits = Vec::with_capacity(cur_wits.len().div_ceil(2));
        for res in pair_results {
            let (mpf, mwit) = res?;
            level_nodes.push(mpf);
            next_wits.push(mwit);
        }
        if cur_wits.len() % 2 == 1 {
            next_wits.push(cur_wits.last().unwrap().clone());
        }
        merge_levels.push(level_nodes);
        cur_wits = next_wits;
    }

    let root = cur_wits.pop().unwrap();
    Ok(SbpfWaveProof {
        profile,
        shards,
        merge_levels,
        wave_slots: root.slots,
        wave_pre_state_commitment: root.pre_dict_digest,
        wave_post_state_commitment: root.post_dict_digest,
        root_bus_port: root.export_bus_port,
        root_export_salt: root.export_salt,
    })
}

/// Prove a $P$-shard `sBPF v0..v3` conflict-DAG transaction wave + `GigacircuitSparseRam`
/// $O(|D_L| + |D_R|)$ binary boundary-cancellation tree on Vulkan GPU.
#[cfg(feature = "vulkan")]
pub fn prove_sbpf_wave_zk_vulkan(
    shard_inputs: &[SbpfShardInput],
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
    gpu: dsig_slab::gpu::GpuClient,
) -> Result<(SbpfWaveProof, Vec<dsig_slab::gpu::GpuScopeStats>), SbpfZkError> {
    if shard_inputs.is_empty() {
        return Err(SbpfZkError::DagPcd(DagPcdError::EmptyBatch));
    }
    for (i, s) in shard_inputs.iter().enumerate() {
        if s.shard_index != i {
            return Err(SbpfZkError::PublicIoMismatch("shard_inputs must have contiguous shard_index 0..P"));
        }
    }

    let leaf_results = dsig_field::par::map_range(shard_inputs.len(), 1, |i| {
        prove_sbpf_shard_zk_vulkan(&shard_inputs[i], profile, caller_entropy, gpu.clone())
    });
    let mut shards = Vec::with_capacity(shard_inputs.len());
    let mut cur_wits = Vec::with_capacity(shard_inputs.len());
    let mut gpu_stats = Vec::with_capacity(shard_inputs.len());
    for res in leaf_results {
        let (pf, _tr, wit, st) = res?;
        shards.push(pf);
        cur_wits.push(wit);
        gpu_stats.push(st);
    }

    let mut merge_levels = Vec::new();
    let mut node_tag_base = 20_000u64;
    while cur_wits.len() > 1 {
        let num_pairs = cur_wits.len() / 2;
        let pair_results = dsig_field::par::map_range(num_pairs, 1, |k| {
            prove_sbpf_merge_node_zk(
                &cur_wits[2 * k],
                &cur_wits[2 * k + 1],
                profile,
                node_tag_base + k as u64,
                caller_entropy,
                Some(gpu.clone()),
            )
        });
        node_tag_base += num_pairs as u64;
        let mut level_nodes = Vec::with_capacity(num_pairs);
        let mut next_wits = Vec::with_capacity(cur_wits.len().div_ceil(2));
        for res in pair_results {
            let (mpf, mwit) = res?;
            level_nodes.push(mpf);
            next_wits.push(mwit);
        }
        if cur_wits.len() % 2 == 1 {
            next_wits.push(cur_wits.last().unwrap().clone());
        }
        merge_levels.push(level_nodes);
        cur_wits = next_wits;
    }

    let root = cur_wits.pop().unwrap();
    Ok((
        SbpfWaveProof {
            profile,
            shards,
            merge_levels,
            wave_slots: root.slots,
            wave_pre_state_commitment: root.pre_dict_digest,
            wave_post_state_commitment: root.post_dict_digest,
            root_bus_port: root.export_bus_port,
            root_export_salt: root.export_salt,
        },
        gpu_stats,
    ))
}

/// Cryptographically verify a complete $P$-shard [`SbpfWaveProof`]:
/// 1. Authenticates `wave_slots` against `(wave_pre_state_commitment, wave_post_state_commitment)`
///    and `root_bus_port`;
/// 2. Verifies every leaf shard's `sbpf_zk_exec.sembook` proof (`verify_sbpf_shard_zk`), binding
///    its `export_bus_port` into `settled_root`;
/// 3. Verifies every internal `gigacircuit_sparse_ram_merge.sembook` proof and `DRGLINK/BUS/v1`
///    `"GIGARAM1"` boundary link up to `root_bus_port`.
pub fn verify_sbpf_wave_zk(
    wave: &SbpfWaveProof,
    expected_profile: BinZkProfile,
) -> Result<(), SbpfZkError> {
    if wave.shards.is_empty() {
        return Err(SbpfZkError::DagPcd(DagPcdError::EmptyBatch));
    }
    if wave.profile != expected_profile {
        return Err(SbpfZkError::PublicIoMismatch("wave security profile mismatch"));
    }
    let (pre, post) = if wave.wave_slots.is_empty() {
        ([0; 4], [0; 4])
    } else {
        sparse_dict_digests(&wave.wave_slots)
    };
    let expected_root_port = ZoleanBusWitness {
        direction: BusPortDir::Export,
        schema: SCHEMA_GIGA_RAM_BUS,
        payload_words: giga_summary_256(0, wave.shards.len() as u64, pre, post),
        salt: wave.root_export_salt,
    }
    .to_public();

    let terminal_digests = if wave.shards.len() == 1 {
        if !wave.merge_levels.is_empty() {
            return Err(SbpfZkError::BusLinkMismatch("1-shard wave cannot carry merge levels"));
        }
        (
            wave.shards[0].public_io.pre_state_commitment,
            wave.shards[0].public_io.post_state_commitment,
        )
    } else {
        let [root] = wave.merge_levels.last().map(Vec::as_slice).unwrap_or_default() else {
            return Err(SbpfZkError::BusLinkMismatch("missing terminal wave merge proof"));
        };
        (root.pre_dict_digest, root.post_dict_digest)
    };
    if expected_root_port != wave.root_bus_port
        || terminal_digests != (pre, post)
        || (wave.wave_pre_state_commitment, wave.wave_post_state_commitment) != (pre, post)
    {
        return Err(SbpfZkError::PublicIoMismatch("root wave sparse dictionary opening mismatch"));
    }

    let merge_prog = embedded_gigacircuit_merge_program()?;
    let mut cur_frontier: Vec<(usize, usize, ZoleanBusPort)> = Vec::with_capacity(wave.shards.len());
    for (i, shard) in wave.shards.iter().enumerate() {
        if shard.public_io.shard_index != i {
            return Err(SbpfZkError::PublicIoMismatch("non-contiguous leaf shard_index"));
        }
        verify_sbpf_shard_zk(&shard.public_io, shard, expected_profile)?;
        cur_frontier.push((i, i + 1, shard.public_io.export_bus_port.clone()));
    }

    for level in &wave.merge_levels {
        let mut pf_iter = level.iter();
        let mut next_frontier = Vec::with_capacity(cur_frontier.len().div_ceil(2));
        for pair in cur_frontier.chunks(2) {
            if pair.len() == 2 {
                let mpf = pf_iter
                    .next()
                    .ok_or(SbpfZkError::BusLinkMismatch("missing merge proof at wave tree level"))?;
                if mpf.profile != expected_profile
                    || mpf.start_idx != pair[0].0
                    || pair[0].1 != pair[1].0
                    || mpf.end_idx != pair[1].1
                {
                    return Err(SbpfZkError::PublicIoMismatch("merge node interval or profile mismatch"));
                }
                if mpf.left_bus_port != pair[0].2
                    || mpf.right_bus_port != pair[1].2
                    || mpf.export_bus_port.direction != BusPortDir::Export
                    || mpf.export_bus_port.schema != SCHEMA_GIGA_RAM_BUS
                {
                    return Err(SbpfZkError::BusLinkMismatch("merge node DRGLINK/BUS/v1 edge mismatch"));
                }
                let want_settled = wave_merge_settled_root(
                    mpf.start_idx as u64,
                    mpf.end_idx as u64,
                    &mpf.left_bus_port.commit,
                    &mpf.right_bus_port.commit,
                    &mpf.export_bus_port.commit,
                );
                let st = &mpf.sem_statement;
                if st.outcome != SemOutcome::Ok
                    || st.entry_region != 0
                    || st.arg0 != 0
                    || st.arg1 != 0
                    || st.settled_root != want_settled
                {
                    return Err(SbpfZkError::PublicIoMismatch("merge node settled_root mismatch"));
                }
                merge_prog.verify(
                    st,
                    &mpf.sem_zk_proof,
                    &SemHidingPolicy::new(expected_profile, Destination::Offchain),
                )?;
                next_frontier.push((mpf.start_idx, mpf.end_idx, mpf.export_bus_port.clone()));
            } else {
                next_frontier.push(pair[0].clone());
            }
        }
        if pf_iter.next().is_some() {
            return Err(SbpfZkError::BusLinkMismatch("extra unreferenced merge proof in wave level"));
        }
        cur_frontier = next_frontier;
    }

    if cur_frontier.len() != 1
        || cur_frontier[0].0 != 0
        || cur_frontier[0].1 != wave.shards.len()
        || cur_frontier[0].2 != wave.root_bus_port
    {
        return Err(SbpfZkError::BusLinkMismatch("final merged frontier does not match root_bus_port"));
    }
    Ok(())
}

// =================================================================================================
// 4. Lifted Basic-Block `WPRG` Prover/Verifier (`CompiledWordWitness` + `SimdWordAndCo` + `SBPFv3`)
// =================================================================================================

/// Witness and public fold outputs for one lifted Token-2022 / DeFi settlement lane.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LiftedSettlementLane {
    pub src_pre: u64,
    pub src_post: u64,
    pub dst_pre: u64,
    pub dst_post: u64,
    pub fee_vault_pre: u64,
    pub fee_vault_post: u64,
    pub gross_amt: u64,
    pub net_amt: u64,
    pub fee_amt: u64,
    pub max_fee: u64,
    pub min_net_out: u64,
    pub auth_ok: u64,
}

impl LiftedSettlementLane {
    #[inline]
    pub const fn expected_folds(&self) -> (u64, u64) {
        let lo = self.src_pre ^ (self.src_post << 1) ^ (self.dst_pre << 2) ^ (self.dst_post << 3);
        let hi = self.fee_vault_pre
            ^ (self.fee_vault_post << 1)
            ^ (self.gross_amt << 2)
            ^ (self.fee_amt << 3);
        (lo, hi)
    }

    /// Form the 16-word `SemReg` input vector `[en, arg0, arg1, fuel_in, carry0..carry11]`.
    pub fn to_input_words(&self) -> [u64; 16] {
        let (lo, hi) = self.expected_folds();
        [
            u64::MAX,
            lo,
            hi,
            10,
            self.src_pre,
            self.src_post,
            self.dst_pre,
            self.dst_post,
            self.fee_vault_pre,
            self.fee_vault_post,
            self.gross_amt,
            self.net_amt,
            self.fee_amt,
            self.max_fee,
            self.min_net_out,
            self.auth_ok,
        ]
    }
}

/// Zero-knowledge `SimdWordAndCo` + `UniformPlan` (`ZKU1`) proof of `2^lane_vars` lifted lanes.
#[derive(Clone, Debug)]
pub struct LiftedSettlementBatchProof {
    pub profile: BinZkProfile,
    pub lane_vars: usize,
    pub public_folds: Vec<(u64, u64)>,
    pub word_proof: HiddenProof<SimdWordAndProof>,
    pub wiring_proof: HiddenProof<WiringProof>,
    pub opening: ZkUniformOpening,
}

impl LiftedSettlementBatchProof {
    pub fn proof_byte_len(&self) -> usize {
        self.word_proof.inner().byte_len()
            + self.word_proof.added_bytes()
            + self.wiring_proof.inner().byte_len()
            + self.wiring_proof.added_bytes()
            + self.opening.byte_len()
    }
}

fn build_lifted_wiring(
    layout: &Layout,
    stride: usize,
    status_word: usize,
    public_folds: &[(u64, u64)],
) -> Wiring {
    let mut wiring = Wiring::default();
    for (lane, &(lo, hi)) in public_folds.iter().enumerate() {
        let base = lane * stride;
        wiring.fix_word(64 * base, u64::MAX, 64);               // wEn == all1
        wiring.fix_word(64 * (base + 1), lo, 64);               // arg0 == expectedDigestLo
        wiring.fix_word(64 * (base + 2), hi, 64);               // arg1 == expectedDigestHi
        wiring.fix_word(64 * (base + status_word), 0, 64);      // statusWord == 0 (SemOutcome::Ok)
    }
    let _ = layout;
    wiring
}

/// Evaluate `lanes` (`len == 2^lane_vars`) in parallel SIMD (`CompiledWordWitness::eval_batch`) and
/// prove satisfaction via `SimdWordAndCo` + `ZkSlabProver::commit_uniform` (`ZKU1`).
pub fn prove_lifted_settlement_batch_zk(
    lanes: &[LiftedSettlementLane],
    profile: BinZkProfile,
    caller_entropy: [u8; 32],
) -> Result<LiftedSettlementBatchProof, SbpfZkError> {
    if lanes.is_empty() || !lanes.len().is_power_of_two() {
        return Err(SbpfZkError::Slab("lanes count must be a non-zero power of two".into()));
    }
    let lane_vars = lanes.len().trailing_zeros() as usize;
    let (bundle, jit) = pinned_lifted_settlement_kernel()?;
    let sys = &bundle.and_system;
    let stride = 1usize << sys.transparent_word_vars();

    let raw_inputs: Vec<[u64; 16]> = lanes.iter().map(LiftedSettlementLane::to_input_words).collect();
    let input_refs: Vec<&[u64]> = raw_inputs.iter().map(|r| r.as_slice()).collect();
    let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(sys, lane_vars))])
        .map_err(|e| SbpfZkError::Slab(format!("layout: {e:?}")))?;
    let mut table_words = vec![0u64; layout.words()];
    jit.eval_batch(&input_refs, &mut table_words);

    let status_word = bundle.output_offset - 2;
    let public_folds: Vec<(u64, u64)> = lanes.iter().map(LiftedSettlementLane::expected_folds).collect();
    let word_co = SimdWordAndCo::new(&layout, "w", sys, lane_vars)
        .map_err(|e| SbpfZkError::Slab(format!("SimdWordAndCo: {e:?}")))?;
    let wiring = build_lifted_wiring(&layout, stride, status_word, &public_folds);

    let shapes = vec![
        word_co.hidden_shape(&layout).mask_shape(),
        dsig_slab::hidden::Coprocessor::<BinExt>::hidden_shape(&wiring, &layout).mask_shape(),
    ];
    let mut stmt_bytes = Vec::with_capacity(16 + public_folds.len() * 16);
    stmt_bytes.extend_from_slice(&(lane_vars as u64).to_le_bytes());
    for &(lo, hi) in &public_folds {
        stmt_bytes.extend_from_slice(&lo.to_le_bytes());
        stmt_bytes.extend_from_slice(&hi.to_le_bytes());
    }

    let seed = derive_sbpf_seed(b"panzk-zkvm/sbpf-lifted/zk/v1", lanes.len() as u64, caller_entropy)?;
    let mut rng = XofRng::from_seed(seed);
    for _ in 0..16 {
        let mut tp = BinTranscript::new(LIFTED_PROTOCOL_TAG);
        let mut sp = ZkSlabProver::commit_uniform(
            layout.clone(),
            &table_words,
            &shapes,
            &stmt_bytes,
            profile,
            &PlanChoice::Table(Destination::Offchain),
            &mut rng,
            &mut tp,
        )
        .map_err(|e| SbpfZkError::Slab(format!("commit_uniform: {e:?}")))?;
        let word_proof = sp
            .run_hidden(&word_co, &mut rng, &mut tp)
            .map_err(|e| SbpfZkError::Slab(format!("word_co: {e:?}")))?;
        let wiring_proof = sp
            .run_hidden(&wiring, &mut rng, &mut tp)
            .map_err(|e| SbpfZkError::Slab(format!("wiring: {e:?}")))?;
        match sp.open_uniform(&mut tp) {
            Ok(opening) => {
                return Ok(LiftedSettlementBatchProof {
                    profile,
                    lane_vars,
                    public_folds,
                    word_proof,
                    wiring_proof,
                    opening,
                });
            }
            Err(dsig_slab::zk::ZkSlabError::GeneralPosition) => continue,
            Err(e) => return Err(SbpfZkError::Slab(format!("open_uniform: {e:?}"))),
        }
    }
    Err(SbpfZkError::Slab("UniformPlan general_position exceeded 16 retries".into()))
}

/// Verify a [`LiftedSettlementBatchProof`] against `expected_folds` and `expected_profile`.
pub fn verify_lifted_settlement_batch_zk(
    expected_folds: &[(u64, u64)],
    proof: &LiftedSettlementBatchProof,
    expected_profile: BinZkProfile,
) -> Result<(), SbpfZkError> {
    if proof.profile != expected_profile || proof.public_folds != expected_folds {
        return Err(SbpfZkError::PublicIoMismatch("lifted batch profile or public_folds mismatch"));
    }
    if expected_folds.len() != (1usize << proof.lane_vars) {
        return Err(SbpfZkError::PublicIoMismatch("lifted batch lane count mismatch"));
    }
    let (bundle, _) = pinned_lifted_settlement_kernel()?;
    let sys = &bundle.and_system;
    let status_word = bundle.output_offset - 2;
    let stride = 1usize << sys.transparent_word_vars();
    let layout = Layout::new(&[("w", SimdWordAndCo::segment_vars(sys, proof.lane_vars))])
        .map_err(|e| SbpfZkError::Slab(format!("layout: {e:?}")))?;
    let word_co = SimdWordAndCo::new(&layout, "w", sys, proof.lane_vars)
        .map_err(|e| SbpfZkError::Slab(format!("SimdWordAndCo: {e:?}")))?;
    let wiring = build_lifted_wiring(&layout, stride, status_word, expected_folds);
    let shapes = vec![
        word_co.hidden_shape(&layout).mask_shape(),
        dsig_slab::hidden::Coprocessor::<BinExt>::hidden_shape(&wiring, &layout).mask_shape(),
    ];
    let mut stmt_bytes = Vec::with_capacity(16 + expected_folds.len() * 16);
    stmt_bytes.extend_from_slice(&(proof.lane_vars as u64).to_le_bytes());
    for &(lo, hi) in expected_folds {
        stmt_bytes.extend_from_slice(&lo.to_le_bytes());
        stmt_bytes.extend_from_slice(&hi.to_le_bytes());
    }
    let mut tv = BinTranscript::new(LIFTED_PROTOCOL_TAG);
    let mut sv = ZkSlabVerifier::new_uniform(
        layout,
        &shapes,
        &proof.opening,
        &stmt_bytes,
        expected_profile,
        &PlanChoice::Table(Destination::Offchain),
        &mut tv,
    )
    .map_err(|e| SbpfZkError::Slab(format!("new_uniform: {e:?}")))?;
    sv.run_hidden(&word_co, &proof.word_proof, &mut tv)
        .map_err(|e| SbpfZkError::Slab(format!("verify word_co: {e:?}")))?;
    sv.run_hidden(&wiring, &proof.wiring_proof, &mut tv)
        .map_err(|e| SbpfZkError::Slab(format!("verify wiring: {e:?}")))?;
    sv.finish_uniform(&proof.opening, &mut tv)
        .map_err(|e| SbpfZkError::Slab(format!("finish_uniform: {e:?}")))
}

/// Generate an on-chain Solana `SBPFv3` (`dsig-solana-sbf` `PQSLAB02` / `SLAB` v2) verification key
/// and HVZK proof for `sbpf_lifted_token_settlement.wprog` at `Everyday80` or `Standard128`.
#[cfg(feature = "full")]
pub fn prove_lifted_settlement_for_solana_sbf(
    lane: &LiftedSettlementLane,
    tier: dsig_solana_wire::pcs::SolanaSecurityTier,
    caller_entropy: [u8; 32],
) -> Result<(Vec<u8>, dsig_solana_wire::prover::ProvedSlab), SbpfZkError> {
    let (bundle, jit) = pinned_lifted_settlement_kernel()?;
    let status_word = (bundle.output_offset - 2) as u16;
    let inputs = lane.to_input_words();
    let witness = jit.eval_1_vec(&inputs);
    let (lo, hi) = lane.expected_folds();
    let pub_words = vec![(0u16, u64::MAX), (1u16, lo), (2u16, hi), (status_word, 0u64)];
    let (vk_payload, _vk_digest) = dsig_solana_wire::prover::encode_vk_payload(
        SBPF_LIFTED_TOKEN_SETTLEMENT_WPROG,
        &[],
        &[],
    );
    let entropy = derive_sbpf_seed(b"panzk-zkvm/sbpf-lifted/solana-sbf/v1", tier as u64, caller_entropy)?;
    let proved = dsig_solana_wire::prover::prove_solana_slab_with_tier(
        &vk_payload,
        &witness,
        &pub_words,
        tier,
        &entropy,
    );
    Ok((vk_payload, proved))
}

// =================================================================================================
// 5. Real `sBPF v0..v3` Smart-Contract Workloads (SPL Token, Token-2022 `__multi3` Fee, CLMM/AMM)
// =================================================================================================

/// **Workload A: Real `sBPF` SPL Token `TransferChecked` Contract Routine (`v0..v3`).**
///
/// Memory layout at `r1 = 0x4_0000_0000` (serialized Agave account & instruction input buffer):
/// - `+0x00`: `[signer_flag: u8, src_state: u8, dst_state: u8, mint_decimals: u8, ix_decimals: u8, ...]`
/// - `+0x08`: `src_mint_id: u64`
/// - `+0x10`: `dst_mint_id: u64`
/// - `+0x18`: `src_balance: u64` (debited in-place via `STXDW`!)
/// - `+0x20`: `dst_balance: u64` (credited in-place via `STXDW`!)
/// - `+0x28`: `transfer_amount: u64`
pub fn build_spl_token_transfer_checked_workload(
    version: SbpfVersion,
    shard_index: usize,
    account_base: u64,
    src_balance: u64,
    dst_balance: u64,
    amount: u64,
    decimals: u8,
) -> SbpfShardInput {
    use insn::*;
    let code_slots = vec![
        // Check signer_flag == 1 (`LDXB r2, [r1 + 0]`; `JNE r2, 1, err_signer` -> pc 21):
        ldxb(version, 2, 1, 0),
        jne_imm(2, 1, 19),
        // Check src_state == 1 and dst_state == 1 (initialized, not frozen):
        ldxb(version, 2, 1, 1),
        jne_imm(2, 1, 17),
        ldxb(version, 2, 1, 2),
        jne_imm(2, 1, 15),
        // Check mint_decimals == ix_decimals:
        ldxb(version, 2, 1, 3),
        ldxb(version, 3, 1, 4),
        jne_reg(2, 3, 12),
        // Check src_mint_id == dst_mint_id:
        ldxdw(version, 2, 1, 0x08),
        ldxdw(version, 3, 1, 0x10),
        jne_reg(2, 3, 9),
        // Load src_balance (`r4`), dst_balance (`r5`), amount (`r6`):
        ldxdw(version, 4, 1, 0x18),
        ldxdw(version, 5, 1, 0x20),
        ldxdw(version, 6, 1, 0x28),
        // Check `src_balance >= amount` (`JLT r4, r6, err_funds` -> pc 21):
        jlt_reg(4, 6, 5),
        // Debit `src_balance -= amount`, credit `dst_balance += amount` with overflow check:
        sub64_reg(4, 6),
        mov64_reg(7, 5),
        add64_reg(7, 6),
        jlt_reg(7, 5, 1),
        // Commit updated balances to account RAM & return `r0 = 0`:
        ja(2),
        mov64_imm(0, 1),
        exit(),
        stxdw(version, 1, 4, 0x18),
        stxdw(version, 1, 7, 0x20),
        mov64_imm(0, 0),
        exit(),
    ];

    let mut initial_ram = BTreeMap::new();
    let header_word = 1u64
        | (1u64 << 8)
        | (1u64 << 16)
        | ((decimals as u64) << 24)
        | ((decimals as u64) << 32);
    initial_ram.insert(account_base, header_word);
    initial_ram.insert(account_base + 0x08, 0x4D49_4E54_5553_4443); // USDC mint tag
    initial_ram.insert(account_base + 0x10, 0x4D49_4E54_5553_4443);
    initial_ram.insert(account_base + 0x18, src_balance);
    initial_ram.insert(account_base + 0x20, dst_balance);
    initial_ram.insert(account_base + 0x28, amount);

    let mut initial_regs = [0u64; 10];
    initial_regs[0] = account_base; // r1
    initial_regs[9] = SBPF_MM_STACK_START + 0x1000; // r10

    SbpfShardInput {
        shard_index,
        version,
        code_slots,
        entry_pc: 0,
        rodata: Vec::new(),
        initial_regs,
        initial_ram,
        layout: SbpfLayout::for_version(
            version,
            (account_base + 0x30).saturating_sub(SBPF_MM_INPUT_START),
        ),
        sys: SbpfSysCfg::default(),
        fuel_budget: 256,
    }
}

/// **Workload B & C: Real `sBPF` Multi-Tick CLMM/AMM Constant-Product Swap + Token-2022 `__multi3`
/// `64×64 → 128` Ceiling-Fee Subroutine (`v0..v3`, scales cleanly from `~100` to `15,000+` cycles!).**
///
/// Exercises every major `sBPF` subsystem in one realistic DeFi program:
/// - Internal `CALL_IMM` (`0x85, src = 1`) to a 64×64→128 `__multi3` subroutine (`r1 * r2 -> (r0=lo, r3=hi)`)
///   using 32-bit limb decomposition, `MUL64`, shifts, carry propagation, and stack frame `[r10 - 16]`
///   spill/reload + callee-saved `r6..r9` preservation!
/// - `ticks` iterations of constant-product AMM tick swaps `dy_step = (pool_y * dx_step) / (pool_x + dx_step)`,
///   Q32.32 TWAP price accumulation (`(pool_y << 32) / pool_x`), 32-bit tick bitmap & endianness updates,
///   Token-2022 `TransferFeeConfig` bps fee calculation via `__multi3` + `max_fee` clamp, slippage check
///   `total_net_out >= min_out`, and in-place stateful RAM updates to trader & pool accounts!
pub fn build_defi_amm_token2022_swap_workload(
    version: SbpfVersion,
    shard_index: usize,
    pool_and_user_base: u64,
    ticks: u64,
    dx_per_tick: u64,
    fee_bps: u64,
    max_fee: u64,
    min_net_out: u64,
) -> SbpfShardInput {
    use insn::*;
    let mut code = Vec::new();

    // Entry (`pc = 0`): `r1` = `pool_and_user_base`:
    // `[+0x00] user_in_bal`, `[+0x08] user_out_bal`, `[+0x10] pool_x`, `[+0x18] pool_y`,
    // `[+0x20] fee_vault`, `[+0x28] twap_q32`, `[+0x30] params (dx_per_tick)`, `[+0x38] fee_bps`,
    // `[+0x40] max_fee`, `[+0x48] min_net_out`, `[+0x50] ticks`.
    if version == SbpfVersion::V1 || version == SbpfVersion::V2 {
        code.push(add64_imm(10, -64)); // dynamic stack frame allocation
    }
    code.extend_from_slice(&[
        mov64_reg(6, 1),                      // r6 = base ptr (callee-saved across __multi3!)
        ldxdw(version, 7, 6, 0x50),           // r7 = remaining ticks
        mov64_imm(8, 0),                      // r8 = accumulated gross dy_out
        mov64_imm(9, 0),                      // r9 = accumulated fee
    ]);

    let loop_top = code.len();
    // Loop condition: `if r7 == 0 goto post_loop`:
    let j_done_idx = code.len();
    code.push(0); // patched below

    // Load `dx_step` (`r2`), `user_in_bal` (`r3`), check `user_in_bal >= dx_step`, debit `user_in_bal`:
    code.extend_from_slice(&[
        ldxdw(version, 2, 6, 0x30),           // r2 = dx_step
        ldxdw(version, 3, 6, 0x00),           // r3 = user_in_bal
    ]);
    let j_err_idx1 = code.len();
    code.push(0); // `jlt r3, r2, err`
    code.extend_from_slice(&[
        sub64_reg(3, 2),
        stxdw(version, 6, 3, 0x00),           // store debited user_in_bal
        // Spill `dx_step` to stack `[r10 - 8]`:
        stxdw(version, 10, 2, -8),
        // Load `pool_x` (`r4`), `pool_y` (`r5`):
        ldxdw(version, 4, 6, 0x10),
        ldxdw(version, 5, 6, 0x18),
        // Call `__multi3(r1 = pool_y, r2 = dx_step)` -> `r0 = lo, r3 = hi`:
        mov64_reg(1, 5),
    ]);
    let call_multi3_a = code.len();
    code.push(0); // `call_rel(__multi3)`

    // Reload `dx_step`, `pool_x`, `pool_y`; compute `new_pool_x = pool_x + dx_step` and `dy = prod_lo / new_pool_x`:
    code.extend_from_slice(&[
        ldxdw(version, 2, 10, -8),            // r2 = dx_step
        ldxdw(version, 4, 6, 0x10),           // r4 = pool_x
        ldxdw(version, 5, 6, 0x18),           // r5 = pool_y
        add64_reg(4, 2),                      // r4 = pool_x + dx_step
        div64_reg(version, 0, 4),             // r0 = dy_gross = (pool_y * dx_step) / (pool_x + dx_step)
        sub64_reg(5, 0),                      // r5 = new_pool_y = pool_y - dy_gross
        stxdw(version, 6, 4, 0x10),           // update pool_x
        stxdw(version, 6, 5, 0x18),           // update pool_y
        stxdw(version, 10, 0, -16),           // spill dy_gross to `[r10 - 16]`
        // Q32.32 TWAP price accumulator + 32-bit tick mixing (`ALU32` + shifts + endianness):
        mov64_reg(2, 5),
        lsh64_imm(2, 16),
        div64_reg(version, 2, 4),
        mov32_reg(3, 7),
        lsh32_imm(3, 3),
        xor32_imm(3, 0x5A5A),
        be32(3),
        xor64_reg(2, 3),
        ldxdw(version, 4, 6, 0x28),
        add64_reg(4, 2),
        stxdw(version, 6, 4, 0x28),           // update twap_q32
        // Token-2022 fee via `__multi3(r1 = dy_gross, r2 = fee_bps)`:
        ldxdw(version, 1, 10, -16),
        ldxdw(version, 2, 6, 0x38),
    ]);
    let call_multi3_b = code.len();
    code.push(0); // `call_rel(__multi3)`

    // Ceiling fee `fee = (prod_lo + 9999) / 10_000`, clamped to `max_fee`:
    code.extend_from_slice(&[
        add64_imm(0, 9999),
        div64_imm(version, 0, 10_000),        // r0 = raw_fee
        ldxdw(version, 2, 6, 0x40),           // r2 = max_fee
        jle_reg(0, 2, 1),
        mov64_reg(0, 2),                      // clamp r0 = min(raw_fee, max_fee)
        // `dy_net = dy_gross - fee`:
        ldxdw(version, 3, 10, -16),           // r3 = dy_gross
        sub64_reg(3, 0),                      // r3 = dy_net
        add64_reg(8, 3),                      // r8 += dy_net
        add64_reg(9, 0),                      // r9 += fee
        sub64_imm(7, 1),                      // ticks -= 1 (or in V2 swapSubImm: watch V2 sub_imm!)
    ]);
    // Fix V2 `sub64_imm` (`imm - dst` in V2 vs `dst - imm` in V0/V1/V3!): use `add64_imm(7, -1)` which is ALWAYS `r7 - 1` across v0..v3!
    *code.last_mut().unwrap() = add64_imm(7, -1);

    let back_off = (loop_top as isize) - (code.len() as isize) - 1;
    code.push(ja(back_off as i16));

    // Post-loop settlement (`post_loop_pc`):
    let post_loop_pc = code.len();
    code[j_done_idx] = jeq_imm(7, 0, (post_loop_pc - j_done_idx - 1) as i16);

    // Slippage guard: `if r8 < min_net_out goto err`:
    code.push(ldxdw(version, 2, 6, 0x48));
    let j_err_idx2 = code.len();
    code.push(0); // `jlt r8, r2, err`

    // Credit `user_out_bal += r8` and `fee_vault += r9`, return `r0 = r8` (`total_net_out`):
    code.extend_from_slice(&[
        ldxdw(version, 3, 6, 0x08),
        add64_reg(3, 8),
        stxdw(version, 6, 3, 0x08),
        ldxdw(version, 4, 6, 0x20),
        add64_reg(4, 9),
        stxdw(version, 6, 4, 0x20),
        mov64_reg(0, 8),
        exit(),
    ]);

    let err_pc = code.len();
    code[j_err_idx1] = jlt_reg(3, 2, (err_pc - j_err_idx1 - 1) as i16);
    code[j_err_idx2] = jlt_reg(8, 2, (err_pc - j_err_idx2 - 1) as i16);
    code.extend_from_slice(&[
        mov64_imm(0, 0xDEAD),
        exit(),
    ]);

    // Subroutine `__multi3(r1: u64, r2: u64) -> (r0 = lo64, r3 = hi64)`:
    // Full 64×64→128 unsigned multiplication via 32-bit limbs (`a0, a1`, `b0, b1`) + stack frame!
    let multi3_pc = code.len();
    code[call_multi3_a] = call_rel((multi3_pc as isize - call_multi3_a as isize - 1) as i32);
    code[call_multi3_b] = call_rel((multi3_pc as isize - call_multi3_b as isize - 1) as i32);
    if version == SbpfVersion::V1 || version == SbpfVersion::V2 {
        code.push(add64_imm(10, -64));
    }
    code.extend_from_slice(&[
        // Spill `r1, r2` to subroutine stack `[r10 - 8]`, `[r10 - 16]`:
        stxdw(version, 10, 1, -8),
        stxdw(version, 10, 2, -16),
        // `r6 = a0 = r1 & 0xFFFF_FFFF`, `r7 = a1 = r1 >> 32`, `r8 = b0 = r2 & 0xFFFF_FFFF`, `r9 = b1 = r2 >> 32`:
        mov64_reg(6, 1),
        lsh64_imm(6, 32),
        rsh64_imm(6, 32),
        mov64_reg(7, 1),
        rsh64_imm(7, 32),
        mov64_reg(8, 2),
        lsh64_imm(8, 32),
        rsh64_imm(8, 32),
        mov64_reg(9, 2),
        rsh64_imm(9, 32),
        // `p0 = a0 * b0` (`r0`), `p1 = a0 * b1` (`r4`), `p2 = a1 * b0` (`r5`), `p3 = a1 * b1` (`r3`):
        mov64_reg(0, 6),
        mul64_reg(version, 0, 8),
        mov64_reg(4, 6),
        mul64_reg(version, 4, 9),
        mov64_reg(5, 7),
        mul64_reg(version, 5, 8),
        mov64_reg(3, 7),
        mul64_reg(version, 3, 9),
        // Combine cross terms into `(r0 = lo64, r3 = hi64)`:
        mov64_reg(1, 0),
        rsh64_imm(1, 32),
        mov64_reg(2, 4),
        lsh64_imm(2, 32),
        rsh64_imm(2, 32),
        add64_reg(1, 2),
        mov64_reg(2, 5),
        lsh64_imm(2, 32),
        rsh64_imm(2, 32),
        add64_reg(1, 2),                      // r1 = mid_sum
        // `hi64 = p3 + (p1 >> 32) + (p2 >> 32) + (mid_sum >> 32)`:
        rsh64_imm(4, 32),
        rsh64_imm(5, 32),
        add64_reg(3, 4),
        add64_reg(3, 5),
        mov64_reg(2, 1),
        rsh64_imm(2, 32),
        add64_reg(3, 2),
        // `lo64 = (p0 & 0xFFFF_FFFF) | (mid_sum << 32)`:
        lsh64_imm(0, 32),
        rsh64_imm(0, 32),
        lsh64_imm(1, 32),
        or64_reg(0, 1),
        exit(), // pops frame & restores caller `r6..r10`!
    ]);

    let mut initial_ram = BTreeMap::new();
    initial_ram.insert(pool_and_user_base + 0x00, ticks.saturating_mul(dx_per_tick) + 500_000_000); // user_in_bal
    initial_ram.insert(pool_and_user_base + 0x08, 100_000);       // user_out_bal
    initial_ram.insert(pool_and_user_base + 0x10, 10_000_000);    // pool_x
    initial_ram.insert(pool_and_user_base + 0x18, 20_000_000);    // pool_y
    initial_ram.insert(pool_and_user_base + 0x20, 5_000);         // fee_vault
    initial_ram.insert(pool_and_user_base + 0x28, 0);             // twap_q32
    initial_ram.insert(pool_and_user_base + 0x30, dx_per_tick);
    initial_ram.insert(pool_and_user_base + 0x38, fee_bps);
    initial_ram.insert(pool_and_user_base + 0x40, max_fee);
    initial_ram.insert(pool_and_user_base + 0x48, min_net_out);
    initial_ram.insert(pool_and_user_base + 0x50, ticks);

    let mut initial_regs = [0u64; 10];
    initial_regs[0] = pool_and_user_base;
    initial_regs[9] = SBPF_MM_STACK_START + 0x4000;

    SbpfShardInput {
        shard_index,
        version,
        code_slots: code,
        entry_pc: 0,
        rodata: Vec::new(),
        initial_regs,
        initial_ram,
        layout: SbpfLayout::for_version(
            version,
            (pool_and_user_base + 0x58).saturating_sub(SBPF_MM_INPUT_START),
        ),
        sys: SbpfSysCfg::default(),
        fuel_budget: ticks.saturating_mul(128) + 512,
    }
}

/// Build a $P$-shard conflict-DAG transaction wave (mixing sequential cross-shard hot-pool /
/// account-balance handoffs with independent account accesses so `GigacircuitSparseRam` cancels
/// intermediate pool & account states across all $P$ shards with `0` global timestamp sort!).
pub fn build_sharded_defi_wave(
    version: SbpfVersion,
    num_shards: usize,
    ticks_per_shard: u64,
) -> Vec<SbpfShardInput> {
    let shared_pool_base = SBPF_MM_INPUT_START;
    let mut running_ram: Option<BTreeMap<u64, u64>> = None;
    let mut shards = Vec::with_capacity(num_shards);

    for s in 0..num_shards {
        let mut inp = build_defi_amm_token2022_swap_workload(
            version,
            s,
            shared_pool_base,
            ticks_per_shard,
            1_000,
            100, // 100 bps = 1% Token-2022 fee
            50_000,
            1,
        );
        // Isolate each transaction's stack frame (`OnlyL` / `OnlyR` disjoint dictionary keys),
        // while sharing the hot AMM pool + trader accounts across all shards (`BothLR` handoff cancellation!):
        inp.initial_regs[9] = SBPF_MM_STACK_START + 0x10_000 * ((s + 1) as u64);
        inp.layout.stack_len = inp.layout.stack_len.max(0x10_000 * (num_shards as u64 + 1));
        if let Some(prev_post) = &running_ram {
            for (&addr, &val) in prev_post {
                if addr >= shared_pool_base && addr <= shared_pool_base + 0x50 {
                    inp.initial_ram.insert(addr, val);
                }
            }
        }
        let tr = trace_sbpf_shard(&inp).expect("honest wave shard traces cleanly");
        running_ram = Some(tr.post_ram);
        shards.push(inp);
    }
    shards
}

// =================================================================================================
// 6. Adversarial Forgery Builders (Testing-Only, for Mandatory 5-Attack Soundness Refusal Suite)
// =================================================================================================

#[cfg(any(test, feature = "deterministic-testing"))]
pub mod adversarial {
    use super::*;

    /// The arena of `input` whose witness was traced under `traced` instead of `input.layout`, with
    /// the digests of `input` itself: what a prover can build for a run whose accesses only `traced`
    /// maps.
    pub fn arena_traced_under(
        input: &SbpfShardInput,
        traced: SbpfLayout,
    ) -> Result<Vec<u64>, SbpfZkError> {
        let mut trace = trace_sbpf_shard(&SbpfShardInput { layout: traced, ..input.clone() })?;
        trace.prog_digest = compute_sbpf_prog_digest(
            input.version,
            &input.code_slots,
            input.entry_pc,
            &input.rodata,
            &input.layout,
        );
        trace.init_regs_digest = compute_sbpf_init_regs_digest(&input.initial_regs, &input.layout, input.sys.stack_height);
        let records = build_shard_rmw_records(&trace.slots, &trace.ram_ops, &input.layout)?;
        Ok(build_sbpf_shard_arena(input, &trace, &records, [0xAA; 4])?.arena)
    }

    /// The arena of a run over the opened part of its program, with the fuel it takes.
    pub fn sparse_arena(input: &SbpfShardInput, image: &SparseProgramImage) -> Result<(Vec<u64>, u64), SbpfZkError> {
        let trace = trace_run(input)?;
        let records = build_shard_rmw_records(&trace.slots, &all_ram_ops(input, &trace)?, &input.layout)?;
        sparse::arena(input, &trace, &records, image, &[0; 4])
    }

    /// The outcome of the execution book on `arena`.
    pub fn run_arena(arena: Vec<u64>) -> Result<SemOutcome, SbpfZkError> {
        let exec = pinned_sbpf_zk_exec_program()?.execute(0, 0, 0, 1 << 18, [0; 4], arena)?;
        Ok(exec.statement.outcome)
    }

    /// The arena of an honest run in which one read after a write returns another value.
    pub fn run_stale_ram_read_over_write_arena(input: &SbpfShardInput) -> Result<SemOutcome, SbpfZkError> {
        let trace = trace_sbpf_shard(input)?;
        let mut records = build_shard_rmw_records(&trace.slots, &trace.ram_ops, &input.layout)?;
        let nd = trace.slots.len();
        let at = (nd..records.len())
            .find(|&i| matches!(trace.ram_ops[i - nd], SparseRamOp::Read { .. }) && records[i][2] >= nd as u64)
            .ok_or(SbpfZkError::ExecutionFault("no read follows a write"))?;
        records[at][1] ^= 1;
        let built = build_sbpf_shard_arena(input, &trace, &records, [0xAA; 4])?;
        run_arena(built.arena)
    }

    /// Every lie about one decoded slot: for each bit of the region number and of the operand
    /// indices, and one bit of the successor, the arena whose cell for the entry slot has that bit
    /// flipped. The decode region compares the cell with the code word, so each must fail.
    pub fn run_forged_decoded_slots(input: &SbpfShardInput) -> Result<Vec<(u32, Result<SemOutcome, SbpfZkError>)>, SbpfZkError> {
        let trace = trace_sbpf_shard(input)?;
        let records = build_shard_rmw_records(&trace.slots, &trace.ram_ops, &input.layout)?;
        let built = build_sbpf_shard_arena(input, &trace, &records, [0xAA; 4])?;
        let cell = 2 * (built.arena[21] as usize + input.entry_pc);
        Ok((1..14)
            .chain([32])
            .map(|bit| {
                let mut arena = built.arena.clone();
                arena[cell] ^= 1 << bit;
                (bit, run_arena(arena))
            })
            .collect())
    }
}
