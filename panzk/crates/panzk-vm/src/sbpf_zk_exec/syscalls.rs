// SPDX-License-Identifier: AGPL-3.0-or-later
//! The built-in syscalls of the sBPF interpreter: `PanZk.Zkvm.SbpfWordSem.builtinSys`
//! (`panzk/lean/PanZk/Zkvm/SbpfWordSys.lean`), one function per Lean definition, and the guest memory
//! they share with loads and stores. An error here is `none` there.

use std::collections::BTreeMap;

use curve25519_dalek::edwards::CompressedEdwardsY;
use sha2::{Digest, Sha256};

use crate::gigacircuit_ram::SparseRamOp;

use super::{
    SBPF_FRAME_SIZE, SBPF_MM_HEAP_START, SBPF_MM_INPUT_START, SBPF_MM_STACK_START, SbpfLayout,
    SbpfZkError,
};

/// Syscall numbers: Murmur3-32 of the names.
pub mod number {
    pub const ABORT: u32 = 0xb6fc1a11;
    pub const PANIC: u32 = 0x686093bb;
    pub const LOG: u32 = 0x207559bd;
    pub const LOG_64: u32 = 0x5c2a3178;
    pub const LOG_COMPUTE_UNITS: u32 = 0x52ba5096;
    pub const MEMCPY: u32 = 0x717cc4a3;
    pub const MEMMOVE: u32 = 0x434371f8;
    pub const MEMSET: u32 = 0x3770fb22;
    pub const MEMCMP: u32 = 0x5fdcde31;
    pub const GET_CLOCK_SYSVAR: u32 = 0xd56b5fe9;
    pub const GET_RENT_SYSVAR: u32 = 0xbf7188f6;
    pub const GET_SYSVAR: u32 = 0x13c1b505;
    pub const SHA256: u32 = 0x11f49d86;
    pub const SET_RETURN_DATA: u32 = 0xa226d3eb;
    pub const GET_RETURN_DATA: u32 = 0x5d2245e4;
    pub const LOG_PUBKEY: u32 = 0x7ef088ca;
    pub const LOG_DATA: u32 = 0x7317b434;
    pub const GET_STACK_HEIGHT: u32 = 0x85532d94;
    pub const CREATE_PROGRAM_ADDRESS: u32 = 0x9377323c;
    pub const TRY_FIND_PROGRAM_ADDRESS: u32 = 0x48504a38;
}

/// `SysvarRent111111111111111111111111111111111`.
pub const SYSVAR_RENT_ID: [u8; 32] = [
    0x06, 0xa7, 0xd5, 0x17, 0x19, 0x2c, 0x5c, 0x51, 0x21, 0x8c, 0xc9, 0x4c, 0x3d, 0x4a, 0xf1, 0x7f,
    0x58, 0xda, 0xee, 0x08, 0x9b, 0xa1, 0xfd, 0x44, 0xe3, 0xdb, 0xd9, 0x8a, 0x00, 0x00, 0x00, 0x00,
];
/// `SysvarC1ock11111111111111111111111111111111`.
pub const SYSVAR_CLOCK_ID: [u8; 32] = [
    0x06, 0xa7, 0xd5, 0x17, 0x18, 0xc7, 0x74, 0xc9, 0x28, 0x56, 0x63, 0x98, 0x69, 0x1d, 0x5e, 0xb6,
    0x8b, 0x5e, 0xb8, 0xa3, 0x9b, 0x4b, 0x6d, 0x5c, 0x73, 0x55, 0x5b, 0x21, 0x00, 0x00, 0x00, 0x00,
];

const MAX_RETURN_DATA: u64 = 1024;
const MAX_LOG_DATA_SLICES: u64 = 10_000;
const MAX_SHA256_SLICES: u64 = 20_000;
const PDA_MARKER: &[u8] = b"ProgramDerivedAddress";
const PDA_UNITS: u64 = 1500;

/// What the syscalls read beyond the machine state (Lean `SysCfg`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfSysCfg {
    /// Whether translated pointers must be aligned: off only for programs of the deprecated loader.
    pub check_aligned: bool,
    /// Host address of the input's first byte, modulo 16.
    pub input_host_base: u64,
    /// Whether the sysvar getters refuse to write at or above the input's address.
    pub param_addr_restrict: bool,
    /// The invocation depth.
    pub stack_height: u64,
    /// Sysvar ids and their data.
    pub sysvars: Vec<([u8; 32], Vec<u8>)>,
    /// The running program, to which return data is attributed.
    pub program_id: [u8; 32],
    /// The run's cross-program invocations, in order.
    pub calls: Vec<super::cpi::SbpfCallRecord>,
    /// The program is no ledger's, and its invocations past those ask for hashes ([`super::host`]).
    pub hosted: bool,
}

impl Default for SbpfSysCfg {
    fn default() -> Self {
        Self {
            check_aligned: true,
            input_host_base: 0,
            param_addr_restrict: false,
            stack_height: 1,
            sysvars: Vec::new(),
            program_id: [0; 32],
            calls: Vec::new(),
            hosted: false,
        }
    }
}

/// One slice a syscall read or wrote. The slice is not empty.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfSliceAccess {
    pub write: bool,
    pub vaddr: u64,
    pub bytes: Vec<u8>,
}

/// One syscall of a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfSyscall {
    /// Index of the call among the instructions executed. The units consumed before instruction `i`
    /// are `i` plus the `charge`s of the syscalls before it.
    pub insn: usize,
    /// Number of `ram_ops` of loads and stores before the call.
    pub ram_ops_before: usize,
    pub number: u32,
    /// `r1..r5` at the call.
    pub args: [u64; 5],
    /// Units charged beyond the instruction's own.
    pub charge: u64,
    /// The value left in `r0`.
    pub r0: u64,
    /// Slices read and written, in order; those in the read-only data included.
    pub accesses: Vec<SbpfSliceAccess>,
}

/// The RAM word accesses of `call` in the order the syscall regions consume their records
/// (`PanZk.Zkvm.SbpfSyscalls`, "Records and hints"), a read with the word's value at that moment;
/// `None` for a syscall that has no region. `current` gives a word's value before the call.
pub fn syscall_ram_ops(
    call: &SbpfSyscall,
    ro_vaddr: u64,
    current: impl Fn(u64) -> u64,
) -> Option<Vec<SparseRamOp>> {
    let [a, b, n, ..] = call.args;
    let is_ram = |va: u64| va >> 33 != 0;
    let mut ops = WordOps { current, written: BTreeMap::new(), ops: Vec::new() };
    match call.number {
        number::LOG_64 | number::LOG_COMPUTE_UNITS | number::GET_STACK_HEIGHT => {}
        number::MEMCPY | number::MEMMOVE | number::MEMSET => {
            if let Some(w) = call.accesses.iter().find(|x| x.write) {
                let src = (call.number != number::MEMSET && is_ram(b)).then_some(b);
                ops.copy(w.vaddr, src, &w.bytes);
            }
        }
        number::MEMCMP => {
            let mut done = 0;
            while done < n {
                // Lanes follow the words of `a`, or of its offset in the read-only data.
                let at = if is_ram(a) { a } else { a - ro_vaddr } + done;
                let take = (8 - (at & 7)).min(n - done);
                if is_ram(a) {
                    ops.read(at, take);
                }
                if is_ram(b) {
                    ops.read(b + done, take);
                }
                done += take;
            }
            let w = call.accesses.iter().find(|x| x.write)?;
            ops.copy(w.vaddr, None, &w.bytes);
        }
        // A recorded call: `sbpf_rec_bytes`, one word a lane, the chunks read and then those written.
        n if super::cpi::is_recorded(n) => {
            for x in call.accesses.iter().filter(|x| !x.write && is_ram(x.vaddr)) {
                ops.read(x.vaddr, x.bytes.len() as u64);
            }
            for x in call.accesses.iter().filter(|x| x.write) {
                ops.copy(x.vaddr, None, &x.bytes);
            }
        }
        _ => return None,
    }
    Some(ops.ops)
}

struct WordOps<F> {
    current: F,
    written: BTreeMap<u64, u64>,
    ops: Vec<SparseRamOp>,
}

impl<F: Fn(u64) -> u64> WordOps<F> {
    fn word(&self, addr: u64) -> u64 {
        self.written.get(&addr).copied().unwrap_or_else(|| (self.current)(addr))
    }

    /// Read the one or two words that hold the `n <= 8` bytes at `vaddr`.
    fn read(&mut self, vaddr: u64, n: u64) {
        for addr in ((vaddr & !7)..vaddr + n).step_by(8) {
            self.ops.push(SparseRamOp::Read { addr, val: self.word(addr) });
        }
    }

    /// Write `bytes` at `dst`, one destination word a lane, each after reading the words of its
    /// source; from the last word down when the source lies below.
    fn copy(&mut self, dst: u64, src: Option<u64>, bytes: &[u8]) {
        let end = dst + bytes.len() as u64;
        let mut words: Vec<u64> = ((dst & !7)..end).step_by(8).collect();
        if src.is_some_and(|s| s < dst) {
            words.reverse();
        }
        for addr in words {
            let (lo, hi) = (addr.max(dst), (addr + 8).min(end));
            if let Some(src) = src {
                self.read(src + (lo - dst), hi - lo);
            }
            let mut word = self.word(addr).to_le_bytes();
            word[(lo - addr) as usize..(hi - addr) as usize]
                .copy_from_slice(&bytes[(lo - dst) as usize..(hi - dst) as usize]);
            let val = u64::from_le_bytes(word);
            self.written.insert(addr, val);
            self.ops.push(SparseRamOp::Write { addr, val });
        }
    }
}

/// The stack, heap and input as aligned 64-bit words, absent words being zero, with the value each
/// touched word had before the run.
#[derive(Clone, Debug)]
pub(super) struct GuestRam {
    pub words: BTreeMap<u64, u64>,
    pub touched: BTreeMap<u64, u64>,
}

impl GuestRam {
    pub fn new(words: BTreeMap<u64, u64>) -> Self {
        Self { words, touched: BTreeMap::new() }
    }

    /// The word at the aligned address `addr`.
    pub fn read_word(&mut self, addr: u64) -> u64 {
        let v = self.words.get(&addr).copied().unwrap_or(0);
        self.touched.entry(addr).or_insert(v);
        v
    }

    /// Set the word at the aligned address `addr`, which has been read.
    pub fn write_word(&mut self, addr: u64, val: u64) {
        debug_assert!(self.touched.contains_key(&addr));
        self.words.insert(addr, val);
    }

    fn read_bytes(&mut self, vaddr: u64, n: u64) -> Vec<u8> {
        let end = vaddr + n;
        let mut out = Vec::with_capacity(n as usize);
        let mut at = vaddr;
        while at < end {
            let k = at & 7;
            let take = (8 - k).min(end - at);
            let word = self.read_word(at & !7).to_le_bytes();
            out.extend_from_slice(&word[k as usize..(k + take) as usize]);
            at += take;
        }
        out
    }

    fn write_bytes(&mut self, vaddr: u64, bytes: &[u8]) {
        let mut at = vaddr;
        let mut rest = bytes;
        while !rest.is_empty() {
            let k = (at & 7) as usize;
            let (now, later) = rest.split_at((8 - k).min(rest.len()));
            let mut word = self.read_word(at & !7).to_le_bytes();
            word[k..k + now.len()].copy_from_slice(now);
            self.write_word(at & !7, u64::from_le_bytes(word));
            at += now.len() as u64;
            rest = later;
        }
    }
}

/// Whether the record is what `sol_create_program_address` or `sol_try_find_program_address` does in a run of `input`, where `curve` tells of each digest, in the order
/// of the trials, whether it is a point (Lean `SbpfAddressRecord.AnswersAddress`). That memory has what the record read, the run's proof says.
pub(super) fn is_derivation(input: &super::SbpfShardInput, r: &super::cpi::SbpfCallRecord, curve: &mut dyn FnMut(&[u8; 32]) -> Option<bool>) -> bool {
    if !super::cpi::asks_address(r.number) {
        return false;
    }
    let (mut cu, mut return_data) = (0, Vec::new());
    let mut ram = GuestRam::new(BTreeMap::new());
    r.reads.iter().filter(|c| c.0 >> 33 != 0).for_each(|(va, bytes)| ram.write_bytes(*va, bytes));
    let mut m = Machine {
        layout: &input.layout,
        cfg: &input.sys,
        rodata: &input.rodata,
        budget: u64::MAX,
        args: r.args,
        cu: &mut cu,
        ram: &mut ram,
        return_data: &mut return_data,
        accesses: Vec::new(),
        curve,
    };
    let Ok(r0) = m.run(r.number) else { return false };
    let side = |w: bool| m.accesses.iter().filter(|a| a.write == w).map(|a| (a.vaddr, a.bytes.clone())).collect::<Vec<_>>();
    // Of a search that finds nothing there is no record.
    (r.number == number::CREATE_PROGRAM_ADDRESS || r0 == 0) && (side(false), side(true), r0) == (r.reads.clone(), r.writes.clone(), r.r0) && cu == r.units
}

fn fault<T>(why: &'static str) -> Result<T, SbpfZkError> {
    Err(SbpfZkError::ExecutionFault(why))
}

/// `max(10, len / 250)`.
pub(super) fn mem_op_cost(len: u64) -> u64 {
    (len / 250).max(10)
}

fn sha256(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

/// Whether 32 bytes decompress to a point of edwards25519 (`curve25519-dalek`, as Agave decides it).
pub(super) fn on_curve(bytes: &[u8; 32]) -> bool {
    CompressedEdwardsY(*bytes).decompress().is_some()
}

/// The state a syscall runs on, after the call instruction's own unit.
pub(super) struct Machine<'a> {
    pub layout: &'a SbpfLayout,
    pub cfg: &'a SbpfSysCfg,
    pub rodata: &'a [u8],
    pub budget: u64,
    /// `r1..r5`.
    pub args: [u64; 5],
    pub cu: &'a mut u64,
    pub ram: &'a mut GuestRam,
    pub return_data: &'a mut Vec<u8>,
    pub accesses: Vec<SbpfSliceAccess>,
    /// Whether a digest is a point of the curve; `None` stops the run.
    pub curve: &'a mut dyn FnMut(&[u8; 32]) -> Option<bool>,
}

impl Machine<'_> {
    /// Run syscall `number` (Lean `builtinSys`) and return the new `r0`.
    pub fn run(&mut self, number: u32) -> Result<u64, SbpfZkError> {
        match number {
            number::ABORT | number::PANIC => fault("the program aborted"),
            number::LOG => self.log_text(),
            number::LOG_64 | number::LOG_COMPUTE_UNITS => self.consume(100).map(|()| 0),
            number::MEMCPY => self.copy(true),
            number::MEMMOVE => self.copy(false),
            number::MEMSET => self.set(),
            number::MEMCMP => self.compare(),
            number::LOG_PUBKEY => self.log_key(),
            number::LOG_DATA => self.log_data(),
            number::GET_STACK_HEIGHT => self.consume(100).map(|()| self.cfg.stack_height),
            number::SET_RETURN_DATA => self.set_return_data(),
            number::GET_RETURN_DATA => self.get_return_data(),
            number::SHA256 => self.hash(),
            number::GET_RENT_SYSVAR => self.typed_sysvar(&SYSVAR_RENT_ID, 17, 24, 124),
            number::GET_CLOCK_SYSVAR => self.typed_sysvar(&SYSVAR_CLOCK_ID, 40, 40, 140),
            number::GET_SYSVAR => self.get_sysvar(),
            number::CREATE_PROGRAM_ADDRESS => self.create_program_address(),
            number::TRY_FIND_PROGRAM_ADDRESS => self.find_program_address(),
            _ => fault("unknown syscall"),
        }
    }

    /// A recorded call (Lean `recordSys`).
    pub fn recorded(&mut self, number: u32, r: &super::cpi::SbpfCallRecord) -> Result<u64, SbpfZkError> {
        if (r.number, r.args, r.spent) != (number, self.args, *self.cu) {
            return fault("a call record of another call");
        }
        for (va, bytes) in &r.reads {
            if self.read_slice(*va, bytes.len() as u64)? != *bytes {
                return fault("memory is not what a call record read");
            }
        }
        self.consume(r.units)?;
        for (va, bytes) in &r.writes {
            self.write_slice(*va, bytes)?;
        }
        Ok(r.r0)
    }

    // --- units and slices ---------------------------------------------------------------------

    fn consume(&mut self, cost: u64) -> Result<(), SbpfZkError> {
        match self.cu.checked_add(cost) {
            Some(cu) if cu <= self.budget => {
                *self.cu = cu;
                Ok(())
            }
            _ => fault("out of compute units in a syscall"),
        }
    }

    fn read_slice(&mut self, vaddr: u64, n: u64) -> Result<Vec<u8>, SbpfZkError> {
        if n == 0 {
            return Ok(Vec::new());
        }
        let bytes = if self.layout.in_ram(vaddr, n) {
            self.ram.read_bytes(vaddr, n)
        } else if let Some(off) = self.layout.ro_offset(vaddr, n, self.rodata.len()) {
            self.rodata[off..off + n as usize].to_vec()
        } else {
            return fault("syscall reads outside mapped memory");
        };
        self.accesses.push(SbpfSliceAccess { write: false, vaddr, bytes: bytes.clone() });
        Ok(bytes)
    }

    fn can_write(&self, vaddr: u64, n: u64) -> bool {
        n == 0 || self.layout.in_ram(vaddr, n)
    }

    fn write_slice(&mut self, vaddr: u64, bytes: &[u8]) -> Result<(), SbpfZkError> {
        if bytes.is_empty() {
            return Ok(());
        }
        if !self.can_write(vaddr, bytes.len() as u64) {
            return fault("syscall writes outside the stack, heap and input");
        }
        self.ram.write_bytes(vaddr, bytes);
        self.accesses.push(SbpfSliceAccess { write: true, vaddr, bytes: bytes.to_vec() });
        Ok(())
    }

    /// The offset of `n` writable bytes at `vaddr` in their region's storage.
    fn ram_offset(&self, vaddr: u64, n: u64) -> Option<u64> {
        if !self.layout.in_ram(vaddr, n) {
            return None;
        }
        Some(match vaddr >> 32 {
            2 => {
                let off = vaddr - SBPF_MM_STACK_START;
                if self.layout.gaps {
                    off / SBPF_FRAME_SIZE / 2 * SBPF_FRAME_SIZE + off % SBPF_FRAME_SIZE
                } else {
                    off
                }
            }
            3 => vaddr - SBPF_MM_HEAP_START,
            _ => vaddr - SBPF_MM_INPUT_START,
        })
    }

    /// Whether the host address of the `n` bytes at `vaddr` is a multiple of `align` (at most 16).
    fn host_aligned(&self, vaddr: u64, n: u64, align: u64) -> bool {
        if !self.cfg.check_aligned || n == 0 {
            return true;
        }
        let host = match self.ram_offset(vaddr, n) {
            Some(off) if vaddr >> 32 == 4 => self.cfg.input_host_base % 16 + off,
            Some(off) => off,
            None if self.layout.ro_offset(vaddr, n, self.rodata.len()).is_some() => {
                vaddr & 0xFFFF_FFFF
            }
            None => 0,
        };
        host % align == 0
    }

    /// The `(address, length)` descriptors of `count` slices at `vaddr`.
    fn slice_descs(&mut self, vaddr: u64, count: u64) -> Result<Vec<(u64, u64)>, SbpfZkError> {
        let bytes = self.read_slice(vaddr, count * 16)?;
        let word = |b: &[u8]| u64::from_le_bytes(b.try_into().expect("eight bytes"));
        Ok(bytes.chunks_exact(16).map(|d| (word(&d[..8]), word(&d[8..]))).collect())
    }

    // --- the syscalls -------------------------------------------------------------------------

    /// `sol_memcpy_`, `sol_memmove_` (`dst, src, n`).
    fn copy(&mut self, no_overlap: bool) -> Result<u64, SbpfZkError> {
        let [dst, src, n, ..] = self.args;
        self.consume(mem_op_cost(n))?;
        if no_overlap && n != 0 && dst.abs_diff(src) < n {
            return fault("sol_memcpy_ ranges overlap");
        }
        let bytes = self.read_slice(src, n)?;
        self.write_slice(dst, &bytes)?;
        Ok(0)
    }

    /// `sol_memset_` (`dst, byte, n`).
    fn set(&mut self) -> Result<u64, SbpfZkError> {
        let [dst, byte, n, ..] = self.args;
        self.consume(mem_op_cost(n))?;
        if !self.can_write(dst, n) {
            return fault("syscall writes outside the stack, heap and input");
        }
        self.write_slice(dst, &vec![byte as u8; n as usize])?;
        Ok(0)
    }

    /// `sol_memcmp_` (`a, b, n, out`): the 32-bit difference of the first bytes that differ.
    fn compare(&mut self) -> Result<u64, SbpfZkError> {
        let [a, b, n, out, _] = self.args;
        self.consume(mem_op_cost(n))?;
        let a = self.read_slice(a, n)?;
        let b = self.read_slice(b, n)?;
        let diff = a
            .iter()
            .zip(&b)
            .find(|(x, y)| x != y)
            .map_or(0, |(&x, &y)| i32::from(x) - i32::from(y));
        self.write_slice(out, &diff.to_le_bytes())?;
        if !self.host_aligned(out, 4, 4) {
            return fault("sol_memcmp_ result pointer is not aligned");
        }
        Ok(0)
    }

    /// `sol_log_` (`text, n`).
    fn log_text(&mut self) -> Result<u64, SbpfZkError> {
        let [text, n, ..] = self.args;
        self.consume(n.max(100))?;
        let bytes = self.read_slice(text, n)?;
        if std::str::from_utf8(&bytes).is_err() {
            return fault("sol_log_ text is not UTF-8");
        }
        Ok(0)
    }

    /// `sol_log_pubkey` (`key`).
    fn log_key(&mut self) -> Result<u64, SbpfZkError> {
        self.consume(100)?;
        self.read_slice(self.args[0], 32)?;
        Ok(0)
    }

    /// `sol_log_data` (`descs, count`).
    fn log_data(&mut self) -> Result<u64, SbpfZkError> {
        let [descs, count, ..] = self.args;
        self.consume(100)?;
        if count > MAX_LOG_DATA_SLICES {
            return fault("sol_log_data takes at most 10,000 slices");
        }
        let slices = self.slice_descs(descs, count)?;
        if !self.host_aligned(descs, count * 16, 8) {
            return fault("slice descriptors are not aligned");
        }
        let cost = slices.iter().try_fold(count * 100, |sum, &(_, len)| sum.checked_add(len));
        let Some(cost) = cost else {
            return fault("sol_log_data lengths overflow");
        };
        self.consume(cost)?;
        for (ptr, len) in slices {
            self.read_slice(ptr, len)?;
        }
        Ok(0)
    }

    /// `sol_set_return_data` (`data, n`).
    fn set_return_data(&mut self) -> Result<u64, SbpfZkError> {
        let [data, n, ..] = self.args;
        self.consume(n / 250 + 100)?;
        if n > MAX_RETURN_DATA {
            return fault("return data is at most 1,024 bytes");
        }
        *self.return_data = self.read_slice(data, n)?;
        Ok(0)
    }

    /// `sol_get_return_data` (`out, n, program out`).
    fn get_return_data(&mut self) -> Result<u64, SbpfZkError> {
        let [out, n, program_out, ..] = self.args;
        self.consume(100)?;
        let avail = self.return_data.len() as u64;
        let len = avail.min(n);
        if len != 0 {
            self.consume((len + 32) / 250)?;
            let data = self.return_data[..len as usize].to_vec();
            self.write_slice(out, &data)?;
            let cfg = self.cfg;
            self.write_slice(program_out, &cfg.program_id)?;
        }
        Ok(avail)
    }

    /// `sol_sha256` (`descs, count, out`).
    fn hash(&mut self) -> Result<u64, SbpfZkError> {
        let [descs, count, out, ..] = self.args;
        if count > MAX_SHA256_SLICES {
            return fault("sol_sha256 takes at most 20,000 slices");
        }
        self.consume(85)?;
        if !self.can_write(out, 32) {
            return fault("syscall writes outside the stack, heap and input");
        }
        let slices = self.slice_descs(descs, count)?;
        if !self.host_aligned(descs, count * 16, 8) {
            return fault("slice descriptors are not aligned");
        }
        let mut parts = Vec::with_capacity(slices.len());
        for (ptr, len) in slices {
            self.consume((len / 2).max(10))?;
            parts.push(self.read_slice(ptr, len)?);
        }
        let digest = sha256(&parts.iter().map(Vec::as_slice).collect::<Vec<_>>());
        self.write_slice(out, &digest)?;
        Ok(0)
    }

    fn sysvar_out_ok(&self, out: u64) -> bool {
        self.cfg.check_aligned && !(self.cfg.param_addr_restrict && out >= SBPF_MM_INPUT_START)
    }

    fn sysvar(&self, id: &[u8]) -> Option<&[u8]> {
        self.cfg.sysvars.iter().find(|(k, _)| k == id).map(|(_, d)| d.as_slice())
    }

    /// `sol_get_clock_sysvar`, `sol_get_rent_sysvar` (`out`): `size` bytes of data padded to `n`.
    fn typed_sysvar(&mut self, id: &[u8; 32], size: usize, n: usize, cost: u64) -> Result<u64, SbpfZkError> {
        let out = self.args[0];
        self.consume(cost)?;
        if !self.sysvar_out_ok(out) || !self.host_aligned(out, n as u64, 8) {
            return fault("sysvar result pointer refused");
        }
        let mut data = match self.sysvar(id) {
            Some(d) if d.len() == size => d.to_vec(),
            _ => return fault("sysvar absent or of the wrong size"),
        };
        data.resize(n, 0);
        self.write_slice(out, &data)?;
        Ok(0)
    }

    /// `sol_get_sysvar` (`id, out, offset, n`).
    fn get_sysvar(&mut self) -> Result<u64, SbpfZkError> {
        let [id, out, offset, n, _] = self.args;
        self.consume(100 + mem_op_cost(n))?;
        if !self.sysvar_out_ok(out) || !self.can_write(out, n) {
            return fault("sysvar result pointer refused");
        }
        let id = self.read_slice(id, 32)?;
        let Some(end) = offset.checked_add(n) else {
            return fault("sol_get_sysvar range overflows");
        };
        let Some(data) = self.sysvar(&id) else {
            return Ok(2);
        };
        if end > data.len() as u64 {
            return Ok(1);
        }
        let part = data[offset as usize..end as usize].to_vec();
        self.write_slice(out, &part)?;
        Ok(0)
    }

    /// The concatenated seeds and the program of a derivation (`descs, count, program`).
    fn pda_inputs(&mut self, max_seeds: u64) -> Result<(Vec<u8>, Vec<u8>), SbpfZkError> {
        let [descs, count, program, ..] = self.args;
        if count != 0 && !self.host_aligned(descs, count.wrapping_mul(16), 8) {
            return fault("slice descriptors are not aligned");
        }
        if count > max_seeds {
            return fault("too many seeds");
        }
        let mut seeds = Vec::new();
        for (ptr, len) in self.slice_descs(descs, count)? {
            if len > 32 {
                return fault("a seed is at most 32 bytes");
            }
            seeds.extend(self.read_slice(ptr, len)?);
        }
        let program = self.read_slice(program, 32)?;
        Ok((seeds, program))
    }

    fn is_point(&mut self, h: &[u8; 32]) -> Result<bool, SbpfZkError> {
        (self.curve)(h).ok_or(SbpfZkError::ExecutionFault("a digest not shown to be a point or none"))
    }

    /// `sol_create_program_address` (`descs, count, program, out`).
    fn create_program_address(&mut self) -> Result<u64, SbpfZkError> {
        let (seeds, program) = self.pda_inputs(16)?;
        self.consume(PDA_UNITS)?;
        let h = sha256(&[&seeds, &program, PDA_MARKER]);
        if self.is_point(&h)? {
            return Ok(1);
        }
        self.write_slice(self.args[3], &h)?;
        Ok(0)
    }

    /// `sol_try_find_program_address` (`descs, count, program, out, bump out`).
    fn find_program_address(&mut self) -> Result<u64, SbpfZkError> {
        let [.., out, bump_out] = self.args;
        let (seeds, program) = self.pda_inputs(15)?;
        let mut found = None;
        for bump in (1..=255u8).rev() {
            let h = sha256(&[&seeds, &[bump], &program, PDA_MARKER]);
            if !self.is_point(&h)? {
                found = Some((bump, h));
                break;
            }
        }
        let Some((bump, h)) = found else {
            self.consume(PDA_UNITS * 256)?;
            return Ok(1);
        };
        self.consume(PDA_UNITS * (256 - u64::from(bump)))?;
        // The reference compares the offsets in the regions' storage, whatever the regions.
        match (self.ram_offset(out, 32), self.ram_offset(bump_out, 1)) {
            (Some(o), Some(b)) if b < o || o + 32 <= b => {}
            _ => return fault("program address and bump outputs refused"),
        }
        self.write_slice(out, &h)?;
        self.write_slice(bump_out, &[bump])?;
        Ok(0)
    }
}
