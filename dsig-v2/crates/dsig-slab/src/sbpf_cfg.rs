// SPDX-License-Identifier: AGPL-3.0-or-later
//! A registered sBPF CFG. Load the output of a trusted solana-cfg-key
//! once, pin its Mosaic VK, and use the same receiver for every invocation.
//! Only the prover consumes SBPCFGW1. Neither circuits nor the schedule
//! come from the proof.
//!
//! The registration boundary includes the Lean decoder, instruction and
//! syscall semantics, the relation of byte accesses to aligned effects,
//! zeroing of disabled lanes, and the step and cursor increments. A digest
//! authenticates those bytes, it cannot certify an arbitrary replacement.
//! Public inputs are the mapped slices, the call tape and the limits in
//! SbpfCfgShape. For hiding, choose one cover before seeing private runs.

pub mod execwit;
mod plan;
mod proof;
mod span;
pub mod trjitt_batch;

use crate::LoadedSlabCircuit;
use crate::cfg_slab::Result;
pub use crate::cfg_slab::{CfgError as SbpfCfgError, CfgMode as SbpfCfgMode};
use crate::mosaic_vk::{
    MosaicVkArtifact, derive_gbf_root_from_bytes, derive_mosaic_vk, subcube_log_bits,
};
use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};
use std::collections::{BTreeMap, BTreeSet};

const STACK: u64 = 2 << 32;
const HEAP: u64 = 3 << 32;
const INPUT: u64 = 4 << 32;
const STACK_SIZE: u64 = 64 * 4096;
const MAX: usize = 1 << 24;
const STEP: usize = 1;
const MEM: usize = 2;
const CALL: usize = 3;
const MODE: usize = 4;
const PC: usize = 5;
const DEPTH: usize = 6;
const CU: usize = 7;
const R0: usize = 8;
const STATE: usize = 19;

type State = [usize; STATE];
type Image = BTreeMap<u64, [u64; 2]>;
struct Region {
    kind: usize,
    pc: u64,
    circuit: LoadedSlabCircuit,
    entry: State,
    next: State,
    text: Vec<[usize; 3]>,
    ro: Vec<[usize; 3]>,
    // Stack, heap, input and span all consume the same chronological tape.
    ram: [Vec<[usize; 5]>; 4],
    calls: Vec<[usize; 10]>,
    accesses: Vec<[usize; 4]>,
    halt: usize,
    exit: usize,
}

/// Public addresses eligible for immutable lookups. The receiver always
/// takes the values from its own authenticated registration.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct SbpfReadCover {
    pub slots: BTreeSet<u64>,
    pub rodata: BTreeSet<u64>,
}

pub struct SbpfCfgVerifyingKey {
    reads: Option<SbpfReadCover>,
    bytes: Vec<u8>,
    artifact: MosaicVkArtifact,
    elf: [u8; 32],
    version: usize,
    entry: u64,
    code: Vec<u64>,
    ro_addr: u64,
    ro: Vec<u64>,
    regions: Vec<Region>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MappedRegion {
    pub va: u64,
    pub writable: bool,
    pub before: Vec<u8>,
    pub after: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallRecord {
    pub key: u64,
    pub args: [u64; 5],
    pub result: u64,
    pub cost: u64,
    pub reads: Vec<(u64, Vec<u8>)>,
    pub writes: Vec<(u64, Vec<u8>)>,
}

impl CallRecord {
    fn header(&self) -> [u64; 8] {
        let [a, b, c, d, e] = self.args;
        [self.key, a, b, c, d, e, self.result, self.cost]
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfStatement {
    pub budget: u64,
    pub cu_used: u64,
    pub exit_code: u64,
    pub heap_size: u64,
    pub initial_r2: u64,
    pub ix_data: Vec<u8>,
    pub accounts: Vec<MappedRegion>,
    pub calls: Vec<CallRecord>,
}

/// Candidate byte accesses (VA, byte count, is write) and aligned cells.
/// The verifier intersects the policy with the invocation's actual mappings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SbpfCfgShape {
    pub lanes: Vec<usize>,
    pub memory: usize,
    pub accesses: BTreeSet<(u64, u64, bool)>,
    pub cells: BTreeSet<u64>,
}

struct Cursor<'a>(&'a [u8]);
impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (a, b) = self.0.split_at_checked(n)?;
        self.0 = b;
        Some(a)
    }
    fn count(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }
    fn word(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }
    fn blob(&mut self) -> Option<&'a [u8]> {
        let n = self.count()?;
        self.take(n)
    }
    fn index(&mut self, n: usize) -> Option<usize> {
        self.count().filter(|&v| v < n)
    }
    fn ports<const N: usize>(&mut self, n: usize) -> Option<Vec<[usize; N]>> {
        let k = self.count()?;
        if k > self.0.len() / (4 * N) {
            return None;
        }
        (0..k)
            .map(|_| {
                let mut p = [0; N];
                for v in &mut p {
                    *v = self.index(n)?;
                }
                Some(p)
            })
            .collect()
    }
    fn chunks(&mut self) -> Option<Vec<(u64, Vec<u8>)>> {
        let mut c = Cursor(self.blob()?);
        let mut chunks = vec![];
        for _ in 0..c.count()? {
            let va = c.word()?;
            let b = c.blob()?;
            if b.is_empty() {
                return None;
            }
            va.checked_add(b.len() as u64)?;
            chunks.push((va, b.to_vec()));
        }
        c.0.is_empty().then_some(chunks)
    }
}
fn words(b: &[u8]) -> impl Iterator<Item = u64> + '_ {
    b.chunks_exact(8)
        .map(|x| u64::from_le_bytes(x.try_into().unwrap()))
}
fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut out = [0; 32];
    turboshake256(bytes, DOMAIN_IDEAL_ORACLE, &mut out);
    out
}
fn capacity(n: usize) -> usize {
    n.max(2).next_power_of_two()
}

impl SbpfCfgVerifyingKey {
    /// Register a trusted SBPCFGK1. The descriptor is determined entirely
    /// by the ordered SLBCs and the two immutable lookup tables.
    pub fn register(bytes: &[u8]) -> Result<Self> {
        Self::decode(bytes).ok_or(SbpfCfgError::Key)
    }
    pub fn from_bytes(bytes: &[u8], mosvk: &[u8]) -> Result<Self> {
        let key = Self::register(bytes)?;
        if key.artifact.to_mosvk_bytes() != mosvk {
            return Err(SbpfCfgError::Key);
        }
        Ok(key)
    }
    pub fn mosvk(&self) -> Vec<u8> {
        self.artifact.to_mosvk_bytes()
    }
    pub fn vk_digest(&self) -> [u8; 32] {
        self.artifact.vk
    }
    /// Restrict the immutable tables without changing the key. Both peers
    /// must agree on the cover. Choose it before proving private executions.
    pub fn restrict_reads(&mut self, reads: SbpfReadCover) -> Result<()> {
        if reads.slots.iter().any(|&x| x >= self.code.len() as u64)
            || reads.rodata.iter().any(|&a| {
                a % 8 != 0 || a < self.ro_addr || a - self.ro_addr >= 8 * self.ro.len() as u64
            })
        {
            return Err(SbpfCfgError::Capacity);
        }
        self.reads = Some(reads);
        Ok(())
    }
    pub fn region_count(&self) -> usize {
        self.regions.len()
    }
    fn decode(bytes: &[u8]) -> Option<Self> {
        let mut c = Cursor(bytes);
        if c.take(8)? != b"SBPCFGK1" {
            return None;
        }
        let elf = c.blob()?;
        let version = c.index(4)?;
        if !elf.starts_with(b"\x7fELF\x02\x01")
            || elf.get(48..52)? != (version as u32).to_le_bytes()
            || c.count()? != 1
        {
            return None;
        }
        let entry = c.word()?;
        let count = c.count()?;
        if count > MAX / 4 || entry >= count as u64 {
            return None;
        }
        let code = words(c.take(8 * count)?).collect::<Vec<_>>();
        let ro_addr = c.word()?;
        let data = c.blob()?;
        if data.len() > MAX * 2
            || ro_addr & 7 != 0
            || ro_addr.checked_add(data.len() as u64)? > STACK
        {
            return None;
        }
        let ro = data
            .chunks(8)
            .map(|b| {
                let mut x = [0; 8];
                x[..b.len()].copy_from_slice(b);
                u64::from_le_bytes(x)
            })
            .collect::<Vec<_>>();
        let n = c.count()?;
        if n == 0 || n > MAX {
            return None;
        }
        let mut regions = vec![];
        let mut specs = vec![];
        for id in 0..n {
            if c.count()? != id {
                return None;
            }
            let kind = c.index(3)?;
            let pc = c.word()?;
            let _insns = c.count()?;
            if kind != 1 && pc >= count as u64 {
                return None;
            }
            let circuit = LoadedSlabCircuit::from_slbc_bytes(c.blob()?).ok()?;
            let width = circuit.num_words();
            circuit.word_and_mul_rows()?;
            if !(1..=MAX).contains(&width)
                || circuit.pub_io_len() != 0
                || circuit.word_system().num_rows() == 0
                || !circuit.word_system().eval_check(&vec![0; width])
            {
                return None;
            }
            let [input] = <[State; 1]>::try_from(c.ports(width)?).ok()?;
            let [next] = <[State; 1]>::try_from(c.ports(width)?).ok()?;
            let text = c.ports(width)?;
            let ro = c.ports(width)?;
            let ram = [
                c.ports(width)?,
                c.ports(width)?,
                c.ports(width)?,
                c.ports(width)?,
            ];
            let calls = c.ports(width)?;
            let accesses = c.ports(width)?;
            let halt = c.index(width)?;
            let exit = c.index(width)?;
            specs.push((id as u32, subcube_log_bits(width)));
            regions.push(Region {
                circuit,
                kind,
                pc,
                entry: input,
                next,
                text,
                ro,
                ram,
                calls,
                accesses,
                halt,
                exit,
            });
        }
        if !c.0.is_empty() {
            return None;
        }
        for size in [code.len(), ro.len()] {
            specs.push((specs.len() as u32, subcube_log_bits(4 * capacity(size))));
        }
        let desc = MosaicSubcubeDesc::pack_layout(&specs);
        if desc.total_vars > 32
            || desc.slots.last()?.base_offset + (1u64 << desc.slots.last()?.log_size) > 1 << 32
        {
            return None;
        }
        let gbf_structure_root = derive_gbf_root_from_bytes(bytes);
        let artifact = MosaicVkArtifact {
            vk: derive_mosaic_vk(&desc, &gbf_structure_root),
            desc,
            gbf_structure_root,
        };
        Some(Self {
            reads: None,
            bytes: bytes.to_vec(),
            artifact,
            elf: digest(elf),
            entry,
            version,
            regions,
            code,
            ro_addr,
            ro,
        })
    }

    fn initial(&self, s: &SbpfStatement) -> [u64; STATE] {
        let mut w = [0; STATE];
        w[0] = 1;
        w[MODE] = u64::from(
            !self
                .regions
                .iter()
                .any(|r| r.kind == 2 && r.pc == self.entry),
        );
        w[PC] = self.entry;
        w[CU] = s.budget;
        w[R0 + 1] = INPUT;
        w[R0 + 2] = s.initial_r2;
        w[R0 + 10] = STACK
            + if matches!(self.version, 1 | 2) {
                STACK_SIZE
            } else {
                4096
            };
        w
    }
}

struct Witness<'a> {
    public: SbpfStatement,
    ops: &'a [u8],
    groups: Vec<&'a [u8]>,
    steps: usize,
}
impl<'a> Witness<'a> {
    fn decode(vk: &SbpfCfgVerifyingKey, b: &'a [u8]) -> Option<Self> {
        let mut c = Cursor(b);
        if c.take(8)? != b"SBPCFGW1" || c.blob()? != vk.bytes {
            return None;
        }
        let budget = c.word()?;
        let cu_used = c.word()?;
        let exit_code = c.word()?;
        let heap_size = c.word()?;
        let initial_r2 = c.word()?;
        let ix_data = c.blob()?.to_vec();
        let mut accounts = vec![];
        for _ in 0..c.count()? {
            accounts.push(MappedRegion {
                va: c.word()?,
                writable: c.index(2)? == 1,
                before: c.blob()?.to_vec(),
                after: c.blob()?.to_vec(),
            });
        }
        let mut calls = vec![];
        for _ in 0..c.count()? {
            calls.push(CallRecord {
                key: c.word()?,
                args: [c.word()?, c.word()?, c.word()?, c.word()?, c.word()?],
                result: c.word()?,
                cost: c.word()?,
                reads: c.chunks()?,
                writes: c.chunks()?,
            });
        }
        let public = SbpfStatement {
            budget,
            cu_used,
            exit_code,
            heap_size,
            initial_r2,
            ix_data,
            accounts,
            calls,
        };
        let count = c.count()?;
        let ops = c.take(count.checked_mul(24)?)?;
        if c.count()? != vk.region_count() {
            return None;
        }
        let mut groups = vec![];
        let mut steps = 0usize;
        for (id, r) in vk.regions.iter().enumerate() {
            let n = r.circuit.num_words();
            if c.count()? != id || c.count()? != n {
                return None;
            }
            let active = c.count()?;
            steps = steps.checked_add(active)?;
            groups.push(c.take(active.checked_mul(8 * n)?)?);
        }
        (c.0.is_empty() && (1..=MAX).contains(&steps)).then_some(Self {
            public,
            ops,
            groups,
            steps,
        })
    }
}

// Length prefixes include empty vectors and the count of fields whose byte
// widths vary. A tape's read/write split and each chunk boundary are public.
fn number(dst: &mut Vec<u8>, n: usize) {
    dst.extend((n as u64).to_le_bytes());
}
fn part(dst: &mut Vec<u8>, b: &[u8]) {
    number(dst, b.len());
    dst.extend(b);
}
impl SbpfStatement {
    pub fn tape_digest(&self) -> [u8; 32] {
        let mut bytes = b"SBPCALL1".to_vec();
        number(&mut bytes, self.calls.len());
        for call in &self.calls {
            bytes.extend(call.header().into_iter().flat_map(u64::to_le_bytes));
            for chunks in [&call.reads, &call.writes] {
                number(&mut bytes, chunks.len());
                for (va, b) in chunks {
                    bytes.extend(va.to_le_bytes());
                    part(&mut bytes, b);
                }
            }
        }
        digest(&bytes)
    }

    fn statement(
        &self,
        vk: &SbpfCfgVerifyingKey,
        shape: &SbpfCfgShape,
        mode: SbpfCfgMode,
        desc: &MosaicSubcubeDesc,
    ) -> Vec<u8> {
        let mut b = b"SBPCFGST1".to_vec();
        b.extend(vk.vk_digest());
        b.extend(vk.elf);
        b.extend(match mode {
            SbpfCfgMode::Transparent(t) => [0, t.transcript_tag()],
            SbpfCfgMode::Hiding(p) => [1, p.id()],
        });
        number(&mut b, self.accounts.len());
        for a in &self.accounts {
            b.extend(a.va.to_le_bytes());
            b.push(a.writable as u8);
            part(&mut b, &a.before);
            part(&mut b, &a.after);
        }
        part(&mut b, &self.ix_data);
        for v in [
            self.budget,
            self.exit_code,
            self.cu_used,
            self.heap_size,
            self.initial_r2,
        ] {
            b.extend(v.to_le_bytes());
        }
        b.extend(self.tape_digest());
        number(&mut b, shape.lanes.len());
        for &n in &shape.lanes {
            number(&mut b, n);
        }
        number(&mut b, shape.memory);
        number(&mut b, shape.cells.len());
        for a in &shape.cells {
            b.extend(a.to_le_bytes());
        }
        number(&mut b, shape.accesses.len());
        for &(va, n, wr) in &shape.accesses {
            b.extend(va.to_le_bytes());
            b.extend(n.to_le_bytes());
            b.push(wr as u8);
        }
        part(&mut b, &desc.encode_bytes());
        // Tag both alternatives. Even with the same layout, a full-image
        // statement must never be a prefix of a restricted one.
        if let Some(reads) = &vk.reads {
            b.extend(b"SBPREAD1");
            for xs in [&reads.slots, &reads.rodata] {
                number(&mut b, xs.len());
                for &x in xs {
                    b.extend(x.to_le_bytes())
                }
            }
        } else {
            b.extend(b"SBPFULL1");
        }
        b
    }

    // Unaligned starts and ends may share an aligned cell. Merge their
    // disjoint byte masks, and leave every unmapped byte at zero.
    fn image(&self) -> Result<Image> {
        if self.cu_used > self.budget
            || self.budget >= 1 << 63
            || self.heap_size > 1 << 32
            || self.calls.iter().any(|c| c.key > u32::MAX as u64)
        {
            return Err(SbpfCfgError::Io);
        }
        // Detached instruction bytes use the serialized SVM suffix:
        // u64 length, bytes and the program id. Raw standalone guests
        // omit this field and supply all data in the mappings.
        if !self.ix_data.is_empty() {
            let tail = &self.accounts.last().ok_or(SbpfCfgError::Io)?.before;
            let at = tail
                .len()
                .checked_sub(40 + self.ix_data.len())
                .ok_or(SbpfCfgError::Io)?;
            if tail[at..at + 8] != (self.ix_data.len() as u64).to_le_bytes()
                || tail[at + 8..tail.len() - 32] != self.ix_data
            {
                return Err(SbpfCfgError::Io);
            }
        }
        let mut image = BTreeMap::new();
        let mut end = INPUT;
        for a in &self.accounts {
            if a.va < end
                || a.va >= 5 << 32
                || a.before.len() != a.after.len()
                || (!a.writable && a.before != a.after)
                || a.before.len() as u64 > (5 << 32) - a.va
            {
                return Err(SbpfCfgError::Memory);
            }
            end = a.va + a.before.len() as u64;
            for (i, (&b, &c)) in a.before.iter().zip(&a.after).enumerate() {
                let va = a.va + i as u64;
                let cell = image.entry(va & !7).or_insert([0u64; 2]);
                let shift = 8 * (va % 8);
                cell[0] |= u64::from(b) << shift;
                cell[1] |= u64::from(c) << shift;
            }
        }
        Ok(image)
    }

    // image() has checked that mappings are ordered and disjoint. Only the
    // last mapping starting at or before va can cover a nonempty access.
    // The witness and syscall tapes are chronological, so seek per access.
    fn allows(&self, va: u64, n: u64, write: bool) -> bool {
        let i = if va >> 32 == 4 {
            self.accounts.partition_point(|a| a.va <= va)
        } else {
            0
        };
        self.allows_in(va, n, write, self.accounts[..i].last())
    }

    fn allows_in(&self, va: u64, n: u64, write: bool, mapping: Option<&MappedRegion>) -> bool {
        let Some(end) = va.checked_add(n) else {
            return false;
        };
        match va >> 32 {
            2 => end <= STACK + STACK_SIZE,
            3 => end <= HEAP + self.heap_size,
            4 => mapping.is_some_and(|a| {
                va >= a.va && end <= a.va + a.before.len() as u64 && (!write || a.writable)
            }),
            _ => false,
        }
    }

    // The public cover is ordered by address. Advance through each mapping
    // once, even when several lengths and permissions share the same start.
    fn access_rows(&self, shape: &SbpfCfgShape) -> impl Iterator<Item = [u64; 4]> {
        let mut i = 0;
        shape.accesses.iter().filter_map(move |&(va, n, write)| {
            while i < self.accounts.len() && self.accounts[i].va <= va {
                i += 1;
            }
            (matches!(n, 1 | 2 | 4 | 8) && self.allows_in(va, n, write, self.accounts[..i].last()))
                .then_some([1, va, n, write as u64])
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sbpf_cfg_memory_calls_sweep_matches_byte_ranges() {
        let region = |offset: u64, writable, bytes: &[u8]| MappedRegion {
            va: INPUT + offset,
            writable,
            before: bytes.to_vec(),
            after: bytes.to_vec(),
        };
        let mut s = SbpfStatement {
            budget: 10,
            cu_used: 1,
            exit_code: 0,
            heap_size: 12,
            initial_r2: 0,
            ix_data: vec![],
            accounts: vec![
                region(2, false, &[1, 2, 3]),
                region(5, false, &[]),
                region(5, true, &[4, 5, 6, 7]),
                region(11, true, &[8, 9]),
            ],
            calls: vec![],
        };
        s.accounts[2].after[0] = 10;
        let image = s.image().unwrap();
        assert_eq!(image[&INPUT], [0x0605040302010000, 0x06050a0302010000]);
        assert_eq!(image[&(INPUT + 8)], [0x0908000007; 2]);
        let mut shape = SbpfCfgShape {
            lanes: vec![],
            memory: 1,
            accesses: BTreeSet::new(),
            cells: BTreeSet::new(),
        };
        let mut expected = vec![];
        for va in [STACK, STACK + STACK_SIZE - 2, HEAP + 8]
            .into_iter()
            .chain(INPUT..INPUT + 16)
            .chain([u64::MAX])
        {
            for n in [1, 2, 3, 4, 8, u64::MAX] {
                for write in [false, true] {
                    shape.accesses.insert((va, n, write));
                    let allowed = va.checked_add(n).is_some_and(|end| match va >> 32 {
                        2 => end <= STACK + STACK_SIZE,
                        3 => end <= HEAP + s.heap_size,
                        4 => s.accounts.iter().any(|a| {
                            a.va <= va
                                && end <= a.va + a.before.len() as u64
                                && (!write || a.writable)
                        }),
                        _ => false,
                    });
                    assert_eq!(s.allows(va, n, write), allowed);
                    if matches!(n, 1 | 2 | 4 | 8) && allowed {
                        expected.push([1, va, n, write as u64]);
                    }
                }
            }
        }
        assert_eq!(s.access_rows(&shape).collect::<Vec<_>>(), expected);
        s.accounts[2].va -= 1;
        assert!(matches!(s.image(), Err(SbpfCfgError::Memory)));
    }
}
