// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plan-free RV64 proofs. Register the bytes produced by a **trusted** run of
//! `rv-cfg-key ELF DIR` once. A prover supplies only the private `witness.bin`
//! from `rv-cfg-wit`. Neither the image nor a circuit is read from a proof.
//!
//! As with a registered SLCL, the registration boundary matters. The region
//! circuits must implement instruction semantics, enforce Boolean enables,
//! advance each cursor by exactly the number of enabled ports in order, and
//! constrain each masked store, including both halves of a crossing store.
//! Checking a Mosaic digest alone cannot establish any of these properties.
//!
//! All regions, the two directions of the schedule check, I/O, ROM, and the
//! chronological Twist trace share a single slab opening. A hiding application
//! must choose [`RvCfgShape`] before seeing the input and reuse it. Capacities,
//! the PageMap and output (including its length) are public. Different
//! paths can still be distinguished by what the program writes.
//!
//! # Using the book
//!
//! 1. Load `cfg.key` and `cfg.mosvk` with [`RvCfgVerifyingKey::from_bytes`].
//!    Pin [`RvCfgVerifyingKey::vk_digest`] from the trusted registration.
//! 2. Run `rv-cfg-wit ELF KEYDIR INPUT OUTDIR`. Keep `witness.bin` private.
//!    Pass it to [`RvCfgVerifyingKey::prove`] with fresh randomness.
//! 3. Use [`RvCfgVerifyingKey::verify`] with the registered key, public
//!    output bytes, chosen shape and mode, and the proof. No witness,
//!    execution plan or active region list is sent in a hiding proof.

mod plan;
mod proof;

use crate::mosaic_vk::{MosaicVkArtifact, derive_gbf_root_from_bytes, subcube_log_bits};
use crate::twist::mem_port::{MemImage, PageMap};
use crate::{LinkPort, LoadedSlabCircuit};
use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, turboshake256};

pub use proof::RvCfgMode;

type Result<T> = std::result::Result<T, RvCfgError>;

#[derive(Debug, PartialEq, Eq)]
pub enum RvCfgError {
    Key,
    Witness,
    Capacity,
    Transition,
    Memory,
    Io,
    Region(usize),
    Proof,
    Backend(String),
}

fn backend(e: impl std::fmt::Debug) -> RvCfgError {
    RvCfgError::Backend(format!("{e:?}"))
}

const PREFIX: usize = 81;
const STEP: usize = 33;
const CLOCK: usize = 34;
const IN_POS: usize = 35;
const OUT_POS: usize = 36;
const IN_LEN: usize = 38;
const CONT: usize = 39;
const EXIT: usize = 79;
const HALT: usize = 80;

struct Region {
    circuit: LoadedSlabCircuit,
    leader: Option<u64>,
    // text, rom, memory, input, output
    ports: [Vec<LinkPort>; 5],
}

/// The ELF-derived book. Equality is by the registered digest.
pub struct RvCfgVerifyingKey {
    digest: [u8; 32],
    mosaic: [u8; 32],
    elf: [u8; 32],
    entry: u64,
    sp: u64,
    text: Vec<u64>,
    rom: Vec<u64>,
    image: MemImage,
    regions: Vec<Region>,
}

impl PartialEq for RvCfgVerifyingKey {
    fn eq(&self, other: &Self) -> bool {
        self.digest == other.digest
    }
}
impl Eq for RvCfgVerifyingKey {}

/// Public bounds. In hiding mode even unused regions get at least one lane.
/// In transparent mode a zero lane count omits the region altogether.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RvCfgShape {
    /// One power of two per superblock, then one for the fallback.
    pub lanes: Vec<usize>,
    /// Power-of-two capacity in aligned read/write operations.
    pub memory: usize,
    /// Power-of-two capacity in private input bytes.
    pub input: usize,
    /// Public writable pages, independent of which cells a hiding run uses.
    pub pages: PageMap,
}

// The Lean file format mixes u8, u32 and u64, without alignment padding.
struct Cursor<'a>(&'a [u8]);

impl<'a> Cursor<'a> {
    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let (head, tail) = self.0.split_at_checked(n)?;
        self.0 = tail;
        Some(head)
    }

    fn u32(&mut self) -> Option<usize> {
        Some(u32::from_le_bytes(self.take(4)?.try_into().ok()?) as usize)
    }

    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take(8)?.try_into().ok()?))
    }

    fn len(&mut self) -> Option<usize> {
        self.u64()?.try_into().ok()
    }

    fn part(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()?;
        self.take(n)
    }

    fn table(&mut self, width: usize, stride: usize) -> Option<Vec<u64>> {
        let n = self.u32()?;
        let rows = self.take(n.checked_mul(width * 8)?)?;
        let mut t = vec![0; n.max(2).checked_next_power_of_two()?.checked_mul(stride)?];
        for (src, dst) in rows.chunks_exact(width * 8).zip(t.chunks_exact_mut(stride)) {
            dst[0] = 1;
            for (v, x) in words(src).zip(&mut dst[1..]) {
                *x = v;
            }
        }
        Some(t)
    }

    fn ports(&mut self, n: usize, cols: usize, indexed: bool) -> Option<Vec<LinkPort>> {
        let count = self.u32()?;
        if count > self.0.len() / (4 * (1 + cols + usize::from(indexed))) {
            return None;
        }
        let mut word = || self.u32().filter(|&w| w < n);
        (0..count)
            .map(|_| {
                Some(LinkPort {
                    en_word: word()?,
                    addr_word: if indexed { Some(word()?) } else { None },
                    val_words: (0..cols).map(|_| word()).collect::<Option<_>>()?,
                })
            })
            .collect()
    }
}

fn words(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    bytes
        .chunks_exact(8)
        .map(|b| u64::from_le_bytes(b.try_into().expect("word")))
}

impl RvCfgVerifyingKey {
    pub fn from_bytes(key: &[u8], mosvk: &[u8]) -> Result<Self> {
        Self::decode(key, mosvk).ok_or(RvCfgError::Key)
    }

    fn decode(key: &[u8], mosvk: &[u8]) -> Option<Self> {
        let artifact = MosaicVkArtifact::from_mosvk_bytes(mosvk)?;
        if artifact.gbf_structure_root != derive_gbf_root_from_bytes(key) {
            return None;
        }
        let mut c = Cursor(key);
        if c.take(8)? != b"RVCFGK01" {
            return None;
        }
        let elf = c.take(32)?.try_into().ok()?;
        let (entry, sp) = (c.u64()?, c.u64()?);
        let (n, fallback) = (c.u32()?, c.u32()?);
        if n == 0 || fallback != n - 1 || sp != 0x7ff00000 || entry & 1 != 0 {
            return None;
        }
        let text = c.table(7, 8)?;
        let rom = c.table(2, 4)?;
        let image = MemImage::from_params(c.part()?)?;
        if !text.chunks_exact(8).any(|r| r[0] == 1 && r[1] == entry)
            || rom.chunks_exact(4).any(|r| {
                r[0] == 1 && (r[1] & 7 != 0 || image.free(r[1], 8) || image.cell(r[1]) != r[2])
            })
        {
            return None;
        }
        let mut regions = Vec::new();
        for i in 0..n {
            if c.u32()? != i || c.take(1)?[0] != u8::from(i == fallback) {
                return None;
            }
            let pc = c.u64()?;
            let leader = (i != fallback).then_some(pc);
            let _instructions = c.u32()?;
            let bytes = c.part()?;
            if !bytes.starts_with(b"SLBC\x01\0\0\0") {
                return None;
            }
            let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).ok()?;
            let width = circuit.num_words();
            circuit.word_and_mul_rows()?;
            if width < PREFIX
                || width > (1 << 24)
                || circuit.pub_io_len() != 0
                || circuit.word_system().num_rows() == 0
                || !circuit.word_system().eval_check(&vec![0; width])
            {
                return None;
            }
            let ports = [
                c.ports(width, 8, false)?,
                c.ports(width, 3, false)?,
                c.ports(width, 3, true)?,
                c.ports(width, 1, true)?,
                c.ports(width, 1, true)?,
            ];
            regions.push(Region {
                circuit,
                leader,
                ports,
            });
        }
        // Match RvLift.Cfg.staticLayout? exactly. A different descriptor
        // with a correctly recomputed SSQMOSVK1 is still not this book.
        let mut specs: Vec<_> = regions
            .iter()
            .enumerate()
            .map(|(i, r)| (i as u32, subcube_log_bits(r.circuit.num_words())))
            .collect();
        specs.push((n as u32, subcube_log_bits(text.len())));
        specs.push((n as u32 + 1, subcube_log_bits(rom.len())));
        if !c.0.is_empty() || artifact.desc != MosaicSubcubeDesc::pack_layout(&specs) {
            return None;
        }
        let mut digest = [0; 32];
        let mut preimage = Vec::from(*b"RVCFGVK1");
        preimage.extend_from_slice(&artifact.vk);
        turboshake256(&preimage, DOMAIN_IDEAL_ORACLE, &mut digest);
        Some(Self {
            digest,
            mosaic: artifact.vk,
            elf,
            entry,
            sp,
            text,
            rom,
            image,
            regions,
        })
    }

    pub fn vk_digest(&self) -> [u8; 32] {
        self.digest
    }
    pub fn elf_sha256(&self) -> [u8; 32] {
        self.elf
    }
    pub fn region_count(&self) -> usize {
        self.regions.len()
    }

    /// Public page cover, e.g. all aligned cells of the guest stack and heap.
    /// Supply a program-wide address set for hiding proofs.
    pub fn pages(&self, addresses: impl IntoIterator<Item = u64>) -> Result<PageMap> {
        PageMap::covering(addresses, |a, n| self.image.free(a, n)).ok_or(RvCfgError::Memory)
    }

    fn initial(&self) -> [u64; IN_LEN] {
        let mut w = [0; IN_LEN];
        w[0] = 1;
        w[1] = self.entry;
        w[3] = self.sp;
        w
    }
}

// Borrow the large fields. Decode each lane straight into its final slab slot.
struct Witness<'a> {
    steps: usize,
    input: &'a [u8],
    output: &'a [u8],
    mem: &'a [u8],
    lanes: Vec<&'a [u8]>,
}

impl<'a> Witness<'a> {
    fn decode(vk: &RvCfgVerifyingKey, bytes: &'a [u8]) -> Option<Self> {
        let mut c = Cursor(bytes);
        if c.take(8)? != b"RVCFGW01" || c.take(32)? != vk.mosaic {
            return None;
        }
        let (steps, ops, nin) = (c.len()?, c.len()?, c.len()?);
        let input = c.take(nin)?;
        let nout = c.len()?;
        let output = c.take(nout)?;
        if c.len()? != ops {
            return None;
        }
        let mem = c.take(ops.checked_mul(24)?)?;
        if c.u32()? != vk.region_count() {
            return None;
        }
        let mut lanes = Vec::new();
        let mut count = 0usize;
        for (i, r) in vk.regions.iter().enumerate() {
            if c.u32()? != i || c.u32()? != r.circuit.num_words() {
                return None;
            }
            let active = c.u32()?;
            count = count.checked_add(active)?;
            lanes.push(c.take(active.checked_mul(8 * r.circuit.num_words())?)?);
        }
        (steps > 0 && count == steps && c.0.is_empty()).then_some(Self {
            steps,
            input,
            output,
            mem,
            lanes,
        })
    }
}

impl RvCfgVerifyingKey {
    /// Exact ragged capacities for a run that may disclose its shape.
    /// Do not use this as a hiding policy.
    pub fn transparent_shape(&self, witness: &[u8]) -> Result<RvCfgShape> {
        let w = Witness::decode(self, witness).ok_or(RvCfgError::Witness)?;
        let lanes = self
            .regions
            .iter()
            .zip(&w.lanes)
            .map(|(r, b)| {
                let n = b.len() / (8 * r.circuit.num_words());
                if n == 0 { 0 } else { n.next_power_of_two() }
            })
            .collect();
        let pages = self.pages(words(w.mem).step_by(3).chain([self.sp - 8]))?;
        Ok(RvCfgShape {
            lanes,
            memory: (w.mem.len() / 24).max(2).next_power_of_two(),
            input: w.input.len().max(2).next_power_of_two(),
            pages,
        })
    }
}
