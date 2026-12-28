// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registered regional SLBCs with an ordered continuation and virtual words.
//!
//! SKWMOSK1 contains the circuits, schema, segment owners and all port indices.
//! SKWMOSW1 contains the key digest and chronological (region, direct words)
//! records only. The witness is private prover input. Registration must pin the
//! key derived by a trusted compiler. The execution checker below materializes
//! the owner tables, checks the SLBCs, and packs one Mosaic table. For a book
//! whose regions only compute and read the registered tables,
//! [`prove_skew_mosaic_book`] turns the checked witness into a proof and
//! [`verify_skew_mosaic_book`] is its receiver. For public runs of direct
//! word-AND books, [`prove_public_hotwire_book`] and [`verify_hotwire_book`] share
//! one chronological state table and take exact public region counts.
//!
//! Integers, indices and vector lengths use the slab wire's LE u64, tags use one word as well.
//! Memory keys are aligned byte addresses. An absent cell reads as zero.

use crate::mosaic_vk::derive_gbf_root_from_bytes;
use crate::virtual_mosaic::{Owner, Segment, VirtualLayout};
use crate::{
    BinaryRouterCo, Claim, Layout, LinkHost, LinkPort, LinkTarget, LoadedSlabCircuit, PointerLinkCo, Routing, SegId,
    Selector, TargetPart,
};
use dsig_binfield::ChallengeField;
use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_binfield::wire::{Reader, Writer};
use std::collections::BTreeMap;

mod hotwire;
pub use hotwire::{HotwireBook, HotwireClaims, HotwirePlan, HotwireProof, prove_public_hotwire_book, verify_hotwire_book};

pub const KEY_MAGIC: &[u8; 8] = b"SKWMOSK1";
pub const WITNESS_MAGIC: &[u8; 8] = b"SKWMOSW1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum Tier {
    Fast,
    Base,
    Fallback,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum SpanKind {
    Copy,
    Fill,
    Compare,
    Initial,
    Final,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Port {
    /// Row index, then one output per registered table column.
    Read {
        text: bool,
        index: usize,
        outputs: Vec<usize>,
    },
    /// Aligned read followed by XOR with the direct increment (zero for a load).
    Cell { address: usize, old: usize, inc: usize },
    /// The three low address bits select the byte. Width is a four-way one-hot word.
    Store {
        address: usize,
        old: usize,
        inc: usize,
        src: usize,
        width: usize,
    },
    /// Selector is two one-hot fields packed in the lower and upper halves of a u32.
    Shift {
        narrow: bool,
        src: usize,
        selector: usize,
        out: usize,
    },
    /// `base` is a byte address wire. `other` is a source address for copy/compare,
    /// a byte for fill, or the first of n consecutive data wires for a window.
    /// Only comparison has a result wire.
    Span {
        kind: SpanKind,
        base: usize,
        other: usize,
        n: usize,
        result: Option<usize>,
    },
    Call {
        tag: u64,
        args: Vec<usize>,
        results: Vec<usize>,
    },
}

pub struct Region {
    pub tier: Tier,
    pub circuit: LoadedSlabCircuit,
    pub segments: Vec<Segment>,
    pub active: usize,
    pub continues: usize,
    pub entry: Vec<usize>,
    pub exit: Vec<usize>,
    /// Data dependencies follow this order. Each virtual word has exactly one producer.
    pub ports: Vec<Port>,
}

pub struct SkewMosaicBook {
    pub continuation_arity: usize,
    pub pc: usize,
    pub clock: usize,
    pub text: Vec<Vec<u64>>,
    pub rodata: Vec<Vec<u64>>,
    /// Nondecreasing tier, with one fallback at the end.
    pub regions: Vec<Region>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum Error {
    Key,
    Shape,
    Witness,
    Link,
    Tier,
    Clock,
    Memory,
    Read,
    Router,
    Tape,
    Circuit,
    Capacity,
    /// A port kind that [`prove_skew_mosaic_book`] does not carry.
    Port,
    Proof,
    Backend(String),
}

type Result<T> = std::result::Result<T, Error>;
pub type Memory = BTreeMap<u64, u64>;

mod proof;
pub use proof::{SkewMode, SkewShape, prove_skew_mosaic_book, verify_skew_mosaic_book};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CallRecord {
    pub tag: u64,
    pub args: Vec<u64>,
    pub results: Vec<u64>,
}

pub struct Statement {
    pub entry: Vec<u64>,
    pub exit: Vec<u64>,
    pub initial: Memory,
    pub final_memory: Memory,
    /// Externally authenticated records in program order.
    pub tape: Vec<CallRecord>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    pub region: usize,
    pub direct: Vec<u64>,
}

pub struct PackedBook {
    pub memory: Vec<MemBatch>,
    pub descriptor: MosaicSubcubeDesc,
    /// Global slot ID to (region, direct segment) in regional packing order.
    pub slots: Vec<(usize, usize)>,
    pub words: Vec<u64>,
    pub region_layouts: Vec<VirtualLayout>,
    pub active: Vec<usize>,
    /// Logical lanes for the row and owner provers, never part of the committed table.
    pub logical: Vec<Vec<u64>>,
}

impl PackedBook {
    /// Rebase a regional direct opening (including inputs returned by owner
    /// arguments) to the shared G. Reject points outside the registered slots.
    pub fn lift_direct<E: ChallengeField>(&self, region: usize, (mut z, y): Claim<E>) -> Result<Claim<E>> {
        let local = self.region_layouts.get(region).ok_or(Error::Shape)?.descriptor();
        if z.len() != local.total_vars as usize {
            return Err(Error::Shape);
        }
        let slot = local
            .slots
            .iter()
            .find(|slot| z[slot.log_size as usize..] == slot.suffix_point::<E>(local.total_vars))
            .ok_or(Error::Shape)?;
        let id = self
            .slots
            .iter()
            .position(|&p| p == (region, slot.table_id as usize))
            .ok_or(Error::Shape)?;
        let global = self.descriptor.find_slot(id as u32).ok_or(Error::Shape)?;
        if global.log_size != slot.log_size {
            return Err(Error::Shape);
        }
        z.truncate(slot.log_size as usize);
        z.extend(global.suffix_point::<E>(self.descriptor.total_vars));
        Ok((z, y))
    }
}

fn indices(w: &mut Writer, a: &[usize]) {
    w.count(a.len());
    for &i in a {
        w.count(i);
    }
}

fn read_indices(r: &mut Reader<'_>) -> Option<Vec<usize>> {
    (0..r.count_within(usize::MAX, 8)?).map(|_| r.count()).collect()
}

fn read_table(r: &mut Reader<'_>) -> Option<Vec<Vec<u64>>> {
    (0..r.count_within(usize::MAX, 8)?)
        .map(|_| (0..r.count_within(usize::MAX, 8)?).map(|_| r.word()).collect())
        .collect()
}

impl Port {
    fn write(&self, w: &mut Writer) {
        match self {
            Self::Read { text, index, outputs } => {
                w.flag(if *text { 0 } else { 1 });
                w.count(*index);
                indices(w, outputs);
            }
            Self::Cell { address, old, inc } => {
                w.flag(2);
                for x in [address, old, inc] {
                    w.count(*x);
                }
            }
            Self::Store {
                address,
                old,
                inc,
                src,
                width,
            } => {
                w.flag(3);
                for x in [address, old, inc, src, width] {
                    w.count(*x);
                }
            }
            Self::Shift {
                narrow,
                src,
                selector,
                out,
            } => {
                w.flag(if *narrow { 4 } else { 5 });
                for x in [src, selector, out] {
                    w.count(*x);
                }
            }
            Self::Span {
                kind,
                base,
                other,
                n,
                result,
            } => {
                w.flag(6 + *kind as u8);
                for x in [base, other, n] {
                    w.count(*x);
                }
                if let Some(x) = result {
                    w.count(*x);
                }
            }
            Self::Call { tag, args, results } => {
                w.flag(11);
                w.word(*tag);
                indices(w, args);
                indices(w, results);
            }
        }
    }

    fn read(r: &mut Reader<'_>) -> Option<Self> {
        Some(match r.flag()? {
            k @ 0..=1 => Self::Read {
                text: k == 0,
                index: r.count()?,
                outputs: read_indices(r)?,
            },
            2 => Self::Cell {
                address: r.count()?,
                old: r.count()?,
                inc: r.count()?,
            },
            3 => Self::Store {
                address: r.count()?,
                old: r.count()?,
                inc: r.count()?,
                src: r.count()?,
                width: r.count()?,
            },
            k @ 4..=5 => Self::Shift {
                narrow: k == 4,
                src: r.count()?,
                selector: r.count()?,
                out: r.count()?,
            },
            k @ 6..=10 => Self::Span {
                kind: [
                    SpanKind::Copy,
                    SpanKind::Fill,
                    SpanKind::Compare,
                    SpanKind::Initial,
                    SpanKind::Final,
                ][(k - 6) as usize],
                base: r.count()?,
                other: r.count()?,
                n: r.count()?,
                result: if k == 8 { Some(r.count()?) } else { None },
            },
            11 => Self::Call {
                tag: r.word()?,
                args: read_indices(r)?,
                results: read_indices(r)?,
            },
            _ => return None,
        })
    }
}

fn port_output(l: &VirtualLayout, ready: &mut [bool], i: usize, expected: Owner) -> Result<()> {
    if ready.get(i) != Some(&false) || l.owner(i) != Some(expected) {
        return Err(Error::Shape);
    }
    ready[i] = true;
    Ok(())
}

impl Region {
    fn layout(&self, book: &SkewMosaicBook, lanes: usize) -> Result<VirtualLayout> {
        let l = VirtualLayout::new(self.segments.clone(), lanes).map_err(|_| Error::Shape)?;
        let n = self.circuit.num_words();
        if n == 0
            || n.checked_next_power_of_two() != Some(l.width())
            || self.circuit.pub_io_len() != 0
            || !self.circuit.source_bytes().starts_with(b"SLBC")
            || self.entry.len() != book.continuation_arity
            || self.exit.len() != book.continuation_arity
            || self
                .entry
                .iter()
                .chain(&self.exit)
                .chain([&self.active, &self.continues])
                .any(|&i| i >= n)
            || (n..l.width()).any(|i| l.owner(i) != Some(Owner::Padding))
        {
            return Err(Error::Shape);
        }
        let mut ready: Vec<_> = (0..n)
            .map(|i| matches!(l.owner(i), Some(Owner::Direct | Owner::Padding)))
            .collect();
        for port in &self.ports {
            let input = |i: usize| {
                if ready.get(i) == Some(&true) {
                    Ok(())
                } else {
                    Err(Error::Shape)
                }
            };
            match port {
                Port::Read { text, index, outputs } => {
                    input(*index)?;
                    let table = if *text { &book.text } else { &book.rodata };
                    if outputs.is_empty() || table.is_empty() || table.iter().any(|row| row.len() != outputs.len()) {
                        return Err(Error::Shape);
                    }
                    for &i in outputs {
                        port_output(&l, &mut ready, i, Owner::Shout)?;
                    }
                }
                Port::Cell { address, old, inc } | Port::Store { address, old, inc, .. } => {
                    input(*address)?;
                    input(*inc)?;
                    if l.owner(*inc) != Some(Owner::Direct) {
                        return Err(Error::Shape);
                    }
                    if let Port::Store { src, width, .. } = port {
                        input(*src)?;
                        input(*width)?;
                    }
                    port_output(&l, &mut ready, *old, Owner::Twist)?;
                }
                Port::Shift { src, selector, out, .. } => {
                    input(*src)?;
                    input(*selector)?;
                    port_output(&l, &mut ready, *out, Owner::Router)?;
                }
                Port::Span {
                    kind,
                    base,
                    other,
                    n: count,
                    result,
                } => {
                    input(*base)?;
                    if *count == 0 || *count > 1 << 24 || (*kind == SpanKind::Compare) != result.is_some() {
                        return Err(Error::Shape);
                    }
                    if let Some(i) = result {
                        input(*i)?;
                    }
                    if matches!(kind, SpanKind::Initial | SpanKind::Final) {
                        let end = other.checked_add(*count).filter(|&x| x <= n).ok_or(Error::Shape)?;
                        for i in *other..end {
                            input(i)?;
                        }
                    } else {
                        input(*other)?;
                    }
                }
                Port::Call { args, results, .. } => {
                    for &i in args.iter().chain(results) {
                        input(i)?;
                    }
                }
            }
        }
        if ready.contains(&false) {
            return Err(Error::Shape);
        }
        Ok(l)
    }
}

impl SkewMosaicBook {
    fn validate(&self) -> Result<Vec<VirtualLayout>> {
        if self.pc >= self.continuation_arity
            || self.clock >= self.continuation_arity
            || self.pc == self.clock
            || self.regions.last().map(|r| r.tier) != Some(Tier::Fallback)
            || self
                .regions
                .windows(2)
                .any(|p| p[0].tier > p[1].tier || p[0].tier == Tier::Fallback)
        {
            return Err(Error::Key);
        }
        self.regions.iter().map(|r| r.layout(self, 1)).collect()
    }

    pub fn key_bytes(&self) -> Result<Vec<u8>> {
        self.validate()?;
        let mut w = Writer::new();
        w.tag(KEY_MAGIC);
        for i in [self.continuation_arity, self.pc, self.clock] {
            w.count(i);
        }
        for table in [&self.text, &self.rodata] {
            w.count(table.len());
            for row in table {
                w.count(row.len());
                for &x in row {
                    w.word(x);
                }
            }
        }
        w.count(self.regions.len());
        for r in &self.regions {
            w.flag(r.tier as u8);
            let bytes = r.circuit.source_bytes();
            w.count(bytes.len());
            w.part(bytes);
            w.count(r.segments.len());
            for s in &r.segments {
                w.count(s.words);
                w.flag(s.owner as u8);
            }
            w.count(r.active);
            w.count(r.continues);
            indices(&mut w, &r.entry);
            indices(&mut w, &r.exit);
            w.count(r.ports.len());
            for p in &r.ports {
                p.write(&mut w);
            }
        }
        Ok(w.finish())
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        r.tag(KEY_MAGIC)?;
        let (continuation_arity, pc, clock) = (r.count()?, r.count()?, r.count()?);
        let (text, rodata) = (read_table(&mut r)?, read_table(&mut r)?);
        let mut regions = Vec::new();
        for _ in 0..r.count_within(usize::MAX, 49)? {
            let tier = *[Tier::Fast, Tier::Base, Tier::Fallback].get(r.flag()? as usize)?;
            let n = r.count_within(usize::MAX, 1)?;
            let circuit = LoadedSlabCircuit::from_slbc_bytes(r.part(n)?).ok()?;
            let mut segments = Vec::new();
            for _ in 0..r.count_within(usize::MAX, 16)? {
                let words = r.count()?;
                let owner = *[Owner::Direct, Owner::Twist, Owner::Shout, Owner::Router, Owner::Padding]
                    .get(r.flag()? as usize)?;
                segments.push(Segment { words, owner });
            }
            let (active, continues) = (r.count()?, r.count()?);
            let (entry, exit) = (read_indices(&mut r)?, read_indices(&mut r)?);
            let ports = (0..r.count_within(usize::MAX, 24)?)
                .map(|_| Port::read(&mut r))
                .collect::<Option<_>>()?;
            regions.push(Region {
                tier,
                circuit,
                segments,
                active,
                continues,
                entry,
                exit,
                ports,
            });
        }
        r.finish()?;
        let b = Self {
            continuation_arity,
            pc,
            clock,
            text,
            rodata,
            regions,
        };
        b.validate().ok()?;
        Some(b)
    }

    pub fn digest(&self) -> Result<[u8; 32]> {
        Ok(derive_gbf_root_from_bytes(&self.key_bytes()?))
    }

    pub fn witness_bytes(&self, steps: &[Step]) -> Result<Vec<u8>> {
        let mut w = Writer::new();
        w.tag(WITNESS_MAGIC);
        w.part(&self.digest()?);
        w.count(steps.len());
        for step in steps {
            let r = self.regions.get(step.region).ok_or(Error::Witness)?;
            let n: usize = r
                .segments
                .iter()
                .filter(|s| s.owner == Owner::Direct)
                .map(|s| s.words)
                .sum();
            if step.direct.len() != n {
                return Err(Error::Witness);
            }
            w.count(step.region);
            for &v in &step.direct {
                w.word(v);
            }
        }
        Ok(w.finish())
    }

    /// Build the reductions in port order from registered wire numbers.
    /// The returned word is a shift result or the increment also owed to Twist.
    /// Project the resulting logical inputs through the regional VirtualLayout.
    pub fn routers(&self, region: usize, lanes: usize) -> Result<Vec<(usize, BinaryRouterCo)>> {
        let reg = self.regions.get(region).ok_or(Error::Shape)?;
        let l = reg.layout(self, lanes)?;
        let mut out = Vec::new();
        for port in &reg.ports {
            let (routing, output, sources, selectors) = match *port {
                Port::Shift {
                    narrow,
                    src,
                    selector,
                    out,
                } => (
                    if narrow { Routing::Shift32 } else { Routing::Shift64 },
                    out,
                    vec![src],
                    vec![
                        Selector::OneHot {
                            at: 64 * selector,
                            vars: 4,
                        },
                        Selector::OneHot {
                            at: 64 * selector + 16,
                            vars: if narrow { 3 } else { 4 },
                        },
                    ],
                ),
                Port::Store {
                    address,
                    old,
                    inc,
                    src,
                    width,
                } => (
                    Routing::Store64,
                    inc,
                    vec![old, src],
                    vec![
                        Selector::OneHot {
                            at: 64 * width,
                            vars: 2,
                        },
                        Selector::Bit { at: 64 * address },
                        Selector::Bit { at: 64 * address + 1 },
                        Selector::Bit { at: 64 * address + 2 },
                    ],
                ),
                _ => continue,
            };
            let co = BinaryRouterCo::new(l.logical(), l.host(), routing, output, sources, selectors)
                .map_err(|_| Error::Router)?;
            out.push((output, co));
        }
        Ok(out)
    }

    /// PointerLink geometry for an already allocated host and pointer segment per region.
    /// Include the enable column so an inactive padded target can never satisfy a live edge.
    pub fn continuation_link(&self, layout: &Layout, hosts: &[(SegId, SegId, usize)]) -> Result<PointerLinkCo> {
        self.validate()?;
        if hosts.len() != self.regions.len() {
            return Err(Error::Shape);
        }
        let mut parts = Vec::new();
        let mut links = Vec::new();
        for (r, &(seg, ptr_seg, lane_vars)) in self.regions.iter().zip(hosts) {
            let stride_vars = 6 + r.circuit.num_words().next_power_of_two().trailing_zeros() as usize;
            if seg.0 >= layout.segments().len()
                || ptr_seg.0 >= layout.segments().len()
                || lane_vars > 24
                || layout.segment(seg).vars != stride_vars + lane_vars
            {
                return Err(Error::Shape);
            }
            parts.push(TargetPart {
                seg,
                entry_vars: lane_vars,
                slot_vars: stride_vars,
                columns: std::iter::once(r.active)
                    .chain(r.entry.iter().copied())
                    .map(|i| 64 * i)
                    .collect(),
            });
            links.push(LinkHost {
                seg,
                lane_vars,
                stride_vars,
                ptr_seg,
                ports: vec![LinkPort {
                    en_word: r.continues,
                    addr_word: None,
                    val_words: std::iter::once(r.continues).chain(r.exit.iter().copied()).collect(),
                }],
            });
        }
        PointerLinkCo::new(layout, LinkTarget { parts, indexed: false }, links)
            .map(PointerLinkCo::shared_batches)
            .map_err(|_| Error::Link)
    }
}

fn cell(mem: &Memory, key: u64) -> u64 {
    mem.get(&key).copied().unwrap_or(0)
}

fn range(addr: u64, count: usize) -> Result<std::ops::Range<u64>> {
    if addr & 7 != 0 {
        return Err(Error::Memory);
    }
    Ok(addr..addr.checked_add(count as u64 * 8).ok_or(Error::Memory)?)
}

fn digit(word: u64, n: usize) -> Result<usize> {
    if !word.is_power_of_two() || word.trailing_zeros() as usize >= n {
        return Err(Error::Router);
    }
    Ok(word.trailing_zeros() as usize)
}

fn tuple(w: &[u64], ids: &[usize]) -> Vec<u64> {
    ids.iter().map(|&i| w[i]).collect()
}

/// Each range has one base address and a contiguous sequence of transitions.
/// A compare or copy produces two ranges, with source reads first.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemBatch {
    pub base: u64,
    pub cells: Vec<(u64, u64)>,
}

struct Execution<'a> {
    statement: &'a Statement,
    memory: Memory,
    batches: Vec<MemBatch>,
    cursor: usize,
}

impl Execution<'_> {
    fn access(&mut self, start: u64, n: usize, mut write: impl FnMut(usize, u64) -> u64) -> Result<()> {
        let mut cells = Vec::new();
        for (i, key) in range(start, n)?.step_by(8).enumerate() {
            let old = cell(&self.memory, key);
            let new = write(i, old);
            if new != old {
                self.memory.insert(key, new);
            }
            cells.push((old, new));
        }
        self.batches.push(MemBatch { base: start, cells });
        Ok(())
    }

    fn apply(&mut self, book: &SkewMosaicBook, w: &mut [u64], p: &Port) -> Result<()> {
        match *p {
            Port::Read {
                text,
                index,
                ref outputs,
            } => {
                let table = if text { &book.text } else { &book.rodata };
                let row = table
                    .get(usize::try_from(w[index]).map_err(|_| Error::Read)?)
                    .ok_or(Error::Read)?;
                for (&i, &v) in outputs.iter().zip(row) {
                    w[i] = v;
                }
            }
            Port::Cell { address, old, inc } | Port::Store { address, old, inc, .. } => {
                let a = w[address];
                let key = a & !7;
                let x = cell(&self.memory, key);
                if let Port::Store { src, width, .. } = *p {
                    let log = digit(w[width], 4)?;
                    let offset = (a & 7) as usize;
                    if offset + (1 << log) > 8
                        || w[inc] != Routing::Store64.apply(&[x, w[src]], Routing::store(log, offset))
                    {
                        return Err(Error::Router);
                    }
                } else if a != key {
                    return Err(Error::Memory);
                }
                w[old] = x;
                self.access(key, 1, |_, v| v ^ w[inc])?;
            }
            Port::Shift {
                narrow,
                src,
                selector,
                out,
            } => {
                let q = w[selector];
                let h = digit(q & 0xffff, 16)? + 16 * digit(q >> 16, if narrow { 8 } else { 16 })?;
                w[out] = (if narrow { Routing::Shift32 } else { Routing::Shift64 }).apply(&[w[src]], h);
            }
            Port::Span {
                kind,
                base,
                other,
                n,
                result,
            } => {
                let a = w[base];
                let dst = range(a, n)?;
                match kind {
                    SpanKind::Initial | SpanKind::Final => {
                        let mem = if kind == SpanKind::Initial {
                            &self.statement.initial
                        } else {
                            &self.statement.final_memory
                        };
                        for (i, k) in dst.step_by(8).enumerate() {
                            if w[other + i] != cell(mem, k) {
                                return Err(Error::Memory);
                            }
                        }
                    }
                    SpanKind::Fill => {
                        let v = u8::try_from(w[other]).map_err(|_| Error::Memory)?;
                        self.access(a, n, |_, _| u64::from_le_bytes([v; 8]))?;
                    }
                    SpanKind::Copy | SpanKind::Compare => {
                        let b = w[other];
                        let src = range(b, n)?;
                        if kind == SpanKind::Copy && a < src.end && b < dst.end {
                            return Err(Error::Memory);
                        }
                        self.access(b, n, |_, v| v)?;
                        if kind == SpanKind::Compare {
                            let cmp = dst
                                .step_by(8)
                                .flat_map(|k| cell(&self.memory, k).to_le_bytes())
                                .cmp(src.step_by(8).flat_map(|k| cell(&self.memory, k).to_le_bytes()));
                            let value = match cmp {
                                std::cmp::Ordering::Less => u64::MAX,
                                std::cmp::Ordering::Equal => 0,
                                std::cmp::Ordering::Greater => 1,
                            };
                            if w[result.ok_or(Error::Shape)?] != value {
                                return Err(Error::Memory);
                            }
                            self.access(a, n, |_, x| x)?;
                        } else {
                            let values: Vec<_> = src.step_by(8).map(|k| cell(&self.memory, k)).collect();
                            self.access(a, n, |i, _| values[i])?;
                        }
                    }
                }
            }
            Port::Call {
                tag,
                ref args,
                ref results,
            } => {
                let record = CallRecord {
                    tag,
                    args: tuple(w, args),
                    results: tuple(w, results),
                };
                if self.statement.tape.get(self.cursor) != Some(&record) {
                    return Err(Error::Tape);
                }
                self.cursor += 1;
            }
        }
        Ok(())
    }
}

struct CheckedTrace {
    digest: [u8; 32],
    memory: Vec<MemBatch>,
    region_layouts: Vec<VirtualLayout>,
    active: Vec<usize>,
    logical: Vec<Vec<u64>>,
}

impl SkewMosaicBook {
    // Both packers consume exactly the same checked lanes. Record the private
    // ordering only when the destination uses cycle pointers.
    fn check_trace(
        &self,
        statement: &Statement,
        bytes: &[u8],
        mut on_step: impl FnMut(usize, usize),
    ) -> Result<CheckedTrace> {
        let one = self.validate()?;
        let mut r = Reader::new(bytes);
        r.tag(WITNESS_MAGIC).ok_or(Error::Witness)?;
        let digest = self.digest()?;
        if r.part(32) != Some(digest.as_slice()) {
            return Err(Error::Key);
        }
        if statement.entry.len() != self.continuation_arity || statement.exit.len() != self.continuation_arity {
            return Err(Error::Link);
        }
        if statement
            .initial
            .keys()
            .chain(statement.final_memory.keys())
            .any(|k| k & 7 != 0)
        {
            return Err(Error::Memory);
        }
        let mut exec = Execution {
            statement,
            memory: statement.initial.clone(),
            cursor: 0,
            batches: Vec::new(),
        };
        let mut expected = statement.entry.clone();
        let mut tier = Tier::Fast;
        let n = r
            .count_within(usize::MAX, 16)
            .filter(|&n| n > 0)
            .ok_or(Error::Witness)?;
        let mut logical = vec![Vec::new(); self.regions.len()];
        let mut active = vec![0usize; self.regions.len()];
        let mut used = 0usize;
        for j in 0..n {
            let idx = r.count().ok_or(Error::Witness)?;
            let reg = self.regions.get(idx).ok_or(Error::Witness)?;
            if reg.tier < tier {
                return Err(Error::Tier);
            }
            tier = reg.tier;
            let width = one[idx].width();
            used = used
                .checked_add(width)
                .filter(|&v| v <= 1 << 24)
                .ok_or(Error::Capacity)?;
            let mut lane = vec![0; width];
            let mut start = 0;
            for s in &reg.segments {
                if s.owner == Owner::Direct {
                    for x in &mut lane[start..start + s.words] {
                        *x = r.word().ok_or(Error::Witness)?;
                    }
                }
                start += s.words;
            }
            for p in &reg.ports {
                exec.apply(self, &mut lane, p)?;
            }
            if lane[reg.active] != 1
                || lane[reg.continues] != u64::from(j + 1 < n)
                || tuple(&lane, &reg.entry) != expected
            {
                return Err(Error::Link);
            }
            let output = tuple(&lane, &reg.exit);
            if output[self.clock] <= expected[self.clock] {
                return Err(Error::Clock);
            }
            expected = output;
            reg.circuit
                .check_witness(&[], &lane[..reg.circuit.num_words()])
                .map_err(|_| Error::Circuit)?;
            logical[idx].extend(lane);
            on_step(idx, j);
            active[idx] += 1;
        }
        r.finish().ok_or(Error::Witness)?;
        if expected != statement.exit {
            return Err(Error::Link);
        }
        if exec.cursor != statement.tape.len() {
            return Err(Error::Tape);
        }
        if exec
            .memory
            .keys()
            .chain(statement.final_memory.keys())
            .any(|&k| cell(&exec.memory, k) != cell(&statement.final_memory, k))
        {
            return Err(Error::Memory);
        }

        let mut region_layouts = Vec::new();
        let mut total = 0usize;
        for (idx, reg) in self.regions.iter().enumerate() {
            let l = reg.layout(self, active[idx].max(1).next_power_of_two())?;
            total = total
                .checked_add(l.logical().words())
                .filter(|&v| v <= 1 << 24)
                .ok_or(Error::Capacity)?;
            // The row argument sees inactive lanes as well. If there are any,
            // check their common zero witness once, including unused regions.
            if active[idx] < l.lanes() {
                reg.circuit
                    .check_witness(&[], &vec![0; reg.circuit.num_words()])
                    .map_err(|_| Error::Circuit)?;
            }
            logical[idx].resize(l.logical().words(), 0);
            region_layouts.push(l);
        }
        Ok(CheckedTrace {
            digest,
            memory: exec.batches,
            region_layouts,
            active,
            logical,
        })
    }

    /// Check a chronological private witness against independent boundary data.
    /// No circuit, owner assignment, or external result comes from the witness.
    pub fn prepare(&self, statement: &Statement, bytes: &[u8]) -> Result<PackedBook> {
        let CheckedTrace {
            memory,
            region_layouts,
            active,
            logical,
            ..
        } = self.check_trace(statement, bytes, |_, _| {})?;
        let mut slots = Vec::new();
        let mut specs = Vec::new();
        let mut packed = Vec::new();
        for (idx, l) in region_layouts.iter().enumerate() {
            packed.push(l.pack(&logical[idx]).map_err(|_| Error::Shape)?);
            for slot in &l.descriptor().slots {
                specs.push((slots.len() as u32, slot.log_size));
                slots.push((idx, slot.table_id as usize));
            }
        }
        let mut descriptor = MosaicSubcubeDesc::pack_layout(&specs);
        descriptor.total_vars = descriptor.total_vars.max(crate::layout::MIN_TABLE_VARS as u32);
        if !descriptor.valid() {
            return Err(Error::Capacity);
        }
        let mut words = vec![0; 1 << (descriptor.total_vars - 6)];
        for slot in &descriptor.slots {
            let (i, id) = slots[slot.table_id as usize];
            let from = region_layouts[i]
                .descriptor()
                .find_slot(id as u32)
                .ok_or(Error::Shape)?
                .base_offset as usize
                / 64;
            let to = slot.base_offset as usize / 64;
            let len = slot.size() / 64;
            words[to..to + len].copy_from_slice(&packed[i][from..from + len]);
        }
        Ok(PackedBook {
            descriptor,
            slots,
            words,
            region_layouts,
            active,
            logical,
            memory,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bits, CoProver, CoVerifier};
    use dsig_binfield::{BinTranscript, poly::mle_eval_bits};
    use dsig_field::rng::XofRng;

    fn region(tier: Tier) -> Region {
        let mut b = b"SLBC".to_vec();
        for n in [1u32, 16, 0, 1, 0, 0, 0] {
            b.extend(n.to_le_bytes());
        }
        // The result is masked by a read-only word.
        for i in [12u32, 15, 7] {
            b.extend(0u64.to_le_bytes());
            b.extend(1u32.to_le_bytes());
            b.extend(i.to_le_bytes());
            b.extend([0, 0]);
        }
        let seg = |words, owner| Segment { words, owner };
        Region {
            tier,
            circuit: LoadedSlabCircuit::from_slbc_bytes(&b).unwrap(),
            segments: vec![
                seg(8, Owner::Direct),
                seg(4, Owner::Direct),
                seg(2, Owner::Shout),
                seg(1, Owner::Twist),
                seg(1, Owner::Router),
            ],
            active: 0,
            continues: 1,
            entry: vec![2, 3, 4],
            exit: vec![5, 6, 7],
            ports: vec![
                Port::Read {
                    text: false,
                    index: 10,
                    outputs: vec![12],
                },
                Port::Read {
                    text: true,
                    index: 10,
                    outputs: vec![13],
                },
                Port::Shift {
                    narrow: true,
                    src: 4,
                    selector: 13,
                    out: 15,
                },
                Port::Store {
                    address: 8,
                    old: 14,
                    inc: 9,
                    src: 15,
                    width: 11,
                },
                Port::Call {
                    tag: 77,
                    args: vec![14, 15],
                    results: vec![7],
                },
            ],
        }
    }

    fn fixture() -> (SkewMosaicBook, Statement, Vec<Step>) {
        let b = SkewMosaicBook {
            continuation_arity: 3,
            pc: 0,
            clock: 1,
            text: vec![vec![0x10002]],
            rodata: vec![vec![u64::MAX]],
            regions: vec![region(Tier::Fast), region(Tier::Base), region(Tier::Fallback)],
        };
        let mut steps = Vec::new();
        let mut tape = Vec::new();
        let mut old = 0;
        for i in 0..3u64 {
            let x = 1 << i;
            let y = 2 * x;
            let new = y << 8;
            steps.push(Step {
                region: i as usize,
                direct: vec![
                    1,
                    u64::from(i < 2),
                    10 + i,
                    i,
                    x,
                    11 + i,
                    i + 1,
                    y,
                    0x101,
                    old ^ new,
                    0,
                    1,
                ],
            });
            tape.push(CallRecord {
                tag: 77,
                args: vec![old, y],
                results: vec![y],
            });
            old = new;
        }
        let s = Statement {
            entry: vec![10, 0, 1],
            exit: vec![13, 3, 8],
            initial: Memory::new(),
            final_memory: Memory::from([(0x100, 0x800)]),
            tape,
        };
        (b, s, steps)
    }

    #[test]
    fn heterogeneous_book_and_pointer_link() {
        let (mut b, s, steps) = fixture();
        // A different physical order in the middle region has the same semantic tuple.
        b.regions[1].entry.swap(0, 1);
        let mut steps = steps;
        steps[1].direct.swap(2, 3);
        let key = b.key_bytes().unwrap();
        assert_eq!(&key[..8], b"SKWMOSK1");
        let b = SkewMosaicBook::from_bytes(&key).unwrap();
        assert_eq!(b.key_bytes().unwrap(), key);
        let wit = b.witness_bytes(&steps).unwrap();
        assert_eq!(&wit[..8], b"SKWMOSW1");
        assert_eq!(wit.len(), 48 + 3 * (8 + 12 * 8));
        let pack = b.prepare(&s, &wit).unwrap();
        assert_eq!(pack.active, vec![1, 1, 1]);
        assert_eq!(pack.memory[1].cells, vec![(0x200, 0x400)]);
        assert!(pack.descriptor.valid());
        assert_eq!(pack.slots.len(), 6);
        for slot in &pack.descriptor.slots {
            let (i, segment) = pack.slots[slot.table_id as usize];
            let start = slot.base_offset as usize / 64;
            let len = slot.size() / 64;
            assert_eq!(
                &pack.words[start..start + len],
                &steps[i].direct[segment * 8..segment * 8 + len]
            );
        }
        // Split the W claim for each region and open every direct
        // contribution on the single global bit table.
        let mut tr = BinTranscript::new(b"skew-mosaic-lift");
        for (i, l) in pack.region_layouts.iter().enumerate() {
            let mut z = tr.challenge_fields::<dsig_binfield::BinExt>(10);
            z.resize(l.logical().bit_vars(), dsig_binfield::BinExt::ZERO);
            let vals = l.values(&pack.logical[i], &z).unwrap();
            let y = mle_eval_bits(&pack.logical[i], &z);
            let pending = l.split(&(z, y), &vals, &mut tr).unwrap();
            let mut seen = 0;
            for item in pending.0 {
                if item.owner == Owner::Direct {
                    let (p, value) = pack.lift_direct(i, item.claim).unwrap();
                    assert_eq!(mle_eval_bits(&pack.words, &p), value);
                    seen += 1;
                }
            }
            assert_eq!(seen, 2);
            let bad = tr.challenge_fields::<dsig_binfield::BinExt>(l.packed().bit_vars());
            assert_eq!(pack.lift_direct(i, (bad, y)), Err(Error::Shape));
        }
        let layout = Layout::new(&[("a", 10), ("b", 10), ("c", 10), ("pa", 6), ("pb", 6), ("pc", 6)]).unwrap();
        let link = b
            .continuation_link(
                &layout,
                &[
                    (SegId(0), SegId(3), 0),
                    (SegId(1), SegId(4), 0),
                    (SegId(2), SegId(5), 0),
                ],
            )
            .unwrap();
        let mut data = vec![0; layout.words()];
        for i in 0..3 {
            data[layout.word_range(SegId(i))].copy_from_slice(&pack.logical[i][..16]);
        }
        link.fill_pointers(&layout, &mut data);
        let tx = || BinTranscript::new(b"continuations");
        let (proof, claims) = link
            .prove(
                &Bits {
                    layout: &layout,
                    words: &data,
                },
                &mut XofRng::from_seed([8; 32]),
                &mut tx(),
            )
            .unwrap();
        assert_eq!(claims, link.verify(&layout, &proof, &mut tx()).unwrap());
        for (p, y) in claims {
            assert_eq!(y, mle_eval_bits(&data, &p));
        }
    }

    #[test]
    fn registered_shift_and_store_reduce_to_region_inputs() {
        let (b, s, steps) = fixture();
        let pack = b.prepare(&s, &b.witness_bytes(&steps).unwrap()).unwrap();
        let l = &pack.region_layouts[1];
        let words = &pack.logical[1];
        let bits = Bits {
            layout: l.logical(),
            words,
        };
        let routers = b.routers(1, l.lanes()).unwrap();
        assert_eq!(routers.iter().map(|r| r.0).collect::<Vec<_>>(), [15, 9]);
        let tx = || BinTranscript::new(b"regional-routing");
        for (word, co) in routers {
            let z = tx().challenge_fields::<dsig_binfield::BinExt>(6);
            let y = mle_eval_bits(&words[word..=word], &z);
            let claim = (z, y);
            let (proof, inputs) = co.prove_at(&bits, &claim, &mut tx()).unwrap();
            assert_eq!(co.verify_at(l.logical(), &claim, &proof, &mut tx()).unwrap(), inputs);
            for (p, value) in inputs {
                assert_eq!(mle_eval_bits(words, &p), value);
                let item = l.project((p, value)).unwrap();
                if item.owner == Owner::Direct {
                    let (z, y) = pack.lift_direct(1, item.claim).unwrap();
                    assert_eq!(mle_eval_bits(&pack.words, &z), y);
                }
            }
        }
    }

    #[test]
    fn wrong_handover_tape_increment_and_key_are_refused() {
        let (mut b, mut s, steps) = fixture();
        let key = b.key_bytes().unwrap();
        let wit = b.witness_bytes(&steps).unwrap();
        for len in [0, 7, 8, key.len() - 1] {
            assert!(SkewMosaicBook::from_bytes(&key[..len]).is_none());
        }
        assert!(SkewMosaicBook::from_bytes(&[key.as_slice(), &[0]].concat()).is_none());
        assert!(b.prepare(&s, &wit[..wit.len() - 1]).is_err());
        assert!(b.prepare(&s, &[wit.as_slice(), &[0]].concat()).is_err());
        for (wire, x, err) in [
            (2, 123, Error::Link),
            (6, 0, Error::Clock),
            (9, 0, Error::Router),
            (11, 3, Error::Router),
            (8, 0x107, Error::Router),
        ] {
            let mut bad = steps.clone();
            bad[1].direct[wire] = x;
            if wire == 8 {
                bad[1].direct[11] = 2;
            }
            assert_eq!(b.prepare(&s, &b.witness_bytes(&bad).unwrap()).err(), Some(err));
        }
        let mut bad = steps.clone();
        bad[0].region = 1;
        bad[1].region = 0;
        assert_eq!(b.prepare(&s, &b.witness_bytes(&bad).unwrap()).err(), Some(Error::Tier));
        s.tape.swap(0, 1);
        assert_eq!(b.prepare(&s, &wit).err(), Some(Error::Tape));
        s.tape.swap(0, 1);
        b.rodata[0][0] = 0;
        assert_eq!(b.prepare(&s, &wit).err(), Some(Error::Key));
        assert_eq!(
            b.prepare(&s, &b.witness_bytes(&steps).unwrap()).err(),
            Some(Error::Circuit)
        );
        b.regions[0].ports.swap(1, 2);
        assert_eq!(b.key_bytes(), Err(Error::Shape));
    }

    #[test]
    fn hotwire_routes_aliased_ports_and_preserves_external_owners() {
        let (mut book, mut s, steps) = fixture();
        // The same clock wire is also used by a second logical coordinate.
        // The router output is the next value of the existing data coordinate.
        book.continuation_arity += 1;
        for region in &mut book.regions {
            region.entry.push(3);
            region.exit.push(6);
            region.exit[2] = 15;
        }
        s.entry.push(0);
        s.exit.push(3);
        let bytes = book.witness_bytes(&steps).unwrap();
        let hot = book.prepare_hotwire(&s, &bytes, 3).unwrap();
        let plan = book.hotwire_plan(&s, 3, &[1, 1, 1]).unwrap();
        assert!(book.hotwire_plan(&s, 4, &[1, 1, 1]).is_err());
        let mut reader = BinTranscript::new(b"skew-queries");
        let queries: Vec<_> = hot
            .logical
            .iter()
            .enumerate()
            .map(|(i, row)| {
                let mut z = reader.challenge_exts(10);
                z.resize(row.len().ilog2() as usize + 6, dsig_binfield::BinExt::ZERO);
                let y = mle_eval_bits(row, &z);
                (i, (z, y))
            })
            .collect();
        let tx = || BinTranscript::new(b"skew-alias");
        let (proof, claims) = hot.prove_links(&queries, &[], &mut tx()).unwrap();
        assert_eq!(claims, plan.verify_links(&queries, &[], &proof, &mut tx()).unwrap());
        for (z, y) in claims.table {
            assert_eq!(mle_eval_bits(&hot.words, &z), y);
        }
        // Three owners per region, plus the aliased router output.
        assert_eq!(claims.owners.len(), 12);
        for (i, item) in claims.owners {
            let col = match item.segment {
                2 => 12..14,
                3 => 14..15,
                4 => 15..16,
                _ => panic!("unexpected owner"),
            };
            assert_eq!(mle_eval_bits(&hot.logical[i][col], &item.claim.0), item.claim.1);
        }
        let mut bad = queries;
        bad[1].1.1 += dsig_binfield::BinExt::ONE;
        assert!(plan.verify_links(&bad, &[], &proof, &mut tx()).is_err());
    }

    #[test]
    fn hotwire_opens_one_base_per_span_and_one_shared_continuation() {
        use crate::hotwire_link::BlockRead;
        use crate::{SlabProver, SlabVerifier};
        use dsig_binfield::{BinExt, BinTarget, Destination};
        let (mut book, mut s, _) = fixture();
        book.regions.drain(..2);
        let reg = &mut book.regions[0];
        reg.segments = vec![Segment {
            words: 16,
            owner: Owner::Direct,
        }];
        reg.ports = vec![
            Port::Span {
                kind: SpanKind::Fill,
                base: 8,
                other: 10,
                n: 2,
                result: None,
            },
            Port::Span {
                kind: SpanKind::Copy,
                base: 9,
                other: 8,
                n: 2,
                result: None,
            },
            Port::Span {
                kind: SpanKind::Compare,
                base: 8,
                other: 9,
                n: 2,
                result: Some(11),
            },
        ];
        let step = Step {
            region: 0,
            direct: vec![1, 0, 10, 0, 1, 13, 3, 0, 120, 256, 0xaa, 0, 0, 0, 0, 0],
        };
        s.tape.clear();
        s.exit[2] = 0;
        s.final_memory = [120, 128, 256, 264].map(|k| (k, 0xaaaaaaaaaaaaaaaa)).into();
        let hot = book
            .prepare_hotwire(&s, &book.witness_bytes(&[step]).unwrap(), 1)
            .unwrap();
        let plan = book.hotwire_plan(&s, 1, &[1]).unwrap();
        // Five ranges, two words each. The first range crosses from digit 15 to 0.
        assert_eq!(hot.memory.len(), 5);
        assert_eq!(plan.layout.segment_data_bits(SegId(2)), 5 * 4 * 64);
        let mut address = vec![BinExt::ZERO; 61];
        address[4] = BinExt::ONE;
        let shifted = [BlockRead::Shifted {
            offset: 1,
            address,
            claim: (vec![BinExt::ZERO; 3], BinExt::ONE),
        }];
        let mut z = BinTranscript::new(b"skew-spans").challenge_exts(10);
        z.resize(hot.logical[0].len().ilog2() as usize + 6, BinExt::ZERO);
        let queries = [(0, (z.clone(), mle_eval_bits(&hot.logical[0], &z)))];
        let (target, dest) = (BinTarget::Everyday80, Destination::Offchain);
        let tx = || BinTranscript::new(b"skew-spans-opening");
        let key = book.digest().unwrap();
        let mut t = tx();
        let mut sp =
            SlabProver::commit(hot.plan.layout.clone(), hot.words.clone(), target, dest, &key, &mut t).unwrap();
        let (proof, claims) = hot.prove_links(&queries, &shifted, &mut t).unwrap();
        assert!(claims.owners.is_empty());
        sp.push_claims(claims.table, &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        let mut t = tx();
        let mut sv = SlabVerifier::new(plan.layout.clone(), &opening.commitment, target, dest, &key, &mut t).unwrap();
        let claims = plan.verify_links(&queries, &shifted, &proof, &mut t).unwrap();
        assert!(claims.owners.is_empty());
        sv.push_claims(claims.table, &mut t).unwrap();
        sv.finish(&opening, &mut t).unwrap();
    }

    #[test]
    fn spans_check_initial_copy_fill_compare_and_final() {
        let (mut b, mut s, _) = fixture();
        b.regions.drain(..2);
        let reg = &mut b.regions[0];
        reg.segments = vec![Segment {
            words: 16,
            owner: Owner::Direct,
        }];
        let span = |kind, base, other, result| Port::Span {
            kind,
            base,
            other,
            n: 2,
            result,
        };
        reg.ports = vec![
            span(SpanKind::Initial, 8, 12, None),
            span(SpanKind::Fill, 8, 10, None),
            span(SpanKind::Copy, 9, 8, None),
            span(SpanKind::Compare, 8, 9, Some(11)),
            span(SpanKind::Final, 9, 13, None),
        ];
        let x = 0xaaaaaaaaaaaaaaaa;
        let mut step = Step {
            region: 0,
            direct: vec![1, 0, 10, 0, 1, 13, 3, 0, 16, 32, 0xaa, 0, 0, x, x, 0],
        };
        s.initial.insert(24, x);
        s.final_memory = Memory::from([(16, x), (24, x), (32, x), (40, x)]);
        s.tape.clear();
        s.exit[2] = 0;
        let run = |step: &Step| b.prepare(&s, &b.witness_bytes(std::slice::from_ref(step)).unwrap());
        assert_eq!(run(&step).unwrap().memory.len(), 5);
        step.direct[11] = 1;
        assert_eq!(run(&step).err(), Some(Error::Memory));
        step.direct[11] = 0;
        step.direct[9] = 24;
        assert_eq!(run(&step).err(), Some(Error::Memory));
    }
}
