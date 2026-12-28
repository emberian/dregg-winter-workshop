// SPDX-License-Identifier: AGPL-3.0-or-later
//! Common slab layout and proof framing for registered CFGs and regional
//! books. Each user supplies its own domain, key format and public wiring.
use crate::hidden::{Coprocessor, HiddenProof};
use crate::twist::mem_port::MemPortCo;
use crate::twist::mem_port::MemPortProof;
use crate::zk::PlanChoice;
use crate::{
    IntMulCo, Layout, LinkHost, LinkPort, LinkTarget, PointerLinkCo, RaggedSimdWordAndCo, SegId,
    TargetPart, Wiring,
};
use crate::{
    IntMulProof, PointerLinkProof, RaggedSimdWordAndProof, SlabOpening, SlabProver, SlabVerifier,
    WiringProof, ZkSlabError, ZkSlabOpening, ZkSlabProver, ZkSlabVerifier,
};
use dsig_binfield::mosaic_gbf2::MosaicSubcubeDesc;
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::wire::{Reader, Writer};
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;

pub(crate) type Result<T> = std::result::Result<T, CfgError>;

#[derive(Debug, PartialEq, Eq)]
pub enum CfgError {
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

pub(crate) fn backend(e: impl std::fmt::Debug) -> CfgError {
    CfgError::Backend(format!("{e:?}"))
}

#[derive(Default)]
pub(crate) struct Tables(Vec<(String, usize)>);

fn log(n: usize) -> usize {
    n.trailing_zeros() as usize
}

impl Tables {
    pub(crate) fn add(&mut self, vars: usize) -> SegId {
        let k = self.0.len();
        self.0.push((format!("cfg{k}"), vars));
        SegId(k)
    }

    pub(crate) fn layout(&self) -> Result<(Layout, MosaicSubcubeDesc)> {
        let names: Vec<_> = self.0.iter().map(|(name, k)| (name.as_str(), *k)).collect();
        let layout = Layout::new(&names).map_err(backend)?;
        let sizes: Vec<_> = self
            .0
            .iter()
            .enumerate()
            .map(|(i, (_, k))| (i as u32, *k as u32))
            .collect();
        let desc = MosaicSubcubeDesc::pack_layout(&sizes);
        // The slab and Mosaic both pack largest-first, breaking ties by ID.
        // Check actual offsets before using any suffix selector.
        if layout.bit_vars() > 30
            || desc
                .slots
                .iter()
                .any(|s| layout.segment(SegId(s.table_id as usize)).offset as u64 != s.base_offset)
        {
            return Err(CfgError::Capacity);
        }
        Ok((layout, desc))
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Table {
    pub(crate) id: SegId,
    pub(crate) lanes: usize,
    pub(crate) stride: usize,
}

impl Table {
    pub(crate) fn new(t: &mut Tables, count: usize, width: usize) -> Self {
        let lanes = log(count);
        let stride = 6 + log(width);
        Self {
            id: t.add(lanes + stride),
            lanes,
            stride,
        }
    }

    pub(crate) fn part(self, n: usize) -> TargetPart {
        TargetPart {
            seg: self.id,
            entry_vars: self.lanes,
            slot_vars: self.stride,
            columns: (0..n).map(|i| i * 64).collect(),
        }
    }

    pub(crate) fn target(self, n: usize, indexed: bool) -> LinkTarget {
        LinkTarget {
            parts: vec![self.part(n)],
            indexed,
        }
    }

    pub(crate) fn host(self, t: &mut Tables, ports: Vec<LinkPort>) -> LinkHost {
        let ptr_seg = t.add(6 + self.lanes + log(ports.len().next_power_of_two()));
        LinkHost {
            seg: self.id,
            lane_vars: self.lanes,
            stride_vars: self.stride,
            ptr_seg,
            ports,
        }
    }
}

pub(crate) fn record(en_word: usize, vals: impl IntoIterator<Item = usize>) -> LinkPort {
    LinkPort {
        en_word,
        addr_word: None,
        val_words: vals.into_iter().collect(),
    }
}

pub(crate) struct Book<'a> {
    pub tag: &'static [u8],
    pub magic: &'static [u8; 8],
    pub layout: Layout,
    pub rows: RaggedSimdWordAndCo<'a>,
    pub mul: Vec<IntMulCo>,
    pub links: Vec<PointerLinkCo>,
    /// Absent for a book whose regions touch no memory.
    pub ram: Option<MemPortCo>,
    pub wiring: Wiring,
    pub statement: Vec<u8>,
}

#[derive(Clone, Copy, Debug)]
pub enum CfgMode {
    Hiding(BinZkProfile),
    /// Only for public witnesses. This mode does not hide the execution trace.
    Transparent(BinTarget),
}

const DEST: Destination = Destination::Offchain;

impl CfgMode {
    /// Start the off-chain opening shared by CFGs and public Hotwire runs.
    /// A hiding request must never fall back to this commitment.
    pub(crate) fn commit_public_table(
        self,
        tag: &[u8],
        layout: Layout,
        words: Vec<u64>,
        statement: &[u8],
    ) -> Result<(SlabProver, BinTranscript)> {
        match self {
            CfgMode::Hiding(_) => Err(CfgError::Proof),
            CfgMode::Transparent(target) => {
                let mut t = BinTranscript::new(tag);
                let p = SlabProver::commit(layout, words, target, DEST, statement, &mut t).map_err(backend)?;
                Ok((p, t))
            }
        }
    }
}

// One order for the mask bank, the prover, the wire and the receiver.
// No proof-supplied loop count, segment list or verification key.
macro_rules! sequence {
    ($plan:expr, $visit:ident) => {{
        $visit!(&$plan.rows, RaggedSimdWordAndProof::from_bytes);
        for co in &$plan.mul {
            $visit!(co, IntMulProof::from_bytes);
        }
        for co in &$plan.links {
            $visit!(co, PointerLinkProof::from_bytes_shared);
        }
        if let Some(ram) = &$plan.ram {
            $visit!(ram, MemPortProof::from_bytes);
        }
        $visit!(&$plan.wiring, WiringProof::from_bytes);
    }};
}

fn part(w: &mut Writer, bytes: &[u8]) {
    w.count(bytes.len());
    w.part(bytes);
}

fn frame<'a>(r: &mut Reader<'a>) -> Option<&'a [u8]> {
    let len = r.count()?;
    r.part(len)
}

fn encode(magic: &[u8; 8], opening: &[u8], body: Writer) -> Vec<u8> {
    let mut w = Writer::with_capacity(16 + opening.len() + body.len());
    w.part(magic);
    part(&mut w, opening);
    w.part(&body.finish());
    w.finish()
}

impl Book<'_> {
    fn shapes(&self) -> Vec<Vec<Vec<usize>>> {
        let mut shapes = Vec::new();
        macro_rules! mask {
            ($co:expr, $decode:path) => {
                shapes.push(($co).hidden_shape(&self.layout).mask_shape())
            };
        }
        sequence!(self, mask);
        shapes
    }

    pub(crate) fn prove(
        &self,
        fill: impl Fn(&mut XofRng) -> Result<Vec<u64>>,
        mode: CfgMode,
        rng: &mut XofRng,
    ) -> Result<Vec<u8>> {
        match mode {
            CfgMode::Hiding(profile) => {
                // A retry must replay the same CFG lanes and multiplication masks.
                // The proof itself continues drawing fresh coins on the live stream.
                let table = crate::zk::replay_table(rng, fill)?;
                let shapes = self.shapes();
                for _ in 0..4 {
                    let mut t = BinTranscript::new(self.tag);
                    let mut p = ZkSlabProver::commit_uniform_owned(
                        self.layout.clone(),
                        table(),
                        &table,
                        &shapes,
                        &self.statement,
                        profile,
                        &PlanChoice::Table(DEST),
                        rng,
                        &mut t,
                    )
                    .map_err(backend)?;
                    let mut body = Writer::new();
                    macro_rules! hide {
                        ($co:expr, $decode:path) => {{
                            let proof = p.run_hidden($co, rng, &mut t).map_err(backend)?;
                            proof.write_with(&mut body, &proof.inner().to_bytes());
                        }};
                    }
                    sequence!(self, hide);
                    match p.open_slab(&mut t) {
                        Err(ZkSlabError::GeneralPosition) => continue,
                        Err(e) => return Err(backend(e)),
                        Ok(o) => return Ok(encode(self.magic, &o.to_bytes(), body)),
                    }
                }
                Err(CfgError::Proof)
            }
            CfgMode::Transparent(_) => {
                let (mut p, mut t) = mode.commit_public_table(
                    self.tag, self.layout.clone(), fill(rng)?, &self.statement,
                )?;
                let mut body = Writer::new();
                macro_rules! plain {
                    ($co:expr, $decode:path) => {
                        part(
                            &mut body,
                            &p.run($co, rng, &mut t).map_err(backend)?.to_bytes(),
                        )
                    };
                }
                sequence!(self, plain);
                Ok(encode(
                    self.magic,
                    &p.open_direct(&mut t).map_err(backend)?.to_bytes(),
                    body,
                ))
            }
        }
    }

    pub(crate) fn verify(&self, bytes: &[u8], mode: CfgMode) -> Result<()> {
        let mut r = Reader::new(bytes.strip_prefix(self.magic).ok_or(CfgError::Proof)?);
        let b = frame(&mut r).ok_or(CfgError::Proof)?;
        let mut t = BinTranscript::new(self.tag);
        match mode {
            CfgMode::Hiding(profile) => {
                let opening = ZkSlabOpening::from_bytes(b).ok_or(CfgError::Proof)?;
                let mut v = ZkSlabVerifier::new_for_opening(
                    self.layout.clone(),
                    &self.shapes(),
                    &opening,
                    &self.statement,
                    profile,
                    &PlanChoice::Table(DEST),
                    &mut t,
                )
                .map_err(backend)?;
                macro_rules! hidden {
                    ($co:expr, $decode:path) => {{
                        let proof =
                            HiddenProof::read_with(&mut r, $decode).ok_or(CfgError::Proof)?;
                        v.run_hidden($co, &proof, &mut t).map_err(backend)?;
                    }};
                }
                sequence!(self, hidden);
                r.finish().ok_or(CfgError::Proof)?;
                v.finish_slab(&opening, &mut t).map_err(backend)
            }
            CfgMode::Transparent(target) => {
                let opening = SlabOpening::from_bytes(b).ok_or(CfgError::Proof)?;
                let mut v = SlabVerifier::new(
                    self.layout.clone(),
                    &opening.commitment,
                    target,
                    DEST,
                    &self.statement,
                    &mut t,
                )
                .map_err(backend)?;
                macro_rules! plain {
                    ($co:expr, $decode:path) => {{
                        let proof = frame(&mut r).and_then($decode).ok_or(CfgError::Proof)?;
                        v.run($co, &proof, &mut t).map_err(backend)?;
                    }};
                }
                sequence!(self, plain);
                r.finish().ok_or(CfgError::Proof)?;
                v.finish_direct(&opening, &mut t).map_err(backend)
            }
        }
    }
}
