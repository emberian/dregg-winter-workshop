// SPDX-License-Identifier: AGPL-3.0-or-later
//! Registered `RVCFGK01` RV64IMC guest contracts as recursive `ClosingBook` children.
//!
//! Connects `RvLift.Cfg` (`rv-cfg-key` + `rv-cfg-wit --steps`) and `PanZk.Zkvm.SolanaSquared.RvCfgLeg`
//! (`panzk-verifier-emit --rvcfg-leg` / `--rvcfg-port-leg`) to `ClosingBook` (`ProvenKey` for
//! state-only `<4, 3>`, `ProvenKey::bound_vk()` / lane 18 for custody-port `<4, 17>`).
//!
//! Guest contract I/O layout (little-endian 64-bit words):
//! - State-only (`RvCfgProgram::new`, `StateAbi { nargs: 4, nouts: 3 }`):
//!   - stdin:  `pre[states]` ++ arbitrary `call_args`
//!   - stdout: `post[states]`
//! - Bound custody-port (`RvCfgProgram::with_ports`, `StateAbi { nargs: 4, nouts: 17 }`, lane 18):
//!   - stdin:  `pre[states]` ++ `tx[4], nonce, slot, account[4], instance[4]` ++ `call_args`
//!   - stdout: `post[states]` ++ `[lamports, amount]`
//!
//! All execution steps run in `R_step` (`rv-cfg-wit --steps`), verified inside a fixed 6-region
//! `SemBook` (well inside `root_room()`'s 24-segment limit for any ELF size). Memory consistency
//! (`Arx.PortValid`) is checked deterministically via `(inv, sorted)` bijection + sorted
//! address/time chaining (`RvLift.Cfg.ClosingBridge.portValid_of_inv_sorted`).
//!
//! **Registration trust boundary**: the `SSQMOSVK1` digest commits to the `RVCFGK01` bytes, and
//! `panzk-verifier-emit --rvcfg-{,port-}leg` embeds the key's `text`, `rom`, writable `.data`,
//! and `R_step` tables as given. Registration MUST derive `RVCFGK01` + `SSQMOSVK1` locally from
//! the guest ELF using `rv-cfg-key` (never accept an unverified key paired with an ELF claim).

use std::collections::HashMap;

use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::{
    FUEL, Root, StepError,
    closing::{ProvenKey, ProvenLeg},
    h,
    last_wire::{LastOpening, LastWireProof},
    span::recursive::mosaic::{check_gains, commitment},
};
use crate::verifier_machine::Descriptor;
use dsig_slab::mosaic_vk::MosaicVkArtifact;
use dsig_slab::rv_cfg::RvCfgVerifyingKey;

const TEXT_LEAF_TAG: u64 = 0x5256_5445_5854_3031; // "RVTEXT01"
const ROM_LEAF_TAG: u64 = 0x5256_524F_4D30_3031; // "RVROM001"
const DATA_LEAF_TAG: u64 = 0x5256_4441_5441_3031; // "RVDATA01"

/// Number of context words in guest stdin right after `pre` in bound port mode:
/// `tx[4], nonce, slot, account[4], instance[4]`.
pub const PLACE_WORDS: usize = 14;

fn log2_ceil(n: usize) -> usize {
    let mut p = 1usize;
    let mut k = 0usize;
    while p < n {
        p <<= 1;
        k += 1;
    }
    k
}

fn merkle_depth(n: usize) -> usize {
    log2_ceil(n).max(1)
}

fn text_leaf(r: &[u64; 7]) -> Root {
    let h1 = h([1, r[0], r[1], r[2]], [r[3], r[4], r[5], r[6]]);
    h(h1, [TEXT_LEAF_TAG, 0, 0, 0])
}

fn rom_leaf(addr: u64, val: u64) -> Root {
    h([1, addr, val, 0], [ROM_LEAF_TAG, 0, 0, 0])
}

fn data_leaf(addr: u64, val: u64) -> Root {
    h([1, addr, val, 0], [DATA_LEAF_TAG, 0, 0, 0])
}

struct MerkleTree {
    depth: usize,
    levels: Vec<Vec<Root>>,
}

impl MerkleTree {
    fn new(depth: usize, leaves: &[Root]) -> Self {
        let cap = 1usize << depth;
        let mut cur = vec![[0u64; 4]; cap];
        for (dst, &src) in cur.iter_mut().zip(leaves.iter().take(cap)) {
            *dst = src;
        }
        let mut levels = Vec::with_capacity(depth + 1);
        levels.push(cur);
        for _ in 0..depth {
            let prev = levels.last().unwrap();
            let mut next = Vec::with_capacity(prev.len() / 2);
            for pair in prev.chunks_exact(2) {
                next.push(h(pair[0], pair[1]));
            }
            levels.push(next);
        }
        Self { depth, levels }
    }

    fn root(&self) -> Root {
        self.levels.last().unwrap()[0]
    }

    fn proof(&self, idx: usize) -> Vec<Root> {
        let mut out = Vec::with_capacity(self.depth);
        let mut k = idx;
        for lvl in 0..self.depth {
            out.push(self.levels[lvl][k ^ 1]);
            k >>= 1;
        }
        out
    }
}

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

    fn part(&mut self) -> Option<&'a [u8]> {
        let n = self.u32()?;
        self.take(n)
    }

    fn ports(&mut self, width: usize) -> Option<Vec<Vec<usize>>> {
        let cnt = self.u32()?;
        if width > 0 && cnt > self.0.len() / (width * 4) {
            return None;
        }
        let mut out = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            let mut row = Vec::with_capacity(width);
            for _ in 0..width {
                row.push(self.u32()?);
            }
            out.push(row);
        }
        Some(out)
    }
}

struct SegImage {
    vaddr: u64,
    memsz: u64,
    flags: u32,
    data: Vec<u8>,
}

impl SegImage {
    fn byte_at(&self, a: u64) -> Option<u8> {
        if a >= self.vaddr && (a - self.vaddr) < self.memsz {
            let off = (a - self.vaddr) as usize;
            Some(self.data.get(off).copied().unwrap_or(0))
        } else {
            None
        }
    }
}

fn image_cell(segs: &[SegImage], addr: u64) -> u64 {
    let mut v = 0u64;
    for i in 0..8u64 {
        let b = segs.iter().find_map(|s| s.byte_at(addr.wrapping_add(i))).unwrap_or(0);
        v |= u64::from(b) << (8 * i);
    }
    v
}

fn parse_mem_params(bytes: &[u8]) -> Option<Vec<SegImage>> {
    let mut c = Cursor(bytes);
    let mut out = Vec::new();
    while !c.0.is_empty() {
        let vaddr = c.u64()?;
        let memsz = c.u64()?;
        let flags = c.u32()? as u32;
        let dlen = c.u64()? as usize;
        let data = c.take(dlen)?.to_vec();
        out.push(SegImage { vaddr, memsz, flags, data });
    }
    Some(out)
}

/// A registered `RVCFGK01` RV64IMC program paired with its locally Lean-emitted 6-region `SemBook`.
pub struct RvCfgProgram {
    mosvk_digest: [u8; 32],
    terms: Root,
    states: usize,
    ports: Option<u64>,
    region_count: usize,
    fallback_idx: usize,
    rstep_words: usize,
    text_ports: Vec<Vec<usize>>,
    rom_ports: Vec<Vec<usize>>,
    text_tree: MerkleTree,
    text_index: HashMap<[u64; 7], usize>,
    rom_tree: MerkleTree,
    rom_index: HashMap<(u64, u64), usize>,
    data_ranges: Vec<(u64, u64)>,
    data_tree: MerkleTree,
    data_index: HashMap<(u64, u64), usize>,
    book: &'static SemVmProgram,
}

impl RvCfgProgram {
    /// Load a state-only (`--rvcfg-leg`, `StateAbi { nargs: 4, nouts: 3 }`) RV64IMC program.
    pub fn new(key: &[u8], mosvk: &[u8], states: usize, book: &'static SemVmProgram) -> Result<Self, StepError> {
        Self::load(key, mosvk, states, None, book)
    }

    /// Load a bound custody-port (`--rvcfg-port-leg`, `StateAbi { nargs: 4, nouts: 17 }`,
    /// Closing lane 18 / `ProvenKey::bound_vk()`) RV64IMC program.
    pub fn with_ports(
        key: &[u8],
        mosvk: &[u8],
        states: usize,
        asset: u64,
        book: &'static SemVmProgram,
    ) -> Result<Self, StepError> {
        Self::load(key, mosvk, states, Some(asset), book)
    }

    fn load(
        key: &[u8],
        mosvk: &[u8],
        states: usize,
        ports: Option<u64>,
        book: &'static SemVmProgram,
    ) -> Result<Self, StepError> {
        let expected_abi = match ports {
            None => StateAbi { nargs: 4, nouts: 3 },
            Some(_) => StateAbi { nargs: 4, nouts: 17 },
        };
        if states == 0 || book.state_abi() != Some(expected_abi) {
            return Err(StepError::Shape("RvCfg state layout"));
        }
        // Full canonical verification of RVCFGK01 + SSQMOSVK1 via dsig_slab::rv_cfg.
        let _verified = RvCfgVerifyingKey::from_bytes(key, mosvk)
            .map_err(|_| StepError::Shape("invalid RVCFGK01 or SSQMOSVK1"))?;
        let artifact = MosaicVkArtifact::from_mosvk_bytes(mosvk)
            .ok_or(StepError::Shape("invalid SSQMOSVK1"))?;
        let terms = std::array::from_fn(|j| {
            u64::from_le_bytes(artifact.vk[8 * j..8 * j + 8].try_into().unwrap())
        });
        Self::parse_tables(key, artifact.vk, terms, states, ports, book)
            .ok_or(StepError::Shape("malformed RVCFGK01 tables"))
    }

    fn parse_tables(
        key: &[u8],
        mosvk_digest: [u8; 32],
        terms: Root,
        states: usize,
        ports: Option<u64>,
        book: &'static SemVmProgram,
    ) -> Option<Self> {
        let mut c = Cursor(key);
        if c.take(8)? != b"RVCFGK01" {
            return None;
        }
        c.take(32)?; // elf sha256
        let (_entry, _sp) = (c.u64()?, c.u64()?);
        let (n, fallback) = (c.u32()?, c.u32()?);
        let ntext = c.u32()?;
        if ntext > c.0.len() / 56 {
            return None;
        }
        let mut text_leaves = Vec::with_capacity(ntext);
        let mut text_index = HashMap::with_capacity(ntext);
        for i in 0..ntext {
            let mut row = [0u64; 7];
            for w in &mut row {
                *w = c.u64()?;
            }
            text_leaves.push(text_leaf(&row));
            text_index.entry(row).or_insert(i);
        }
        let nrom = c.u32()?;
        if nrom > c.0.len() / 16 {
            return None;
        }
        let mut rom_leaves = Vec::with_capacity(nrom);
        let mut rom_index = HashMap::with_capacity(nrom);
        for i in 0..nrom {
            let (addr, val) = (c.u64()?, c.u64()?);
            rom_leaves.push(rom_leaf(addr, val));
            rom_index.entry((addr, val)).or_insert(i);
        }
        let segs = parse_mem_params(c.part()?)?;
        let mut data_ranges = Vec::new();
        let mut data_leaves = Vec::new();
        let mut data_index = HashMap::new();
        for s in &segs {
            if (s.flags & 2) != 0 && !s.data.is_empty() {
                let lo = s.vaddr & !7;
                let hi_last = s.vaddr.checked_add((s.data.len() - 1) as u64)? & !7;
                data_ranges.push((lo, hi_last));
                let mut a = lo;
                loop {
                    let val = image_cell(&segs, a);
                    let idx = data_leaves.len();
                    data_leaves.push(data_leaf(a, val));
                    data_index.insert((a, val), idx);
                    if a == hi_last {
                        break;
                    }
                    a += 8;
                }
            }
        }
        let mut rstep_words = 0usize;
        let mut text_ports = Vec::new();
        let mut rom_ports = Vec::new();
        for i in 0..n {
            if c.u32()? != i {
                return None;
            }
            let _kind = c.take(1)?[0];
            let _pc = c.u64()?;
            let _insns = c.u32()?;
            let slbc = c.part()?;
            let num_words = u32::from_le_bytes(slbc.get(8..12)?.try_into().ok()?) as usize;
            let tp = c.ports(9)?;
            let rp = c.ports(4)?;
            let _mp = c.ports(5)?;
            let _ip = c.ports(3)?;
            let _op = c.ports(3)?;
            if i == fallback {
                rstep_words = num_words;
                text_ports = tp;
                rom_ports = rp;
            }
        }
        if !c.0.is_empty() || rstep_words < 81 {
            return None;
        }
        let text_tree = MerkleTree::new(merkle_depth(text_leaves.len()), &text_leaves);
        let rom_tree = MerkleTree::new(merkle_depth(rom_leaves.len()), &rom_leaves);
        let data_tree = MerkleTree::new(merkle_depth(data_leaves.len()), &data_leaves);
        Some(Self {
            mosvk_digest,
            terms,
            states,
            ports,
            region_count: n,
            fallback_idx: fallback,
            rstep_words,
            text_ports,
            rom_ports,
            text_tree,
            text_index,
            rom_tree,
            rom_index,
            data_ranges,
            data_tree,
            data_index,
            book,
        })
    }

    pub fn terms(&self) -> Root {
        self.terms
    }

    pub fn text_root(&self) -> Root {
        self.text_tree.root()
    }

    pub fn rom_root(&self) -> Root {
        self.rom_tree.root()
    }

    pub fn register(self, descriptor: Descriptor) -> RvCfgRegistration {
        let key = ProvenKey {
            shapes: vec![descriptor.digest()],
            terms: self.terms,
            asset: self.ports.unwrap_or(0),
        };
        RvCfgRegistration { program: self, descriptor, key }
    }

    /// Execute the emitted 6-region `SemBook` directly on a caller-supplied `(before, arena)`.
    pub fn execute_arena(&self, before: Root, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        Ok(self.book.execute_with_args(0, 0, 0, &self.terms, FUEL, before, arena)?)
    }

    /// Build the arena from a canonical `--steps` `RVCFGW01` witness and execute the emitted `SemBook`.
    pub fn execute(&self, witness: &[u8]) -> Result<SemExecution, StepError> {
        let (before, after, expected_outs, arena) = self.build_arena(witness)?;
        let exec = self.execute_arena(before, arena)?;
        if exec.statement.outcome != SemOutcome::Ok
            || exec.statement.settled_root != after
            || exec.statement.outs != expected_outs
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    /// Prove a `--steps` `RVCFGW01` witness in a fixed `room` (padded counts whose descriptor is
    /// pinned once in `boundKey` / `ProvenKey` so variable-iteration loops share one account key).
    pub fn prove_in_room(
        &self,
        witness: &[u8],
        room: &SemTileCounts,
        seed: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        let exec = self.execute(witness)?;
        if !SemTileCounts::of(&exec).fits(room) {
            return Err(StepError::Shape("RvCfg run exceeds registered room"));
        }
        Ok(LastWireProof::of(self.book, exec, LastOpening::ROOM, room, seed)?)
    }

    /// Measure a suitable padded room from a representative run (with `arena_words >= 4_096`).
    pub fn room_for(&self, witness: &[u8]) -> Result<SemTileCounts, StepError> {
        let exec = self.execute(witness)?;
        let mut counts = SemTileCounts::of(&exec);
        counts.arena_words = counts.arena_words.max(4_096);
        Ok(counts)
    }

    /// Build the `(pre_root, post_root, expected_outs, arena)` words from a canonical `--steps`
    /// `RVCFGW01` witness.
    pub fn build_arena(&self, witness: &[u8]) -> Result<(Root, Root, Vec<u64>, Vec<u64>), StepError> {
        let mut c = Cursor(witness);
        if c.take(8) != Some(b"RVCFGW01") || c.take(32) != Some(self.mosvk_digest.as_slice()) {
            return Err(StepError::Shape("RVCFGW01 header or key mismatch"));
        }
        let steps = c.u64().ok_or(StepError::Shape("truncated steps"))? as usize;
        let ops_count = c.u64().ok_or(StepError::Shape("truncated ops"))? as usize;
        let in_len = c.u64().ok_or(StepError::Shape("truncated in_len"))? as usize;
        let input = c.take(in_len).ok_or(StepError::Shape("truncated input"))?;
        let out_len = c.u64().ok_or(StepError::Shape("truncated out_len"))? as usize;
        let output = c.take(out_len).ok_or(StepError::Shape("truncated output"))?;
        let ops_again = c.u64().ok_or(StepError::Shape("truncated ops_again"))? as usize;
        if steps == 0 || ops_again != ops_count || ops_count > c.0.len() / 24 {
            return Err(StepError::Shape("invalid RVCFGW01 counts"));
        }
        let mut mem_ops = Vec::with_capacity(ops_count);
        for _ in 0..ops_count {
            let addr = c.u64().ok_or(StepError::Shape("truncated mem addr"))?;
            let rd = c.u64().ok_or(StepError::Shape("truncated mem rd"))?;
            let wr = c.u64().ok_or(StepError::Shape("truncated mem wr"))?;
            mem_ops.push((addr, rd, wr));
        }
        let n_regions = c.u32().ok_or(StepError::Shape("truncated region count"))?;
        if n_regions != self.region_count {
            return Err(StepError::Shape("region count mismatch"));
        }
        let mut frames: Vec<Vec<u64>> = Vec::new();
        for i in 0..n_regions {
            let rid = c.u32().ok_or(StepError::Shape("truncated lane rid"))?;
            let width = c.u32().ok_or(StepError::Shape("truncated lane width"))?;
            let active = c.u32().ok_or(StepError::Shape("truncated lane active"))?;
            if rid != i {
                return Err(StepError::Shape("lane region id mismatch"));
            }
            let lane_bytes = c
                .take(active.checked_mul(8 * width).ok_or(StepError::Shape("lane size overflow"))?)
                .ok_or(StepError::Shape("truncated lane bytes"))?;
            if i == self.fallback_idx {
                if width != self.rstep_words || active != steps {
                    return Err(StepError::Shape("expected all steps in fallback R_step region (use rv-cfg-wit --steps)"));
                }
                frames.reserve(active);
                for chunk in lane_bytes.chunks_exact(8 * width) {
                    let words: Vec<u64> = chunk
                        .chunks_exact(8)
                        .map(|b| u64::from_le_bytes(b.try_into().unwrap()))
                        .collect();
                    frames.push(words);
                }
            } else if active != 0 {
                return Err(StepError::Shape("non-fallback superblock lanes present; regenerate witness with rv-cfg-wit --steps"));
            }
        }
        if !c.0.is_empty() || frames.len() != steps {
            return Err(StepError::Shape("trailing bytes in RVCFGW01"));
        }

        // Parse pre/post/place/gains from guest stdin/stdout.
        let min_in = 8 * (self.states + if self.ports.is_some() { PLACE_WORDS } else { 0 });
        let exact_out = 8 * (self.states + if self.ports.is_some() { 2 } else { 0 });
        if input.len() < min_in || output.len() != exact_out {
            return Err(StepError::Shape("guest stdin/stdout does not match contract layout"));
        }
        let read_u64s = |b: &[u8], count: usize| -> Vec<u64> {
            b[..8 * count]
                .chunks_exact(8)
                .map(|w| u64::from_le_bytes(w.try_into().unwrap()))
                .collect()
        };
        let in_head = read_u64s(input, self.states + if self.ports.is_some() { PLACE_WORDS } else { 0 });
        let out_head = read_u64s(output, self.states + if self.ports.is_some() { 2 } else { 0 });
        let before = commitment(&in_head[..self.states]);
        let after = commitment(&out_head[..self.states]);
        let expected_outs = match self.ports {
            None => vec![0u64; 3],
            Some(asset) => {
                let (cash, amount) = (out_head[self.states], out_head[self.states + 1]);
                check_gains(asset, cash, amount)?;
                let mut outs = Vec::with_capacity(17);
                outs.extend_from_slice(&[0, cash, amount]);
                outs.extend_from_slice(&in_head[self.states..self.states + PLACE_WORDS]);
                outs
            }
        };

        // Build deterministic `(sorted, inv)` memory permutation.
        let mut sorted: Vec<(u64, (u64, u64, u64))> = mem_ops
            .iter()
            .enumerate()
            .map(|(t, &op)| (t as u64, op))
            .collect();
        sorted.sort_by_key(|&(t, (addr, _, _))| (addr, t));
        let mut inv = vec![0u64; mem_ops.len()];
        for (j, &(t, _)) in sorted.iter().enumerate() {
            inv[t as usize] = j as u64;
        }

        // Assemble cell-addressed SemVM arena.
        let mut arena: Vec<u64> = vec![0u64; 16]; // Header cells 0..8
        let alloc = |arena: &mut Vec<u64>, words: &[u64]| -> u64 {
            if arena.len() % 2 != 0 {
                arena.push(0);
            }
            let cell = (arena.len() / 2) as u64;
            arena.extend_from_slice(words);
            if arena.len() % 2 != 0 {
                arena.push(0);
            }
            cell
        };

        let pack_bytes = |bs: &[u8]| -> Vec<u64> {
            let nwords = bs.len().div_ceil(8).max(1);
            let mut ws = vec![0u64; nwords];
            for (i, &b) in bs.iter().enumerate() {
                ws[i / 8] |= u64::from(b) << (8 * (i % 8));
            }
            ws
        };
        let in_ptr = alloc(&mut arena, &pack_bytes(input));
        let out_ptr = alloc(&mut arena, &pack_bytes(output));

        let mut ops_words = Vec::with_capacity(4 * mem_ops.len());
        for &(addr, rd, wr) in &mem_ops {
            ops_words.extend_from_slice(&[addr, 0, rd, wr]);
        }
        let ops_ptr = alloc(&mut arena, &ops_words);

        let mut sorted_words = Vec::with_capacity(4 * sorted.len());
        for &(t, (addr, rd, wr)) in &sorted {
            sorted_words.extend_from_slice(&[addr, t, rd, wr]);
        }
        let sorted_ptr = alloc(&mut arena, &sorted_words);

        let mut inv_words = Vec::with_capacity(2 * inv.len());
        for &j in &inv {
            inv_words.extend_from_slice(&[j, 0]);
        }
        let inv_ptr = alloc(&mut arena, &inv_words);

        let mem_proof_ptr = if self.data_ranges.is_empty() {
            0u64
        } else {
            let stride_words = 2 * (1 + 2 * self.data_tree.depth);
            let mut proof_words = Vec::with_capacity(sorted.len() * stride_words);
            for &(_, (addr, rd, _)) in &sorted {
                let in_data = self.data_ranges.iter().any(|&(lo, hi_last)| addr >= lo && addr <= hi_last);
                if in_data {
                    if let Some(&idx) = self.data_index.get(&(addr, rd)) {
                        proof_words.extend_from_slice(&[idx as u64, 0]);
                        for sib in self.data_tree.proof(idx) {
                            proof_words.extend_from_slice(&sib);
                        }
                    } else {
                        proof_words.resize(proof_words.len() + stride_words, 0);
                    }
                } else {
                    proof_words.resize(proof_words.len() + stride_words, 0);
                }
            }
            alloc(&mut arena, &proof_words)
        };

        let mut frame_recs = Vec::with_capacity(2 * frames.len());
        for w in &frames {
            let w_ptr = alloc(&mut arena, w);
            let mut aux = Vec::new();
            for p in &self.text_ports {
                let en = w[p[0]];
                if en != 0 {
                    let row = [w[p[2]], w[p[3]], w[p[4]], w[p[5]], w[p[6]], w[p[7]], w[p[8]]];
                    let &idx = self.text_index.get(&row).ok_or(StepError::Refused)?;
                    aux.extend_from_slice(&[idx as u64, 0]);
                    for sib in self.text_tree.proof(idx) {
                        aux.extend_from_slice(&sib);
                    }
                } else {
                    aux.resize(aux.len() + 2 * (1 + 2 * self.text_tree.depth), 0);
                }
            }
            for p in &self.rom_ports {
                let en = w[p[0]];
                if en != 0 {
                    let pair = (w[p[2]], w[p[3]]);
                    let &idx = self.rom_index.get(&pair).ok_or(StepError::Refused)?;
                    aux.extend_from_slice(&[idx as u64, 0]);
                    for sib in self.rom_tree.proof(idx) {
                        aux.extend_from_slice(&sib);
                    }
                } else {
                    aux.resize(aux.len() + 2 * (1 + 2 * self.rom_tree.depth), 0);
                }
            }
            let aux_ptr = alloc(&mut arena, &aux);
            frame_recs.extend_from_slice(&[w_ptr, aux_ptr]);
        }
        let frames_ptr = alloc(&mut arena, &frame_recs);

        arena[0..2].copy_from_slice(&[frames.len() as u64, frames_ptr]);
        arena[2..4].copy_from_slice(&[mem_ops.len() as u64, ops_ptr]);
        arena[4..6].copy_from_slice(&[sorted_ptr, inv_ptr]);
        arena[6..8].copy_from_slice(&[input.len() as u64, in_ptr]);
        arena[8..10].copy_from_slice(&[output.len() as u64, out_ptr]);
        arena[10..12].copy_from_slice(&[mem_proof_ptr, 0]);
        Ok((before, after, expected_outs, arena))
    }
}

/// A registered `RVCFGK01` program whose verifier descriptor is fixed once.
pub struct RvCfgRegistration {
    program: RvCfgProgram,
    descriptor: Descriptor,
    key: ProvenKey,
}

impl RvCfgRegistration {
    pub fn key(&self) -> &ProvenKey {
        &self.key
    }

    pub fn descriptor(&self) -> &Descriptor {
        &self.descriptor
    }

    /// Account verification key: `bound_vk()` (head 23) for bound custody-port programs,
    /// `vk()` (head 18) for state-only programs.
    pub fn vk(&self) -> Root {
        if self.program.ports.is_some() { self.key.bound_vk() } else { self.key.vk() }
    }

    pub fn is_bound(&self) -> bool {
        self.program.ports.is_some()
    }

    /// Prove a `--steps` `RVCFGW01` witness in `room` as a `ProvenLeg` ready for
    /// `ClosingBook` (`Shown::Bound` / `Shown::Transmitted`) or wire transport (`ProvenLeg::node_bytes`).
    pub fn leg(
        &self,
        account_vk: Root,
        witness: &[u8],
        room: &SemTileCounts,
        seed: [u8; 32],
    ) -> Result<ProvenLeg, StepError> {
        if self.vk() != account_vk {
            return Err(StepError::Shape("another registered RvCfg program"));
        }
        let proof = self.program.prove_in_room(witness, room, seed)?;
        Ok(ProvenLeg { key: self.key.clone(), shape: self.descriptor.clone(), proof })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn merkle_tree_and_leaf_tags_consistent() {
        let r0 = [0x1000, 1, 10, 1, 2, 0, 4];
        let r1 = [0x1004, 2, 11, 10, 0, 7, 2];
        let t = MerkleTree::new(merkle_depth(2), &[text_leaf(&r0), text_leaf(&r1)]);
        assert_eq!(t.depth, 1);
        let p0 = t.proof(0);
        let p1 = t.proof(1);
        assert_eq!(h(text_leaf(&r0), p0[0]), t.root());
        assert_eq!(h(p1[0], text_leaf(&r1)), t.root());
        assert_ne!(text_leaf(&r0), rom_leaf(0x1000, 1));
        assert_ne!(rom_leaf(0x1000, 1), data_leaf(0x1000, 1));
    }
}
