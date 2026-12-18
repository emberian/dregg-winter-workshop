//! The packed blocks of `dsig_slab::wiring` on the device, from their entries to their sum-checks.
//!
//! A packed block's public weights are entries `(word, a, b)`: a word of the block and two
//! indices into one factor table, the entry weighing `tables[a] tables[b]` at the word, in a
//! group (a bit of the word, or a run shape weighed by `eq(r[..6], .)`). [`WiringBlocks`] keeps
//! every packed block of a proof on the device:
//!
//! 1. [`WiringBlocks::touch`] uploads the circuit's word and subword copy lists and marks the
//!    table blocks their runs meet (`wiring_entries.comp` mode 2), from which the host picks the
//!    packed blocks; [`WiringBlocks::count`] then counts, per packed block and run key
//!    `65 o + len` ([`KEYS`] of them), the runs they send into each block (mode 0); a run that
//!    crosses a word or a block's end, or lands in a block that is not packed, comes back to the
//!    host as an [`Overflow`].
//! 2. [`WiringBlocks::place`] lays each block's groups out (bits first, then every raw group that
//!    holds an entry, by raw id), uploads the host's entries into their groups, writes the lists'
//!    entries after them on the device (mode 1), uploads the block's words and returns each
//!    block's cross sums (`slab_claim_weights.comp` mode 3).
//! 3. [`WiringBlocks::sumcheck`] builds a block's weights at its group scales (mode 2) and its
//!    words at a bit point, and starts its `[c0, 0, c2]` sum-check on them.
//!
//! Raw groups: a bit `0..64`; `64 + 65 o + len` for a run of `len` bits at offset `o` of its word
//! weighed by `eq(r[..6], .)`; from [`RAW_OTHER`] on, run shapes the host numbers itself.

use core::ops::Deref;
use std::rc::Rc;

use dsig_binfield::{BIN_EXT_BYTES, BinExt};

use crate::sumcheck::GpuDenseSumcheck;
use crate::{Buffer, Device, Error, Kernel, Step, binexts_as_bytes, copy_bytes_to_binexts, copy_bytes_to_u32s, to_u32, u32s_as_bytes, words_as_bytes};

/// Run keys `65 o + len` (`o < 64`, `1 <= len <= 64`) a packed block.
pub const KEYS: usize = 4160;

/// The first raw group of the host's own run shapes.
pub const RAW_OTHER: u32 = 64 + KEYS as u32;

/// The circuit's copy lists, and the factors of each list's compact block: its constraint `k`
/// weighs `tables[lo_at + (k mod 2^lv)] tables[hi_at + (k >> lv)]`.
pub struct CopyLists<'a> {
    /// The word copies `(wp, wq)`, two `u32` each.
    pub words: &'a [u32],
    /// The subword copies `(p, q, len)`, three `u32` each (bit positions, run length).
    pub subwords: &'a [u32],
    /// `(lo_at, hi_at, lv)` of the word copies' and the subword copies' compact blocks.
    pub factors: [(u32, u32, u32); 2],
}

/// A run the device left to the host: list `0` (word copies) or `1` (subword copies), the
/// constraint's side (`0` its first position, `1` its second) and the constraint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow {
    pub list: u8,
    pub side: u8,
    pub k: u32,
}

/// The device's counts: per packed block, its [`KEYS`] run counts; and the runs left to the host,
/// `None` when there were more than the device kept (the host then walks the lists itself and
/// [`WiringBlocks::place`] leaves them out).
pub struct EntryCounts {
    pub keys: Vec<u32>,
    pub overflow: Option<Vec<Overflow>>,
}

/// A block's words: lent by the host, or `len` words from word `at` of a buffer already on the
/// device (a slab prover's resident table), copied on the device.
#[derive(Clone, Copy)]
pub enum BlockWords<'a> {
    Host(&'a [u64]),
    Device(&'a Buffer, usize, usize),
}

impl BlockWords<'_> {
    pub fn len(&self) -> usize {
        match self {
            Self::Host(w) => w.len(),
            Self::Device(_, _, len) => *len,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The step that writes the words at byte `offset` of `dst`.
    pub(crate) fn write_to<'b>(&'b self, dst: &'b Buffer, offset: u64) -> Step<'b> {
        match *self {
            Self::Host(w) => Step::UploadAt(dst, offset, words_as_bytes(w)),
            Self::Device(src, at, len) => Step::Copy(src, (at * 8) as u64, dst, offset, (len * 8) as u64),
        }
    }
}

/// A packed block as [`WiringBlocks::place`] takes it: its words, and the host's entries, by
/// raw group in increasing order, each group's `(word, a, b)` triples.
pub struct BlockPlan<'a> {
    pub words: BlockWords<'a>,
    pub host: Vec<(u32, Vec<u32>)>,
}

/// A placed block: its raw groups in order and its cross sums, 64 a group.
pub struct PlacedBlock {
    pub raw: Vec<u32>,
    pub sums: Vec<BinExt>,
}

struct Resident {
    /// The words (two `u32` a word), the absolute group offsets, then room for a scale a group.
    routes: Buffer,
    words: usize,
    entries: usize,
    groups: usize,
}

/// Every packed block of one wiring proof on the device (see the module documentation).
pub struct WiringBlocks<D: Deref<Target = Device> + Clone> {
    dev: D,
    lists: Option<(Buffer, Buffer, usize, usize)>,
    cover: usize,
    slots: usize,
    keys: Vec<u32>,
    prods: Option<Rc<Buffer>>,
    tables: Option<Rc<Buffer>>,
    blocks: Vec<Option<Resident>>,
}

/// Runs the device keeps for the host before it gives the lists back to the host.
const OVERFLOW_CAP: usize = 1 << 20;

impl<D: Deref<Target = Device> + Clone> WiringBlocks<D> {
    /// Upload `lists` and mark the cover blocks their runs meet. `cover` gives every block of the
    /// table `(first bit, last bit)`, sorted by first bit. Without lists nothing is dispatched,
    /// no block is marked and every count of [`Self::count`] is zero.
    pub fn touch(dev: D, lists: Option<CopyLists<'_>>, cover: &[(u32, u32)]) -> Result<(Self, Vec<bool>), Error> {
        crate::sumcheck::check_sg32(&dev)?;
        if cover.is_empty() || cover.windows(2).any(|c| c[0].0 >= c[1].0 || c[0].1 >= c[1].0) || cover.iter().any(|c| c.0 > c.1) {
            return Err(Error::Shape("wiring cover blocks disjoint and sorted by first bit".into()));
        }
        let mut out = Self { dev, lists: None, cover: cover.len(), slots: 0, keys: Vec::new(), prods: None, tables: None, blocks: Vec::new() };
        let Some(lists) = lists else { return Ok((out, vec![false; cover.len()])) };
        if lists.words.len() % 2 != 0 || lists.subwords.len() % 3 != 0 {
            return Err(Error::Shape("word copies come in pairs and subword copies in triples".into()));
        }
        let (n_words, n_sub) = (lists.words.len() / 2, lists.subwords.len() / 3);
        let mut params = vec![0u32; 16 + 3 * cover.len()];
        params[0] = to_u32(cover.len(), "cover blocks")?;
        for (l, &(lo_at, hi_at, lv)) in lists.factors.iter().enumerate() {
            params[4 + 4 * l..7 + 4 * l].copy_from_slice(&[lo_at, hi_at, lv]);
        }
        for (c, &(first, last)) in cover.iter().enumerate() {
            params[16 + 3 * c..19 + 3 * c].copy_from_slice(&[first, last, u32::MAX]);
        }
        let list_buf = out.dev.buffer(((lists.words.len() + lists.subwords.len()).max(1) * 4) as u64)?;
        let params_buf = out.dev.buffer((params.len() * 4) as u64)?;
        let flags = out.dev.buffer((cover.len() * 4) as u64)?;
        let unused = out.dev.buffer(4)?;
        let mut steps = vec![
            Step::Upload(&list_buf, u32s_as_bytes(lists.words)),
            Step::UploadAt(&list_buf, (lists.words.len() * 4) as u64, u32s_as_bytes(lists.subwords)),
            Step::Upload(&params_buf, u32s_as_bytes(&params)),
            Step::Zero(&flags, (cover.len() * 4) as u64),
            Step::TimerStart,
        ];
        for (list, count, at) in [(0u32, n_words, 0usize), (1, n_sub, lists.words.len())] {
            if count > 0 {
                steps.push(Step::Dispatch(
                    Kernel::WiringEntries,
                    vec![&list_buf, &params_buf, &flags, &unused],
                    [to_u32(count, "copies")?, list, 2, to_u32(at, "list offset")?],
                    count.div_ceil(128).min(4096) as u32,
                ));
            }
        }
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&flags, 0, (cover.len() * 4) as u64));
        let touched = out.dev.run_with(&steps, |slices| copy_bytes_to_u32s(slices[0]).iter().map(|&f| f != 0).collect())?;
        drop(steps);
        out.lists = Some((list_buf, params_buf, n_words, n_sub));
        Ok((out, touched))
    }

    /// Count the lists' runs into the packed blocks: `slots` gives each cover block's packed slot,
    /// `n_slots` the packed blocks. The runs that cross a word or a block's end, or land in a block
    /// that is not packed, come back as the host's ([`EntryCounts::overflow`]).
    pub fn count(&mut self, slots: &[Option<u32>], n_slots: usize) -> Result<EntryCounts, Error> {
        if slots.len() != self.cover || slots.iter().any(|s| s.is_some_and(|s| s as usize >= n_slots)) {
            return Err(Error::Shape("a packed slot for each cover block, below the packed blocks".into()));
        }
        self.slots = n_slots;
        self.keys = vec![0; n_slots * KEYS];
        self.blocks = (0..n_slots).map(|_| None).collect();
        let Some((list_buf, params_buf, n_words, n_sub)) = &self.lists else {
            return Ok(EntryCounts { keys: self.keys.clone(), overflow: Some(Vec::new()) });
        };
        let (n_words, n_sub) = (*n_words, *n_sub);
        let cap = OVERFLOW_CAP.min(2 * (n_words + n_sub)).max(1);
        // The overflow comes back in one download when it is short, else in a second.
        let first = cap.min(1 << 14);
        let column: Vec<u32> = slots.iter().map(|s| s.unwrap_or(u32::MAX)).collect();
        let keys_bytes = (n_slots.max(1) * KEYS * 4) as u64;
        let keys_buf = self.dev.buffer(keys_bytes)?;
        let over_buf = self.dev.buffer(((1 + 2 * cap) * 4) as u64)?;
        let cap_word = [to_u32(cap, "overflow capacity")?];
        let mut steps = vec![Step::UploadAt(params_buf, 4, u32s_as_bytes(&cap_word))];
        for (c, s) in column.iter().enumerate() {
            steps.push(Step::UploadAt(params_buf, ((18 + 3 * c) * 4) as u64, u32s_as_bytes(core::slice::from_ref(s))));
        }
        steps.extend([Step::Zero(&keys_buf, keys_bytes), Step::Zero(&over_buf, 4), Step::TimerStart]);
        for (list, count, at) in [(0u32, n_words, 0usize), (1, n_sub, 2 * n_words)] {
            if count > 0 {
                steps.push(Step::Dispatch(
                    Kernel::WiringEntries,
                    vec![list_buf, params_buf, &keys_buf, &over_buf],
                    [to_u32(count, "copies")?, list, 0, to_u32(at, "list offset")?],
                    count.div_ceil(128).min(4096) as u32,
                ));
            }
        }
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&keys_buf, 0, keys_bytes));
        steps.push(Step::Download(&over_buf, 0, ((1 + 2 * first) * 4) as u64));
        let (mut keys, mut over) = self.dev.run_with(&steps, |slices| (copy_bytes_to_u32s(slices[0]), copy_bytes_to_u32s(slices[1])))?;
        drop(steps);
        let n = over[0] as usize;
        if n > first && n <= cap {
            let rest = self.dev.run_with(&[Step::Download(&over_buf, ((1 + 2 * first) * 4) as u64, (2 * (n - first) * 4) as u64)], |slices| copy_bytes_to_u32s(slices[0]))?;
            over.extend(rest);
        }
        let overflow = (n <= cap).then(|| over[1..1 + 2 * n].chunks_exact(2).map(|p| Overflow { list: (p[0] >> 1) as u8, side: (p[0] & 1) as u8, k: p[1] }).collect::<Vec<_>>());
        keys.truncate(n_slots * KEYS);
        if overflow.is_some() {
            self.keys = keys;
        } else {
            self.lists = None;
        }
        Ok(EntryCounts { keys: self.keys.clone(), overflow })
    }

    /// Lay out and upload every packed block (`blocks[slot]`), write the lists' entries into
    /// their groups and return each block's raw groups and cross sums. `tables` is the factor
    /// table every entry indexes.
    pub fn place(&mut self, blocks: &[BlockPlan<'_>], tables: &[BinExt]) -> Result<Vec<PlacedBlock>, Error> {
        if blocks.len() != self.slots {
            return Err(Error::Shape(format!("{} wiring blocks placed, {} counted", blocks.len(), self.slots)));
        }
        // Each block's groups: bits 0..64, then every raw group with an entry; a device key's
        // group holds the host's entries, then the device's.
        let mut cursors = vec![0u32; self.slots * KEYS];
        let mut layouts = Vec::with_capacity(blocks.len());
        let mut at = 0usize;
        for (j, plan) in blocks.iter().enumerate() {
            if plan.words.len() < 2 || !plan.words.len().is_power_of_two() || plan.host.windows(2).any(|h| h[0].0 >= h[1].0) {
                return Err(Error::Shape("a wiring block has 2^k >= 2 words and its host groups in increasing order".into()));
            }
            let keys = &self.keys[j * KEYS..(j + 1) * KEYS];
            let mut raw: Vec<u32> = (0..64).collect();
            let mut host = plan.host.iter().peekable();
            let mut device = keys.iter().enumerate().filter(|&(_, &n)| n > 0).map(|(k, _)| 64 + k as u32).peekable();
            loop {
                let next = match (host.peek().map(|h| h.0), device.peek()) {
                    (None, None) => break,
                    (Some(h), Some(&d)) => h.min(d),
                    (Some(h), None) => h,
                    (None, Some(&d)) => d,
                };
                if next >= 64 {
                    raw.push(next);
                }
                while host.peek().is_some_and(|h| h.0 == next) {
                    host.next();
                }
                while device.peek() == Some(&next) {
                    device.next();
                }
            }
            let mut offsets = Vec::with_capacity(raw.len() + 1);
            let mut segments = Vec::new();
            let mut host = plan.host.iter().peekable();
            for &g in &raw {
                offsets.push(to_u32(at, "wiring entries")?);
                if let Some((_, t)) = host.next_if(|h| h.0 == g) {
                    if t.len() % 3 != 0 {
                        return Err(Error::Shape("host entries come in triples".into()));
                    }
                    segments.push((at, t.as_slice()));
                    at += t.len() / 3;
                }
                if (64..RAW_OTHER).contains(&g) {
                    let key = (g - 64) as usize;
                    cursors[j * KEYS + key] = to_u32(at, "wiring entries")?;
                    at += keys[key] as usize;
                }
            }
            if host.next().is_some() {
                return Err(Error::Shape("a host group past the raw groups".into()));
            }
            offsets.push(to_u32(at, "wiring entries")?);
            layouts.push((raw, offsets, segments));
        }
        let total = at;
        let prods = Rc::new(self.dev.buffer((total.max(1) * 12) as u64)?);
        let tables_buf = Rc::new(self.dev.buffer((tables.len().max(1) * BIN_EXT_BYTES) as u64)?);
        let routes: Vec<Buffer> = blocks
            .iter()
            .zip(&layouts)
            .map(|(plan, (raw, _, _))| self.dev.buffer(((2 * plan.words.len() + 1 + 11 * raw.len()) * 4) as u64))
            .collect::<Result<_, _>>()?;
        let outs: Vec<Buffer> = layouts.iter().map(|(raw, _, _)| self.dev.buffer((raw.len() * 64 * BIN_EXT_BYTES) as u64)).collect::<Result<_, _>>()?;
        let cursors_buf = match &self.lists {
            Some(_) => Some(self.dev.buffer((cursors.len() * 4) as u64)?),
            None => None,
        };
        let (prods_buf, tables_ref): (&Buffer, &Buffer) = (&prods, &tables_buf);
        let mut steps = vec![Step::Upload(tables_ref, binexts_as_bytes(tables))];
        for (((plan, (raw, offsets, segments)), r), o) in blocks.iter().zip(&layouts).zip(&routes).zip(&outs) {
            steps.push(plan.words.write_to(r, 0));
            steps.push(Step::UploadAt(r, (plan.words.len() * 8) as u64, u32s_as_bytes(offsets)));
            for &(at, t) in segments {
                steps.push(Step::UploadAt(prods_buf, (at * 12) as u64, u32s_as_bytes(t)));
            }
            steps.push(Step::Zero(o, (raw.len() * 64 * BIN_EXT_BYTES) as u64));
        }
        if let Some(cb) = &cursors_buf {
            steps.push(Step::Upload(cb, u32s_as_bytes(&cursors)));
        }
        steps.push(Step::TimerStart);
        if let (Some((list_buf, params_buf, n_words, n_sub)), Some(cb)) = (&self.lists, &cursors_buf) {
            for (list, count, at) in [(0u32, *n_words, 0usize), (1, *n_sub, 2 * n_words)] {
                if count > 0 {
                    steps.push(Step::Dispatch(
                        Kernel::WiringEntries,
                        vec![list_buf, params_buf, cb, prods_buf],
                        [to_u32(count, "copies")?, list, 1, to_u32(at, "list offset")?],
                        count.div_ceil(128).min(4096) as u32,
                    ));
                }
            }
        }
        for (((plan, (raw, offsets, _)), r), o) in blocks.iter().zip(&layouts).zip(&routes).zip(&outs) {
            let entries = (offsets[raw.len()] - offsets[0]) as usize;
            if entries > 0 {
                steps.push(Step::Dispatch(
                    Kernel::SlabClaimWeights,
                    vec![prods_buf, r, tables_ref, o],
                    [to_u32(entries, "entries")?, to_u32(raw.len(), "groups")?, to_u32(2 * plan.words.len(), "offsets")?, 3],
                    (entries.div_ceil(2048).div_ceil(4)).clamp(1, 4096) as u32,
                ));
            }
        }
        steps.push(Step::TimerStop);
        for ((raw, _, _), o) in layouts.iter().zip(&outs) {
            steps.push(Step::Download(o, 0, (raw.len() * 64 * BIN_EXT_BYTES) as u64));
        }
        let sums: Vec<Vec<BinExt>> = self.dev.run_with(&steps, |slices| slices.iter().map(|s| copy_bytes_to_binexts(s)).collect())?;
        drop(steps);
        self.lists = None;
        let mut placed = Vec::with_capacity(blocks.len());
        for (((plan, (raw, offsets, _)), r), sums) in blocks.iter().zip(layouts).zip(routes).zip(sums) {
            let entries = (offsets[raw.len()] - offsets[0]) as usize;
            self.blocks[placed.len()] = Some(Resident { routes: r, words: plan.words.len(), entries, groups: raw.len() });
            placed.push(PlacedBlock { raw, sums });
        }
        self.prods = Some(prods);
        self.tables = Some(tables_buf);
        Ok(placed)
    }

    /// Block `slot`'s sum-check of `sum_x w(x) m(x)`, `[c0, 0, c2]` a round: `w[word]` the sum
    /// of its entries' `tables[a] tables[b] scales[g]`, `m[word] = sum_b bit_b(words[word])
    /// eq6[b]`, both built in VRAM; only the scales and `eq6` cross the bus. The block leaves
    /// the device's keeping.
    pub fn sumcheck(&mut self, slot: usize, scales: &[BinExt], eq6: &[BinExt; 64], tail_threshold: usize) -> Result<GpuDenseSumcheck<D>, Error> {
        let block = self.blocks.get_mut(slot).and_then(Option::take).ok_or_else(|| Error::Shape(format!("wiring block {slot} is not on the device")))?;
        let (Some(prods), Some(tables)) = (&self.prods, &self.tables) else {
            return Err(Error::Shape("wiring blocks not placed".into()));
        };
        if scales.len() != block.groups {
            return Err(Error::Shape(format!("a wiring block of {} groups takes as many scales, got {}", block.groups, scales.len())));
        }
        let n = block.words;
        let bytes = (n as u64) * (BIN_EXT_BYTES as u64);
        let w_cur = self.dev.buffer(bytes)?;
        let m_cur = self.dev.buffer(bytes)?;
        let eq_buf = self.dev.buffer(64 * BIN_EXT_BYTES as u64)?;
        let offsets_at = 2 * n;
        let mut steps = vec![
            Step::UploadAt(&block.routes, ((offsets_at + block.groups + 1) * 4) as u64, binexts_as_bytes(scales)),
            Step::Upload(&eq_buf, binexts_as_bytes(eq6)),
            Step::Zero(&w_cur, bytes),
            Step::TimerStart,
            Step::Dispatch(Kernel::SlabWordValues, vec![&block.routes, &eq_buf, &m_cur], [to_u32(n, "words")?, 0, 0, 0], n.div_ceil(256).min(4096) as u32),
        ];
        if block.entries > 0 {
            steps.push(Step::Dispatch(
                Kernel::SlabClaimWeights,
                vec![prods, &block.routes, tables, &w_cur],
                [to_u32(block.entries, "entries")?, to_u32(block.groups, "groups")?, to_u32(offsets_at, "offsets")?, 2],
                block.entries.div_ceil(128).min(4096) as u32,
            ));
        }
        steps.push(Step::TimerStop);
        let threshold = tail_threshold.max(2);
        if n <= threshold {
            steps.push(Step::Download(&w_cur, 0, bytes));
            steps.push(Step::Download(&m_cur, 0, bytes));
            let (w, m) = self.dev.run_with(&steps, |slices| (copy_bytes_to_binexts(slices[0]), copy_bytes_to_binexts(slices[1])))?;
            drop(steps);
            self.release_if_done();
            return Ok(GpuDenseSumcheck::on_host(self.dev.clone(), w, m, threshold));
        }
        self.dev.run_with(&steps, |_| ())?;
        drop(steps);
        let kernel_ms = self.dev.last_kernel_ms().unwrap_or(0.0);
        self.release_if_done();
        GpuDenseSumcheck::on_device(self.dev.clone(), w_cur, m_cur, n, threshold, kernel_ms)
    }

    /// The shared entries and tables go back to the pool with the last block.
    fn release_if_done(&mut self) {
        if self.blocks.iter().all(Option::is_none) {
            self.prods = None;
            self.tables = None;
        }
    }
}
