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
//!    entries after them on the device (mode 1) and a block's compact entries ([`BlockExpand`]:
//!    affine runs, mode 3, and row terms, mode 4), uploads the block's words and returns each
//!    block's cross sums (`slab_claim_weights.comp` mode 3).
//! 3. [`WiringBlocks::sumcheck`] builds a block's weights at its group scales (mode 2) and its
//!    words at a bit point, and starts its `[c0, 0, c2]` sum-check on them; [`WiringBlocks::weights`]
//!    builds the weights alone and gives them to the host, for a sum-check the host runs.
//!
//! Raw groups: a bit `0..64`; `64 + 65 o + len` for a run of `len` bits at offset `o` of its word
//! weighed by `eq(r[..6], .)`; from [`RAW_OTHER`] on, run shapes the host numbers itself.

use core::ops::Deref;
use std::rc::Rc;

use dsig_binfield::{BinExt, ChallengeField};

use crate::sumcheck::GpuDenseSumcheck;
use crate::{Buffer, Device, Error, Kernel, Step, Wide, copy_bytes_to_exts, copy_bytes_to_u32s, exts_as_bytes, to_u32, u32s_as_bytes, words_as_bytes};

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

/// A packed block as [`WiringBlocks::place`] takes it: its words, the host's entries, by raw
/// group in increasing order, each group's `(word, a, b)` triples, and the entries the device
/// writes from a compact description.
pub struct BlockPlan<'a> {
    pub words: BlockWords<'a>,
    pub host: Vec<(u32, Vec<u32>)>,
    pub expand: Option<BlockExpand<'a>>,
}

/// A block's entries the device writes from a compact description instead of host triples
/// (`wiring_entries.comp` modes 3 and 4): `dsig_slab::word_ops`' step weights, whose block
/// references are affine runs and whose flat rows are row terms.
pub struct BlockExpand<'a> {
    /// Affine runs `[group, word, stride, count, a, b]`: the entries `(word + r stride, a + r, b)`
    /// for `r < count`, in raw group `group`.
    pub runs: Vec<[u32; 6]>,
    pub rows: Vec<RowTerms<'a>>,
}

/// Row terms in CSR form: unit `u` (row `u / sides`, side `u % sides`) holds the terms
/// `terms[2 offsets[u] .. 2 offsets[u + 1]]`, each `(word, op)`, and its term is the entry
/// `(word, a_at + u / sides, b_at + u % sides)` in the raw group of its `op`.
pub struct RowTerms<'a> {
    pub terms: &'a [u32],
    pub offsets: &'a [u32],
    pub sides: u32,
    pub a_at: u32,
    pub b_at: u32,
    /// Every `op` of the terms in increasing order: `(op, raw group, its number of terms)`.
    pub ops: Vec<(u32, u32, u32)>,
}

impl RowTerms<'_> {
    fn check(&self, words: usize, factors: usize) -> Result<(), Error> {
        let units = self.offsets.len().saturating_sub(1);
        let terms = self.terms.len() / 2;
        let shape = |what: &str| Err(Error::Shape(format!("row terms: {what}")));
        if self.terms.len() % 2 != 0 || self.offsets.first() != Some(&0) || self.offsets.last().map(|&o| o as usize) != Some(terms) {
            return shape("two uints a term, offsets from 0 to the terms");
        }
        if self.offsets.windows(2).any(|o| o[0] > o[1]) || self.sides == 0 || self.ops.windows(2).any(|o| o[0].0 >= o[1].0) {
            return shape("offsets in order, sides > 0 and ops increasing");
        }
        if self.ops.iter().map(|o| o.2 as usize).sum::<usize>() != terms {
            return shape("the ops' counts add up to the terms");
        }
        if self.a_at as usize + units.div_ceil(self.sides as usize) > factors || self.b_at as usize + self.sides as usize > factors {
            return shape("factors inside the table");
        }
        if self.terms.chunks_exact(2).any(|t| t[0] as usize >= words) {
            return shape("words inside the block");
        }
        Ok(())
    }
}

/// A placed block: its raw groups in order and its cross sums, 64 a group.
pub struct PlacedBlock<E = BinExt> {
    pub raw: Vec<u32>,
    pub sums: Vec<E>,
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
    /// Words an element of the placed factor table (`E::WORDS` of [`WiringBlocks::place`]).
    width: usize,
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
        let mut out = Self { dev, lists: None, cover: cover.len(), slots: 0, keys: Vec::new(), prods: None, tables: None, width: 0, blocks: Vec::new() };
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
    pub fn place<E: ChallengeField>(&mut self, blocks: &[BlockPlan<'_>], tables: &[E]) -> Result<Vec<PlacedBlock<E>>, Error> {
        if blocks.len() != self.slots {
            return Err(Error::Shape(format!("{} wiring blocks placed, {} counted", blocks.len(), self.slots)));
        }
        // Each block's groups: bits 0..64, then every raw group with an entry; a device key's
        // group holds the host's entries, then the device's.
        // Each group's entries: the host's, then its affine runs, then its row terms, then the
        // device's keys.
        let mut cursors = vec![0u32; self.slots * KEYS];
        let mut layouts = Vec::with_capacity(blocks.len());
        // Every block's affine runs `[v, s, word, stride, a, b]` (entry `v` of the runs written
        // at entry `s`), and per block its row terms' first entry of each op.
        let mut runs: Vec<[u32; 6]> = Vec::new();
        let mut run_entries = 0usize;
        let mut row_cursors: Vec<Vec<Vec<u32>>> = Vec::with_capacity(blocks.len());
        let mut at = 0usize;
        for (j, plan) in blocks.iter().enumerate() {
            if plan.words.len() < 2 || !plan.words.len().is_power_of_two() || plan.host.windows(2).any(|h| h[0].0 >= h[1].0) {
                return Err(Error::Shape("a wiring block has 2^k >= 2 words and its host groups in increasing order".into()));
            }
            let keys = &self.keys[j * KEYS..(j + 1) * KEYS];
            let empty = BlockExpand { runs: Vec::new(), rows: Vec::new() };
            let expand = plan.expand.as_ref().unwrap_or(&empty);
            for r in &expand.runs {
                let [_, word, stride, count, a, b] = r.map(|x| x as u64);
                if count > 0 && (word + (count - 1) * stride >= plan.words.len() as u64 || a + count > tables.len() as u64 || b >= tables.len() as u64) {
                    return Err(Error::Shape("an affine run inside its block and the factor table".into()));
                }
            }
            for rows in &expand.rows {
                rows.check(plan.words.len(), tables.len())?;
            }
            let mut by_group: Vec<&[u32; 6]> = expand.runs.iter().filter(|r| r[3] > 0).collect();
            by_group.sort_by_key(|r| r[0]);
            let raw: Vec<u32> = (0..64)
                .chain(plan.host.iter().map(|h| h.0))
                .chain(keys.iter().enumerate().filter(|&(_, &n)| n > 0).map(|(k, _)| 64 + k as u32))
                .chain(by_group.iter().map(|r| r[0]))
                .chain(expand.rows.iter().flat_map(|rows| rows.ops.iter().filter(|o| o.2 > 0).map(|o| o.1)))
                .collect::<std::collections::BTreeSet<u32>>()
                .into_iter()
                .collect();
            let mut offsets = Vec::with_capacity(raw.len() + 1);
            let mut segments = Vec::new();
            let mut host = plan.host.iter().peekable();
            let mut group_runs = by_group.iter().peekable();
            let mut ops: Vec<Vec<u32>> = expand.rows.iter().map(|rows| vec![0; rows.ops.len()]).collect();
            for &g in &raw {
                offsets.push(to_u32(at, "wiring entries")?);
                if let Some((_, t)) = host.next_if(|h| h.0 == g) {
                    if t.len() % 3 != 0 {
                        return Err(Error::Shape("host entries come in triples".into()));
                    }
                    segments.push((at, t.as_slice()));
                    at += t.len() / 3;
                }
                while let Some(r) = group_runs.next_if(|r| r[0] == g) {
                    runs.push([to_u32(run_entries, "run entries")?, to_u32(at, "wiring entries")?, r[1], r[2], r[4], r[5]]);
                    run_entries += r[3] as usize;
                    at += r[3] as usize;
                }
                for (rows, first) in expand.rows.iter().zip(ops.iter_mut()) {
                    for (i, &(_, group, n)) in rows.ops.iter().enumerate() {
                        if group == g {
                            first[i] = to_u32(at, "wiring entries")?;
                            at += n as usize;
                        }
                    }
                }
                if (64..RAW_OTHER).contains(&g) {
                    let key = (g - 64) as usize;
                    cursors[j * KEYS + key] = to_u32(at, "wiring entries")?;
                    at += keys[key] as usize;
                }
            }
            offsets.push(to_u32(at, "wiring entries")?);
            layouts.push((raw, offsets, segments));
            row_cursors.push(ops);
        }
        let total = at;
        let prods = Rc::new(self.dev.buffer((total.max(1) * 12) as u64)?);
        let tables_buf = Rc::new(self.dev.buffer((tables.len().max(1) * E::BYTES) as u64)?);
        let routes: Vec<Buffer> = blocks
            .iter()
            .zip(&layouts)
            .map(|(plan, (raw, _, _))| self.dev.buffer(((2 * plan.words.len() + 1 + (1 + 2 * E::WORDS) * raw.len()) * 4) as u64))
            .collect::<Result<_, _>>()?;
        let outs: Vec<Buffer> = layouts.iter().map(|(raw, _, _)| self.dev.buffer((raw.len() * 64 * E::BYTES) as u64)).collect::<Result<_, _>>()?;
        let cursors_buf = match &self.lists {
            Some(_) => Some(self.dev.buffer((cursors.len() * 4) as u64)?),
            None => None,
        };
        let runs_buf = if runs.is_empty() { None } else { Some(self.dev.buffer((runs.len() * 24) as u64)?) };
        // Every block's row terms with their ops' first entries, block by block; each with its
        // terms and offsets, its parameters and its ops' cursors on the device.
        let row_sets: Vec<(&RowTerms<'_>, &Vec<u32>)> =
            blocks.iter().zip(&row_cursors).flat_map(|(plan, firsts)| plan.expand.iter().flat_map(|e| e.rows.iter()).zip(firsts)).collect();
        let mut row_bufs: Vec<(Buffer, Buffer, Buffer, Vec<u32>)> = Vec::with_capacity(row_sets.len());
        for &(rows, first) in &row_sets {
            let n_ops = rows.ops.len();
            let mut params = vec![0u32; 8 + 2 * n_ops];
            params[..6].copy_from_slice(&[
                to_u32(rows.offsets.len() - 1, "row units")?,
                rows.a_at,
                rows.b_at,
                rows.sides,
                to_u32(rows.ops.len(), "row ops")?,
                to_u32(rows.terms.len(), "row terms")?,
            ]);
            for (i, (o, &f)) in rows.ops.iter().zip(first).enumerate() {
                params[8 + i] = o.0;
                params[8 + n_ops + i] = f + o.2;
            }
            let terms = self.dev.buffer(((rows.terms.len() + rows.offsets.len()) * 4) as u64)?;
            let params_buf = self.dev.buffer((params.len() * 4) as u64)?;
            let cursors = self.dev.buffer((first.len().max(1) * 4) as u64)?;
            row_bufs.push((terms, params_buf, cursors, params));
        }
        let (prods_buf, tables_ref): (&Buffer, &Buffer) = (&prods, &tables_buf);
        let mut steps = vec![Step::Upload(tables_ref, exts_as_bytes(tables))];
        for (((plan, (raw, offsets, segments)), r), o) in blocks.iter().zip(&layouts).zip(&routes).zip(&outs) {
            steps.push(plan.words.write_to(r, 0));
            steps.push(Step::UploadAt(r, (plan.words.len() * 8) as u64, u32s_as_bytes(offsets)));
            for &(at, t) in segments {
                steps.push(Step::UploadAt(prods_buf, (at * 12) as u64, u32s_as_bytes(t)));
            }
            steps.push(Step::Zero(o, (raw.len() * 64 * E::BYTES) as u64));
        }
        if let Some(cb) = &cursors_buf {
            steps.push(Step::Upload(cb, u32s_as_bytes(&cursors)));
        }
        if let Some(rb) = &runs_buf {
            steps.push(Step::Upload(rb, u32s_as_bytes(runs.as_flattened())));
        }
        for (&(rows, first), (terms, params_buf, cursors, params)) in row_sets.iter().zip(&row_bufs) {
            steps.push(Step::Upload(terms, u32s_as_bytes(rows.terms)));
            steps.push(Step::UploadAt(terms, (rows.terms.len() * 4) as u64, u32s_as_bytes(rows.offsets)));
            steps.push(Step::Upload(params_buf, u32s_as_bytes(params)));
            if !first.is_empty() {
                steps.push(Step::Upload(cursors, u32s_as_bytes(first)));
            }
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
        if let Some(rb) = &runs_buf {
            steps.push(Step::Dispatch(
                Kernel::WiringEntries,
                vec![rb, rb, rb, prods_buf],
                [to_u32(run_entries, "run entries")?, to_u32(runs.len(), "runs")?, 3, 0],
                run_entries.div_ceil(128).clamp(1, 4096) as u32,
            ));
        }
        for (&(rows, _), (terms, params_buf, cursors, _)) in row_sets.iter().zip(&row_bufs) {
            let n = rows.terms.len() / 2;
            if n > 0 {
                steps.push(Step::Dispatch(Kernel::WiringEntries, vec![terms, params_buf, cursors, prods_buf], [to_u32(n, "row terms")?, 0, 4, 0], n.div_ceil(128).min(4096) as u32));
            }
        }
        for (((plan, (raw, offsets, _)), r), o) in blocks.iter().zip(&layouts).zip(&routes).zip(&outs) {
            let entries = (offsets[raw.len()] - offsets[0]) as usize;
            if entries > 0 {
                steps.push(Step::Dispatch(
                    Wide::SlabClaimWeights.at::<E>(),
                    vec![prods_buf, r, tables_ref, o],
                    [to_u32(entries, "entries")?, to_u32(raw.len(), "groups")?, to_u32(2 * plan.words.len(), "offsets")?, 3],
                    (entries.div_ceil(2048).div_ceil(4)).clamp(1, 4096) as u32,
                ));
            }
        }
        steps.push(Step::TimerStop);
        for ((raw, _, _), o) in layouts.iter().zip(&outs) {
            steps.push(Step::Download(o, 0, (raw.len() * 64 * E::BYTES) as u64));
        }
        // Each op's cursor ends where the next group's entries start iff the ops' counts were its
        // terms'.
        for (&(_, first), (_, _, cursors, _)) in row_sets.iter().zip(&row_bufs) {
            if !first.is_empty() {
                steps.push(Step::Download(cursors, 0, (first.len() * 4) as u64));
            }
        }
        let (sums, ends): (Vec<Vec<E>>, Vec<Vec<u32>>) = self.dev.run_with(&steps, |slices| {
            let (sums, ends) = slices.split_at(outs.len());
            (sums.iter().map(|s| copy_bytes_to_exts(s)).collect(), ends.iter().map(|s| copy_bytes_to_u32s(s)).collect())
        })?;
        drop(steps);
        let want_ends = row_sets
            .iter()
            .filter(|(_, first)| !first.is_empty())
            .map(|(rows, first)| first.iter().zip(&rows.ops).map(|(&f, o)| f + o.2).collect::<Vec<u32>>());
        if !want_ends.eq(ends) {
            return Err(Error::Shape("row terms: each op's count is its number of terms".into()));
        }
        self.lists = None;
        let mut placed = Vec::with_capacity(blocks.len());
        for (((plan, (raw, offsets, _)), r), sums) in blocks.iter().zip(layouts).zip(routes).zip(sums) {
            let entries = (offsets[raw.len()] - offsets[0]) as usize;
            self.blocks[placed.len()] = Some(Resident { routes: r, words: plan.words.len(), entries, groups: raw.len() });
            placed.push(PlacedBlock { raw, sums });
        }
        self.prods = Some(prods);
        self.tables = Some(tables_buf);
        self.width = E::WORDS;
        Ok(placed)
    }

    /// Block `slot`'s sum-check of `sum_x w(x) m(x)`, `[c0, 0, c2]` a round: `w[word]` the sum
    /// of its entries' `tables[a] tables[b] scales[g]`, `m[word] = sum_b bit_b(words[word])
    /// eq6[b]`, both built in VRAM; only the scales and `eq6` cross the bus. The block leaves
    /// the device's keeping.
    pub fn sumcheck<E: ChallengeField>(&mut self, slot: usize, scales: &[E], eq6: &[E; 64], tail_threshold: usize) -> Result<GpuDenseSumcheck<D, E>, Error> {
        let block = self.take_block(slot, scales)?;
        let n = block.words;
        let bytes = (n as u64) * (E::BYTES as u64);
        let w_cur = self.dev.buffer(bytes)?;
        let m_cur = self.dev.buffer(bytes)?;
        let eq_buf = self.dev.buffer(64 * E::BYTES as u64)?;
        let (mut steps, weights) = self.weight_steps(&block, scales, &w_cur)?;
        steps.extend([
            Step::Upload(&eq_buf, exts_as_bytes(eq6)),
            Step::TimerStart,
            Step::Dispatch(Wide::SlabWordValues.at::<E>(), vec![&block.routes, &eq_buf, &m_cur], [to_u32(n, "words")?, 0, 0, 0], n.div_ceil(256).min(4096) as u32),
        ]);
        steps.extend(weights);
        steps.push(Step::TimerStop);
        let threshold = tail_threshold.max(2);
        if n <= threshold {
            steps.push(Step::Download(&w_cur, 0, bytes));
            steps.push(Step::Download(&m_cur, 0, bytes));
            let (w, m) = self.dev.run_with(&steps, |slices| (copy_bytes_to_exts(slices[0]), copy_bytes_to_exts(slices[1])))?;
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

    /// Block `slot`'s weights `w` as [`Self::sumcheck`] builds them, brought back to the host: for
    /// a sum-check whose challenges the device cannot draw (an EVM transcript's), whose rounds the
    /// host sends. The entries the device wrote from the copy lists are in no host record. The
    /// block leaves the device's keeping.
    pub fn weights<E: ChallengeField>(&mut self, slot: usize, scales: &[E]) -> Result<Vec<E>, Error> {
        let block = self.take_block(slot, scales)?;
        let bytes = (block.words as u64) * (E::BYTES as u64);
        let w_cur = self.dev.buffer(bytes)?;
        let (mut steps, weights) = self.weight_steps(&block, scales, &w_cur)?;
        steps.push(Step::TimerStart);
        steps.extend(weights);
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&w_cur, 0, bytes));
        let w = self.dev.run_with(&steps, |slices| copy_bytes_to_exts(slices[0]))?;
        drop(steps);
        self.release_if_done();
        Ok(w)
    }

    /// Block `slot`, out of the device's keeping, placed at the field `E` and with a scale for
    /// each of its groups.
    fn take_block<E: ChallengeField>(&mut self, slot: usize, scales: &[E]) -> Result<Resident, Error> {
        if self.width != E::WORDS {
            return Err(Error::Shape(format!("wiring blocks placed at {} words an element, summed at {}", self.width, E::WORDS)));
        }
        let block = self.blocks.get_mut(slot).and_then(Option::take).ok_or_else(|| Error::Shape(format!("wiring block {slot} is not on the device")))?;
        if self.prods.is_none() || self.tables.is_none() {
            return Err(Error::Shape("wiring blocks not placed".into()));
        }
        if scales.len() != block.groups {
            return Err(Error::Shape(format!("a wiring block of {} groups takes as many scales, got {}", block.groups, scales.len())));
        }
        Ok(block)
    }

    /// The steps that write `block`'s group `scales` and zero `w`, and the dispatch that then adds
    /// its entries into `w` (`slab_claim_weights.comp` mode 2), none for a block without entries.
    fn weight_steps<'a, E: ChallengeField>(&'a self, block: &'a Resident, scales: &'a [E], w: &'a Buffer) -> Result<(Vec<Step<'a>>, Option<Step<'a>>), Error> {
        let (Some(prods), Some(tables)) = (&self.prods, &self.tables) else {
            return Err(Error::Shape("wiring blocks not placed".into()));
        };
        let offsets_at = 2 * block.words;
        let bytes = (block.words as u64) * (E::BYTES as u64);
        let writes = vec![Step::UploadAt(&block.routes, ((offsets_at + block.groups + 1) * 4) as u64, exts_as_bytes(scales)), Step::Zero(w, bytes)];
        let dispatch = (block.entries > 0)
            .then(|| -> Result<Step<'a>, Error> {
                Ok(Step::Dispatch(
                    Wide::SlabClaimWeights.at::<E>(),
                    vec![prods, &block.routes, tables, w],
                    [to_u32(block.entries, "entries")?, to_u32(block.groups, "groups")?, to_u32(offsets_at, "offsets")?, 2],
                    block.entries.div_ceil(128).min(4096) as u32,
                ))
            })
            .transpose()?;
        Ok((writes, dispatch))
    }

    /// The shared entries and tables go back to the pool with the last block.
    fn release_if_done(&mut self) {
        if self.blocks.iter().all(Option::is_none) {
            self.prods = None;
            self.tables = None;
        }
    }
}
