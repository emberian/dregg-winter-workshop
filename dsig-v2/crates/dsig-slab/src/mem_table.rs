//! Read/write memory over sparse keys on the words where its publishers hold them
//! ([`MemTable`]): one multiset channel ([`ChannelCo`]) over the accesses' tokens, and per access
//! two checker words that the publishers' own rows bound (`src < time`).
//!
//! Lean leads: `Dsig.Piop.MemCheck` states consistent memory (`Valid`: for every key, its
//! accesses in increasing time each read what the previous one wrote, the first its initial
//! value, and the final entries hold the last writes) and proves it from two checks
//! (`valid_of_checks`), and their completeness (`complete`, whose `srcOf`/`lastOf` are
//! [`MemTable::fill`]). `Dsig.Compiler.SlabMemory` puts it on words: `MemLayout` (the groups
//! below), the multiset call (`MemLayout.call`, this channel), the order rows
//! (`gtRows src gap time`, two AND rows the publisher's circuit includes for each access), and
//! `MemLayout.holds_of_sat`.
//!
//! **Groups.** Every record sits in a lane: a segment of `rows` lanes of `2^word_vars` words, a
//! record at fixed word offsets in each lane (`(lane << word_vars) + offset`), so a template with
//! several accesses per instance is several groups on one segment. An initial entry is
//! `(en, key, val)`, an access `(en, key, time, rd, wr, src, gap)`, a final entry
//! `(en, key, val, time)`; `en` is bit 0 of its word, `key` is `kw` words, values are `vw` words,
//! times are words. A read-only access names its read words as its written words.
//!
//! **Tokens** (`MemLayout.emitPorts`, `recvPorts`): emitted are every initial entry's
//! `key ++ val` (its time is the absent zero word) and every access's `key ++ wr ++ [time]`;
//! received are every access's `key ++ rd ++ [src]` and every final entry's
//! `key ++ val ++ [time]`. Disabled rows are factor one in the grand product.
//!
//! **Checker words.** [`MemTable::fill`] writes `src` (the time of the latest earlier enabled
//! access of the key, `0` for none), `gap = time - 1 - src`, and each final entry's `time` (the
//! time of its key's last access, `0` for none). Access times are words above zero, distinct per
//! key; a disabled access gets `src = 0`, `gap = time - 1`, so the publisher's rows hold for it
//! too.
//! [`MemTable::check`] says, without a proof, whether the published words are consistent memory
//! and which read is not.
//!
//! **Accesses ordered in pairs** ([`PairGroup`]; Lean `MemLayout.pairs`, `pairRows`): two accesses
//! of one lane whose times are below `2^32` publish their times as the halves of one word `time`
//! (`a` bits `0 .. 31`, `b` bits `32 .. 63`); the checker's `src` word holds both sources, one per
//! half, and its `carry` word the carries of `time + !src` in each half. The publisher's rows are
//! `pairRows time src carry`: one carry row with the half-local shift `sll32 1` and one row asking
//! each half's carry out to be one, so `src < time` in each half. The channel reads the times and
//! sources as 32-bit fields. Per access that is one checker word and one row, where an access
//! ordered alone takes two of each.
//!
//! **Spans** ([`SpanWrite`], [`SpanRead`]; Lean `MemLayout.spans`, `fresh`, `holds_of_sat`,
//! `MemBatch`): a span writes `n` cells at one time as BATCH PORTS of the channel
//! ([`ChannelBatch`]): row `i`'s key is a public `base + (i << stride_log)`, its written word a
//! run's word at an offset, its time one broadcast word, so nothing is committed per cell. A span
//! over cells written at one earlier time also receives `(key, rd, src)` per row, `rd` the earlier
//! writer's run; a span over fresh cells receives nothing, its cells joining the initial memory at
//! zero. One `gtRows src gap time` per span; [`MemTable::fill`] writes `src` (the cells' one
//! earlier time, zero for fresh) and `gap`, and refuses a span whose cells have two histories (the
//! caller splits it into pieces, the mixed cells as scalar accesses). Later scalar accesses of a
//! span's cells read what it wrote. [`MemTable::with_spans`] checks the fresh spans' key intervals
//! disjoint and unwrapped; publishers' keys may not lie in them.
//!
//! **Cells the table supplies** ([`ZeroCells`]; Lean `MemLayout.valid_of_sat_zero`,
//! `zero_nodup_of_lane_rows`): a memory that starts at zero on a region (svmexec's stack and
//! heap) needs no publisher for those keys. Every enabled access of a one-word key in the region
//! field that no publisher's initial entry holds gets a lane of its own: `(en, key, next, gap,
//! zero, val, time)`, where the initial entry is `key ++ [zero; vw]` (emitted after the
//! publishers'), the final entry `key ++ val ++ [time]` (received after the publishers'), `zero`
//! is a word the lanes fix to zero, and the lanes' rows are `gtRows next gap key` (keys strictly
//! decreasing by lane) and the region `fieldRow` on `key`, with `next` lane `r + 1`'s key by the
//! adjacent link (zero past the last lane). Unused lanes are disabled cells above the touched
//! ones. Publishers' keys must lie outside the region.

use std::collections::HashMap;

use crate::channel::{BatchField, ChannelBatch, ChannelCo, ChannelError, ChannelPort};
use crate::layout::{Layout, SegId};

/// Errors of [`MemTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MemTableError {
    /// A group's key or value word count is not the table's, its row count is not a power of
    /// two, or a final group has no time word.
    Shape,
    /// An access time is zero (`src < time` has no solution).
    ZeroTime { group: usize, row: usize },
    /// Two enabled accesses of one key at one time.
    SameTime { group: usize, row: usize },
    /// An enabled read is not the value the key holds at its time (`check`).
    Read { group: usize, row: usize },
    /// A final entry is not the last value of its key (`check`).
    Final { group: usize, row: usize },
    /// An enabled access of a key the initial entries lack (`check`).
    NoInitial { group: usize, row: usize },
    /// Two enabled initial entries of one key (`check`).
    InitialTwice { group: usize, row: usize },
    /// A publisher's enabled initial entry holds a key of the table's zero region (`check`).
    InitialInRegion { group: usize, row: usize },
    /// The table's cells cannot hold the touched cells: more of them than lanes, or no keys of
    /// the region left above them for the unused lanes.
    ZeroLanes,
    /// A span's field counts are not the table's widths, its row count exceeds its rows, or a
    /// fresh span's key is not one public key field.
    SpanShape { span: usize },
    /// Two fresh spans' key intervals meet, or one wraps around `2^64`.
    FreshOverlap { span: usize },
    /// A span's cells were last written at different times, or a fresh span's cell before it
    /// (`fill`, `check`).
    SpanHistory { span: usize, row: usize },
    Channel(ChannelError),
}

/// A segment of `rows` lanes of `2^word_vars` words each.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Lanes {
    pub seg: SegId,
    pub rows: usize,
    pub word_vars: usize,
}

impl Lanes {
    /// Table index of word `j` of lane `r`.
    pub fn word(&self, layout: &Layout, r: usize, j: usize) -> usize {
        layout.word_range(self.seg).start + (r << self.word_vars) + j
    }
}

/// Initial or final entries: `(en, key, val)` and, for a final entry, its `time` word.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntryGroup {
    pub lanes: Lanes,
    pub en: usize,
    pub key: Vec<usize>,
    pub val: Vec<usize>,
    pub time: Option<usize>,
}

/// Accesses: the publisher's `(en, key, time, rd, wr)` and the checker's `(src, gap)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccessGroup {
    pub lanes: Lanes,
    pub en: usize,
    pub key: Vec<usize>,
    pub time: usize,
    pub rd: Vec<usize>,
    pub wr: Vec<usize>,
    pub src: usize,
    pub gap: usize,
}

/// The publisher's words of an access other than its time (Lean `AccCore`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AccCore {
    pub en: usize,
    pub key: Vec<usize>,
    pub rd: Vec<usize>,
    pub wr: Vec<usize>,
}

/// Two accesses of a lane ordered together (Lean `PairPorts`): their times are the halves of the
/// publisher's word `time`, their sources the halves of the checker's word `src`, and `carry` is
/// the checker's carry word of both comparisons.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairGroup {
    pub lanes: Lanes,
    pub a: AccCore,
    pub b: AccCore,
    pub time: usize,
    pub src: usize,
    pub carry: usize,
}

/// A word of the table by segment and index (a span's time, `src` and `gap` words).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WordAt {
    pub seg: SegId,
    pub word: usize,
}

impl WordAt {
    fn index(self, layout: &Layout) -> usize {
        layout.word_range(self.seg).start + self.word
    }
}

/// **A span's write side** (Lean `SlabMemory.SpanW`): `n` accesses at the time in the word
/// `time`, row `i` of key fields `key` and written fields `wr` ([`BatchField`]: a public key
/// `base + (i << stride_log)`, a broadcast word, a run's words), in a batch port of
/// `2^row_vars` rows; the publisher's rows `gtRows src gap time` order it, `src` and `gap`
/// being checker words that [`MemTable::fill`] writes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanWrite {
    pub n: usize,
    pub row_vars: usize,
    pub key: Vec<BatchField>,
    pub time: WordAt,
    pub wr: Vec<BatchField>,
    pub src: WordAt,
    pub gap: WordAt,
}

/// **A span over cells written at one earlier time** (Lean `SlabMemory.SpanPorts`): its write
/// side and the fields `rd` of the words its cells held.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanRead {
    pub span: SpanWrite,
    pub rd: Vec<BatchField>,
}

/// Row `i`'s value of a batch field.
fn field_at(layout: &Layout, words: &[u64], f: &BatchField, i: usize) -> u64 {
    match *f {
        BatchField::Key { base, stride_log } => base.wrapping_add((i as u64) << stride_log),
        BatchField::Word { seg, word } => words[layout.word_range(seg).start + word],
        BatchField::Run { seg, at } => {
            let r = layout.word_range(seg);
            words.get(r.start + at + i).filter(|_| at + i < r.len()).copied().unwrap_or(0)
        }
    }
}

/// The carry word of a pair (Lean `pairCarry`): per 32-bit half, bit `i` is the carry out of bit
/// `i` of `time + !src`.
pub fn pair_carry(time: u64, src: u64) -> u64 {
    let half = |t: u32, x: u32| -> u32 {
        let y = !x;
        let s = t.wrapping_add(y);
        let cin = t ^ y ^ s;
        (t & y) | (cin & (t ^ y))
    };
    half(time as u32, src as u32) as u64 | (half((time >> 32) as u32, (src >> 32) as u32) as u64) << 32
}

/// Which bits of a word a field takes (Lean `SlabMemory.Sel`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Half {
    Full,
    Lo,
    Hi,
}

impl Half {
    fn of(self, x: u64) -> u64 {
        match self {
            Half::Full => x,
            Half::Lo => x & 0xFFFF_FFFF,
            Half::Hi => x >> 32,
        }
    }

    /// `(first bit, bits)` of the field in its word.
    fn bits(self) -> (usize, u8) {
        match self {
            Half::Full => (0, 64),
            Half::Lo => (0, 32),
            Half::Hi => (32, 32),
        }
    }
}

/// An access as fields (Lean `AccF`): a group of [`MemTable::acc`] or one side of a pair.
struct AccView<'a> {
    lanes: &'a Lanes,
    en: usize,
    key: &'a [usize],
    rd: &'a [usize],
    wr: &'a [usize],
    time: (usize, Half),
    src: (usize, Half),
}

/// A key field: one-word keys `k` with `(k >> shift) & mask == value` (Lean `fieldRow`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeyField {
    pub shift: u32,
    pub mask: u64,
    pub value: u64,
}

impl KeyField {
    pub fn holds(&self, key: u64) -> bool {
        (key >> self.shift) & self.mask == self.value
    }
}

/// Cells the table supplies at value zero, one per lane (Lean `ZeroPort`, `zeroLanes`): the
/// table's own `(en, key, next, gap, zero)` and the cell's final entry `(val, time)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZeroCells {
    pub lanes: Lanes,
    pub en: usize,
    pub key: usize,
    pub next: usize,
    pub gap: usize,
    pub zero: usize,
    pub val: Vec<usize>,
    pub time: usize,
    pub field: KeyField,
}

/// A read/write memory of `kw`-word keys and `vw`-word values (Lean `MemLayout`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MemTable {
    pub kw: usize,
    pub vw: usize,
    pub init: Vec<EntryGroup>,
    pub acc: Vec<AccessGroup>,
    pub pairs: Vec<PairGroup>,
    pub fin: Vec<EntryGroup>,
    pub zero: Option<ZeroCells>,
    /// Spans over cells written at one earlier time (Lean `MemLayout.spans`).
    pub spans: Vec<SpanRead>,
    /// Spans over fresh cells (Lean `MemLayout.fresh`): their cells join the initial memory at
    /// zero, and neither their initial tokens nor their reads are in the channel.
    pub fresh: Vec<SpanWrite>,
}

/// Where an enabled access sits: `(group, row)`.
type Loc = (usize, usize);

impl MemTable {
    /// A table of the given groups; checks the widths (Lean `MemLayout.WF`).
    pub fn new(
        kw: usize,
        vw: usize,
        init: Vec<EntryGroup>,
        acc: Vec<AccessGroup>,
        fin: Vec<EntryGroup>,
    ) -> Result<Self, MemTableError> {
        let rows_ok = |l: &Lanes| l.rows == 0 || l.rows.is_power_of_two();
        let entries_ok = |g: &EntryGroup| g.key.len() == kw && g.val.len() == vw && rows_ok(&g.lanes);
        let ok = init.iter().all(|g| entries_ok(g) && g.time.is_none())
            && fin.iter().all(|g| entries_ok(g) && g.time.is_some())
            && acc.iter().all(|g| g.key.len() == kw && g.rd.len() == vw && g.wr.len() == vw && rows_ok(&g.lanes));
        if !ok {
            return Err(MemTableError::Shape);
        }
        Ok(Self { kw, vw, init, acc, pairs: Vec::new(), fin, zero: None, spans: Vec::new(), fresh: Vec::new() })
    }

    /// The same table with accesses ordered in pairs ([`PairGroup`]).
    pub fn with_pairs(mut self, pairs: Vec<PairGroup>) -> Result<Self, MemTableError> {
        let core_ok = |c: &AccCore| c.key.len() == self.kw && c.rd.len() == self.vw && c.wr.len() == self.vw;
        if !pairs.iter().all(|p| core_ok(&p.a) && core_ok(&p.b) && (p.lanes.rows == 0 || p.lanes.rows.is_power_of_two())) {
            return Err(MemTableError::Shape);
        }
        self.pairs = pairs;
        Ok(self)
    }

    /// The same table with spans (Lean `MemLayout.spans`, `fresh`). A fresh span's key is one
    /// public key field; the fresh spans' key intervals are disjoint and do not wrap, which is
    /// the layout's half of the distinct initial keys (Lean `valid_of_sat_zero`'s `hfresh`).
    pub fn with_spans(mut self, spans: Vec<SpanRead>, fresh: Vec<SpanWrite>) -> Result<Self, MemTableError> {
        let write_ok = |s: &SpanWrite| s.key.len() == self.kw && s.wr.len() == self.vw && s.row_vars < 32 && s.n <= 1 << s.row_vars;
        for (k, p) in spans.iter().enumerate() {
            if !write_ok(&p.span) || p.rd.len() != self.vw {
                return Err(MemTableError::SpanShape { span: k });
            }
        }
        let mut intervals = Vec::with_capacity(fresh.len());
        for (k, s) in fresh.iter().enumerate() {
            let span = spans.len() + k;
            let [BatchField::Key { base, stride_log }] = s.key[..] else {
                return Err(MemTableError::SpanShape { span });
            };
            if !write_ok(s) || stride_log >= 64 {
                return Err(MemTableError::SpanShape { span });
            }
            let len = (s.n as u128) << stride_log;
            if s.n > 0 && u128::from(base) + len > 1u128 << 64 {
                return Err(MemTableError::FreshOverlap { span });
            }
            intervals.push((u128::from(base), u128::from(base) + len, span));
        }
        intervals.retain(|&(lo, hi, _)| hi > lo);
        intervals.sort_unstable();
        if let Some(w) = intervals.windows(2).find(|w| w[1].0 < w[0].1) {
            return Err(MemTableError::FreshOverlap { span: w[1].2 });
        }
        self.spans = spans;
        self.fresh = fresh;
        Ok(self)
    }

    /// Every span's write side: the spans over earlier cells, then the fresh ones (Lean
    /// `MemLayout.writes`).
    fn writes(&self) -> impl Iterator<Item = &SpanWrite> {
        self.spans.iter().map(|p| &p.span).chain(&self.fresh)
    }

    /// Whether a one-word key is a fresh span's cell.
    fn fresh_cell(&self, key: &[u64]) -> bool {
        self.fresh.iter().any(|s| {
            let [BatchField::Key { base, stride_log }] = s.key[..] else { return false };
            let off = key[0].wrapping_sub(base);
            off >> stride_log < s.n as u64 && off & ((1u64 << stride_log) - 1) == 0
        })
    }

    /// Row `i` of span `s` (in [`Self::writes`] order): its key, written and read words (zero
    /// for a fresh span).
    fn span_row(&self, layout: &Layout, words: &[u64], s: usize, i: usize) -> (Vec<u64>, Vec<u64>, Vec<u64>) {
        let w = self.writes().nth(s).expect("span index");
        let vals = |fs: &[BatchField]| fs.iter().map(|f| field_at(layout, words, f, i)).collect::<Vec<u64>>();
        let rd = self.spans.get(s).map_or_else(|| vec![0; self.vw], |p| vals(&p.rd));
        (vals(&w.key), vals(&w.wr), rd)
    }

    /// Every access as fields, in Lean `MemLayout.accs` order: the groups, then each pair's `a`
    /// and `b`. Errors name an access by its index here and its row.
    fn views(&self) -> Vec<AccView<'_>> {
        let mut v: Vec<AccView<'_>> = self
            .acc
            .iter()
            .map(|g| AccView { lanes: &g.lanes, en: g.en, key: &g.key, rd: &g.rd, wr: &g.wr, time: (g.time, Half::Full), src: (g.src, Half::Full) })
            .collect();
        for p in &self.pairs {
            for (c, h) in [(&p.a, Half::Lo), (&p.b, Half::Hi)] {
                v.push(AccView { lanes: &p.lanes, en: c.en, key: &c.key, rd: &c.rd, wr: &c.wr, time: (p.time, h), src: (p.src, h) });
            }
        }
        v
    }

    /// The same table with cells it supplies at value zero on the region `cells.field` (one-word
    /// keys only).
    pub fn with_zero_cells(mut self, cells: ZeroCells) -> Result<Self, MemTableError> {
        if self.kw != 1 || cells.val.len() != self.vw || !(cells.lanes.rows == 0 || cells.lanes.rows.is_power_of_two()) {
            return Err(MemTableError::Shape);
        }
        self.zero = Some(cells);
        Ok(self)
    }

    /// The multiset channel (Lean `MemLayout.call`): emit ports `init` then `acc`, receive ports
    /// `acc` then `fin`, in group order.
    pub fn channel(&self) -> Result<ChannelCo, MemTableError> {
        let port = |l: &Lanes, en: usize, words: Vec<usize>| {
            ChannelPort::from_word_layout(l.seg, l.rows, l.word_vars, en, 0, &words).map_err(MemTableError::Channel)
        };
        let cat = |parts: &[&[usize]]| parts.concat();
        let mut emit = Vec::new();
        for g in &self.init {
            emit.push(port(&g.lanes, g.en, cat(&[&g.key, &g.val]))?);
        }
        if let Some(z) = &self.zero {
            emit.push(port(&z.lanes, z.en, cat(&[&[z.key], &vec![z.zero; self.vw]]))?);
        }
        let fields = |l: &Lanes, en: usize, words: &[usize], last: (usize, Half)| {
            let mut f: Vec<(usize, usize, u8)> = words.iter().map(|&j| (j, 0, 64)).collect();
            let (lo, bits) = last.1.bits();
            f.push((last.0, lo, bits));
            ChannelPort::from_word_fields(l.seg, l.rows, l.word_vars, en, 0, &f).map_err(MemTableError::Channel)
        };
        let views = self.views();
        for v in &views {
            emit.push(fields(v.lanes, v.en, &cat(&[v.key, v.wr]), v.time)?);
        }
        let mut recv = Vec::new();
        for v in &views {
            recv.push(fields(v.lanes, v.en, &cat(&[v.key, v.rd]), v.src)?);
        }
        for g in &self.fin {
            let time = g.time.ok_or(MemTableError::Shape)?;
            recv.push(port(&g.lanes, g.en, cat(&[&g.key, &g.val, &[time]]))?);
        }
        if let Some(z) = &self.zero {
            recv.push(port(&z.lanes, z.en, cat(&[&[z.key], &z.val, &[z.time]]))?);
        }
        let word = |w: WordAt| BatchField::Word { seg: w.seg, word: w.word };
        let emit_batches = self
            .writes()
            .map(|s| ChannelBatch { n: s.n, row_vars: s.row_vars, fields: [&s.key[..], &s.wr, &[word(s.time)]].concat() })
            .collect();
        let recv_batches = self
            .spans
            .iter()
            .map(|p| ChannelBatch { n: p.span.n, row_vars: p.span.row_vars, fields: [&p.span.key[..], &p.rd, &[word(p.span.src)]].concat() })
            .collect();
        Ok(ChannelCo::new(emit, recv).map_err(MemTableError::Channel)?.with_batches(emit_batches, recv_batches))
    }

    fn read(layout: &Layout, words: &[u64], l: &Lanes, r: usize, idx: &[usize]) -> Vec<u64> {
        idx.iter().map(|&j| words[l.word(layout, r, j)]).collect()
    }

    /// The words an access at `loc` wrote and read: a scalar access's (group below the views'
    /// count) or a span row's.
    fn access_words(&self, layout: &Layout, words: &[u64], views: &[AccView<'_>], (g, r): Loc) -> (Vec<u64>, Vec<u64>) {
        match views.get(g) {
            Some(v) => (Self::read(layout, words, v.lanes, r, v.wr), Self::read(layout, words, v.lanes, r, v.rd)),
            None => {
                let (_, wr, rd) = self.span_row(layout, words, g - views.len(), r);
                (wr, rd)
            }
        }
    }

    /// Every enabled access by key, in increasing time (span rows as group `views + span`);
    /// refuses a zero time and two accesses of one key at one time.
    fn accesses_by_key(&self, layout: &Layout, words: &[u64]) -> Result<HashMap<Vec<u64>, Vec<(u64, Loc)>>, MemTableError> {
        let mut by_key: HashMap<Vec<u64>, Vec<(u64, Loc)>> = HashMap::new();
        for (g, v) in self.views().iter().enumerate() {
            let l = v.lanes;
            for r in 0..l.rows {
                let time = v.time.1.of(words[l.word(layout, r, v.time.0)]);
                if time == 0 {
                    return Err(MemTableError::ZeroTime { group: g, row: r });
                }
                if words[l.word(layout, r, v.en)] & 1 == 1 {
                    by_key.entry(Self::read(layout, words, l, r, v.key)).or_default().push((time, (g, r)));
                }
            }
        }
        let nv = self.views().len();
        for (s, w) in self.writes().enumerate() {
            let time = words[w.time.index(layout)];
            if time == 0 {
                return Err(MemTableError::ZeroTime { group: nv + s, row: 0 });
            }
            for i in 0..w.n {
                by_key.entry(self.span_row(layout, words, s, i).0).or_default().push((time, (nv + s, i)));
            }
        }
        for list in by_key.values_mut() {
            list.sort_unstable();
            if let Some(w) = list.windows(2).find(|w| w[0].0 == w[1].0) {
                let (group, row) = w[1].1;
                return Err(MemTableError::SameTime { group, row });
            }
        }
        Ok(by_key)
    }

    /// The publishers' enabled initial entries by key; refuses a key twice and, with zero cells,
    /// a key of their region.
    fn initial(&self, layout: &Layout, words: &[u64]) -> Result<HashMap<Vec<u64>, Vec<u64>>, MemTableError> {
        let mut initial: HashMap<Vec<u64>, Vec<u64>> = HashMap::new();
        for (g, grp) in self.init.iter().enumerate() {
            let l = &grp.lanes;
            for r in 0..l.rows {
                if words[l.word(layout, r, grp.en)] & 1 == 1 {
                    let key = Self::read(layout, words, l, r, &grp.key);
                    if self.zero.as_ref().is_some_and(|z| z.field.holds(key[0])) || (self.kw == 1 && self.fresh_cell(&key)) {
                        return Err(MemTableError::InitialInRegion { group: g, row: r });
                    }
                    if initial.insert(key, Self::read(layout, words, l, r, &grp.val)).is_some() {
                        return Err(MemTableError::InitialTwice { group: g, row: r });
                    }
                }
            }
        }
        Ok(initial)
    }

    /// The table's cells, lane by lane: the touched keys of the region no publisher holds, in
    /// decreasing order after the unused lanes' keys (the next keys of the region above them).
    fn zero_keys(&self, z: &ZeroCells, by_key: &HashMap<Vec<u64>, Vec<(u64, Loc)>>, initial: &HashMap<Vec<u64>, Vec<u64>>) -> Result<Vec<(u64, bool)>, MemTableError> {
        let mut touched: Vec<u64> =
            by_key.keys().filter(|k| z.field.holds(k[0]) && !initial.contains_key(*k) && !self.fresh_cell(k)).map(|k| k[0]).collect();
        touched.sort_unstable_by(|a, b| b.cmp(a));
        let rows = z.lanes.rows;
        if touched.len() > rows {
            return Err(MemTableError::ZeroLanes);
        }
        // Unused lanes take the region's next keys above the touched ones (from the region's
        // first key when nothing is touched); the last lane's key must be above zero.
        let start = match touched.first() {
            Some(&t) => t.checked_add(1).ok_or(MemTableError::ZeroLanes)?,
            None => z.field.value.checked_shl(z.field.shift).ok_or(MemTableError::ZeroLanes)?,
        };
        let mut keys = Vec::with_capacity(rows);
        for i in (0..rows - touched.len()).rev() {
            let k = start.checked_add(i as u64).ok_or(MemTableError::ZeroLanes)?;
            if !z.field.holds(k) {
                return Err(MemTableError::ZeroLanes);
            }
            keys.push((k, false));
        }
        keys.extend(touched.into_iter().map(|k| (k, true)));
        if keys.last().is_some_and(|&(k, _)| k == 0) {
            return Err(MemTableError::ZeroLanes);
        }
        Ok(keys)
    }

    /// Write the checker words (Lean `MemCheck.srcOf`, `lastOf`): each access's `src` and `gap`,
    /// each final entry's `time`, and the table's own cells' lanes. Satisfies the channel exactly
    /// when the published words are consistent memory ([`Self::check`]), and the order rows
    /// always.
    pub fn fill(&self, layout: &Layout, words: &mut [u64]) -> Result<(), MemTableError> {
        let by_key = self.accesses_by_key(layout, words)?;
        let views = self.views();
        // Each access's source time, zero for a disabled access or a key's first.
        let mut src: Vec<Vec<u64>> = views.iter().map(|v| v.lanes.rows).chain(self.writes().map(|w| w.n)).map(|n| vec![0; n]).collect();
        for list in by_key.values() {
            let mut prev = 0u64;
            for &(time, (g, r)) in list {
                src[g][r] = prev;
                prev = time;
            }
        }
        // A span's cells were all last written at one time (zero for a fresh span's): its `src`.
        for (s, w) in self.writes().enumerate() {
            let rows = &src[views.len() + s];
            let first = rows.first().copied().unwrap_or(0);
            let fresh = s >= self.spans.len();
            if let Some(row) = rows.iter().position(|&x| x != first || (fresh && x != 0)) {
                return Err(MemTableError::SpanHistory { span: s, row });
            }
            let time = words[w.time.index(layout)];
            words[w.src.index(layout)] = first;
            words[w.gap.index(layout)] = time - 1 - first;
        }
        for (g, grp) in self.acc.iter().enumerate() {
            let l = &grp.lanes;
            for r in 0..l.rows {
                let time = words[l.word(layout, r, grp.time)];
                words[l.word(layout, r, grp.src)] = src[g][r];
                words[l.word(layout, r, grp.gap)] = time - 1 - src[g][r];
            }
        }
        for (k, p) in self.pairs.iter().enumerate() {
            let (ga, gb) = (self.acc.len() + 2 * k, self.acc.len() + 2 * k + 1);
            let l = &p.lanes;
            for r in 0..l.rows {
                let x = src[ga][r] | src[gb][r] << 32;
                words[l.word(layout, r, p.src)] = x;
                words[l.word(layout, r, p.carry)] = pair_carry(words[l.word(layout, r, p.time)], x);
            }
        }
        for grp in &self.fin {
            let l = &grp.lanes;
            let t = grp.time.ok_or(MemTableError::Shape)?;
            for r in 0..l.rows {
                let key = Self::read(layout, words, l, r, &grp.key);
                let last = by_key.get(&key).and_then(|v| v.last()).map_or(0, |&(time, _)| time);
                words[l.word(layout, r, t)] = last;
            }
        }
        if let Some(z) = &self.zero {
            let initial = self.initial(layout, words)?;
            let keys = self.zero_keys(z, &by_key, &initial)?;
            let l = &z.lanes;
            for (r, &(key, en)) in keys.iter().enumerate() {
                let next = keys.get(r + 1).map_or(0, |&(k, _)| k);
                let (val, time) = match by_key.get(&vec![key]).and_then(|v| v.last()) {
                    Some(&(time, loc)) => (self.access_words(layout, words, &views, loc).0, time),
                    None => (vec![0; self.vw], 0),
                };
                words[l.word(layout, r, z.en)] = en as u64;
                words[l.word(layout, r, z.key)] = key;
                words[l.word(layout, r, z.next)] = next;
                words[l.word(layout, r, z.gap)] = key - next - 1;
                words[l.word(layout, r, z.zero)] = 0;
                for (&j, x) in z.val.iter().zip(val) {
                    words[l.word(layout, r, j)] = x;
                }
                words[l.word(layout, r, z.time)] = time;
            }
        }
        Ok(())
    }

    /// Whether the published words are consistent memory (Lean `MemCheck.Valid` with distinct
    /// initial keys and distinct final keys): no proof, the first read or final entry that is
    /// not, for a witness generator to report.
    pub fn check(&self, layout: &Layout, words: &[u64]) -> Result<(), MemTableError> {
        let initial = self.initial(layout, words)?;
        let by_key = self.accesses_by_key(layout, words)?;
        if let Some(z) = &self.zero {
            self.zero_keys(z, &by_key, &initial)?;
        }
        let views = self.views();
        let mut last: HashMap<&Vec<u64>, Vec<u64>> = HashMap::new();
        for (key, list) in &by_key {
            let supplied = (self.zero.as_ref().is_some_and(|z| z.field.holds(key[0])) || (self.kw == 1 && self.fresh_cell(key)))
                .then(|| vec![0; self.vw]);
            let Some(mut cur) = initial.get(key).cloned().or(supplied) else {
                let (group, row) = list[0].1;
                return Err(MemTableError::NoInitial { group, row });
            };
            for &(_, (g, r)) in list {
                let (wr, rd) = self.access_words(layout, words, &views, (g, r));
                if rd != cur {
                    return Err(MemTableError::Read { group: g, row: r });
                }
                cur = wr;
            }
            last.insert(key, cur);
        }
        for (g, grp) in self.fin.iter().enumerate() {
            let l = &grp.lanes;
            for r in 0..l.rows {
                if words[l.word(layout, r, grp.en)] & 1 == 1 {
                    let key = Self::read(layout, words, l, r, &grp.key);
                    let want = last.get(&key).or_else(|| initial.get(&key));
                    if want != Some(&Self::read(layout, words, l, r, &grp.val)) {
                        return Err(MemTableError::Final { group: g, row: r });
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::slab::{Bits, CoProver, CoVerifier, SlabProver, SlabVerifier};
    use dsig_binfield::{BinTarget, BinTranscript};
    use dsig_field::rng::XofRng;

    /// A sparse memory of `keys` two-word keys and three-word values, `accesses` accesses in
    /// lanes of 16 words (`en, key0, key1, time, rd0..2, wr0..2, src, gap`), every key initial and
    /// final in lanes of 8 words (`en, key0, key1, val0..2, time`).
    struct Fixture {
        layout: Layout,
        table: MemTable,
        words: Vec<u64>,
    }

    fn fixture(log_keys: usize, log_acc: usize, seed: u64) -> Fixture {
        let (nk, na) = (1usize << log_keys, 1usize << log_acc);
        let layout = Layout::new(&[("init", 6 + 3 + log_keys), ("acc", 6 + 4 + log_acc), ("fin", 6 + 3 + log_keys)]).unwrap();
        let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
        let entry = |l: Lanes, time: Option<usize>| EntryGroup { lanes: l, en: 0, key: vec![1, 2], val: vec![3, 4, 5], time };
        let acc = AccessGroup {
            lanes: lanes("acc", na, 4),
            en: 0,
            key: vec![1, 2],
            time: 3,
            rd: vec![4, 5, 6],
            wr: vec![7, 8, 9],
            src: 10,
            gap: 11,
        };
        let table = MemTable::new(
            2,
            3,
            vec![entry(lanes("init", nk, 3), None)],
            vec![acc.clone()],
            vec![entry(lanes("fin", nk, 3), Some(6))],
        )
        .unwrap();
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let key_of = |i: usize| [0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1), seed ^ (i as u64)];
        let mut mem: Vec<[u64; 3]> = (0..nk).map(|_| [rng.next_u64(), rng.next_u64(), rng.next_u64()]).collect();
        let mut words = vec![0u64; layout.words()];
        let init = &table.init[0].lanes;
        for (i, v) in mem.iter().enumerate() {
            let row = [1, key_of(i)[0], key_of(i)[1], v[0], v[1], v[2]];
            for (j, x) in row.into_iter().enumerate() {
                words[init.word(&layout, i, j)] = x;
            }
        }
        // Access `a` is at position `a / 2` (two accesses per operation, distinct keys), time
        // `2 * position + 1`; every fourth is disabled; every third writes.
        let al = &acc.lanes;
        let mut prev_k = usize::MAX;
        for a in 0..na {
            let k = (rng.next_u64() as usize) % nk;
            let k = if a % 2 == 1 && k == prev_k { (k + 1) % nk } else { k };
            prev_k = k;
            let time = 2 * (a / 2) as u64 + 1;
            let en = a % 4 != 3;
            let rd = if en { mem[k] } else { [rng.next_u64(); 3] };
            let wr = if en && a % 3 == 0 { [rng.next_u64(), rng.next_u64(), rng.next_u64()] } else { rd };
            if en {
                mem[k] = wr;
            }
            let row = [en as u64, key_of(k)[0], key_of(k)[1], time, rd[0], rd[1], rd[2], wr[0], wr[1], wr[2]];
            for (j, x) in row.into_iter().enumerate() {
                words[al.word(&layout, a, j)] = x;
            }
        }
        let fin = &table.fin[0].lanes;
        for (i, v) in mem.iter().enumerate() {
            let row = [1, key_of(i)[0], key_of(i)[1], v[0], v[1], v[2]];
            for (j, x) in row.into_iter().enumerate() {
                words[fin.word(&layout, i, j)] = x;
            }
        }
        table.fill(&layout, &mut words).unwrap();
        Fixture { layout, table, words }
    }

    /// The channel's own proof and its claims (no commitment).
    fn prove_channel(f: &Fixture) -> Result<(), ChannelError> {
        let co = f.table.channel().unwrap();
        let bits = Bits { layout: &f.layout, words: &f.words };
        let mut t = BinTranscript::new(b"mem-table-test");
        let (proof, claims) = co.prove(&bits, &mut XofRng::from_seed([7; 32]), &mut t)?;
        let mut tv = BinTranscript::new(b"mem-table-test");
        assert_eq!(claims, co.verify(&f.layout, &proof, &mut tv)?);
        Ok(())
    }

    /// Committed, proved, opened and verified: the channel's claims hold of the committed words.
    fn roundtrip(f: &Fixture) {
        let co = f.table.channel().unwrap();
        let mut t = BinTranscript::new(b"mem-table-roundtrip");
        let mut sp = SlabProver::commit(f.layout.clone(), f.words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"mem", &mut t).unwrap();
        let proof = sp.run(&co, &mut XofRng::from_seed([8; 32]), &mut t).unwrap();
        let opening = sp.open(&mut t).unwrap();
        let mut tv = BinTranscript::new(b"mem-table-roundtrip");
        let mut sv = SlabVerifier::new(f.layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Offchain, b"mem", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();
    }

    #[test]
    fn consistent_memory_fills_checker_words_and_proves() {
        let f = fixture(6, 9, 3);
        f.table.check(&f.layout, &f.words).unwrap();
        let acc = &f.table.acc[0];
        for r in 0..acc.lanes.rows {
            let w = |j| f.words[acc.lanes.word(&f.layout, r, j)];
            assert_eq!(w(acc.time) & 1, 1);
            assert_eq!(w(acc.src) + w(acc.gap) + 1, w(acc.time), "src < time with gap = time - 1 - src");
        }
        roundtrip(&f);
    }

    #[test]
    fn a_read_of_an_older_value_unbalances_the_channel() {
        let mut f = fixture(6, 9, 5);
        // The first enabled read of a key written before it: make it read what was there before.
        let acc = f.table.acc[0].clone();
        let r = (0..acc.lanes.rows)
            .find(|&r| {
                let w = |j| f.words[acc.lanes.word(&f.layout, r, j)];
                w(acc.en) & 1 == 1 && w(acc.src) != 0
            })
            .unwrap();
        let rd0 = acc.lanes.word(&f.layout, r, acc.rd[0]);
        f.words[rd0] ^= 1;
        assert!(matches!(f.table.check(&f.layout, &f.words), Err(MemTableError::Read { .. })));
        f.table.fill(&f.layout, &mut f.words).unwrap();
        assert_eq!(prove_channel(&f), Err(ChannelError::ProductMismatch));
    }

    #[test]
    fn two_accesses_of_one_key_at_one_time_are_refused() {
        let mut f = fixture(4, 6, 9);
        let acc = f.table.acc[0].clone();
        let w = |words: &Vec<u64>, r: usize, j: usize| words[acc.lanes.word(&f.layout, r, j)];
        let (a, b) = (0, 1);
        for j in [acc.en, acc.key[0], acc.key[1], acc.time] {
            let v = w(&f.words, a, j);
            f.words[acc.lanes.word(&f.layout, b, j)] = v;
        }
        assert!(matches!(f.table.fill(&f.layout, &mut f.words), Err(MemTableError::SameTime { .. })));
    }

    /// svmexec's shape: one-word keys `run << 48 | address`, one-word values; published cells in
    /// the input region (address bits 33-35 = 0b010), stack and heap cells (0b001) supplied by the
    /// table at zero. Lanes of 16 words for accesses (`en, key, time, rd, wr, src, gap`), 8 for
    /// entries (`en, key, val, time`) and for the table's cells (`en, key, next, gap, zero, val,
    /// time`).
    fn zero_fixture(log_acc: usize, seed: u64) -> Fixture {
        let na = 1usize << log_acc;
        let (np, nz) = (16usize, 64usize);
        let layout = Layout::new(&[("init", 6 + 3 + 4), ("acc", 6 + 4 + log_acc), ("fin", 6 + 3 + 4), ("zero", 6 + 3 + 6)]).unwrap();
        let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
        let entry = |l: Lanes, time: Option<usize>| EntryGroup { lanes: l, en: 0, key: vec![1], val: vec![2], time };
        let acc = AccessGroup { lanes: lanes("acc", na, 4), en: 0, key: vec![1], time: 2, rd: vec![3], wr: vec![4], src: 5, gap: 6 };
        let field = KeyField { shift: 33, mask: 0b111, value: 0b001 };
        let cells = ZeroCells { lanes: lanes("zero", nz, 3), en: 0, key: 1, next: 2, gap: 3, zero: 4, val: vec![5], time: 6, field };
        let table = MemTable::new(1, 1, vec![entry(lanes("init", np, 3), None)], vec![acc.clone()], vec![entry(lanes("fin", np, 3), Some(3))])
            .unwrap()
            .with_zero_cells(cells)
            .unwrap();
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let run = |i: u64| (i % 3) << 48;
        let published = |i: usize| run(i as u64) | 0x4_0000_0000 | (8 * i as u64);
        let stack = |i: usize| run(i as u64) | 0x2_0000_0000 | (8 * (i as u64 % 20));
        let mut mem: HashMap<u64, u64> = HashMap::new();
        let mut words = vec![0u64; layout.words()];
        let init = &table.init[0].lanes;
        for i in 0..np {
            let v = rng.next_u64();
            mem.insert(published(i), v);
            for (j, x) in [1, published(i), v].into_iter().enumerate() {
                words[init.word(&layout, i, j)] = x;
            }
        }
        // One access per operation, time `2 * a + 1`; every other access is to a stack cell;
        // every third writes; every fifth is disabled.
        for a in 0..na {
            let k = if a % 2 == 0 { stack(rng.next_u64() as usize % 40) } else { published(rng.next_u64() as usize % np) };
            let en = a % 5 != 4;
            let rd = if en { mem.get(&k).copied().unwrap_or(0) } else { rng.next_u64() };
            let wr = if en && a % 3 == 0 { rng.next_u64() } else { rd };
            if en {
                mem.insert(k, wr);
            }
            for (j, x) in [en as u64, k, 2 * a as u64 + 1, rd, wr].into_iter().enumerate() {
                words[acc.lanes.word(&layout, a, j)] = x;
            }
        }
        let fin = &table.fin[0].lanes;
        for i in 0..np {
            for (j, x) in [1, published(i), mem[&published(i)]].into_iter().enumerate() {
                words[fin.word(&layout, i, j)] = x;
            }
        }
        table.fill(&layout, &mut words).unwrap();
        Fixture { layout, table, words }
    }

    #[test]
    fn zero_cells_fill_decreasing_lanes_in_their_region_and_prove() {
        let f = zero_fixture(8, 13);
        f.table.check(&f.layout, &f.words).unwrap();
        let z = f.table.zero.as_ref().unwrap();
        let w = |r: usize, j: usize| f.words[z.lanes.word(&f.layout, r, j)];
        let mut enabled = 0;
        for r in 0..z.lanes.rows {
            let next = if r + 1 < z.lanes.rows { w(r + 1, z.key) } else { 0 };
            assert_eq!(w(r, z.next), next, "the adjacent link's word");
            assert_eq!(w(r, z.next) + w(r, z.gap) + 1, w(r, z.key), "gtRows next gap key");
            assert!(z.field.holds(w(r, z.key)), "fieldRow on the key");
            assert_eq!(w(r, z.zero), 0);
            enabled += w(r, z.en) as usize;
        }
        assert!(enabled > 0 && enabled < z.lanes.rows);
        roundtrip(&f);
    }

    #[test]
    fn a_first_read_of_a_zero_cell_that_is_not_zero_unbalances_the_channel() {
        let mut f = zero_fixture(7, 17);
        let acc = f.table.acc[0].clone();
        let z = f.table.zero.clone().unwrap();
        let r = (0..acc.lanes.rows)
            .find(|&r| {
                let w = |j| f.words[acc.lanes.word(&f.layout, r, j)];
                w(acc.en) & 1 == 1 && w(acc.src) == 0 && z.field.holds(w(acc.key[0]))
            })
            .unwrap();
        f.words[acc.lanes.word(&f.layout, r, acc.rd[0])] ^= 1;
        assert!(matches!(f.table.check(&f.layout, &f.words), Err(MemTableError::Read { .. })));
        f.table.fill(&f.layout, &mut f.words).unwrap();
        assert_eq!(prove_channel(&f), Err(ChannelError::ProductMismatch));
    }

    #[test]
    fn a_published_key_in_the_zero_region_is_refused() {
        let mut f = zero_fixture(6, 19);
        let init = f.table.init[0].lanes;
        f.words[init.word(&f.layout, 3, 1)] = 0x2_0000_1000;
        assert!(matches!(f.table.check(&f.layout, &f.words), Err(MemTableError::InitialInRegion { .. })));
    }

    /// Accesses ordered in pairs: one-word keys and values, lanes of 16 words
    /// (`en_a, key_a, rd_a, wr_a, en_b, key_b, rd_b, wr_b, time, src, carry`); both accesses of a
    /// lane are one operation at time `2 * lane + 1` (both halves of `time`), of distinct keys.
    fn pair_fixture(log_keys: usize, log_lanes: usize, seed: u64) -> Fixture {
        let (nk, nl) = (1usize << log_keys, 1usize << log_lanes);
        let layout = Layout::new(&[("init", 6 + 2 + log_keys), ("pairs", 6 + 4 + log_lanes), ("fin", 6 + 2 + log_keys)]).unwrap();
        let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
        let entry = |l: Lanes, time: Option<usize>| EntryGroup { lanes: l, en: 0, key: vec![1], val: vec![2], time };
        let core = |o: usize| AccCore { en: o, key: vec![o + 1], rd: vec![o + 2], wr: vec![o + 3] };
        let pair = PairGroup { lanes: lanes("pairs", nl, 4), a: core(0), b: core(4), time: 8, src: 9, carry: 10 };
        let table = MemTable::new(1, 1, vec![entry(lanes("init", nk, 2), None)], vec![], vec![entry(lanes("fin", nk, 2), Some(3))])
            .unwrap()
            .with_pairs(vec![pair.clone()])
            .unwrap();
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let key_of = |i: usize| 0x9E37_79B9_7F4A_7C15u64.wrapping_mul(i as u64 + 1) ^ seed;
        let mut mem: Vec<u64> = (0..nk).map(|_| rng.next_u64()).collect();
        let mut words = vec![0u64; layout.words()];
        let (init, fin) = (table.init[0].lanes, table.fin[0].lanes);
        for (i, &v) in mem.iter().enumerate() {
            for (j, x) in [1, key_of(i), v].into_iter().enumerate() {
                words[init.word(&layout, i, j)] = x;
            }
        }
        // Every fourth access is disabled, every third writes.
        let pl = pair.lanes;
        for r in 0..nl {
            let t = 2 * r as u64 + 1;
            words[pl.word(&layout, r, pair.time)] = t | t << 32;
            let ka = (rng.next_u64() as usize) % nk;
            let kb = (ka + 1 + (rng.next_u64() as usize) % (nk - 1)) % nk;
            for (side, (o, k)) in [(0usize, ka), (4usize, kb)].into_iter().enumerate() {
                let a = 2 * r + side;
                let en = a % 4 != 3;
                let rd = if en { mem[k] } else { rng.next_u64() };
                let wr = if en && a % 3 == 0 { rng.next_u64() } else { rd };
                if en {
                    mem[k] = wr;
                }
                for (j, x) in [en as u64, key_of(k), rd, wr].into_iter().enumerate() {
                    words[pl.word(&layout, r, o + j)] = x;
                }
            }
        }
        for (i, &v) in mem.iter().enumerate() {
            for (j, x) in [1, key_of(i), v].into_iter().enumerate() {
                words[fin.word(&layout, i, j)] = x;
            }
        }
        table.fill(&layout, &mut words).unwrap();
        Fixture { layout, table, words }
    }

    /// Lean `pairRows`'s carry row, per 32-bit half: `(t ^ L) & (!x ^ L) = c ^ L` with
    /// `L = c << 1` inside each half.
    fn pair_rows_hold(t: u64, x: u64, c: u64) -> bool {
        let l = (c << 1) & 0xFFFF_FFFE_FFFF_FFFE;
        let carry_row = ((t ^ l) & (!x ^ l)) ^ (c ^ l) == 0;
        let top_row = (c >> 31) & 0x1_0000_0001 == 0x1_0000_0001;
        carry_row && top_row
    }

    #[test]
    fn pair_carry_satisfies_the_pair_rows_exactly_when_each_half_is_ordered() {
        let mut rng = XofRng::from_seed([21; 32]);
        for i in 0..4096u64 {
            let (t, x) = (rng.next_u64(), rng.next_u64());
            let (t, x) = if i % 2 == 0 { (t, x) } else { (t, (x & 0xFFFF_FFFF_0000_0000) | (t & 0xFFFF_FFFF).saturating_sub(1 + (x & 7))) };
            let ordered = (x as u32) < (t as u32) && ((x >> 32) as u32) < ((t >> 32) as u32);
            assert_eq!(pair_rows_hold(t, x, pair_carry(t, x)), ordered, "t={t:#x} x={x:#x}");
        }
    }

    #[test]
    fn paired_accesses_fill_one_source_and_one_carry_word_and_prove() {
        let f = pair_fixture(5, 8, 23);
        f.table.check(&f.layout, &f.words).unwrap();
        let p = &f.table.pairs[0];
        for r in 0..p.lanes.rows {
            let w = |j| f.words[p.lanes.word(&f.layout, r, j)];
            assert!(pair_rows_hold(w(p.time), w(p.src), w(p.carry)), "pairRows hold in lane {r}");
        }
        roundtrip(&f);
    }

    #[test]
    fn a_paired_read_of_an_older_value_unbalances_the_channel() {
        let mut f = pair_fixture(5, 7, 29);
        let p = f.table.pairs[0].clone();
        let r = (0..p.lanes.rows)
            .find(|&r| {
                let w = |j| f.words[p.lanes.word(&f.layout, r, j)];
                w(p.b.en) & 1 == 1 && w(p.src) >> 32 != 0
            })
            .unwrap();
        f.words[p.lanes.word(&f.layout, r, p.b.rd[0])] ^= 1;
        assert!(matches!(f.table.check(&f.layout, &f.words), Err(MemTableError::Read { .. })));
        f.table.fill(&f.layout, &mut f.words).unwrap();
        assert_eq!(prove_channel(&f), Err(ChannelError::ProductMismatch));
    }

    /// A fresh span `F` (time 1) writes 12 heap cells `H + 8 i` from the run at word 3, a span
    /// `S` (time 5) overwrites `F`'s cells 2..8 from the run at word 40 (reading `F`'s words),
    /// then scalar accesses (times 7, 9, ...) read and write the heap cells; every cell has a
    /// final entry. Lanes of 16 words for accesses (`en, key, time, rd, wr, src, gap`), 8 for
    /// final entries (`en, key, val, time`).
    fn span_fixture(seed: u64) -> Fixture {
        const H: u64 = 0x3_0000_0040;
        let layout = Layout::new(&[("runs", 6 + 6), ("spanw", 6 + 3), ("acc", 6 + 4 + 5), ("fin", 6 + 3 + 4)]).unwrap();
        let (runs, spanw) = (layout.id("runs").unwrap(), layout.id("spanw").unwrap());
        let lanes = |name: &str, rows: usize, word_vars: usize| Lanes { seg: layout.id(name).unwrap(), rows, word_vars };
        let acc = AccessGroup { lanes: lanes("acc", 32, 4), en: 0, key: vec![1], time: 2, rd: vec![3], wr: vec![4], src: 5, gap: 6 };
        let fin = EntryGroup { lanes: lanes("fin", 16, 3), en: 0, key: vec![1], val: vec![2], time: Some(3) };
        let at = |word: usize| WordAt { seg: spanw, word };
        let f = SpanWrite {
            n: 12,
            row_vars: 4,
            key: vec![BatchField::Key { base: H, stride_log: 3 }],
            time: at(0),
            wr: vec![BatchField::Run { seg: runs, at: 3 }],
            src: at(1),
            gap: at(2),
        };
        let sp = SpanRead {
            span: SpanWrite {
                n: 6,
                row_vars: 3,
                key: vec![BatchField::Key { base: H + 16, stride_log: 3 }],
                time: at(3),
                wr: vec![BatchField::Run { seg: runs, at: 40 }],
                src: at(4),
                gap: at(5),
            },
            rd: vec![BatchField::Run { seg: runs, at: 5 }],
        };
        let table = MemTable::new(1, 1, vec![], vec![acc.clone()], vec![fin.clone()]).unwrap().with_spans(vec![sp], vec![f]).unwrap();
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        let mut words = vec![0u64; layout.words()];
        let r0 = layout.word_range(runs).start;
        for w in 0..64 {
            words[r0 + w] = rng.next_u64();
        }
        let s0 = layout.word_range(spanw).start;
        words[s0] = 1;
        words[s0 + 3] = 5;
        let mut mem: HashMap<u64, u64> = HashMap::new();
        for i in 0..12u64 {
            mem.insert(H + 8 * i, words[r0 + 3 + i as usize]);
        }
        for i in 0..6u64 {
            mem.insert(H + 16 + 8 * i, words[r0 + 40 + i as usize]);
        }
        for a in 0..32 {
            let k = H + 8 * (rng.next_u64() % 12);
            let rd = mem[&k];
            let wr = if a % 4 == 3 { rng.next_u64() } else { rd };
            mem.insert(k, wr);
            for (j, x) in [1, k, 7 + 2 * a as u64, rd, wr].into_iter().enumerate() {
                words[acc.lanes.word(&layout, a, j)] = x;
            }
        }
        for i in 0..16 {
            let k = H + 8 * i as u64;
            for (j, x) in [(i < 12) as u64, k, mem.get(&k).copied().unwrap_or(0)].into_iter().enumerate() {
                words[fin.lanes.word(&layout, i, j)] = x;
            }
        }
        table.fill(&layout, &mut words).unwrap();
        Fixture { layout, table, words }
    }

    #[test]
    fn spans_over_fresh_and_earlier_cells_fill_one_source_each_and_prove() {
        let f = span_fixture(23);
        f.table.check(&f.layout, &f.words).unwrap();
        let s0 = f.layout.word_range(f.layout.id("spanw").unwrap()).start;
        assert_eq!(&f.words[s0..s0 + 6], &[1, 0, 0, 5, 1, 3], "time, src, gap of F then S");
        prove_channel(&f).unwrap();
        roundtrip(&f);
    }

    #[test]
    fn a_load_of_an_older_word_than_the_last_span_wrote_unbalances_the_channel() {
        let mut f = span_fixture(29);
        let acc = f.table.acc[0].clone();
        let r = (0..acc.lanes.rows)
            .find(|&r| {
                let w = |j| f.words[acc.lanes.word(&f.layout, r, j)];
                w(acc.src) == 5
            })
            .expect("a load of a cell S wrote");
        let r0 = f.layout.word_range(f.layout.id("runs").unwrap()).start;
        let key = f.words[acc.lanes.word(&f.layout, r, acc.key[0])];
        let i = ((key - 0x3_0000_0040) / 8) as usize;
        f.words[acc.lanes.word(&f.layout, r, acc.rd[0])] = f.words[r0 + 3 + i];
        assert!(matches!(f.table.check(&f.layout, &f.words), Err(MemTableError::Read { .. })));
        assert_eq!(prove_channel(&f), Err(ChannelError::ProductMismatch));
    }

    #[test]
    fn spans_whose_cells_have_two_histories_or_fresh_spans_that_meet_are_refused() {
        let f = span_fixture(31);
        let mut sp = f.table.spans.clone();
        sp[0].span.n = 7;
        sp[0].span.key = vec![BatchField::Key { base: 0x3_0000_0040 + 48, stride_log: 3 }];
        let t = MemTable::new(1, 1, vec![], f.table.acc.clone(), f.table.fin.clone()).unwrap().with_spans(sp, f.table.fresh.clone()).unwrap();
        let mut words = f.words.clone();
        assert!(matches!(t.fill(&f.layout, &mut words), Err(MemTableError::SpanHistory { span: 0, .. })));
        let mut fresh = f.table.fresh.clone();
        let mut g = fresh[0].clone();
        g.key = vec![BatchField::Key { base: 0x3_0000_0040 + 88, stride_log: 3 }];
        fresh.push(g);
        let t = MemTable::new(1, 1, vec![], f.table.acc.clone(), f.table.fin.clone()).unwrap().with_spans(vec![], fresh);
        assert_eq!(t.err(), Some(MemTableError::FreshOverlap { span: 1 }));
    }

    #[test]
    fn mem_table_runs_in_the_hiding_mode() {
        use crate::hidden::harness::{self, Variant};
        let f = fixture(5, 7, 11);
        let co = f.table.channel().unwrap();
        harness::run(&f.layout, &f.words, &co, Variant::default()).expect("hiding roundtrip");
    }
}
