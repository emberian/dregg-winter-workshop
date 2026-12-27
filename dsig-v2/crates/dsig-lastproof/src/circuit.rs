// SPDX-License-Identifier: AGPL-3.0-or-later
//! A circuit of the wired table and its table of digits (`Dsig.LastProof.{Gate, K192Row, Wired}`).
//!
//! A row is 32 words of 64 digits, and a word's address is its block and `32` times its row. Three words from an address are a value of
//! `K192 = GF2_64[Z]/(Z^3 + Z + 1)`, `GF2_64 = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`. A row reads four addresses and says one equation.

use crate::hashing::{self, Hashing, Kind, RAW, Sponge};
use rayon::prelude::*;

#[cfg(feature = "native")]
pub mod native;

/// A cell is a digit below this.
pub const BASE: u32 = 5;
/// The blocks of a row, and its cells, as logarithms.
pub const BLOCKS: usize = 5;
pub const ROW: usize = 11;
/// The first block the circuit fixes, and the block no equation reads, where the streams are.
pub const FIXED: usize = 27;
pub const FREE: usize = 26;
/// The first of the sixteen public rows, and the first that holds statement words, three a row.
pub const PUBLIC: usize = 16;
pub const STATEMENT: usize = 19;
/// Words of a statement.
pub const WORDS: usize = 39;

const MAGIC: &[u8; 8] = b"LPROWS04";

/// What a row reads, and how.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Gate {
    pub kappa: u64,
    pub addr: [u32; 4],
    /// The row's own value is on the left of its equation; otherwise zero is.
    pub sv: bool,
    /// Three words copied into a value.
    pub cp: bool,
    /// Two words compared, or added.
    pub cm: bool,
}

impl Gate {
    /// The digit at place `u` of block `27 + b`, for addresses of `nch` pairs of bits.
    #[inline(always)]
    pub fn fixed(&self, nch: usize, b: usize, u: usize) -> u8 {
        match b {
            0 => (self.kappa >> u & 1) as u8,
            1..=3 => {
                let g = 16 * (b - 1) + u / 4;
                let (t, c) = (g / 12, g % 12);
                (t < 4 && c < nch && (self.addr[t] >> (2 * c) & 3) as usize == u % 4) as u8
            }
            _ => match u {
                0 => self.sv as u8,
                1 => self.cp as u8,
                2 => self.cm as u8,
                _ => 0,
            },
        }
    }
}

/// The words of a stream: how many the circuit reads, and the address of each word it has.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Stream {
    pub read: u32,
    pub at: Vec<u32>,
}

/// Streams of a circuit: what the binary proof's transcript absorbs, what is drawn from it, what one run hands another, the words of the trees,
/// the bits of the opening's 64 lanes by columns, and words of the trees again that are read alone, each before two zero words: every
/// word of that last stream is named, the zero ones too.
pub const STREAMS: usize = 6;
const EXPORTS: usize = 2;
const TREES: usize = 3;
const COLUMNS: usize = 4;
const ALONE: usize = 5;

/// The file `lastproof.rows`: `2^k` rows, first the gates', then from `hashing.base` on those that hash and those that only hold words of
/// the streams. These have no equation of their own over `K192`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub k: usize,
    pub nch: usize,
    pub gates: Vec<Gate>,
    pub streams: [Stream; STREAMS],
    pub hashing: Hashing,
    /// Of each statement word, its place in the first stream.
    pub statement: Vec<u32>,
    /// Of the opening's lanes, the place of the first in the first stream, and the first of the 64 rows that copy them.
    pub lanes: Option<(u32, u32)>,
    /// Of each word of the stream of words read alone, which word of the trees' stream it is, or `u32::MAX` for the zero word.
    pub alone: Vec<u32>,
}

/// The words of the streams, in their order; those a circuit does not read may be left out, and the lanes' columns are made here.
pub type Streams = Vec<Vec<u64>>;

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
    fn u8(&mut self) -> Result<u8, String> {
        let (x, rest) = self.0.split_first().ok_or("the file ends early")?;
        self.0 = rest;
        Ok(*x)
    }
    /// As many numbers as the next one says.
    fn list(&mut self) -> Result<Vec<u32>, String> {
        (0..self.u32()?).map(|_| self.u32()).collect()
    }
    fn u32(&mut self) -> Result<u32, String> {
        let (x, rest) = self.0.split_first_chunk::<4>().ok_or("the file ends early")?;
        self.0 = rest;
        Ok(u32::from_le_bytes(*x))
    }
    fn u64(&mut self) -> Result<u64, String> {
        Ok(self.u32()? as u64 | (self.u32()? as u64) << 32)
    }
}

impl Circuit {
    pub fn read(bytes: &[u8]) -> Result<Circuit, String> {
        let mut b = Bytes(bytes.strip_prefix(MAGIC).ok_or("not a file of rows")?);
        let (k, nch, rows) = (b.u32()? as usize, b.u32()? as usize, b.u32()? as usize);
        if !(6..=19).contains(&k) || rows > 1 << k {
            return Err(format!("{rows} rows in a table of 2^{k}"));
        }
        let mut gates = Vec::with_capacity(rows);
        for _ in 0..rows {
            let (kappa, addr) = (b.u64()?, [b.u32()?, b.u32()?, b.u32()?, b.u32()?]);
            let flags = b.u8()?;
            if flags > 7 {
                return Err(format!("flags {flags}"));
            }
            gates.push(Gate { kappa, addr, sv: flags & 1 != 0, cp: flags & 2 != 0, cm: flags & 4 != 0 });
        }
        if b.u32()? as usize != STREAMS {
            return Err(format!("not {STREAMS} streams"));
        }
        let mut streams: [Stream; STREAMS] = Default::default();
        for s in &mut streams {
            *s = Stream { read: b.u32()?, at: b.list()? };
        }
        let (base, hash, lead) = (b.u32()?, b.u32()?, b.u32()?);
        let calls = (0..b.u32()?).map(|_| Ok((b.u8()?, b.u8()? != 0))).collect::<Result<_, String>>()?;
        let sponge = |b: &mut Bytes| Ok(Sponge { domain: b.u8()?, blocks: (0..b.u32()?).map(|_| b.u8()).collect::<Result<_, _>>()? });
        let sponges = (0..b.u32()?).map(|_| sponge(&mut b)).collect::<Result<_, String>>()?;
        let hashing = Hashing { base, rows: hash, lead, calls, sponges };
        let statement = b.list()?;
        let lanes = if b.u32()? == 0 { None } else { Some((b.u32()?, b.u32()?)) };
        let alone = b.list()?;
        if !b.0.is_empty() {
            return Err(format!("{} bytes after the end", b.0.len()));
        }
        let c = Circuit { k, nch, gates, streams, hashing, statement, lanes, alone };
        c.check()?;
        Ok(c)
    }

    pub fn bytes(&self) -> Vec<u8> {
        let mut out = MAGIC.to_vec();
        let mut put = |x: u32| out.extend(x.to_le_bytes());
        [self.k, self.nch, self.gates.len()].iter().for_each(|x| put(*x as u32));
        for g in &self.gates {
            out.extend(g.kappa.to_le_bytes());
            g.addr.iter().for_each(|a| out.extend(a.to_le_bytes()));
            out.push(g.sv as u8 | (g.cp as u8) << 1 | (g.cm as u8) << 2);
        }
        let u32s = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        out.extend(u32s(&[STREAMS as u32]));
        for s in &self.streams {
            out.extend(u32s(&[s.read, s.at.len() as u32]));
            out.extend(u32s(&s.at));
        }
        let h = &self.hashing;
        out.extend(u32s(&[h.base, h.rows, h.lead, h.calls.len() as u32]));
        h.calls.iter().for_each(|(len, drawn)| out.extend([*len, *drawn as u8]));
        out.extend(u32s(&[h.sponges.len() as u32]));
        for s in &h.sponges {
            out.push(s.domain);
            out.extend(u32s(&[s.blocks.len() as u32]));
            out.extend(&s.blocks);
        }
        out.extend(u32s(&[self.statement.len() as u32]));
        out.extend(u32s(&self.statement));
        out.extend(u32s(&self.lanes.map_or(vec![0], |(at, row)| vec![1, at, row])));
        out.extend(u32s(&[self.alone.len() as u32]));
        out.extend(u32s(&self.alone));
        out
    }

    /// `Gate.ok` of every row, a place for every stream's words, and a statement that fits.
    pub fn check(&self) -> Result<(), String> {
        let rows = 1u64 << self.k;
        if self.nch != (self.k + 6) / 2 {
            return Err(format!("{} pairs of address bits for 2^{} rows", self.nch, self.k));
        }
        for (r, g) in self.gates.iter().enumerate() {
            if g.cp && g.cm {
                return Err(format!("row {r} copies and compares"));
            }
            if let Some(a) = g.addr.iter().find(|a| **a as u64 >= 32 * rows || **a % 32 > 29) {
                return Err(format!("row {r} reads address {a}"));
            }
        }
        let h = &self.hashing;
        h.check()?;
        if self.gates.len() > h.base as usize || h.base as u64 + h.rows as u64 > rows {
            return Err(format!("{} gates and {} rows that hash from {} on, in 2^{}", self.gates.len(), h.rows, h.base, self.k));
        }
        // The words that hash are where the hashing has them. Address 0 is the zero word.
        for (s, places) in [0, 1, 3].into_iter().zip(h.places()) {
            if !self.streams[s].at.starts_with(&places) {
                return Err(format!("the words of stream {s} are not those that its calls take or give"));
            }
        }
        // Only raw exports beyond the last hash row may repeat within their own stream.
        // placed() checks every supplied occurrence against the final word at that address.
        let mut at: Vec<u32> = self.streams[EXPORTS].at.iter().copied().filter(|&a| a != 0).collect();
        at.sort_unstable();
        let raw = 32 * (h.base + h.rows);
        if at.windows(2).any(|a| a[0] == a[1] && a[0] < raw) {
            return Err("repeated export inside program or hashing".into());
        }
        at.dedup();
        for s in [0, 1, TREES, COLUMNS] {
            at.extend(self.streams[s].at.iter().copied().filter(|&a| a != 0));
        }
        at.sort_unstable();
        if at.windows(2).any(|a| a[0] == a[1]) || at.last().is_some_and(|a| *a as u64 >= 32 * rows) || at.iter().any(|a| *a % 32 >= FIXED as u32) {
            return Err("two words of the streams in one place, or one where none may be".into());
        }
        if let Some(s) = self.streams.iter().find(|s| s.read as usize > s.at.len()) {
            return Err(format!("{} words read of a stream of {}", s.read, s.at.len()));
        }
        // The lanes' columns: word `j` of 192 in block `j / 64` of leading row `j % 64`, each before two zero words.
        let columns: Vec<u32> = match self.lanes {
            Some((first, row)) => {
                let last = (first as usize + 192, row as usize + 64);
                if h.lead != 64 || row % 64 != 0 || last.0 > self.streams[0].at.len() || last.1 > self.gates.len() {
                    return Err(format!("lanes from word {first} on in rows from {row} on"));
                }
                (0..192).flat_map(|j| [32 * (h.base + j % 64) + j / 64, 0, 0]).collect()
            }
            None => vec![],
        };
        if self.streams[COLUMNS].at != columns {
            return Err("the lanes' columns are not in the leading rows".into());
        }
        // A word read alone is where the trees' stream has it.
        let trees = &self.streams[TREES].at;
        let alone = self.alone.iter().map(|w| if *w == u32::MAX { Some(0) } else { trees.get(*w as usize).copied() });
        if !self.streams[ALONE].at.iter().map(|a| Some(*a)).eq(alone) {
            return Err("a word read alone is not where the trees' stream has it".into());
        }
        if self.statement.len() > WORDS || self.statement.iter().any(|o| *o as usize >= self.streams[0].at.len()) {
            return Err("a statement word outside the first stream".into());
        }
        Ok(())
    }

    pub fn gate(&self, r: usize) -> Gate {
        self.gates.get(r).copied().unwrap_or_default()
    }

    /// The five words of every row that the circuit fixes.
    pub fn fixed(&self) -> Vec<[u64; 32 - FIXED]> {
        let mut fixed = vec![[0; 32 - FIXED]; 1 << self.k];
        fixed.par_iter_mut().enumerate().for_each(|(r, w)| {
            let g = self.gate(r);
            *w = std::array::from_fn(|b| (0..64).fold(0, |x, u| x | (g.fixed(self.nch, b, u) as u64) << u));
        });
        let after = &mut fixed[self.hashing.base as usize..];
        after.iter_mut().for_each(|w| w[4] |= 1 << RAW);
        for (w, h) in after.iter_mut().zip(self.hashing.schedule()) {
            w[0] = h.kappa;
            w[4] |= h.flags();
        }
        fixed
    }

    /// The words that the circuit fixes, those of the streams, and all that the hashing's rows have. An error when a word of the streams is not
    /// the one its call gives.
    fn placed(&self, streams: &[Vec<u64>]) -> Result<Vec<u64>, String> {
        let mut words = vec![0u64; 32 << self.k];
        words.par_chunks_exact_mut(32).zip(self.fixed()).for_each(|(w, fixed)| w[FIXED..].copy_from_slice(&fixed));
        for (s, stream) in self.streams.iter().enumerate().filter(|(s, _)| *s != COLUMNS && *s != ALONE) {
            let given = streams.get(s).map_or(&[][..], |w| w);
            // Every word that a call takes has to be there; one that a call gives, or that nothing reads, need not be.
            let needed = if s == 1 { stream.read as usize } else { stream.at.len() };
            if given.len() < needed {
                return Err(format!("stream {s} has {} words where the circuit has {needed}", given.len()));
            }
            stream.at.iter().zip(given).for_each(|(at, x)| words[*at as usize] = *x);
        }
        if let Some((first, _)) = self.lanes {
            for j in 0..192 {
                let bit = |u: usize| streams[0][first as usize + 3 * u + j / 64] >> (j % 64) & 1;
                words[32 * (self.hashing.base as usize + j % 64) + j / 64] = (0..64).fold(0, |x, u| x | bit(u) << u);
            }
        }
        self.hashing.run(&mut words);
        for (s, stream) in self.streams.iter().enumerate() {
            let given = streams.get(s).map_or(&[][..], |w| w);
            if let Some(i) = stream.at.iter().zip(given).position(|(at, x)| words[*at as usize] != *x) {
                if s == EXPORTS {
                    return Err(format!("word {i} of stream {s} disagrees with the shared export"));
                }
                return Err(format!("word {i} of stream {s} is not the one that its call gives"));
            }
        }
        Ok(words)
    }

    /// The table of digits with these words, and the carries of the rows that hash and of the first `gates`.
    fn digits(&self, words: &[u64], gates: usize) -> Result<Vec<u8>, String> {
        let mut table = vec![0u8; words.len() << 6];
        let base = self.hashing.base as usize;
        let schedule = self.hashing.schedule();
        table.par_chunks_exact_mut(1 << ROW).enumerate().try_for_each(|(r, cells)| {
            let w = &words[32 * r..32 * r + 32];
            let after = r >= base;
            for b in (0..32).filter(|b| w[*b] != 0 && (after || *b < 6 || *b >= FREE)) {
                (0..64).for_each(|u| cells[b + 32 * u] = (w[b] >> u & 1) as u8);
            }
            if r < gates {
                self.carries(r, words, cells)
            } else if let Some(h) = r.checked_sub(base).and_then(|i| schedule.get(i)) {
                if matches!(h.kind, Kind::Theta0 | Kind::Theta) {
                    hashing::carries_from_words(words, r, h.kind, cells);
                }
                Ok(())
            } else {
                Ok(())
            }
        })?;
        Ok(table)
    }

    /// Streams whose words are what `next` gives, but for those that the hashing gives.
    pub fn made_up(&self, mut next: impl FnMut() -> u64) -> Streams {
        let mut words = vec![0; 32 << self.k];
        self.streams.iter().flat_map(|s| &s.at).filter(|a| **a != 0).for_each(|a| words[*a as usize] = next());
        self.hashing.run(&mut words);
        self.streams[..COLUMNS].iter().map(|s| s.at.iter().map(|a| words[*a as usize]).collect()).collect()
    }

    /// The table of the streams' words and the rows that hash them, with no gate run.
    pub fn fill_hashing(&self, streams: &[Vec<u64>]) -> Result<Vec<u8>, String> {
        self.digits(&self.placed(streams)?, 0)
    }

    /// The table of digits of the circuit's run on `streams`, and its statement. An error when a row that keeps no value does not come out
    /// zero, when a row's carry does not fit its digits, or when a word of the streams is not the one its call gives.
    pub fn fill(&self, streams: &[Vec<u64>]) -> Result<(Vec<u8>, [u64; WORDS]), String> {
        let (words, statement) = self.evaluated_words(streams)?;
        Ok((self.digits(&words, self.gates.len())?, statement))
    }

    /// Source equations before the digit/carry expansion. Shared with the native translator's differential check.
    fn evaluated_words(&self, streams: &[Vec<u64>]) -> Result<(Vec<u64>, [u64; WORDS]), String> {
        let mut words = self.placed(streams)?;
        let mut statement = [0u64; WORDS];
        statement.iter_mut().zip(&self.statement).for_each(|(s, off)| *s = streams[0][*off as usize]);
        (0..3).for_each(|i| words[32 * (PUBLIC + i) + i] = 1);
        statement.iter().enumerate().for_each(|(j, x)| words[32 * (STATEMENT + j / 3) + j % 3] = *x);
        for (r, g) in self.gates.iter().enumerate() {
            // A gate's row has its value and a stream's word to read, any other row 25 words.
            let none = |a: u32| if a < 32 * self.hashing.base { (3..FREE as u32).contains(&(a % 32)) } else { a % 32 > 24 };
            if let Some(a) = g.addr.iter().find(|a| none(**a)) {
                return Err(format!("row {r} reads address {a}, which is neither a value's word nor a stream's"));
            }
            let Row { v, q, .. } = self.row(g, &words);
            if g.sv {
                if (PUBLIC..PUBLIC + 16).contains(&r) && words[32 * r..32 * r + 3] != v {
                    return Err(format!("row {r} is public and computes another value"));
                }
                words[32 * r..32 * r + 3].copy_from_slice(&v);
            } else if v != [0; 3] {
                return Err(format!("row {r} keeps no value and comes out {v:x?}: {g:?}"));
            }
            words[32 * r + 3..32 * r + 6].copy_from_slice(&q);
        }
        Ok((words, statement))
    }

    /// What a row reads and what is added to its product: the first two values, and three words `c` for each of up to four things added.
    fn reads(&self, g: &Gate, words: &[u64]) -> ([u64; 3], [u64; 3], [[u64; 3]; 3]) {
        let at = |t: usize| -> [u64; 3] { std::array::from_fn(|i| words[g.addr[t] as usize + i]) };
        let (a, b, c, d) = (at(0), at(1), at(2), at(3));
        let added = if g.cp {
            [[g.kappa, 0, 0], [b[0], c[0], d[0]], [0; 3]]
        } else if g.cm {
            [[g.kappa, 0, 0], [c[0], 0, 0], [d[0], 0, 0]]
        } else {
            [[g.kappa, 0, 0], c, d]
        };
        (a, b, added)
    }

    /// The right side of a row's equation, and its quotients.
    fn row(&self, g: &Gate, words: &[u64]) -> Row {
        let (a, b, added) = self.reads(g, words);
        let mut p = [0u128; 3];
        if a != [0; 3] && b != [0; 3] {
            for (e, pairs) in PRODUCTS.iter().enumerate() {
                pairs.iter().for_each(|(i, j)| p[e] ^= clmul(a[*i], b[*j]));
            }
        }
        let mut row = Row { v: [0; 3], q: [0; 3] };
        for e in 0..3 {
            // `X^64 = X^4 + X^3 + X + 1`: what the first subtraction leaves above `X^64` is of degree below four.
            let high = (p[e] >> 64) as u64;
            row.q[e] = high ^ (clmul(high, 0x1b) >> 64) as u64;
            row.v[e] = p[e] as u64 ^ clmul(row.q[e], 0x1b) as u64 ^ added[0][e] ^ added[1][e] ^ added[2][e];
        }
        row
    }

    /// The digits of row `r`'s carries: half of what the left sides of its three identities exceed its value by, place by place.
    fn carries(&self, r: usize, words: &[u64], cells: &mut [u8]) -> Result<(), String> {
        let g = &self.gates[r];
        let (a, b, added) = self.reads(g, words);
        let mut sums = [[0u16; 128]; 3];
        if a != [0; 3] && b != [0; 3] {
            crate::field::wide(
                #[inline(always)]
                || {
                    let bits: [[u16; 64]; 3] = b.map(|w| std::array::from_fn(|u| (w >> u & 1) as u16));
                    // For each word of `a`, what a bit of it adds to each identity.
                    let mut by = [[[0u16; 64]; 3]; 3];
                    for (e, pairs) in PRODUCTS.iter().enumerate() {
                        pairs.iter().for_each(|(i, j)| (0..64).for_each(|u| by[*i][e][u] += bits[*j][u]));
                    }
                    for (i, by) in by.iter().enumerate() {
                        let mut bits_a = a[i];
                        while bits_a != 0 {
                            let s = bits_a.trailing_zeros() as usize;
                            bits_a &= bits_a - 1;
                            for (sum, by) in sums.iter_mut().zip(by) {
                                sum[s..s + 64].iter_mut().zip(by).for_each(|(x, y)| *x += y);
                            }
                        }
                    }
                },
            );
        }
        for (e, sum) in sums.iter_mut().enumerate() {
            let q = words[32 * r + 3 + e];
            for u in (0..64).filter(|u| q >> u & 1 == 1) {
                [0, 1, 3, 4, 64].iter().for_each(|l| sum[u + l] += 1);
            }
            for c in added {
                (0..64).for_each(|u| sum[u] += (c[e] >> u & 1) as u16);
            }
            if g.sv {
                (0..64).for_each(|u| sum[u] -= (words[32 * r + e] >> u & 1) as u16);
            }
            for (n, x) in sum.iter().enumerate() {
                if x % 2 != 0 {
                    return Err(format!("row {r}, identity {e}, place {n}: the sides differ in parity"));
                }
                let mut h = x / 2;
                for j in 0..3 {
                    cells[6 + 6 * e + 2 * j + n / 64 + 32 * (n % 64)] = (h % BASE as u16) as u8;
                    h /= BASE as u16;
                }
                if h > 0 {
                    if e == 0 || !(32..96).contains(&n) || h >= BASE as u16 {
                        return Err(format!("row {r}, identity {e}, place {n}: a carry of {} does not fit its digits", x / 2));
                    }
                    cells[23 + e + 32 * (n - 32)] = h as u8;
                }
            }
        }
        Ok(())
    }
}

struct Row {
    v: [u64; 3],
    q: [u64; 3],
}

/// The words `a_i b_j` that each word of a product of `K192` is the sum of.
const PRODUCTS: [&[(usize, usize)]; 3] =
    [&[(0, 0), (1, 2), (2, 1)], &[(0, 1), (1, 0), (1, 2), (2, 1), (2, 2)], &[(0, 2), (1, 1), (2, 0), (2, 2)]];

/// The product of two polynomials over `GF(2)`.
#[inline(always)]
fn clmul(a: u64, b: u64) -> u128 {
    #[cfg(target_arch = "x86_64")]
    {
        #[target_feature(enable = "pclmulqdq")]
        unsafe fn clmul_hw(a: u64, b: u64) -> u128 {
            use std::arch::x86_64::*;
            // SAFETY: caller checked `pclmulqdq` feature and `out` is 16 bytes.
            unsafe {
                let prod = _mm_clmulepi64_si128(_mm_set_epi64x(0, a as i64), _mm_set_epi64x(0, b as i64), 0x00);
                let mut out = [0u64; 2];
                _mm_storeu_si128(out.as_mut_ptr().cast(), prod);
                u128::from(out[0]) | (u128::from(out[1]) << 64)
            }
        }
        if is_x86_feature_detected!("pclmulqdq") {
            // SAFETY: guarded by runtime feature check.
            return unsafe { clmul_hw(a, b) };
        }
    }
    let (mut a, mut r) = (a, 0);
    while a != 0 {
        r ^= (b as u128) << a.trailing_zeros();
        a &= a - 1;
    }
    r
}

/// The words of the file `streams.bin`.
pub fn read_streams(bytes: &[u8]) -> Result<Streams, String> {
    let mut b = Bytes(bytes);
    let mut streams = vec![];
    while !b.0.is_empty() {
        streams.push((0..b.u32()?).map(|_| b.u64()).collect::<Result<_, _>>()?);
    }
    if streams.len() <= STREAMS { Ok(streams) } else { Err(format!("{} streams", streams.len())) }
}

pub fn streams_bytes(streams: &Streams) -> Vec<u8> {
    streams.iter().flat_map(|s| (s.len() as u32).to_le_bytes().into_iter().chain(s.iter().flat_map(|w| w.to_le_bytes()))).collect()
}

pub fn random(seed: usize) -> impl FnMut() -> u64 {
    let mut state = seed as u64;
    move || {
        // SplitMix64
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// A circuit with every kind of gate, for the tests and the timings: `used` rows of `2^k`. An eighth copy three words of the streams into a
/// value; of the others, one in sixteen adds two words, one in sixteen says again, with no value of its own, what an earlier row says, and the
/// rest are a product of two earlier values with a third and a fourth added. The last thirteen say that a statement word is its stream's. The
/// streams' words are one a row in the block no gate uses, and nothing hashes them.
pub fn sample(k: usize, used: usize) -> (Circuit, Streams) {
    let mut next = random(k);
    let words = ((used - PUBLIC - 16) / 8).max(WORDS / 3 + 1);
    assert!(3 * words <= 1 << k);
    let streams = (0..3).map(|_| (0..words).map(|_| next()).collect()).collect();
    let at = |s: usize| if s < 3 { (s * words..(s + 1) * words).map(|r| (32 * r + FREE) as u32).collect() } else { vec![] };
    let hashing = Hashing { base: 1 << k, ..Hashing::default() };
    (circuit(k, used, std::array::from_fn(at), hashing, next), streams)
}

/// The same gates over words that are hashed, by the rows after them: three calls of a transcript, the last two drawn from, and two messages of
/// trees, of two blocks and of one, as often as the rows have room for. One more row has the words of the third stream.
pub fn sample_hashed(k: usize, used: usize) -> (Circuit, Streams) {
    let mut next = random(k + 64);
    let base = used.next_multiple_of(64);
    // Six calls are 160 rows.
    let times = ((1 << k) - base) / 170;
    let sponges = (0..times).flat_map(|_| [Sponge { domain: 0x1a, blocks: vec![17, 9] }, Sponge { domain: 0x1b, blocks: vec![16] }]).collect();
    let calls = [(16, false), (16, true), (13, true)].repeat(times);
    let mut hashing = Hashing { base: base as u32, rows: 0, lead: 0, calls, sponges };
    hashing.rows = hashing.count() as u32;
    let [taken, drawn, trees] = hashing.places();
    let third = 32 * (hashing.base + hashing.rows);
    let c = circuit(k, used, [taken, drawn, (third..third + 25).collect(), trees, vec![], vec![]], hashing, &mut next);
    let streams = c.made_up(next);
    (c, streams)
}

/// The same gates over a transcript of twelve calls whose 192 words are the opening's 64 lanes: rows 64 to 127 copy a lane each into a value,
/// and the 64 rows before the transcript's have the lanes' bits by columns.
pub fn sample_lanes(k: usize, used: usize) -> (Circuit, Streams) {
    let mut next = random(k + 128);
    let base = used.next_multiple_of(64);
    let mut hashing = Hashing { base: base as u32, rows: 0, lead: 64, calls: vec![(16, true); 12], sponges: vec![] };
    hashing.rows = hashing.count() as u32;
    let [taken, drawn, _] = hashing.places();
    let third = 32 * (hashing.base + hashing.rows);
    let columns = (0..192).flat_map(|j| [32 * (hashing.base + j % 64) + j / 64, 0, 0]).collect();
    let mut c = circuit(k, used, [taken, drawn, (third..third + 25).collect(), vec![], columns, vec![]], hashing, &mut next);
    assert!(used >= 128 + 13);
    for u in 0..64 {
        let word = |e: usize| c.streams[0].at[3 * u + e];
        c.gates[64 + u] = Gate { addr: [0, word(0), word(1), word(2)], sv: true, cp: true, ..Gate::default() };
    }
    c.lanes = Some((0, 64));
    let streams = c.made_up(next);
    (c, streams)
}

fn circuit(k: usize, used: usize, at: [Vec<u32>; STREAMS], hashing: Hashing, mut next: impl FnMut() -> u64) -> Circuit {
    let first = PUBLIC + 16;
    assert!(k >= 6 && first + 30 <= used && used <= 1 << k);
    let copies = (used - first) / 8;
    let mut gates = vec![Gate::default(); first];
    let value = |r: usize| 32 * r as u32;
    let checks = used - 13;
    for r in first..checks {
        let mut earlier = || value(PUBLIC + next() as usize % (r - PUBLIC));
        let mut g = Gate { addr: [earlier(), earlier(), earlier(), earlier()], sv: true, ..Gate::default() };
        let kind = r % 16;
        if r < first + copies {
            let off = r - first;
            // The first, the second, and by turns the third and the fourth, where there is one.
            let last = if at[3].is_empty() || off % 2 == 0 { 2 } else { 3 };
            let word = |s: usize| at[s][off % at[s].len()];
            g.addr = [0, word(0), word(1), word(last)];
            g.cp = true;
        } else if kind == 5 {
            g.addr[0] = 0;
            g.addr[2] += 1;
            g.addr[3] += 2;
            g.kappa = next();
            g.cm = true;
        } else if let Some(said) = Some(gates[r - 1]).filter(|s| kind == 9 && s.sv && !s.cp && !s.cm && s.addr[3] == 0) {
            g = Gate { addr: [said.addr[0], said.addr[1], said.addr[2], value(r - 1)], sv: false, ..said };
        } else {
            g.kappa = if kind == 7 { next() } else { 0 };
            g.addr[3] = if kind == 8 { 0 } else { g.addr[3] };
            // A value that lies in a row that hashes is read where it is.
            if kind == 3 && hashing.rows > 0 {
                g.addr[0] = at[0][3];
            }
        }
        gates.push(g);
    }
    let words = at[0].len() as u32;
    let statement: Vec<u32> = (0..WORDS as u32).map(|j| (7 * j + 3) % words).collect();
    for j in 0..13u32 {
        let from = [at[0][statement[j as usize] as usize], value(STATEMENT + j as usize / 3) + j % 3];
        gates.push(Gate { addr: [0, 0, from[0], from[1]], cm: true, ..Gate::default() });
    }
    let streams = at.map(|at| Stream { read: at.len() as u32, at });
    Circuit { k, nch: (k + 6) / 2, gates, streams, hashing, statement, lanes: None, alone: vec![] }
}
