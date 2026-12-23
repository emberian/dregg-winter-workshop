// SPDX-License-Identifier: AGPL-3.0-or-later
//! A circuit of the wired table and its table of digits (`Dsig.LastProof.{Gate, K192Row, Wired}`).
//!
//! A row is 32 words of 64 digits, and a word's address is its block and `32` times its row. Three words from an address are a value of
//! `K192 = GF2_64[Z]/(Z^3 + Z + 1)`, `GF2_64 = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1)`. A row reads four addresses and says one equation.

use rayon::prelude::*;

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

const MAGIC: &[u8; 8] = b"LPROWS02";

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

/// The file `lastproof.rows`: `2^k` rows, those from `gates.len()` on all zero.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Circuit {
    pub k: usize,
    pub nch: usize,
    pub gates: Vec<Gate>,
    /// Where each stream lies: its first row and its words, one in the free block of each row from there on.
    pub streams: [(u32, u32); 3],
    /// Of each statement word, its place in the first stream.
    pub statement: Vec<u32>,
}

/// The address of word `off` of a stream that starts at row `first`.
pub fn stream_address(first: u32, off: u32) -> u32 {
    32 * (first + off) + FREE as u32
}

/// The words of the three streams.
pub type Streams = [Vec<u64>; 3];

struct Bytes<'a>(&'a [u8]);

impl Bytes<'_> {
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
            let (flags, rest) = b.0.split_first().ok_or("the file ends early")?;
            b.0 = rest;
            if *flags > 7 {
                return Err(format!("flags {flags}"));
            }
            gates.push(Gate { kappa, addr, sv: flags & 1 != 0, cp: flags & 2 != 0, cm: flags & 4 != 0 });
        }
        let mut streams = [(0, 0); 3];
        for s in &mut streams {
            *s = (b.u32()?, b.u32()?);
        }
        let words = b.u32()?;
        let statement = (0..words).map(|_| b.u32()).collect::<Result<_, _>>()?;
        if !b.0.is_empty() {
            return Err(format!("{} bytes after the end", b.0.len()));
        }
        let c = Circuit { k, nch, gates, streams, statement };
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
        let mut put = |x: u32| out.extend(x.to_le_bytes());
        self.streams.iter().for_each(|(first, words)| [*first, *words].iter().for_each(|x| put(*x)));
        put(self.statement.len() as u32);
        self.statement.iter().for_each(|x| put(*x));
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
        let mut taken: Vec<(u64, u64)> = self.streams.iter().filter(|s| s.1 > 0).map(|(f, w)| (*f as u64, *f as u64 + *w as u64)).collect();
        taken.sort();
        if taken.iter().any(|t| t.1 > rows) || taken.windows(2).any(|t| t[0].1 > t[1].0) {
            return Err(format!("streams {:?}", self.streams));
        }
        if self.statement.len() > WORDS || self.statement.iter().any(|o| *o >= self.streams[0].1) {
            return Err("a statement word outside the first stream".into());
        }
        Ok(())
    }

    pub fn gate(&self, r: usize) -> Gate {
        self.gates.get(r).copied().unwrap_or_default()
    }

    /// The table of digits of the circuit's run on `streams`, and its statement. An error when a row that keeps no value does not come out
    /// zero, or when a row's carry does not fit its digits.
    pub fn fill(&self, streams: &Streams) -> Result<(Vec<u8>, [u64; WORDS]), String> {
        let rows = 1usize << self.k;
        let mut words = vec![0u64; 32 * rows];
        words.par_chunks_exact_mut(32).enumerate().for_each(|(r, w)| {
            let g = self.gate(r);
            for b in 0..32 - FIXED {
                w[FIXED + b] = (0..64).fold(0, |x, u| x | (g.fixed(self.nch, b, u) as u64) << u);
            }
        });
        for ((first, count), stream) in self.streams.iter().zip(streams) {
            // Words past the last that the circuit reads are left out.
            let Some(stream) = stream.get(..*count as usize) else {
                return Err(format!("a stream of {} words where the circuit reads {count}", stream.len()));
            };
            stream.iter().zip(0u32..).for_each(|(x, off)| words[stream_address(*first, off) as usize] = *x);
        }
        let mut statement = [0u64; WORDS];
        statement.iter_mut().zip(&self.statement).for_each(|(s, off)| *s = streams[0][*off as usize]);
        (0..3).for_each(|i| words[32 * (PUBLIC + i) + i] = 1);
        statement.iter().enumerate().for_each(|(j, x)| words[32 * (STATEMENT + j / 3) + j % 3] = *x);
        for (r, g) in self.gates.iter().enumerate() {
            if let Some(a) = g.addr.iter().find(|a| (3..FREE as u32).contains(&(**a % 32))) {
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
        let mut table = vec![0u8; rows << ROW];
        table.par_chunks_exact_mut(1 << ROW).enumerate().try_for_each(|(r, cells)| {
            let w = &words[32 * r..32 * r + 32];
            for b in (0..6).chain(FREE..32).filter(|b| w[*b] != 0) {
                (0..64).for_each(|u| cells[b + 32 * u] = (w[b] >> u & 1) as u8);
            }
            if r < self.gates.len() { self.carries(r, &words, cells) } else { Ok(()) }
        })?;
        Ok((table, statement))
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
            let bits: [[u16; 64]; 3] = b.map(|w| std::array::from_fn(|u| (w >> u & 1) as u16));
            // For each word of `a`, what a bit of it adds to each identity.
            let mut by = [[[0u16; 64]; 3]; 3];
            for (e, pairs) in PRODUCTS.iter().enumerate() {
                pairs.iter().for_each(|(i, j)| (0..64).for_each(|u| by[*i][e][u] += bits[*j][u]));
            }
            for (i, by) in by.iter().enumerate() {
                for s in (0..64).filter(|s| a[i] >> s & 1 == 1) {
                    for (sum, by) in sums.iter_mut().zip(by) {
                        sum[s..s + 64].iter_mut().zip(by).for_each(|(x, y)| *x += y);
                    }
                }
            }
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
fn clmul(a: u64, b: u64) -> u128 {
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
    let mut streams = Streams::default();
    for s in &mut streams {
        *s = (0..b.u32()?).map(|_| b.u64()).collect::<Result<_, _>>()?;
    }
    if b.0.is_empty() { Ok(streams) } else { Err(format!("{} bytes after the streams", b.0.len())) }
}

pub fn streams_bytes(streams: &Streams) -> Vec<u8> {
    streams.iter().flat_map(|s| (s.len() as u32).to_le_bytes().into_iter().chain(s.iter().flat_map(|w| w.to_le_bytes()))).collect()
}

/// A circuit with every kind of row, for the tests and the timings: `used` rows of `2^k`. An eighth copy three words of the streams into a
/// value; of the others, one in sixteen adds two words, one in sixteen says again, with no value of its own, what an earlier row says, and the
/// rest are a product of two earlier values with a third and a fourth added. The last thirteen say that a statement word is its stream's.
pub fn sample(k: usize, used: usize) -> (Circuit, Streams) {
    let mut state = k as u64;
    let mut next = move || {
        // SplitMix64
        state = state.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    };
    let first = PUBLIC + 16;
    assert!(k >= 6 && first + 30 <= used && used <= 1 << k);
    let copies = (used - first) / 8;
    let words = (copies as u32).max(WORDS as u32 / 3 + 1);
    let circuit_streams = [(0, words), (words, words), (2 * words, words)];
    assert!(3 * words as usize <= 1 << k);
    let streams: Streams = std::array::from_fn(|_| (0..words).map(|_| next()).collect());
    let mut gates = vec![Gate::default(); first];
    let value = |r: usize| 32 * r as u32;
    let checks = used - 13;
    for r in first..checks {
        let mut earlier = || value(PUBLIC + next() as usize % (r - PUBLIC));
        let mut g = Gate { addr: [earlier(), earlier(), earlier(), earlier()], sv: true, ..Gate::default() };
        let kind = r % 16;
        if r < first + copies {
            let off = (r - first) as u32;
            g.addr = std::array::from_fn(|t| if t == 0 { 0 } else { stream_address(circuit_streams[t - 1].0, off) });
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
        }
        gates.push(g);
    }
    let statement: Vec<u32> = (0..WORDS as u32).map(|j| (7 * j + 3) % words).collect();
    for j in 0..13u32 {
        let from = [stream_address(0, statement[j as usize]), value(STATEMENT + j as usize / 3) + j % 3];
        gates.push(Gate { addr: [0, 0, from[0], from[1]], cm: true, ..Gate::default() });
    }
    (Circuit { k, nch: (k + 6) / 2, gates, streams: circuit_streams, statement }, streams)
}
