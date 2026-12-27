// SPDX-License-Identifier: AGPL-3.0-or-later
//! The rows that hash: every call of `Keccak-p[1600, 12]` that a proof's transcript and trees make, in the table beside the gates.
//!
//! A call's first state is a row. Then each round `j` is two rows: the parities `P_j` of the columns with the carries of their sums, and the
//! offsets `D_j` of theta; and the state after theta `S_j`. After the twelfth comes the state `A_12` (`Dsig.LastProof.KeccakTable`). A call after another has two rows before its first state: the state before, which is
//! the last row of the call before it, and the words it takes. So the first call of a chain is 26 rows and each later one 27.
//!
//! What a row is to the hashing is fixed for a circuit ([`HashRow`]): word 31 has its kind and which words a call takes, word 27 a constant.
//! [`defect`] is the equations of a cell (`Dsig.LastProof.KeccakSponge`), over the integers.

use dsig_field::keccak::{PI_SRC, RC12, RHO, State, round};

/// Rows of a chain's first call, and of each later one.
const CALL: usize = 27;
/// The cells of word 31: a row whose own equation of `K192` is off; the first of the 17 that mark the word after a call's last; a last
/// block; the first of the 17 that mark a call's words.
pub const RAW: usize = 7;
const PAD: usize = 8;
const FIN: usize = 25;
const TAKEN: usize = 32;
/// Words of the rate.
pub const RATE: usize = 17;
/// In a row of parities, the first word of the offsets and of the carries, and the word that has lane 0 of the round's state.
const OFFSETS: usize = 5;
const CARRIES: usize = 10;
const LANE0: usize = 25;
/// The byte after a transcript call's words.
const DUPLEX: u8 = 0x30;

/// What a row is.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Kind {
    /// No equation of the hashing's.
    #[default]
    None,
    /// The parities and offsets of round 0, of the first state one row up; and of a later round, of the state after theta one row up.
    Theta0,
    Theta,
    /// The state after theta of round 0, and of a later round.
    Sigma0,
    Sigma,
    /// The first state of a call after another, and of a chain's first.
    Absorb,
    First,
    /// The state after the twelfth round.
    Out,
}

impl Kind {
    /// The cell of word 31 that says it.
    fn cell(self) -> Option<usize> {
        Some(match self {
            Kind::None => return None,
            Kind::Theta0 => 3,
            Kind::Sigma0 => 4,
            Kind::Absorb => 5,
            Kind::First => 6,
            Kind::Theta => 26,
            Kind::Sigma => 27,
            Kind::Out => 28,
        })
    }
}

/// What a row is to the hashing (`Dsig.LastProof.HashRow`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HashRow {
    pub kind: Kind,
    /// Of a first state: the words its call takes, and whether they are the last of their message.
    pub len: u8,
    pub fin: bool,
    /// Word 27: a round's constant, or the domain byte of a last block.
    pub kappa: u64,
}

impl HashRow {
    /// Word 31, without `RAW`.
    pub fn flags(&self) -> u64 {
        let mut w = self.kind.cell().map_or(0, |c| 1 << c);
        if matches!(self.kind, Kind::Absorb | Kind::First) {
            w |= ((1u64 << self.len) - 1) << TAKEN;
            if self.fin {
                w |= 1 << FIN | 1 << (PAD + self.len as usize);
            }
        }
        w
    }
}

/// A tree's message: its domain byte and the words of each block, all of 17 but the last.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sponge {
    pub domain: u8,
    pub blocks: Vec<u8>,
}

/// What a proof hashes, and where.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Hashing {
    /// The first row after the gates', and how many from there on hash or lead.
    pub base: u32,
    pub rows: u32,
    /// Rows before the transcript's: the 64 that have the opening's lanes by columns, or none.
    pub lead: u32,
    /// The transcript's calls: the words each takes, and whether words are drawn from it.
    pub calls: Vec<(u8, bool)>,
    pub sponges: Vec<Sponge>,
}

/// Calls one after another from the zero state: the row of the first one's first state, and each one's words, whether they end a message,
/// and the byte after them.
struct Chain {
    start: usize,
    blocks: Vec<(u8, bool, u8)>,
}

impl Chain {
    fn first(&self, i: usize) -> usize {
        self.start + CALL * i
    }
    /// The row of the words call `i` takes.
    fn taken(&self, i: usize) -> usize {
        if i == 0 { self.start } else { self.first(i) - 1 }
    }
    fn out(&self, i: usize) -> usize {
        self.first(i) + CALL - 2
    }
    fn end(&self) -> usize {
        self.start + (CALL * self.blocks.len()).saturating_sub(1)
    }
}

impl Hashing {
    fn chains(&self) -> Vec<Chain> {
        let mut start = (self.base + self.lead) as usize;
        let duplex = self.calls.iter().map(|(len, _)| (*len, true, DUPLEX)).collect();
        let sponge = |s: &Sponge| s.blocks.iter().enumerate().map(|(i, len)| (*len, i + 1 == s.blocks.len(), s.domain)).collect();
        std::iter::once(duplex)
            .chain(self.sponges.iter().map(sponge))
            .map(|blocks| {
                let c = Chain { start, blocks };
                start = c.end();
                c
            })
            .collect()
    }

    /// The rows that the hashing takes, the leading ones with them.
    pub fn count(&self) -> usize {
        self.chains().last().map_or(0, Chain::end) - self.base as usize
    }

    /// The addresses of the words that these rows have, of the words the transcript takes, those drawn from it, and the trees': of each message the
    /// words of its blocks and then the 17 of its last state.
    pub fn places(&self) -> [Vec<u32>; 3] {
        let words = |row: usize, n: usize| (32 * row..32 * row + n).map(|a| a as u32);
        let mut out: [Vec<u32>; 3] = Default::default();
        for (n, c) in self.chains().iter().enumerate() {
            for (i, (len, ..)) in c.blocks.iter().enumerate() {
                out[if n == 0 { 0 } else { 2 }].extend(words(c.taken(i), *len as usize));
                if n == 0 && self.calls[i].1 {
                    out[1].extend(words(c.out(i), RATE));
                } else if n > 0 && i + 1 == c.blocks.len() {
                    out[2].extend(words(c.out(i), RATE));
                }
            }
        }
        out
    }

    /// The lengths of the blocks, and the count of the rows.
    pub fn check(&self) -> Result<(), String> {
        if let Some((len, _)) = self.calls.iter().find(|(len, _)| *len > 16) {
            return Err(format!("a call of the transcript takes {len} words"));
        }
        for s in &self.sponges {
            match s.blocks.split_last() {
                Some((last, whole)) if *last <= 16 && whole.iter().all(|len| *len == 17) => (),
                _ => return Err(format!("a tree's message in blocks of {:?} words", s.blocks)),
            }
        }
        let rows = self.count();
        if rows != self.rows as usize || !matches!(self.lead, 0 | 64) || self.base % 64 != 0 {
            return Err(format!("{} rows from {} on, {} of them leading, for hashing that takes {rows}", self.rows, self.base, self.lead));
        }
        Ok(())
    }

    /// What each row from `base` on is, up to the last that hashes.
    pub fn schedule(&self) -> Vec<HashRow> {
        let mut out = vec![HashRow::default(); self.rows as usize];
        for c in self.chains() {
            for (i, (len, fin, domain)) in c.blocks.iter().enumerate() {
                let rows = &mut out[c.first(i) - self.base as usize..];
                let kind = if i == 0 { Kind::First } else { Kind::Absorb };
                rows[0] = HashRow { kind, len: *len, fin: *fin, kappa: if *fin { *domain as u64 } else { 0 } };
                for j in 0..12 {
                    let kappa = if j == 0 { 0 } else { RC12[j - 1] };
                    let (theta, sigma) = if j == 0 { (Kind::Theta0, Kind::Sigma0) } else { (Kind::Theta, Kind::Sigma) };
                    rows[2 * j + 1] = HashRow { kind: theta, kappa, ..HashRow::default() };
                    rows[2 * j + 2] = HashRow { kind: sigma, ..HashRow::default() };
                }
                rows[25] = HashRow { kind: Kind::Out, kappa: RC12[11], ..HashRow::default() };
            }
        }
        out
    }

    /// The states of every call, from the words it takes, which `words` has by address.
    pub fn run(&self, words: &mut [u64]) {
        for c in self.chains() {
            let mut state: State = [0; 25];
            for (i, (len, fin, domain)) in c.blocks.iter().enumerate() {
                let (len, taken) = (*len as usize, 32 * c.taken(i));
                (0..len).for_each(|l| state[l] ^= words[taken + l]);
                if *fin {
                    state[len] ^= *domain as u64;
                    state[RATE - 1] ^= 1 << 63;
                }
                let mut row = 32 * c.first(i);
                words[row..row + 25].copy_from_slice(&state);
                for (j, rc) in RC12.iter().enumerate() {
                    let parity: [u64; 5] = std::array::from_fn(|x| (0..5).fold(0, |p, y| p ^ state[x + 5 * y]));
                    let offsets: [u64; 5] = std::array::from_fn(|x| parity[(x + 4) % 5] ^ parity[(x + 1) % 5].rotate_left(1));
                    row += 32;
                    words[row..row + 5].copy_from_slice(&parity);
                    words[row + OFFSETS..row + OFFSETS + 5].copy_from_slice(&offsets);
                    words[row + LANE0] = if j == 0 { 0 } else { state[0] };
                    row += 32;
                    (0..25).for_each(|l| words[row + l] = state[l] ^ offsets[l % 5]);
                    round(&mut state, *rc);
                }
                words[row + 32..row + 57].copy_from_slice(&state);
            }
        }
    }
}

/// Where the round's rotations and permutation take place `u` of lane `l` from.
fn source(l: usize, u: usize) -> (usize, usize) {
    (PI_SRC[l], (u + 64 - RHO[PI_SRC[l]] as usize) % 64)
}

/// The three places of a state after theta that chi reads for place `u` of lane `l`.
fn read(l: usize, u: usize) -> [(usize, usize); 3] {
    std::array::from_fn(|i| source((l + i) % 5 + 5 * (l / 5), u))
}

/// The carries in row `r` of parities, whose cells are `cells`, from the words of the rows up to it.
pub(crate) fn carries_from_words(words: &[u64], r: usize, kind: Kind, cells: &mut [u8]) {
    let prev = &words[32 * (r - 1)..32 * (r - 1) + 25];
    let state: [u64; 25] = match kind {
        Kind::Theta0 => std::array::from_fn(|l| prev[l]),
        Kind::Theta => {
            let rot: [u64; 25] = std::array::from_fn(|l| prev[PI_SRC[l]].rotate_left(RHO[PI_SRC[l]]));
            std::array::from_fn(|l| {
                if l == 0 {
                    words[32 * r + LANE0]
                } else {
                    let (l1, l2) = ((l + 1) % 5 + 5 * (l / 5), (l + 2) % 5 + 5 * (l / 5));
                    rot[l] ^ (!rot[l1] & rot[l2])
                }
            })
        }
        _ => return,
    };
    for x in 0..5 {
        let (w0, w1, w2, w3, w4) = (state[x], state[x + 5], state[x + 10], state[x + 15], state[x + 20]);
        let s1 = w0 ^ w1 ^ w2;
        let c1 = (w0 & w1) | (w2 & (w0 ^ w1));
        let c2 = (s1 & w3) | (w4 & (s1 ^ w3));
        for u in 0..64 {
            cells[CARRIES + x + 32 * u] = (((c1 >> u) & 1) + ((c2 >> u) & 1)) as u8;
        }
    }
}

/// `x` and `y` xored, where they are bits.
fn xor(x: i64, y: i64) -> i64 {
    x + y - 2 * x * y
}

/// Place `u` of lane `l` after chi, of the state after theta in row `r`.
fn chi(t: &impl Fn(usize, usize, usize) -> i64, r: usize, l: usize, u: usize) -> i64 {
    let [x, y, z] = read(l, u).map(|(l, u)| t(r, l, u));
    xor(x, z - y * z)
}

/// Place `u` of lane `l` of the state whose parities row `r` has.
fn before(t: &impl Fn(usize, usize, usize) -> i64, r: usize, l: usize, u: usize, kind: Kind) -> i64 {
    match (kind, l) {
        (Kind::Theta0, _) => t(r - 1, l, u),
        (_, 0) => t(r, LANE0, u),
        _ => chi(t, r - 1, l, u),
    }
}

/// The two equations of cell `u` of word `b` of row `r`, whose kind the fixed cells of the table say: the left sides, zero where they hold. A
/// cell without one, or with one alone, has zero for it. The first two rows of a table hash nothing.
pub fn defect(table: &[u8], r: usize, b: usize, u: usize) -> [i64; 2] {
    let t = |r: usize, b: usize, u: usize| table[(r << 11) + b + 32 * u] as i64;
    let flag = |c: usize| t(r, 31, c);
    let bit = |x: i64| x * (x - 1);
    let own = t(r, b, u);
    let mut out = [0; 2];
    let mut add = |kind: Kind, of: &dyn Fn() -> [i64; 2]| {
        let on = kind.cell().map_or(0, flag);
        if on != 0 {
            let of = of();
            (0..2).for_each(|i| out[i] += on * of[i]);
        }
    };
    for kind in [Kind::Theta0, Kind::Theta] {
        add(kind, &|| match b {
            0..5 => {
                let sum: i64 = (0..5).map(|y| before(&t, r, b + 5 * y, u, kind)).sum();
                [own + 2 * t(r, CARRIES + b, u) - sum, bit(own)]
            }
            OFFSETS..CARRIES => [own - xor(t(r, (b - OFFSETS + 4) % 5, u), t(r, (b - OFFSETS + 1) % 5, (u + 63) % 64)), 0],
            LANE0 if kind == Kind::Theta => [own - xor(chi(&t, r - 1, 0, u), t(r, 27, u)), 0],
            _ => [0; 2],
        });
    }
    for kind in [Kind::Sigma0, Kind::Sigma] {
        add(kind, &|| match (b, kind) {
            (25.., _) => [0; 2],
            (_, Kind::Sigma0) => [own - xor(t(r - 2, b, u), t(r - 1, OFFSETS + b % 5, u)), 0],
            (0, _) => [own - xor(t(r - 1, LANE0, u), t(r - 1, OFFSETS, u)), 0],
            _ => [own - xor(chi(&t, r - 2, b, u), t(r - 1, OFFSETS + b % 5, u)), 0],
        });
    }
    add(Kind::Out, &|| match b {
        0 => [own - xor(chi(&t, r - 1, 0, u), t(r, 27, u)), 0],
        1..25 => [own - chi(&t, r - 1, b, u), 0],
        _ => [0; 2],
    });
    // What a call's padded block has past its words.
    let pad = || (if u < 8 { flag(PAD + b) * t(r, 27, u) } else { 0 }) + if (b, u) == (RATE - 1, 63) { flag(FIN) } else { 0 };
    add(Kind::Absorb, &|| match b {
        0..RATE => [own - xor(t(r - 2, b, u), flag(TAKEN + b) * t(r - 1, b, u) + pad()), bit(own)],
        RATE..25 => [own - t(r - 2, b, u), bit(own)],
        _ => [0; 2],
    });
    add(Kind::First, &|| match b {
        0..RATE => [(1 - flag(TAKEN + b)) * (own - pad()), bit(own)],
        RATE..25 => [own, bit(own)],
        _ => [0; 2],
    });
    out
}
