// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a market's number is: a function of the states of chains (Lean `PanZk.Zkvm.MarketRule`, definition by definition).
//!
//! A [`Feed`] names 256 bits of the state of a chain, a [`Read`] makes a number of them, a [`Path`] takes the number at the times of a [`Window`] and makes one of all, and a [`Rule`]
//! is a path, the median of several, or the cell of two rules together. Whoever knows enough of the chains evaluates it ([`Rule::eval`]) and everybody comes to one number (Lean
//! `receivers_agree`). What a receiver takes as knowledge is [`super::market_evidence`]'s.
//!
//! [`Rule::Signers`] is of another kind: it is no function of any state, and whoever holds its keys says what the market comes to (Lean `tooth_signers_say_two`). It stands alone, so no
//! number that is read is mixed with one that is told.
//!
//! It needs no hash and no prover, so a wallet includes this file.

/// 256 bits of a state, the lowest word first.
pub type Block = [u64; 4];
type Id = [u64; 4];

/// Times of a window at most, and paths of a rule.
pub const MOST_TIMES: u32 = 512;
pub const MOST_PATHS: usize = 8;
/// Steps of a [`Feed::Ledger`]'s way.
pub const MOST_WAY: usize = 40;
/// Cells of a joint rule on each side.
const MOST_CUTS: usize = 31;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Feed {
    /// In the ledger `inst`, which is the market's own where it is [`Feed::HERE`], of the account at `key`: block `block` of its record, or, below it, the block at the end of `way` down the tree of hashes that this block is the root of.
    /// `true` is right.
    Ledger { inst: Id, key: Id, block: u8, way: Vec<bool> },
    /// 32 bytes of a Solana account's data. The value at a slot is what the account was last left with. `chain` is the genesis hash.
    Solana { chain: [u8; 32], address: [u8; 32], offset: u32 },
    /// A storage word of a contract, after a block.
    Evm { chain: u64, account: [u8; 20], slot: [u8; 32] },
}

/// `n` bits from bit `lo` on.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bits {
    pub lo: u16,
    pub n: u16,
}

impl Bits {
    pub const fn word(i: u16) -> Self {
        Bits { lo: 64 * i, n: 64 }
    }

    fn sound(&self) -> bool {
        self.n != 0 && self.lo.checked_add(self.n).is_some_and(|e| e <= 256)
    }

    /// The bits without the lowest `cut`, or the most there is (Lean `cap (of x / 2 ^ cut)`).
    fn of(&self, x: &Block, cut: u16) -> u64 {
        let (lo, end) = (self.lo + cut.min(self.n), self.lo + self.n);
        let bit = |i: u16| x[usize::from(i / 64)] >> (i % 64) & 1;
        if (lo.saturating_add(64)..end).any(|i| bit(i) == 1) {
            return u64::MAX;
        }
        (lo..end.min(lo.saturating_add(64))).map(|i| bit(i) << (i - lo)).sum()
    }
}

/// How the number is in the bits. One over 64 bits is the most there is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Read {
    Whole(Bits),
    /// `unit` times the one over the other: a price, of two reserves.
    Ratio { a: Bits, b: Bits, unit: u64 },
    /// `unit` times the square of a root, whose lowest `cut` bits are left out and whose square then has `shift` bits after the point: a price, of the root that a pool keeps.
    Square { a: Bits, cut: u16, shift: u8, unit: u64 },
    /// The same price the other way around.
    Inverse { a: Bits, cut: u16, shift: u8, unit: u64 },
}

/// Lean `over`.
fn over(n: u128, d: u128) -> u64 {
    n.checked_div(d).map_or(u64::MAX, |q| q.try_into().unwrap_or(u64::MAX))
}

impl Read {
    fn sound(&self) -> bool {
        match self {
            Read::Whole(a) => a.sound(),
            Read::Ratio { a, b, unit } => a.sound() && b.sound() && a.n <= 64 && b.n <= 64 && *unit != 0,
            Read::Square { a, shift, unit, .. } | Read::Inverse { a, shift, unit, .. } => a.sound() && *shift <= 64 && *unit != 0,
        }
    }

    /// Lean `Read.of`, of a read that is sound.
    pub fn of(&self, x: &Block) -> u64 {
        let square = |a: &Bits, cut| u128::from(a.of(x, cut)).pow(2);
        match self {
            Read::Whole(a) => a.of(x, 0),
            Read::Ratio { a, b, unit } => over(u128::from(a.of(x, 0)) * u128::from(*unit), b.of(x, 0).into()),
            Read::Square { a, cut, shift, unit } => {
                // The product has 192 bits: `top` over the lowest 64.
                let (s, unit) = (square(a, *cut), u128::from(*unit));
                let low = (s as u64 as u128) * unit;
                let top = (s >> 64) * unit + (low >> 64);
                let n = if *shift == 64 { Some(top) } else { top.checked_mul(1 << (64 - shift)).map(|t| t + (low as u64 as u128 >> shift)) };
                n.and_then(|n| n.try_into().ok()).unwrap_or(u64::MAX)
            }
            Read::Inverse { a, cut, shift, unit } => match square(a, *cut) {
                // `unit << 64` has 128 bits.
                d => over(u128::from(*unit) << *shift, d),
            },
        }
    }
}

/// The times `start`, `start + every`, …, `count` of them: slots of a ledger or of Solana, or numbers of blocks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Window {
    pub start: u64,
    pub every: u64,
    pub count: u32,
}

impl Window {
    pub const fn at(time: u64) -> Self {
        Window { start: time, every: 1, count: 1 }
    }

    fn sound(&self) -> bool {
        self.every != 0 && (1..=MOST_TIMES).contains(&self.count) && self.every.checked_mul(self.count.into()).and_then(|n| n.checked_add(self.start)).is_some()
    }

    pub fn times(&self) -> impl Iterator<Item = u64> + use<> {
        let w = *self;
        (0..u64::from(w.count)).map(move |i| w.start + i * w.every)
    }

    /// The last of them.
    pub fn end(&self) -> u64 {
        self.start + u64::from(self.count - 1) * self.every
    }
}

/// What a path is asked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Stat {
    Last,
    /// Rounded down. The times are evenly apart, so it is an average over time.
    Mean,
    Least,
    Most,
    /// 1 when some sample is at `level` or over it (`up`), or at it or under it, and 0 when none is.
    Touches { up: bool, level: u64 },
    /// How many samples are from `lo` to `hi`.
    Within { lo: u64, hi: u64 },
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Path {
    pub feed: Feed,
    pub read: Read,
    pub window: Window,
    pub stat: Stat,
}

impl Path {
    fn sound(&self) -> bool {
        let feed = match &self.feed {
            Feed::Ledger { block, way, .. } => *block < 6 && way.len() <= MOST_WAY,
            Feed::Solana { .. } | Feed::Evm { .. } => true,
        };
        feed && self.read.sound() && self.window.sound()
    }

    /// Lean `Path.eval`: one sample that touches a level is enough to say so, and everything else takes all of them.
    pub fn eval(&self, view: &dyn Fn(&Feed, u64) -> Option<Block>) -> Option<u64> {
        let samples = || self.window.times().map(|t| view(&self.feed, t).map(|b| self.read.of(&b)));
        if let Stat::Touches { up, level } = self.stat {
            let hits = |x: u64| if up { level <= x } else { x <= level };
            if samples().flatten().any(hits) {
                return Some(1);
            }
        }
        let all: Vec<u64> = samples().collect::<Option<_>>()?;
        Some(match self.stat {
            Stat::Last => *all.last()?,
            Stat::Mean => (all.iter().map(|x| u128::from(*x)).sum::<u128>() / all.len() as u128) as u64,
            Stat::Least => *all.iter().min()?,
            Stat::Most => *all.iter().max()?,
            Stat::Touches { .. } => 0,
            Stat::Within { lo, hi } => all.iter().filter(|x| (lo..=hi).contains(x)).count() as u64,
        })
    }
}

/// How a market takes its number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Rule {
    Path(Path),
    /// The least median of several paths: of what several pools or chains say of one thing.
    Median(Vec<Path>),
    /// The cell of the one among its cuts and of the other among its own, the first the slower. With [`super::partition_key::Basis::Ranges`] of `1, 2, …` each is a leg.
    Joint { a: Box<Rule>, cuts: Vec<u64>, b: Box<Rule>, then: Vec<u64> },
    /// The cell of `b` where `a` is in the cell `row`; and one more cell where it is in another, whatever `b` comes to.
    Given { a: Box<Rule>, cuts: Vec<u64>, row: u32, b: Box<Rule>, then: Vec<u64> },
    /// **Not of any state**: a median of the words of at least `quorum` of `signers`.
    Signers { signers: Vec<[u8; 32]>, quorum: u16 },
}

/// Lean `cellOf`.
pub fn cell(cuts: &[u64], x: u64) -> u64 {
    cuts.iter().filter(|c| **c <= x).count() as u64
}

/// Whether `m` is one of `l` and at most half are on either side (Lean `IsMedian`).
pub fn is_median(m: u64, l: &[u64]) -> bool {
    let few = |p: &dyn Fn(u64) -> bool| 2 * l.iter().filter(|x| p(**x)).count() <= l.len();
    l.contains(&m) && few(&|x| x < m) && few(&|x| x > m)
}

impl Rule {
    /// Whether there are no signers in it (Lean `Rule.Proved`).
    pub fn proved(&self) -> bool {
        !matches!(self, Rule::Signers { .. })
    }

    pub fn paths(&self) -> Vec<&Path> {
        match self {
            Rule::Path(p) => vec![p],
            Rule::Median(l) => l.iter().collect(),
            Rule::Joint { a, b, .. } | Rule::Given { a, b, .. } => [a.paths(), b.paths()].concat(),
            Rule::Signers { .. } => vec![],
        }
    }

    pub fn sound(&self) -> bool {
        match self {
            Rule::Signers { signers, quorum } => {
                let named = |i: usize| signers[..i].contains(&signers[i]);
                *quorum != 0 && usize::from(*quorum) <= signers.len() && !(0..signers.len()).any(named)
            }
            _ => self.shape(3) && (1..=MOST_PATHS).contains(&self.paths().len()) && self.paths().iter().all(|p| p.sound()),
        }
    }

    fn shape(&self, deep: u8) -> bool {
        let cuts = |l: &[u64]| l.is_sorted() && l.len() <= MOST_CUTS;
        match self {
            Rule::Path(_) => true,
            Rule::Median(l) => !l.is_empty(),
            Rule::Joint { a, cuts: c, b, then } | Rule::Given { a, cuts: c, b, then, .. } => deep != 0 && cuts(c) && cuts(then) && a.shape(deep - 1) && b.shape(deep - 1),
            Rule::Signers { .. } => false,
        }
    }

    /// Lean `Rule.eval`. `None` where not enough is known, and of signers.
    pub fn eval(&self, view: &dyn Fn(&Feed, u64) -> Option<Block>) -> Option<u64> {
        match self {
            Rule::Path(p) => p.eval(view),
            Rule::Median(l) => {
                let all = l.iter().map(|p| p.eval(view)).collect::<Option<Vec<_>>>()?;
                all.iter().copied().filter(|m| is_median(*m, &all)).min()
            }
            Rule::Joint { a, cuts, b, then } => Some(cell(cuts, a.eval(view)?) * (then.len() as u64 + 1) + cell(then, b.eval(view)?)),
            Rule::Given { a, cuts, row, b, then } => match cell(cuts, a.eval(view)?) == u64::from(*row) {
                true => Some(cell(then, b.eval(view)?)),
                false => Some(then.len() as u64 + 1),
            },
            Rule::Signers { .. } => None,
        }
    }

    /// Whether the rule asks for `feed` at `time`.
    pub fn asks(&self, feed: &Feed, time: u64) -> bool {
        self.paths().iter().any(|p| p.feed == *feed && time >= p.window.start && time <= p.window.end() && (time - p.window.start) % p.window.every == 0)
    }

    // --- Bytes ---

    pub fn write(&self, b: &mut Vec<u8>) {
        let list = |b: &mut Vec<u8>, l: &[u64]| {
            b.push(l.len() as u8);
            b.extend(l.iter().flat_map(|w| w.to_le_bytes()));
        };
        match self {
            Rule::Path(p) => {
                b.push(0);
                p.write(b);
            }
            Rule::Median(l) => {
                b.extend([1, l.len() as u8]);
                l.iter().for_each(|p| p.write(b));
            }
            Rule::Joint { a, cuts, b: other, then } => {
                b.push(2);
                a.write(b);
                list(b, cuts);
                other.write(b);
                list(b, then);
            }
            Rule::Given { a, cuts, row, b: other, then } => {
                b.push(3);
                a.write(b);
                list(b, cuts);
                b.extend(row.to_le_bytes());
                other.write(b);
                list(b, then);
            }
            Rule::Signers { signers, quorum } => {
                b.push(4);
                b.extend(quorum.to_le_bytes());
                b.extend((signers.len() as u16).to_le_bytes());
                b.extend(signers.as_flattened());
            }
        }
    }

    pub fn read(b: &mut &[u8]) -> Option<Self> {
        Self::read_to(b, 3)
    }

    fn read_to(b: &mut &[u8], deep: u8) -> Option<Self> {
        let list = |b: &mut &[u8]| {
            let n = take::<1>(b)?[0];
            if usize::from(n) > MOST_CUTS { None } else { (0..n).map(|_| word(b)).collect::<Option<Vec<u64>>>() }
        };
        let below = |b: &mut &[u8]| Self::read_to(b, deep.checked_sub(1)?).map(Box::new);
        Some(match take::<1>(b)?[0] {
            0 => Rule::Path(Path::read(b)?),
            1 => {
                let n = take::<1>(b)?[0];
                if usize::from(n) > MOST_PATHS {
                    return None;
                }
                Rule::Median((0..n).map(|_| Path::read(b)).collect::<Option<_>>()?)
            }
            2 => Rule::Joint { a: below(b)?, cuts: list(b)?, b: below(b)?, then: list(b)? },
            3 => Rule::Given { a: below(b)?, cuts: list(b)?, row: u32::from_le_bytes(take(b)?), b: below(b)?, then: list(b)? },
            4 => {
                let (quorum, n) = (u16::from_le_bytes(take(b)?), u16::from_le_bytes(take(b)?));
                Rule::Signers { signers: (0..n).map(|_| take(b)).collect::<Option<_>>()?, quorum }
            }
            _ => return None,
        })
    }
}

impl Feed {
    /// Stands for the ledger that the market itself is in, whose name nobody has when its first accounts are made.
    pub const HERE: Id = [0; 4];

    pub fn write(&self, b: &mut Vec<u8>) {
        match self {
            Feed::Ledger { inst, key, block, way } => {
                b.push(0);
                b.extend(inst.iter().chain(key).flat_map(|w| w.to_le_bytes()));
                b.extend([*block, way.len() as u8]);
                b.extend(way.iter().map(|r| u8::from(*r)));
            }
            Feed::Solana { chain, address, offset } => {
                b.push(1);
                b.extend([&chain[..], address, &offset.to_le_bytes()].concat());
            }
            Feed::Evm { chain, account, slot } => {
                b.push(2);
                b.extend([&chain.to_le_bytes()[..], account, slot].concat());
            }
        }
    }

    pub fn read(b: &mut &[u8]) -> Option<Self> {
        let id = |b: &mut &[u8]| Some([word(b)?, word(b)?, word(b)?, word(b)?]);
        let side = |b: &mut &[u8]| match take::<1>(b)?[0] {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        };
        Some(match take::<1>(b)?[0] {
            0 => {
                let (inst, key, [block, n]) = (id(b)?, id(b)?, take(b)?);
                if usize::from(n) > MOST_WAY {
                    return None;
                }
                Feed::Ledger { inst, key, block, way: (0..n).map(|_| side(b)).collect::<Option<_>>()? }
            }
            1 => Feed::Solana { chain: take(b)?, address: take(b)?, offset: u32::from_le_bytes(take(b)?) },
            2 => Feed::Evm { chain: word(b)?, account: take(b)?, slot: take(b)? },
            _ => return None,
        })
    }
}

impl Path {
    fn write(&self, b: &mut Vec<u8>) {
        self.feed.write(b);
        let bits = |b: &mut Vec<u8>, x: &Bits| b.extend([x.lo.to_le_bytes(), x.n.to_le_bytes()].as_flattened());
        match &self.read {
            Read::Whole(a) => {
                b.push(0);
                bits(b, a);
            }
            Read::Ratio { a, b: d, unit } => {
                b.push(1);
                bits(b, a);
                bits(b, d);
                b.extend(unit.to_le_bytes());
            }
            Read::Square { a, cut, shift, unit } | Read::Inverse { a, cut, shift, unit } => {
                b.push(if matches!(self.read, Read::Square { .. }) { 2 } else { 3 });
                bits(b, a);
                b.extend(cut.to_le_bytes());
                b.push(*shift);
                b.extend(unit.to_le_bytes());
            }
        }
        b.extend([self.window.start, self.window.every, self.window.count.into()].map(u64::to_le_bytes).as_flattened());
        let (kind, x, y) = match self.stat {
            Stat::Last => (0u8, 0, 0),
            Stat::Mean => (1, 0, 0),
            Stat::Least => (2, 0, 0),
            Stat::Most => (3, 0, 0),
            Stat::Touches { up, level } => (4, up.into(), level),
            Stat::Within { lo, hi } => (5, lo, hi),
        };
        b.push(kind);
        b.extend([x, y].map(u64::to_le_bytes).as_flattened());
    }

    fn read(b: &mut &[u8]) -> Option<Self> {
        let feed = Feed::read(b)?;
        let bits = |b: &mut &[u8]| Some(Bits { lo: u16::from_le_bytes(take(b)?), n: u16::from_le_bytes(take(b)?) });
        let read = match take::<1>(b)?[0] {
            0 => Read::Whole(bits(b)?),
            1 => Read::Ratio { a: bits(b)?, b: bits(b)?, unit: word(b)? },
            k @ (2 | 3) => {
                let (a, cut, [shift], unit) = (bits(b)?, u16::from_le_bytes(take(b)?), take(b)?, word(b)?);
                if k == 2 { Read::Square { a, cut, shift, unit } } else { Read::Inverse { a, cut, shift, unit } }
            }
            _ => return None,
        };
        let window = Window { start: word(b)?, every: word(b)?, count: word(b)?.try_into().ok()? };
        let stat = match (take::<1>(b)?[0], word(b)?, word(b)?) {
            (0, 0, 0) => Stat::Last,
            (1, 0, 0) => Stat::Mean,
            (2, 0, 0) => Stat::Least,
            (3, 0, 0) => Stat::Most,
            (4, up @ (0 | 1), level) => Stat::Touches { up: up == 1, level },
            (5, lo, hi) => Stat::Within { lo, hi },
            _ => return None,
        };
        Some(Path { feed, read, window, stat })
    }
}

fn take<const N: usize>(b: &mut &[u8]) -> Option<[u8; N]> {
    let (x, rest) = b.split_first_chunk()?;
    *b = rest;
    Some(*x)
}

fn word(b: &mut &[u8]) -> Option<u64> {
    take(b).map(u64::from_le_bytes)
}
