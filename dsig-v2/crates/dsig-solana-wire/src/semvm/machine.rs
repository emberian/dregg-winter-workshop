// SPDX-License-Identifier: AGPL-3.0-or-later
//! The check of a transparent `SemVm` proof in as many calls as it takes.
//!
//! A check is an account: the proof, and how far the check has come. The proof is the words its transcript absorbs, in order, and
//! then the openings of its trees. A call goes on from where the last one stopped, spending what [`Fe`] and [`price`] say each unit
//! of work costs until the next one does not fit; nothing reads the transaction's meter.
//!
//! 1. The key's program runs on the absorbed and the drawn words, and every value it checks is zero. The transcript is run over the
//!    words as the program comes to need them: the header's words are the key's, but for the statement and the root, and the drawn
//!    words are kept.
//! 2. The openings: each queried fiber is folded and hashed, each tree climbed to its root, and the last folds are the final
//!    polynomial's values.
//!
//! A word the check has read is not written again, so the proof may arrive while it is checked: a call says how many of its words
//! are there, in order from the first, and the check goes on over those.
//!
//! The program is `PanZk.Zkvm.TransparentRun`'s for each coprocessor and the claim batch, made smaller ([`super::key`]), and
//! the arithmetic of the opening. The challenge field is `GF(2^64)^3` or `GF(2^64)^5`, as the key says ([`Fe`]). Field values are
//! in the tower basis of [`crate::field`]; the proof's are not, and are mapped as they are read.

use crate::field::{Ext3, Ext5, GF2_64, PreMulGf64, SlabExt, ext3_combine, ext3_forms, ext5_combine, ext5_forms, gf64_mul};
use crate::keccak::{Digest, Keccak256Oracle};

pub const KEY_MAGIC: u64 = u64::from_le_bytes(*b"SSQSVK05");
/// The rows of the circuits that keys run over ([`super::key::book`]).
pub const BOOK_MAGIC: u64 = u64::from_le_bytes(*b"SSQROWS1");
pub const CHECK_MAGIC: u64 = u64::from_le_bytes(*b"SSQCHK03");

/// The words of a key before its tables, by name.
pub mod k {
    pub const MAGIC: usize = 0;
    /// Words the transcript absorbs, and of those the header's.
    pub const ABSORBED: usize = 1;
    pub const HEADER: usize = 2;
    /// Where the statement's words are in the header, and the root's.
    pub const STATEMENT: usize = 3;
    pub const ROOT: usize = 4;
    /// The header's words; a word for each run of equal turns of the transcript, the words absorbed, then drawn, 16 bits each, and how
    /// many turns; a constant, of as many words as the field has limbs, and a constant
    /// of the base field; the program, four units a word: each where it is in the key and how many.
    pub const HEADER_AT: usize = 5;
    pub const TURNS: usize = 6;
    pub const CONSTS: usize = 8;
    pub const SCALARS: usize = 10;
    pub const OPS: usize = 12;
    pub const REGS: usize = 14;
    pub const DRAWS: usize = 15;
    /// The conjugates `X^(2^a)` of the base field's generator, `a < 64`, then `1 / m'(X^(2^a))` for its minimal polynomial `m`.
    pub const FROB_X: usize = 16;
    /// `dual_Y(v)^(2^b)` by `b` then `v`, as masks.
    pub const FROB_Y: usize = 17;
    /// The opening: `log2` of the domain, stages, queries, the final polynomial's variables.
    pub const DOMAIN: usize = 18;
    pub const STAGES: usize = 19;
    pub const QUERIES: usize = 20;
    pub const FINAL_VARS: usize = 21;
    /// The first drawn word of the queries; the first absorbed word of the final coefficients.
    pub const QUERY_DRAWS: usize = 22;
    pub const FINAL_AT: usize = 23;
    /// By step, [`super::step_len`] words: the coordinate's offset and basis.
    pub const STEPS: usize = 24;
    /// By fold, the first drawn word of its two challenges.
    pub const FOLDS: usize = 25;
    /// Eight words: each stage's variables, then eight: the first absorbed word of its root.
    pub const STAGE_VARS: usize = 26;
    pub const STAGE_ROOTS: usize = 34;
    /// Words of a field value: 3 or 5.
    pub const LIMBS: usize = 42;
    /// Words of the statement: [`super::STATEMENT_WORDS`] of a state book with the step book's outputs, 15 of a book without any.
    pub const STATEMENT_LEN: usize = 43;
    /// The digest of the account that has the circuits' rows.
    pub const BOOK: usize = 44;
    pub const LEN: usize = 48;
}
pub const MAX_STAGES: usize = 8;
/// Words of step `t` of a code of `2^domain` positions, and where they are among those of all steps.
pub const fn step_len(domain: usize, t: usize) -> usize {
    domain - t
}
const fn step_at(domain: usize, t: usize) -> usize {
    t * domain - t * t.saturating_sub(1) / 2
}
/// Queries a key may have.
pub const MAX_QUERIES: usize = 128;
/// Variables of the point `FROB` takes.
pub const MAX_FROB: usize = 32;
/// The words of a statement: the entry, the arguments and the limit; the root before; two words of the run; the outcome; the root after;
/// the instance; the actions and three digests. A finished check has this many from the statement's first on: of a book whose statement
/// is shorter ([`k::STATEMENT_LEN`]) the rest are the key's.
pub const STATEMENT_WORDS: usize = 32;
/// Whether word `i` of a statement of `n` is one a key leaves to the proof.
pub fn varies(i: usize, n: usize) -> bool {
    i >= 4 && i != 10 && i < n
}

// The program's units are 16 bits. An operand is a register, or from `CONST` on a constant.
pub const CONST: u16 = 0xC000;
/// No register: the value is zero, or the proof is refused.
pub const NONE: u16 = 0xBFFF;
pub mod op {
    pub const END: u8 = 0;
    /// `(op, n) dst at`: the `n` absorbed values from `at` on, in registers from `dst` on.
    pub const ABSORBED: u8 = 1;
    /// `(op, n) dst at`: the drawn values from `at` on.
    pub const DRAWN: u8 = 2;
    /// `(op, terms) (products, scaled) dst`, terms, then each product `(left, right)` with its operands, then each scaled
    /// `(scalar) x`: the sum of all. An operand list is a sum; 0 on the right is the left's square.
    pub const SUM: u8 = 3;
    /// `(op, n) dst at`, then `n` times `bit x`: the sum of the `x` whose bit of the absorbed word is set.
    pub const SELECT: u8 = 4;
    /// `at w w w w`: the absorbed word is this one.
    pub const WORD: u8 = 5;
    /// `at at`: two absorbed words are one.
    pub const SAME: u8 = 6;
    /// `dst alpha at`: the ring switch's sum of the 64 absorbed values from `at`.
    pub const RING: u8 = 7;
    /// `(op, n) dst alpha`, `n` operands `z`, `n` operands `r`: the ring switch's weight at `r` of `eq(z, .)`.
    pub const FROB: u8 = 8;
    /// `at bits`: the low bits of the drawn word are zero.
    pub const GRIND: u8 = 9;
    /// `dst a b`: `a b`; `dst a b`: `a + b`; `dst t a b`: `t + a b`. The most frequent sums.
    pub const MUL: u8 = 10;
    pub const ADD: u8 = 11;
    pub const MUL_ADD: u8 = 12;

    // Loops: each leaves its values in registers from `dst` on, and may take several calls.
    /// `(op, n) dst len x`: `eq(x, i)` for `i < len`, of the `n` coordinates in the registers from `x` on.
    pub const TABLE: u8 = 13;
    /// `dst n x gamma g2`: the `n` values from `x` on, then `gamma` times each, then `g2` times each.
    pub const PLACES: u8 = 14;
    /// `(op, d) dst n claim absorbed drawn w`: `n` rounds of a sum-check of degree `d`: the challenges, then the claim they leave. The
    /// constants of the degree ([`super::super::key`]) are those of the base field from `w` on.
    pub const ROUNDS: u8 = 15;
    /// `dst n claim absorbed drawn`: `n` rounds `(c0, c2)`.
    pub const QUADS: u8 = 16;
    /// `dst entry places bits`: the constants of a region's rows, the entry of the book: `places` the weights of their places, `bits`
    /// the `eq` table of the bits of a word.
    pub const CONSTANTS: u8 = 17;
    /// `dst entry places words shifts`: the terms of a region's rows: `sum_word words[word] sum_shift shifts[shift] sum_place places[place]`.
    pub const ROWS: u8 = 18;
    /// `dst n`, then `n` operands: those, in a row.
    pub const COPY: u8 = 19;
}

// The words of a check.
pub mod c {
    pub const MAGIC: usize = 0;
    pub const PAYER: usize = 1;
    pub const KEY: usize = 5;
    pub const PHASE: usize = 9;
    /// Words of the proof.
    pub const PROOF: usize = 10;
    /// Where the current phase is, by its own use.
    pub const AT: usize = 11;
    pub const CHAIN: usize = 20;
    pub const CONSUMED: usize = 28;
    /// Words of the proof the transcript absorbs. Those after are the openings, each read once.
    pub const ABSORBED: usize = 29;
    pub const LEN: usize = 32;
}
pub const UPLOAD: u64 = 0;
pub const PROGRAM: u64 = 1;
pub const FACTORS: u64 = 2;
pub const LEAVES: u64 = 3;
pub const TREE: u64 = 4;
pub const FINAL: u64 = 5;
pub const DONE: u64 = 6;
/// The batch checked is the next of a vault.
pub const SETTLED: u64 = 7;

// `AT` while the program runs: the transcript's turn, the blocks drawn in it, the words it has absorbed and drawn; the program's next
// unit, and where in the operation there it is, zero at its start.
const TURN: usize = 0;
const BLOCK: usize = 1;
const TAKEN: usize = 2;
const DRAWN: usize = 3;
/// Turns done of the run of equal ones.
const TIMES: usize = 4;
const PC: usize = 5;
const PIECE: usize = 6;

const FACTOR_VARS: usize = 40;

/// Compute units of the work that is no field's, over what it costs at most.
pub mod price {
    /// The instruction, and the one beside it that writes the next words of the proof.
    pub const CALL: u64 = 12_000;
    /// A drawn block of the transcript, and each word absorbed into it.
    pub const BLOCK: u64 = 900;
    pub const BLOCK_WORD: u64 = 5;
    pub const HEADER_WORD: u64 = 12;
    pub const OP: u64 = 160;
    /// An operation that reads values, beside those.
    pub const READ: u64 = 60;
    pub const HASH: u64 = 450;
    /// A bit of a query's place, a fold.
    pub const PLACE_BIT: u64 = 90;
}

/// A challenge field as the machine computes in it: `GF(2^64)^LIMBS` over the tower basis, and what its work costs in compute units,
/// at most.
pub trait Fe: SlabExt {
    /// Base products of a product.
    const FORMS: usize;
    const LOAD: u64;
    const MUL: u64;
    const ADD: u64;
    const TERM: u64;
    const PRODUCT: u64;
    const SQUARE: u64;
    /// A value times one of the base field.
    const SCALED: u64;
    /// A value times one that many are multiplied by, in a loop over registers.
    const PRE: u64;

    fn of(l: impl Fn(usize) -> u64) -> Self;
    fn words(&self) -> &[u64];
    /// The values of the linear forms whose products make a product.
    fn forms(self) -> [u64; 9];
    fn combine(f: [u64; 9]) -> Self;
    /// `x^(2^64)`, which is linear over the base field.
    fn frob64(self) -> Self;
    /// `x Y`, `Y` the generator over the base field.
    fn times_y(self) -> Self;
}

impl Fe for Ext5 {
    const FORMS: usize = 9;
    const LOAD: u64 = 480;
    const MUL: u64 = 2_600;
    const ADD: u64 = 150;
    const TERM: u64 = 50;
    const PRODUCT: u64 = 2_640;
    const SQUARE: u64 = 800;
    const SCALED: u64 = 1_250;
    const PRE: u64 = 2_150;

    #[inline(always)]
    fn of(l: impl Fn(usize) -> u64) -> Self {
        Ext5([l(0), l(1), l(2), l(3), l(4)])
    }
    #[inline(always)]
    fn words(&self) -> &[u64] {
        &self.0
    }
    #[inline(always)]
    fn forms(self) -> [u64; 9] {
        ext5_forms(self)
    }
    #[inline(always)]
    fn combine(f: [u64; 9]) -> Self {
        ext5_combine(f)
    }
    #[inline(always)]
    fn frob64(self) -> Self {
        self.frob1()
    }
    #[inline(always)]
    fn times_y(self) -> Self {
        let [a, b, c, d, e] = self.0;
        Ext5([e, a, b ^ e, c, d])
    }
}

impl Fe for Ext3 {
    const FORMS: usize = 5;
    const LOAD: u64 = 300;
    const MUL: u64 = 1_300;
    const ADD: u64 = 110;
    const TERM: u64 = 35;
    const PRODUCT: u64 = 1_330;
    const SQUARE: u64 = 330;
    const SCALED: u64 = 800;
    const PRE: u64 = 1_060;

    #[inline(always)]
    fn of(l: impl Fn(usize) -> u64) -> Self {
        Ext3([l(0), l(1), l(2)])
    }
    #[inline(always)]
    fn words(&self) -> &[u64] {
        &self.0
    }
    #[inline(always)]
    fn forms(self) -> [u64; 9] {
        let [a, b, c, d, e] = ext3_forms(self);
        [a, b, c, d, e, 0, 0, 0, 0]
    }
    #[inline(always)]
    fn combine([a, b, c, d, e, ..]: [u64; 9]) -> Self {
        ext3_combine([a, b, c, d, e])
    }
    #[inline(always)]
    fn frob64(self) -> Self {
        self.frob1()
    }
    #[inline(always)]
    fn times_y(self) -> Self {
        let [a, b, c] = self.0;
        Ext3([c, a ^ c, b])
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum Refused {
    /// The account is not a check of this key, or not in the state for the call.
    State = 200,
    /// The proof is shorter or longer than the key's proofs.
    Length,
    /// A header word is not the key's.
    Header,
    /// A value of the program is not zero, or a word not the one it must be.
    Program,
    Grinding,
    /// A tree's root is not the transcript's.
    Root,
    /// A fold is not the final polynomial's value.
    Final,
    /// The key names what it does not have, or is none the vault settles by.
    Key,
    /// The deposits or exits told are not those of the proof.
    Flows,
    /// The proof leaves claims that nothing given with it established.
    Claims,
}

#[repr(C, align(8))]
struct Bytes([u8; 8 * 256 * 8]);
static TO_TOWER: Bytes = Bytes(*include_bytes!(concat!(env!("OUT_DIR"), "/to_tower.bin")));
static FROM_TOWER: Bytes = Bytes(*include_bytes!(concat!(env!("OUT_DIR"), "/from_tower.bin")));

#[inline(always)]
fn mapped(t: &'static Bytes, x: u64) -> u64 {
    let t = t.0.as_ptr() as usize;
    // SAFETY: byte `i` of `x` indexes the `i`-th of eight tables of 256 words.
    let at = |i: usize, b: u64| unsafe { *((t + 2048 * i + b as usize) as *const u64) };
    at(0, x << 3 & 0x7f8)
        ^ at(1, x >> 5 & 0x7f8)
        ^ at(2, x >> 13 & 0x7f8)
        ^ at(3, x >> 21 & 0x7f8)
        ^ at(4, x >> 29 & 0x7f8)
        ^ at(5, x >> 37 & 0x7f8)
        ^ at(6, x >> 45 & 0x7f8)
        ^ at(7, x >> 53 & 0x7f8)
}

/// `GF(2^64)` in the proof's basis to the tower's.
#[inline(always)]
pub fn to_tower(x: u64) -> u64 {
    mapped(&TO_TOWER, x)
}

#[inline(always)]
pub fn from_tower(x: u64) -> u64 {
    mapped(&FROM_TOWER, x)
}

/// A key and a check under way. Offsets into the key are the key's own, which whoever trusts the check has pinned; what is
/// written is inside the check whatever the key says.
pub struct Machine<'a, H, F> {
    h: &'a H,
    key: &'a [u64],
    book: &'a [u64],
    c: &'a mut [u64],
    draws: usize,
    regs: usize,
    nregs: usize,
    frob: usize,
    query: usize,
    factors: usize,
    proof: usize,
    consts: usize,
    /// Words of the proof that are written.
    there: usize,
    left: u64,
    spent: bool,
    /// What the program checks, noted and not checked.
    #[cfg(feature = "std")]
    seen: Option<alloc::vec::Vec<super::key::Check>>,
    field: core::marker::PhantomData<F>,
}

/// Whether the payer of the check whose first words are `c` may write into its proof from word `at` on: a word the transcript has
/// taken stays, and so does a word of the openings that is read. The openings' trees have their roots in the transcript.
pub fn writable(c: &[u64], at: u64) -> bool {
    match c[c::PHASE] {
        UPLOAD => true,
        PROGRAM => at >= c[c::AT + TAKEN],
        FACTORS => at >= c[c::ABSORBED],
        LEAVES | TREE => at >= c[c::AT + 2],
        _ => false,
    }
}

/// Words of a field value under a key.
fn limbs(key: &[u64]) -> Option<usize> {
    key.get(k::LIMBS).map(|l| *l as usize).filter(|l| matches!(l, 3 | 5))
}

/// `(frob, query, factors)` words of a check's scratch, for a field of `l` limbs.
const fn scratch(l: usize) -> (usize, usize, usize) {
    // `s`, `t`, the two points and the sum; per query its place in two stages and in the tree being climbed, two folds, a digest.
    (l * (64 + l + 2 * MAX_FROB + 1), MAX_QUERIES * (3 + 2 * l + 4), l * FACTOR_VARS * FACTOR_VARS)
}

/// Words of a check before its proof.
pub fn state_words(key: &[u64]) -> Option<usize> {
    let (draws, regs) = (*key.get(k::DRAWS)? as usize, *key.get(k::REGS)? as usize);
    let l = limbs(key)?;
    if key.len() < k::LEN || key[k::MAGIC] != KEY_MAGIC || draws > 1 << 16 || regs > NONE as usize || key[k::DOMAIN] as usize >= FACTOR_VARS {
        return None;
    }
    // The drawn words and the registers make room for what comes after the check.
    let room = draws + l * regs;
    if room < STATEMENT_WORDS + super::settle::WORDS {
        return None;
    }
    let (frob, query, factors) = scratch(l);
    Some(c::LEN + room + frob + query + factors)
}

type Step<T = ()> = Result<T, Refused>;

/// Go on with the check in `c` under `key`, whose circuits' rows `book` has, for `budget` compute units, `there` of its proof's words
/// being written; whether the proof is checked. The book is the one the key names: whoever trusts the check has compared digests.
pub fn crank<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], budget: u64, there: u64) -> Step<bool> {
    spend(h, key, book, c, budget, there).map(|r| r.0)
}

/// [`crank`], and how many of the units are left.
pub fn spend<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], budget: u64, there: u64) -> Step<(bool, u64)> {
    fn go<H: Keccak256Oracle, F: Fe>(h: &H, key: &[u64], book: &[u64], c: &mut [u64], budget: u64, there: u64) -> Step<(bool, u64)> {
        let mut m = Machine::<H, F>::new(h, key, book, c, there)?;
        Ok((m.crank(budget)?, m.left))
    }
    match limbs(key) {
        Some(3) => go::<H, Ext3>(h, key, book, c, budget, there),
        Some(5) => go::<H, Ext5>(h, key, book, c, budget, there),
        _ => Err(Refused::Key),
    }
}

/// Whether the check under `key` whose first words are `c` is in the middle of the ring switch's weight.
pub fn weighing(key: &[u64], c: &[u64]) -> bool {
    let ops = |i: usize| key[key[k::OPS] as usize + i / 4] >> (16 * (i % 4));
    c[c::PHASE] == PROGRAM && c[c::AT + PIECE] != 0 && ops(c[c::AT + PC] as usize) as u8 == op::FROB
}

/// Run the key's program from its start on what the check holds, the transcript being done, and say what it checks.
#[cfg(feature = "std")]
pub fn checks<H: Keccak256Oracle>(h: &H, key: &[u64], book: &[u64], c: &mut [u64]) -> Step<alloc::vec::Vec<super::key::Check>> {
    match limbs(key) {
        Some(3) => Machine::<H, Ext3>::new(h, key, book, c, u64::MAX)?.checks(),
        Some(5) => Machine::<H, Ext5>::new(h, key, book, c, u64::MAX)?.checks(),
        _ => Err(Refused::Key),
    }
}

impl<'a, H: Keccak256Oracle, F: Fe> Machine<'a, H, F> {
    /// The check in the account `c` under `key`, which has the digest the check names, as `book` has the one the key names.
    pub fn new(h: &'a H, key: &'a [u64], book: &'a [u64], c: &'a mut [u64], there: u64) -> Step<Self> {
        let proof = state_words(key).ok_or(Refused::Key)?;
        if limbs(key) != Some(F::LIMBS) {
            return Err(Refused::Key);
        }
        if c.len() < proof || c[c::MAGIC] != CHECK_MAGIC || c.len() - proof != c[c::PROOF] as usize || c[c::PROOF] < key[k::ABSORBED] {
            return Err(Refused::Length);
        }
        let draws = c::LEN;
        let regs = draws + key[k::DRAWS] as usize;
        let nregs = key[k::REGS] as usize;
        let frob = regs + F::LIMBS * nregs;
        let (f, q, _) = scratch(F::LIMBS);
        let query = frob + f;
        let there = there.min(c[c::PROOF]) as usize;
        Ok(Machine {
            h,
            key,
            book,
            c,
            draws,
            regs,
            nregs,
            frob,
            query,
            factors: query + q,
            proof,
            consts: key[k::CONSTS] as usize,
            there,
            left: 0,
            spent: false,
            #[cfg(feature = "std")]
            seen: None,
            field: core::marker::PhantomData,
        })
    }

    /// Go on for `budget` compute units; whether the proof is checked.
    pub fn crank(&mut self, budget: u64) -> Step<bool> {
        (self.left, self.spent) = (budget.saturating_sub(price::CALL), false);
        while !self.spent {
            match self.c[c::PHASE] {
                PROGRAM => self.program()?,
                FACTORS => self.factors()?,
                LEAVES => self.leaves()?,
                TREE => self.tree()?,
                FINAL => self.last()?,
                DONE | SETTLED => return Ok(true),
                _ => return Err(Refused::State),
            }
        }
        Ok(false)
    }

    #[cfg(feature = "std")]
    fn checks(&mut self) -> Step<alloc::vec::Vec<super::key::Check>> {
        self.phase(PROGRAM);
        // The transcript is done: every word is taken and drawn.
        self.set(TURN, self.key[k::TURNS + 1] as usize);
        self.set(TAKEN, self.key[k::ABSORBED] as usize);
        self.set(DRAWN, self.key[k::DRAWS] as usize);
        (self.left, self.spent, self.seen) = (u64::MAX, false, Some(alloc::vec::Vec::new()));
        self.program()?;
        Ok(self.seen.take().unwrap_or_default())
    }

    #[cfg(feature = "std")]
    fn note(&mut self, c: impl FnOnce() -> super::key::Check) -> bool {
        self.seen.as_mut().map(|s| s.push(c())).is_some()
    }

    #[cfg(feature = "std")]
    fn made(v: &F) -> super::key::Check {
        super::key::Check::Made(core::array::from_fn(|i| v.words().get(i).copied().unwrap_or(0)))
    }

    /// Take `n` units for the next piece of work, if there are as many.
    #[inline(always)]
    fn take(&mut self, n: u64) -> bool {
        self.spent = self.left < n;
        if !self.spent {
            self.left -= n;
        }
        !self.spent
    }

    fn phase(&mut self, p: u64) {
        self.c[c::PHASE] = p;
        self.c[c::AT..c::CHAIN].fill(0);
    }

    #[inline(always)]
    fn at(&self, i: usize) -> usize {
        self.c[c::AT + i] as usize
    }

    #[inline(always)]
    fn set(&mut self, i: usize, v: usize) {
        self.c[c::AT + i] = v as u64;
    }

    /// Word `i` of the proof.
    #[inline(always)]
    fn word(&self, i: usize) -> u64 {
        self.c[self.proof + i]
    }

    /// Words of the proof or drawn, as a field value.
    #[inline(always)]
    fn value(&self, at: usize) -> F {
        F::of(|i| to_tower(look(self.c, at + i)))
    }

    #[inline(always)]
    fn load(&self, at: usize) -> F {
        F::of(|i| look(self.c, at + i))
    }

    #[inline(always)]
    fn store(&mut self, at: usize, v: &F) {
        self.c[at..at + F::LIMBS].copy_from_slice(v.words());
    }

    #[inline(always)]
    fn drawn(&self, i: usize) -> F {
        self.value(self.draws + i)
    }

    // --- The transcript (`dsig_binfield::BinTranscript::new_evm`) ---

    /// One more block of the transcript, if the words it absorbs are written and it fits.
    fn turn(&mut self) -> Step<bool> {
        let key = self.key;
        let turns = &key[key[k::TURNS] as usize..][..key[k::TURNS + 1] as usize];
        // A program that reads past the transcript is no key's.
        let Some(&turn) = turns.get(self.at(TURN)) else { return Err(Refused::Key) };
        let (absorb, draw, times) = (turn as u16 as usize, (turn >> 16) as u16 as usize, (turn >> 32) as usize);
        // A turn that draws nothing closes one block, for the frame after it.
        let blocks = draw.div_ceil(8).max(1);
        let n = self.at(BLOCK);
        let pending = if n == 0 { absorb } else { 0 };
        let taken = self.at(TAKEN);
        let header = (key[k::HEADER] as usize).saturating_sub(taken).min(pending);
        if taken + pending > self.there || !self.take(price::BLOCK + price::BLOCK_WORD * pending as u64 + price::HEADER_WORD * header as u64) {
            self.spent = true;
            return Ok(false);
        }
        let from = self.proof + taken;
        let words = self.c.get(from..from + pending).ok_or(Refused::Length)?;
        if header != 0 {
            let (st, root) = (key[k::STATEMENT] as usize, key[k::ROOT] as usize);
            let is = &key[key[k::HEADER_AT] as usize + taken..][..header];
            for (i, (w, is)) in words.iter().zip(is).enumerate() {
                let i = taken + i;
                let free = i >= st && varies(i - st, key[k::STATEMENT_LEN] as usize) || (root..root + 4).contains(&i);
                if w != is && !free {
                    return Err(Refused::Header);
                }
            }
        }
        let mut head = [4, u8::from(draw == 0), self.c[c::CONSUMED] as u8, b'D', b'R', b'G', b'F', b'1'];
        let (chain, words) = (bytes(&self.c[c::CHAIN..c::CHAIN + 8]), bytes(words));
        let lo = self.h.keccak256_slices(&[&head, chain, words]);
        head[0] = 5;
        let hi = self.h.keccak256_slices(&[&head, chain, words]);
        let took = (draw - 8 * n.min(draw / 8)).min(8);
        let to = self.draws + self.at(DRAWN);
        if self.at(DRAWN) + took > key[k::DRAWS] as usize {
            return Err(Refused::Key);
        }
        let out: [u64; 8] = core::array::from_fn(|i| word_of(if i < 4 { &lo } else { &hi }, i % 4));
        self.c[c::CHAIN..c::CHAIN + 8].copy_from_slice(&out);
        self.c[to..to + took].copy_from_slice(&out[..took]);
        self.c[c::CONSUMED] = took as u64;
        self.set(TAKEN, taken + pending);
        self.set(DRAWN, self.at(DRAWN) + took);
        self.set(BLOCK, n + 1);
        if n + 1 == blocks {
            self.set(BLOCK, 0);
            let done = self.at(TIMES) + 1;
            self.set(TIMES, if done == times { 0 } else { done });
            if done == times {
                self.set(TURN, self.at(TURN) + 1);
            }
        }
        Ok(true)
    }

    // --- The program ---

    /// Whether the transcript has taken `taken` words and drawn `drawn`, once it has gone on as far as it may.
    #[inline(always)]
    fn reach(&mut self, taken: usize, drawn: usize) -> Step<bool> {
        while taken > self.at(TAKEN) || drawn > self.at(DRAWN) {
            if taken > self.key[k::ABSORBED] as usize {
                return Err(Refused::Key);
            }
            if !self.turn()? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The value in a register or among the constants.
    #[inline(always)]
    fn operand(&self, r: u16) -> F {
        let (w, at): (&[u64], usize) = if r < CONST { (self.c, self.regs + F::LIMBS * r as usize) } else { (self.key, self.consts + F::LIMBS * (r - CONST) as usize) };
        F::of(|i| look(w, at + i))
    }

    /// The sum of the operands `list`.
    #[inline(always)]
    fn total(&self, list: &[u16]) -> F {
        let mut s = F::ZERO;
        for r in list {
            s ^= self.operand(*r);
        }
        s
    }

    /// Leave `v` in the register `dst`, or check that it is zero.
    #[inline(always)]
    fn put(&mut self, dst: u16, v: &F) -> Step {
        #[cfg(feature = "std")]
        if dst == NONE && self.note(|| super::key::Check::Zero(core::array::from_fn(|i| v.words().get(i).copied().unwrap_or(0)))) {
            return Ok(());
        }
        if dst == NONE {
            return if v.is_zero() { Ok(()) } else { Err(Refused::Program) };
        }
        if dst as usize >= self.nregs {
            return Err(Refused::Key);
        }
        self.store(self.regs + F::LIMBS * dst as usize, v);
        Ok(())
    }

    /// The program, from where it stopped. An operation waits for the transcript to take the words it reads and to draw those it
    /// reads.
    fn program(&mut self) -> Step {
        let key = self.key;
        let ops = units(&key[key[k::OPS] as usize..], key[k::OPS + 1] as usize);
        let (all, l) = (key[k::ABSORBED] as usize, F::LIMBS);
        let mut pc = self.at(PC);
        loop {
            let o = ops.get(pc..).ok_or(Refused::Key)?;
            let head = look(o, 0);
            let n = (head >> 8) as usize;
            let (taken, drawn) = match head as u8 {
                op::END => (all, 0),
                op::ABSORBED => (look(o, 2) as usize + l * n, 0),
                op::DRAWN => (0, look(o, 2) as usize + l * n),
                op::SELECT => (look(o, 2) as usize + 1, 0),
                op::WORD => (look(o, 1) as usize + 1, 0),
                op::SAME => (look(o, 1).max(look(o, 2)) as usize + 1, 0),
                op::RING => (look(o, 3) as usize + 64 * l, 0),
                op::GRIND => (0, look(o, 1) as usize + 1),
                _ => (0, 0),
            };
            if !self.reach(taken, drawn)? {
                break;
            }
            if head as u8 == op::END && self.at(TURN) != key[k::TURNS + 1] as usize {
                if !self.turn()? {
                    break;
                }
                continue;
            }
            let len = match head as u8 {
                op::END => {
                    self.phase(FACTORS);
                    return Ok(());
                }
                op::ABSORBED => {
                    if !self.read(self.proof + look(o, 2) as usize, look(o, 1), n)? {
                        break;
                    }
                    3
                }
                op::DRAWN => {
                    if !self.read(self.draws + look(o, 2) as usize, look(o, 1), n)? {
                        break;
                    }
                    3
                }
                op::MUL => {
                    if !self.take(F::MUL) {
                        break;
                    }
                    let v = self.operand(look(o, 2)) * self.operand(look(o, 3));
                    self.put(look(o, 1), &v)?;
                    4
                }
                op::MUL_ADD => {
                    if !self.take(F::MUL) {
                        break;
                    }
                    let v = self.operand(look(o, 2)) ^ self.operand(look(o, 3)) * self.operand(look(o, 4));
                    self.put(look(o, 1), &v)?;
                    5
                }
                op::ADD => {
                    if !self.take(F::ADD) {
                        break;
                    }
                    let v = self.operand(look(o, 2)) ^ self.operand(look(o, 3));
                    self.put(look(o, 1), &v)?;
                    4
                }
                op::SUM => match self.sum(o, n)? {
                    0 => break,
                    len => len,
                },
                op::SELECT => {
                    if !self.take(price::OP + F::TERM * n as u64) {
                        break;
                    }
                    let w = self.word(o[2] as usize);
                    let mut s = F::ZERO;
                    for t in o[3..3 + 2 * n].chunks_exact(2) {
                        if w >> (t[0] & 63) & 1 == 1 {
                            s ^= self.total(&t[1..]);
                        }
                    }
                    self.put(o[1], &s)?;
                    3 + 2 * n
                }
                op::WORD => {
                    if !self.take(price::OP) {
                        break;
                    }
                    let is = o[2..6].iter().rev().fold(0, |w, u| w << 16 | *u as u64);
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Word(o[1] as usize, is)) {
                        pc += 6;
                        continue;
                    }
                    if self.word(o[1] as usize) != is {
                        return Err(Refused::Program);
                    }
                    6
                }
                op::SAME => {
                    if !self.take(price::OP) {
                        break;
                    }
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Same(o[1] as usize, o[2] as usize)) {
                        pc += 3;
                        continue;
                    }
                    if self.word(o[1] as usize) != self.word(o[2] as usize) {
                        return Err(Refused::Program);
                    }
                    3
                }
                op::RING => {
                    if !self.take(F::MUL * 64 * l as u64 + 4_000 * l as u64) {
                        break;
                    }
                    let v = self.ring(o[2], o[3] as usize);
                    #[cfg(feature = "std")]
                    self.note(|| Self::made(&v));
                    self.put(o[1], &v)?;
                    4
                }
                op::FROB => {
                    if !self.frobenius(o, n)? {
                        break;
                    }
                    3 + 2 * n
                }
                op::TABLE..=op::COPY => {
                    let done = match head as u8 {
                        op::TABLE => self.table(o, n)?,
                        op::PLACES => self.places_of(o)?,
                        op::ROUNDS => self.rounds(o, n)?,
                        op::QUADS => self.quads(o)?,
                        op::CONSTANTS => self.constants(o)?,
                        op::ROWS => self.rows(o)?,
                        _ => self.copy(o)?,
                    };
                    if !done {
                        break;
                    }
                    match head as u8 {
                        op::TABLE => 4,
                        op::CONSTANTS => 5,
                        op::PLACES | op::ROWS | op::QUADS => 6,
                        op::ROUNDS => 7,
                        _ => 3 + look(o, 2) as usize,
                    }
                }
                op::GRIND => {
                    if !self.take(price::OP) {
                        break;
                    }
                    #[cfg(feature = "std")]
                    if self.note(|| super::key::Check::Grind(o[1] as usize, o[2] as u32)) {
                        pc += 3;
                        continue;
                    }
                    if o[2] > 64 || o[2] != 0 && self.c[self.draws + o[1] as usize] << (64 - o[2] as u32) != 0 {
                        return Err(Refused::Grinding);
                    }
                    3
                }
                _ => return Err(Refused::Key),
            };
            pc += len;
        }
        self.set(PC, pc);
        Ok(())
    }

    /// `n` values from word `at` on, into registers from `dst` on, if that fits.
    #[inline(always)]
    fn read(&mut self, at: usize, dst: u16, n: usize) -> Step<bool> {
        if !self.take(price::READ + F::LOAD * n as u64) {
            return Ok(false);
        }
        let to = self.row(dst, n)?;
        for i in 0..n {
            let v = self.value(at + F::LIMBS * i);
            self.store(to + F::LIMBS * i, &v);
        }
        Ok(true)
    }

    // --- The loops. Each says whether it is done; `AT + PIECE` is where it is, by its own use, and zero before and after. ---

    /// Where the registers `r..r + n` are, which the check has.
    #[inline(always)]
    fn row(&self, r: u16, n: usize) -> Step<usize> {
        if r as usize + n > self.nregs { Err(Refused::Key) } else { Ok(self.regs + F::LIMBS * r as usize) }
    }

    /// [`op::TABLE`]. `PIECE`: the next of the values to be made from the one its highest bit clears.
    #[inline(never)]
    fn table(&mut self, o: &[u16], n: usize) -> Step<bool> {
        let (l, len) = (F::LIMBS, look(o, 2) as usize);
        let (t, x) = (self.row(look(o, 1), len)?, self.row(look(o, 3), n)?);
        if n == 0 || n > 16 || len == 0 || len > 1 << n {
            return Err(Refused::Key);
        }
        let mut i = self.at(PIECE);
        if i == 0 {
            if !self.take(price::OP + 2 * F::ADD) {
                return Ok(false);
            }
            let r = self.load(x);
            self.store(t, &(r ^ F::ONE));
            if len > 1 {
                self.store(t + l, &r);
            }
            i = 2;
        }
        while i < 1 << n {
            let layer = i.ilog2() as usize;
            let half = 1 << layer;
            let end = half + half.min(len);
            if !self.take(price::OP) {
                break;
            }
            let r = self.load(x + l * layer).pre_mul();
            while i < end && self.take(F::PRE) {
                let low = t + l * (i - half);
                let a = self.load(low);
                let high = F::pre_mul_apply(&r, a);
                self.store(low, &(a ^ high));
                if i < len {
                    self.store(t + l * i, &high);
                }
                i += 1;
            }
            if i < end {
                break;
            }
            i = 2 * half;
        }
        let done = i >= 1 << n;
        self.set(PIECE, if done { 0 } else { i });
        Ok(done)
    }

    /// [`op::PLACES`]. `PIECE`: values made.
    #[inline(never)]
    fn places_of(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (F::LIMBS, look(o, 2) as usize);
        let (t, x) = (self.row(look(o, 1), 3 * n)?, self.row(look(o, 3), n)?);
        let mut i = self.at(PIECE);
        while i < n && self.take(F::ADD) {
            let v = self.load(x + l * i);
            self.store(t + l * i, &v);
            i += 1;
        }
        while i >= n && i < 3 * n && self.take(price::OP) {
            let (by, end) = if i < 2 * n { (look(o, 4), 2 * n) } else { (look(o, 5), 3 * n) };
            let by = self.operand(by).pre_mul();
            while i < end && self.take(F::PRE) {
                let v = F::pre_mul_apply(&by, self.load(t + l * (i % n)));
                self.store(t + l * i, &v);
                i += 1;
            }
            if i < end {
                break;
            }
        }
        self.set(PIECE, if i == 3 * n { 0 } else { i });
        Ok(i == 3 * n)
    }

    /// [`op::ROUNDS`]: the polynomial of each round in Newton's form at the nodes `0, 1, ..` of the base field, whose first two
    /// coefficients are its value at 0 and the claim. `PIECE`: rounds done.
    #[inline(never)]
    fn rounds(&mut self, o: &[u16], d: usize) -> Step<bool> {
        let (l, n) = (F::LIMBS, look(o, 2) as usize);
        let (absorbed, drawn, w) = (look(o, 4) as usize, look(o, 5) as usize, look(o, 6) as usize);
        let t = self.row(look(o, 1), n + 1)?;
        if d == 0 || d > 16 {
            return Err(Refused::Key);
        }
        let cost = price::OP + F::LOAD * (d as u64 + 1) + (F::SCALED + F::ADD) * (d * (d + 1) / 2 - 1) as u64 + (F::MUL + 60) * d as u64;
        let mut i = self.at(PIECE);
        if i == 0 {
            let claim = self.operand(look(o, 3));
            self.store(t + l * n, &claim);
        }
        while i < n {
            if !self.reach(absorbed + (i + 1) * d * l, drawn + (i + 1) * l)? || !self.take(cost) {
                break;
            }
            let at = self.proof + absorbed + i * d * l;
            let mut c = [F::ZERO; 17];
            c[0] = self.value(at);
            c[1] = self.load(t + l * n);
            // The values at 1, 2, .. less that at 0.
            let mut y = [F::ZERO; 17];
            y[1] = c[1];
            for j in 2..=d {
                y[j] = self.value(at + (j - 1) * l) ^ c[0];
            }
            let mut k = w;
            for (j, c) in c.iter_mut().enumerate().take(d + 1).skip(2) {
                for y in &y[1..=j] {
                    *c ^= y.mul_gf64(self.scalar(k));
                    k += 1;
                }
            }
            let r = self.drawn(drawn + i * l);
            let mut v = c[d];
            for j in (0..d).rev() {
                v = c[j] ^ (r ^ F::from_gf64(GF2_64(to_tower(j as u64)))) * v;
            }
            self.store(t + l * i, &r);
            self.store(t + l * n, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// [`op::QUADS`]. `PIECE`: rounds done.
    #[inline(never)]
    fn quads(&mut self, o: &[u16]) -> Step<bool> {
        let (l, n) = (F::LIMBS, look(o, 2) as usize);
        let (absorbed, drawn) = (look(o, 4) as usize, look(o, 5) as usize);
        let t = self.row(look(o, 1), n + 1)?;
        let mut i = self.at(PIECE);
        if i == 0 {
            let claim = self.operand(look(o, 3));
            self.store(t + l * n, &claim);
        }
        while i < n {
            if !self.reach(absorbed + 2 * (i + 1) * l, drawn + (i + 1) * l)? || !self.take(price::OP + 3 * F::LOAD + 2 * F::MUL) {
                break;
            }
            let at = self.proof + absorbed + 2 * i * l;
            let (c0, c2, r) = (self.value(at), self.value(at + l), self.drawn(drawn + i * l));
            let v = c0 ^ r * (self.load(t + l * n) ^ c2 ^ r * c2);
            self.store(t + l * i, &r);
            self.store(t + l * n, &v);
            i += 1;
        }
        self.set(PIECE, if i == n { 0 } else { i });
        Ok(i == n)
    }

    /// The units of the book, and where in them entry `i` starts and ends.
    #[inline(always)]
    fn entry(&self, i: usize) -> Step<(&'a [u16], usize, usize)> {
        let b = self.book;
        let n = *b.get(1).filter(|_| b[0] == BOOK_MAGIC).ok_or(Refused::Key)? as usize;
        let at = b.get(2..3 + n).ok_or(Refused::Key)?;
        if i >= n || (at[n] as usize).div_ceil(4) > b.len() - 3 - n || at[i] > at[i + 1] || at[i + 1] > at[n] {
            return Err(Refused::Key);
        }
        Ok((units(&b[3 + n..], at[n] as usize), at[i] as usize, at[i + 1] as usize))
    }

    /// The sum of the values that `list` numbers, of those from word `t` on.
    #[inline(always)]
    fn sum_at(&self, t: usize, list: &[u16]) -> F {
        let mut s = F::ZERO;
        for p in list {
            s ^= self.load(t + F::LIMBS * *p as usize);
        }
        s
    }

    /// [`op::CONSTANTS`]. `PIECE`: units of the entry done.
    #[inline(never)]
    fn constants(&mut self, o: &[u16]) -> Step<bool> {
        let (b, start, end) = self.entry(look(o, 2) as usize)?;
        let (dst, places, bits) = (self.row(look(o, 1), 1)?, self.row(look(o, 3), 0)?, self.row(look(o, 4), 64)?);
        let mut i = start + self.at(PIECE);
        if i == start {
            self.store(dst, &F::ZERO);
        }
        while i < end {
            let e = &b[i..];
            let n = e[4] as usize;
            if !self.take(price::OP + F::MUL + F::TERM * (64 + n) as u64) {
                break;
            }
            let mut c = e[..4].iter().rev().fold(0, |w, u| w << 16 | *u as u64);
            let mut s = F::ZERO;
            let mut at = bits;
            while c != 0 {
                if c & 1 == 1 {
                    s ^= self.load(at);
                }
                (c, at) = (c >> 1, at + F::LIMBS);
            }
            let v = self.load(dst) ^ s * self.sum_at(places, &e[5..5 + n]);
            self.store(dst, &v);
            i += 5 + n;
        }
        self.set(PIECE, if i >= end { 0 } else { i - start });
        Ok(i >= end)
    }

    /// [`op::ROWS`]. `PIECE`: units of the entry done.
    #[inline(never)]
    fn rows(&mut self, o: &[u16]) -> Step<bool> {
        let (b, start, end) = self.entry(look(o, 2) as usize)?;
        let l = F::LIMBS;
        let row = |i: usize| self.row(look(o, i), 0);
        let (dst, places, words, shifts) = (self.row(look(o, 1), 1)?, row(3)?, row(4)?, row(5)?);
        let mut i = start + self.at(PIECE);
        if i == start {
            self.store(dst, &F::ZERO);
        }
        while i < end {
            let e = &b[i..];
            let (word, n, total) = (e[0] as usize, e[1] as usize, e[2] as usize);
            if !self.take(price::OP + F::MUL + F::PRODUCT * n as u64 + F::TERM * total as u64) {
                break;
            }
            let (mut acc, mut at) = ([0u64; 9], 3);
            for _ in 0..n {
                let (shift, k) = ((e[at] & 0xff) as usize, (e[at] >> 8) as usize);
                let s = self.sum_at(places, &e[at + 1..at + 1 + k]);
                product(&mut acc, &s, &self.load(shifts + l * shift));
                at += 1 + k;
            }
            let v = self.load(dst) ^ F::combine(acc) * self.load(words + l * word);
            self.store(dst, &v);
            i += at;
        }
        self.set(PIECE, if i >= end { 0 } else { i - start });
        Ok(i >= end)
    }

    /// [`op::COPY`], in one piece.
    #[inline(never)]
    fn copy(&mut self, o: &[u16]) -> Step<bool> {
        let n = look(o, 2) as usize;
        let t = self.row(look(o, 1), n)?;
        if !self.take(price::OP + F::ADD * n as u64) {
            return Ok(false);
        }
        for i in 0..n {
            let v = self.operand(look(o, 3 + i));
            self.store(t + F::LIMBS * i, &v);
        }
        Ok(true)
    }

    /// The units of the operation, or zero when it does not fit.
    #[inline(always)]
    fn sum(&mut self, o: &[u16], terms: usize) -> Step<usize> {
        let (products, scaled) = ((o[1] & 0xff) as usize, (o[1] >> 8) as usize);
        let cost = price::OP + F::TERM * terms as u64 + F::PRODUCT * products as u64 + F::SCALED * scaled as u64;
        if !self.take(cost) {
            return Ok(0);
        }
        let mut at = 3 + terms;
        let mut v = self.total(&o[3..at]);
        if products != 0 {
            let mut acc = [0u64; 9];
            for _ in 0..products {
                let (l, r) = ((o[at] & 0xff) as usize, (o[at] >> 8) as usize);
                let mid = at + 1 + l;
                let a = self.total(&o[at + 1..mid]);
                if r == 0 {
                    v ^= a.square();
                } else {
                    let b = self.total(&o[mid..mid + r]);
                    product(&mut acc, &a, &b);
                }
                at = mid + r;
            }
            v ^= F::combine(acc);
        }
        for _ in 0..scaled {
            let x = self.total(&o[at + 1..at + 2]);
            v ^= x.mul_gf64(self.scalar(o[at] as usize));
            at += 2;
        }
        self.put(o[2], &v)?;
        Ok(at)
    }

    #[inline(always)]
    fn scalar(&self, i: usize) -> GF2_64 {
        GF2_64(look(self.key, self.key[k::SCALARS] as usize + i))
    }

    /// `ring_sigma`: `sum_(k < 64 LIMBS) c_k alpha^k`, the bits of `c_k` those at `k` of the 64 values.
    #[inline(never)]
    fn ring(&self, alpha: u16, at: usize) -> F {
        let a = self.operand(alpha).pre_mul();
        let mut s = F::ZERO;
        for limb in (0..F::LIMBS).rev() {
            let mut m: [u64; 64] = core::array::from_fn(|u| self.word(at + F::LIMBS * u + limb));
            transpose(&mut m);
            for c in m.iter().rev() {
                s = F::pre_mul_apply(&a, s) ^ F::from_gf64(GF2_64(to_tower(*c)));
            }
        }
        s
    }

    /// `RingFrobCoeffs::eval_sum` of one claim of weight one: `sum_(i < 64 LIMBS) c_i prod_t (1 + r_t + z_t^(2^i))`. Whether it is
    /// done; `AT + PIECE` is how many of its pieces are.
    fn frobenius(&mut self, o: &[u16], n: usize) -> Step<bool> {
        loop {
            if !self.frobenius_piece(o, n)? {
                return Ok(false);
            }
            if self.at(PIECE) == 0 {
                return Ok(true);
            }
        }
    }

    /// One piece, if it fits.
    ///
    /// `c_i = s_(i mod 64) t_(i mod LIMBS)` (`dsig_binfield::pcs::RingFrobCoeffs`), where
    /// `s_a = sum_u alpha^u dual_X(u)^(2^a)` and `t_b = sum_v alpha^(64 v) dual_Y(v)^(2^b)`. The dual of a polynomial basis is
    /// `dual_X(u) = b_u / m'(X)` for `m(T) = (T + X) sum_u b_u T^u`, so `s_a = m(alpha) / ((alpha + X_a) m'(X_a))` with
    /// `X_a = X^(2^a)`, and `m(alpha)` is the product of all `alpha + X_a`: `s_a` is the product of the others over `m'(X_a)`. The
    /// conjugate `i = a + 64 j` of a value is `frob64^j` of its `2^a`-th power, and `frob64` costs no product.
    #[inline(never)]
    fn frobenius_piece(&mut self, o: &[u16], n: usize) -> Step<bool> {
        if n > MAX_FROB {
            return Err(Refused::Key);
        }
        let l = F::LIMBS;
        let (s, t) = (self.frob, self.frob + l * 64);
        let (zs, rs) = (t + l * l, t + l * l + l * MAX_FROB);
        let acc = rs + l * MAX_FROB;
        let key = self.key;
        let i = self.at(PIECE);
        if i == 0 {
            if !self.take(F::PRODUCT * (3 * 64 + l as u64 + 8) + (F::SCALED + 300) * 64 + 300 * n as u64 + 4_000) {
                return Ok(false);
            }
            let alpha = self.total(&o[2..3]);
            let (xs, ks) = (key[k::FROB_X] as usize, key[k::FROB_X] as usize + 64);
            let factor = |a: usize| alpha ^ F::from_gf64(GF2_64(look(key, xs + a)));
            let mut p = F::ONE;
            for a in 0..64 {
                self.store(s + l * a, &p);
                p = p * factor(a);
            }
            let mut q = F::ONE;
            for a in (0..64).rev() {
                let v = (self.load(s + l * a) * q).mul_pre_gf64(&PreMulGf64::new(GF2_64(look(key, ks + a))));
                self.store(s + l * a, &v);
                q = q * factor(a);
            }
            // alpha^(64 v) Y^d.
            let mut beta = alpha;
            for _ in 0..6 {
                beta = beta.square();
            }
            let masks = key[k::FROB_Y] as usize;
            let mut q = F::ONE;
            for b in 0..l {
                self.store(t + l * b, &F::ZERO);
            }
            for v in 0..l {
                let mut x = q;
                for d in 0..l {
                    for b in 0..l {
                        if look(key, masks + l * b + v) >> d & 1 == 1 {
                            let y = self.load(t + l * b) ^ x;
                            self.store(t + l * b, &y);
                        }
                    }
                    x = x.times_y();
                }
                q = q * beta;
            }
            self.store(acc, &F::ZERO);
            for j in 0..n {
                let (z, r) = (self.total(&o[3 + j..4 + j]), self.total(&o[3 + n + j..4 + n + j]) ^ F::ONE);
                self.store(zs + l * j, &z);
                self.store(rs + l * j, &r);
            }
            self.set(PIECE, 1);
            return Ok(true);
        }
        let a = i - 1;
        if !self.take(F::PRODUCT * (l * n + l + 1) as u64 + F::SQUARE * n as u64 + 60 * (l * n) as u64 + 1_000) {
            return Ok(false);
        }
        let mut inner = F::ZERO;
        for j in 0..l {
            let mut p = self.load(t + l * ((a + 64 * j) % l));
            for v in 0..n {
                let mut z = self.load(zs + l * v);
                for _ in 0..j {
                    z = z.frob64();
                }
                p = p * (z ^ self.load(rs + l * v));
            }
            inner ^= p;
        }
        let sum = self.load(acc) ^ self.load(s + l * a) * inner;
        self.store(acc, &sum);
        if a == 63 {
            #[cfg(feature = "std")]
            self.note(|| Self::made(&sum));
            self.set(PIECE, 0);
            self.put(o[1], &sum)?;
            return Ok(true);
        }
        for v in 0..n {
            let z = self.load(zs + l * v).square();
            self.store(zs + l * v, &z);
        }
        self.set(PIECE, i + 1);
        Ok(true)
    }

    // --- The openings ---

    #[inline(always)]
    fn places(&self, stage: usize) -> usize {
        self.query + (stage & 1) * MAX_QUERIES
    }

    #[inline(always)]
    fn folds(&self, stage: usize) -> usize {
        self.query + (3 + F::LIMBS * (stage & 1)) * MAX_QUERIES
    }

    #[inline(always)]
    fn digests(&self) -> usize {
        self.query + (3 + 2 * F::LIMBS) * MAX_QUERIES
    }

    fn stage_vars(&self, s: usize) -> usize {
        (self.key[k::STAGE_VARS + (s & 7)] & 7) as usize
    }

    /// The queries in order, each once; then by fold the factor `x_j + alpha + beta y_j` at `0` and what each bit of `j` adds.
    /// `AT`: folds done.
    fn factors(&mut self) -> Step {
        let (domain, stages, queries) = (self.key[k::DOMAIN] as usize, self.key[k::STAGES] as usize, self.key[k::QUERIES] as usize);
        if stages == 0 || stages > MAX_STAGES || queries == 0 || queries > MAX_QUERIES {
            return Err(Refused::Key);
        }
        let l = F::LIMBS;
        if self.at(0) == 0 {
            if !self.take(40 * (queries * queries) as u64 / 4 + 200 * queries as u64) {
                return Ok(());
            }
            let mask = (1u64 << (domain - self.stage_vars(0))) - 1;
            let (draws, places) = (self.draws + self.key[k::QUERY_DRAWS] as usize, self.places(0));
            let mut n = 0;
            for i in 0..queries {
                let q = self.c[draws + i] & mask;
                let mut j = n;
                while j > 0 && self.c[places + j - 1] > q {
                    j -= 1;
                }
                if j > 0 && self.c[places + j - 1] == q {
                    continue;
                }
                self.c.copy_within(places + j..places + n, places + j + 1);
                self.c[places + j] = q;
                n += 1;
            }
            self.set(3, n);
            self.set(0, 1);
        }
        let folds: usize = (0..stages).map(|s| self.stage_vars(s)).sum();
        while self.at(0) <= folds {
            let t = self.at(0) - 1;
            if domain < t + 1 || !self.take((F::SCALED + 200) * (domain - t) as u64 + 2_000) {
                return if domain < t + 1 { Err(Refused::Key) } else { Ok(()) };
            }
            let at = self.key[self.key[k::FOLDS] as usize + t] as usize;
            let (alpha, beta) = (self.drawn(at), self.drawn(at + l));
            let len = step_len(domain, t);
            let steps = &self.key[self.key[k::STEPS] as usize + step_at(domain, t)..][..2 * len - 1];
            let by = |c: u64| beta.mul_pre_gf64(&PreMulGf64::new(GF2_64(c)));
            let row = self.factors + l * FACTOR_VARS * t;
            let zero = alpha ^ by(steps[len]) ^ F::from_gf64(GF2_64(steps[0]));
            self.store(row, &zero);
            for i in 0..domain - 1 - t {
                let f = if i == 0 { beta } else { by(steps[len + i]) } ^ F::from_gf64(GF2_64(steps[1 + i]));
                self.store(row + l + l * i, &f);
            }
            self.set(0, t + 2);
        }
        let n = self.at(3);
        self.phase(LEAVES);
        self.set(2, self.key[k::ABSORBED] as usize);
        self.set(3, n);
        Ok(())
    }

    /// `AT`: stage, queries done, words of the proof read, queries, queries of the stage before and those of them met. A query's
    /// fiber: the values the stage before folded are not sent.
    fn leaves(&mut self) -> Step {
        loop {
            let (s, q) = (self.at(0), self.at(1));
            let vars = self.stage_vars(s);
            if s > 0 && q == 0 && self.at(6) == 0 {
                let (from, to, n) = (self.places(s - 1), self.places(s), self.at(3));
                if !self.take(60 * n as u64) {
                    return Ok(());
                }
                let mut m = 0;
                for i in 0..n {
                    let p = self.c[from + i] >> vars;
                    if m == 0 || self.c[to + m - 1] != p {
                        self.c[to + m] = p;
                        m += 1;
                    }
                }
                self.set(4, n);
                self.set(5, 0);
                self.set(3, m);
                self.set(6, 1);
            }
            if q == self.at(3) {
                // The tree over these leaves, from the leaves up.
                let (from, to) = (self.places(s), self.query + 2 * MAX_QUERIES);
                self.c.copy_within(from..from + q, to);
                self.set(6, 0);
                self.set(7, q);
                self.c[c::PHASE] = TREE;
                return Ok(());
            }
            let width = 1u64 << vars;
            let folds = if s == 0 { (width / 2) * (F::SCALED + 250) + (width / 2) * F::PRODUCT } else { width * F::PRODUCT };
            // The fiber's words are written, or the whole proof is.
            let most = self.at(2) + if s == 0 { 1 } else { F::LIMBS } * width as usize;
            if most > self.there && self.there != self.c[c::PROOF] as usize {
                self.spent = true;
                return Ok(());
            }
            // Each fold adds up what the bits of the place add to its factor.
            let bits = 64 - self.c[self.places(s) + q].leading_zeros() as u64;
            if !self.take(folds + width * F::LOAD + 1_500 + (400 + price::PLACE_BIT * bits) * vars as u64) {
                return Ok(());
            }
            self.leaf(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    #[inline(never)]
    fn leaf(&mut self, s: usize, q: usize, vars: usize) -> Step {
        let l = F::LIMBS;
        let (width, place) = (1usize << vars, self.c[self.places(s) + q]);
        let mut at = self.at(2);
        let mut v = [F::ZERO; 32];
        // A fiber's words as they are hashed; of base values, for the first fold: each `lo`, and `lo + hi` to be scaled.
        let mut raw = [0u64; 80];
        let head = header(0x1A, s, 0, place);
        let digest;
        if s == 0 {
            if width > 32 {
                return Err(Refused::Key);
            }
            let w = self.c.get(self.proof + at..self.proof + at + width).ok_or(Refused::Length)?;
            digest = self.h.keccak256_slices(&[&head, bytes(w)]);
            for (b, w) in raw.chunks_exact_mut(2).zip(w.chunks_exact(2)) {
                b.copy_from_slice(&[to_tower(w[0]), to_tower(w[0] ^ w[1])]);
            }
            at += width;
        } else {
            if width > 16 {
                return Err(Refused::Key);
            }
            let (known, before) = (self.places(s - 1), self.at(4));
            let mut met = self.at(5);
            for (i, (v, raw)) in v[..width].iter_mut().zip(raw.chunks_exact_mut(l)).enumerate() {
                if met < before && self.c[known + met] == place << vars | i as u64 {
                    *v = self.load(self.folds(s - 1) + l * met);
                    raw.iter_mut().zip(v.words()).for_each(|(r, x)| *r = from_tower(*x));
                    met += 1;
                } else {
                    raw.copy_from_slice(self.c.get(self.proof + at..self.proof + at + l).ok_or(Refused::Length)?);
                    *v = self.value(self.proof + at);
                    at += l;
                }
            }
            self.set(5, met);
            digest = self.h.keccak256_slices(&[&head, bytes(&raw[..l * width])]);
        }
        let to = self.digests() + 4 * q;
        for i in 0..4 {
            self.c[to + i] = word_of(&digest, i);
        }
        // The folds: `lo + (x + alpha + beta y) (lo + hi)`, at the points under this place.
        let first: usize = (0..s).map(|s| self.stage_vars(s)).sum();
        for t in 0..vars {
            let row = self.factors + l * FACTOR_VARS * (first + t);
            let half = width >> (t + 1);
            let low = vars - 1 - t;
            let mut f = [F::ZERO; 16];
            f[0] = self.load(row);
            let mut j = place;
            let mut bit = low;
            while j != 0 {
                if j & 1 == 1 {
                    f[0] ^= self.load(row + l + l * bit);
                }
                j >>= 1;
                bit += 1;
            }
            for b in 0..low {
                let x = self.load(row + l + l * b);
                for u in 0..1 << b {
                    f[u | 1 << b] = f[u] ^ x;
                }
            }
            if s == 0 && t == 0 {
                for u in 0..half {
                    let (lo, d) = (raw[2 * u], raw[2 * u + 1]);
                    v[u] = f[u].mul_pre_gf64(&PreMulGf64::new(GF2_64(d))) ^ F::from_gf64(GF2_64(lo));
                }
            } else {
                for u in 0..half {
                    let (lo, hi) = (v[2 * u], v[2 * u + 1]);
                    v[u] = lo ^ f[u] * (lo ^ hi);
                }
            }
        }
        let to = self.folds(s) + l * q;
        self.store(to, &v[0]);
        self.set(2, at);
        Ok(())
    }

    /// `AT`: stage, .., words of the proof read, .., the level and how many nodes are known in it.
    fn tree(&mut self) -> Step {
        let s = self.at(0);
        let height = self.key[k::DOMAIN] as usize - (0..=s).map(|s| self.stage_vars(s)).sum::<usize>();
        let (nodes, digests) = (self.query + 2 * MAX_QUERIES, self.digests());
        loop {
            let (level, n) = (self.at(6), self.at(7));
            if level == height {
                let root = self.proof + self.key[k::STAGE_ROOTS + s] as usize;
                if n != 1 || (0..4).any(|i| self.c[digests + i] != self.c[root + i]) {
                    return Err(Refused::Root);
                }
                if s + 1 < self.key[k::STAGES] as usize {
                    self.set(0, s + 1);
                    self.set(1, 0);
                    self.set(6, 0);
                    self.c[c::PHASE] = LEAVES;
                    return Ok(());
                }
                if self.at(2) != self.c[c::PROOF] as usize {
                    return Err(Refused::Length);
                }
                self.set(1, 0);
                self.c[c::PHASE] = FINAL;
                return Ok(());
            }
            // A sibling a node at most.
            if self.at(2) + 4 * n > self.there && self.there != self.c[c::PROOF] as usize {
                self.spent = true;
                return Ok(());
            }
            if !self.take(price::HASH * n as u64) {
                return Ok(());
            }
            let (mut i, mut m, mut at) = (0, 0, self.proof + self.at(2));
            while i < n {
                let node = self.c[nodes + i];
                let head = header(0x1B, s, level as u64 + 1, node >> 1);
                let one = digests + 4 * i;
                let d = if i + 1 < n && self.c[nodes + i + 1] == node ^ 1 {
                    i += 2;
                    self.h.keccak256_slices(&[&head, bytes(&self.c[one..one + 8])])
                } else {
                    i += 1;
                    let sibling = bytes(self.c.get(at..at + 4).ok_or(Refused::Length)?);
                    let known = bytes(&self.c[one..one + 4]);
                    at += 4;
                    self.h.keccak256_slices(&if node & 1 == 0 { [&head, known, sibling] } else { [&head, sibling, known] })
                };
                for w in 0..4 {
                    self.c[digests + 4 * m + w] = word_of(&d, w);
                }
                self.c[nodes + m] = node >> 1;
                m += 1;
            }
            self.set(2, at - self.proof);
            self.set(6, level + 1);
            self.set(7, m);
        }
    }

    /// `AT + 1`: queries done; `AT + 3`: queries of the last stage.
    fn last(&mut self) -> Step {
        let (vars, l) = (self.key[k::FINAL_VARS] as usize, F::LIMBS);
        if vars > 6 {
            return Err(Refused::Key);
        }
        let (s, from) = (self.at(0), self.proof + self.key[k::FINAL_AT] as usize);
        loop {
            let q = self.at(1);
            if q == self.at(3) {
                // What was proved, where whoever uses the check finds it whatever its key.
                let at = self.proof + self.key[k::STATEMENT] as usize;
                self.c.copy_within(at..at + STATEMENT_WORDS, c::LEN);
                self.c[c::LEN + STATEMENT_WORDS..c::LEN + STATEMENT_WORDS + super::settle::WORDS].fill(0);
                self.phase(DONE);
                self.spent = true;
                return Ok(());
            }
            let cost = (1u64 << vars) * (F::SCALED + 350) + 500 + if q == 0 { F::LOAD << vars } else { 0 };
            if !self.take(cost) {
                return Ok(());
            }
            if q == 0 {
                for i in 0..=1 << vars {
                    let v = self.value(from + l * i);
                    self.store(self.frob + l * i, &v);
                }
            }
            self.evaluate(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    /// `final_codeword_at`.
    #[inline(never)]
    fn evaluate(&self, s: usize, q: usize, vars: usize) -> Step {
        let l = F::LIMBS;
        let mut place = self.c[self.places(s) + q];
        let first: usize = (0..=s).map(|s| self.stage_vars(s)).sum();
        let mut v = [F::ZERO; 32];
        let point = |step: usize, j: u64| {
            let domain = self.key[k::DOMAIN] as usize;
            let w = &self.key[self.key[k::STEPS] as usize + step_at(domain, step)..][..step_len(domain, step)];
            let (mut x, mut j, mut i) = (w[0] ^ j & 1, j >> 1, 1);
            while j != 0 {
                x ^= w[i] & (j & 1).wrapping_neg();
                (j, i) = (j >> 1, i + 1);
            }
            x
        };
        for t in 0..vars {
            let x = PreMulGf64::new(GF2_64(point(first + t, place)));
            for i in 0..1 << (vars - 1 - t) {
                let (lo, hi) = if t == 0 { (self.load(self.frob + 2 * l * i), self.load(self.frob + 2 * l * i + l)) } else { (v[2 * i], v[2 * i + 1]) };
                v[i] = lo ^ hi.mul_pre_gf64(&x);
            }
            place >>= 1;
        }
        let x = PreMulGf64::new(GF2_64(point(first + vars, place)));
        let high = self.load(self.frob + (l << vars)).mul_pre_gf64(&x);
        if v[0] ^ high != self.load(self.folds(s) + l * q) {
            return Err(Refused::Final);
        }
        Ok(())
    }
}

/// Add the product, before its evaluations are put together.
#[inline(always)]
fn product<F: Fe>(acc: &mut [u64; 9], a: &F, b: &F) {
    let (a, b) = (a.forms(), b.forms());
    let mut i = 0;
    while i < F::FORMS {
        acc[i] ^= gf64_mul(a[i], b[i]);
        i += 1;
    }
}

/// `s[i]`. The program's virtual machine ends it at a read outside its accounts, so there the check would be made twice.
#[inline(always)]
fn look<T: Copy>(s: &[T], i: usize) -> T {
    #[cfg(not(target_os = "solana"))]
    return s[i];
    // SAFETY: a read outside `s` is of memory of this instruction, or ends it; what is read is a number.
    #[cfg(target_os = "solana")]
    unsafe {
        *s.as_ptr().add(i)
    }
}

/// Bit `u` of word `k` for bit `k` of word `u`.
fn transpose(m: &mut [u64; 64]) {
    let (mut j, mut mask) = (32, 0x0000_0000_FFFF_FFFFu64);
    while j != 0 {
        let mut i = 0;
        while i < 64 {
            let t = (m[i] >> j ^ m[i | j]) & mask;
            m[i | j] ^= t;
            m[i] ^= t << j;
            i = ((i | j) + 1) & !j;
        }
        j >>= 1;
        mask ^= mask << j;
    }
}

/// `domain, be64 tree, be64 level, be64 index, 0` (`dsig_binfield::merkle`).
#[inline(always)]
fn header(domain: u8, tree: usize, level: u64, index: u64) -> [u8; 26] {
    let mut h = [0; 26];
    h[0] = domain;
    h[8] = tree as u8;
    h[16] = level as u8;
    h[17..25].copy_from_slice(&index.to_be_bytes());
    h
}

#[inline(always)]
fn word_of(d: &Digest, i: usize) -> u64 {
    u64::from_le_bytes(d[8 * i..8 * i + 8].try_into().expect("8 bytes"))
}

/// Words as the bytes they are on a little-endian machine, which every machine here is.
#[inline(always)]
pub fn bytes(w: &[u64]) -> &[u8] {
    // SAFETY: any 8 bytes are bytes.
    unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), 8 * w.len()) }
}

#[inline(always)]
pub(super) fn units(w: &[u64], n: usize) -> &[u16] {
    let w = &w[..n.div_ceil(4)];
    // SAFETY: as in `bytes`, and `n` units are in these words.
    unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), n) }
}

#[cfg(all(test, feature = "std"))]
#[path = "machine_tests.rs"]
mod tests;
