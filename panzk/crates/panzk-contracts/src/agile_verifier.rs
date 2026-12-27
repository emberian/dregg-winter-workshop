// SPDX-License-Identifier: AGPL-3.0-or-later
//! The machine that runs a cell's verifier: Lean `PanZk.ZkLean.AgileVerifierMachine`, on cells of 256 bits.
//!
//! A verifier is a program ([`Code`]) over words. It reads its key, the two roots, the step's context, what comes in and goes out, the
//! challenges and the prover's messages, hashes, computes, loops a fixed number of times and asserts. [`accepts`] runs it on a proof that
//! is not interactive. The Lean theorem `accepts_took` says what an accepted proof is, and `genealogy_chain_sound` what a cell keeps when
//! each of its steps is one.
//!
//! **What this machine says of the Lean one.** Lean computes with the natural numbers. Here a word of a tape is a [`Cell`] of 256 bits,
//! and a run computes with a [`Num`] of 1,024. A sum, a product or a literal that has no room in one ends the run as
//! [`Verdict::Overflow`], as does a run of more than [`MAX_STEPS`] steps. For an [`Interp`] whose functions are those of the Lean
//! `Interp`:
//!
//! * [`Verdict::Accept`] here implies `accepts = true` there;
//! * [`Verdict::Reject`] here implies `accepts = false` there: the two agree on every run that does not overflow.
//!
//! An overflow is neither, and what is proved in Lean of a verifier does not say that it has none: a program that asserts of a product
//! past the machine that it is itself is true there and is never taken here. [`Impl::has_room`] says it: it bounds the bits of every
//! number and the steps of every run from the program alone, so a verifier that passes agrees with Lean on every run there is. The
//! vectors of `artifacts/agile_kat.txt`, which `panzk/lean/AgileKatEmit.lean` writes from the Lean functions, are the test of the rest.
//!
//! The syntax mirrors the Lean constructors one for one, and [`AgileNames`] reads it from kernel terms and writes it back.

use std::collections::BTreeMap;

use crate::floor_checker::CodeTerm;
use crate::vk_refine::{VkError, zlnames};

/// The most steps a run takes: a node of a term, a formula or a program is one, and a signature [`SIGNATURE_STEPS`].
pub const MAX_STEPS: u64 = 1 << 24;
/// What a signature check counts for, by its time beside a hash's.
pub const SIGNATURE_STEPS: u64 = 512;
/// The largest number that is read from a unary numeral (`Nat.succ (… Nat.zero)`): a register, a label, a port's kind, the rounds.
pub const MAX_NUMERAL: u64 = 1023;
/// The deepest nesting of terms, formulas and programs that is read. Lists and bit strings may have any length.
pub const MAX_DEPTH: usize = 1024;

/* ------------------------------------------ cells ------------------------------------------ */

/// A word of the machine: 256 bits, the least significant limb first.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Default)]
pub struct Cell(pub [u64; 4]);

/// Something did not fit the machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Overflow;

impl Cell {
    pub const ZERO: Cell = Cell([0; 4]);
    pub const ONE: Cell = Cell([1, 0, 0, 0]);

    pub fn from_be_bytes(b: &[u8; 32]) -> Self {
        Cell(std::array::from_fn(|i| u64::from_be_bytes(b[24 - 8 * i..32 - 8 * i].try_into().expect("eight bytes"))))
    }

    pub fn to_be_bytes(&self) -> [u8; 32] {
        std::array::from_fn(|i| self.0[3 - i / 8].to_be_bytes()[i % 8])
    }

    /// The number, if it is below `2^64`.
    pub fn as_u64(&self) -> Option<u64> {
        (self.0[1..] == [0; 3]).then_some(self.0[0])
    }
}

impl From<u64> for Cell {
    fn from(n: u64) -> Self {
        Cell([n, 0, 0, 0])
    }
}

impl std::fmt::Debug for Cell {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let [a, b, c, d] = self.0;
        write!(f, "0x{d:016x}{c:016x}{b:016x}{a:016x}")
    }
}

/// The limbs of a [`Num`].
const LIMBS: usize = 16;

/// A number of a run: 1,024 bits, the least significant limb first.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Num([u64; LIMBS]);

impl Num {
    pub const ZERO: Num = Num([0; LIMBS]);
    pub const BITS: usize = 64 * LIMBS;

    /// Its low 256 bits.
    pub fn low(&self) -> Cell {
        Cell(std::array::from_fn(|i| self.0[i]))
    }

    /// The number as a word, if it is one.
    pub fn cell(&self) -> Result<Cell, Overflow> {
        if self.0[4..].iter().all(|l| *l == 0) { Ok(self.low()) } else { Err(Overflow) }
    }

    /// The number, if it is below `2^64`.
    pub fn as_u64(&self) -> Option<u64> {
        self.0[1..].iter().all(|l| *l == 0).then_some(self.0[0])
    }

    /// How many limbs it takes.
    fn len(&self) -> usize {
        self.0.iter().rposition(|l| *l != 0).map_or(0, |i| i + 1)
    }

    pub fn checked_add(&self, b: &Num) -> Result<Num, Overflow> {
        let mut carry = 0;
        let sum = std::array::from_fn(|i| {
            let t = self.0[i] as u128 + b.0[i] as u128 + carry;
            carry = t >> 64;
            t as u64
        });
        if carry == 0 { Ok(Num(sum)) } else { Err(Overflow) }
    }

    pub fn checked_mul(&self, b: &Num) -> Result<Num, Overflow> {
        let (n, m) = (self.len(), b.len());
        let mut wide = [0u64; 2 * LIMBS];
        for i in 0..n {
            let mut carry = 0;
            for j in 0..m {
                let t = self.0[i] as u128 * b.0[j] as u128 + wide[i + j] as u128 + carry;
                wide[i + j] = t as u64;
                carry = t >> 64;
            }
            wide[i + m] = carry as u64;
        }
        if wide[LIMBS..] == [0; LIMBS] { Ok(Num(std::array::from_fn(|i| wide[i]))) } else { Err(Overflow) }
    }
}

impl From<Cell> for Num {
    fn from(c: Cell) -> Self {
        Num(std::array::from_fn(|i| c.0.get(i).copied().unwrap_or(0)))
    }
}

impl From<u64> for Num {
    fn from(n: u64) -> Self {
        Cell::from(n).into()
    }
}

/* ------------------------------------------ syntax ------------------------------------------ */

/// A number as its bits, the least first (Lean `VaultFloor.Bits`; `true` is `b1`). Two strings of one value are different terms.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Bits(pub Vec<bool>);

impl Bits {
    /// The shortest string of `c`.
    pub fn of(c: &Cell) -> Self {
        let bit = |i: usize| c.0[i / 64] >> (i % 64) & 1 == 1;
        Bits((0..(0..256).rev().find(|i| bit(*i)).map_or(0, |i| i + 1)).map(bit).collect())
    }

    /// The number (Lean `bitsVal`).
    pub fn number(&self) -> Result<Num, Overflow> {
        let mut c = Num::ZERO;
        for (i, _) in self.0.iter().enumerate().filter(|(_, b)| **b) {
            *c.0.get_mut(i / 64).ok_or(Overflow)? |= 1 << (i % 64);
        }
        Ok(c)
    }

    /// The number as a word.
    pub fn value(&self) -> Result<Cell, Overflow> {
        self.number()?.cell()
    }
}

/// A word a program computes (Lean `Tm`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tm {
    Lit(Bits),
    /// The `r`th most recent [`Code::Set`].
    Reg(u64),
    /// Of the tape the first names, the word the second names.
    Rd(Box<Tm>, Box<Tm>),
    Hash(Box<Tm>, Box<Tm>),
    /// The sum of the numbers.
    Add(Box<Tm>, Box<Tm>),
    /// The product of the numbers.
    Mul(Box<Tm>, Box<Tm>),
    /// An operation of the 64-bit unit.
    Op(Bits, Box<Tm>, Box<Tm>),
    /// Whether the last two sign the second under the first.
    Sig(Box<Tm>, Box<Tm>, Box<Tm>, Box<Tm>),
    /// An external verifier's answer to everything on the tapes.
    Ext(u64),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Fm {
    Tt,
    Eq(Tm, Tm),
    And(Box<Fm>, Box<Fm>),
    Or(Box<Fm>, Box<Fm>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Code {
    Set(Tm),
    Assert(Fm),
    Seq(Box<Code>, Box<Code>),
    Loop(Bits, Box<Code>),
}

pub type Tms = Vec<Tm>;
/// The ports of a cell: each a kind and a cap.
pub type Ports = Vec<(u64, Bits)>;
/// External verifiers, each with the program it is taken to stand for.
pub type Lbls = Vec<(u64, Code)>;

/// What a cell is, whatever verifies it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Identity {
    pub ports: Ports,
    pub exit: u64,
    /// The external verifiers it permits, each as the program it may stand for.
    pub permitted: Lbls,
}

/// What verifies it now.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Impl {
    pub code: Code,
    pub vk: Tms,
    pub rounds: u64,
    pub bound: Bits,
    pub com: Tm,
    pub view: Tms,
    pub inv: Fm,
    pub labels: Lbls,
}

/// The verifier of a change of layout.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mig {
    pub code: Code,
    pub vk: Tms,
    pub rounds: u64,
    pub bound: Bits,
}

/// Programs that take the states and the proofs of one verifier of one message to another's. Each reads what Lean `seen` lays out: tape 0
/// the state before a step, 1 the two roots and the context as the first verifier has them, 2 what comes in, 3 what goes out, 4 the
/// signatures given of the second verifier's step (that of the key at port `i` at the words `2i` and `2i + 1`), and 5 the message that the
/// first verifier took. `to` reads a state on every tape.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Way {
    /// A state, in the second layout.
    pub to: Tms,
    /// The state after a step, in the second layout. It is computed before anything is signed.
    pub nxt: Tms,
    /// The message by which the second verifier takes the step.
    pub wit: Tms,
}

/// The programs of Lean `ParetoEquiv`, from a verifier to another and back.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Translation {
    pub there: Way,
    pub back: Way,
}

/* ------------------------------------------ the symbols ------------------------------------------ */

/// What a term reads: words by the number of a tape and a place on it, zero past the end of either.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Tapes {
    Each(Vec<Vec<Cell>>),
    /// Every tape is this one (Lean `own`): a state, as its commitment, its view and its invariant read it.
    Own(Vec<Cell>),
}

impl Tapes {
    pub fn word(&self, t: &Num, i: &Num) -> Cell {
        let at = |c: &Num| c.as_u64().and_then(|n| usize::try_from(n).ok());
        let tape = match self {
            Tapes::Each(l) => at(t).and_then(|t| l.get(t)),
            Tapes::Own(s) => Some(s),
        };
        tape.zip(at(i)).and_then(|(l, i)| l.get(i)).copied().unwrap_or_default()
    }
}

/// A reading of the symbols (Lean `Interp`).
pub trait Interp {
    fn h(&self, a: &Num, b: &Num) -> Cell;
    /// Operation `o` of the 64-bit unit.
    fn alu(&self, o: u64, a: &Num, b: &Num) -> Cell {
        alu64(o, &a.low(), &b.low())
    }
    /// One when `(r, s)` signs `m` under `k`.
    fn sig(&self, k: &Num, m: &Num, r: &Num, s: &Num) -> Cell;
    /// External verifier `k`'s answer.
    fn ext(&self, k: u64, tapes: &Tapes) -> Cell;
}

fn clmul(a: u64, b: u64) -> u128 {
    (0..64).filter(|i| b >> i & 1 == 1).fold(0, |acc, i| acc ^ (a as u128) << i)
}

/// Operation `o` on the low words of two cells (Lean `alu64`). An operation with no meaning gives zero.
pub fn alu64(o: u64, a: &Cell, b: &Cell) -> Cell {
    let (a, b) = (a.0[0], b.0[0]);
    let turn = (b % 64) as u32;
    Cell::from(match o {
        0 => a.wrapping_add(b),
        1 => a.wrapping_sub(b),
        2 => a.wrapping_mul(b),
        3 => (a as u128 * b as u128 >> 64) as u64,
        4 => (a < b) as u64,
        5 => a ^ b,
        6 => a & b,
        7 => a | b,
        8 => a << turn,
        9 => a >> turn,
        10 => clmul(a, b) as u64,
        11 => (clmul(a, b) >> 64) as u64,
        12 => a.rotate_left(turn),
        _ => 0,
    })
}

/// The reading a ledger runs. A block is hashed with BLAKE3 under a tag, and one with a number that is no word under another. A key is an Ed25519 public key, a message the 32 bytes of its
/// cell, and a signature its two halves, all big-endian. No external verifier answers.
#[derive(Clone, Copy, Debug, Default)]
pub struct Production;

const BLOCK_TAG: &[u8; 8] = b"SSQAGILE";
const WIDE_TAG: &[u8; 8] = b"SSQAGWDE";

impl Interp for Production {
    fn h(&self, a: &Num, b: &Num) -> Cell {
        let mut h = blake3::Hasher::new();
        if let (Ok(a), Ok(b)) = (a.cell(), b.cell()) {
            h.update(BLOCK_TAG).update(&a.to_be_bytes()).update(&b.to_be_bytes());
        } else {
            h.update(WIDE_TAG);
            for l in a.0.iter().rev().chain(b.0.iter().rev()) {
                h.update(&l.to_be_bytes());
            }
        }
        Cell::from_be_bytes(h.finalize().as_bytes())
    }

    fn sig(&self, k: &Num, m: &Num, r: &Num, s: &Num) -> Cell {
        let [Ok(k), Ok(m), Ok(r), Ok(s)] = [k, m, r, s].map(Num::cell) else { return Cell::ZERO };
        let mut rs = [0; 64];
        rs[..32].copy_from_slice(&r.to_be_bytes());
        rs[32..].copy_from_slice(&s.to_be_bytes());
        Cell::from(crate::solana_squared::operator::signed_by(&k.to_be_bytes(), &m.to_be_bytes(), &rs) as u64)
    }

    fn ext(&self, _: u64, _: &Tapes) -> Cell {
        Cell::ZERO
    }
}

/* ------------------------------------------ the machine ------------------------------------------ */

/// A run: the tapes it reads, its registers and the steps it has left.
pub struct Machine<'a, I> {
    interp: &'a I,
    tapes: &'a Tapes,
    /// The most recent last. Only those that a program can name are kept: [`KEPT`] and at most as many before them.
    regs: Vec<Num>,
    left: u64,
}

/// The registers that a term can name.
const KEPT: usize = MAX_NUMERAL as usize + 1;

/// The `r`th most recent of `regs`, or `none` past the first.
fn recent<T: Copy>(regs: &[T], r: u64, none: T) -> Result<T, Overflow> {
    let r = usize::try_from(r).ok().filter(|r| *r < KEPT).ok_or(Overflow)?;
    Ok(regs.len().checked_sub(r + 1).map_or(none, |i| regs[i]))
}

fn push<T>(regs: &mut Vec<T>, x: T) {
    if regs.len() == 2 * KEPT {
        regs.drain(..KEPT);
    }
    regs.push(x);
}

impl<'a, I: Interp> Machine<'a, I> {
    pub fn new(interp: &'a I, tapes: &'a Tapes) -> Self {
        Machine { interp, tapes, regs: Vec::new(), left: MAX_STEPS }
    }

    /// The `r`th most recent register, zero past the first. No program that a statement has names one past [`MAX_NUMERAL`].
    pub fn reg(&self, r: u64) -> Result<Num, Overflow> {
        recent(&self.regs, r, Num::ZERO)
    }

    fn spend(&mut self, steps: u64) -> Result<(), Overflow> {
        self.left = self.left.checked_sub(steps).ok_or(Overflow)?;
        Ok(())
    }

    /// Lean `Tm.eval`.
    pub fn eval(&mut self, t: &Tm) -> Result<Num, Overflow> {
        self.spend(1)?;
        Ok(match t {
            Tm::Lit(b) => b.number()?,
            Tm::Reg(r) => self.reg(*r)?,
            Tm::Rd(t, i) => {
                let (t, i) = (self.eval(t)?, self.eval(i)?);
                self.tapes.word(&t, &i).into()
            }
            Tm::Hash(a, b) => {
                let (a, b) = (self.eval(a)?, self.eval(b)?);
                self.interp.h(&a, &b).into()
            }
            Tm::Add(a, b) => self.eval(a)?.checked_add(&self.eval(b)?)?,
            Tm::Mul(a, b) => self.eval(a)?.checked_mul(&self.eval(b)?)?,
            Tm::Op(o, a, b) => {
                let o = o.value()?.as_u64().ok_or(Overflow)?;
                let (a, b) = (self.eval(a)?, self.eval(b)?);
                self.interp.alu(o, &a, &b).into()
            }
            Tm::Sig(k, m, r, s) => {
                self.spend(SIGNATURE_STEPS)?;
                let (k, m, r, s) = (self.eval(k)?, self.eval(m)?, self.eval(r)?, self.eval(s)?);
                self.interp.sig(&k, &m, &r, &s).into()
            }
            Tm::Ext(k) => self.interp.ext(*k, self.tapes).into(),
        })
    }

    /// Lean `Fm.check`.
    pub fn check(&mut self, f: &Fm) -> Result<bool, Overflow> {
        self.spend(1)?;
        Ok(match f {
            Fm::Tt => true,
            Fm::Eq(a, b) => self.eval(a)? == self.eval(b)?,
            Fm::And(f, g) => self.check(f)? && self.check(g)?,
            Fm::Or(f, g) => self.check(f)? || self.check(g)?,
        })
    }

    /// Whether every assertion passed (Lean `Code.go`). The registers after are the machine's, whether they did or not.
    pub fn go(&mut self, c: &Code) -> Result<bool, Overflow> {
        self.spend(1)?;
        Ok(match c {
            Code::Set(e) => {
                let e = self.eval(e)?;
                push(&mut self.regs, e);
                true
            }
            Code::Assert(f) => self.check(f)?,
            Code::Seq(c, d) => {
                let passed = self.go(c)?;
                self.go(d)? && passed
            }
            Code::Loop(n, c) => {
                let mut passed = true;
                for _ in 0..n.value()?.as_u64().ok_or(Overflow)? {
                    passed &= self.go(c)?;
                }
                passed
            }
        })
    }
}

/* ------------------------------------------ the room of a program ------------------------------------------ */

/// A run on every tape at once: of each number, the most bits that it can have. It spends what the longest run does.
struct Bounds {
    regs: Vec<usize>,
    left: u64,
}

impl Bounds {
    fn new() -> Self {
        Bounds { regs: Vec::new(), left: MAX_STEPS }
    }

    fn spend(&mut self, steps: u64) -> Result<(), Overflow> {
        self.left = self.left.checked_sub(steps).ok_or(Overflow)?;
        Ok(())
    }

    fn tm(&mut self, t: &Tm) -> Result<usize, Overflow> {
        self.spend(1)?;
        let bits = match t {
            Tm::Lit(b) => b.0.iter().rposition(|b| *b).map_or(0, |i| i + 1),
            Tm::Reg(r) => recent(&self.regs, *r, 0)?,
            Tm::Rd(a, b) | Tm::Hash(a, b) => {
                (self.tm(a)?, self.tm(b)?);
                256
            }
            Tm::Add(a, b) => match (self.tm(a)?, self.tm(b)?) {
                (0, n) | (n, 0) => n,
                (a, b) => a.max(b) + 1,
            },
            Tm::Mul(a, b) => match (self.tm(a)?, self.tm(b)?) {
                (0, _) | (_, 0) => 0,
                (a, b) => a + b,
            },
            Tm::Op(o, a, b) => {
                o.number()?.as_u64().ok_or(Overflow)?;
                (self.tm(a)?, self.tm(b)?);
                64
            }
            Tm::Sig(k, m, r, s) => {
                self.spend(SIGNATURE_STEPS)?;
                (self.tm(k)?, self.tm(m)?, self.tm(r)?, self.tm(s)?);
                256
            }
            Tm::Ext(_) => 256,
        };
        if bits <= Num::BITS { Ok(bits) } else { Err(Overflow) }
    }

    fn fm(&mut self, f: &Fm) -> Result<(), Overflow> {
        self.spend(1)?;
        match f {
            Fm::Tt => Ok(()),
            Fm::Eq(a, b) => self.tm(a).and(self.tm(b)).map(|_| ()),
            Fm::And(f, g) | Fm::Or(f, g) => self.fm(f).and_then(|()| self.fm(g)),
        }
    }

    fn code(&mut self, c: &Code) -> Result<(), Overflow> {
        self.spend(1)?;
        match c {
            Code::Set(t) => {
                let bits = self.tm(t)?;
                push(&mut self.regs, bits);
                Ok(())
            }
            Code::Assert(f) => self.fm(f),
            Code::Seq(c, d) => self.code(c).and_then(|()| self.code(d)),
            Code::Loop(n, c) => (0..n.number()?.as_u64().ok_or(Overflow)?).try_for_each(|_| self.code(c)),
        }
    }
}

/// Whether each of `l`, one after another on any tapes, is a word (what [`look`] and a translator write).
pub fn are_words(l: &[Tm]) -> bool {
    let mut b = Bounds::new();
    l.iter().all(|t| b.tm(t).is_ok_and(|n| n <= 256))
}

/// Whether no run of `code` overflows, whatever words are on the tapes.
pub fn has_room(code: &Code) -> bool {
    Bounds::new().code(code).is_ok()
}

/// What a verifier says of a proof.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Accept,
    Reject,
    /// The run did not fit the machine: nothing is said, and nothing is taken.
    Overflow,
}

/// The public words of a step.
#[derive(Clone, Copy, Debug)]
pub struct Statement<'a> {
    /// The root held and the new one.
    pub roots: [Cell; 2],
    /// What the chain gives this step and no other: the count of the cell's events. The step's digest begins with it.
    pub ctx: Cell,
    /// What comes in and what goes out, by port.
    pub inn: &'a [Cell],
    pub out: &'a [Cell],
    /// What the caller binds the statement with, under every challenge.
    pub seed: Cell,
}

/// The transcript after a message: its length, then its words.
fn absorb<I: Interp>(interp: &I, t: &Cell, m: &[Cell]) -> Cell {
    let h = |a: Cell, b: Cell| interp.h(&a.into(), &b.into());
    m.iter().fold(h(*t, Cell::from(m.len() as u64)), |t, w| h(t, *w))
}

/// The transcripts after each of the first `n` messages (Lean `fsState`): the seed and the messages so far, hashed.
fn transcripts<I: Interp>(interp: &I, seed: &Cell, proof: &[Vec<Cell>], n: u64) -> Vec<Cell> {
    let mut t = *seed;
    (0..n as usize)
        .map(|k| {
            t = absorb(interp, &t, message(proof, k));
            t
        })
        .collect()
}

/// The first `n` challenges (Lean `fsChal`): each the low 128 bits of its transcript, which goes on whole.
pub fn fs_challenges<I: Interp>(interp: &I, seed: &Cell, proof: &[Vec<Cell>], n: u64) -> Vec<Cell> {
    transcripts(interp, seed, proof, n).into_iter().map(|t| Cell([t.0[0], t.0[1], 0, 0])).collect()
}

/// Message `k`, empty past the last.
fn message(proof: &[Vec<Cell>], k: usize) -> &[Cell] {
    proof.get(k).map_or(&[], Vec::as_slice)
}

/// The tapes of a proof: the key, the roots and the context, what comes in, what goes out, the challenges and then each message, the most recent first.
fn tapes<I: Interp>(interp: &I, vk: &[Cell], rounds: u64, st: &Statement<'_>, proof: &[Vec<Cell>]) -> Tapes {
    let mut challenges = fs_challenges(interp, &st.seed, proof, rounds);
    challenges.reverse();
    let mut tapes = vec![vk.to_vec(), st.roots.into_iter().chain([st.ctx]).collect(), st.inn.to_vec(), st.out.to_vec(), challenges];
    tapes.extend((0..=rounds as usize).rev().map(|k| message(proof, k).to_vec()));
    Tapes::Each(tapes)
}

/// **What a ledger runs on a proof** (Lean `accepts`): `vk` is the key's words ([`key`]). Messages past `rounds` are not read.
pub fn accepts<I: Interp>(interp: &I, code: &Code, vk: &[Cell], rounds: u64, st: &Statement<'_>, proof: &[Vec<Cell>]) -> Verdict {
    match Machine::new(interp, &tapes(interp, vk, rounds, st, proof)).go(code) {
        Ok(true) => Verdict::Accept,
        Ok(false) => Verdict::Reject,
        Err(Overflow) => Verdict::Overflow,
    }
}

/// The words that the terms `l` compute from `tapes` (Lean `tab`, with no register set).
fn table<I: Interp>(interp: &I, l: &[Tm], tapes: &Tapes) -> Result<Vec<Cell>, Overflow> {
    let mut m = Machine::new(interp, tapes);
    l.iter().map(|t| m.eval(t)?.cell()).collect()
}

/// What the terms `view` read off `state` (Lean `look`).
pub fn look<I: Interp>(interp: &I, view: &[Tm], state: &[Cell]) -> Result<Vec<Cell>, Overflow> {
    table(interp, view, &Tapes::Own(state.to_vec()))
}

/// The words of a verifier's key (Lean `vkOf`).
pub fn key<I: Interp>(interp: &I, vk: &[Tm]) -> Result<Vec<Cell>, Overflow> {
    look(interp, vk, &[])
}

/// The commitment `com` to `state` (Lean `root`).
pub fn root<I: Interp>(interp: &I, com: &Tm, state: &[Cell]) -> Result<Cell, Overflow> {
    Machine::new(interp, &Tapes::Own(state.to_vec())).eval(com)?.cell()
}

/// What a translator reads (Lean `seen`): the step `st` of the first verifier from `state`, by the message `m`, and the signatures `given` of the
/// second verifier's step.
fn seen(state: &[Cell], st: &Statement<'_>, given: &[Cell], m: &[Cell]) -> Tapes {
    Tapes::Each(vec![state.to_vec(), st.roots.into_iter().chain([st.ctx]).collect(), st.inn.to_vec(), st.out.to_vec(), given.to_vec(), m.to_vec()])
}

impl Way {
    /// `state` in the second layout.
    pub fn state<I: Interp>(&self, interp: &I, state: &[Cell]) -> Result<Vec<Cell>, Overflow> {
        look(interp, &self.to, state)
    }

    /// The state after the step `st` from `state`, which the first verifier takes by `m`, in the second layout (Lean `landed`).
    pub fn landed<I: Interp>(&self, interp: &I, state: &[Cell], st: &Statement<'_>, m: &[Cell]) -> Result<Vec<Cell>, Overflow> {
        table(interp, &self.nxt, &seen(state, st, &[], m))
    }

    /// The message by which the second verifier takes that step, once `given` has the signatures of its digest.
    pub fn message<I: Interp>(&self, interp: &I, state: &[Cell], st: &Statement<'_>, given: &[Cell], m: &[Cell]) -> Result<Vec<Cell>, Overflow> {
        table(interp, &self.wit, &seen(state, st, given, m))
    }

    /// Whether every state and message of the first verifier has one here.
    pub fn has_room(&self) -> bool {
        [&self.to, &self.nxt, &self.wit].into_iter().all(|l| are_words(l))
    }
}

impl Translation {
    /// The same programs for the two verifiers the other way round.
    pub fn turned(self) -> Self {
        Translation { there: self.back, back: self.there }
    }
}

impl Impl {
    /// Whether nothing that a ledger runs of this verifier overflows, whatever the state and the proof: what it says is what Lean's machine says.
    pub fn has_room(&self) -> bool {
        has_room(&self.code) && [&self.vk[..], &self.view, std::slice::from_ref(&self.com)].into_iter().all(are_words) && Bounds::new().fm(&self.inv).is_ok()
    }

    /// Whether this verifier takes the step.
    pub fn accepts<I: Interp>(&self, interp: &I, st: &Statement<'_>, proof: &[Vec<Cell>]) -> Verdict {
        key(interp, &self.vk).map_or(Verdict::Overflow, |vk| accepts(interp, &self.code, &vk, self.rounds, st, proof))
    }
}

impl Mig {
    pub fn has_room(&self) -> bool {
        has_room(&self.code) && are_words(&self.vk)
    }

    /// Whether this verifier takes the change of layout from the first root to the second. Nothing comes in or goes out, and there is
    /// no context: a program that reads one reads zero.
    pub fn accepts<I: Interp>(&self, interp: &I, roots: [Cell; 2], seed: Cell, proof: &[Vec<Cell>]) -> Verdict {
        let st = Statement { roots, ctx: Cell::ZERO, inn: &[], out: &[], seed };
        key(interp, &self.vk).map_or(Verdict::Overflow, |vk| accepts(interp, &self.code, &vk, self.rounds, &st, proof))
    }
}

/* ------------------------------------------ kernel terms ------------------------------------------ */

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctor {
    Zero,
    Succ,
    BitsNil,
    BitsB0,
    BitsB1,
    Lit,
    Reg,
    Rd,
    Hash,
    Add,
    Mul,
    Op,
    Sig,
    Ext,
    Tt,
    Eq,
    And,
    Or,
    Set,
    Assert,
    Seq,
    Loop,
    TmsNil,
    TmsCons,
    PortsNil,
    PortsCons,
    LblsNil,
    LblsCons,
}

/// Every constructor in the order of [`Ctor`], its name under `PanZk.ZkLean.` unless it is `Nat`'s, and its number of arguments.
const CTORS: [(Ctor, &str, usize); 28] = [
    (Ctor::Zero, "Nat.zero", 0),
    (Ctor::Succ, "Nat.succ", 1),
    (Ctor::BitsNil, "VaultFloor.Bits.nil", 0),
    (Ctor::BitsB0, "VaultFloor.Bits.b0", 1),
    (Ctor::BitsB1, "VaultFloor.Bits.b1", 1),
    (Ctor::Lit, "AgileVerifier.Tm.lit", 1),
    (Ctor::Reg, "AgileVerifier.Tm.reg", 1),
    (Ctor::Rd, "AgileVerifier.Tm.rd", 2),
    (Ctor::Hash, "AgileVerifier.Tm.hash", 2),
    (Ctor::Add, "AgileVerifier.Tm.add", 2),
    (Ctor::Mul, "AgileVerifier.Tm.mul", 2),
    (Ctor::Op, "AgileVerifier.Tm.op", 3),
    (Ctor::Sig, "AgileVerifier.Tm.sig", 4),
    (Ctor::Ext, "AgileVerifier.Tm.ext", 1),
    (Ctor::Tt, "AgileVerifier.Fm.tt", 0),
    (Ctor::Eq, "AgileVerifier.Fm.eq", 2),
    (Ctor::And, "AgileVerifier.Fm.and", 2),
    (Ctor::Or, "AgileVerifier.Fm.or", 2),
    (Ctor::Set, "AgileVerifier.Code.set", 1),
    (Ctor::Assert, "AgileVerifier.Code.assert", 1),
    (Ctor::Seq, "AgileVerifier.Code.seq", 2),
    (Ctor::Loop, "AgileVerifier.Code.loop", 2),
    (Ctor::TmsNil, "AgileVerifier.Tms.nil", 0),
    (Ctor::TmsCons, "AgileVerifier.Tms.cons", 2),
    (Ctor::PortsNil, "AgileVerifier.Ports.nil", 0),
    (Ctor::PortsCons, "AgileVerifier.Ports.cons", 3),
    (Ctor::LblsNil, "AgileVerifier.Lbls.nil", 0),
    (Ctor::LblsCons, "AgileVerifier.Lbls.cons", 3),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AgileError {
    /// The `ZLNAMES` text is malformed.
    Names(VkError),
    /// The interface has no constant of this name.
    Missing(&'static str),
    /// Where a value of the class `want` was to be there is something else.
    Term { want: &'static str, found: String },
}

impl std::fmt::Display for AgileError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            AgileError::Names(e) => write!(f, "the names of the interface: {e}"),
            AgileError::Missing(n) => write!(f, "the interface has no {n}"),
            AgileError::Term { want, found } => write!(f, "{want} was expected, not {found}"),
        }
    }
}

impl std::error::Error for AgileError {}

type Read<T> = Result<T, AgileError>;

fn wrong<T>(want: &'static str, found: impl Into<String>) -> Read<T> {
    Err(AgileError::Term { want, found: found.into() })
}

/// The ZkLean ids of the constructors of a verifier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgileNames {
    ids: [u64; CTORS.len()],
}

impl AgileNames {
    /// Read them from the `ZLNAMES` text of an interface.
    pub fn parse(text: &str) -> Read<Self> {
        let by_name: BTreeMap<&str, u64> = zlnames(text).map_err(AgileError::Names)?;
        let mut ids = [0; CTORS.len()];
        for (slot, (_, name, _)) in ids.iter_mut().zip(CTORS) {
            let id = if name.starts_with("Nat.") { by_name.get(name) } else { by_name.get(format!("PanZk.ZkLean.{name}").as_str()) };
            *slot = *id.ok_or(AgileError::Missing(name))?;
        }
        Ok(Self { ids })
    }

    /// The constructor at the head of `t` and all its arguments.
    fn open<'t>(&self, want: &'static str, t: &'t CodeTerm) -> Read<(Ctor, Vec<&'t CodeTerm>)> {
        let (mut head, mut args) = (t, Vec::new());
        while let CodeTerm::App(f, a) = head {
            // The head is under every argument: no constructor has more than four.
            if args.len() == 4 {
                return wrong(want, "an application to more than four arguments");
            }
            args.push(&**a);
            head = f;
        }
        args.reverse();
        let CodeTerm::Const(id, levels) = head else { unreachable!("an application was opened") };
        let Some(k) = self.ids.iter().position(|i| i == id) else {
            return wrong(want, format!("constant {id}, which is no constructor of a verifier"));
        };
        let (ctor, name, arity) = CTORS[k];
        if !levels.is_empty() {
            return wrong(want, format!("{name} at {} universe levels", levels.len()));
        }
        if args.len() != arity {
            return wrong(want, format!("{name} applied to {} of {arity} arguments", args.len()));
        }
        Ok((ctor, args))
    }

    /// The items of a list, by the arguments of its `cons` before the rest.
    fn list<T>(&self, want: &'static str, [nil, cons]: [Ctor; 2], mut t: &CodeTerm, item: impl Fn(&[&CodeTerm]) -> Read<T>) -> Read<Vec<T>> {
        let mut l = Vec::new();
        loop {
            let (c, a) = self.open(want, t)?;
            if c == nil {
                return Ok(l);
            }
            let (true, Some((rest, first))) = (c == cons, a.split_last()) else { return wrong(want, CTORS[c as usize].1) };
            l.push(item(first)?);
            t = rest;
        }
    }

    pub fn decode_nat(&self, mut t: &CodeTerm) -> Read<u64> {
        let want = "a numeral";
        for n in 0..=MAX_NUMERAL {
            match self.open(want, t)? {
                (Ctor::Zero, _) => return Ok(n),
                (Ctor::Succ, a) => t = a[0],
                (c, _) => return wrong(want, CTORS[c as usize].1),
            }
        }
        wrong(want, format!("one above {MAX_NUMERAL}"))
    }

    pub fn decode_bits(&self, mut t: &CodeTerm) -> Read<Bits> {
        let (want, mut l) = ("a bit string", Vec::new());
        loop {
            let (c, a) = self.open(want, t)?;
            l.push(match c {
                Ctor::BitsNil => return Ok(Bits(l)),
                Ctor::BitsB0 => false,
                Ctor::BitsB1 => true,
                c => return wrong(want, CTORS[c as usize].1),
            });
            t = a[0];
        }
    }

    pub fn decode_tm(&self, t: &CodeTerm) -> Read<Tm> {
        self.tm(t, MAX_DEPTH)
    }

    fn tm(&self, t: &CodeTerm, depth: usize) -> Read<Tm> {
        let want = "a term";
        let deeper = deeper(want, depth)?;
        let (c, a) = self.open(want, t)?;
        let tm = |i: usize| self.tm(a[i], deeper).map(Box::new);
        Ok(match c {
            Ctor::Lit => Tm::Lit(self.decode_bits(a[0])?),
            Ctor::Reg => Tm::Reg(self.decode_nat(a[0])?),
            Ctor::Rd => Tm::Rd(tm(0)?, tm(1)?),
            Ctor::Hash => Tm::Hash(tm(0)?, tm(1)?),
            Ctor::Add => Tm::Add(tm(0)?, tm(1)?),
            Ctor::Mul => Tm::Mul(tm(0)?, tm(1)?),
            Ctor::Op => Tm::Op(self.decode_bits(a[0])?, tm(1)?, tm(2)?),
            Ctor::Sig => Tm::Sig(tm(0)?, tm(1)?, tm(2)?, tm(3)?),
            Ctor::Ext => Tm::Ext(self.decode_nat(a[0])?),
            c => return wrong(want, CTORS[c as usize].1),
        })
    }

    pub fn decode_fm(&self, t: &CodeTerm) -> Read<Fm> {
        self.fm(t, MAX_DEPTH)
    }

    fn fm(&self, t: &CodeTerm, depth: usize) -> Read<Fm> {
        let want = "a formula";
        let deeper = deeper(want, depth)?;
        let (c, a) = self.open(want, t)?;
        let fm = |i: usize| self.fm(a[i], deeper).map(Box::new);
        Ok(match c {
            Ctor::Tt => Fm::Tt,
            Ctor::Eq => Fm::Eq(self.tm(a[0], deeper)?, self.tm(a[1], deeper)?),
            Ctor::And => Fm::And(fm(0)?, fm(1)?),
            Ctor::Or => Fm::Or(fm(0)?, fm(1)?),
            c => return wrong(want, CTORS[c as usize].1),
        })
    }

    pub fn decode_code(&self, t: &CodeTerm) -> Read<Code> {
        self.code(t, MAX_DEPTH)
    }

    fn code(&self, t: &CodeTerm, depth: usize) -> Read<Code> {
        let want = "a program";
        let deeper = deeper(want, depth)?;
        let (c, a) = self.open(want, t)?;
        let code = |i: usize| self.code(a[i], deeper).map(Box::new);
        Ok(match c {
            Ctor::Set => Code::Set(self.tm(a[0], deeper)?),
            Ctor::Assert => Code::Assert(self.fm(a[0], deeper)?),
            Ctor::Seq => Code::Seq(code(0)?, code(1)?),
            Ctor::Loop => Code::Loop(self.decode_bits(a[0])?, code(1)?),
            c => return wrong(want, CTORS[c as usize].1),
        })
    }

    pub fn decode_tms(&self, t: &CodeTerm) -> Read<Tms> {
        self.list("a list of terms", [Ctor::TmsNil, Ctor::TmsCons], t, |a| self.decode_tm(a[0]))
    }

    pub fn decode_ports(&self, t: &CodeTerm) -> Read<Ports> {
        self.list("a list of ports", [Ctor::PortsNil, Ctor::PortsCons], t, |a| Ok((self.decode_nat(a[0])?, self.decode_bits(a[1])?)))
    }

    pub fn decode_lbls(&self, t: &CodeTerm) -> Read<Lbls> {
        self.list("a list of labels", [Ctor::LblsNil, Ctor::LblsCons], t, |a| Ok((self.decode_nat(a[0])?, self.decode_code(a[1])?)))
    }

    fn mk(&self, c: Ctor, args: impl IntoIterator<Item = CodeTerm>) -> CodeTerm {
        args.into_iter().fold(CodeTerm::Const(self.ids[c as usize], vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a)))
    }

    fn mk_list<T>(&self, [nil, cons]: [Ctor; 2], l: &[T], item: impl Fn(&T) -> Vec<CodeTerm>) -> CodeTerm {
        l.iter().rev().fold(self.mk(nil, []), |rest, x| self.mk(cons, item(x).into_iter().chain([rest])))
    }

    /// # Panics
    /// For a number above [`MAX_NUMERAL`], which no numeral that is read has.
    pub fn encode_nat(&self, n: u64) -> CodeTerm {
        assert!(n <= MAX_NUMERAL, "{n} is not written in unary");
        (0..n).fold(self.mk(Ctor::Zero, []), |t, _| self.mk(Ctor::Succ, [t]))
    }

    pub fn encode_bits(&self, b: &Bits) -> CodeTerm {
        b.0.iter().rev().fold(self.mk(Ctor::BitsNil, []), |t, b| self.mk(if *b { Ctor::BitsB1 } else { Ctor::BitsB0 }, [t]))
    }

    pub fn encode_tm(&self, t: &Tm) -> CodeTerm {
        let two = |c, a, b| self.mk(c, [self.encode_tm(a), self.encode_tm(b)]);
        match t {
            Tm::Lit(b) => self.mk(Ctor::Lit, [self.encode_bits(b)]),
            Tm::Reg(r) => self.mk(Ctor::Reg, [self.encode_nat(*r)]),
            Tm::Rd(t, i) => two(Ctor::Rd, t, i),
            Tm::Hash(a, b) => two(Ctor::Hash, a, b),
            Tm::Add(a, b) => two(Ctor::Add, a, b),
            Tm::Mul(a, b) => two(Ctor::Mul, a, b),
            Tm::Op(o, a, b) => self.mk(Ctor::Op, [self.encode_bits(o), self.encode_tm(a), self.encode_tm(b)]),
            Tm::Sig(k, m, r, s) => self.mk(Ctor::Sig, [k, m, r, s].map(|t| self.encode_tm(t))),
            Tm::Ext(k) => self.mk(Ctor::Ext, [self.encode_nat(*k)]),
        }
    }

    pub fn encode_fm(&self, f: &Fm) -> CodeTerm {
        match f {
            Fm::Tt => self.mk(Ctor::Tt, []),
            Fm::Eq(a, b) => self.mk(Ctor::Eq, [self.encode_tm(a), self.encode_tm(b)]),
            Fm::And(f, g) => self.mk(Ctor::And, [self.encode_fm(f), self.encode_fm(g)]),
            Fm::Or(f, g) => self.mk(Ctor::Or, [self.encode_fm(f), self.encode_fm(g)]),
        }
    }

    pub fn encode_code(&self, c: &Code) -> CodeTerm {
        match c {
            Code::Set(e) => self.mk(Ctor::Set, [self.encode_tm(e)]),
            Code::Assert(f) => self.mk(Ctor::Assert, [self.encode_fm(f)]),
            Code::Seq(c, d) => self.mk(Ctor::Seq, [self.encode_code(c), self.encode_code(d)]),
            Code::Loop(n, c) => self.mk(Ctor::Loop, [self.encode_bits(n), self.encode_code(c)]),
        }
    }

    pub fn encode_tms(&self, l: &[Tm]) -> CodeTerm {
        self.mk_list([Ctor::TmsNil, Ctor::TmsCons], l, |t| vec![self.encode_tm(t)])
    }

    pub fn encode_ports(&self, l: &[(u64, Bits)]) -> CodeTerm {
        self.mk_list([Ctor::PortsNil, Ctor::PortsCons], l, |(k, c)| vec![self.encode_nat(*k), self.encode_bits(c)])
    }

    pub fn encode_lbls(&self, l: &[(u64, Code)]) -> CodeTerm {
        self.mk_list([Ctor::LblsNil, Ctor::LblsCons], l, |(k, c)| vec![self.encode_nat(*k), self.encode_code(c)])
    }
}

fn deeper(want: &'static str, depth: usize) -> Read<usize> {
    depth.checked_sub(1).map_or_else(|| wrong(want, format!("a nesting deeper than {MAX_DEPTH}")), Ok)
}

#[cfg(test)]
mod tests;
