// SPDX-License-Identifier: AGPL-3.0-or-later
//! The check of a transparent `SemVm` proof in as many calls as it takes.
//!
//! A check is an account: the proof, and how far the check has come. The proof is the words its transcript absorbs, in order, and
//! then the openings of its trees. A call goes on from where the last one stopped, spending what [`price`] says each unit of
//! work costs until the next one does not fit; nothing reads the transaction's meter.
//!
//! 1. The transcript is run over the words: the header's words are the key's, but for the statement and the root, and the drawn
//!    words are kept.
//! 2. The key's program runs on the absorbed and the drawn words, and every value it checks is zero.
//! 3. The openings: each queried fiber is folded and hashed, each tree climbed to its root, and the last folds are the final
//!    polynomial's values.
//!
//! The program is `PanZk.Zkvm.TransparentRun`'s for each coprocessor and the claim batch, made smaller ([`super::key`]), and
//! the arithmetic of the opening. Field values are in the tower basis of [`crate::field`]; the proof's are not, and are mapped as
//! they are read.

use crate::field::{Ext5, GF2_64, PreMulExt5, PreMulGf64, ext5_combine, ext5_forms, gf64_mul};
use crate::keccak::{Digest, Keccak256Oracle};

pub const KEY_MAGIC: u64 = u64::from_le_bytes(*b"SSQSVK01");
pub const CHECK_MAGIC: u64 = u64::from_le_bytes(*b"SSQCHK01");

/// The words of a key before its tables, by name.
pub mod k {
    pub const MAGIC: usize = 0;
    /// Words the transcript absorbs, and of those the header's.
    pub const ABSORBED: usize = 1;
    pub const HEADER: usize = 2;
    /// Where the statement's words are in the header, and the root's.
    pub const STATEMENT: usize = 3;
    pub const ROOT: usize = 4;
    /// The header's words; two words a turn of the transcript; five a constant, and a constant of the base field; the program, four
    /// units a word: each where it is in the key and how many.
    pub const HEADER_AT: usize = 5;
    pub const TURNS: usize = 6;
    pub const CONSTS: usize = 8;
    pub const SCALARS: usize = 10;
    pub const OPS: usize = 12;
    pub const REGS: usize = 14;
    pub const DRAWS: usize = 15;
    /// `dual_X(u)^(2^a)` by `a` then `u`, and `dual_Y(v)^(2^b)` by `b` then `v` as masks.
    pub const FROB_X: usize = 16;
    pub const FROB_Y: usize = 17;
    /// The opening: `log2` of the domain, stages, queries, the final polynomial's variables.
    pub const DOMAIN: usize = 18;
    pub const STAGES: usize = 19;
    pub const QUERIES: usize = 20;
    pub const FINAL_VARS: usize = 21;
    /// The first drawn word of the queries; the first absorbed word of the final coefficients.
    pub const QUERY_DRAWS: usize = 22;
    pub const FINAL_AT: usize = 23;
    /// By step, [`super::STEP_WORDS`] words: the coordinate's offset and basis.
    pub const STEPS: usize = 24;
    /// By fold, the first drawn word of its two challenges.
    pub const FOLDS: usize = 25;
    /// Eight words: each stage's variables, then eight: the first absorbed word of its root.
    pub const STAGE_VARS: usize = 26;
    pub const STAGE_ROOTS: usize = 34;
    pub const LEN: usize = 42;
}
pub const MAX_STAGES: usize = 8;
pub const STEP_WORDS: usize = 48;
/// Queries a key may have.
pub const MAX_QUERIES: usize = 128;
/// Variables of the point `FROB` takes.
pub const MAX_FROB: usize = 32;
/// The words of a statement: the entry, the arguments and the limit; the root before; two words of the run; the outcome; the root after;
/// the instance; the actions and three digests.
pub const STATEMENT_WORDS: usize = 32;
/// Of those, the ones a key leaves to the proof.
pub fn varies(i: usize) -> bool {
    i >= 4 && i != 10
}

// The program's units are 16 bits. An operand is a register, or from `CONST` on a constant.
pub const CONST: u16 = 0xC000;
/// No register: the value is zero, or the proof is refused.
pub const NONE: u16 = 0xBFFF;
pub mod op {
    pub const END: u8 = 0;
    /// `dst at`: the absorbed value at `at`.
    pub const ABSORBED: u8 = 1;
    /// `dst at`: the drawn value at `at`.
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
pub const TRANSCRIPT: u64 = 1;
pub const PROGRAM: u64 = 2;
pub const FACTORS: u64 = 3;
pub const LEAVES: u64 = 4;
pub const TREE: u64 = 5;
pub const FINAL: u64 = 6;
pub const DONE: u64 = 7;
/// The batch checked is the next of a vault.
pub const SETTLED: u64 = 8;

const FROB_WORDS: usize = 5 * (64 + 64 + 5 + 2 * MAX_FROB + 1);
/// Per query: its place in two stages and in the tree being climbed; two folds; a digest.
const QUERY_WORDS: usize = MAX_QUERIES * (3 + 10 + 4);
const FACTOR_VARS: usize = 40;

/// Compute units of each kind of work, over what it costs at most.
pub mod price {
    pub const CALL: u64 = 8_000;
    /// A drawn block of the transcript, and each word absorbed into it.
    pub const BLOCK: u64 = 900;
    pub const BLOCK_WORD: u64 = 5;
    pub const HEADER_WORD: u64 = 12;
    pub const OP: u64 = 160;
    pub const LOAD: u64 = 480;
    pub const MUL: u64 = 2_300;
    pub const ADD: u64 = 150;
    pub const TERM: u64 = 50;
    pub const PRODUCT: u64 = 2_330;
    pub const SQUARE: u64 = 700;
    pub const SCALED: u64 = 1_000;
    pub const RING: u64 = 1_150_000;
    pub const HASH: u64 = 450;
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
pub struct Machine<'a, H> {
    h: &'a H,
    key: &'a [u64],
    c: &'a mut [u64],
    draws: usize,
    regs: usize,
    nregs: usize,
    frob: usize,
    query: usize,
    factors: usize,
    proof: usize,
    consts: usize,
    left: u64,
    spent: bool,
    /// What the program checks, noted and not checked.
    #[cfg(feature = "std")]
    seen: Option<alloc::vec::Vec<super::key::Check>>,
}

/// Whether the payer of a check in the phase `phase` may write into its proof from word `at` on, `absorbed` of whose words the transcript
/// takes. Those before the transcript is run; the openings, whose trees' roots are in it, until the first is read.
pub fn writable(phase: u64, absorbed: u64, at: u64) -> bool {
    phase == UPLOAD || phase < LEAVES && at >= absorbed
}

/// Words of a check before its proof.
pub fn state_words(key: &[u64]) -> Option<usize> {
    let (draws, regs) = (*key.get(k::DRAWS)? as usize, *key.get(k::REGS)? as usize);
    if key.len() < k::LEN || key[k::MAGIC] != KEY_MAGIC || draws > 1 << 16 || regs > NONE as usize || key[k::DOMAIN] as usize >= FACTOR_VARS {
        return None;
    }
    // The drawn words and the registers make room for what comes after the check.
    let room = draws + 5 * regs;
    if room < STATEMENT_WORDS + super::settle::WORDS {
        return None;
    }
    Some(c::LEN + room + FROB_WORDS + QUERY_WORDS + 5 * FACTOR_VARS * FACTOR_VARS)
}

type Step<T = ()> = Result<T, Refused>;

impl<'a, H: Keccak256Oracle> Machine<'a, H> {
    /// The check in the account `c` under `key`, which has the digest the check names.
    pub fn new(h: &'a H, key: &'a [u64], c: &'a mut [u64]) -> Step<Self> {
        let proof = state_words(key).ok_or(Refused::Key)?;
        if c.len() < proof || c[c::MAGIC] != CHECK_MAGIC || c.len() - proof != c[c::PROOF] as usize || c[c::PROOF] < key[k::ABSORBED] {
            return Err(Refused::Length);
        }
        let draws = c::LEN;
        let regs = draws + key[k::DRAWS] as usize;
        let nregs = key[k::REGS] as usize;
        let frob = regs + 5 * nregs;
        let query = frob + FROB_WORDS;
        Ok(Machine { h, key, c, draws, regs, nregs, frob, query, factors: query + QUERY_WORDS, proof, consts: key[k::CONSTS] as usize, left: 0, spent: false, #[cfg(feature = "std")] seen: None })
    }

    /// Go on for `budget` compute units; whether the proof is checked.
    pub fn crank(&mut self, budget: u64) -> Step<bool> {
        (self.left, self.spent) = (budget.saturating_sub(price::CALL), false);
        while !self.spent {
            match self.c[c::PHASE] {
                TRANSCRIPT => self.transcript()?,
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

    /// Run the program from its start on what the check holds, and say what it checks.
    #[cfg(feature = "std")]
    pub fn checks(&mut self) -> Step<alloc::vec::Vec<super::key::Check>> {
        self.phase(PROGRAM);
        (self.left, self.spent, self.seen) = (u64::MAX, false, Some(alloc::vec::Vec::new()));
        self.program()?;
        Ok(self.seen.take().unwrap_or_default())
    }

    #[cfg(feature = "std")]
    fn note(&mut self, c: impl FnOnce() -> super::key::Check) -> bool {
        self.seen.as_mut().map(|s| s.push(c())).is_some()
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

    /// Five words, of the proof or drawn, as a field value.
    #[inline(always)]
    fn value(&self, at: usize) -> Ext5 {
        let w = |i| to_tower(look(self.c, at + i));
        Ext5([w(0), w(1), w(2), w(3), w(4)])
    }

    #[inline(always)]
    fn load(&self, at: usize) -> Ext5 {
        let w = |i| look(self.c, at + i);
        Ext5([w(0), w(1), w(2), w(3), w(4)])
    }

    #[inline(always)]
    fn store(&mut self, at: usize, v: &Ext5) {
        self.c[at..at + 5].copy_from_slice(&v.0);
    }

    #[inline(always)]
    fn drawn(&self, i: usize) -> Ext5 {
        self.value(self.draws + i)
    }

    // --- The transcript (`dsig_binfield::BinTranscript::new_evm`) ---

    /// `AT`: turn, blocks drawn in it, words absorbed, words drawn; whether the header is read.
    fn transcript(&mut self) -> Step {
        let header = self.key[k::HEADER] as usize;
        if self.at(4) == 0 {
            if !self.take(price::HEADER_WORD * header as u64) {
                return Ok(());
            }
            let (st, root) = (self.key[k::STATEMENT] as usize, self.key[k::ROOT] as usize);
            let is = &self.key[self.key[k::HEADER_AT] as usize..][..header];
            for (i, w) in is.iter().enumerate() {
                let free = (st..st + STATEMENT_WORDS).contains(&i) && varies(i - st) || (root..root + 4).contains(&i);
                if self.word(i) != *w && !free {
                    return Err(Refused::Header);
                }
            }
            self.set(4, 1);
        }
        let turns = &self.key[self.key[k::TURNS] as usize..][..2 * self.key[k::TURNS + 1] as usize];
        while let Some(&[absorb, draw]) = turns.get(2 * self.at(0)..2 * self.at(0) + 2) {
            let (absorb, draw) = (absorb as usize, draw as usize);
            // A turn that draws nothing closes one block, for the frame after it.
            let blocks = draw.div_ceil(8).max(1);
            let n = self.at(1);
            let pending = if n == 0 { absorb } else { 0 };
            if !self.take(price::BLOCK + price::BLOCK_WORD * pending as u64) {
                return Ok(());
            }
            let from = self.proof + self.at(2);
            let words = self.c.get(from..from + pending).ok_or(Refused::Length)?;
            let mut head = [4, u8::from(draw == 0), self.c[c::CONSUMED] as u8, b'D', b'R', b'G', b'F', b'1'];
            let (chain, words) = (bytes(&self.c[c::CHAIN..c::CHAIN + 8]), bytes(words));
            let lo = self.h.keccak256_slices(&[&head, chain, words]);
            head[0] = 5;
            let hi = self.h.keccak256_slices(&[&head, chain, words]);
            let took = (draw - 8 * n.min(draw / 8)).min(8);
            let to = self.draws + self.at(3);
            if self.at(3) + took > self.key[k::DRAWS] as usize {
                return Err(Refused::Key);
            }
            let out: [u64; 8] = core::array::from_fn(|i| word_of(if i < 4 { &lo } else { &hi }, i % 4));
            self.c[c::CHAIN..c::CHAIN + 8].copy_from_slice(&out);
            self.c[to..to + took].copy_from_slice(&out[..took]);
            self.c[c::CONSUMED] = took as u64;
            self.set(2, self.at(2) + pending);
            self.set(3, self.at(3) + took);
            self.set(1, n + 1);
            if n + 1 == blocks {
                self.set(1, 0);
                self.set(0, self.at(0) + 1);
            }
        }
        if self.at(2) != self.key[k::ABSORBED] as usize {
            return Err(Refused::Key);
        }
        self.phase(PROGRAM);
        Ok(())
    }

    // --- The program ---

    /// The value in a register or among the constants.
    #[inline(always)]
    fn operand(&self, r: u16) -> Ext5 {
        let (w, at): (&[u64], usize) = if r < CONST { (self.c, self.regs + 5 * r as usize) } else { (self.key, self.consts + 5 * (r - CONST) as usize) };
        Ext5([look(w, at), look(w, at + 1), look(w, at + 2), look(w, at + 3), look(w, at + 4)])
    }

    /// The sum of the operands `list`.
    #[inline(always)]
    fn total(&self, list: &[u16]) -> Ext5 {
        let mut s = Ext5::ZERO;
        for r in list {
            s ^= self.operand(*r);
        }
        s
    }

    /// Leave `v` in the register `dst`, or check that it is zero.
    #[inline(always)]
    fn put(&mut self, dst: u16, v: &Ext5) -> Step {
        #[cfg(feature = "std")]
        if dst == NONE && self.note(|| super::key::Check::Zero(*v)) {
            return Ok(());
        }
        if dst == NONE {
            return if v.is_zero() { Ok(()) } else { Err(Refused::Program) };
        }
        if dst as usize >= self.nregs {
            return Err(Refused::Key);
        }
        self.store(self.regs + 5 * dst as usize, v);
        Ok(())
    }

    fn program(&mut self) -> Step {
        let key = self.key;
        let ops = units(&key[key[k::OPS] as usize..], key[k::OPS + 1] as usize);
        let mut pc = self.at(0);
        loop {
            let o = ops.get(pc..).ok_or(Refused::Key)?;
            let head = look(o, 0);
            let n = (head >> 8) as usize;
            let len = match head as u8 {
                op::END => {
                    self.phase(FACTORS);
                    return Ok(());
                }
                op::ABSORBED => {
                    if !self.take(price::LOAD) {
                        break;
                    }
                    let v = self.value(self.proof + o[2] as usize);
                    self.put(o[1], &v)?;
                    3
                }
                op::DRAWN => {
                    if !self.take(price::LOAD) {
                        break;
                    }
                    let v = self.drawn(o[2] as usize);
                    self.put(o[1], &v)?;
                    3
                }
                op::MUL => {
                    if !self.take(price::MUL) {
                        break;
                    }
                    let v = self.operand(look(o, 2)) * self.operand(look(o, 3));
                    self.put(look(o, 1), &v)?;
                    4
                }
                op::MUL_ADD => {
                    if !self.take(price::MUL) {
                        break;
                    }
                    let v = self.operand(look(o, 2)) ^ self.operand(look(o, 3)) * self.operand(look(o, 4));
                    self.put(look(o, 1), &v)?;
                    5
                }
                op::ADD => {
                    if !self.take(price::ADD) {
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
                    if !self.take(price::OP + price::TERM * n as u64) {
                        break;
                    }
                    let w = self.word(o[2] as usize);
                    let mut s = Ext5::ZERO;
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
                    if !self.take(price::RING) {
                        break;
                    }
                    let v = self.ring(o[2], o[3] as usize);
                    #[cfg(feature = "std")]
                    self.note(|| super::key::Check::Made(v));
                    self.put(o[1], &v)?;
                    4
                }
                op::FROB => {
                    if !self.frobenius(o, n)? {
                        break;
                    }
                    3 + 2 * n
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
        self.set(0, pc);
        Ok(())
    }

    /// The units of the operation, or zero when it does not fit.
    #[inline(always)]
    fn sum(&mut self, o: &[u16], terms: usize) -> Step<usize> {
        let (products, scaled) = ((o[1] & 0xff) as usize, (o[1] >> 8) as usize);
        let cost = price::OP + price::TERM * terms as u64 + price::PRODUCT * products as u64 + price::SCALED * scaled as u64;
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
            v ^= ext5_combine(acc);
        }
        for _ in 0..scaled {
            let x = self.total(&o[at + 1..at + 2]);
            v ^= times(self.scalar(o[at] as usize), &x);
            at += 2;
        }
        self.put(o[2], &v)?;
        Ok(at)
    }

    #[inline(always)]
    fn scalar(&self, i: usize) -> &PreMulGf64 {
        scalar_at(self.key, self.key[k::SCALARS] as usize + 5 * i)
    }

    /// `ring_sigma`: `sum_(k < 320) c_k alpha^k`, the bits of `c_k` those at `k` of the 64 values.
    #[inline(never)]
    fn ring(&self, alpha: u16, at: usize) -> Ext5 {
        let a = PreMulExt5::new(self.total(&[alpha]));
        let mut s = Ext5::ZERO;
        for limb in (0..5).rev() {
            let mut m: [u64; 64] = core::array::from_fn(|u| self.word(at + 5 * u + limb));
            transpose(&mut m);
            for c in m.iter().rev() {
                s = a.mul(s);
                s.0[0] ^= to_tower(*c);
            }
        }
        s
    }

    /// `RingFrobCoeffs::eval_sum` of one claim of weight one: `sum_(i < 320) c_i prod_t (1 + r_t + z_t^(2^i))`. Whether it is done;
    /// `AT + 1` is how many of its pieces are.
    fn frobenius(&mut self, o: &[u16], n: usize) -> Step<bool> {
        loop {
            if !self.frobenius_piece(o, n)? {
                return Ok(false);
            }
            if self.at(1) == 0 {
                return Ok(true);
            }
        }
    }

    /// One piece, if it fits.
    #[inline(never)]
    fn frobenius_piece(&mut self, o: &[u16], n: usize) -> Step<bool> {
        if n > MAX_FROB {
            return Err(Refused::Key);
        }
        let (pows, coefs, ys) = (self.frob, self.frob + 5 * 64, self.frob + 5 * 128);
        let (zs, rs) = (ys + 25, ys + 25 + 5 * MAX_FROB);
        let acc = rs + 5 * MAX_FROB;
        let key = self.key;
        let i = self.at(1);
        if i == 0 {
            // The powers of alpha, `t`, and the points.
            if !self.take(170_000 + 200 * n as u64) {
                return Ok(false);
            }
            let alpha = self.total(&o[2..3]);
            let a = PreMulExt5::new(alpha);
            let mut p = Ext5::ONE;
            for j in 0..64 {
                self.store(pows + 5 * j, &p);
                p = a.mul(p);
            }
            // alpha^(64 v) Y^d.
            let mut t = [Ext5::ZERO; 5];
            let mut q = Ext5::ONE;
            for v in 0..5 {
                let mut x = q;
                for d in 0..5 {
                    for (b, t) in t.iter_mut().enumerate() {
                        if key[key[k::FROB_Y] as usize + 5 * b + v] >> d & 1 == 1 {
                            *t ^= x;
                        }
                    }
                    let [a, b, c, d, e] = x.0;
                    x = Ext5([e, a, b ^ e, c, d]);
                }
                q *= p;
            }
            t.iter().enumerate().for_each(|(b, t)| self.store(ys + 5 * b, t));
            self.store(acc, &Ext5::ZERO);
            for j in 0..n {
                let (z, mut r) = (self.total(&o[3 + j..4 + j]), self.total(&o[3 + n + j..4 + n + j]));
                r.0[0] ^= 1;
                self.store(zs + 5 * j, &z);
                self.store(rs + 5 * j, &r);
            }
            self.set(1, 1);
        } else if i <= 64 {
            if !self.take(70_000) {
                return Ok(false);
            }
            let row = key[k::FROB_X] as usize + 64 * (i - 1);
            let mut s = Ext5::ZERO;
            for u in 0..64 {
                s ^= times(&PreMulGf64::new(GF2_64(look(key, row + u))), &self.load(pows + 5 * u));
            }
            self.store(coefs + 5 * (i - 1), &s);
            self.set(1, i + 1);
        } else {
            let j = i - 65;
            if !self.take((price::PRODUCT + price::SQUARE) * n as u64 + 3 * price::PRODUCT) {
                return Ok(false);
            }
            let mut p = self.load(coefs + 5 * (j % 64)) * self.load(ys + 5 * (j % 5));
            for t in 0..n {
                let z = self.load(zs + 5 * t);
                p *= z ^ self.load(rs + 5 * t);
                self.store(zs + 5 * t, &z.square());
            }
            let s = self.load(acc) ^ p;
            self.store(acc, &s);
            if j == 319 {
                #[cfg(feature = "std")]
                self.note(|| super::key::Check::Made(s));
                self.set(1, 0);
                self.put(o[1], &s)?;
                return Ok(true);
            }
            self.set(1, i + 1);
        }
        Ok(true)
    }

    // --- The openings ---

    #[inline(always)]
    fn places(&self, stage: usize) -> usize {
        self.query + (stage & 1) * MAX_QUERIES
    }

    #[inline(always)]
    fn folds(&self, stage: usize) -> usize {
        self.query + (3 + 5 * (stage & 1)) * MAX_QUERIES
    }

    #[inline(always)]
    fn digests(&self) -> usize {
        self.query + 13 * MAX_QUERIES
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
            if domain < t + 1 || !self.take(1_200 * (domain - t) as u64 + 2_000) {
                return if domain < t + 1 { Err(Refused::Key) } else { Ok(()) };
            }
            let at = self.key[self.key[k::FOLDS] as usize + t] as usize;
            let (alpha, beta) = (self.drawn(at), self.drawn(at + 5));
            let steps = &self.key[self.key[k::STEPS] as usize + STEP_WORDS * t..][..2 * STEP_WORDS];
            let by = |c: u64| times(&PreMulGf64::new(GF2_64(c)), &beta);
            let row = self.factors + 5 * FACTOR_VARS * t;
            let mut zero = alpha ^ by(steps[STEP_WORDS]);
            zero.0[0] ^= steps[0];
            self.store(row, &zero);
            for i in 0..domain - 1 - t {
                let mut f = if i == 0 { beta } else { by(steps[STEP_WORDS + i]) };
                f.0[0] ^= steps[1 + i];
                self.store(row + 5 + 5 * i, &f);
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
            let folds = if s == 0 { (width / 2) * (price::PRODUCT + 1_200) } else { width * price::PRODUCT };
            if !self.take(folds + width * price::LOAD + 1_500 + 400 * vars as u64) {
                return Ok(());
            }
            self.leaf(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    #[inline(never)]
    fn leaf(&mut self, s: usize, q: usize, vars: usize) -> Step {
        let (width, place) = (1usize << vars, self.c[self.places(s) + q]);
        let mut at = self.at(2);
        let mut v = [Ext5::ZERO; 32];
        let head = header(0x1A, s, 0, place);
        let digest;
        if s == 0 {
            let w = self.c.get(self.proof + at..self.proof + at + width).ok_or(Refused::Length)?;
            digest = self.h.keccak256_slices(&[&head, bytes(w)]);
            for (v, w) in v[..width / 2].iter_mut().zip(w.chunks_exact(2)) {
                *v = Ext5([to_tower(w[0]), to_tower(w[0] ^ w[1]), 0, 0, 0]);
            }
            at += width;
        } else {
            if width > 16 {
                return Err(Refused::Key);
            }
            let (known, before) = (self.places(s - 1), self.at(4));
            let mut met = self.at(5);
            let mut raw = [0u64; 80];
            for (i, (v, raw)) in v[..width].iter_mut().zip(raw.chunks_exact_mut(5)).enumerate() {
                if met < before && self.c[known + met] == place << vars | i as u64 {
                    *v = self.load(self.folds(s - 1) + 5 * met);
                    raw.iter_mut().zip(v.0).for_each(|(r, x)| *r = from_tower(x));
                    met += 1;
                } else {
                    raw.copy_from_slice(self.c.get(self.proof + at..self.proof + at + 5).ok_or(Refused::Length)?);
                    *v = self.value(self.proof + at);
                    at += 5;
                }
            }
            self.set(5, met);
            digest = self.h.keccak256_slices(&[&head, bytes(&raw[..5 * width])]);
        }
        let to = self.digests() + 4 * q;
        for i in 0..4 {
            self.c[to + i] = word_of(&digest, i);
        }
        // The folds: `lo + (x + alpha + beta y) (lo + hi)`, at the points under this place.
        let first: usize = (0..s).map(|s| self.stage_vars(s)).sum();
        for t in 0..vars {
            let row = self.factors + 5 * FACTOR_VARS * (first + t);
            let half = width >> (t + 1);
            let low = vars - 1 - t;
            let mut f = [Ext5::ZERO; 16];
            f[0] = self.load(row);
            let mut j = place;
            let mut bit = low;
            while j != 0 {
                if j & 1 == 1 {
                    f[0] ^= self.load(row + 5 + 5 * bit);
                }
                j >>= 1;
                bit += 1;
            }
            for b in 0..low {
                let x = self.load(row + 5 + 5 * b);
                for u in 0..1 << b {
                    f[u | 1 << b] = f[u] ^ x;
                }
            }
            if s == 0 && t == 0 {
                for u in 0..half {
                    let [lo, d, ..] = v[u].0;
                    let mut x = times(&PreMulGf64::new(GF2_64(d)), &f[u]);
                    x.0[0] ^= lo;
                    v[u] = x;
                }
            } else {
                for u in 0..half {
                    let (lo, hi) = (v[2 * u], v[2 * u + 1]);
                    v[u] = lo ^ f[u] * (lo ^ hi);
                }
            }
        }
        let to = self.folds(s) + 5 * q;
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
        let vars = self.key[k::FINAL_VARS] as usize;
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
            let cost = (1u64 << vars) * 1_350 + 500 + if q == 0 { 400 << vars } else { 0 };
            if !self.take(cost) {
                return Ok(());
            }
            if q == 0 {
                for i in 0..=1 << vars {
                    let v = self.value(from + 5 * i);
                    self.store(self.frob + 5 * i, &v);
                }
            }
            self.evaluate(s, q, vars)?;
            self.set(1, q + 1);
        }
    }

    /// `final_codeword_at`.
    #[inline(never)]
    fn evaluate(&self, s: usize, q: usize, vars: usize) -> Step {
        let mut place = self.c[self.places(s) + q];
        let first: usize = (0..=s).map(|s| self.stage_vars(s)).sum();
        let mut v = [Ext5::ZERO; 32];
        let point = |step: usize, j: u64| {
            let w = &self.key[self.key[k::STEPS] as usize + STEP_WORDS * step..][..STEP_WORDS];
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
                let (lo, hi) = if t == 0 { (self.load(self.frob + 10 * i), self.load(self.frob + 10 * i + 5)) } else { (v[2 * i], v[2 * i + 1]) };
                v[i] = lo ^ times(&x, &hi);
            }
            place >>= 1;
        }
        let x = PreMulGf64::new(GF2_64(point(first + vars, place)));
        let high = times(&x, &self.load(self.frob + (5 << vars)));
        if v[0] ^ high != self.load(self.folds(s) + 5 * q) {
            return Err(Refused::Final);
        }
        Ok(())
    }
}

/// Add the product, before its nine evaluations are put together.
#[inline(always)]
fn product(acc: &mut [u64; 9], a: &Ext5, b: &Ext5) {
    let (a, b) = (ext5_forms(*a), ext5_forms(*b));
    let mut i = 0;
    while i < 9 {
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

#[inline(always)]
fn times(k: &PreMulGf64, x: &Ext5) -> Ext5 {
    Ext5([k.mul_u64(x.0[0]), k.mul_u64(x.0[1]), k.mul_u64(x.0[2]), k.mul_u64(x.0[3]), k.mul_u64(x.0[4])])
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
fn units(w: &[u64], n: usize) -> &[u16] {
    let w = &w[..n.div_ceil(4)];
    // SAFETY: as in `bytes`, and `n` units are in these words.
    unsafe { core::slice::from_raw_parts(w.as_ptr().cast(), n) }
}

/// The scalar whose five words start at `at`: nine offsets of 32 bits.
#[inline(always)]
fn scalar_at(key: &[u64], at: usize) -> &PreMulGf64 {
    let w = &key[at..at + 5];
    // SAFETY: the type is nine `u32` alone, of a smaller alignment, in 36 of these 40 bytes. A wrong key's offsets could read outside
    // the tables, which on the chain ends the program.
    unsafe { &*w.as_ptr().cast() }
}
