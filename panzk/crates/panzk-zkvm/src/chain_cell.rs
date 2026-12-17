//! The useful-work chain as a cell: one block is one step of the class Lean emits from
//! `PanZk.Layerless.ChainBlock` (`chain_step.wprog`, `chain_step.ports`, `chain_step.hints`,
//! `chain_step.layout` in `artifacts/`).
//!
//! The decision a node makes on a block (difficulty, time window, parent and height, one pass,
//! the template's binding to the block's content, the governed work, the next state) is the
//! emitted program, evaluated here with the witness compiler its registration uses
//! ([`StepProgram::witness`], [`dsig_sheetpan::transition::prefix::Program::check`]). No Rust
//! copy of that arithmetic exists: a receiver of a block's receipt checks the same program.
//!
//! What the program cannot compute is supplied as words it checks:
//!
//! * the hash ports' outputs ([`StepProgram::fill_hashes`], the cycle's Keccak-p\[1600,12\]
//!   sponge that the registration checks on every step);
//! * quotient hints: for each division the program checks `q·D ≤ N < q·D + D`, and the caller
//!   writes `q = ⌊N / D⌋`. `chain_step.hints` is the recipe Lean emits for them: per hint, the
//!   slots `q` goes to and the word expressions of `N` (two words, high and low) and `D` over the
//!   given words (the state, then the call, with the hints before it already written). [`Hint`]
//!   evaluates one.
//!
//! Every position (state words, operands, port words, hint slots, result words) comes from
//! `chain_step.layout`, a text file of `name slot` lines ([`ChainLayout`]); none is written down
//! in Rust.

use std::collections::HashMap;

use crate::word_ivc::WordIvcError;
use crate::word_ivc::cycle::{StepProgram, class_step};

#[derive(Debug)]
pub enum ChainCellError {
    /// The class's bytes or ports do not register.
    Program(WordIvcError),
    /// `chain_step.layout` or `chain_step.hints` does not decode, or names a slot outside the
    /// program's given words.
    Artifact(String),
    /// The layout has no slot of this name.
    NoSlot(String),
    /// A call has the wrong number of words.
    Shape,
    /// The program has no step on these words: they are outside the class's relation, which a
    /// total class only allows for words no caller of this module writes.
    NoTurn,
}

/// `PanZk.Pancake.Binop`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Binop {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

/// `PanZk.Pancake.Cmp`, unsigned (`Lower`) and signed (`Less`) comparisons and bit tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cmp {
    Equal,
    Lower,
    Less,
    Test,
    NotEqual,
    NotLower,
    NotLess,
    NotTest,
}

/// `PanZk.Pancake.Shift`, by a constant.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shift {
    Lsl,
    Lsr,
    Asr,
    Ror,
}

/// A word expression (`PanZk.Bushel.BExp`) over an environment of words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BExp {
    Const(u64),
    Var(usize),
    Op(Binop, Box<BExp>, Box<BExp>),
    Mul(Box<BExp>, Box<BExp>),
    Cmp(Cmp, Box<BExp>, Box<BExp>),
    Shift(Shift, Box<BExp>, u32),
}

impl BExp {
    /// `BExp.eval`: a slot outside the environment reads `0`, a product is the low word, a
    /// comparison is `1` or `0`, and a shift by `n ≥ 64` is `BitVec`'s (zero for the logical
    /// shifts, the sign for `Asr`, `n mod 64` for `Ror`).
    pub fn eval(&self, env: &[u64]) -> u64 {
        match self {
            BExp::Const(w) => *w,
            BExp::Var(i) => env.get(*i).copied().unwrap_or(0),
            BExp::Op(o, a, b) => {
                let (a, b) = (a.eval(env), b.eval(env));
                match o {
                    Binop::Add => a.wrapping_add(b),
                    Binop::Sub => a.wrapping_sub(b),
                    Binop::And => a & b,
                    Binop::Or => a | b,
                    Binop::Xor => a ^ b,
                }
            }
            BExp::Mul(a, b) => a.eval(env).wrapping_mul(b.eval(env)),
            BExp::Cmp(c, a, b) => {
                let (a, b) = (a.eval(env), b.eval(env));
                let holds = match c {
                    Cmp::Equal => a == b,
                    Cmp::Lower => a < b,
                    Cmp::Less => (a as i64) < (b as i64),
                    Cmp::Test => a & b == 0,
                    Cmp::NotEqual => a != b,
                    Cmp::NotLower => a >= b,
                    Cmp::NotLess => (a as i64) >= (b as i64),
                    Cmp::NotTest => a & b != 0,
                };
                u64::from(holds)
            }
            BExp::Shift(s, a, n) => {
                let a = a.eval(env);
                match s {
                    Shift::Lsl => a.checked_shl(*n).unwrap_or(0),
                    Shift::Lsr => a.checked_shr(*n).unwrap_or(0),
                    Shift::Asr => ((a as i64) >> (*n).min(63)) as u64,
                    Shift::Ror => a.rotate_right(*n % 64),
                }
            }
        }
    }

    /// The largest slot the expression reads, if any.
    fn max_var(&self) -> Option<usize> {
        match self {
            BExp::Const(_) => None,
            BExp::Var(i) => Some(*i),
            BExp::Op(_, a, b) | BExp::Mul(a, b) | BExp::Cmp(_, a, b) => a.max_var().max(b.max_var()),
            BExp::Shift(_, a, _) => a.max_var(),
        }
    }
}

/// One quotient hint of the recipe: `⌊N / D⌋` with `N = num_hi · 2^64 + num_lo`, written to
/// `slots` as little-endian words (one slot for a quotient below `2^64`, two for one below
/// `2^128`). A zero divisor has no quotient the program accepts; the hint writes zero and the
/// program's check decides.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hint {
    pub slots: Vec<usize>,
    pub num_hi: BExp,
    pub num_lo: BExp,
    pub den: BExp,
}

impl Hint {
    /// Write this hint's quotient into `env` (the given words: state, then call).
    pub fn fill(&self, env: &mut [u64]) {
        let num = (u128::from(self.num_hi.eval(env)) << 64) | u128::from(self.num_lo.eval(env));
        let den = u128::from(self.den.eval(env));
        let q = num.checked_div(den).unwrap_or(0);
        for (k, &slot) in self.slots.iter().enumerate() {
            env[slot] = (q >> (64 * k)) as u64;
        }
    }

    fn max_slot(&self) -> Option<usize> {
        let read = self.num_hi.max_var().max(self.num_lo.max_var()).max(self.den.max_var());
        read.max(self.slots.iter().copied().max())
    }
}

/// `chain_step.layout`: the slot of every named word, one `name slot` line each. Slots index the
/// given words of a step: the state, then the call.
#[derive(Clone, Debug, Default)]
pub struct ChainLayout {
    slots: HashMap<String, usize>,
}

impl ChainLayout {
    pub fn parse(text: &str) -> Result<Self, ChainCellError> {
        let mut slots = HashMap::new();
        for (n, line) in text.lines().enumerate() {
            let line = line.trim();
            if line.is_empty() {
                continue;
            }
            let bad = || ChainCellError::Artifact(format!("chain_step.layout line {}: {line:?}", n + 1));
            let mut parts = line.split_whitespace();
            let (Some(name), Some(slot), None) = (parts.next(), parts.next(), parts.next()) else {
                return Err(bad());
            };
            let slot: usize = slot.parse().map_err(|_| bad())?;
            if slots.insert(name.to_string(), slot).is_some() {
                return Err(bad());
            }
        }
        Ok(Self { slots })
    }

    pub fn slot(&self, name: &str) -> Result<usize, ChainCellError> {
        self.slots.get(name).copied().ok_or_else(|| ChainCellError::NoSlot(name.to_string()))
    }

    fn max_slot(&self) -> Option<usize> {
        self.slots.values().copied().max()
    }
}

/// One evaluated call: what the program published and the state it left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied {
    /// The given words with every hint and port output written: the call a cell turn records.
    pub given: Vec<u64>,
    pub public: Vec<u64>,
    pub after: Vec<u64>,
    /// Every word of the program's trace.
    pub trace: Vec<u64>,
}

/// The chain's class: its step program, its layout and its hint recipe.
pub struct ChainClass {
    step: StepProgram,
    layout: ChainLayout,
    hints: Vec<Hint>,
}

impl ChainClass {
    /// Register the emitted step `wprog` under its `ports`, with its layout and hint recipe.
    pub fn new(wprog: &[u8], ports: &[u8], hints: Vec<Hint>, layout: ChainLayout) -> Result<Self, ChainCellError> {
        let step = class_step(wprog, ports).map_err(ChainCellError::Program)?;
        let given = step.given_words();
        let past = |slot: Option<usize>| slot.is_some_and(|s| s >= given);
        if past(layout.max_slot()) || hints.iter().any(|h| past(h.max_slot())) {
            return Err(ChainCellError::Artifact("a slot past the given words".into()));
        }
        Ok(Self { step, layout, hints })
    }

    pub fn layout(&self) -> &ChainLayout {
        &self.layout
    }

    pub fn state_words(&self) -> usize {
        self.step.program().state_words()
    }

    /// Words of one call.
    pub fn args(&self) -> usize {
        self.step.given_words() - self.state_words()
    }

    /// The given words of a call `args` on `state`, with the quotient hints written in recipe
    /// order and then the hash ports' outputs.
    pub fn complete(&self, state: &[u64], args: &[u64]) -> Result<Vec<u64>, ChainCellError> {
        if state.len() != self.state_words() || args.len() != self.args() {
            return Err(ChainCellError::Shape);
        }
        let mut given: Vec<u64> = state.iter().chain(args).copied().collect();
        for hint in &self.hints {
            hint.fill(&mut given);
        }
        self.step.fill_hashes(&mut given).map_err(ChainCellError::Program)?;
        Ok(given)
    }

    /// Evaluate one call `args` on `state`: the program's trace from the completed given words,
    /// checked against its rows and ports.
    pub fn apply(&self, state: &[u64], args: &[u64]) -> Result<Applied, ChainCellError> {
        let given = self.complete(state, args)?;
        let p = self.step.program();
        let trace = self.step.witness(&given).map_err(ChainCellError::Program)?;
        if p.check(state, &trace).is_err() {
            return Err(ChainCellError::NoTurn);
        }
        Ok(Applied { public: p.public_of(&trace), after: p.state_of(&trace), given, trace })
    }
}
