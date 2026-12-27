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
//!   writes `q = ⌊N / D⌋`. `chain_step.hints` is the recipe Lean emits for them ([`HintRecipe`]):
//!   the block's bound words as expressions over the call and state words, then per hint the
//!   slots `q` goes to and the words of `N` and `D` (low first) over the call, state and bound
//!   words, with the hints before it already written. The governed work words are the last
//!   hint, a quotient by one, so the host writes the work the program computes.
//!
//! Every position (state words, operands, port words, hint slots, result words) comes from
//! `chain_step.layout`, a text file of `name slot` lines ([`ChainLayout`]); none is written down
//! in Rust.

use std::collections::HashMap;

use dark_pouw::chain::{BlockTemplate, DpwtTicketStatement};
use dsig_field::keccak::{digest50_to_words, words_to_digest50};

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

    /// Whether every slot the expression reads satisfies `ok`.
    fn reads_only(&self, ok: &impl Fn(usize) -> bool) -> bool {
        match self {
            BExp::Const(_) => true,
            BExp::Var(i) => ok(*i),
            BExp::Op(_, a, b) | BExp::Mul(a, b) | BExp::Cmp(_, a, b) => a.reads_only(ok) && b.reads_only(ok),
            BExp::Shift(_, a, _) => a.reads_only(ok),
        }
    }
}

/// One quotient hint of the recipe: `⌊N / D⌋` for `N` and `D` given as words, low first,
/// written to `slots` as little-endian words. Within the class's ranges every word of `N` or `D`
/// past the second is zero and the quotient fits its slots; outside them, or for a zero divisor,
/// the hint writes zero and the program's check (`why.hint`, `why.range`) decides.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Hint {
    pub slots: Vec<usize>,
    pub num: Vec<BExp>,
    pub den: Vec<BExp>,
}

impl Hint {
    /// The value of words `ws` low first, if it fits 128 bits.
    fn value(ws: &[BExp], env: &[u64]) -> Option<u128> {
        let words: Vec<u64> = ws.iter().map(|w| w.eval(env)).collect();
        if words.iter().skip(2).any(|&w| w != 0) {
            return None;
        }
        Some(words.iter().take(2).enumerate().fold(0u128, |acc, (k, &w)| acc | (u128::from(w) << (64 * k))))
    }

    /// The quotient over `env`, split into this hint's slots, low word first.
    fn quotient(&self, env: &[u64]) -> Vec<u64> {
        let q = Self::value(&self.num, env)
            .zip(Self::value(&self.den, env))
            .and_then(|(n, d)| n.checked_div(d))
            .filter(|q| self.slots.len() >= 2 || *q >> 64 == 0)
            .unwrap_or(0);
        (0..self.slots.len()).map(|k| (q >> (64 * k)) as u64).collect()
    }
}

/// `chain_step.hints`: the block's bound words and the quotient hints over them.
///
/// The recipes' slots are the program's: the call words, then the state words, then, from
/// `let_base`, one slot per bound word. Bound word `j` is `lets[j]` over the slots before its
/// own; a hint's expressions read call, state and bound words.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HintRecipe {
    pub let_base: usize,
    pub lets: Vec<BExp>,
    pub hints: Vec<Hint>,
}

impl HintRecipe {
    /// Write every hint into `call` (the call words up to the header) on `state`, in recipe
    /// order: a hint's words, and the bound words they read, are evaluated with the call as it
    /// stands after the hints before it.
    pub fn fill(&self, call: &mut [u64], state: &[u64]) {
        let mut env: Vec<u64> = call.iter().chain(state).copied().collect();
        env.resize(self.let_base + self.lets.len(), 0);
        for hint in &self.hints {
            for (j, e) in self.lets.iter().enumerate() {
                env[self.let_base + j] = e.eval(&env);
            }
            for (&slot, w) in hint.slots.iter().zip(hint.quotient(&env)) {
                env[slot] = w;
                call[slot] = w;
            }
        }
    }

    /// Whether every expression reads only call and state words (below `env`) or bound words
    /// before its own, and every hint writes call words (below `nargs`).
    fn fits(&self, nargs: usize, env: usize) -> bool {
        let base = self.let_base;
        let below = |end: usize| move |v: usize| v < env || (base..end).contains(&v);
        let end = base + self.lets.len();
        env <= base
            && self.lets.iter().enumerate().all(|(j, e)| e.reads_only(&below(base + j)))
            && self.hints.iter().all(|h| {
                h.num.iter().chain(&h.den).all(|e| e.reads_only(&below(end))) && h.slots.iter().all(|&s| s < nargs)
            })
    }
}

/// Decode `chain_step.hints` (`PanZk.Bushel.ClassEmit`): magic `CHNH`, version `2`, the slot of
/// the first bound word, the number of bound words and each one's expression, the number of
/// hints, and per hint the number of its slots, the slots, then `N` and `D` each as a count and
/// that many word expressions (low word first). An expression is in prefix code (tag `0`
/// constant word, `1` slot, `2` binop, `3` product, `4` comparison, `5` shift by a constant),
/// every number little-endian, words of eight bytes and the rest of four.
pub fn decode_hints(bytes: &[u8]) -> Result<HintRecipe, ChainCellError> {
    struct Rd<'a>(&'a [u8]);
    impl Rd<'_> {
        fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
            let (head, tail) = self.0.split_first_chunk::<N>()?;
            self.0 = tail;
            Some(*head)
        }
        fn u8(&mut self) -> Option<u8> {
            self.take::<1>().map(|b| b[0])
        }
        fn u32(&mut self) -> Option<u32> {
            self.take().map(u32::from_le_bytes)
        }
        fn exp(&mut self, depth: usize) -> Option<BExp> {
            if depth > 256 {
                return None;
            }
            let sub = |r: &mut Self| r.exp(depth + 1).map(Box::new);
            Some(match self.u8()? {
                0 => BExp::Const(u64::from_le_bytes(self.take()?)),
                1 => BExp::Var(self.u32()? as usize),
                2 => {
                    let o = [Binop::Add, Binop::Sub, Binop::And, Binop::Or, Binop::Xor].get(self.u8()? as usize).copied()?;
                    BExp::Op(o, sub(self)?, sub(self)?)
                }
                3 => BExp::Mul(sub(self)?, sub(self)?),
                4 => {
                    let all = [
                        Cmp::Equal,
                        Cmp::Lower,
                        Cmp::Less,
                        Cmp::Test,
                        Cmp::NotEqual,
                        Cmp::NotLower,
                        Cmp::NotLess,
                        Cmp::NotTest,
                    ];
                    let c = all.get(self.u8()? as usize).copied()?;
                    BExp::Cmp(c, sub(self)?, sub(self)?)
                }
                5 => {
                    let sh = [Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror].get(self.u8()? as usize).copied()?;
                    let n = self.u32()?;
                    BExp::Shift(sh, sub(self)?, n)
                }
                _ => return None,
            })
        }
    }
    let bad = || ChainCellError::Artifact("chain_step.hints does not decode".into());
    let mut r = Rd(bytes);
    if r.take::<4>() != Some(*b"CHNH") || r.u32() != Some(2) {
        return Err(bad());
    }
    let let_base = r.u32().ok_or_else(bad)? as usize;
    let nlets = r.u32().ok_or_else(bad)?;
    let lets = (0..nlets).map(|_| r.exp(0).ok_or_else(bad)).collect::<Result<Vec<_>, _>>()?;
    let count = r.u32().ok_or_else(bad)?;
    let mut hints = Vec::new();
    for _ in 0..count {
        let n = r.u32().ok_or_else(bad)?;
        if n == 0 || n > 2 {
            return Err(bad());
        }
        let slots = (0..n).map(|_| r.u32().map(|s| s as usize)).collect::<Option<Vec<_>>>().ok_or_else(bad)?;
        let words = |r: &mut Rd<'_>| -> Result<Vec<BExp>, ChainCellError> {
            let n = r.u32().ok_or_else(bad)?;
            if n == 0 || n > 8 {
                return Err(bad());
            }
            (0..n).map(|_| r.exp(0).ok_or_else(bad)).collect()
        };
        let num = words(&mut r)?;
        let den = words(&mut r)?;
        hints.push(Hint { slots, num, den });
    }
    if !r.0.is_empty() {
        return Err(bad());
    }
    Ok(HintRecipe { let_base, lets, hints })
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

    /// The slots of the `n` words named `{prefix}0 .. {prefix}{n-1}`, or `prefix` when `n = 1`.
    pub fn many(&self, prefix: &str, n: usize) -> Result<Vec<usize>, ChainCellError> {
        if n == 1 {
            return Ok(vec![self.slot(prefix)?]);
        }
        (0..n).map(|i| self.slot(&format!("{prefix}{i}"))).collect()
    }
}

/// The chain's rules a cell is opened with (`ChainBlock.Params` without the ledger's own):
/// ASERT spacing and halflife in milliseconds and the target bounds, the idle weight
/// `γ = gamma_num / gamma_den`, and the burn governor's trailing window, reference floor and
/// safety share in basis points. The ranges `open` accepts are the class's (`why.badParams`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainRules {
    pub target_spacing_ms: u64,
    pub halflife_ms: u64,
    pub min_target: u64,
    pub max_target: u64,
    pub gamma_num: u64,
    pub gamma_den: u64,
    pub ema_window: u64,
    pub min_burn_ref: u64,
    pub safety_bps: u64,
}

impl ChainRules {
    /// ASERT at `target_spacing_ms` and `halflife_ms` within `[min_target, max_target]`, with an
    /// idle ticket worth half a useful one and a governor of a 16-block window, a reference floor
    /// of one fee unit and a safety share of one half.
    pub const fn new(target_spacing_ms: u64, halflife_ms: u64, min_target: u64, max_target: u64) -> Self {
        Self {
            target_spacing_ms,
            halflife_ms,
            min_target,
            max_target,
            gamma_num: 1,
            gamma_den: 2,
            ema_window: 16,
            min_burn_ref: 1,
            safety_bps: 5_000,
        }
    }

    pub const fn with_idle_gamma(mut self, num: u64, den: u64) -> Self {
        self.gamma_num = num;
        self.gamma_den = den;
        self
    }

    pub const fn with_burn_governor(mut self, ema_window: u64, min_burn_ref: u64, safety_bps: u64) -> Self {
        self.ema_window = ema_window;
        self.min_burn_ref = min_burn_ref;
        self.safety_bps = safety_bps;
        self
    }
}

/// Everything `open` writes: the chain, its rules, its eras, and the genesis values (the
/// ledger's digest and cumulative work, the parent hash of block `0`, the genesis time and the
/// initial target).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChainGenesis {
    pub chain_id: [u8; 32],
    pub rules: ChainRules,
    pub genesis_era: u64,
    pub era_length: u64,
    pub ledger: [u8; 50],
    pub cum_work: u128,
    pub tip: [u8; 32],
    pub time_ms: u64,
    pub initial_target: u64,
}

/// What a block's ledger leaf states (`ChainProg` operands `ledgerPre .. postNftRoot`): the
/// ledger digests before and after the block, the era and the decoded weight-registry root of
/// the ledger before, the fee the body burns, the turns root and the post nullifier root. The
/// body's work is the governed work, which the host writes from the class's recipe
/// ([`ChainClass::block_call`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LedgerClaim {
    pub pre: [u8; 50],
    pub post: [u8; 50],
    pub pre_era: u64,
    pub registry: [u8; 32],
    pub fee: u64,
    pub turns_root: [u8; 50],
    pub post_nft_root: [u8; 50],
}

/// One evaluated call: the completed call words, what the program published, the state it left
/// and its refusal code (`0` when accepted).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Applied {
    pub args: Vec<u64>,
    pub public: Vec<u64>,
    pub after: Vec<u64>,
    pub why: u64,
}

impl Applied {
    /// The call's operands, as [`crate::cell::Cell::turn`] takes them: the words after the tag
    /// and the seven context words, up to the header.
    pub fn operands(&self, class: &ChainClass) -> Vec<u64> {
        self.args[8..class.nargs].to_vec()
    }
}

fn words32(bytes: &[u8; 32]) -> [u64; 4] {
    core::array::from_fn(|k| u64::from_le_bytes(bytes[8 * k..8 * k + 8].try_into().expect("8 bytes")))
}

fn bytes32(words: &[u64]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for (k, w) in words.iter().take(4).enumerate() {
        out[8 * k..8 * k + 8].copy_from_slice(&w.to_le_bytes());
    }
    out
}

fn bytes50(words: &[u64]) -> [u8; 50] {
    let mut w = [0u64; 7];
    w.copy_from_slice(&words[..7]);
    words_to_digest50(&w)
}

/// The chain's class: its step program, its layout and its hint recipe.
pub struct ChainClass {
    step: StepProgram,
    layout: ChainLayout,
    recipe: HintRecipe,
    /// Call words: the tag, seven context words and the operands.
    nargs: usize,
    /// State words.
    k: usize,
}

/// The emitted class: `chain_step.wprog` under `chain_step.ports`, with its hint recipe and
/// layout (`PanZk.Layerless.ChainProg`, written by `panzk-class-emit`).
pub const CHAIN_STEP_WPROG: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/chain_step.wprog");
pub const CHAIN_STEP_PORTS: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/chain_step.ports");
pub const CHAIN_STEP_HINTS: &[u8] = include_bytes!("../../panzk-zkvm/artifacts/chain_step.hints");
pub const CHAIN_STEP_LAYOUT: &str = include_str!("../../panzk-zkvm/artifacts/chain_step.layout");

impl ChainClass {
    /// The emitted class, registered once per process.
    pub fn pinned() -> Result<&'static ChainClass, ChainCellError> {
        static PINNED: std::sync::OnceLock<ChainClass> = std::sync::OnceLock::new();
        if let Some(class) = PINNED.get() {
            return Ok(class);
        }
        let class = ChainClass::new(
            CHAIN_STEP_WPROG,
            CHAIN_STEP_PORTS,
            decode_hints(CHAIN_STEP_HINTS)?,
            ChainLayout::parse(CHAIN_STEP_LAYOUT)?,
        )?;
        Ok(PINNED.get_or_init(|| class))
    }

    /// Register the emitted step `wprog` under its `ports`, with its layout and hint recipe.
    pub fn new(wprog: &[u8], ports: &[u8], recipe: HintRecipe, layout: ChainLayout) -> Result<Self, ChainCellError> {
        let step = class_step(wprog, ports).map_err(ChainCellError::Program)?;
        let k = step.program().state_words();
        let nargs = layout.slot("nargs")?;
        if layout.slot("k")? != k || step.given_words() < k + nargs {
            return Err(ChainCellError::Artifact("chain_step.layout disagrees with the program's words".into()));
        }
        if !recipe.fits(nargs, nargs + k) {
            return Err(ChainCellError::Artifact(
                "a hint or bound word reads past the state or a later bound word, or writes past the call".into(),
            ));
        }
        Ok(Self { step, layout, recipe, nargs, k })
    }

    pub fn layout(&self) -> &ChainLayout {
        &self.layout
    }

    pub fn state_words(&self) -> usize {
        self.k
    }

    /// Words of one call: the tag, the context, the operands and the header.
    pub fn args(&self) -> usize {
        self.step.given_words() - self.k
    }

    /// The state of a cell no call has been made on: all zero (`Class::kit`).
    pub fn vacant(&self) -> Vec<u64> {
        vec![0; self.k]
    }

    /// A call of operation `tag` with every other word zero.
    fn blank(&self, tag: &str) -> Result<Vec<u64>, ChainCellError> {
        let mut args = vec![0; self.args()];
        args[self.layout.slot("tag")?] = self.layout.slot(tag)? as u64;
        Ok(args)
    }

    fn put(&self, args: &mut [u64], name: &str, words: &[u64]) -> Result<(), ChainCellError> {
        for (slot, w) in self.layout.many(name, words.len())?.into_iter().zip(words) {
            *args.get_mut(slot).ok_or(ChainCellError::Shape)? = *w;
        }
        Ok(())
    }

    fn get(&self, words: &[u64], name: &str, n: usize, base: usize) -> Result<Vec<u64>, ChainCellError> {
        self.layout
            .many(name, n)?
            .into_iter()
            .map(|slot| slot.checked_sub(base).and_then(|i| words.get(i).copied()).ok_or(ChainCellError::Shape))
            .collect()
    }

    /// `n` call words named `name`.
    fn arg(&self, args: &[u64], name: &str, n: usize) -> Result<Vec<u64>, ChainCellError> {
        self.get(args, name, n, 0)
    }

    /// `n` state words named `state.{name}`.
    fn cell(&self, state: &[u64], name: &str, n: usize) -> Result<Vec<u64>, ChainCellError> {
        self.get(state, &format!("state.{name}"), n, self.nargs)
    }

    /// The call `args` on `state` with, for a block, the quotient hints written in recipe order
    /// (the work words among them), and then the hash ports' outputs.
    pub fn complete(&self, state: &[u64], args: &[u64]) -> Result<Vec<u64>, ChainCellError> {
        if state.len() != self.k || args.len() != self.args() {
            return Err(ChainCellError::Shape);
        }
        let mut given: Vec<u64> = state.iter().chain(args).copied().collect();
        if args[self.layout.slot("tag")?] == self.layout.slot("tag.block")? as u64 {
            self.recipe.fill(&mut given[self.k..self.k + self.nargs], state);
        }
        self.step.fill_hashes(&mut given).map_err(ChainCellError::Program)?;
        Ok(given.split_off(self.k))
    }

    /// Evaluate the call `args` on `state`: complete it, solve the program's trace with the
    /// registration's witness compiler and check the trace against the program's rows and ports.
    pub fn apply(&self, state: &[u64], args: &[u64]) -> Result<Applied, ChainCellError> {
        let args = self.complete(state, args)?;
        let given: Vec<u64> = state.iter().chain(&args).copied().collect();
        let p = self.step.program();
        let trace = self.step.witness(&given).map_err(ChainCellError::Program)?;
        if p.check(state, &trace).is_err() {
            return Err(ChainCellError::NoTurn);
        }
        let public = p.public_of(&trace);
        let why = *public.get(self.args()).ok_or(ChainCellError::Shape)?;
        Ok(Applied { args, public, after: p.state_of(&trace), why })
    }

    /// The image of the tip port on block hash `hash` and ledger digest `ledger`: the spine tip
    /// a chain whose last block is `hash` and whose ledger is `ledger` holds.
    pub fn spine_tip(&self, hash: &[u8; 32], ledger: &[u8; 50]) -> Result<[u8; 50], ChainCellError> {
        let mut args = self.blank("tag.block")?;
        self.put(&mut args, "block.domTip", &[self.layout.slot("const.domTip")? as u64])?;
        self.put(&mut args, "block.hash", &words32(hash))?;
        self.put(&mut args, "block.ledgerPost", &digest50_to_words(ledger))?;
        let args = self.complete(&self.vacant(), &args)?;
        Ok(bytes50(&self.arg(&args, "block.spineTip", 7)?))
    }

    /// The `open` call of `genesis`. Its spine tip is the tip port's image on the genesis parent
    /// and the genesis ledger.
    pub fn open_call(&self, g: &ChainGenesis) -> Result<Vec<u64>, ChainCellError> {
        let mut args = self.blank("tag.open")?;
        let r = &g.rules;
        let one = |args: &mut Vec<u64>, name: &str, v: u64| self.put(args, &format!("open.{name}"), &[v]);
        self.put(&mut args, "open.chainId", &words32(&g.chain_id))?;
        one(&mut args, "spacing", r.target_spacing_ms)?;
        one(&mut args, "halflife", r.halflife_ms)?;
        one(&mut args, "minTarget", r.min_target)?;
        one(&mut args, "maxTarget", r.max_target)?;
        one(&mut args, "gammaNum", r.gamma_num)?;
        one(&mut args, "gammaDen", r.gamma_den)?;
        one(&mut args, "emaWindow", r.ema_window)?;
        one(&mut args, "minBurnRef", r.min_burn_ref)?;
        one(&mut args, "safetyBps", r.safety_bps)?;
        one(&mut args, "genesisEra", g.genesis_era)?;
        one(&mut args, "eraLength", g.era_length)?;
        self.put(&mut args, "open.ledger", &digest50_to_words(&g.ledger))?;
        self.put(&mut args, "open.tip", &words32(&g.tip))?;
        one(&mut args, "time", g.time_ms)?;
        one(&mut args, "target", g.initial_target)?;
        self.put(&mut args, "open.cumWork", &[g.cum_work as u64, (g.cum_work >> 64) as u64])?;
        let tip = self.spine_tip(&g.tip, &g.ledger)?;
        self.put(&mut args, "open.spineTip", &digest50_to_words(&tip))?;
        Ok(args)
    }

    /// Open a vacant cell at `genesis`: the state after, or the refusal code.
    pub fn open(&self, g: &ChainGenesis) -> Result<(Applied, ChainWords), ChainCellError> {
        let applied = self.apply(&self.vacant(), &self.open_call(g)?)?;
        let words = ChainWords(applied.after.clone());
        Ok((applied, words))
    }

    /// The completed block call of a ticket and its ledger leaf: the quotient hints and the
    /// governed work words from the class's recipe, every port's domain word and output.
    pub fn block_call(
        &self,
        state: &ChainWords,
        ticket: &DpwtTicketStatement,
        ledger: &LedgerClaim,
    ) -> Result<Vec<u64>, ChainCellError> {
        let mut args = self.blank("tag.block")?;
        let t = &ticket.template;
        self.put(&mut args, "block.chainId", &words32(&ticket.chain_id))?;
        self.put(&mut args, "block.prev", &words32(&t.prev_hash))?;
        self.put(&mut args, "block.height", &[t.height])?;
        self.put(&mut args, "block.target", &[t.target])?;
        self.put(&mut args, "block.coinbase", &words32(&t.coinbase))?;
        self.put(&mut args, "block.txRoot", &words32(&t.tx_root))?;
        self.put(&mut args, "block.eta", &[ticket.eta])?;
        self.put(&mut args, "block.time", &[ticket.timestamp_ms])?;
        if let Some((job_id, payload)) = &ticket.job {
            self.put(&mut args, "block.useful", &[1])?;
            self.put(&mut args, "block.jobId", &[*job_id])?;
            self.put(&mut args, "block.payload", &words32(payload))?;
        }
        self.put(&mut args, "block.hash", &words32(&ticket.block_hash))?;
        self.put(&mut args, "block.registry", &words32(&ticket.registry))?;
        self.put(&mut args, "block.era", &[ticket.era])?;
        self.put_ledger(&mut args, ledger)?;
        self.complete(&state.0, &args)
    }

    fn put_ledger(&self, args: &mut [u64], ledger: &LedgerClaim) -> Result<(), ChainCellError> {
        self.put(args, "block.ledgerPre", &digest50_to_words(&ledger.pre))?;
        self.put(args, "block.ledgerPost", &digest50_to_words(&ledger.post))?;
        self.put(args, "block.preEra", &[ledger.pre_era])?;
        self.put(args, "block.regRoot", &words32(&ledger.registry))?;
        self.put(args, "block.fee", &[ledger.fee])?;
        self.put(args, "block.turnsRoot", &digest50_to_words(&ledger.turns_root))?;
        self.put(args, "block.postNftRoot", &digest50_to_words(&ledger.post_nft_root))?;
        for port in ["Content", "Sigma", "Bound", "Tip"] {
            let dom = self.layout.slot(&format!("const.dom{port}"))? as u64;
            self.put(args, &format!("block.dom{port}"), &[dom])?;
        }
        Ok(())
    }

    /// The work words of a block call.
    pub fn call_work(&self, args: &[u64]) -> Result<u128, ChainCellError> {
        let w = self.arg(args, "block.work", 2)?;
        Ok(u128::from(w[0]) | (u128::from(w[1]) << 64))
    }

    /// Write the ledger digest after the block into a block call: the ledger after holds the
    /// cumulative work the call's work adds, so it is known only once the work is.
    pub fn set_ledger_post(&self, args: &mut [u64], post: &[u8; 50]) -> Result<(), ChainCellError> {
        self.put(args, "block.ledgerPost", &digest50_to_words(post))
    }

    /// The template a ticket for the next block of `state` must be mined at: the chain's tip,
    /// count and required target, `coinbase`, and the transaction root that binds the block's
    /// content (turns root, post nullifier root, burned fee) directly for an idle ticket and
    /// through the job's sigma for a useful one (`ChainBlock.boundTx`), as the class's ports
    /// compute them.
    pub fn template(
        &self,
        state: &ChainWords,
        coinbase: &[u8; 32],
        job: Option<(u64, [u8; 32])>,
        turns_root: &[u8; 50],
        post_nft_root: &[u8; 50],
        fee: u64,
    ) -> Result<BlockTemplate, ChainCellError> {
        let prev = self.tip(state)?;
        let (height, target) = (self.count(state)?, self.required(state)?);
        let mut args = self.blank("tag.block")?;
        self.put(&mut args, "block.prev", &words32(&prev))?;
        self.put(&mut args, "block.height", &[height])?;
        self.put(&mut args, "block.target", &[target])?;
        self.put(&mut args, "block.coinbase", &words32(coinbase))?;
        if let Some((job_id, payload)) = &job {
            self.put(&mut args, "block.jobId", &[*job_id])?;
            self.put(&mut args, "block.payload", &words32(payload))?;
        }
        let claim = LedgerClaim {
            pre: [0; 50],
            post: [0; 50],
            pre_era: 0,
            registry: [0; 32],
            fee,
            turns_root: *turns_root,
            post_nft_root: *post_nft_root,
        };
        self.put_ledger(&mut args, &claim)?;
        let args = self.complete(&state.0, &args)?;
        let tx_root = bytes32(&self.arg(&args, if job.is_some() { "block.bound" } else { "block.content" }, 4)?);
        Ok(BlockTemplate { prev_hash: prev, height, target, coinbase: *coinbase, tx_root })
    }

    pub fn tip(&self, s: &ChainWords) -> Result<[u8; 32], ChainCellError> {
        Ok(bytes32(&self.cell(&s.0, "tip", 4)?))
    }

    /// Blocks applied: the next block's height.
    pub fn count(&self, s: &ChainWords) -> Result<u64, ChainCellError> {
        Ok(self.cell(&s.0, "count", 1)?[0])
    }

    pub fn tip_time(&self, s: &ChainWords) -> Result<u64, ChainCellError> {
        Ok(self.cell(&s.0, "tipTime", 1)?[0])
    }

    /// The target the next block must carry.
    pub fn required(&self, s: &ChainWords) -> Result<u64, ChainCellError> {
        Ok(self.cell(&s.0, "required", 1)?[0])
    }

    /// The era of the next block.
    pub fn era(&self, s: &ChainWords) -> Result<u64, ChainCellError> {
        Ok(self.cell(&s.0, "era", 1)?[0])
    }

    pub fn spacing(&self, s: &ChainWords) -> Result<u64, ChainCellError> {
        Ok(self.cell(&s.0, "spacing", 1)?[0])
    }

    pub fn cum_work(&self, s: &ChainWords) -> Result<u128, ChainCellError> {
        let w = self.cell(&s.0, "cumWork", 2)?;
        Ok(u128::from(w[0]) | (u128::from(w[1]) << 64))
    }

    pub fn ledger(&self, s: &ChainWords) -> Result<[u8; 50], ChainCellError> {
        Ok(bytes50(&self.cell(&s.0, "ledger", 7)?))
    }

    /// The spine tip the fork choice compares.
    pub fn spine_tip_of(&self, s: &ChainWords) -> Result<[u8; 50], ChainCellError> {
        Ok(bytes50(&self.cell(&s.0, "spineTip", 7)?))
    }

    /// Whether two chain states were opened with the same chain and rules: the words `open`
    /// writes that no block changes.
    pub fn same_rules(&self, a: &ChainWords, b: &ChainWords) -> Result<bool, ChainCellError> {
        for (name, n) in [
            ("opened", 1),
            ("chainId", 4),
            ("spacing", 1),
            ("halflife", 1),
            ("minTarget", 1),
            ("maxTarget", 1),
            ("gammaNum", 1),
            ("gammaDen", 1),
            ("emaWindow", 1),
            ("minBurnRef", 1),
            ("safetyBps", 1),
            ("genesisEra", 1),
            ("eraLength", 1),
            ("anchorTarget", 1),
        ] {
            if self.cell(&a.0, name, n)? != self.cell(&b.0, name, n)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The name of refusal code `why`.
    pub fn why_name(&self, why: u64) -> &str {
        self.layout
            .slots
            .iter()
            .find(|(name, code)| name.starts_with("why.") && **code as u64 == why)
            .map_or("unknown", |(name, _)| &name[4..])
    }
}

/// The state words of a chain cell.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ChainWords(pub Vec<u64>);
