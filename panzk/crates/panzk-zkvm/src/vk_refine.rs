// SPDX-License-Identifier: AGPL-3.0-or-later
//! The program and the circuit of a verifier-key refinement statement, and proofs of executions
//! with that circuit.
//!
//! Lean `PanZk.ZkLean.VkRefinement` states `VkAdmits (Claim.mk prog vk)`: the circuit `vk` accepts
//! `(input, output)` for some private wires exactly when the program `prog` returns `output` on
//! `input`. A receiver that has checked a hiding proof of that statement reads `prog` and `vk` off
//! its public words here ([`VkNames::decode_claim`]), compiles `vk` ([`compile_vk`]) and from then
//! on checks a proof about `vk` for every execution ([`CompiledVk::verify`]).
//!
//! The types [`Reg`] .. [`CircuitDesc`] are the Lean constructors one for one, with `u64` where Lean
//! has `Nat`.
//!
//! # The circuit that is proved
//!
//! [`compile_vk`] writes the gates as an `SLBC` circuit, which [`dsig_slab::slab_circuit`] proves in
//! its hiding mode. The rows are Lean gadgets (`Dsig.Compiler.SlabGadgets`,
//! `Dsig.Compiler.SlabCircuit`) on 64-bit words `w`, whose satisfaction is over the naturals:
//!
//! * a gate `a + b = c` is `addNoOverflowRows a b c`, two AND rows: `addNoOverflowRows_sat_iff` says
//!   they hold exactly when `(w a).toNat + (w b).toNat = (w c).toNat`;
//! * a gate `a * b = c` is the multiplication row `⟨a, b, c, zero⟩`: `SlabMul64Row.Sat` is
//!   `(w a).toNat * (w b).toNat = (w c).toNat + 2 ^ 64 * (w zero).toNat`, and `zero` is the word of
//!   the constant `0`;
//! * each constant of the gates is one word, shared by all rows and fixed by
//!   `SlabAndRow.eqLin (word i) (const n)` (`eqLin_sat_iff`);
//! * the pin between row `j` and row `j + 1` is one word, so the chaining is by identity; the first
//!   and the last pin are the public words. For `rows = 0` the row `eqLin` equates them;
//! * two or more circuit rows are one `UniformRowBlock`, whose meaning is its instances
//!   (`sat_iff_blocks`, `UniformRowBlock.sat_iff_unrolled`).
//!
//! So a satisfying word assignment, read as naturals, satisfies `CircuitSat`, and a satisfying
//! natural assignment whose values are all below `2^64` satisfies the words. An assignment with a
//! larger value has no counterpart: the compiled circuit is sound for every input and complete
//! where the wires fit ([`VkError::TooLarge`] otherwise). The writer from [`CircuitDesc`] to the
//! rows is this file; no Lean theorem is about it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use dsig_binfield::{BinZkProfile, Destination};
use dsig_field::rng::XofRng;
use dsig_slab::{LoadedSlabCircuit, SlabCircuitError, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};

use crate::bushel_host::{Digest50, digest50};
use crate::floor_checker::CodeTerm;

/// What a proof binds before the digests of its program and its circuit.
const CONTEXT: &[u8] = b"panzk-zkvm/vk-refine/v1";
/// The most words a compiled circuit may have.
const MAX_WORDS: u64 = 1 << 26;
/// The deepest nesting of expressions and commands that decodes.
const MAX_DEPTH: usize = 1024;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VkError {
    /// The `ZLNAMES` text is malformed or lacks a constructor.
    Names(&'static str),
    /// The code is not a closed term of the constructors of `Claim`.
    Term(&'static str),
    /// A value of the run or a wire does not fit in 64 bits.
    TooLarge,
    /// The circuit has more than 2^26 words.
    CircuitSize,
    /// The gate `gate` of row `row` does not hold (`None`: a circuit of no rows, and
    /// `input != output`).
    Violated(Option<(usize, usize)>),
    /// Propagation from the input and the output leaves a wire of row `row` open.
    Undetermined { row: usize },
    /// A witness of another circuit or for other public values.
    WitnessShape,
    Slab(SlabCircuitError),
}

impl std::fmt::Display for VkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}

impl std::error::Error for VkError {}

/* ---------------------------------- the Lean constructors ---------------------------------- */

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reg {
    R0,
    R1,
    R2,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Exp {
    Reg(Reg),
    Lit(u64),
    Add(Box<Exp>, Box<Exp>),
    Mul(Box<Exp>, Box<Exp>),
    /// Subtraction that stops at zero.
    Sub(Box<Exp>, Box<Exp>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Cmd {
    Skip,
    Set(Reg, Exp),
    Seq(Box<Cmd>, Box<Cmd>),
    /// The first command when `a <= b`, otherwise the second.
    IfLe(Exp, Exp, Box<Cmd>, Box<Cmd>),
    AssertLe(Exp, Exp),
    /// The body, as many times as the expression evaluates to on entry.
    Loop(Exp, Box<Cmd>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CanonProg {
    pub body: Cmd,
    pub out: Exp,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Wire {
    Inp,
    Out,
    Wit(u64),
    Lit(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Gate {
    /// `a * b = c`.
    Mul(Wire, Wire, Wire),
    /// `a + b = c`.
    Add(Wire, Wire, Wire),
}

/// `rows` chained copies of `gates`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CircuitDesc {
    pub rows: u64,
    pub gates: Vec<Gate>,
}

/* ------------------------------------ terms and names ------------------------------------ */

/// The constructors a claim is made of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctor {
    Zero,
    Succ,
    R0,
    R1,
    R2,
    ExpReg,
    ExpLit,
    ExpAdd,
    ExpMul,
    ExpSub,
    Skip,
    Set,
    Seq,
    IfLe,
    AssertLe,
    Loop,
    ProgMk,
    Inp,
    Out,
    Wit,
    WireLit,
    GateMul,
    GateAdd,
    Nil,
    Cons,
    CircuitMk,
    ClaimMk,
}

/// Every constructor in the order of [`Ctor`], its name (under [`NAMESPACE`] unless it is `Nat`'s)
/// and its number of arguments.
const CTORS: [(Ctor, &str, usize); 27] = [
    (Ctor::Zero, "Nat.zero", 0),
    (Ctor::Succ, "Nat.succ", 1),
    (Ctor::R0, "Reg.r0", 0),
    (Ctor::R1, "Reg.r1", 0),
    (Ctor::R2, "Reg.r2", 0),
    (Ctor::ExpReg, "Exp.reg", 1),
    (Ctor::ExpLit, "Exp.lit", 1),
    (Ctor::ExpAdd, "Exp.add", 2),
    (Ctor::ExpMul, "Exp.mul", 2),
    (Ctor::ExpSub, "Exp.sub", 2),
    (Ctor::Skip, "Cmd.skip", 0),
    (Ctor::Set, "Cmd.set", 2),
    (Ctor::Seq, "Cmd.seq", 2),
    (Ctor::IfLe, "Cmd.ifLe", 4),
    (Ctor::AssertLe, "Cmd.assertLe", 2),
    (Ctor::Loop, "Cmd.loop", 2),
    (Ctor::ProgMk, "CanonProg.mk", 2),
    (Ctor::Inp, "Wire.inp", 0),
    (Ctor::Out, "Wire.out", 0),
    (Ctor::Wit, "Wire.wit", 1),
    (Ctor::WireLit, "Wire.lit", 1),
    (Ctor::GateMul, "Gate.mul", 3),
    (Ctor::GateAdd, "Gate.add", 3),
    (Ctor::Nil, "Gates.nil", 0),
    (Ctor::Cons, "Gates.cons", 2),
    (Ctor::CircuitMk, "CircuitDesc.mk", 2),
    (Ctor::ClaimMk, "Claim.mk", 2),
];

const NAMESPACE: &str = "PanZk.ZkLean.VkRefinement.";
const BITS: &str = "PanZk.ZkLean.VaultFloor.";

/// The ids of an interface's constants by name, from its `ZLNAMES` text.
pub(crate) fn zlnames(text: &str) -> Result<BTreeMap<&str, u64>, VkError> {
    let mut lines = text.lines();
    if lines.next() != Some("ZLNAMES 1") {
        return Err(VkError::Names("header"));
    }
    let count: usize = lines.next().and_then(|l| l.parse().ok()).ok_or(VkError::Names("count"))?;
    let (mut by_name, mut seen) = (BTreeMap::new(), BTreeSet::new());
    for line in lines {
        let (name, id) = line.rsplit_once(' ').ok_or(VkError::Names("line"))?;
        let id: u64 = id.parse().map_err(|_| VkError::Names("id"))?;
        if by_name.insert(name, id).is_some() || !seen.insert(id) {
            return Err(VkError::Names("a name or an id twice"));
        }
    }
    if by_name.len() != count {
        return Err(VkError::Names("count"));
    }
    Ok(by_name)
}

/// The ZkLean ids of the constructors of a claim, from the `ZLNAMES` text of an interface.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VkNames {
    /// `None`: the interface does not have the constructor.
    ids: [Option<u64>; CTORS.len()],
    /// How the interface writes a number by its bits (Lean `VaultFloor.num`): the number of them, none, a zero and the rest, a one and the
    /// rest. `None`: its numbers are the kernel's numerals.
    bits: Option<[u64; 4]>,
}

impl VkNames {
    /// Read `ZLNAMES` v1: the line `ZLNAMES 1`, the number of constants, then `<name> <id>` a line.
    pub fn parse(text: &str) -> Result<Self, VkError> {
        Self::read(text, |_| true)
    }

    /// The same for an interface about circuits, which need not have a program's constructors.
    pub fn parse_circuits(text: &str) -> Result<Self, VkError> {
        Self::read(text, |c| {
            use Ctor::*;
            matches!(c, Zero | Succ | Inp | Out | Wit | WireLit | GateMul | GateAdd | Nil | Cons | CircuitMk)
        })
    }

    fn read(text: &str, needed: impl Fn(Ctor) -> bool) -> Result<Self, VkError> {
        let by_name = zlnames(text)?;
        let mut ids = [None; CTORS.len()];
        for (slot, (ctor, name, _)) in ids.iter_mut().zip(CTORS) {
            let id = if name.starts_with("Nat.") { by_name.get(name) } else { by_name.get(format!("{NAMESPACE}{name}").as_str()) };
            if id.is_none() && needed(ctor) {
                return Err(VkError::Names("a constructor is missing"));
            }
            *slot = id.copied();
        }
        let bits = ["num", "Bits.nil", "Bits.b0", "Bits.b1"].map(|n| by_name.get(format!("{BITS}{n}").as_str()).copied());
        let bits = bits.iter().all(Option::is_some).then(|| bits.map(|i| i.expect("all are there")));
        Ok(Self { ids, bits })
    }

    /// The ids of the constructors of a circuit: `Nat`'s two, the wires, the gates, the list of gates, the circuit.
    pub fn circuit_ids(&self) -> Option<[u64; 11]> {
        use Ctor::*;
        let of = [Zero, Succ, Inp, Out, Wit, WireLit, GateMul, GateAdd, Nil, Cons, CircuitMk].map(|c| self.ids[c as usize]);
        of.iter().all(Option::is_some).then(|| of.map(|i| i.expect("all are there")))
    }

    /// The ids by which it writes a number: the number of its bits, and the bits.
    pub fn bit_ids(&self) -> Option<[u64; 4]> {
        self.bits
    }

    /// The constructor at the head of `t` and all its arguments.
    fn ctor<'t>(&self, t: &'t CodeTerm) -> Result<(Ctor, Vec<&'t CodeTerm>), VkError> {
        let (head, args) = t.spine();
        let CodeTerm::Const(id, levels) = head else { return Err(VkError::Term("head")) };
        if !levels.is_empty() {
            return Err(VkError::Term("universe levels"));
        }
        let k = self.ids.iter().position(|i| *i == Some(*id)).ok_or(VkError::Term("a constant that is no constructor of a claim"))?;
        let (ctor, _, arity) = CTORS[k];
        if args.len() != arity {
            return Err(VkError::Term("arity"));
        }
        Ok((ctor, args))
    }

    /// The code `Claim.mk prog vk` of a statement.
    pub fn decode_claim(&self, t: &CodeTerm) -> Result<(CanonProg, CircuitDesc), VkError> {
        match self.ctor(t)? {
            (Ctor::ClaimMk, a) => Ok((self.prog(a[0])?, self.circuit(a[1])?)),
            _ => Err(VkError::Term("a claim")),
        }
    }

    /// A number: by its bits, the last of them a one, where the interface has them, and otherwise a numeral.
    pub fn nat(&self, t: &CodeTerm) -> Result<u64, VkError> {
        let Some([num, nil, b0, b1]) = self.bits else { return self.index(t) };
        let is = |t: &CodeTerm, c: u64| matches!(t, CodeTerm::Const(id, us) if *id == c && us.is_empty());
        let CodeTerm::App(f, bits) = t else { return Err(VkError::Term("a number")) };
        let (mut t, mut n, mut last, mut at) = (&**bits, 0, true, 0);
        if !is(f, num) {
            return Err(VkError::Term("a number"));
        }
        while let CodeTerm::App(f, a) = t {
            last = is(f, b1);
            if at == 64 || !last && !is(f, b0) {
                return Err(VkError::Term("the bits of a number"));
            }
            n |= (last as u64) << at;
            (t, at) = (a, at + 1);
        }
        if is(t, nil) && last { Ok(n) } else { Err(VkError::Term("the bits of a number")) }
    }

    /// A numeral.
    fn index(&self, mut t: &CodeTerm) -> Result<u64, VkError> {
        let is = |t: &CodeTerm, c: Ctor| matches!(t, CodeTerm::Const(id, us) if Some(*id) == self.ids[c as usize] && us.is_empty());
        let mut n = 0;
        while let CodeTerm::App(f, a) = t {
            if !is(f, Ctor::Succ) {
                return Err(VkError::Term("a numeral"));
            }
            n += 1;
            t = a;
        }
        if is(t, Ctor::Zero) { Ok(n) } else { Err(VkError::Term("a numeral")) }
    }

    fn reg(&self, t: &CodeTerm) -> Result<Reg, VkError> {
        match self.ctor(t)?.0 {
            Ctor::R0 => Ok(Reg::R0),
            Ctor::R1 => Ok(Reg::R1),
            Ctor::R2 => Ok(Reg::R2),
            _ => Err(VkError::Term("a register")),
        }
    }

    fn exp(&self, t: &CodeTerm, depth: usize) -> Result<Exp, VkError> {
        let deeper = depth.checked_sub(1).ok_or(VkError::Term("nesting"))?;
        let (c, a) = self.ctor(t)?;
        let sub = |i: usize| self.exp(a[i], deeper).map(Box::new);
        Ok(match c {
            Ctor::ExpReg => Exp::Reg(self.reg(a[0])?),
            Ctor::ExpLit => Exp::Lit(self.nat(a[0])?),
            Ctor::ExpAdd => Exp::Add(sub(0)?, sub(1)?),
            Ctor::ExpMul => Exp::Mul(sub(0)?, sub(1)?),
            Ctor::ExpSub => Exp::Sub(sub(0)?, sub(1)?),
            _ => return Err(VkError::Term("an expression")),
        })
    }

    fn cmd(&self, t: &CodeTerm, depth: usize) -> Result<Cmd, VkError> {
        let deeper = depth.checked_sub(1).ok_or(VkError::Term("nesting"))?;
        let (c, a) = self.ctor(t)?;
        let exp = |i: usize| self.exp(a[i], deeper);
        let cmd = |i: usize| self.cmd(a[i], deeper).map(Box::new);
        Ok(match c {
            Ctor::Skip => Cmd::Skip,
            Ctor::Set => Cmd::Set(self.reg(a[0])?, exp(1)?),
            Ctor::Seq => Cmd::Seq(cmd(0)?, cmd(1)?),
            Ctor::IfLe => Cmd::IfLe(exp(0)?, exp(1)?, cmd(2)?, cmd(3)?),
            Ctor::AssertLe => Cmd::AssertLe(exp(0)?, exp(1)?),
            Ctor::Loop => Cmd::Loop(exp(0)?, cmd(1)?),
            _ => return Err(VkError::Term("a command")),
        })
    }

    fn prog(&self, t: &CodeTerm) -> Result<CanonProg, VkError> {
        match self.ctor(t)? {
            (Ctor::ProgMk, a) => Ok(CanonProg { body: self.cmd(a[0], MAX_DEPTH)?, out: self.exp(a[1], MAX_DEPTH)? }),
            _ => Err(VkError::Term("a program")),
        }
    }

    fn wire(&self, t: &CodeTerm) -> Result<Wire, VkError> {
        let (c, a) = self.ctor(t)?;
        Ok(match c {
            Ctor::Inp => Wire::Inp,
            Ctor::Out => Wire::Out,
            Ctor::Wit => Wire::Wit(self.index(a[0])?),
            Ctor::WireLit => Wire::Lit(self.nat(a[0])?),
            _ => return Err(VkError::Term("a wire")),
        })
    }

    /// A term `CircuitDesc.mk rows gates`.
    pub fn circuit(&self, t: &CodeTerm) -> Result<CircuitDesc, VkError> {
        let (Ctor::CircuitMk, a) = self.ctor(t)? else { return Err(VkError::Term("a circuit")) };
        let (rows, mut rest, mut gates) = (self.nat(a[0])?, a[1], Vec::new());
        loop {
            match self.ctor(rest)? {
                (Ctor::Nil, _) => return Ok(CircuitDesc { rows, gates }),
                (Ctor::Cons, a) => {
                    let (c, w) = self.ctor(a[0])?;
                    gates.push(match c {
                        Ctor::GateMul => Gate::Mul(self.wire(w[0])?, self.wire(w[1])?, self.wire(w[2])?),
                        Ctor::GateAdd => Gate::Add(self.wire(w[0])?, self.wire(w[1])?, self.wire(w[2])?),
                        _ => return Err(VkError::Term("a gate")),
                    });
                    rest = a[1];
                }
                _ => return Err(VkError::Term("a gate list")),
            }
        }
    }

    fn mk(&self, c: Ctor, args: impl IntoIterator<Item = CodeTerm>) -> CodeTerm {
        let id = self.ids[c as usize].expect("a constructor of the interface");
        args.into_iter().fold(CodeTerm::Const(id, vec![]), |f, a| CodeTerm::App(Box::new(f), Box::new(a)))
    }

    /// The code `Claim.mk prog vk`. Where numbers are numerals, a constant `n` makes a term `n` deep.
    pub fn encode_claim(&self, prog: &CanonProg, vk: &CircuitDesc) -> CodeTerm {
        let prog = self.mk(Ctor::ProgMk, [self.encode_cmd(&prog.body), self.encode_exp(&prog.out)]);
        self.mk(Ctor::ClaimMk, [prog, self.encode_circuit(vk)])
    }

    pub fn encode_nat(&self, n: u64) -> CodeTerm {
        let Some([num, nil, b0, b1]) = self.bits else { return self.encode_index(n) };
        let of = |c: u64, a: CodeTerm| CodeTerm::App(Box::new(CodeTerm::Const(c, vec![])), Box::new(a));
        let bits = (0..64 - n.leading_zeros()).rev().fold(CodeTerm::Const(nil, vec![]), |t, i| of(if n >> i & 1 == 1 { b1 } else { b0 }, t));
        of(num, bits)
    }

    fn encode_index(&self, n: u64) -> CodeTerm {
        (0..n).fold(self.mk(Ctor::Zero, []), |t, _| self.mk(Ctor::Succ, [t]))
    }

    fn encode_reg(&self, r: Reg) -> CodeTerm {
        self.mk([Ctor::R0, Ctor::R1, Ctor::R2][r as usize], [])
    }

    fn encode_exp(&self, e: &Exp) -> CodeTerm {
        let two = |c, a: &Exp, b: &Exp| self.mk(c, [self.encode_exp(a), self.encode_exp(b)]);
        match e {
            Exp::Reg(r) => self.mk(Ctor::ExpReg, [self.encode_reg(*r)]),
            Exp::Lit(n) => self.mk(Ctor::ExpLit, [self.encode_nat(*n)]),
            Exp::Add(a, b) => two(Ctor::ExpAdd, a, b),
            Exp::Mul(a, b) => two(Ctor::ExpMul, a, b),
            Exp::Sub(a, b) => two(Ctor::ExpSub, a, b),
        }
    }

    fn encode_cmd(&self, c: &Cmd) -> CodeTerm {
        let (exp, cmd) = (|e: &Exp| self.encode_exp(e), |c: &Cmd| self.encode_cmd(c));
        match c {
            Cmd::Skip => self.mk(Ctor::Skip, []),
            Cmd::Set(r, e) => self.mk(Ctor::Set, [self.encode_reg(*r), exp(e)]),
            Cmd::Seq(c, d) => self.mk(Ctor::Seq, [cmd(c), cmd(d)]),
            Cmd::IfLe(a, b, c, d) => self.mk(Ctor::IfLe, [exp(a), exp(b), cmd(c), cmd(d)]),
            Cmd::AssertLe(a, b) => self.mk(Ctor::AssertLe, [exp(a), exp(b)]),
            Cmd::Loop(n, body) => self.mk(Ctor::Loop, [exp(n), cmd(body)]),
        }
    }

    pub fn encode_circuit(&self, vk: &CircuitDesc) -> CodeTerm {
        let wire = |w: Wire| match w {
            Wire::Inp => self.mk(Ctor::Inp, []),
            Wire::Out => self.mk(Ctor::Out, []),
            Wire::Wit(i) => self.mk(Ctor::Wit, [self.encode_index(i)]),
            Wire::Lit(n) => self.mk(Ctor::WireLit, [self.encode_nat(n)]),
        };
        let gates = vk.gates.iter().rev().fold(self.mk(Ctor::Nil, []), |rest, g| {
            let c = if g.is_mul() { Ctor::GateMul } else { Ctor::GateAdd };
            self.mk(Ctor::Cons, [self.mk(c, g.wires().map(wire)), rest])
        });
        self.mk(Ctor::CircuitMk, [self.encode_nat(vk.rows), gates])
    }
}

/* ------------------------------------- the program ------------------------------------- */

/// A run of a canonical program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Run {
    /// `None`: an assertion failed.
    pub output: Option<u64>,
    /// How many times a loop body was entered, nested loops included.
    pub steps: u64,
}

impl CanonProg {
    /// Lean `ExecCanon` with the work it took. An intermediate value of `2^64` or more is
    /// [`VkError::TooLarge`].
    pub fn run(&self, input: u64) -> Result<Run, VkError> {
        let (mut regs, mut steps) = ([input, 0, 0], 0);
        let output = if self.body.exec(&mut regs, &mut steps)? { Some(self.out.eval(&regs)?) } else { None };
        Ok(Run { output, steps })
    }

    /// The loop bodies the run on `input` enters.
    pub fn step_count(&self, input: u64) -> Result<u64, VkError> {
        self.run(input).map(|r| r.steps)
    }

    /// The program term as a prefix code, independent of the constants' ids.
    pub fn code(&self) -> Vec<u8> {
        let mut b = Vec::new();
        self.body.bytes(&mut b);
        self.out.bytes(&mut b);
        b
    }

    /// The digest of [`Self::code`].
    pub fn digest(&self) -> Digest50 {
        digest50(b"panzk.vk-refine.program", &[&self.code()])
    }
}

/// Lean `ExecCanon prog input` on machine words ([`CanonProg::run`]).
pub fn exec_canon(prog: &CanonProg, input: u64) -> Result<Option<u64>, VkError> {
    prog.run(input).map(|r| r.output)
}

impl Exp {
    fn eval(&self, regs: &[u64; 3]) -> Result<u64, VkError> {
        Ok(match self {
            Exp::Reg(r) => regs[*r as usize],
            Exp::Lit(n) => *n,
            Exp::Add(a, b) => a.eval(regs)?.checked_add(b.eval(regs)?).ok_or(VkError::TooLarge)?,
            Exp::Mul(a, b) => a.eval(regs)?.checked_mul(b.eval(regs)?).ok_or(VkError::TooLarge)?,
            Exp::Sub(a, b) => a.eval(regs)?.saturating_sub(b.eval(regs)?),
        })
    }

    /// A prefix code: a tag, then the parts.
    fn bytes(&self, out: &mut Vec<u8>) {
        let (tag, a, b) = match self {
            Exp::Reg(r) => return out.extend([0, *r as u8]),
            Exp::Lit(n) => {
                out.push(1);
                return out.extend(n.to_le_bytes());
            }
            Exp::Add(a, b) => (2, a, b),
            Exp::Mul(a, b) => (3, a, b),
            Exp::Sub(a, b) => (4, a, b),
        };
        out.push(tag);
        a.bytes(out);
        b.bytes(out);
    }
}

impl Cmd {
    /// Run on `regs`; `false` when an assertion failed.
    fn exec(&self, regs: &mut [u64; 3], steps: &mut u64) -> Result<bool, VkError> {
        match self {
            Cmd::Skip => Ok(true),
            Cmd::Set(r, e) => {
                regs[*r as usize] = e.eval(regs)?;
                Ok(true)
            }
            Cmd::Seq(c, d) => Ok(c.exec(regs, steps)? && d.exec(regs, steps)?),
            Cmd::IfLe(a, b, c, d) => {
                let taken = if a.eval(regs)? <= b.eval(regs)? { c } else { d };
                taken.exec(regs, steps)
            }
            Cmd::AssertLe(a, b) => Ok(a.eval(regs)? <= b.eval(regs)?),
            Cmd::Loop(n, body) => {
                for _ in 0..n.eval(regs)? {
                    *steps += 1;
                    if !body.exec(regs, steps)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
        }
    }

    fn bytes(&self, out: &mut Vec<u8>) {
        match self {
            Cmd::Skip => out.push(0),
            Cmd::Set(r, e) => {
                out.extend([1, *r as u8]);
                e.bytes(out);
            }
            Cmd::Seq(c, d) => {
                out.push(2);
                c.bytes(out);
                d.bytes(out);
            }
            Cmd::IfLe(a, b, c, d) => {
                out.push(3);
                a.bytes(out);
                b.bytes(out);
                c.bytes(out);
                d.bytes(out);
            }
            Cmd::AssertLe(a, b) => {
                out.push(4);
                a.bytes(out);
                b.bytes(out);
            }
            Cmd::Loop(n, body) => {
                out.push(5);
                n.bytes(out);
                body.bytes(out);
            }
        }
    }
}

/* ------------------------------------- the circuit ------------------------------------- */

impl Gate {
    pub fn is_mul(self) -> bool {
        matches!(self, Gate::Mul(..))
    }

    /// The wires `[a, b, c]`.
    pub fn wires(self) -> [Wire; 3] {
        match self {
            Gate::Mul(a, b, c) | Gate::Add(a, b, c) => [a, b, c],
        }
    }
}

/// What a circuit costs its prover, in the rows the word-circuit prover counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VkCost {
    pub rows: u64,
    pub gates_per_row: u64,
    /// Multiplication gates of all rows, each one 64-bit multiplication row.
    pub mul_gates: u64,
    /// Addition gates of all rows, each two AND rows.
    pub add_gates: u64,
    /// Private wires of all rows (the wires the gates name).
    pub private_wires: u64,
    /// AND rows: the additions' and one per constant.
    pub and_rows: u64,
    /// 64-bit words of the assignment: pins, constants and private wires.
    pub words: u64,
}

impl VkCost {
    /// AND rows and multiplication rows together.
    pub fn constraints(&self) -> u64 {
        self.and_rows.saturating_add(self.mul_gates)
    }
}

/// The private wires and the constants the gates name, ascending.
struct Named {
    wits: Vec<u64>,
    lits: Vec<u64>,
}

/// A wire of a row, its private wire by position in [`Named::wits`].
#[derive(Clone, Copy)]
enum Slot {
    Inp,
    Out,
    Wit(usize),
    Lit(u64),
}

impl CircuitDesc {
    fn named(&self) -> Named {
        let (mut wits, mut lits) = (BTreeSet::new(), BTreeSet::new());
        for w in self.gates.iter().flat_map(|g| g.wires()) {
            match w {
                Wire::Wit(i) => _ = wits.insert(i),
                Wire::Lit(n) => _ = lits.insert(n),
                Wire::Inp | Wire::Out => {}
            }
        }
        // The high half of every product; and a circuit of no gates still has one row to prove.
        if self.rows > 0 && (self.gates.is_empty() || self.gates.iter().any(|g| g.is_mul())) {
            lits.insert(0);
        }
        if self.rows == 0 {
            (wits, lits) = Default::default();
        }
        Named { wits: wits.into_iter().collect(), lits: lits.into_iter().collect() }
    }

    /// The gates of a row (`true`: a multiplication); a circuit of no rows has none.
    fn slots(&self, named: &Named) -> Vec<(bool, [Slot; 3])> {
        if self.rows == 0 {
            return Vec::new();
        }
        let slot = |w| match w {
            Wire::Inp => Slot::Inp,
            Wire::Out => Slot::Out,
            Wire::Wit(i) => Slot::Wit(named.wits.binary_search(&i).expect("a named wire")),
            Wire::Lit(n) => Slot::Lit(n),
        };
        self.gates.iter().map(|g| (g.is_mul(), g.wires().map(slot))).collect()
    }

    pub fn cost(&self) -> VkCost {
        let named = self.named();
        let (wits, lits) = (named.wits.len() as u64, named.lits.len() as u64);
        let muls = self.gates.iter().filter(|g| g.is_mul()).count() as u64;
        let gates_per_row = self.gates.len() as u64;
        let add_gates = self.rows.saturating_mul(gates_per_row - muls);
        let private_wires = self.rows.saturating_mul(wits);
        VkCost {
            rows: self.rows,
            gates_per_row,
            mul_gates: self.rows.saturating_mul(muls),
            add_gates,
            private_wires,
            and_rows: add_gates.saturating_mul(2).saturating_add(if self.rows == 0 { 1 } else { lits }),
            words: self.rows.max(1).saturating_add(1).saturating_add(lits).saturating_add(private_wires),
        }
    }

    /// [`Self::cost`] of a circuit small enough to assign and to compile.
    fn bounded(&self) -> Result<VkCost, VkError> {
        let c = self.cost();
        if c.words > MAX_WORDS || c.constraints() > MAX_WORDS { Err(VkError::CircuitSize) } else { Ok(c) }
    }

    /// The circuit term as bytes, independent of the constants' ids: the rows, then each gate, whether it multiplies and its wires.
    pub fn code(&self) -> Vec<u8> {
        let mut b = self.rows.to_le_bytes().to_vec();
        for g in &self.gates {
            b.push(g.is_mul() as u8);
            for w in g.wires() {
                let (tag, n) = match w {
                    Wire::Inp => (0, 0),
                    Wire::Out => (1, 0),
                    Wire::Wit(i) => (2, i),
                    Wire::Lit(n) => (3, n),
                };
                b.push(tag);
                b.extend(n.to_le_bytes());
            }
        }
        b
    }

    /// The circuit whose [`Self::code`] is `b`.
    pub fn from_code(b: &[u8]) -> Option<Self> {
        let (rows, gates) = b.split_first_chunk()?;
        let n = |b: &[u8]| Some(u64::from_le_bytes(b.try_into().ok()?));
        let wire = |w: &[u8]| {
            Some(match (w[0], n(&w[1..])?) {
                (0, 0) => Wire::Inp,
                (1, 0) => Wire::Out,
                (2, i) => Wire::Wit(i),
                (3, n) => Wire::Lit(n),
                _ => return None,
            })
        };
        let (gates, rest) = gates.as_chunks::<28>();
        let gate = |g: &[u8; 28]| {
            let of = (wire(&g[1..10])?, wire(&g[10..19])?, wire(&g[19..])?);
            match g[0] {
                0 => Some(Gate::Add(of.0, of.1, of.2)),
                1 => Some(Gate::Mul(of.0, of.1, of.2)),
                _ => None,
            }
        };
        rest.is_empty().then(|| Some(CircuitDesc { rows: u64::from_le_bytes(*rows), gates: gates.iter().map(gate).collect::<Option<_>>()? }))?
    }

    /// The digest of [`Self::code`].
    pub fn digest(&self) -> Digest50 {
        digest50(b"panzk.vk-refine.circuit", &[&self.code()])
    }

    /// The wires of `w` for a verifier that evaluates the gates itself (`dsig_solana_wire::vault_floor::satisfied`): how many private
    /// wires a row has, up to the last one named, then row by row those and the row's output.
    pub fn wires_of(&self, w: &Witness) -> Result<Vec<u8>, VkError> {
        let named = self.named().wits;
        let m = named.last().map_or(0, |i| i + 1);
        let (Ok(m), true) = (u8::try_from(m), w.wits.len() as u64 == self.rows * named.len() as u64 && w.pins.len() as u64 == self.rows + 1) else {
            return Err(VkError::WitnessShape);
        };
        let mut out = vec![m];
        for j in 0..self.rows as usize {
            let of = &w.wits[j * named.len()..][..named.len()];
            let all = (0..u64::from(m)).map(|i| named.binary_search(&i).map_or(0, |k| of[k]));
            out.extend(all.chain([w.pins[j + 1]]).flat_map(u64::to_le_bytes));
        }
        Ok(out)
    }

    /// The assignment with the given pins (`rows + 1` of them, the input first and the output
    /// last) and private wires `wit(row, i)`, as in Lean `CircuitSat`. Nothing is checked but the
    /// number of pins: see [`Self::check`].
    pub fn assign(&self, pins: Vec<u64>, wit: impl Fn(u64, u64) -> u64) -> Result<Witness, VkError> {
        self.bounded()?;
        if pins.len() as u64 != self.rows + 1 {
            return Err(VkError::WitnessShape);
        }
        let wits = self.named().wits;
        Ok(Witness { pins, wits: (0..self.rows).flat_map(|j| wits.iter().map(move |&i| (j, i))).map(|(j, i)| wit(j, i)).collect() })
    }

    /// Whether `w` satisfies every gate over the naturals, from `input` to `output`.
    pub fn check(&self, input: u64, output: u64, w: &Witness) -> Result<(), VkError> {
        let named = self.named();
        let m = named.wits.len();
        if self.rows.checked_add(1) != Some(w.pins.len() as u64) || w.wits.len() as u64 != self.rows * m as u64 || w.pins[0] != input {
            return Err(VkError::WitnessShape);
        }
        if w.pins[w.pins.len() - 1] != output {
            return Err(if self.rows == 0 { VkError::Violated(None) } else { VkError::WitnessShape });
        }
        let slots = self.slots(&named);
        for j in 0..w.pins.len() - 1 {
            for (g, (mul, wires)) in slots.iter().enumerate() {
                let [a, b, c] = wires.map(|s| {
                    u128::from(match s {
                        Slot::Inp => w.pins[j],
                        Slot::Out => w.pins[j + 1],
                        Slot::Wit(k) => w.wits[j * m + k],
                        Slot::Lit(n) => n,
                    })
                });
                if (if *mul { a * b } else { a + b }) != c {
                    return Err(VkError::Violated(Some((j, g))));
                }
            }
        }
        Ok(())
    }

    /// Whether [`Self::solve`] finds the wires of every update there is: for all `input` and `output` below `2^64` between which the gates hold for some
    /// numbers, those numbers are the ones that it finds, and each is below `2^64`.
    ///
    /// Lean's `Accepts` says that there are wires. A product of two private wires that is a constant has them if the constant has the factors, and the ends do
    /// not say which; a constant product past `2^64` has one that no word holds. So this looks at one row with its input known, whatever it is: a gate
    /// fixes its third wire from two, by a sum, a difference, a product or a quotient by a number that is not zero, and each wire keeps the bounds that follow. It
    /// refuses circuits that `solve` would manage for the updates that somebody makes. It says yes of none that it would not, nor of one whose wires have
    /// numbers past those that [`Self::wires_of`] writes.
    ///
    /// The computation is Lean's `PanZk.ZkLean.DirectCircuit.direct`, and `direct_wires` is the theorem that its wires are there and are words. This also
    /// refuses what [`Self::bounded`] does and a private wire of 255 or more, which the wire format has no place for.
    pub fn is_direct(&self) -> bool {
        if self.bounded().is_err() || self.named().wits.last().is_some_and(|i| *i >= u8::MAX.into()) {
            return false;
        }
        if self.rows == 0 {
            return true;
        }
        const WORD: u128 = u64::MAX as u128;
        let named = self.named();
        let slots = self.slots(&named);
        // Every pin is at most the last one if no row goes down: `input + x = output` says so.
        let rises = self.gates.iter().any(|g| matches!(g, Gate::Add(Wire::Inp, _, Wire::Out) | Gate::Add(_, Wire::Inp, Wire::Out)));
        if self.rows > 1 && !rises {
            return false;
        }
        // `c - a`, with no number in between if `c` is always the smaller.
        let less = |c: (u128, u128), a: (u128, u128)| c.1.checked_sub(a.0).map_or((1, 0), |most| (c.0.saturating_sub(a.1), most));
        // Of each wire, the least and the most that it can be, once it is known.
        let mut out = (self.rows == 1).then_some((0, WORD));
        let mut wits: Vec<Option<(u128, u128)>> = vec![None; named.wits.len()];
        let mut changed = true;
        while changed {
            changed = false;
            for (mul, wires) in &slots {
                let known = wires.map(|s| match s {
                    Slot::Inp => Some((0, WORD)),
                    Slot::Out => out,
                    Slot::Wit(k) => wits[k],
                    Slot::Lit(n) => Some((n.into(), n.into())),
                });
                let (at, found) = match (known, mul) {
                    ([Some(a), Some(b), None], false) => (2, Some((a.0 + b.0, a.1 + b.1))),
                    ([Some(a), Some(b), None], true) => (2, Some((a.0 * b.0, a.1 * b.1))),
                    ([Some(a), None, Some(c)], false) => (1, Some(less(c, a))),
                    ([None, Some(b), Some(c)], false) => (0, Some(less(c, b))),
                    ([Some(a), None, Some(c)], true) => (1, (a.0 > 0).then(|| (c.0.div_ceil(a.1), c.1 / a.0))),
                    ([None, Some(b), Some(c)], true) => (0, (b.0 > 0).then(|| (c.0.div_ceil(b.1), c.1 / b.0))),
                    _ => continue,
                };
                let Some((least, most)) = found else { continue };
                // Two gates that no number satisfies together: there is no update.
                if least > most || matches!(wires[at], Slot::Out) && least > WORD {
                    return false;
                }
                match wires[at] {
                    Slot::Out => out = Some((least, most.min(WORD))),
                    Slot::Wit(k) if most <= WORD => wits[k] = Some((least, most)),
                    // It is a word if another gate says so.
                    _ => continue,
                }
                changed = true;
            }
        }
        out.is_some() && wits.iter().all(Option::is_some)
    }

    /// The assignment that `(input, output)` forces: a gate with enough known wires fixes the
    /// others, and a pin is shared by its two rows. A gate that cannot hold is
    /// [`VkError::Violated`], a wire no gate fixes [`VkError::Undetermined`], and a wire forced to
    /// `2^64` or more [`VkError::TooLarge`].
    pub fn solve(&self, input: u64, output: u64) -> Result<Witness, VkError> {
        self.bounded()?;
        if self.rows == 0 {
            let w = Witness { pins: vec![input], wits: vec![] };
            return self.check(input, output, &w).map(|()| w);
        }
        let named = self.named();
        let (rows, m, slots) = (self.rows as usize, named.wits.len(), self.slots(&named));
        let mut pins = vec![None; rows + 1];
        (pins[0], pins[rows]) = (Some(input), Some(output));
        let mut wits: Vec<Option<u64>> = vec![None; rows * m];
        let (mut queue, mut queued): (VecDeque<usize>, _) = ((0..rows).collect(), vec![true; rows]);
        while let Some(j) = queue.pop_front() {
            queued[j] = false;
            let mut changed = true;
            while changed {
                changed = false;
                for (g, (mul, wires)) in slots.iter().enumerate() {
                    let known = wires.map(|s| match s {
                        Slot::Inp => pins[j],
                        Slot::Out => pins[j + 1],
                        Slot::Wit(k) => wits[j * m + k],
                        Slot::Lit(n) => Some(n),
                    });
                    let forced = force(*mul, known).map_err(|e| e.at(j, g))?;
                    for ((s, old), new) in wires.iter().zip(known).zip(forced) {
                        let (None, Some(v)) = (old, new) else { continue };
                        let (cell, neighbour) = match *s {
                            Slot::Inp => (&mut pins[j], j.checked_sub(1)),
                            Slot::Out => (&mut pins[j + 1], Some(j + 1).filter(|&n| n < rows)),
                            Slot::Wit(k) => (&mut wits[j * m + k], None),
                            Slot::Lit(_) => unreachable!("a constant is known"),
                        };
                        // Two places of this gate may be one wire.
                        if cell.is_some_and(|x| x != v) {
                            return Err(VkError::Violated(Some((j, g))));
                        }
                        *cell = Some(v);
                        changed = true;
                        if let Some(n) = neighbour.filter(|&n| !queued[n]) {
                            queued[n] = true;
                            queue.push_back(n);
                        }
                    }
                }
            }
        }
        let open = |row| VkError::Undetermined { row };
        let pins = pins.into_iter().enumerate().map(|(i, p)| p.ok_or(open(i.min(rows - 1)))).collect::<Result<_, _>>()?;
        let wits = wits.into_iter().enumerate().map(|(i, v)| v.ok_or(open(i / m))).collect::<Result<_, _>>()?;
        let w = Witness { pins, wits };
        self.check(input, output, &w)?;
        Ok(w)
    }
}

/// Values of the wires of a circuit ([`CircuitDesc::solve`], [`CircuitDesc::assign`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The public input, the pin between each two rows, the public output.
    pins: Vec<u64>,
    /// Row by row, the private wires the gates name, ascending.
    wits: Vec<u64>,
}

enum Stuck {
    Violated,
    TooLarge,
}

impl Stuck {
    fn at(self, row: usize, gate: usize) -> VkError {
        match self {
            Stuck::Violated => VkError::Violated(Some((row, gate))),
            Stuck::TooLarge => VkError::TooLarge,
        }
    }
}

/// What a gate says of its wires `[a, b, c]` given the known ones.
fn force(mul: bool, known: [Option<u64>; 3]) -> Result<[Option<u64>; 3], Stuck> {
    let quotient = |c: u64, a: u64| match a {
        0 if c == 0 => Ok(None),
        0 => Err(Stuck::Violated),
        _ if c % a == 0 => Ok(Some(c / a)),
        _ => Err(Stuck::Violated),
    };
    let [a, b, c] = known;
    Ok(match (a, b, c) {
        (Some(x), Some(y), _) => {
            let (x, y) = (u128::from(x), u128::from(y));
            let z = if mul { x * y } else { x + y };
            match c {
                Some(c) if u128::from(c) != z => return Err(Stuck::Violated),
                _ => [a, b, Some(u64::try_from(z).map_err(|_| Stuck::TooLarge)?)],
            }
        }
        (Some(x), None, Some(z)) if mul => [a, quotient(z, x)?, c],
        (None, Some(y), Some(z)) if mul => [quotient(z, y)?, b, c],
        (Some(0), None, None) | (None, Some(0), None) if mul => [a, b, Some(0)],
        (Some(x), None, Some(z)) => [a, Some(z.checked_sub(x).ok_or(Stuck::Violated)?), c],
        (None, Some(y), Some(z)) => [Some(z.checked_sub(y).ok_or(Stuck::Violated)?), b, c],
        (None, None, Some(0)) if !mul => [Some(0); 3],
        _ => known,
    })
}

/* ------------------------------------- the word circuit ------------------------------------- */

/// An `SLBC` writer (Lean `Dsig.Compiler.SlabCircuit.encodeSlabCircuitSlbc`).
struct Slbc(Vec<u8>);

/// `SlabShiftOp` bytes of the operations the adder rows use.
const ID: [u8; 2] = [0, 0];
const SLL1: [u8; 2] = [1, 1];
const SRL63: [u8; 2] = [2, 63];

impl Slbc {
    fn u32s(&mut self, vs: impl IntoIterator<Item = usize>) {
        for v in vs {
            self.0.extend((v as u32).to_le_bytes());
        }
    }

    /// Lean `SlabLin`: a constant and shifted words.
    fn lin(&mut self, constant: u64, terms: &[(usize, [u8; 2])]) {
        self.0.extend(constant.to_le_bytes());
        self.u32s([terms.len()]);
        for (word, op) in terms {
            self.u32s([*word]);
            self.0.extend(op);
        }
    }

    /// Lean `SlabAndRow.eqLin l r`, `terms` and `constant` those of `l.xor r`.
    fn eq_lin(&mut self, constant: u64, terms: &[(usize, [u8; 2])]) {
        self.lin(0, &[]);
        self.lin(0, &[]);
        self.lin(constant, terms);
    }

    /// Lean `SlabGadgets.addNoOverflowRows a b sum`.
    fn add_no_overflow(&mut self, [a, b, sum]: [usize; 3]) {
        // `addCarryRow`
        self.lin(0, &[(b, SLL1), (sum, SLL1)]);
        self.lin(0, &[(a, SLL1), (sum, SLL1)]);
        self.lin(0, &[(a, SLL1), (b, SLL1), (sum, SLL1), (a, ID), (b, ID), (sum, ID)]);
        // `addTopRow`
        self.lin(0, &[(b, SRL63), (sum, SRL63)]);
        self.lin(0, &[(a, SRL63), (sum, SRL63)]);
        self.lin(0, &[(a, SRL63), (b, SRL63), (sum, SRL63)]);
    }
}

/// The `SLBC` bytes of `vk` (module docs). Words: the pins `0 ..= rows`, the constants, then the
/// private wires row by row; for no rows, the input and the output.
fn slbc(vk: &CircuitDesc) -> Result<Vec<u8>, VkError> {
    let cost = vk.bounded()?;
    let named = vk.named();
    let (rows, m, lits) = (vk.rows as usize, named.wits.len(), &named.lits);
    let pins = rows.max(1) + 1;
    let slots = vk.slots(&named);
    // Word `off + r * stride` in row `r`.
    let place = |s: Slot| match s {
        Slot::Inp => (0, 1),
        Slot::Out => (1, 1),
        Slot::Lit(n) => (pins + lits.binary_search(&n).expect("a named constant"), 0),
        Slot::Wit(k) => (pins + lits.len() + k, m),
    };
    let word = |r: usize, s: Slot| {
        let (off, stride) = place(s);
        off + r * stride
    };
    let adds: Vec<[Slot; 3]> = slots.iter().filter(|(mul, _)| !mul).map(|(_, w)| *w).collect();
    let muls: Vec<[Slot; 3]> = slots.iter().filter(|(mul, _)| *mul).map(|(_, w)| *w).collect();
    let block = rows >= 2 && !adds.is_empty();
    let block_and_rows = if block { rows * 2 * adds.len() } else { 0 };

    let mut out = Slbc(b"SLBC".to_vec());
    let and_rows = cost.and_rows as usize - block_and_rows;
    out.u32s([if block { 2 } else { 1 }, cost.words as usize, 2, and_rows, rows * muls.len(), 0, 0]);
    out.u32s(block.then_some(1));
    out.u32s([0, pins - 1]);
    if rows == 0 {
        out.eq_lin(0, &[(0, ID), (1, ID)]);
    }
    for (i, &n) in lits.iter().enumerate() {
        out.eq_lin(n, &[(pins + i, ID)]);
    }
    if rows == 1 {
        for w in &adds {
            out.add_no_overflow(w.map(|s| word(0, s)));
        }
    }
    for r in 0..rows {
        for [a, b, c] in &muls {
            for s in [*a, *b, *c, Slot::Lit(0)] {
                out.lin(0, &[(word(r, s), ID)]);
            }
        }
    }
    if block {
        // Lean `UniformRowBlock`: a template over codes, code `k` the word `refs[k]` names.
        let mut refs: Vec<(usize, usize)> = adds.iter().flatten().map(|&s| place(s)).collect();
        refs.sort_unstable();
        refs.dedup();
        out.u32s([rows, 0, refs.len(), 2 * adds.len(), 0]);
        for &(off, stride) in &refs {
            out.0.push(0);
            out.u32s([off, stride]);
        }
        for w in &adds {
            out.add_no_overflow(w.map(|s| refs.binary_search(&place(s)).expect("a named word")));
        }
    }
    Ok(out.0)
}

/// A circuit compiled for the hiding word-circuit prover, for executions of one program.
pub struct CompiledVk {
    circuit: CircuitDesc,
    lits: Vec<u64>,
    slab: LoadedSlabCircuit,
    context: Vec<u8>,
}

/// Compile the circuit of a claim. The proofs it makes and accepts name both digests of the claim:
/// a proof under one program's key is refused under another's, even when the circuits are equal.
/// Whether `vk` refines `prog` is what the claim's own proof says; nothing here checks it.
pub fn compile_vk(prog: &CanonProg, vk: &CircuitDesc) -> Result<CompiledVk, VkError> {
    compile_circuit(&prog.digest(), vk)
}

/// [`compile_vk`] for a circuit admitted for what has the digest `of`: a program, or a floor
/// (`solana_squared::vault`).
pub fn compile_circuit(of: &Digest50, vk: &CircuitDesc) -> Result<CompiledVk, VkError> {
    let slab = LoadedSlabCircuit::from_slbc_bytes(&slbc(vk)?).map_err(VkError::Slab)?;
    let context = [CONTEXT, &of[..], &vk.digest()[..]].concat();
    Ok(CompiledVk { circuit: vk.clone(), lits: vk.named().lits, slab, context })
}

impl CompiledVk {
    pub fn circuit(&self) -> &CircuitDesc {
        &self.circuit
    }

    /// The word circuit that is proved.
    pub fn slab(&self) -> &LoadedSlabCircuit {
        &self.slab
    }

    /// The words of the assignment `w`, in the order of [`slbc`].
    fn words(&self, output: u64, w: &Witness) -> Vec<u64> {
        let mut words = w.pins.clone();
        if self.circuit.rows == 0 {
            words.push(output);
        }
        words.extend(&self.lits);
        words.extend(&w.wits);
        words
    }

    /// Prove that `w` takes `input` to `output`, in zero knowledge of `w`. An assignment that does
    /// not satisfy the gates is refused.
    pub fn prove(&self, input: u64, output: u64, w: &Witness, profile: BinZkProfile, rng: &mut XofRng) -> Result<SlabCircuitProof, VkError> {
        self.prove_for(&[], input, output, w, profile, rng)
    }

    /// Whether `proof` shows an assignment of this circuit from `input` to `output`.
    pub fn verify(&self, input: u64, output: u64, profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), VkError> {
        self.verify_for(&[], input, output, profile, proof)
    }

    /// [`Self::prove`] for one use: only [`Self::verify_for`] with the same bytes accepts the proof.
    pub fn prove_for(
        &self, usage: &[u8], input: u64, output: u64, w: &Witness, profile: BinZkProfile, rng: &mut XofRng,
    ) -> Result<SlabCircuitProof, VkError> {
        self.circuit.check(input, output, w)?;
        let words = self.words(output, w);
        let context = [&self.context[..], usage].concat();
        prove_slab_circuit(&self.slab, &[input, output], &words, &context, profile, Destination::Offchain, rng).map_err(VkError::Slab)
    }

    pub fn verify_for(&self, usage: &[u8], input: u64, output: u64, profile: BinZkProfile, proof: &SlabCircuitProof) -> Result<(), VkError> {
        let context = [&self.context[..], usage].concat();
        verify_slab_circuit(&self.slab, &[input, output], &context, profile, Destination::Offchain, proof).map_err(VkError::Slab)
    }
}

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use dsig_binfield::BinTranscript;
    use dsig_slab::slab_circuit::SLAB_CIRCUIT_TRANSCRIPT_TAG;
    use dsig_slab::zk::{PlanChoice, ZkSlabProver};

    use super::*;

    const PROFILES: [BinZkProfile; 2] = [BinZkProfile::Everyday80, BinZkProfile::Standard128];
    const E80: BinZkProfile = BinZkProfile::Everyday80;

    fn lit(n: u64) -> Exp {
        Exp::Lit(n)
    }

    fn reg(r: Reg) -> Exp {
        Exp::Reg(r)
    }

    /// Lean `isqrtProg`.
    fn isqrt_prog() -> CanonProg {
        let y1 = || Exp::Add(reg(Reg::R1).into(), lit(1).into());
        let step = Cmd::IfLe(Exp::Mul(y1().into(), y1().into()), reg(Reg::R0), Cmd::Set(Reg::R1, y1()).into(), Cmd::Skip.into());
        CanonProg { body: Cmd::Loop(reg(Reg::R0), step.into()), out: reg(Reg::R1) }
    }

    /// Lean `debitProg(k, amt)`.
    fn debit_prog(k: u64, amt: u64) -> CanonProg {
        let take = Cmd::Set(Reg::R0, Exp::Sub(reg(Reg::R0).into(), lit(amt).into()));
        let step = Cmd::Seq(Cmd::AssertLe(lit(amt), reg(Reg::R0)).into(), take.into());
        CanonProg { body: Cmd::Loop(lit(k), step.into()), out: reg(Reg::R0) }
    }

    /// Lean `isqrtVk`.
    fn isqrt_vk() -> CircuitDesc {
        use Wire::*;
        let gates = vec![
            Gate::Mul(Out, Out, Wit(0)),
            Gate::Add(Wit(0), Wit(1), Inp),
            Gate::Add(Out, Lit(1), Wit(2)),
            Gate::Mul(Wit(2), Wit(2), Wit(3)),
            Gate::Add(Inp, Wit(4), Wit(5)),
            Gate::Add(Wit(5), Lit(1), Wit(3)),
        ];
        CircuitDesc { rows: 1, gates }
    }

    fn debit_vk(k: u64, amt: u64) -> CircuitDesc {
        let gates = vec![Gate::Mul(Wire::Lit(amt), Wire::Lit(k), Wire::Wit(0)), Gate::Add(Wire::Wit(0), Wire::Out, Wire::Inp)];
        CircuitDesc { rows: 1, gates }
    }

    fn debit_naive_vk(k: u64, amt: u64) -> CircuitDesc {
        CircuitDesc { rows: k, gates: vec![Gate::Add(Wire::Lit(amt), Wire::Out, Wire::Inp)] }
    }

    fn dead_vk() -> CircuitDesc {
        CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Lit(1), Wire::Lit(0), Wire::Lit(0))] }
    }

    fn names() -> VkNames {
        let mut text = format!("ZLNAMES 1\n{}\nAnd.intro 3\n", CTORS.len() + 1);
        for (i, (_, name, _)) in CTORS.iter().enumerate() {
            let ns = if name.starts_with("Nat.") { "" } else { NAMESPACE };
            text += &format!("{ns}{name} {}\n", 200 - 3 * i);
        }
        VkNames::parse(&text).unwrap()
    }

    fn rng(seed: u8) -> XofRng {
        XofRng::from_seed([seed; 32])
    }

    /// `prove_slab_circuit`'s sequence without its check of `words`, for the statement of `vk` but
    /// with the constraints of `rows`. The hiding prover cannot finish on words its own constraints
    /// refuse (`ZkSlabError::Masks`), so a forger proves false words with constraints they satisfy.
    fn prove_unchecked(vk: &CompiledVk, rows: &LoadedSlabCircuit, public: [u64; 2], words: &[u64], rng: &mut XofRng) -> SlabCircuitProof {
        let plan = rows.build_plan(&public).unwrap();
        let wiring = plan.wiring.explicit();
        let statement = vk.slab.statement_bytes(&public, &vk.context);
        let data = rows.fill_table_words(&plan, words, &statement, rng).unwrap();
        loop {
            let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
            let choice = PlanChoice::Table(Destination::Offchain);
            let mut p: ZkSlabProver =
                ZkSlabProver::commit_uniform_at(plan.layout.clone(), &data, &plan.shapes(), &statement, E80, &choice, rng, &mut t).unwrap();
            let and_proof = p.run_hidden(&plan.word_co, rng, &mut t).unwrap();
            let mul_proofs = plan.mul_cos.iter().map(|c| p.run_hidden(c, rng, &mut t).unwrap()).collect();
            let wiring_proof = p.run_hidden(&wiring, rng, &mut t).unwrap();
            if let Ok(opening) = p.open_slab(&mut t) {
                return SlabCircuitProof { and_proof, mul_proofs, shout_proofs: vec![], arx_proofs: vec![], call_proofs: vec![], wiring_proof, opening };
            }
        }
    }

    #[test]
    fn claims_round_trip_through_their_terms() {
        let n = names();
        // Every constructor the closed claims do not use.
        let rest = CanonProg {
            body: Cmd::Seq(Cmd::Set(Reg::R2, Exp::Add(lit(0).into(), reg(Reg::R2).into())).into(), Cmd::Skip.into()),
            out: Exp::Mul(reg(Reg::R1).into(), lit(7).into()),
        };
        for (p, vk) in [
            (isqrt_prog(), isqrt_vk()),
            (debit_prog(1024, 3), debit_vk(1024, 3)),
            (debit_prog(1024, 3), debit_naive_vk(1024, 3)),
            (rest.clone(), dead_vk()),
            (rest, CircuitDesc { rows: 0, gates: vec![] }),
        ] {
            assert_eq!(n.decode_claim(&n.encode_claim(&p, &vk)), Ok((p, vk)));
        }
    }

    #[test]
    fn a_hand_written_term_decodes() {
        let n = names();
        let id = |name: &str| CodeTerm::Const(200 - 3 * CTORS.iter().position(|c| c.1 == name).unwrap() as u64, vec![]);
        let app = |f: CodeTerm, a: CodeTerm| CodeTerm::App(Box::new(f), Box::new(a));
        let one = app(id("Nat.succ"), id("Nat.zero"));
        let two = app(id("Nat.succ"), one.clone());
        // `Claim.mk (CanonProg.mk Cmd.skip (Exp.lit 2)) (CircuitDesc.mk 1 [out + lit 2 = wit 0])`
        let prog = app(app(id("CanonProg.mk"), id("Cmd.skip")), app(id("Exp.lit"), two.clone()));
        let gate = app(app(app(id("Gate.add"), id("Wire.out")), app(id("Wire.lit"), two)), app(id("Wire.wit"), id("Nat.zero")));
        let gates = app(app(id("Gates.cons"), gate), id("Gates.nil"));
        let claim = |p: &CodeTerm, rows: CodeTerm| app(app(id("Claim.mk"), p.clone()), app(app(id("CircuitDesc.mk"), rows), gates.clone()));
        let want = (
            CanonProg { body: Cmd::Skip, out: lit(2) },
            CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Out, Wire::Lit(2), Wire::Wit(0))] },
        );
        assert_eq!(n.decode_claim(&claim(&prog, one.clone())), Ok(want));
        let refused = |t: CodeTerm| assert!(matches!(n.decode_claim(&t), Err(VkError::Term(_))), "{t:?}");
        refused(prog.clone());
        refused(claim(&prog, id("Gates.nil")));
        refused(claim(&prog, CodeTerm::Const(3, vec![])));
        refused(claim(&app(id("CanonProg.mk"), id("Cmd.skip")), one.clone()));
        refused(app(claim(&prog, one.clone()), one.clone()));
        let CodeTerm::Const(zero, _) = id("Nat.zero") else { unreachable!() };
        refused(claim(&prog, CodeTerm::Const(zero, vec![0])));
    }

    #[test]
    fn names_are_read_strictly() {
        assert!(matches!(VkNames::parse("ZLNAMES 2\n0\n"), Err(VkError::Names("header"))));
        assert!(matches!(VkNames::parse("ZLNAMES 1\n2\nNat.zero 1\n"), Err(VkError::Names("count"))));
        assert!(matches!(VkNames::parse("ZLNAMES 1\n2\nNat.zero 1\nNat.succ 1\n"), Err(VkError::Names("a name or an id twice"))));
        assert!(matches!(VkNames::parse("ZLNAMES 1\n1\nNat.zero 1\n"), Err(VkError::Names("a constructor is missing"))));
    }

    /// An interface with bits writes a number by them in one way: no other term is read as one.
    #[test]
    fn a_number_has_one_term() {
        let mut text = format!("ZLNAMES 1\n{}\n", CTORS.len() + 4);
        for (i, (_, name, _)) in CTORS.iter().enumerate() {
            let ns = if name.starts_with("Nat.") { "" } else { NAMESPACE };
            text += &format!("{ns}{name} {}\n", 100 + i);
        }
        for (i, name) in ["num", "Bits.nil", "Bits.b0", "Bits.b1"].iter().enumerate() {
            text += &format!("{BITS}{name} {}\n", 1 + i);
        }
        let of = VkNames::parse_circuits(&text).unwrap();
        assert_eq!(of.bit_ids(), Some([1, 2, 3, 4]));
        for n in [0, 1, 2, 3, 20, 1_000, 65_537, 1 << 63, u64::MAX] {
            assert_eq!(of.nat(&of.encode_nat(n)), Ok(n));
            assert!(names().nat(&of.encode_nat(n)).is_err(), "an interface without bits");
        }
        let vk = CircuitDesc { rows: 70_000, gates: vec![Gate::Add(Wire::Wit(3), Wire::Lit(u64::MAX), Wire::Out)] };
        assert_eq!(of.circuit(&of.encode_circuit(&vk)), Ok(vk));
        let c = |i: u64| CodeTerm::Const(i, vec![]);
        let app = |f: u64, a: CodeTerm| CodeTerm::App(Box::new(c(f)), Box::new(a));
        let bits = |l: &[u64]| app(1, l.iter().rev().fold(c(2), |t, b| app(3 + b, t)));
        assert_eq!(of.nat(&bits(&[0, 1])), Ok(2));
        assert_eq!(of.nat(&bits(&[1; 64])), Ok(u64::MAX));
        for (what, t) in [
            ("the last bit a zero", bits(&[0])),
            ("the last bit a zero", bits(&[1, 0])),
            ("65 bits", bits(&[1; 65])),
            ("a numeral", of.encode_index(1)),
            ("bits that nothing counts", app(4, c(2))),
        ] {
            assert!(of.nat(&t).is_err(), "{what}");
        }
    }

    #[test]
    fn the_canonical_programs_run() {
        let isqrt = isqrt_prog();
        for (x, y) in [(0, 0), (1, 1), (2, 1), (3, 1), (4, 2), (8, 2), (9, 3), (15, 3), (16, 4), (1_000_000, 1000)] {
            assert_eq!(isqrt.run(x), Ok(Run { output: Some(y), steps: x }));
        }
        let debit = debit_prog(4, 3);
        for (x, y, steps) in [(12, Some(0), 4), (11, None, 4), (0, None, 1), (100, Some(88), 4)] {
            assert_eq!(debit.run(x), Ok(Run { output: y, steps }));
            assert_eq!(exec_canon(&debit, x), Ok(y));
        }
        let twice = CanonProg { body: Cmd::Skip, out: Exp::Add(reg(Reg::R0).into(), reg(Reg::R0).into()) };
        assert_eq!(exec_canon(&twice, 1 << 63), Err(VkError::TooLarge));
        // The loop count is read once, on entry.
        let shrink = Cmd::Set(Reg::R0, Exp::Sub(reg(Reg::R0).into(), lit(2).into()));
        let once = CanonProg { body: Cmd::Loop(reg(Reg::R0), shrink.into()), out: reg(Reg::R0) };
        assert_eq!(once.step_count(6), Ok(6));
    }

    #[test]
    fn propagation_agrees_with_the_programs() {
        let mut naive_fails = 0;
        for x in 0..200 {
            let y = exec_canon(&isqrt_prog(), x).unwrap().unwrap();
            assert!(isqrt_vk().solve(x, y).is_ok());
            assert!(isqrt_vk().solve(x, y + 1).is_err());
            assert!(y == 0 || isqrt_vk().solve(x, y - 1).is_err());
            for z in 0..200 {
                let holds = exec_canon(&debit_prog(4, 3), x) == Ok(Some(z));
                assert_eq!(debit_vk(4, 3).solve(x, z).is_ok(), holds);
                assert_eq!(debit_naive_vk(4, 3).solve(x, z).is_ok(), holds);
                naive_fails += usize::from(!holds);
            }
        }
        assert_eq!(naive_fails, 200 * 200 - 188);
        assert_eq!(dead_vk().solve(1, 1), Err(VkError::Violated(Some((0, 0)))));
        let open = CircuitDesc { rows: 1, gates: vec![Gate::Add(Wire::Wit(9), Wire::Wit(2), Wire::Inp)] };
        assert_eq!(open.solve(5, 5), Err(VkError::Undetermined { row: 0 }));
        // `(out + 1)^2 = 2^64` for the largest squares below it: true of the naturals, no words.
        let top = u64::from(u32::MAX);
        assert_eq!(isqrt_vk().solve(top * top, top), Err(VkError::TooLarge));
        assert!(isqrt_vk().solve(top * top - 1, top - 1).is_ok());
    }

    /// Of small circuits of every shape: one that is direct is solved wherever some small wires hold, by those wires.
    #[test]
    fn what_is_direct_is_solved() {
        let wires = [Wire::Inp, Wire::Out, Wire::Wit(0), Wire::Wit(1), Wire::Lit(0), Wire::Lit(1), Wire::Lit(3)];
        let gate = |n: usize| {
            let w = |k: usize| wires[n / k % 7];
            if n % 2 == 0 { Gate::Add(w(2), w(14), w(98)) } else { Gate::Mul(w(2), w(14), w(98)) }
        };
        let (mut direct, mut solved) = (0, 0);
        for a in 0..686 {
            // The second gate steps through all of them in an order that has nothing to do with the first.
            for k in 0..4 {
                for rows in [1, 2] {
                    let c = CircuitDesc { rows, gates: vec![gate(a), gate((a * 5 + k * 57 + 11) % 686)] };
                    if !c.is_direct() {
                        continue;
                    }
                    direct += 1;
                    let v: u64 = if rows == 1 { 7 } else { 4 };
                    let all = |n: u32| (0..v.pow(n)).map(move |x| [x % v, x / v % v, x / v / v % v, x / v / v / v]);
                    for (i, o) in (0..v * v).map(|x| (x / v, x % v)) {
                        let pins = if rows == 1 { vec![vec![i, o]] } else { (0..v).map(|m| vec![i, m, o]).collect() };
                        for (p, x) in pins.iter().flat_map(|p| all(2 * rows as u32).map(move |x| (p, x))) {
                            let w = c.assign(p.clone(), |j, n| x[(2 * j + n) as usize]).unwrap();
                            if c.check(i, o, &w).is_ok() {
                                assert_eq!(c.solve(i, o), Ok(w), "{c:?} from {i} to {o}");
                                solved += 1;
                            }
                        }
                    }
                }
            }
        }
        println!("{direct} direct circuits, {solved} updates");
        assert!(direct > 100 && solved > 100);
    }

    #[test]
    fn a_direct_circuit_has_words_for_wires() {
        let one = |g: Vec<Gate>| CircuitDesc { rows: 1, gates: g };
        let (i, o, w, n) = (Wire::Inp, Wire::Out, Wire::Wit, Wire::Lit);
        for (c, is) in [
            (one(vec![Gate::Mul(n(1_000_000), n(5), w(0)), Gate::Add(i, w(0), o)]), true),
            (CircuitDesc { rows: 1 << 20, gates: vec![Gate::Mul(n(1_000_000), n(5), w(0)), Gate::Add(i, w(0), o)] }, true),
            (CircuitDesc { rows: 1 << 40, gates: vec![Gate::Mul(n(1_000_000), n(5), w(0)), Gate::Add(i, w(0), o)] }, false),
            (one(vec![Gate::Add(i, w(254), o)]), true),
            (one(vec![Gate::Add(i, w(255), o)]), false),
            // Up to what the third wire says, with the two others taking the rest.
            (one(vec![Gate::Add(i, w(0), o), Gate::Add(w(0), w(1), n(9))]), true),
            // The same in two rows leaves open how much each pays.
            (CircuitDesc { rows: 2, gates: vec![Gate::Add(i, w(0), o), Gate::Add(w(0), w(1), n(9))] }, false),
            (one(vec![Gate::Mul(w(0), w(1), n(6))]), false),
            (one(vec![Gate::Add(w(0), w(0), n(6))]), false),
            (one(vec![Gate::Mul(w(0), n(0), n(0))]), false),
            // `2^65`; and one that has room until the first payment.
            (one(vec![Gate::Mul(n(1 << 63), n(4), w(0))]), false),
            (one(vec![Gate::Add(i, n(u64::MAX), w(0))]), false),
            // No number is three more than itself, nor both a third of one and at least one.
            (one(vec![Gate::Add(w(0), n(3), n(1))]), false),
            (one(vec![Gate::Mul(n(3), w(0), n(1)), Gate::Mul(w(0), w(1), n(1))]), false),
            // The way down, where a pin in the middle may be more than both ends.
            (CircuitDesc { rows: 2, gates: vec![Gate::Mul(i, n(3), o)] }, false),
        ] {
            assert_eq!(c.is_direct(), is, "{c:?}");
        }
    }

    #[test]
    fn costs_are_the_word_circuits() {
        let cases = [
            isqrt_vk(),
            debit_vk(4, 3),
            debit_naive_vk(4, 3),
            debit_naive_vk(1024, 3),
            dead_vk(),
            CircuitDesc { rows: 0, gates: isqrt_vk().gates },
            CircuitDesc { rows: 1, gates: vec![] },
            CircuitDesc { rows: 5, gates: isqrt_vk().gates },
        ];
        for vk in cases {
            let (cost, slab) = (vk.cost(), compile_vk(&isqrt_prog(), &vk).unwrap().slab);
            assert_eq!(cost.words as usize, slab.num_words(), "{vk:?}");
            assert_eq!(slab.word_system().word_count, slab.num_words(), "no word added by the loader");
            assert_eq!(cost.and_rows as usize, slab.word_system().num_rows(), "{vk:?}");
            assert_eq!(cost.mul_gates as usize, slab.mul_shapes().iter().map(|(_, n)| n).sum::<usize>(), "{vk:?}");
        }
        for k in [4, 64, 256, 1024] {
            assert_eq!(debit_naive_vk(k, 3).cost().constraints(), 2 * k + 1);
            assert_eq!(debit_vk(k, 3).cost().constraints(), 6);
        }
        assert_eq!(CircuitDesc { rows: u64::MAX, ..isqrt_vk() }.solve(1, 1), Err(VkError::CircuitSize));
    }

    #[test]
    fn executions_prove_and_verify() {
        for profile in PROFILES {
            let isqrt = compile_vk(&isqrt_prog(), &isqrt_vk()).unwrap();
            for x in [0, 1, 15, 16, 1_000_000] {
                let y = exec_canon(&isqrt_prog(), x).unwrap().unwrap();
                let w = isqrt_vk().solve(x, y).unwrap();
                let proof = isqrt.prove(x, y, &w, profile, &mut rng(1)).unwrap();
                assert_eq!(isqrt.verify(x, y, profile, &proof), Ok(()));
                assert!(isqrt.verify(x, y + 1, profile, &proof).is_err());
                assert!(isqrt.verify(x + 1, y, profile, &proof).is_err());
                assert_eq!(isqrt.prove(x, y + 1, &w, profile, &mut rng(1)), Err(VkError::WitnessShape));
            }
        }
        let (fast, naive) = (compile_vk(&debit_prog(4, 3), &debit_vk(4, 3)).unwrap(), compile_vk(&debit_prog(4, 3), &debit_naive_vk(4, 3)).unwrap());
        let other = compile_vk(&debit_prog(3, 4), &debit_vk(4, 3)).unwrap();
        for (x, y) in [(12, 0), (100, 88)] {
            let p = fast.prove(x, y, &fast.circuit().solve(x, y).unwrap(), E80, &mut rng(2)).unwrap();
            let q = naive.prove(x, y, &naive.circuit().solve(x, y).unwrap(), E80, &mut rng(3)).unwrap();
            assert_eq!((fast.verify(x, y, E80, &p), naive.verify(x, y, E80, &q)), (Ok(()), Ok(())));
            assert!(fast.verify(x, y, E80, &q).is_err() && naive.verify(x, y, E80, &p).is_err());
            assert!(other.verify(x, y, E80, &p).is_err(), "the same circuit under another program");
        }
    }

    /// Circuits of other shapes: no rows, no gates, several rows with multiplications, one wire at
    /// two places of a gate.
    #[test]
    fn other_shapes_prove_and_verify() {
        use Wire::*;
        let square_twice = vec![Gate::Mul(Inp, Inp, Wit(7)), Gate::Add(Wit(7), Wit(7), Out)];
        for (vk, x, y) in [
            (CircuitDesc { rows: 0, gates: vec![] }, 6, 6),
            (CircuitDesc { rows: 1, gates: vec![] }, 6, 9),
            (CircuitDesc { rows: 3, gates: square_twice }, 3, 2 * (2 * 18u64.pow(2)).pow(2)),
        ] {
            let key = compile_vk(&isqrt_prog(), &vk).unwrap();
            let proof = key.prove(x, y, &vk.solve(x, y).unwrap(), E80, &mut rng(4)).unwrap();
            assert_eq!(key.verify(x, y, E80, &proof), Ok(()));
            assert!(key.verify(x, y + 1, E80, &proof).is_err());
        }
        assert_eq!(CircuitDesc { rows: 0, gates: vec![] }.solve(6, 7), Err(VkError::Violated(None)));
    }

    /// Assignments that hold modulo `2^64`, or fail in one gate, are refused by the compiled Lean
    /// check, and proofs forged from them for the real key's statement by its verifier.
    #[test]
    fn a_forced_assignment_is_refused() {
        let forged = |vk: &CompiledVk, rows: &LoadedSlabCircuit, x: u64, y: u64, words: &[u64]| {
            assert_eq!(rows.check_witness(&[x, y], words), Ok(()), "the forger's rows accept");
            assert!(vk.slab.check_witness(&[x, y], words).is_err());
            let proof = prove_unchecked(vk, rows, [x, y], words, &mut rng(6));
            assert!(vk.verify(x, y, E80, &proof).is_err());
        };
        // Four debits of 3; the second gate only makes 0 a constant. The forger's rows have the same
        // words and as many gates, and say nothing about the pins.
        let zero = Gate::Add(Wire::Lit(0), Wire::Out, Wire::Out);
        let debit = CircuitDesc { rows: 4, gates: vec![debit_naive_vk(4, 3).gates[0], zero] };
        let loose = CircuitDesc { rows: 4, gates: vec![Gate::Add(Wire::Lit(0), Wire::Lit(3), Wire::Lit(3)), zero] };
        let debit = compile_vk(&debit_prog(4, 3), &debit).unwrap();
        let loose = LoadedSlabCircuit::from_slbc_bytes(&slbc(&loose).unwrap()).unwrap();
        // The forger with the real rows and an honest assignment is the prover.
        let honest = [20, 17, 14, 11, 8, 0, 3];
        let proof = prove_unchecked(&debit, &debit.slab, [20, 8], &honest, &mut rng(5));
        assert_eq!(debit.verify(20, 8, E80, &proof), Ok(()));
        // An output off by one.
        forged(&debit, &loose, 20, 9, &[20, 17, 14, 11, 9, 0, 3]);
        // Four debits from 5, wrapping: only the no-carry rows fail.
        let pins: Vec<u64> = (0..5u64).map(|i| 5u64.wrapping_sub(3 * i)).collect();
        assert_eq!(debit.circuit().solve(5, pins[4]), Err(VkError::Violated(Some((1, 0)))));
        forged(&debit, &loose, 5, pins[4], &[&pins[..], &[0, 3]].concat());
        // `out = 2^32`, whose square is 0 modulo 2^64, as the root of 5. Words: the pins, the
        // constants 0 and 1, the six private wires.
        let isqrt = compile_vk(&isqrt_prog(), &isqrt_vk()).unwrap();
        let (x, y) = (5u64, 1u64 << 32);
        let next = (y + 1).wrapping_mul(y + 1);
        let words = |high: u64| [x, y, high, 1, 0, 5, y + 1, next, next - 1 - x, next - 1];
        assert!(isqrt.slab.check_witness(&[x, y], &words(0)).is_err());
        // With both products' high half, 1, in the word of the constant 0, only the row that fixes
        // that word fails. The forger's rows fix it to 1: byte 64 is that constant (after the
        // header, two public words and two empty linear forms).
        let mut bytes = isqrt.slab.source_bytes().to_vec();
        assert_eq!(bytes[64..72], [0; 8]);
        bytes[64] = 1;
        forged(&isqrt, &LoadedSlabCircuit::from_slbc_bytes(&bytes).unwrap(), x, y, &words(1));
    }

    /// Prints the counts; the times are of a test build on whatever machine runs it.
    #[test]
    fn the_unrolled_circuit_grows_and_the_one_row_circuit_does_not() {
        let show = |name: &str, p: &CanonProg, vk: &CircuitDesc, x: u64, y: u64| {
            let key = compile_vk(p, vk).unwrap();
            let w = vk.solve(x, y).unwrap();
            let t = Instant::now();
            let proof = key.prove(x, y, &w, E80, &mut rng(7)).unwrap();
            let proved = t.elapsed();
            let t = Instant::now();
            key.verify(x, y, E80, &proof).unwrap();
            let c = vk.cost();
            println!(
                "{name}: {} constraints ({} and, {} mul), {} words, {} program steps; proof {} B, prove {proved:.2?}, verify {:.2?}",
                c.constraints(), c.and_rows, c.mul_gates, c.words, p.step_count(x).unwrap(), proof.byte_len(), t.elapsed()
            );
            c.constraints()
        };
        assert_eq!(show("isqrt", &isqrt_prog(), &isqrt_vk(), 1_000_000, 1000), 12);
        for k in [4, 64, 256, 1024] {
            let (p, x) = (debit_prog(k, 3), 3 * k + 5);
            assert_eq!(show(&format!("debit {k}"), &p, &debit_vk(k, 3), x, 5), 6);
            assert_eq!(show(&format!("debit naive {k}"), &p, &debit_naive_vk(k, 3), x, 5), 2 * k + 1);
        }
    }
}
