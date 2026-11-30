//! Bidirectional Pancake <-> Catena/catgrad weld through one open region hypergraph.
//!
//! ```text
//! [Pancake source] --(pan_to_region)--------\
//!                                            +==> [Region] ==> lower_region_to_circuit ==> Optic + Shout + WHIR proof
//! [Catena def] --(dsig_catena::catena_to_region)-/   |
//! [catgrad hypergraph / to_optic step] -(Box)-/       +==> emit_pancake_source ==> panLang source
//! ```
//!
//! * [`Region`] is a structured, regionalised dataflow graph (RVSDG-style): word nodes with
//!   Pancake's 64-bit wrapping semantics, `Gamma` (two-armed predicated region, test `!= 0`),
//!   `Theta` (loop with a static trip count; the body maps carries to carries), `Embed` /
//!   `Narrow` bridges between machine words and `F_p`, and `Box` nodes holding an
//!   [`OpenHypergraph`] over `F_p` (a catgrad tensor graph, or the optic training step
//!   [`training_step`]`(f)` with its forward and reverse-AD legs). [`Region::check`] rejects
//!   port-type, boundary and loop-carry mismatches.
//! * Pancake front end: a lexer and recursive-descent parser for the `panLang` concrete syntax
//!   (precedence and token rules of `pancake/parser/panPEGScript.sml` and `panLexerScript.sml`),
//!   a reference interpreter [`PanMachine`] following `panSem` (64-bit words, `<` signed, `<+`
//!   unsigned, `>>>` logical, `>>` arithmetic, `if`/`while` test `!= 0`, block-scoped `var`,
//!   word memory), and [`pan_to_region`], which lowers the pure fragment (struct parameters,
//!   `var`, assignment, `if`/`else`, counted `while`, calls inlined, final `return`).
//! * Catena definitions enter as regions built by the `dsig-catena` crate, which lowers the
//!   runtime graphs of the upstream catena-lang compiler (this crate parses no `.hex`).
//! * Arrow 1 ([`lower_region_to_circuit`], [`prove_region`], [`verify_region`]): the whole
//!   region becomes ONE [`OpenHypergraph`], proved by [`prove_optic_with_shout`]. The circuit is
//!   not built here: Lean lowers each region (`Dsig.Hypergraph.Weld.lowerChecked`, with
//!   `lowerChecked_sound`), the circuits are emitted as the pinned bundle [`WELD_CIRCUITS_CBOR`]
//!   with a witness hint table, and a region is looked up by its Lean term and input widths; a
//!   region that is not pinned has no circuit. The Lean lowering's word operations
//!   are exact `F_p` gadgets under a static bit-width discipline (every word wire carries a
//!   constraint-enforced bound `< 2^bits`, `bits <= 59 < log2 p`, so no relation aliases mod `p`):
//!   range checks are 8-bit-limb Shout lookups into one shared 256-entry table, comparisons and Euclidean
//!   division are witness + gap gadgets, bitwise operations decompose into Boolean witnesses.
//!   `Gamma` arms are both lowered and multiplexed; every constraint inside an arm is gated by the
//!   arm's activity wire, so the honest prover never has to satisfy the arm it did not take.
//!   `Theta` is unrolled. Public inputs are range-checked by the verifier in the clear.
//! * Arrow 2 ([`emit_pancake_source`]): the same region as `panLang` source. Word nodes become
//!   expressions, `Gamma` becomes `if`/`else`, `Theta` a counted `while`, `Div`/`Rem` a restoring
//!   long-division helper, and every `F_p` operation calls exact helpers (`fp_red`, `fp_add`, and
//!   a 3-bit Horner `fp_mul` that never overflows a word; Pancake has no high multiply, `/` or
//!   `%`). `Box` hyperedges become loop nests over word memory: `MatVec`/`VarMatVec`/`Outer`/
//!   `RankOneUpdate` are row loops with an inner loop tiled by 4, `Lookup` is a bounds-checked
//!   table load. The emitted source is re-parsed with the front end and executed by
//!   [`PanMachine`], and must agree bit for bit with [`Region::eval`] and the proved outputs.
//!
//! `Lookup` hyperedges inside a `Box` are not gated (their addresses are public `Index` inputs),
//! so an out-of-range address fails the proof even in an untaken `Gamma` arm; the emitted Pancake
//! raises `Oob` on it, as `Op::Lookup` evaluation errors. (The Lean model in
//! `Dsig.Compiler.PanCatenaWeld` instead totalises out-of-range reads to `0`.)
//!
//! The proof is partial in a precise sense: it exists only when every word value stays inside
//! the static widths and every subtraction is non-negative. When it exists, its outputs equal
//! the Pancake semantics exactly.

use std::collections::HashMap;
use std::fmt::Write as _;

use dsig_field::rng::XofRng;
use dsig_field::{Fp, Transcript};

use crate::open_hypergraph::loader::{LoadError, array, digested_cbor, hypergraph_of, pinned_cbor, uint};
use crate::open_hypergraph::{HgError, Op, OpenHypergraph, Sort, WireId};
use crate::optic_shout::{
    OpticShoutError, OpticShoutProof, prove_optic_with_shout, verify_optic_with_shout,
};

/// The base-field modulus `p = 2^61 - 2^54 + 1`, as the emitted Pancake helpers see it.
pub const FP_MODULUS: u64 = (1 << 61) - (1 << 54) + 1;
/// Largest static width of a word wire in the proof regime. Every gadget identity is a sum of at
/// most three terms of magnitude `< 2^59` (or `q d + r < 2^59`), so it lies strictly inside
/// `(-p, p)` and holds in `F_p` iff it holds in `Z` (`2^60 < p`). At 60 bits `x - y - d` can equal
/// `-p` and a forged comparison or underflowing subtraction verifies.
pub const MAX_PROOF_BITS: u32 = 59;
/// Limb width of a Shout range check; the shared table is `[0, 2^RANGE_BITS)`.
pub const RANGE_BITS: u32 = 8;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WeldError {
    Lex {
        line: usize,
        msg: String,
    },
    Parse {
        line: usize,
        msg: String,
    },
    /// A Pancake program went wrong at run time (unbound variable, shape, fuel, raise).
    Pan(String),
    /// A construct outside the fragment a pass handles.
    Unsupported(String),
    /// A port has the wrong type or a boundary has the wrong length.
    Port(String),
    /// A loop body's carries do not match its arguments.
    LoopCarry(String),
    /// A word wire would exceed [`MAX_PROOF_BITS`].
    Width(String),
    /// The honest prover cannot satisfy a gadget (underflow, division by zero, out of range).
    Witness(String),
    Graph(HgError),
    Proof(OpticShoutError),
    /// The region has no pinned circuit at these widths, or the pinned bundle is malformed.
    Load(LoadError),
}

impl From<LoadError> for WeldError {
    fn from(e: LoadError) -> Self {
        Self::Load(e)
    }
}

impl From<HgError> for WeldError {
    fn from(e: HgError) -> Self {
        Self::Graph(e)
    }
}

impl From<OpticShoutError> for WeldError {
    fn from(e: OpticShoutError) -> Self {
        Self::Proof(e)
    }
}

// ============================================================================
// 1. panLang concrete syntax: AST, lexer, parser
// ============================================================================

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PBin {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
}

/// `asm$cmp` as the parser produces it (`>`/`>=`/`<=` and their unsigned forms are rotated).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PCmp {
    Equal,
    NotEqual,
    Less,
    NotLess,
    Lower,
    NotLower,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PShift {
    Lsl,
    Lsr,
    Asr,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PExp {
    Const(u64),
    Var(String),
    Struct(Vec<PExp>),
    Field(usize, Box<PExp>),
    /// `lds 1 e`.
    Load(Box<PExp>),
    Bin(PBin, Box<PExp>, Box<PExp>),
    Cmp(PCmp, Box<PExp>, Box<PExp>),
    Shift(PShift, Box<PExp>, u32),
    Base,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PStmt {
    Skip,
    /// `var [shape] x = e;` (scope: rest of the enclosing block).
    Dec(String, usize, PExp),
    /// `var shape x = f(args);`.
    DecCall(String, usize, String, Vec<PExp>),
    Assign(String, PExp),
    /// `x = f(args);`.
    AssignCall(String, String, Vec<PExp>),
    /// `f(args);`.
    Call(String, Vec<PExp>),
    Store(PExp, PExp),
    If(PExp, Vec<PStmt>, Vec<PStmt>),
    While(PExp, Vec<PStmt>),
    Break,
    Continue,
    Return(PExp),
    Raise(String, PExp),
    Block(Vec<PStmt>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PFun {
    pub name: String,
    pub export: bool,
    /// Flat shapes only: `1` is a word, `n >= 2` a struct of `n` words.
    pub ret: usize,
    pub params: Vec<(String, usize)>,
    pub body: Vec<PStmt>,
}

#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct PanProgram {
    pub funs: Vec<PFun>,
}

impl PanProgram {
    pub fn get(&self, name: &str) -> Option<&PFun> {
        self.funs.iter().find(|f| f.name == name)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Num(u64),
    Word(String),
    Sym(String),
}

const SINGLETONS: &str = "(),;:[]{}.*+-^@";
const GROUP_BEGIN: &str = "#=><!&|";
const GROUP_IN: &str = "=<>|&+";
const KNOWN_SYMS: &[&str] = &[
    "&&", "||", "&", "|", "^", "==", "!=", "<", ">", ">=", "<=", "<+", ">+", ">=+", "<=+", "=>",
    "!", "+", "-", "*", "<<", ">>>", ">>", "#>>", "(", ")", ",", ";", ":", "[", "]", "{", "}", "=",
    ".",
];

fn lex_pancake(src: &str) -> Result<Vec<(Tok, usize)>, WeldError> {
    let cs: Vec<char> = src.chars().collect();
    let mut out = Vec::new();
    let (mut i, mut line) = (0usize, 1usize);
    let err = |line: usize, msg: String| WeldError::Lex { line, msg };
    while i < cs.len() {
        let c = cs[i];
        if c == '\n' {
            line += 1;
            i += 1;
        } else if c.is_whitespace() {
            i += 1;
        } else if c.is_ascii_digit() || (c == '-' && i + 1 < cs.len() && cs[i + 1].is_ascii_digit())
        {
            let neg = c == '-';
            let start = if neg { i + 1 } else { i };
            let mut j = start;
            while j < cs.len() && cs[j].is_ascii_digit() {
                j += 1;
            }
            let digits: String = cs[start..j].iter().collect();
            let n: u128 = digits
                .parse()
                .map_err(|_| err(line, format!("number {digits}")))?;
            let w = (n % (1u128 << 64)) as u64;
            out.push((Tok::Num(if neg { w.wrapping_neg() } else { w }), line));
            i = j;
        } else if cs[i..].starts_with(&['/', '/']) {
            while i < cs.len() && cs[i] != '\n' {
                i += 1;
            }
        } else if cs[i..].starts_with(&['/', '*']) {
            let mut j = i + 2;
            loop {
                if j + 1 >= cs.len() {
                    return Err(err(line, "unterminated block comment".into()));
                }
                if cs[j] == '\n' {
                    line += 1;
                }
                if cs[j] == '*' && cs[j + 1] == '/' {
                    break;
                }
                j += 1;
            }
            i = j + 2;
        } else if c.is_ascii_alphabetic()
            || (c == '@' && i + 1 < cs.len() && cs[i + 1].is_ascii_alphabetic())
        {
            let mut j = i + 1;
            while j < cs.len() && (cs[j].is_ascii_alphanumeric() || cs[j] == '_') {
                j += 1;
            }
            out.push((Tok::Word(cs[i..j].iter().collect()), line));
            i = j;
        } else if GROUP_BEGIN.contains(c) {
            let mut j = i + 1;
            while j < cs.len() && GROUP_IN.contains(cs[j]) {
                j += 1;
            }
            let s: String = cs[i..j].iter().collect();
            if !KNOWN_SYMS.contains(&s.as_str()) {
                return Err(err(line, format!("unrecognised symbolic token {s}")));
            }
            out.push((Tok::Sym(s), line));
            i = j;
        } else if SINGLETONS.contains(c) {
            out.push((Tok::Sym(c.to_string()), line));
            i += 1;
        } else {
            return Err(err(line, format!("unrecognised symbol {c}")));
        }
    }
    Ok(out)
}

const KEYWORDS: &[&str] = &[
    "skip", "st", "stw", "st8", "st16", "st32", "if", "else", "while", "break", "continue",
    "raise", "return", "tick", "var", "in", "with", "handle", "lds", "ldw", "ld8", "ld16", "ld32",
    "@base", "@top", "@biw", "true", "false", "fun", "export", "inline",
];

struct Parser {
    toks: Vec<(Tok, usize)>,
    pos: usize,
}

impl Parser {
    fn line(&self) -> usize {
        self.toks
            .get(self.pos)
            .or(self.toks.last())
            .map_or(0, |t| t.1)
    }

    fn err<T>(&self, msg: impl Into<String>) -> Result<T, WeldError> {
        Err(WeldError::Parse {
            line: self.line(),
            msg: msg.into(),
        })
    }

    fn peek(&self) -> Option<&Tok> {
        self.toks.get(self.pos).map(|t| &t.0)
    }

    fn peek_at(&self, k: usize) -> Option<&Tok> {
        self.toks.get(self.pos + k).map(|t| &t.0)
    }

    fn is_sym(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Sym(x)) if x == s)
    }

    fn is_kw(&self, s: &str) -> bool {
        matches!(self.peek(), Some(Tok::Word(x)) if x == s)
    }

    fn eat_sym(&mut self, s: &str) -> Result<(), WeldError> {
        if self.is_sym(s) {
            self.pos += 1;
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {:?}", self.peek()))
        }
    }

    fn eat_kw(&mut self, s: &str) -> Result<(), WeldError> {
        if self.is_kw(s) {
            self.pos += 1;
            Ok(())
        } else {
            self.err(format!("expected `{s}`, found {:?}", self.peek()))
        }
    }

    fn ident(&mut self) -> Result<String, WeldError> {
        match self.peek() {
            Some(Tok::Word(w)) if !KEYWORDS.contains(&w.as_str()) && !w.starts_with('@') => {
                let w = w.clone();
                self.pos += 1;
                Ok(w)
            }
            t => self.err(format!("expected identifier, found {t:?}")),
        }
    }

    fn nat(&mut self) -> Result<u64, WeldError> {
        match self.peek() {
            Some(Tok::Num(n)) => {
                let n = *n;
                self.pos += 1;
                Ok(n)
            }
            t => self.err(format!("expected number, found {t:?}")),
        }
    }

    /// `ShapeNT`: an integer `n >= 1` or `{s, ...}`; only flat shapes are accepted.
    fn shape(&mut self) -> Result<usize, WeldError> {
        if self.is_sym("{") {
            self.pos += 1;
            let mut n = 0;
            loop {
                if self.shape()? != 1 {
                    return self.err("nested shapes are outside the weld fragment");
                }
                n += 1;
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            self.eat_sym("}")?;
            Ok(n)
        } else {
            let n = self.nat()?;
            if n == 0 {
                return self.err("shape 0");
            }
            Ok(n as usize)
        }
    }

    fn shape_ahead(&self) -> bool {
        matches!(self.peek(), Some(Tok::Num(_))) || self.is_sym("{")
    }

    fn program(&mut self) -> Result<PanProgram, WeldError> {
        let mut funs = Vec::new();
        while self.peek().is_some() {
            if self.is_kw("inline") {
                self.pos += 1;
            }
            let export = self.is_kw("export");
            if export {
                self.pos += 1;
            }
            self.eat_kw("fun")?;
            let ret = if self.shape_ahead() { self.shape()? } else { 1 };
            let name = self.ident()?;
            self.eat_sym("(")?;
            let mut params = Vec::new();
            if !self.is_sym(")") {
                loop {
                    let sh = if self.shape_ahead() { self.shape()? } else { 1 };
                    params.push((self.ident()?, sh));
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
            }
            self.eat_sym(")")?;
            self.eat_sym("{")?;
            let body = self.prog()?;
            funs.push(PFun {
                name,
                export,
                ret,
                params,
                body,
            });
        }
        Ok(PanProgram { funs })
    }

    /// `ProgNT` up to and including the closing `}`.
    fn prog(&mut self) -> Result<Vec<PStmt>, WeldError> {
        let mut out = Vec::new();
        loop {
            if self.is_sym("}") {
                self.pos += 1;
                return Ok(out);
            }
            if self.peek().is_none() {
                return self.err("unexpected end of input");
            }
            if self.is_kw("if") {
                self.pos += 1;
                let c = self.exp()?;
                self.eat_sym("{")?;
                let t = self.prog()?;
                let e = if self.is_kw("else") {
                    self.pos += 1;
                    self.eat_sym("{")?;
                    self.prog()?
                } else {
                    Vec::new()
                };
                out.push(PStmt::If(c, t, e));
                continue;
            }
            if self.is_kw("while") {
                self.pos += 1;
                let c = self.exp()?;
                self.eat_sym("{")?;
                let b = self.prog()?;
                out.push(PStmt::While(c, b));
                continue;
            }
            let s = self.stmt()?;
            self.eat_sym(";")?;
            out.push(s);
        }
    }

    fn args(&mut self) -> Result<Vec<PExp>, WeldError> {
        self.eat_sym("(")?;
        let mut a = Vec::new();
        if !self.is_sym(")") {
            loop {
                a.push(self.exp()?);
                if self.is_sym(",") {
                    self.pos += 1;
                } else {
                    break;
                }
            }
        }
        self.eat_sym(")")?;
        Ok(a)
    }

    fn stmt(&mut self) -> Result<PStmt, WeldError> {
        if self.is_kw("skip") {
            self.pos += 1;
            return Ok(PStmt::Skip);
        }
        if self.is_kw("break") {
            self.pos += 1;
            return Ok(PStmt::Break);
        }
        if self.is_kw("continue") {
            self.pos += 1;
            return Ok(PStmt::Continue);
        }
        if self.is_kw("var") {
            self.pos += 1;
            let sh = if self.shape_ahead() { self.shape()? } else { 1 };
            let x = self.ident()?;
            self.eat_sym("=")?;
            let is_call = matches!(self.peek(), Some(Tok::Word(w)) if !KEYWORDS.contains(&w.as_str()) && !w.starts_with('@'))
                && matches!(self.peek_at(1), Some(Tok::Sym(s)) if s == "(");
            if is_call {
                let f = self.ident()?;
                let a = self.args()?;
                return Ok(PStmt::DecCall(x, sh, f, a));
            }
            return Ok(PStmt::Dec(x, sh, self.exp()?));
        }
        if self.is_kw("st") {
            self.pos += 1;
            let a = self.exp()?;
            self.eat_sym(",")?;
            return Ok(PStmt::Store(a, self.exp()?));
        }
        if self.is_kw("return") {
            self.pos += 1;
            return Ok(PStmt::Return(self.exp()?));
        }
        if self.is_kw("raise") {
            self.pos += 1;
            let eid = self.ident()?;
            return Ok(PStmt::Raise(eid, self.exp()?));
        }
        if self.is_sym("{") {
            self.pos += 1;
            return Ok(PStmt::Block(self.prog()?));
        }
        let x = self.ident()?;
        if self.is_sym("(") {
            let a = self.args()?;
            return Ok(PStmt::Call(x, a));
        }
        self.eat_sym("=")?;
        let is_call = matches!(self.peek(), Some(Tok::Word(w)) if !KEYWORDS.contains(&w.as_str()) && !w.starts_with('@'))
            && matches!(self.peek_at(1), Some(Tok::Sym(s)) if s == "(");
        if is_call {
            let f = self.ident()?;
            let a = self.args()?;
            return Ok(PStmt::AssignCall(x, f, a));
        }
        Ok(PStmt::Assign(x, self.exp()?))
    }

    fn exp(&mut self) -> Result<PExp, WeldError> {
        let e = self.exp_eq()?;
        if self.is_sym("||") || self.is_sym("&&") {
            return self.err("`&&`/`||` are outside the weld fragment (use `&`/`|` on 0/1 words)");
        }
        Ok(e)
    }

    fn exp_eq(&mut self) -> Result<PExp, WeldError> {
        let a = self.exp_cmp()?;
        for (s, op) in [("==", PCmp::Equal), ("!=", PCmp::NotEqual)] {
            if self.is_sym(s) {
                let save = self.pos;
                self.pos += 1;
                match self.exp_cmp() {
                    Ok(b) => return Ok(PExp::Cmp(op, Box::new(a), Box::new(b))),
                    Err(_) => {
                        self.pos = save;
                        return Ok(a);
                    }
                }
            }
        }
        Ok(a)
    }

    fn exp_cmp(&mut self) -> Result<PExp, WeldError> {
        let a = self.exp_load()?;
        // (token, op, swap operands)
        const OPS: [(&str, PCmp, bool); 8] = [
            ("<", PCmp::Less, false),
            (">", PCmp::Less, true),
            (">=", PCmp::NotLess, false),
            ("<=", PCmp::NotLess, true),
            ("<+", PCmp::Lower, false),
            (">+", PCmp::Lower, true),
            (">=+", PCmp::NotLower, false),
            ("<=+", PCmp::NotLower, true),
        ];
        for (s, op, swap) in OPS {
            if self.is_sym(s) {
                let save = self.pos;
                self.pos += 1;
                return match self.exp_load() {
                    Ok(b) => Ok(if swap {
                        PExp::Cmp(op, Box::new(b), Box::new(a))
                    } else {
                        PExp::Cmp(op, Box::new(a), Box::new(b))
                    }),
                    Err(_) => {
                        self.pos = save;
                        Ok(a)
                    }
                };
            }
        }
        Ok(a)
    }

    fn exp_load(&mut self) -> Result<PExp, WeldError> {
        if self.is_kw("lds") {
            self.pos += 1;
            if self.shape()? != 1 {
                return self.err("only `lds 1` loads are in the weld fragment");
            }
            return Ok(PExp::Load(Box::new(self.exp_or()?)));
        }
        if self.is_kw("ld8") || self.is_kw("ld32") {
            return self.err("byte/word32 loads are outside the weld fragment");
        }
        self.exp_or()
    }

    fn left_assoc(
        &mut self,
        ops: &[(&str, PBin)],
        next: fn(&mut Self) -> Result<PExp, WeldError>,
    ) -> Result<PExp, WeldError> {
        let mut a = next(self)?;
        'outer: loop {
            for (s, op) in ops {
                if self.is_sym(s) {
                    self.pos += 1;
                    let b = next(self)?;
                    a = PExp::Bin(*op, Box::new(a), Box::new(b));
                    continue 'outer;
                }
            }
            return Ok(a);
        }
    }

    fn exp_or(&mut self) -> Result<PExp, WeldError> {
        self.left_assoc(&[("|", PBin::Or)], Self::exp_xor)
    }

    fn exp_xor(&mut self) -> Result<PExp, WeldError> {
        self.left_assoc(&[("^", PBin::Xor)], Self::exp_and)
    }

    fn exp_and(&mut self) -> Result<PExp, WeldError> {
        self.left_assoc(&[("&", PBin::And)], Self::exp_shift)
    }

    fn exp_shift(&mut self) -> Result<PExp, WeldError> {
        let mut a = self.exp_add()?;
        loop {
            let op = if self.is_sym("<<") {
                PShift::Lsl
            } else if self.is_sym(">>>") {
                PShift::Lsr
            } else if self.is_sym(">>") {
                PShift::Asr
            } else if self.is_sym("#>>") {
                return self.err("rotation is outside the weld fragment");
            } else {
                return Ok(a);
            };
            self.pos += 1;
            let n = self.nat()?;
            a = PExp::Shift(op, Box::new(a), n.min(u32::MAX as u64) as u32);
        }
    }

    fn exp_add(&mut self) -> Result<PExp, WeldError> {
        self.left_assoc(&[("+", PBin::Add), ("-", PBin::Sub)], Self::exp_mul)
    }

    fn exp_mul(&mut self) -> Result<PExp, WeldError> {
        self.left_assoc(&[("*", PBin::Mul)], Self::exp_base)
    }

    fn exp_base(&mut self) -> Result<PExp, WeldError> {
        let mut e = match self.peek().cloned() {
            Some(Tok::Sym(s)) if s == "(" => {
                self.pos += 1;
                let e = self.exp()?;
                self.eat_sym(")")?;
                e
            }
            Some(Tok::Sym(s)) if s == "!" => {
                self.pos += 1;
                let e = self.exp_base()?;
                PExp::Cmp(PCmp::Equal, Box::new(PExp::Const(0)), Box::new(e))
            }
            Some(Tok::Sym(s)) if s == "<" => {
                self.pos += 1;
                let mut a = Vec::new();
                loop {
                    a.push(self.exp()?);
                    if self.is_sym(",") {
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                self.eat_sym(">")?;
                PExp::Struct(a)
            }
            Some(Tok::Num(n)) => {
                self.pos += 1;
                PExp::Const(n)
            }
            Some(Tok::Word(w)) if w == "true" => {
                self.pos += 1;
                PExp::Const(1)
            }
            Some(Tok::Word(w)) if w == "false" => {
                self.pos += 1;
                PExp::Const(0)
            }
            Some(Tok::Word(w)) if w == "@base" => {
                self.pos += 1;
                PExp::Base
            }
            Some(Tok::Word(_)) => PExp::Var(self.ident()?),
            t => return self.err(format!("expected expression, found {t:?}")),
        };
        while self.is_sym(".") {
            self.pos += 1;
            e = PExp::Field(self.nat()? as usize, Box::new(e));
        }
        Ok(e)
    }
}

/// Parse `panLang` concrete syntax (the weld fragment).
pub fn parse_pancake(src: &str) -> Result<PanProgram, WeldError> {
    let toks = lex_pancake(src)?;
    let mut p = Parser { toks, pos: 0 };
    p.program()
}

// ============================================================================
// 2. Reference interpreter (`panSem` on 64-bit words)
// ============================================================================

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PVal {
    W(u64),
    S(Vec<PVal>),
}

impl PVal {
    fn shape(&self) -> usize {
        match self {
            PVal::W(_) => 1,
            PVal::S(v) => v.len(),
        }
    }

    pub fn word(&self) -> Result<u64, WeldError> {
        match self {
            PVal::W(w) => Ok(*w),
            PVal::S(_) => Err(WeldError::Pan("expected a word, found a struct".into())),
        }
    }

    pub fn flatten(&self, out: &mut Vec<u64>) {
        match self {
            PVal::W(w) => out.push(*w),
            PVal::S(v) => v.iter().for_each(|x| x.flatten(out)),
        }
    }
}

pub fn eval_pbin(op: PBin, a: u64, b: u64) -> u64 {
    match op {
        PBin::Add => a.wrapping_add(b),
        PBin::Sub => a.wrapping_sub(b),
        PBin::Mul => a.wrapping_mul(b),
        PBin::And => a & b,
        PBin::Or => a | b,
        PBin::Xor => a ^ b,
    }
}

pub fn eval_pcmp(op: PCmp, a: u64, b: u64) -> u64 {
    u64::from(match op {
        PCmp::Equal => a == b,
        PCmp::NotEqual => a != b,
        PCmp::Less => (a as i64) < (b as i64),
        PCmp::NotLess => (a as i64) >= (b as i64),
        PCmp::Lower => a < b,
        PCmp::NotLower => a >= b,
    })
}

/// `word_sh`: shifts by `n >= 64` are an error in `panSem` (`None`).
pub fn eval_pshift(op: PShift, a: u64, n: u32) -> Option<u64> {
    if n >= 64 {
        return None;
    }
    Some(match op {
        PShift::Lsl => a << n,
        PShift::Lsr => a >> n,
        PShift::Asr => ((a as i64) >> n) as u64,
    })
}

enum Flow {
    Normal,
    Break,
    Continue,
    Return(PVal),
}

/// Big-step `panSem` interpreter for the weld fragment, with a step budget (`tick`s).
pub struct PanMachine<'a> {
    prog: &'a PanProgram,
    pub mem: HashMap<u64, u64>,
    pub base: u64,
    pub fuel: u64,
    depth: usize,
}

impl<'a> PanMachine<'a> {
    pub fn new(prog: &'a PanProgram) -> Self {
        Self {
            prog,
            mem: HashMap::new(),
            base: 1 << 20,
            fuel: 1 << 32,
            depth: 0,
        }
    }

    /// Call `name` on word arguments laid out as its parameters' shapes.
    pub fn run(&mut self, name: &str, flat: &[u64]) -> Result<PVal, WeldError> {
        let f = self
            .prog
            .get(name)
            .ok_or_else(|| WeldError::Pan(format!("no function {name}")))?;
        let mut it = flat.iter().copied();
        let mut args = Vec::new();
        for (_, sh) in &f.params {
            let ws: Vec<u64> = (0..*sh).map_while(|_| it.next()).collect();
            if ws.len() != *sh {
                return Err(WeldError::Pan("argument count".into()));
            }
            args.push(if *sh == 1 {
                PVal::W(ws[0])
            } else {
                PVal::S(ws.into_iter().map(PVal::W).collect())
            });
        }
        if it.next().is_some() {
            return Err(WeldError::Pan("argument count".into()));
        }
        self.call(name, args)
    }

    fn call(&mut self, name: &str, args: Vec<PVal>) -> Result<PVal, WeldError> {
        let f = self
            .prog
            .get(name)
            .ok_or_else(|| WeldError::Pan(format!("no function {name}")))?;
        if f.params.len() != args.len()
            || f.params
                .iter()
                .zip(&args)
                .any(|((_, s), a)| *s != a.shape())
        {
            return Err(WeldError::Pan(format!("call shape mismatch for {name}")));
        }
        self.depth += 1;
        if self.depth > 256 {
            return Err(WeldError::Pan("call depth".into()));
        }
        let mut env: Vec<(String, PVal)> =
            f.params.iter().map(|(n, _)| n.clone()).zip(args).collect();
        let r = self.block(&f.body, &mut env)?;
        self.depth -= 1;
        match r {
            Flow::Return(v) if v.shape() == f.ret => Ok(v),
            Flow::Return(_) => Err(WeldError::Pan(format!("{name} returned the wrong shape"))),
            _ => Err(WeldError::Pan(format!(
                "{name} fell off its end without `return`"
            ))),
        }
    }

    fn lookup(env: &[(String, PVal)], x: &str) -> Result<PVal, WeldError> {
        env.iter()
            .rev()
            .find(|(n, _)| n == x)
            .map(|(_, v)| v.clone())
            .ok_or_else(|| WeldError::Pan(format!("unbound {x}")))
    }

    fn exp(&mut self, e: &PExp, env: &[(String, PVal)]) -> Result<PVal, WeldError> {
        Ok(match e {
            PExp::Const(c) => PVal::W(*c),
            PExp::Var(x) => Self::lookup(env, x)?,
            PExp::Base => PVal::W(self.base),
            PExp::Struct(es) => PVal::S(
                es.iter()
                    .map(|e| self.exp(e, env))
                    .collect::<Result<_, _>>()?,
            ),
            PExp::Field(i, e) => match self.exp(e, env)? {
                PVal::S(mut v) if *i < v.len() => v.swap_remove(*i),
                _ => return Err(WeldError::Pan("field of a non-struct".into())),
            },
            PExp::Load(a) => {
                let a = self.exp(a, env)?.word()?;
                if a % 8 != 0 {
                    return Err(WeldError::Pan(format!("unaligned load {a:#x}")));
                }
                PVal::W(
                    *self
                        .mem
                        .get(&a)
                        .ok_or_else(|| WeldError::Pan(format!("load of unwritten {a:#x}")))?,
                )
            }
            PExp::Bin(op, a, b) => PVal::W(eval_pbin(
                *op,
                self.exp(a, env)?.word()?,
                self.exp(b, env)?.word()?,
            )),
            PExp::Cmp(op, a, b) => PVal::W(eval_pcmp(
                *op,
                self.exp(a, env)?.word()?,
                self.exp(b, env)?.word()?,
            )),
            PExp::Shift(op, a, n) => PVal::W(
                eval_pshift(*op, self.exp(a, env)?.word()?, *n)
                    .ok_or_else(|| WeldError::Pan(format!("shift by {n} >= 64")))?,
            ),
        })
    }

    fn assign(env: &mut [(String, PVal)], x: &str, v: PVal) -> Result<(), WeldError> {
        let slot = env
            .iter_mut()
            .rev()
            .find(|(n, _)| n == x)
            .ok_or_else(|| WeldError::Pan(format!("assign to undeclared {x}")))?;
        if slot.1.shape() != v.shape() {
            return Err(WeldError::Pan(format!("assign shape mismatch for {x}")));
        }
        slot.1 = v;
        Ok(())
    }

    fn block(&mut self, stmts: &[PStmt], env: &mut Vec<(String, PVal)>) -> Result<Flow, WeldError> {
        let mark = env.len();
        let r = self.stmts(stmts, env);
        env.truncate(mark);
        r
    }

    fn stmts(&mut self, stmts: &[PStmt], env: &mut Vec<(String, PVal)>) -> Result<Flow, WeldError> {
        for s in stmts {
            if self.fuel == 0 {
                return Err(WeldError::Pan("out of fuel".into()));
            }
            self.fuel -= 1;
            match s {
                PStmt::Skip => {}
                PStmt::Dec(x, sh, e) => {
                    let v = self.exp(e, env)?;
                    if v.shape() != *sh {
                        return Err(WeldError::Pan(format!("declared shape of {x}")));
                    }
                    env.push((x.clone(), v));
                }
                PStmt::DecCall(x, sh, f, a) => {
                    let args = a
                        .iter()
                        .map(|e| self.exp(e, env))
                        .collect::<Result<Vec<_>, _>>()?;
                    let v = self.call(f, args)?;
                    if v.shape() != *sh {
                        return Err(WeldError::Pan(format!("declared shape of {x}")));
                    }
                    env.push((x.clone(), v));
                }
                PStmt::Assign(x, e) => {
                    let v = self.exp(e, env)?;
                    Self::assign(env, x, v)?;
                }
                PStmt::AssignCall(x, f, a) => {
                    let args = a
                        .iter()
                        .map(|e| self.exp(e, env))
                        .collect::<Result<Vec<_>, _>>()?;
                    let v = self.call(f, args)?;
                    Self::assign(env, x, v)?;
                }
                PStmt::Call(f, a) => {
                    let args = a
                        .iter()
                        .map(|e| self.exp(e, env))
                        .collect::<Result<Vec<_>, _>>()?;
                    self.call(f, args)?;
                }
                PStmt::Store(a, v) => {
                    let a = self.exp(a, env)?.word()?;
                    let v = self.exp(v, env)?.word()?;
                    if a % 8 != 0 {
                        return Err(WeldError::Pan(format!("unaligned store {a:#x}")));
                    }
                    self.mem.insert(a, v);
                }
                PStmt::If(c, t, e) => {
                    let branch = if self.exp(c, env)?.word()? != 0 { t } else { e };
                    match self.block(branch, env)? {
                        Flow::Normal => {}
                        f => return Ok(f),
                    }
                }
                PStmt::While(c, b) => loop {
                    if self.fuel == 0 {
                        return Err(WeldError::Pan("out of fuel".into()));
                    }
                    self.fuel -= 1;
                    if self.exp(c, env)?.word()? == 0 {
                        break;
                    }
                    match self.block(b, env)? {
                        Flow::Normal | Flow::Continue => {}
                        Flow::Break => break,
                        f @ Flow::Return(_) => return Ok(f),
                    }
                },
                PStmt::Break => return Ok(Flow::Break),
                PStmt::Continue => return Ok(Flow::Continue),
                PStmt::Return(e) => return Ok(Flow::Return(self.exp(e, env)?)),
                PStmt::Raise(eid, _) => {
                    return Err(WeldError::Pan(format!("uncaught exception {eid}")));
                }
                PStmt::Block(b) => match self.block(b, env)? {
                    Flow::Normal => {}
                    f => return Ok(f),
                },
            }
        }
        Ok(Flow::Normal)
    }
}

// ============================================================================
// 3. The open region hypergraph
// ============================================================================

/// Port types. `Word` is a 64-bit machine word, `Field` a canonical `F_p` element, `Index` a
/// table address (a word that only feeds `Lookup` ports of a `Box`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Ty {
    Word,
    Field,
    Index,
}

/// A value reference inside a region: an input of the region, or output `k` of node `n`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Port {
    In(u32),
    Out(u32, u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WOp {
    Bin(PBin),
    Cmp(PCmp),
    /// Quotient and remainder of restoring division (`d = 0` gives `(2^64 - 1, a)`).
    Div,
    Rem,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Const(u64),
    Word(WOp, Port, Port),
    Shift(PShift, Port, u32),
    /// `pred != 0` runs `arms[0]`, else `arms[1]`; both arms take `args` and have equal outputs.
    Gamma {
        pred: Port,
        args: Vec<Port>,
        arms: Box<[Region; 2]>,
    },
    /// `body` applied `trip` times to `args` (its inputs and outputs are the carries).
    Theta {
        trip: u32,
        args: Vec<Port>,
        body: Box<Region>,
    },
    /// Word to field: `w mod p`.
    Embed(Port),
    /// Field to word: the canonical representative. `bits` is the proof-side bound `< 2^bits`.
    Narrow {
        bits: u32,
        arg: Port,
    },
    /// An `F_p` open hypergraph (catgrad tensor graph, `to_optic` training step, Catena field kernel).
    Box {
        label: String,
        hg: Box<OpenHypergraph>,
        args: Vec<Port>,
    },
}

/// A single-entry single-exit region: typed inputs, topologically ordered nodes, outputs.
#[derive(Clone, Debug, PartialEq, Eq, Default)]
pub struct Region {
    pub inputs: Vec<Ty>,
    pub nodes: Vec<Node>,
    pub outputs: Vec<Port>,
}

/// Run-time value of a port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Val {
    W(u64),
    F(Fp),
}

impl Val {
    pub fn as_word(self) -> u64 {
        match self {
            Val::W(w) => w,
            Val::F(f) => f.value(),
        }
    }

    pub fn as_fp(self) -> Fp {
        match self {
            Val::W(w) => Fp::new(w),
            Val::F(f) => f,
        }
    }
}

/// Restoring long division, the semantics of `udivrem` in the emitted Pancake.
pub fn udivrem(a: u64, d: u64) -> (u64, u64) {
    a.checked_div(d)
        .zip(a.checked_rem(d))
        .unwrap_or((u64::MAX, a))
}

impl WOp {
    pub fn eval(self, a: u64, b: u64) -> u64 {
        match self {
            WOp::Bin(op) => eval_pbin(op, a, b),
            WOp::Cmp(op) => eval_pcmp(op, a, b),
            WOp::Div => udivrem(a, b).0,
            WOp::Rem => udivrem(a, b).1,
        }
    }
}

fn box_in_ty(s: Sort) -> Ty {
    match s {
        Sort::Field => Ty::Field,
        Sort::Index => Ty::Index,
    }
}

impl Region {
    pub fn num_inputs(&self) -> usize {
        self.inputs.len()
    }

    /// Type of output `k` of node `n`, without building the whole output list.
    fn node_out_ty(&self, n: usize, k: usize) -> Option<Ty> {
        match &self.nodes[n] {
            Node::Const(_) | Node::Word(..) | Node::Shift(..) | Node::Narrow { .. } => {
                (k == 0).then_some(Ty::Word)
            }
            Node::Embed(_) => (k == 0).then_some(Ty::Field),
            Node::Gamma { arms, .. } => {
                let p = *arms[0].outputs.get(k)?;
                arms[0].port_ty(p, arms[0].nodes.len()).ok()
            }
            Node::Theta { body, .. } => body.inputs.get(k).copied(),
            Node::Box { hg, .. } => (k < hg.outputs().len()).then_some(Ty::Field),
        }
    }

    /// Output types of node `n` (requires the node to be well formed).
    pub fn node_out_tys(&self, n: usize) -> Vec<Ty> {
        match &self.nodes[n] {
            Node::Const(_) | Node::Word(..) | Node::Shift(..) | Node::Narrow { .. } => {
                vec![Ty::Word]
            }
            Node::Embed(_) => vec![Ty::Field],
            Node::Gamma { arms, .. } => arms[0].output_tys(),
            Node::Theta { body, .. } => body.inputs.clone(),
            Node::Box { hg, .. } => vec![Ty::Field; hg.outputs().len()],
        }
    }

    fn port_ty(&self, p: Port, upto: usize) -> Result<Ty, WeldError> {
        match p {
            Port::In(i) => self
                .inputs
                .get(i as usize)
                .copied()
                .ok_or_else(|| WeldError::Port(format!("input {i} out of range"))),
            Port::Out(n, k) => {
                if n as usize >= upto {
                    return Err(WeldError::Port(format!("node {n} used before definition")));
                }
                self.node_out_ty(n as usize, k as usize)
                    .ok_or_else(|| WeldError::Port(format!("node {n} has no output {k}")))
            }
        }
    }

    pub fn output_tys(&self) -> Vec<Ty> {
        self.outputs
            .iter()
            .map(|p| self.port_ty(*p, self.nodes.len()).unwrap_or(Ty::Word))
            .collect()
    }

    /// Type-check every port, boundary and loop carry, recursively.
    pub fn check(&self) -> Result<(), WeldError> {
        let want = |r: &Self, p: Port, n: usize, t: Ty, what: &str| -> Result<(), WeldError> {
            let got = r.port_ty(p, n)?;
            if got == t {
                Ok(())
            } else {
                Err(WeldError::Port(format!(
                    "{what}: expected {t:?}, found {got:?} at {p:?}"
                )))
            }
        };
        for (n, node) in self.nodes.iter().enumerate() {
            match node {
                Node::Const(_) => {}
                Node::Word(_, a, b) => {
                    want(self, *a, n, Ty::Word, "word op")?;
                    want(self, *b, n, Ty::Word, "word op")?;
                }
                Node::Shift(_, a, k) => {
                    want(self, *a, n, Ty::Word, "shift")?;
                    if *k >= 64 {
                        return Err(WeldError::Port(format!(
                            "shift by {k} >= 64 is an error in panSem"
                        )));
                    }
                }
                Node::Embed(a) => want(self, *a, n, Ty::Word, "embed")?,
                Node::Narrow { arg, bits } => {
                    want(self, *arg, n, Ty::Field, "narrow")?;
                    if *bits > MAX_PROOF_BITS {
                        return Err(WeldError::Width(format!("narrow to {bits} bits")));
                    }
                }
                Node::Gamma { pred, args, arms } => {
                    want(self, *pred, n, Ty::Word, "gamma predicate")?;
                    let tys = args
                        .iter()
                        .map(|p| self.port_ty(*p, n))
                        .collect::<Result<Vec<_>, _>>()?;
                    for arm in arms.iter() {
                        if arm.inputs != tys {
                            return Err(WeldError::Port(format!(
                                "gamma arm inputs {:?} != args {tys:?}",
                                arm.inputs
                            )));
                        }
                        arm.check()?;
                    }
                    if arms[0].output_tys() != arms[1].output_tys() {
                        return Err(WeldError::Port("gamma arms disagree on outputs".into()));
                    }
                }
                Node::Theta { args, body, .. } => {
                    let tys = args
                        .iter()
                        .map(|p| self.port_ty(*p, n))
                        .collect::<Result<Vec<_>, _>>()?;
                    if body.inputs != tys {
                        return Err(WeldError::LoopCarry(format!(
                            "theta body inputs {:?} != args {tys:?}",
                            body.inputs
                        )));
                    }
                    body.check()?;
                    if body.output_tys() != body.inputs {
                        return Err(WeldError::LoopCarry(format!(
                            "theta carries: body outputs {:?} != inputs {:?}",
                            body.output_tys(),
                            body.inputs
                        )));
                    }
                }
                Node::Box { hg, args, label } => {
                    hg.validate()?;
                    if args.len() != hg.inputs().len() {
                        return Err(WeldError::Port(format!(
                            "box {label}: {} args for {} inputs",
                            args.len(),
                            hg.inputs().len()
                        )));
                    }
                    for (a, s) in args.iter().zip(hg.input_sorts()) {
                        want(self, *a, n, box_in_ty(s), "box argument")?;
                    }
                    if hg.output_sorts().iter().any(|s| *s != Sort::Field) {
                        return Err(WeldError::Port(format!("box {label}: index-sorted output")));
                    }
                }
            }
        }
        for p in &self.outputs {
            self.port_ty(*p, self.nodes.len())?;
        }
        Ok(())
    }

    /// Denotational semantics (Pancake word semantics; `F_p` inside boxes).
    pub fn eval(&self, ins: &[Val]) -> Result<Vec<Val>, WeldError> {
        self.eval_in(ins, false)
    }

    /// [`Region::eval`], refusing what the circuit has no honest witness for on the path the
    /// inputs take (untaken `Gamma` arms are not evaluated): a division or remainder by zero, a
    /// subtraction that underflows, a `Narrow` of a value wider than its bound
    /// ([`WeldError::Witness`]). These are the cases in which the circuit's gadgets cannot be
    /// satisfied with the region's value (`divremW_sound`: `d > 0`; the subtraction gadget ranges
    /// `x - y`; `checkRange_sound`: `< 2^bits`). Width errors are the lowering's, decided before.
    pub fn eval_honest(&self, ins: &[Val]) -> Result<Vec<Val>, WeldError> {
        self.eval_in(ins, true)
    }

    fn eval_in(&self, ins: &[Val], honest: bool) -> Result<Vec<Val>, WeldError> {
        if ins.len() != self.inputs.len() {
            return Err(WeldError::Port(format!(
                "{} inputs for {}",
                ins.len(),
                self.inputs.len()
            )));
        }
        let mut vals: Vec<Vec<Val>> = Vec::with_capacity(self.nodes.len());
        let get = |vals: &Vec<Vec<Val>>, p: Port| -> Val {
            match p {
                Port::In(i) => ins[i as usize],
                Port::Out(n, k) => vals[n as usize][k as usize],
            }
        };
        for node in &self.nodes {
            let out = match node {
                Node::Const(c) => vec![Val::W(*c)],
                Node::Word(op, a, b) => {
                    let (x, y) = (get(&vals, *a).as_word(), get(&vals, *b).as_word());
                    if honest {
                        match op {
                            WOp::Div | WOp::Rem if y == 0 => {
                                return Err(WeldError::Witness("division by zero".into()));
                            }
                            WOp::Bin(PBin::Sub) if x < y => {
                                return Err(WeldError::Witness(format!(
                                    "word subtraction underflow ({x} - {y})"
                                )));
                            }
                            _ => {}
                        }
                    }
                    vec![Val::W(op.eval(x, y))]
                }
                Node::Shift(op, a, k) => {
                    let w = eval_pshift(*op, get(&vals, *a).as_word(), *k)
                        .ok_or_else(|| WeldError::Port(format!("shift by {k} >= 64")))?;
                    vec![Val::W(w)]
                }
                Node::Embed(a) => vec![Val::F(Fp::new(get(&vals, *a).as_word()))],
                Node::Narrow { arg, bits } => {
                    let v = get(&vals, *arg).as_fp().value();
                    if honest && bitlen(v) > *bits {
                        return Err(WeldError::Witness(format!("narrow: {v} does not fit {bits} bits")));
                    }
                    vec![Val::W(v)]
                }
                Node::Gamma { pred, args, arms } => {
                    let a: Vec<Val> = args.iter().map(|p| get(&vals, *p)).collect();
                    let arm = if get(&vals, *pred).as_word() != 0 {
                        &arms[0]
                    } else {
                        &arms[1]
                    };
                    arm.eval_in(&a, honest)?
                }
                Node::Theta { trip, args, body } => {
                    let mut c: Vec<Val> = args.iter().map(|p| get(&vals, *p)).collect();
                    for _ in 0..*trip {
                        c = body.eval_in(&c, honest)?;
                    }
                    c
                }
                Node::Box { hg, args, .. } => {
                    let a: Vec<Fp> = args.iter().map(|p| get(&vals, *p).as_fp()).collect();
                    hg.eval(&a)?.into_iter().map(Val::F).collect()
                }
            };
            vals.push(out);
        }
        Ok(self.outputs.iter().map(|p| get(&vals, *p)).collect())
    }

    /// Sequential composition `self ; g` (outputs of `self` feed the inputs of `g`).
    pub fn seq(&self, g: &Region) -> Result<Region, WeldError> {
        if self.output_tys() != g.inputs {
            return Err(WeldError::Port(format!(
                "seq boundary {:?} != {:?}",
                self.output_tys(),
                g.inputs
            )));
        }
        let mut b = RegionBuilder::new(self.inputs.clone());
        let ins = b.inputs();
        let mid = b.call(self, &ins)?;
        let out = b.call(g, &mid)?;
        Ok(b.finish(out))
    }

    /// Monoidal product: inputs and outputs concatenated.
    pub fn par(&self, g: &Region) -> Result<Region, WeldError> {
        let mut b = RegionBuilder::new([self.inputs.clone(), g.inputs.clone()].concat());
        let ins = b.inputs();
        let (l, r) = ins.split_at(self.inputs.len());
        let mut out = b.call(self, l)?;
        out.extend(b.call(g, r)?);
        Ok(b.finish(out))
    }

    /// Number of nodes, counted through nested regions.
    pub fn deep_node_count(&self) -> usize {
        self.nodes
            .iter()
            .map(|n| match n {
                Node::Gamma { arms, .. } => {
                    1 + arms[0].deep_node_count() + arms[1].deep_node_count()
                }
                Node::Theta { body, .. } => 1 + body.deep_node_count(),
                _ => 1,
            })
            .sum()
    }
}

/// Incremental region construction; [`RegionBuilder::call`] inlines a region (composition).
pub struct RegionBuilder {
    r: Region,
}

impl RegionBuilder {
    pub fn new(inputs: Vec<Ty>) -> Self {
        Self {
            r: Region {
                inputs,
                nodes: Vec::new(),
                outputs: Vec::new(),
            },
        }
    }

    pub fn inputs(&self) -> Vec<Port> {
        (0..self.r.inputs.len() as u32).map(Port::In).collect()
    }

    pub fn push(&mut self, n: Node) -> Vec<Port> {
        let id = self.r.nodes.len() as u32;
        self.r.nodes.push(n);
        let k = self.r.node_out_tys(id as usize).len() as u32;
        (0..k).map(|k| Port::Out(id, k)).collect()
    }

    pub fn push1(&mut self, n: Node) -> Port {
        self.push(n)[0]
    }

    pub fn constant(&mut self, c: u64) -> Port {
        self.push1(Node::Const(c))
    }

    pub fn word(&mut self, op: WOp, a: Port, b: Port) -> Port {
        self.push1(Node::Word(op, a, b))
    }

    pub fn port_ty(&self, p: Port) -> Result<Ty, WeldError> {
        self.r.port_ty(p, self.r.nodes.len())
    }

    /// Inline `g` with its inputs bound to `args`.
    pub fn call(&mut self, g: &Region, args: &[Port]) -> Result<Vec<Port>, WeldError> {
        if args.len() != g.inputs.len() {
            return Err(WeldError::Port(format!(
                "call: {} args for {} inputs",
                args.len(),
                g.inputs.len()
            )));
        }
        let base = self.r.nodes.len() as u32;
        let map = |p: Port| match p {
            Port::In(i) => args[i as usize],
            Port::Out(n, k) => Port::Out(base + n, k),
        };
        for node in &g.nodes {
            let n = match node {
                Node::Const(c) => Node::Const(*c),
                Node::Word(op, a, b) => Node::Word(*op, map(*a), map(*b)),
                Node::Shift(op, a, k) => Node::Shift(*op, map(*a), *k),
                Node::Embed(a) => Node::Embed(map(*a)),
                Node::Narrow { bits, arg } => Node::Narrow {
                    bits: *bits,
                    arg: map(*arg),
                },
                Node::Gamma { pred, args, arms } => Node::Gamma {
                    pred: map(*pred),
                    args: args.iter().map(|p| map(*p)).collect(),
                    arms: arms.clone(),
                },
                Node::Theta { trip, args, body } => Node::Theta {
                    trip: *trip,
                    args: args.iter().map(|p| map(*p)).collect(),
                    body: body.clone(),
                },
                Node::Box { label, hg, args } => Node::Box {
                    label: label.clone(),
                    hg: hg.clone(),
                    args: args.iter().map(|p| map(*p)).collect(),
                },
            };
            self.r.nodes.push(n);
        }
        Ok(g.outputs.iter().map(|p| map(*p)).collect())
    }

    pub fn finish(mut self, outputs: Vec<Port>) -> Region {
        self.r.outputs = outputs;
        self.r
    }
}

// ============================================================================
// 4. Front ends: Pancake -> Region, Catena -> Region
// ============================================================================

#[derive(Clone, Debug)]
enum Sym {
    W(Port),
    S(Vec<Sym>),
}

impl Sym {
    fn shape(&self) -> usize {
        match self {
            Sym::W(_) => 1,
            Sym::S(v) => v.len(),
        }
    }

    fn word(&self) -> Result<Port, WeldError> {
        match self {
            Sym::W(p) => Ok(*p),
            Sym::S(_) => Err(WeldError::Unsupported(
                "struct where a word was expected".into(),
            )),
        }
    }

    fn flatten(&self, out: &mut Vec<Port>) {
        match self {
            Sym::W(p) => out.push(*p),
            Sym::S(v) => v.iter().for_each(|s| s.flatten(out)),
        }
    }

    /// Rebuild a symbol of this shape from a flat port stream.
    fn rebuild(&self, it: &mut impl Iterator<Item = Port>) -> Sym {
        match self {
            Sym::W(_) => Sym::W(it.next().expect("flat port stream")),
            Sym::S(v) => Sym::S(v.iter().map(|s| s.rebuild(it)).collect()),
        }
    }
}

struct PanLower<'a> {
    prog: &'a PanProgram,
    depth: usize,
}

fn assigned_vars(stmts: &[PStmt], out: &mut Vec<String>) {
    for s in stmts {
        match s {
            // A redeclaration shadows the name for the rest of the block: treat it as a write.
            PStmt::Assign(x, _)
            | PStmt::AssignCall(x, ..)
            | PStmt::Dec(x, ..)
            | PStmt::DecCall(x, ..) => out.push(x.clone()),
            PStmt::If(_, t, e) => {
                assigned_vars(t, out);
                assigned_vars(e, out);
            }
            PStmt::While(_, b) | PStmt::Block(b) => assigned_vars(b, out),
            _ => {}
        }
    }
}

fn const_of(b: &RegionBuilder, p: Port) -> Option<u64> {
    match p {
        Port::Out(n, 0) => match b.r.nodes[n as usize] {
            Node::Const(c) => Some(c),
            _ => None,
        },
        _ => None,
    }
}

impl PanLower<'_> {
    fn exp(
        &mut self,
        b: &mut RegionBuilder,
        e: &PExp,
        env: &[(String, Sym)],
    ) -> Result<Sym, WeldError> {
        Ok(match e {
            PExp::Const(c) => Sym::W(b.constant(*c)),
            PExp::Var(x) => env
                .iter()
                .rev()
                .find(|(n, _)| n == x)
                .map(|(_, s)| s.clone())
                .ok_or_else(|| WeldError::Pan(format!("unbound {x}")))?,
            PExp::Struct(es) => Sym::S(
                es.iter()
                    .map(|e| self.exp(b, e, env))
                    .collect::<Result<_, _>>()?,
            ),
            PExp::Field(i, e) => match self.exp(b, e, env)? {
                Sym::S(mut v) if *i < v.len() => v.swap_remove(*i),
                _ => return Err(WeldError::Pan("field of a non-struct".into())),
            },
            PExp::Bin(op, x, y) => {
                let (x, y) = (self.exp(b, x, env)?.word()?, self.exp(b, y, env)?.word()?);
                Sym::W(b.word(WOp::Bin(*op), x, y))
            }
            PExp::Cmp(op, x, y) => {
                let (x, y) = (self.exp(b, x, env)?.word()?, self.exp(b, y, env)?.word()?);
                Sym::W(b.word(WOp::Cmp(*op), x, y))
            }
            PExp::Shift(op, x, k) => {
                let x = self.exp(b, x, env)?.word()?;
                Sym::W(b.push1(Node::Shift(*op, x, *k)))
            }
            PExp::Load(_) | PExp::Base => {
                return Err(WeldError::Unsupported(
                    "memory access in a region-lowered function".into(),
                ));
            }
        })
    }

    fn call(
        &mut self,
        b: &mut RegionBuilder,
        f: &str,
        args: &[PExp],
        env: &[(String, Sym)],
    ) -> Result<Sym, WeldError> {
        let fun = self
            .prog
            .get(f)
            .ok_or_else(|| WeldError::Pan(format!("no function {f}")))?;
        let a = args
            .iter()
            .map(|e| self.exp(b, e, env))
            .collect::<Result<Vec<_>, _>>()?;
        if fun.params.len() != a.len()
            || fun.params.iter().zip(&a).any(|((_, s), v)| *s != v.shape())
        {
            return Err(WeldError::Pan(format!("call shape mismatch for {f}")));
        }
        self.depth += 1;
        if self.depth > 64 {
            return Err(WeldError::Unsupported("recursion".into()));
        }
        let mut fenv: Vec<(String, Sym)> =
            fun.params.iter().map(|(n, _)| n.clone()).zip(a).collect();
        let r = self.body(b, &fun.body, &mut fenv)?;
        self.depth -= 1;
        if r.shape() != fun.ret {
            return Err(WeldError::Pan(format!("{f} returned the wrong shape")));
        }
        Ok(r)
    }

    /// A function body: statements then a final `return`.
    fn body(
        &mut self,
        b: &mut RegionBuilder,
        stmts: &[PStmt],
        env: &mut Vec<(String, Sym)>,
    ) -> Result<Sym, WeldError> {
        let (last, init) = stmts
            .split_last()
            .ok_or_else(|| WeldError::Unsupported("empty function body".into()))?;
        let PStmt::Return(e) = last else {
            return Err(WeldError::Unsupported(
                "a region-lowered function must end with `return`".into(),
            ));
        };
        self.stmts(b, init, env)?;
        self.exp(b, e, env)
    }

    /// Lower `stmts` as a sub-region over the flattened environment; returns its region.
    fn arm(
        &mut self,
        b: &RegionBuilder,
        stmts: &[PStmt],
        env: &[(String, Sym)],
    ) -> Result<Region, WeldError> {
        let mut flat = Vec::new();
        env.iter().for_each(|(_, s)| s.flatten(&mut flat));
        let tys = flat
            .iter()
            .map(|p| b.port_ty(*p))
            .collect::<Result<Vec<_>, _>>()?;
        let mut ab = RegionBuilder::new(tys);
        let mut it = ab.inputs().into_iter();
        let mut aenv: Vec<(String, Sym)> = env
            .iter()
            .map(|(n, s)| (n.clone(), s.rebuild(&mut it)))
            .collect();
        let mark = aenv.len();
        self.stmts(&mut ab, stmts, &mut aenv)?;
        aenv.truncate(mark);
        let mut out = Vec::new();
        aenv.iter().for_each(|(_, s)| s.flatten(&mut out));
        Ok(ab.finish(out))
    }

    fn rebind(env: &mut [(String, Sym)], outs: &[Port]) {
        let mut it = outs.iter().copied();
        for (_, s) in env.iter_mut() {
            *s = s.rebuild(&mut it);
        }
    }

    fn set(env: &mut [(String, Sym)], x: &str, v: Sym) -> Result<(), WeldError> {
        let slot = env
            .iter_mut()
            .rev()
            .find(|(n, _)| n == x)
            .ok_or_else(|| WeldError::Pan(format!("assign to undeclared {x}")))?;
        if slot.1.shape() != v.shape() {
            return Err(WeldError::Pan(format!("assign shape mismatch for {x}")));
        }
        slot.1 = v;
        Ok(())
    }

    /// Lower `stmts` into the current scope (their `var`s stay bound; callers truncate).
    fn stmts(
        &mut self,
        b: &mut RegionBuilder,
        stmts: &[PStmt],
        env: &mut Vec<(String, Sym)>,
    ) -> Result<(), WeldError> {
        for s in stmts {
            match s {
                PStmt::Skip => {}
                PStmt::Dec(x, sh, e) => {
                    let v = self.exp(b, e, env)?;
                    if v.shape() != *sh {
                        return Err(WeldError::Pan(format!("declared shape of {x}")));
                    }
                    env.push((x.clone(), v));
                }
                PStmt::DecCall(x, sh, f, a) => {
                    let v = self.call(b, f, a, env)?;
                    if v.shape() != *sh {
                        return Err(WeldError::Pan(format!("declared shape of {x}")));
                    }
                    env.push((x.clone(), v));
                }
                PStmt::Assign(x, e) => {
                    let v = self.exp(b, e, env)?;
                    Self::set(env, x, v)?;
                }
                PStmt::AssignCall(x, f, a) => {
                    let v = self.call(b, f, a, env)?;
                    Self::set(env, x, v)?;
                }
                PStmt::Call(f, a) => {
                    self.call(b, f, a, env)?;
                }
                PStmt::Block(body) => {
                    let mark = env.len();
                    self.stmts(b, body, env)?;
                    env.truncate(mark);
                }
                PStmt::If(c, t, e) => {
                    let pred = self.exp(b, c, env)?.word()?;
                    let arms = [self.arm(b, t, env)?, self.arm(b, e, env)?];
                    let mut flat = Vec::new();
                    env.iter().for_each(|(_, s)| s.flatten(&mut flat));
                    let outs = b.push(Node::Gamma {
                        pred,
                        args: flat,
                        arms: Box::new(arms),
                    });
                    Self::rebind(env, &outs);
                }
                PStmt::While(c, body) => {
                    let (trip, _) = self.counted_loop(b, c, body, env)?;
                    let region = self.arm(b, body, env)?;
                    let mut flat = Vec::new();
                    env.iter().for_each(|(_, s)| s.flatten(&mut flat));
                    let outs = b.push(Node::Theta {
                        trip,
                        args: flat,
                        body: Box::new(region),
                    });
                    Self::rebind(env, &outs);
                }
                PStmt::Store(..) => {
                    return Err(WeldError::Unsupported(
                        "`st` in a region-lowered function".into(),
                    ));
                }
                PStmt::Return(_) => {
                    return Err(WeldError::Unsupported(
                        "`return` before the end of the function".into(),
                    ));
                }
                PStmt::Break | PStmt::Continue => {
                    return Err(WeldError::Unsupported(
                        "`break`/`continue` (only counted loops lower to theta)".into(),
                    ));
                }
                PStmt::Raise(..) => {
                    return Err(WeldError::Unsupported(
                        "`raise` in a region-lowered function".into(),
                    ));
                }
            }
        }
        Ok(())
    }

    /// Recognise `while i < N { ...; i = i + 1; }` (`<` or `<+`) with `i` statically known and
    /// assigned only by the final increment; returns the trip count.
    fn counted_loop(
        &mut self,
        b: &RegionBuilder,
        c: &PExp,
        body: &[PStmt],
        env: &[(String, Sym)],
    ) -> Result<(u32, String), WeldError> {
        let unsupported = || {
            WeldError::Unsupported(
                "only counted loops `while i < N { ...; i = i + 1; }` lower to theta".into(),
            )
        };
        let PExp::Cmp(op @ (PCmp::Less | PCmp::Lower), lhs, rhs) = c else {
            return Err(unsupported());
        };
        let (PExp::Var(i), PExp::Const(n)) = (&**lhs, &**rhs) else {
            return Err(unsupported());
        };
        let Some(PStmt::Assign(x, PExp::Bin(PBin::Add, inc_l, inc_r))) = body.last() else {
            return Err(unsupported());
        };
        if x != i || **inc_l != PExp::Var(i.clone()) || **inc_r != PExp::Const(1) {
            return Err(unsupported());
        }
        let mut assigned = Vec::new();
        assigned_vars(&body[..body.len() - 1], &mut assigned);
        if assigned.contains(i) {
            return Err(unsupported());
        }
        let start = env
            .iter()
            .rev()
            .find(|(name, _)| name == i)
            .and_then(|(_, s)| s.word().ok())
            .and_then(|p| const_of(b, p));
        let Some(i0) = start else {
            return Err(WeldError::Unsupported(format!(
                "loop counter {i} is not a known constant"
            )));
        };
        let trip = if *op == PCmp::Less {
            ((*n as i64).saturating_sub(i0 as i64)).max(0) as u64
        } else {
            n.saturating_sub(i0)
        };
        let trip = u32::try_from(trip).map_err(|_| WeldError::Unsupported("trip count".into()))?;
        Ok((trip, i.clone()))
    }
}

/// Lower Pancake function `entry` (pure fragment) to a region over its flattened parameters.
pub fn pan_to_region(prog: &PanProgram, entry: &str) -> Result<Region, WeldError> {
    let f = prog
        .get(entry)
        .ok_or_else(|| WeldError::Pan(format!("no function {entry}")))?;
    let n: usize = f.params.iter().map(|(_, s)| *s).sum();
    let mut b = RegionBuilder::new(vec![Ty::Word; n]);
    let mut it = b.inputs().into_iter();
    let mut env: Vec<(String, Sym)> = f
        .params
        .iter()
        .map(|(name, sh)| {
            let s = if *sh == 1 {
                Sym::W(it.next().unwrap())
            } else {
                Sym::S((0..*sh).map(|_| Sym::W(it.next().unwrap())).collect())
            };
            (name.clone(), s)
        })
        .collect();
    let mut lw = PanLower { prog, depth: 0 };
    let r = lw.body(&mut b, &f.body, &mut env)?;
    let mut out = Vec::new();
    r.flatten(&mut out);
    let region = b.finish(out);
    region.check()?;
    Ok(region)
}

/// A single-box region around an `F_p` hypergraph (inputs `Field`/`Index` per its sorts).
pub fn box_region(label: &str, hg: OpenHypergraph) -> Result<Region, WeldError> {
    let inputs: Vec<Ty> = hg.input_sorts().into_iter().map(box_in_ty).collect();
    let mut b = RegionBuilder::new(inputs);
    let args = b.inputs();
    let outs = b.push(Node::Box {
        label: label.into(),
        hg: Box::new(hg),
        args,
    });
    let r = b.finish(outs);
    r.check()?;
    Ok(r)
}

// ============================================================================
// 5. Arrow 1: one OpenHypergraph, proved with Optic + Shout
// ============================================================================

/// Per-public-input widths for the proof: the bound of each word input. A circuit is pinned at
/// exact widths, so a `Field` or `Index` input's entry (`0` in the pinned regions) is part of
/// the lookup key too.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofSpec {
    pub input_bits: Vec<u32>,
}

/// The circuit of a region: `hg` inputs are `public ++ witness`, outputs are
/// `region outputs ++ zero checks`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionCircuit {
    pub hg: OpenHypergraph,
    pub n_public: usize,
    pub n_outputs: usize,
    pub zero_outputs: Vec<usize>,
    pub input_tys: Vec<Ty>,
    pub input_bits: Vec<u32>,
    /// The region's output types ([`Region::output_tys`]): how [`verify_region`] reads each
    /// claimed output (`Val::W` for word and index outputs, `Val::F` for field outputs).
    pub output_tys: Vec<Ty>,
    /// Static width of each word output.
    pub output_bits: Vec<Option<u32>>,
    pub range_lookups: usize,
}

fn bitlen(x: u64) -> u32 {
    64 - x.leading_zeros()
}

/// The pinned entry of `region` at the widths of `spec`, after the checks the Lean lowering
/// starts with: [`Region::check`], one width per input, and word inputs of at most
/// [`MAX_PROOF_BITS`] bits. A region the Lean lowering refuses, or one not in the bundle, has no
/// entry ([`WeldError::Load`]).
fn pinned_entry(region: &Region, spec: &ProofSpec) -> Result<&'static PinnedRegionCircuit, WeldError> {
    region.check()?;
    if spec.input_bits.len() != region.inputs.len() {
        return Err(WeldError::Port("proof spec has the wrong number of input widths".into()));
    }
    if let Some((i, b)) = region
        .inputs
        .iter()
        .zip(&spec.input_bits)
        .enumerate()
        .find(|(_, (t, b))| **t == Ty::Word && **b > MAX_PROOF_BITS)
        .map(|(i, (_, b))| (i, b))
    {
        return Err(WeldError::Width(format!("input {i} declared {b} bits")));
    }
    Ok(pinned_region(region, spec)?)
}

/// The verifier's circuit for `region`: the Lean-lowered circuit pinned for it at the widths of
/// `spec` (`Dsig.Hypergraph.Weld.lowerChecked`, the lowering `lowerChecked_sound` is about). A
/// region that is not pinned is refused.
pub fn lower_region_to_circuit(
    region: &Region,
    spec: &ProofSpec,
) -> Result<RegionCircuit, WeldError> {
    Ok(pinned_entry(region, spec)?.circuit.clone())
}

fn check_public(circ: &RegionCircuit, inputs: &[Val]) -> Result<Vec<Fp>, WeldError> {
    if circ.input_tys.len() != circ.n_public || circ.input_bits.len() != circ.n_public {
        return Err(WeldError::Port("the circuit has the wrong number of input types or widths".into()));
    }
    if inputs.len() != circ.n_public {
        return Err(WeldError::Port(format!(
            "{} public inputs for {}",
            inputs.len(),
            circ.n_public
        )));
    }
    inputs
        .iter()
        .zip(&circ.input_tys)
        .zip(&circ.input_bits)
        .enumerate()
        .map(|(i, ((v, t), b))| match (v, t) {
            (Val::W(w), Ty::Word) if bitlen(*w) <= *b => Ok(Fp::new(*w)),
            (Val::W(w), Ty::Index) if *w < FP_MODULUS => Ok(Fp::new(*w)),
            (Val::F(f), Ty::Field) => Ok(*f),
            _ => Err(WeldError::Port(format!(
                "public input {i} has the wrong type or width"
            ))),
        })
        .collect()
}

fn outputs_to_fp(circ: &RegionCircuit, outputs: &[Val]) -> Result<Vec<Fp>, WeldError> {
    if outputs.len() != circ.n_outputs
        || circ.output_tys.len() != circ.n_outputs
        || circ.output_bits.len() != circ.n_outputs
    {
        return Err(WeldError::Port("output count".into()));
    }
    let mut full: Vec<Fp> = outputs
        .iter()
        .zip(circ.output_tys.iter().zip(&circ.output_bits))
        .map(|(v, tb)| match (v, tb) {
            (Val::W(w), (Ty::Word, Some(b))) if bitlen(*w) <= *b => Ok(Fp::new(*w)),
            (Val::W(w), (Ty::Index, None)) if *w < FP_MODULUS => Ok(Fp::new(*w)),
            (Val::F(f), (Ty::Field, None)) => Ok(*f),
            _ => Err(WeldError::Port(
                "output has the wrong type or exceeds its static width".into(),
            )),
        })
        .collect::<Result<_, _>>()?;
    full.resize(circ.hg.outputs().len(), Fp::ZERO);
    Ok(full)
}

/// A proof that a region's outputs are its semantics on public inputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegionProof {
    pub inner: OpticShoutProof,
}

impl RegionProof {
    pub fn size_bytes(&self) -> usize {
        self.inner.size_bytes()
    }
}

/// The prover's full input vector (`public ++ witness`, in the order of the inputs of
/// [`lower_region_to_circuit`]`(region, spec).hg`) for `region(inputs)`: the public inputs, then
/// every witness from the pinned hint table ([`fill_witness`]). Refused, as the prover refuses,
/// when the inputs are not public inputs of the circuit or the region has no honest witness on
/// them ([`Region::eval_honest`]). [`prove_region`] proves exactly this vector; soundness tests
/// forge entries of it.
pub fn region_witness(
    region: &Region,
    spec: &ProofSpec,
    inputs: &[Val],
) -> Result<Vec<Fp>, WeldError> {
    let p = pinned_entry(region, spec)?;
    check_public(&p.circuit, inputs)?;
    region.eval_honest(inputs)?;
    fill_witness(p, inputs)
}

/// Prove `region(inputs)`: one `Optic + Shout` proof of the region's pinned circuit on the
/// witness [`region_witness`] fills. Returns the outputs (`Word` for word and index ports,
/// `Field` for field ports), checked against [`Region::eval_honest`].
pub fn prove_region(
    region: &Region,
    spec: &ProofSpec,
    inputs: &[Val],
    t: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(RegionCircuit, Vec<Val>, RegionProof), WeldError> {
    let p = pinned_entry(region, spec)?;
    check_public(&p.circuit, inputs)?;
    let reference = region.eval_honest(inputs)?;
    let mut tables: Vec<&[Fp]> = Vec::new();
    for e in (0..p.circuit.hg.ops().len()).filter(|&e| matches!(p.circuit.hg.ops()[e], Op::Lookup { .. })) {
        if !tables.contains(&p.circuit.hg.payload(e)) {
            tables.push(p.circuit.hg.payload(e));
        }
    }
    if tables.len() > 1 {
        return Err(WeldError::Unsupported(format!(
            "the circuit reads {} lookup tables; the Optic + Shout prover proves one shared table",
            tables.len()
        )));
    }
    let all_in = fill_witness(p, inputs)?;
    let circ = p.circuit.clone();
    let (full, inner) = prove_optic_with_shout(&circ.hg, &all_in, circ.n_public, t, rng)?;
    if let Some(&z) = circ.zero_outputs.iter().find(|&&z| full[z] != Fp::ZERO) {
        return Err(WeldError::Witness(format!(
            "gadget constraint {z} unsatisfied"
        )));
    }
    let outs: Vec<Val> = full[..circ.n_outputs]
        .iter()
        .zip(&circ.output_tys)
        .map(|(f, t)| {
            if *t == Ty::Field {
                Val::F(*f)
            } else {
                Val::W(f.value())
            }
        })
        .collect();
    let reference: Vec<Val> = reference
        .iter()
        .zip(&circ.output_tys)
        .map(|(v, t)| {
            if *t == Ty::Field {
                Val::F(v.as_fp())
            } else {
                *v
            }
        })
        .collect();
    if reference != outs {
        return Err(WeldError::Witness(
            "circuit outputs disagree with the region semantics".into(),
        ));
    }
    Ok((circ, outs, RegionProof { inner }))
}

/// Accept iff `outputs` is exactly `region(public_inputs)` for the circuit's region.
pub fn verify_region(
    circ: &RegionCircuit,
    public_inputs: &[Val],
    outputs: &[Val],
    proof: &RegionProof,
    t: &mut Transcript,
) -> Result<(), WeldError> {
    let pub_fp = check_public(circ, public_inputs)?;
    let full = outputs_to_fp(circ, outputs)?;
    verify_optic_with_shout(
        &circ.hg,
        &pub_fp,
        &full,
        &circ.zero_outputs,
        &proof.inner,
        t,
    )?;
    Ok(())
}

/// The Lean-lowered circuits of the pinned regions (`Dsig.Hypergraph.Weld.weldCircuits`: each
/// region lowered by `lowerChecked`, the lowering `lowerChecked_sound` is about).
pub const WELD_CIRCUITS_CBOR: &[u8] = include_bytes!("../descriptors/weld_circuits.dsig.cbor");
/// TurboSHAKE256 pin of [`WELD_CIRCUITS_CBOR`].
pub const WELD_CIRCUITS_PIN: &str = "d5e6ae42d15476751d7a019dafb39c454729a1905991124050079c4ce5d67a85";

/// One pinned region circuit: the region's name, its key ([`region_lean_term`]), its circuit, and
/// the hint of every witness input in input order (`Dsig.Hypergraph.Weld.encodeHint`, kept as the
/// dCBOR value and read by [`fill_witness`]).
#[derive(Clone, Debug)]
pub struct PinnedRegionCircuit {
    pub name: String,
    pub key: String,
    pub circuit: RegionCircuit,
    pub hints: Vec<(u32, dsig_field::dcbor::Cbor)>,
}

/// Load a pinned weld bundle `[[name, key, input_bits, hg, n_public, n_outputs, output_bits,
/// input_tys, output_tys, range_lookups, hints], ..]` (`Dsig.Hypergraph.Weld.encodeWeldEntry`).
/// Shape checks against an emitter mistake: one type and one width per public input, public
/// inputs of `Index` type on `Index` wires and the others on `Field` wires, one type and one
/// width entry per region output (a width exactly for word outputs, index outputs on `Index`
/// wires and the others on `Field` wires), every width at most [`MAX_PROOF_BITS`], the zero
/// checks the remaining outputs. That the circuit is the lowering of the keyed region
/// is what the pin fixes.
pub fn load_pinned_region_circuits(bytes: &[u8], pin_hex: &str) -> Result<Vec<PinnedRegionCircuit>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?.iter().map(weld_entry).collect()
}

fn cbor_text(c: &dsig_field::dcbor::Cbor) -> Result<String, LoadError> {
    match c {
        dsig_field::dcbor::Cbor::Text(t) => String::from_utf8(t.clone()).map_err(|_| LoadError::Shape),
        _ => Err(LoadError::Shape),
    }
}

fn cbor_u32(c: &dsig_field::dcbor::Cbor) -> Result<u32, LoadError> {
    uint(c).and_then(|n| u32::try_from(n).map_err(|_| LoadError::Shape))
}

/// One entry of the bundle, with every shape check of [`load_pinned_region_circuits`].
fn weld_entry(entry: &dsig_field::dcbor::Cbor) -> Result<PinnedRegionCircuit, LoadError> {
    use dsig_field::dcbor::Cbor;
    let text = cbor_text;
    let small = cbor_u32;
    let count = |c: &Cbor| uint(c).and_then(|n| usize::try_from(n).map_err(|_| LoadError::Shape));
    let [name, key, bits, g, n_public, n_outputs, output_bits, input_tys, output_tys, range_lookups, hints] =
        array(entry)?
    else {
        return Err(LoadError::Shape);
    };
    let hg = hypergraph_of(g)?;
    let input_bits = array(bits)?.iter().map(small).collect::<Result<Vec<_>, _>>()?;
    let output_bits = array(output_bits)?
        .iter()
        .map(|b| match array(b)? {
            [] => Ok(None),
            [b] => small(b).map(Some),
            _ => Err(LoadError::Shape),
        })
        .collect::<Result<Vec<_>, _>>()?;
    let tys = |c: &Cbor| {
        array(c)?
            .iter()
            .map(|t| match uint(t)? {
                0 => Ok(Ty::Word),
                1 => Ok(Ty::Field),
                2 => Ok(Ty::Index),
                _ => Err(LoadError::Shape),
            })
            .collect::<Result<Vec<_>, _>>()
    };
    let (input_tys, output_tys) = (tys(input_tys)?, tys(output_tys)?);
    let (n_public, n_outputs) = (count(n_public)?, count(n_outputs)?);
    let sorts = hg.input_sorts();
    let out_sorts = hg.output_sorts();
    if input_tys.len() != n_public
        || input_bits.len() != n_public
        || n_public > hg.inputs().len()
        || n_outputs > hg.outputs().len()
        || output_bits.len() != n_outputs
        || output_tys.len() != n_outputs
        || input_tys.iter().zip(&sorts).any(|(t, s)| (*t == Ty::Index) != (*s == Sort::Index))
        || output_tys
            .iter()
            .zip(&output_bits)
            .zip(&out_sorts)
            .any(|((t, b), s)| (*t == Ty::Word) != b.is_some() || (*t == Ty::Index) != (*s == Sort::Index))
        || input_bits.iter().chain(output_bits.iter().flatten()).any(|b| *b > MAX_PROOF_BITS)
    {
        return Err(LoadError::Shape);
    }
    let hints = array(hints)?
        .iter()
        .map(|h| match array(h)? {
            [w, hint] => Ok((u32::try_from(uint(w)?).map_err(|_| LoadError::Shape)?, hint.clone())),
            _ => Err(LoadError::Shape),
        })
        .collect::<Result<Vec<_>, _>>()?;
    if hints.iter().map(|(w, _)| *w).ne(hg.inputs()[n_public..].iter().copied()) {
        return Err(LoadError::Shape);
    }
    let zero_outputs = (n_outputs..hg.outputs().len()).collect();
    Ok(PinnedRegionCircuit {
        name: text(name)?,
        key: text(key)?,
        circuit: RegionCircuit {
            hg,
            n_public,
            n_outputs,
            zero_outputs,
            input_tys,
            input_bits,
            output_tys,
            output_bits,
            range_lookups: count(range_lookups)?,
        },
        hints,
    })
}

/// The pinned weld circuits, loaded once, every entry decoded and shape-checked.
pub fn pinned_region_circuits() -> &'static [PinnedRegionCircuit] {
    static BUNDLE: std::sync::OnceLock<Vec<PinnedRegionCircuit>> = std::sync::OnceLock::new();
    BUNDLE.get_or_init(|| {
        load_pinned_region_circuits(WELD_CIRCUITS_CBOR, WELD_CIRCUITS_PIN).expect("the pinned weld bundle loads")
    })
}

/// The index of [`WELD_CIRCUITS_CBOR`] (`Dsig.Hypergraph.Weld.encodeWeldIndex`): one entry per
/// bundle entry, `[digest of key, input_bits, digest of entry, offset, length]`, so a lookup
/// hashes and decodes only its own entry (Lean `weldIndex_slices`: the offsets and lengths cut
/// out exactly the entries' encodings).
pub const WELD_INDEX_CBOR: &[u8] = include_bytes!("../descriptors/weld_index.dsig.cbor");
/// TurboSHAKE256 pin of [`WELD_INDEX_CBOR`].
pub const WELD_INDEX_PIN: &str = "5b1562195da80a2a480914544ae3b20758ca4f97e08fd629d6a89c56f2ad87b8";

/// One entry of a weld index. A digest is `TurboSHAKE256(bytes, 0x21, 32)`, of the key's UTF-8
/// text and of the entry's bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WeldIndexEntry {
    pub key_digest: [u8; 32],
    pub input_bits: Vec<u32>,
    pub entry_digest: [u8; 32],
    pub offset: usize,
    pub len: usize,
}

fn digest(bytes: &[u8]) -> [u8; 32] {
    let mut h = [0u8; 32];
    dsig_field::keccak::turboshake256(bytes, 0x21, &mut h);
    h
}

fn cbor_digest(c: &dsig_field::dcbor::Cbor) -> Result<[u8; 32], LoadError> {
    match c {
        dsig_field::dcbor::Cbor::Bytes(b) => b.as_slice().try_into().map_err(|_| LoadError::Shape),
        _ => Err(LoadError::Shape),
    }
}

/// Load a pinned weld index.
pub fn load_weld_index(bytes: &[u8], pin_hex: &str) -> Result<Vec<WeldIndexEntry>, LoadError> {
    let item = pinned_cbor(bytes, pin_hex)?;
    array(&item)?
        .iter()
        .map(|e| {
            let [key, bits, entry, offset, len] = array(e)? else {
                return Err(LoadError::Shape);
            };
            let size = |c| uint(c).and_then(|n| usize::try_from(n).map_err(|_| LoadError::Shape));
            Ok(WeldIndexEntry {
                key_digest: cbor_digest(key)?,
                input_bits: array(bits)?.iter().map(cbor_u32).collect::<Result<_, _>>()?,
                entry_digest: cbor_digest(entry)?,
                offset: size(offset)?,
                len: size(len)?,
            })
        })
        .collect()
}

/// The position in `index` of the entry for `key` at `input_bits`.
fn index_position(index: &[WeldIndexEntry], key: &str, input_bits: &[u32]) -> Result<usize, LoadError> {
    let d = digest(key.as_bytes());
    index.iter().position(|e| e.key_digest == d && e.input_bits == input_bits).ok_or(LoadError::Unpinned)
}

/// The entry `e` of `bundle`: its bytes checked against its digest, decoded canonically and
/// shape-checked as by [`load_pinned_region_circuits`]. Its key and widths must be the ones it
/// was looked up by.
fn indexed_entry(bundle: &[u8], e: &WeldIndexEntry, key: &str) -> Result<PinnedRegionCircuit, LoadError> {
    let bytes = e.offset.checked_add(e.len).and_then(|end| bundle.get(e.offset..end)).ok_or(LoadError::Shape)?;
    let p = weld_entry(&digested_cbor(bytes, &e.entry_digest)?)?;
    if p.key != key || p.circuit.input_bits != e.input_bits {
        return Err(LoadError::Shape);
    }
    Ok(p)
}

/// The entry of `bundle` that `index` lists for `key` at `input_bits`, checked as by
/// [`pinned_region`]; an unlisted key or width is refused.
pub fn indexed_region(
    bundle: &[u8],
    index: &[WeldIndexEntry],
    key: &str,
    input_bits: &[u32],
) -> Result<PinnedRegionCircuit, LoadError> {
    indexed_entry(bundle, &index[index_position(index, key, input_bits)?], key)
}

/// The pinned index, and each entry once it has been looked up.
fn weld_index() -> &'static (Vec<WeldIndexEntry>, Vec<std::sync::OnceLock<Result<PinnedRegionCircuit, LoadError>>>) {
    static INDEX: std::sync::OnceLock<(Vec<WeldIndexEntry>, Vec<std::sync::OnceLock<Result<PinnedRegionCircuit, LoadError>>>)> =
        std::sync::OnceLock::new();
    INDEX.get_or_init(|| {
        let ix = load_weld_index(WELD_INDEX_CBOR, WELD_INDEX_PIN).expect("the pinned weld index loads");
        let cells = ix.iter().map(|_| std::sync::OnceLock::new()).collect();
        (ix, cells)
    })
}

/// The pinned entry of `region` at the widths of `spec`; an unpinned region is refused. Only the
/// index and this entry are hashed and decoded: the entry's bytes are checked against the digest
/// the pinned index gives for it.
pub fn pinned_region(region: &Region, spec: &ProofSpec) -> Result<&'static PinnedRegionCircuit, LoadError> {
    let key = region_lean_term(region);
    let (ix, cells) = weld_index();
    let i = index_position(ix, &key, &spec.input_bits)?;
    match cells[i].get_or_init(|| indexed_entry(WELD_CIRCUITS_CBOR, &ix[i], &key)) {
        Ok(p) if p.key == key => Ok(p),
        Ok(_) => Err(LoadError::Shape),
        Err(e) => Err(e.clone()),
    }
}

/// The pinned circuit of `region` at the widths of `spec`; an unpinned region is refused.
pub fn pinned_region_circuit(region: &Region, spec: &ProofSpec) -> Result<&'static RegionCircuit, LoadError> {
    pinned_region(region, spec).map(|p| &p.circuit)
}

/// The prover's input vector (`public ++ witness`) of a pinned circuit on `inputs`: the public
/// values as [`check_public`] reads them, then every witness from its hint, in creation order
/// (wire ids): each edge is evaluated once its sources are known, each hint once the wires it
/// reads are. A hint that reads a wire not yet known, or a malformed hint, is an error. The hints
/// only feed the honest prover; the circuit's constraints decide what verifies.
pub fn fill_witness(p: &PinnedRegionCircuit, inputs: &[Val]) -> Result<Vec<Fp>, WeldError> {
    use dsig_field::dcbor::Cbor;
    let circ = &p.circuit;
    let g = &circ.hg;
    let public = check_public(circ, inputs)?;
    let mut vals: Vec<Option<Fp>> = vec![None; g.num_wires()];
    for (w, v) in g.inputs().iter().zip(&public) {
        vals[*w as usize] = Some(*v);
    }
    let bad = |what: &str| WeldError::Witness(format!("witness hint: {what}"));
    fn nat(c: &Cbor) -> Option<u64> {
        match c {
            Cbor::Uint(n) => Some(*n),
            _ => None,
        }
    }
    fn expr(c: &Cbor, vals: &[Option<Fp>]) -> Option<u64> {
        let Cbor::Array(xs) = c else { return None };
        let (tag, rest) = xs.split_first()?;
        let e = |i: usize| rest.get(i).and_then(|c| expr(c, vals));
        let n = |i: usize| rest.get(i).and_then(nat);
        Some(match (nat(tag)?, rest.len()) {
            (0, 1) => vals.get(usize::try_from(n(0)?).ok()?).copied().flatten()?.value(),
            (1, 1) => n(0)?,
            (2, 2) => e(0)?.saturating_sub(e(1)?),
            (3, 2) => e(0)?.checked_div(e(1)?).unwrap_or(0),
            (4, 2) => e(0)?.checked_rem(e(1)?).unwrap_or(0),
            (5, 2) => e(0)?.checked_shr(u32::try_from(n(1)?).ok()?).unwrap_or(0),
            (6, 2) => e(0)? & n(1)?,
            (7, 2) => e(0)?.checked_add(n(1)?)?,
            (8, 2) => u64::from(e(0)? < e(1)?),
            (9, 2) => u64::from(e(0)? == e(1)?),
            (10, 2) => {
                let (a, b) = (e(0)?, e(1)?);
                if a < b { b - 1 - a } else { a - b }
            }
            (11, 2) => {
                let (bits, a) = (n(0)?, e(1)?);
                if bits < 64 && a >> bits != 0 { 0 } else { a }
            }
            _ => return None,
        })
    }
    let hint = |c: &Cbor, vals: &[Option<Fp>]| -> Option<Fp> {
        let Cbor::Array(xs) = c else { return None };
        match xs.as_slice() {
            [Cbor::Uint(0), e] => Some(Fp::new(expr(e, vals)?)),
            [Cbor::Uint(1), x, y] => {
                let get = |c: &Cbor| vals.get(usize::try_from(nat(c)?).ok()?).copied().flatten();
                let d = get(x)? - get(y)?;
                Some(if d == Fp::ZERO { Fp::ZERO } else { d.inverse() })
            }
            _ => None,
        }
    };
    let mut next = 0;
    for e in 0..=g.ops().len() {
        // The hints of witnesses created before this edge: those below its first target, or, for
        // an edge without targets, those it reads.
        let bound = if e < g.ops().len() {
            match g.targets(e).first() {
                Some(t) => *t,
                None => g.sources(e).iter().max().map_or(0, |w| w + 1),
            }
        } else {
            u32::MAX
        };
        while next < p.hints.len() && p.hints[next].0 < bound {
            let (w, h) = &p.hints[next];
            vals[*w as usize] = Some(hint(h, &vals).ok_or_else(|| bad("reads an unknown wire or is malformed"))?);
            next += 1;
        }
        if e == g.ops().len() {
            break;
        }
        let ins: Vec<Fp> = g
            .sources(e)
            .iter()
            .map(|w| vals[*w as usize].ok_or_else(|| bad("an edge reads a wire before it is known")))
            .collect::<Result<_, _>>()?;
        let mut outs = vec![Fp::ZERO; g.targets(e).len()];
        g.ops()[e].eval(g.payload(e), &ins, &mut outs, e)?;
        for (w, o) in g.targets(e).iter().zip(outs) {
            vals[*w as usize] = Some(o);
        }
    }
    g.inputs().iter().map(|w| vals[*w as usize].ok_or_else(|| bad("a witness input has no hint"))).collect()
}

/// The regions of the pinned weld bundle, read back from their keys ([`region_of_lean_term`]),
/// with their names and the widths they are pinned at.
pub fn pinned_regions() -> Result<Vec<(String, Region, ProofSpec)>, WeldError> {
    pinned_region_circuits()
        .iter()
        .map(|p| {
            let r = region_of_lean_term(&p.key)?;
            Ok((p.name.clone(), r, ProofSpec { input_bits: p.circuit.input_bits.clone() }))
        })
        .collect()
}

/// The region of a Lean term in the form [`region_lean_term`] renders (and only that form): the
/// inverse of `region_lean_term`, which renders the result back to the same text. A `Box`
/// netlist's payloads are laid out in edge order, so an op's `at` must be its payload's offset
/// in that layout; the netlist must pass `validate`.
pub fn region_of_lean_term(src: &str) -> Result<Region, WeldError> {
    struct P<'a> {
        s: &'a str,
    }
    fn err(what: &str, rest: &str) -> WeldError {
        WeldError::Parse { line: 0, msg: format!("region term: expected {what} at `{}`", &rest[..rest.len().min(40)]) }
    }
    impl P<'_> {
        fn eat(&mut self, t: &str) -> Result<(), WeldError> {
            self.s = self.s.strip_prefix(t).ok_or_else(|| err(t, self.s))?;
            Ok(())
        }
        fn try_eat(&mut self, t: &str) -> bool {
            self.s.strip_prefix(t).map(|r| self.s = r).is_some()
        }
        fn num<T: std::str::FromStr>(&mut self) -> Result<T, WeldError> {
            let n = self.s.bytes().take_while(u8::is_ascii_digit).count();
            let (d, r) = self.s.split_at(n);
            let v = d.parse().map_err(|_| err("a number", self.s))?;
            self.s = r;
            Ok(v)
        }
        fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> Result<T, WeldError>) -> Result<Vec<T>, WeldError> {
            self.eat("[")?;
            let mut out = Vec::new();
            if self.try_eat("]") {
                return Ok(out);
            }
            loop {
                out.push(f(self)?);
                if self.try_eat("]") {
                    return Ok(out);
                }
                self.eat(", ")?;
            }
        }
        fn fp(&mut self) -> Result<Fp, WeldError> {
            self.eat("(Fp61.ofNat ")?;
            let v = Fp::from_canonical(self.num()?).ok_or_else(|| err("a canonical field element", self.s))?;
            self.eat(")")?;
            Ok(v)
        }
        fn port(&mut self) -> Result<Port, WeldError> {
            if self.try_eat("(.inp ") {
                let i = self.num()?;
                self.eat(")")?;
                Ok(Port::In(i))
            } else {
                self.eat("(.out ")?;
                let n = self.num()?;
                self.eat(" ")?;
                let k = self.num()?;
                self.eat(")")?;
                Ok(Port::Out(n, k))
            }
        }
        fn pick<T: Copy>(&mut self, opts: &[(&str, T)]) -> Result<T, WeldError> {
            for (t, v) in opts {
                if self.try_eat(t) {
                    return Ok(*v);
                }
            }
            Err(err(opts[0].0, self.s))
        }
        fn ty(&mut self) -> Result<Ty, WeldError> {
            self.pick(&[(".word", Ty::Word), (".field", Ty::Field), (".index", Ty::Index)])
        }
        fn op(&mut self) -> Result<Op, WeldError> {
            if self.try_eat(".add") {
                return Ok(Op::Add);
            }
            if self.try_eat(".mul") {
                return Ok(Op::Mul);
            }
            let op = if self.try_eat("(.const ") {
                Op::Const(self.fp()?)
            } else if self.try_eat("(.scale ") {
                Op::Scale(self.fp()?)
            } else if self.try_eat("(.matVec ") {
                let rows = self.num()?;
                self.eat(" ")?;
                let cols = self.num()?;
                self.eat(" ")?;
                Op::MatVec { rows, cols, at: self.num()? }
            } else if self.try_eat("(.varMatVec ") {
                let rows = self.num()?;
                self.eat(" ")?;
                let cols = self.num()?;
                self.eat(" ")?;
                Op::VarMatVec { rows, cols, transpose: self.pick(&[("true", true), ("false", false)])? }
            } else if self.try_eat("(.outer ") {
                let rows = self.num()?;
                self.eat(" ")?;
                Op::Outer { rows, cols: self.num()? }
            } else if self.try_eat("(.rankOneUpdate ") {
                let d = self.num()?;
                self.eat(" ")?;
                Op::RankOneUpdate { d, alpha: self.fp()? }
            } else {
                self.eat("(.lookup ")?;
                let len = self.num()?;
                self.eat(" ")?;
                Op::Lookup { len, at: self.num()? }
            };
            self.eat(")")?;
            Ok(op)
        }
        fn net(&mut self) -> Result<OpenHypergraph, WeldError> {
            self.eat("({ wires := ")?;
            let wires = self.list(|p| p.pick(&[(".field", Sort::Field), (".index", Sort::Index)]))?;
            self.eat(", edges := ")?;
            let edges = self.list(|p| {
                p.eat("⟨")?;
                let op = p.op()?;
                p.eat(", ")?;
                let pl = p.list(P::fp)?;
                p.eat(", ")?;
                let srcs = p.list(P::num::<u32>)?;
                p.eat(", ")?;
                let tgts = p.list(P::num::<u32>)?;
                p.eat("⟩")?;
                Ok((op, pl, srcs, tgts))
            })?;
            self.eat(", inputs := ")?;
            let inputs = self.list(P::num::<u32>)?;
            self.eat(", outputs := ")?;
            let outputs = self.list(P::num::<u32>)?;
            self.eat(" } : Net)")?;
            let offsets_ok = edges
                .iter()
                .scan(0usize, |at, (op, pl, _, _)| {
                    let ok = op.payload_len() == 0 || op.with_at(*at) == *op;
                    *at += pl.len();
                    Some(ok)
                })
                .all(|ok| ok);
            if !offsets_ok {
                return Err(err("payload offsets in edge order", self.s));
            }
            let g = crate::open_hypergraph::loader::hypergraph_of_netlist(wires, edges, inputs, outputs)?;
            Ok(g)
        }
        fn node(&mut self) -> Result<Node, WeldError> {
            let n = if self.try_eat("(.const ") {
                Node::Const(self.num()?)
            } else if self.try_eat("(.word ") {
                let op = if self.try_eat("(.bin ") {
                    let b = self.pick(&[
                        (".add", PBin::Add),
                        (".sub", PBin::Sub),
                        (".mul", PBin::Mul),
                        (".and", PBin::And),
                        (".or", PBin::Or),
                        (".xor", PBin::Xor),
                    ])?;
                    self.eat(")")?;
                    WOp::Bin(b)
                } else if self.try_eat("(.cmp ") {
                    let c = self.pick(&[
                        (".equal", PCmp::Equal),
                        (".notEqual", PCmp::NotEqual),
                        (".lower", PCmp::Lower),
                        (".notLower", PCmp::NotLower),
                        (".less", PCmp::Less),
                        (".notLess", PCmp::NotLess),
                    ])?;
                    self.eat(")")?;
                    WOp::Cmp(c)
                } else {
                    self.pick(&[(".div", WOp::Div), (".rem", WOp::Rem)])?
                };
                self.eat(" ")?;
                let a = self.port()?;
                self.eat(" ")?;
                Node::Word(op, a, self.port()?)
            } else if self.try_eat("(.shift ") {
                let s = self.pick(&[(".lsl", PShift::Lsl), (".lsr", PShift::Lsr), (".asr", PShift::Asr)])?;
                self.eat(" ")?;
                let a = self.port()?;
                self.eat(" ")?;
                Node::Shift(s, a, self.num()?)
            } else if self.try_eat("(.gamma ") {
                let pred = self.port()?;
                self.eat(" ")?;
                let args = self.list(P::port)?;
                self.eat(" ")?;
                let t = self.region()?;
                self.eat(" ")?;
                Node::Gamma { pred, args, arms: Box::new([t, self.region()?]) }
            } else if self.try_eat("(.theta ") {
                let trip = self.num()?;
                self.eat(" ")?;
                let args = self.list(P::port)?;
                self.eat(" ")?;
                Node::Theta { trip, args, body: Box::new(self.region()?) }
            } else if self.try_eat("(.embed ") {
                Node::Embed(self.port()?)
            } else if self.try_eat("(.narrow ") {
                let bits = self.num()?;
                self.eat(" ")?;
                Node::Narrow { bits, arg: self.port()? }
            } else {
                self.eat("(.box ")?;
                let hg = self.net()?;
                self.eat(" ")?;
                Node::Box { label: String::new(), hg: Box::new(hg), args: self.list(P::port)? }
            };
            self.eat(")")?;
            Ok(n)
        }
        fn region(&mut self) -> Result<Region, WeldError> {
            self.eat("(Region.mk ")?;
            let inputs = self.list(P::ty)?;
            self.eat(" ")?;
            let nodes = self.list(P::node)?;
            self.eat(" ")?;
            let outputs = self.list(P::port)?;
            self.eat(")")?;
            Ok(Region { inputs, nodes, outputs })
        }
    }
    let mut p = P { s: src };
    let r = p.region()?;
    if !p.s.is_empty() {
        return Err(err("the end of the term", p.s));
    }
    Ok(r)
}

/// A region as the Lean term `Dsig.Hypergraph.Weld.Region.mk ..` (its `Box` netlists as `Net`
/// literals, labels dropped), character for character what `Dsig.Hypergraph.Weld.Region.term`
/// renders from the Lean value. It is the key by which a region's circuit is pinned, and the
/// text of the generated region files the Lean emitter lowers.
pub fn region_lean_term(r: &Region) -> String {
    fn list<T>(xs: &[T], f: impl Fn(&T) -> String) -> String {
        format!("[{}]", xs.iter().map(f).collect::<Vec<_>>().join(", "))
    }
    fn fp(f: Fp) -> String {
        format!("(Fp61.ofNat {})", f.value())
    }
    fn port(p: &Port) -> String {
        match p {
            Port::In(i) => format!("(.inp {i})"),
            Port::Out(n, k) => format!("(.out {n} {k})"),
        }
    }
    fn ty(t: &Ty) -> String {
        match t {
            Ty::Word => ".word",
            Ty::Field => ".field",
            Ty::Index => ".index",
        }
        .into()
    }
    fn op(o: &Op) -> String {
        match *o {
            Op::Const(c) => format!("(.const {})", fp(c)),
            Op::Add => ".add".into(),
            Op::Scale(c) => format!("(.scale {})", fp(c)),
            Op::Mul => ".mul".into(),
            Op::MatVec { rows, cols, at } => format!("(.matVec {rows} {cols} {at})"),
            Op::VarMatVec { rows, cols, transpose } => format!("(.varMatVec {rows} {cols} {transpose})"),
            Op::Outer { rows, cols } => format!("(.outer {rows} {cols})"),
            Op::RankOneUpdate { d, alpha } => format!("(.rankOneUpdate {d} {})", fp(alpha)),
            Op::Lookup { len, at } => format!("(.lookup {len} {at})"),
        }
    }
    fn wop(o: &WOp) -> String {
        match o {
            WOp::Bin(b) => format!(
                "(.bin {})",
                match b {
                    PBin::Add => ".add",
                    PBin::Sub => ".sub",
                    PBin::Mul => ".mul",
                    PBin::And => ".and",
                    PBin::Or => ".or",
                    PBin::Xor => ".xor",
                }
            ),
            WOp::Cmp(c) => format!(
                "(.cmp {})",
                match c {
                    PCmp::Equal => ".equal",
                    PCmp::NotEqual => ".notEqual",
                    PCmp::Less => ".less",
                    PCmp::NotLess => ".notLess",
                    PCmp::Lower => ".lower",
                    PCmp::NotLower => ".notLower",
                }
            ),
            WOp::Div => ".div".into(),
            WOp::Rem => ".rem".into(),
        }
    }
    fn net(g: &OpenHypergraph) -> String {
        let sort = |s: &Sort| if *s == Sort::Index { ".index".to_string() } else { ".field".to_string() };
        let edges: Vec<String> = (0..g.ops().len())
            .map(|e| {
                format!(
                    "⟨{}, {}, {}, {}⟩",
                    op(&g.ops()[e]),
                    list(g.payload(e), |f| fp(*f)),
                    list(g.sources(e), |w| w.to_string()),
                    list(g.targets(e), |w| w.to_string())
                )
            })
            .collect();
        format!(
            "({{ wires := {}, edges := [{}], inputs := {}, outputs := {} }} : Net)",
            list(&g.wires(), sort),
            edges.join(", "),
            list(&g.inputs(), |w| w.to_string()),
            list(&g.outputs(), |w| w.to_string())
        )
    }
    fn node(n: &Node) -> String {
        match n {
            Node::Const(c) => format!("(.const {c})"),
            Node::Word(o, a, b) => format!("(.word {} {} {})", wop(o), port(a), port(b)),
            Node::Shift(s, a, k) => {
                let s = match s {
                    PShift::Lsl => ".lsl",
                    PShift::Lsr => ".lsr",
                    PShift::Asr => ".asr",
                };
                format!("(.shift {s} {} {k})", port(a))
            }
            Node::Gamma { pred, args, arms } => format!(
                "(.gamma {} {} {} {})",
                port(pred),
                list(args, port),
                region(&arms[0]),
                region(&arms[1])
            ),
            Node::Theta { trip, args, body } => format!("(.theta {trip} {} {})", list(args, port), region(body)),
            Node::Embed(a) => format!("(.embed {})", port(a)),
            Node::Narrow { bits, arg } => format!("(.narrow {bits} {})", port(arg)),
            Node::Box { hg, args, .. } => format!("(.box {} {})", net(hg), list(args, port)),
        }
    }
    fn region(r: &Region) -> String {
        format!("(Region.mk {} {} {})", list(&r.inputs, ty), list(&r.nodes, node), list(&r.outputs, port))
    }
    region(r)
}

// ============================================================================
// 6. Arrow 2: Region -> panLang source
// ============================================================================

/// Helper functions of every emitted program (exact `F_p` and restoring division on words).
pub fn pancake_helpers() -> String {
    let p = FP_MODULUS;
    format!(
        "// x mod p for any 64-bit x, p = 2^61 - 2^54 + 1: 2^61 = 2^54 - 1 (mod p), q <= 7.
fun fp_red(1 x) {{
  var q = x >>> 61;
  var r = x - (q << 61);
  var y = (r + (q << 54)) - q;
  if y >=+ {p} {{
    y = y - {p};
  }}
  return y;
}}

fun fp_add(1 a, 1 b) {{
  var s = a + b;
  if s >=+ {p} {{
    s = s - {p};
  }}
  return s;
}}

// a b mod p for a, b < p: Horner over the 21 3-bit digits of 2b (acc * 8 < 2^64, acc + 7a < 8p).
fun fp_mul(1 a, 1 b) {{
  var acc = 0;
  var bb = b << 1;
  var c = 0;
  var k = 0;
  while k < 21 {{
    c = bb >>> 61;
    bb = bb << 3;
    acc = fp_red(acc * 8);
    acc = fp_red(acc + (a * c));
    k = k + 1;
  }}
  return acc;
}}

// Restoring division; d = 0 gives <2^64 - 1, a>.
fun 2 udivrem(1 a, 1 d) {{
  var q = 0;
  var r = 0;
  var top = 0;
  var k = 0;
  while k < 64 {{
    top = r >>> 63;
    r = (r << 1) | (a >>> 63);
    a = a << 1;
    q = q << 1;
    if (top != 0) | (r >=+ d) {{
      r = r - d;
      q = q | 1;
    }}
    k = k + 1;
  }}
  return < q, r >;
}}
"
    )
}

/// Emitted Pancake for a region: entry `name(1 i0, ..., 1 i{n-1})` returning the outputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PancakeEmission {
    pub source: String,
    pub entry: String,
    pub n_inputs: usize,
    pub n_outputs: usize,
    /// Words of `@base` memory the program uses (constants, gather tables, box wires).
    pub mem_words: usize,
    /// Loop nests emitted for tensor hyperedges (`MatVec`, `VarMatVec`, `Outer`, `RankOneUpdate`).
    pub loop_nests: usize,
}

struct Emitter {
    body: String,
    init: String,
    depth: usize,
    fresh: usize,
    mem: usize,
    loop_nests: usize,
}

fn cmp_src(op: PCmp) -> &'static str {
    match op {
        PCmp::Equal => "==",
        PCmp::NotEqual => "!=",
        PCmp::Less => "<",
        PCmp::NotLess => ">=",
        PCmp::Lower => "<+",
        PCmp::NotLower => ">=+",
    }
}

fn bin_src(op: PBin) -> &'static str {
    match op {
        PBin::Add => "+",
        PBin::Sub => "-",
        PBin::Mul => "*",
        PBin::And => "&",
        PBin::Or => "|",
        PBin::Xor => "^",
    }
}

/// How the `k`-th source/target of a hyperedge is addressed: a contiguous run of wire slots, or
/// a gather table of byte offsets (both relative to `@base`).
enum Access {
    Run(usize),
    Gather(usize),
}

impl Emitter {
    fn line(&mut self, s: &str) {
        for _ in 0..self.depth {
            self.body.push_str("  ");
        }
        self.body.push_str(s);
        self.body.push('\n');
    }

    fn name(&mut self, p: &str) -> String {
        self.fresh += 1;
        format!("{p}{}", self.fresh)
    }

    fn alloc(&mut self, words: usize) -> usize {
        let a = self.mem;
        self.mem += words;
        a
    }

    fn store_init(&mut self, slot: usize, v: u64) {
        let _ = writeln!(self.init, "  st @base + {}, {v};", slot * 8);
    }

    fn region(&mut self, r: &Region, ins: &[String]) -> Result<Vec<String>, WeldError> {
        let mut names: Vec<Vec<String>> = Vec::with_capacity(r.nodes.len());
        let get = |names: &Vec<Vec<String>>, p: Port| -> String {
            match p {
                Port::In(i) => ins[i as usize].clone(),
                Port::Out(n, k) => names[n as usize][k as usize].clone(),
            }
        };
        for node in &r.nodes {
            let out = match node {
                Node::Const(c) => {
                    let v = self.name("c");
                    self.line(&format!("var {v} = {c};"));
                    vec![v]
                }
                Node::Word(op, a, b) => {
                    let (a, b) = (get(&names, *a), get(&names, *b));
                    match op {
                        WOp::Bin(o) => {
                            let v = self.name("w");
                            self.line(&format!("var {v} = {a} {} {b};", bin_src(*o)));
                            vec![v]
                        }
                        WOp::Cmp(o) => {
                            let v = self.name("w");
                            self.line(&format!("var {v} = ({a} {} {b});", cmp_src(*o)));
                            vec![v]
                        }
                        WOp::Div | WOp::Rem => {
                            let qr = self.name("qr");
                            let v = self.name("w");
                            self.line(&format!("var 2 {qr} = udivrem({a}, {b});"));
                            self.line(&format!(
                                "var {v} = {qr}.{};",
                                if *op == WOp::Div { 0 } else { 1 }
                            ));
                            vec![v]
                        }
                    }
                }
                Node::Shift(op, a, k) => {
                    let a = get(&names, *a);
                    let v = self.name("w");
                    let s = match op {
                        PShift::Lsl => "<<",
                        PShift::Lsr => ">>>",
                        PShift::Asr => ">>",
                    };
                    self.line(&format!("var {v} = {a} {s} {k};"));
                    vec![v]
                }
                Node::Embed(a) => {
                    let a = get(&names, *a);
                    let v = self.name("f");
                    self.line(&format!("var 1 {v} = fp_red({a});"));
                    vec![v]
                }
                Node::Narrow { arg, .. } => {
                    let a = get(&names, *arg);
                    let v = self.name("w");
                    self.line(&format!("var {v} = {a};"));
                    vec![v]
                }
                Node::Gamma { pred, args, arms } => {
                    let p = get(&names, *pred);
                    let argn: Vec<String> = args.iter().map(|q| get(&names, *q)).collect();
                    let n_out = arms[0].outputs.len();
                    let outs: Vec<String> = (0..n_out).map(|_| self.name("g")).collect();
                    for o in &outs {
                        self.line(&format!("var {o} = 0;"));
                    }
                    self.line(&format!("if {p} {{"));
                    self.depth += 1;
                    let t = self.region(&arms[0], &argn)?;
                    for (o, x) in outs.iter().zip(&t) {
                        self.line(&format!("{o} = {x};"));
                    }
                    self.depth -= 1;
                    self.line("} else {");
                    self.depth += 1;
                    let e = self.region(&arms[1], &argn)?;
                    for (o, x) in outs.iter().zip(&e) {
                        self.line(&format!("{o} = {x};"));
                    }
                    self.depth -= 1;
                    self.line("}");
                    outs
                }
                Node::Theta { trip, args, body } => {
                    let carries: Vec<String> = args
                        .iter()
                        .map(|q| {
                            let a = get(&names, *q);
                            let c = self.name("t");
                            self.line(&format!("var {c} = {a};"));
                            c
                        })
                        .collect();
                    let i = self.name("i");
                    self.line(&format!("var {i} = 0;"));
                    self.line(&format!("while {i} <+ {trip} {{"));
                    self.depth += 1;
                    let outs = self.region(body, &carries)?;
                    let tmps: Vec<String> = outs
                        .iter()
                        .map(|o| {
                            let n = self.name("n");
                            self.line(&format!("var {n} = {o};"));
                            n
                        })
                        .collect();
                    for (c, n) in carries.iter().zip(&tmps) {
                        self.line(&format!("{c} = {n};"));
                    }
                    self.line(&format!("{i} = {i} + 1;"));
                    self.depth -= 1;
                    self.line("}");
                    carries
                }
                Node::Box { label, hg, args } => {
                    let argn: Vec<String> = args.iter().map(|q| get(&names, *q)).collect();
                    self.emit_box(label, hg, &argn)?
                }
            };
            names.push(out);
        }
        Ok(r.outputs.iter().map(|p| get(&names, *p)).collect())
    }

    /// Choose how to address `wires` (slots `base + w`): a run if consecutive, else a gather table.
    fn access(&mut self, base: usize, wires: &[WireId]) -> Access {
        let first = wires.first().map_or(0, |w| *w as usize);
        if wires
            .iter()
            .enumerate()
            .all(|(k, w)| *w as usize == first + k)
        {
            Access::Run(base + first)
        } else {
            let g = self.alloc(wires.len());
            for (k, w) in wires.iter().enumerate() {
                self.store_init(g + k, ((base + *w as usize) * 8) as u64);
            }
            Access::Gather(g)
        }
    }

    /// Address expression of element `idx` (a Pancake expression) under `acc`.
    fn addr(acc: &Access, idx: &str) -> String {
        match acc {
            Access::Run(s) => format!("@base + ({} + ({idx} << 3))", s * 8),
            Access::Gather(g) => format!("@base + (lds 1 @base + ({} + ({idx} << 3)))", g * 8),
        }
    }

    fn load(acc: &Access, idx: &str) -> String {
        format!("(lds 1 {})", Self::addr(acc, idx))
    }

    fn slot_load(slot: usize) -> String {
        format!("(lds 1 @base + {})", slot * 8)
    }

    /// `for v in 0..n { body(v) }`, the body tiled by 4 when `n >= 4`.
    fn counted(&mut self, v: &str, n: usize, body: &mut dyn FnMut(&mut Self, &str)) {
        self.line(&format!("{v} = 0;"));
        if n >= 4 {
            let full = n - n % 4;
            self.line(&format!("while {v} <+ {full} {{"));
            self.depth += 1;
            for u in 0..4 {
                let idx = if u == 0 {
                    v.to_string()
                } else {
                    format!("({v} + {u})")
                };
                body(self, &idx);
            }
            self.line(&format!("{v} = {v} + 4;"));
            self.depth -= 1;
            self.line("}");
        }
        self.line(&format!("while {v} <+ {n} {{"));
        self.depth += 1;
        body(self, v);
        self.line(&format!("{v} = {v} + 1;"));
        self.depth -= 1;
        self.line("}");
    }

    fn emit_box(
        &mut self,
        label: &str,
        hg: &OpenHypergraph,
        args: &[String],
    ) -> Result<Vec<String>, WeldError> {
        let layers = hg.stratify_parallel_layers()?;
        let base = self.alloc(hg.num_wires());
        let sanitized: String = label
            .chars()
            .map(|c| if c.is_ascii_alphanumeric() { c } else { '_' })
            .collect();
        self.line(&format!(
            "// box {sanitized}: {} wires, {} hyperedges",
            hg.num_wires(),
            hg.num_edges()
        ));
        for (w, a) in hg.inputs().iter().zip(args) {
            self.line(&format!("st @base + {}, {a};", (base + *w as usize) * 8));
        }
        let mut payload_slot: HashMap<(usize, u32), usize> = HashMap::new();
        for l in 1..layers.depth() {
            for &e in layers.layer(l) {
                let e = e as usize;
                let (s, t) = (hg.sources(e), hg.targets(e));
                let sl = |w: WireId| Self::slot_load(base + w as usize);
                let st = |w: WireId| (base + w as usize) * 8;
                match hg.ops()[e] {
                    Op::Const(c) => self.line(&format!("st @base + {}, {};", st(t[0]), c.value())),
                    Op::Add => {
                        self.line(&format!("bx = fp_add({}, {});", sl(s[0]), sl(s[1])));
                        self.line(&format!("st @base + {}, bx;", st(t[0])));
                    }
                    Op::Scale(c) => {
                        self.line(&format!("bx = fp_mul({}, {});", c.value(), sl(s[0])));
                        self.line(&format!("st @base + {}, bx;", st(t[0])));
                    }
                    Op::Mul => {
                        self.line(&format!("bx = fp_mul({}, {});", sl(s[0]), sl(s[1])));
                        self.line(&format!("st @base + {}, bx;", st(t[0])));
                    }
                    Op::Lookup { len, .. } => {
                        let at = hg.ops()[e].payload_at();
                        let tbl = match payload_slot.get(&(at, len)) {
                            Some(t) => *t,
                            None => {
                                let tslot = self.alloc(len as usize);
                                for (k, v) in hg.payload(e).iter().enumerate() {
                                    self.store_init(tslot + k, v.value());
                                }
                                payload_slot.insert((at, len), tslot);
                                tslot
                            }
                        };
                        self.line(&format!("bx = {};", sl(s[0])));
                        self.line(&format!("if bx >=+ {len} {{"));
                        self.line("  raise Oob bx;");
                        self.line("}");
                        self.line(&format!(
                            "st @base + {}, (lds 1 @base + ({} + (bx << 3)));",
                            st(t[0]),
                            tbl * 8
                        ));
                    }
                    Op::MatVec { rows, cols, .. } => {
                        let (r, c) = (rows as usize, cols as usize);
                        let m = self.alloc(r * c);
                        for (k, v) in hg.payload(e).iter().enumerate() {
                            self.store_init(m + k, v.value());
                        }
                        let src = self.access(base, s);
                        let dst = self.access(base, t);
                        self.loop_nests += 1;
                        self.line(&format!("// MatVec {r}x{c}"));
                        self.line("bi = 0;");
                        self.line(&format!("while bi <+ {r} {{"));
                        self.depth += 1;
                        self.line("acc = 0;");
                        let mrow = m * 8;
                        self.counted("bj", c, &mut |em, j| {
                            em.line(&format!(
                                "bx = fp_mul((lds 1 @base + ({mrow} + (((bi * {c}) + {j}) << 3))), {});",
                                Self::load(&src, j)
                            ));
                            em.line("acc = fp_add(acc, bx);");
                        });
                        self.line(&format!("st {}, acc;", Self::addr(&dst, "bi")));
                        self.line("bi = bi + 1;");
                        self.depth -= 1;
                        self.line("}");
                    }
                    Op::VarMatVec {
                        rows,
                        cols,
                        transpose,
                    } => {
                        let (r, c) = (rows as usize, cols as usize);
                        let mat = self.access(base, &s[..r * c]);
                        let vec = self.access(base, &s[r * c..]);
                        let dst = self.access(base, t);
                        self.loop_nests += 1;
                        let (outer, inner) = if transpose { (c, r) } else { (r, c) };
                        self.line(&format!(
                            "// VarMatVec {r}x{c}{}",
                            if transpose { " transposed" } else { "" }
                        ));
                        self.line("bi = 0;");
                        self.line(&format!("while bi <+ {outer} {{"));
                        self.depth += 1;
                        self.line("acc = 0;");
                        self.counted("bj", inner, &mut |em, j| {
                            let midx = if transpose {
                                format!("(({j} * {c}) + bi)")
                            } else {
                                format!("((bi * {c}) + {j})")
                            };
                            em.line(&format!(
                                "bx = fp_mul({}, {});",
                                Self::load(&mat, &midx),
                                Self::load(&vec, j)
                            ));
                            em.line("acc = fp_add(acc, bx);");
                        });
                        self.line(&format!("st {}, acc;", Self::addr(&dst, "bi")));
                        self.line("bi = bi + 1;");
                        self.depth -= 1;
                        self.line("}");
                    }
                    Op::Outer { rows, cols } => {
                        let (r, c) = (rows as usize, cols as usize);
                        let a = self.access(base, &s[..r]);
                        let b = self.access(base, &s[r..]);
                        let dst = self.access(base, t);
                        self.loop_nests += 1;
                        self.line(&format!("// Outer {r}x{c}"));
                        self.line("bi = 0;");
                        self.line(&format!("while bi <+ {r} {{"));
                        self.depth += 1;
                        self.counted("bj", c, &mut |em, j| {
                            em.line(&format!(
                                "bx = fp_mul({}, {});",
                                Self::load(&a, "bi"),
                                Self::load(&b, j)
                            ));
                            em.line(&format!(
                                "st {}, bx;",
                                Self::addr(&dst, &format!("((bi * {c}) + {j})"))
                            ));
                        });
                        self.line("bi = bi + 1;");
                        self.depth -= 1;
                        self.line("}");
                    }
                    Op::RankOneUpdate { d, alpha } => {
                        let d = d as usize;
                        let sm = self.access(base, &s[..d * d]);
                        let u = self.access(base, &s[d * d..d * d + d]);
                        let k = self.access(base, &s[d * d + d..]);
                        let dst = self.access(base, t);
                        self.loop_nests += 1;
                        self.line(&format!("// RankOneUpdate {d}x{d}"));
                        self.line("bi = 0;");
                        self.line(&format!("while bi <+ {d} {{"));
                        self.depth += 1;
                        let a = alpha.value();
                        self.counted("bj", d, &mut |em, j| {
                            let ij = format!("((bi * {d}) + {j})");
                            em.line(&format!("acc = fp_mul({a}, {});", Self::load(&sm, &ij)));
                            em.line(&format!(
                                "bx = fp_mul({}, {});",
                                Self::load(&u, "bi"),
                                Self::load(&k, j)
                            ));
                            em.line("acc = fp_add(acc, bx);");
                            em.line(&format!("st {}, acc;", Self::addr(&dst, &ij)));
                        });
                        self.line("bi = bi + 1;");
                        self.depth -= 1;
                        self.line("}");
                    }
                }
            }
        }
        Ok(hg
            .outputs()
            .iter()
            .map(|w| {
                let v = self.name("b");
                self.line(&format!(
                    "var {v} = {};",
                    Self::slot_load(base + *w as usize)
                ));
                v
            })
            .collect())
    }
}

/// Emit `region` as `panLang` source with entry function `entry`.
pub fn emit_pancake_source(region: &Region, entry: &str) -> Result<PancakeEmission, WeldError> {
    region.check()?;
    let mut em = Emitter {
        body: String::new(),
        init: String::new(),
        depth: 1,
        fresh: 0,
        mem: 0,
        loop_nests: 0,
    };
    let ins: Vec<String> = (0..region.inputs.len()).map(|i| format!("in{i}")).collect();
    let outs = em.region(region, &ins)?;
    let mut src = String::new();
    let _ = writeln!(
        src,
        "// Emitted by dsig-hypergraph pancake_catena_weld: region with {} nodes.",
        region.deep_node_count()
    );
    src.push_str(&pancake_helpers());
    let _ = writeln!(src, "\nfun init_mem() {{");
    src.push_str(&em.init);
    let _ = writeln!(src, "  return 0;\n}}\n");
    let params: Vec<String> = ins.iter().map(|i| format!("1 {i}")).collect();
    let ret = if outs.len() == 1 {
        String::new()
    } else {
        format!("{} ", outs.len())
    };
    let _ = writeln!(src, "export fun {ret}{entry}({}) {{", params.join(", "));
    src.push_str("  init_mem();\n  var bi = 0;\n  var bj = 0;\n  var acc = 0;\n  var bx = 0;\n");
    src.push_str(&em.body);
    if outs.len() == 1 {
        let _ = writeln!(src, "  return {};", outs[0]);
    } else {
        let _ = writeln!(src, "  return < {} >;", outs.join(", "));
    }
    src.push_str("}\n");
    Ok(PancakeEmission {
        source: src,
        entry: entry.into(),
        n_inputs: region.inputs.len(),
        n_outputs: outs.len(),
        mem_words: em.mem,
        loop_nests: em.loop_nests,
    })
}

/// Parse `emission`, run its entry on `inputs` with [`PanMachine`], and return the outputs.
pub fn run_emitted(emission: &PancakeEmission, inputs: &[Val]) -> Result<Vec<u64>, WeldError> {
    let prog = parse_pancake(&emission.source)?;
    let mut m = PanMachine::new(&prog);
    let flat: Vec<u64> = inputs.iter().map(|v| v.as_word()).collect();
    let mut out = Vec::new();
    m.run(&emission.entry, &flat)?.flatten(&mut out);
    Ok(out)
}

// ============================================================================
// 7. The composite agentic step
// ============================================================================

/// Pancake packet front end: header parse, keyed tag check, feature extraction.
/// Packet layout (bytes): `magic[2] version flags plen tid tag[2] payload[8]`.
pub const PREPROCESS_PACKET_PAN: &str = r#"
// Parse and authenticate one 16-byte agent packet; returns <ok, tid, x0, x1, x2, x3, h>.
fun 7 preprocess_packet(16 pkt, 1 key) {
  var magic = (pkt.0 << 8) | pkt.1;
  var version = pkt.2;
  var flags = pkt.3;
  var plen = pkt.4;
  var tid = pkt.5;
  var tag = (pkt.6 << 8) | pkt.7;
  var h = key;
  var i = 0;
  while i < 4 {
    h = (((h * 33) + (h >>> 5)) + pkt.8) & 65535;
    i = i + 1;
  }
  h = h ^ ((pkt.8 << 8) | pkt.9);
  h = h ^ ((pkt.10 << 8) | pkt.11);
  var ok = (magic == 51966) & (version == 1);
  ok = ok & (plen <=+ 8) & ((flags & 128) == 0);
  ok = ok & (tag == h);
  var x0 = pkt.8;
  var x1 = pkt.9;
  var x2 = pkt.10 + (pkt.12 >>> 4);
  var x3 = pkt.11 ^ pkt.13;
  return <ok, tid, x0, x1, x2, x3, h>;
}
"#;

/// Pancake post-condition: loss and output bounds, then a spend limit.
pub const POST_GUARDRAIL_PAN: &str = r#"
// status: 1 = spend accepted, 2 = over budget, 3 = model output out of bounds, 4 = bad packet.
fun 3 post_guardrail(1 ok, 1 out_q8, 1 loss2, 1 budget, 1 price) {
  var status = 4;
  var spend = 0;
  if ok {
    status = 3;
    if (loss2 <+ 1048576) & (out_q8 <+ 4096) {
      var cost = out_q8 * price;
      if cost <=+ budget {
        status = 1;
        spend = cost;
      } else {
        status = 2;
      }
    }
  }
  var remaining = budget - spend;
  return <status, spend, remaining>;
}
"#;

/// LoRA dimensions of the tensor stage: `y = W0 x + B (A x)`, `A: r x d_in`, `B: d_out x r`.
pub const LORA_D_IN: usize = 4;
pub const LORA_RANK: usize = 2;
pub const LORA_D_OUT: usize = 2;
pub const LORA_PARAMS: usize = LORA_RANK * LORA_D_IN + LORA_D_OUT * LORA_RANK;

/// The catgrad-style LoRA forward hypergraph `(A, B, x) -> W0 x + B (A x)`: the pinned model
/// circuit `agentic_lora_w0` (`Dsig.Hypergraph.agenticLoraNet`), whose `W0` is the payload of
/// its `MatVec` edge. Another `w0` is not pinned and is refused.
pub fn lora_forward(w0: &[Fp]) -> Result<OpenHypergraph, LoadError> {
    let g = crate::open_hypergraph::loader::model_circuit("agentic_lora_w0")?;
    let pinned_w0 = (0..g.ops().len()).find(|&e| matches!(g.ops()[e], Op::MatVec { .. })).map(|e| g.payload(e));
    if pinned_w0 != Some(w0) {
        return Err(LoadError::Unpinned);
    }
    Ok(g)
}

/// Input layout of [`agentic_pipeline`].
pub mod layout {
    /// 16 packet bytes then the 16-bit key.
    pub const PKT: usize = 0;
    pub const KEY: usize = 16;
    /// `row n0 n1 w0_0 w0_1 w1_0 w1_1 s0 s1 k0 k1 q0 q1 decay rate`.
    pub const MODEL: usize = 17;
    pub const MODEL_LEN: usize = 15;
    pub const PARAMS: usize = MODEL + MODEL_LEN;
    pub const TARGET: usize = PARAMS + super::LORA_PARAMS;
    pub const BUDGET: usize = TARGET + super::LORA_D_OUT;
    pub const PRICE: usize = BUDGET + 1;
    pub const LEN: usize = PRICE + 1;
    /// Outputs: `status spend remaining next_s0 next_s1 thread_tag h y0 y1 L W'[LORA_PARAMS]`.
    pub const OUT_LEN: usize = 10 + super::LORA_PARAMS;
}

/// The composite region and its proof widths.
#[derive(Clone, Debug)]
pub struct AgenticPipeline {
    pub region: Region,
    pub spec: ProofSpec,
    pub pancake: PanProgram,
}

/// Pancake packet parser -> Catena `stdlib.qwen35.quantized.group-project-delta` and a LoRA
/// forward + `to_optic` reverse-AD SGD step -> Pancake guardrail, as ONE region.
///
/// `catena` is the region of the Catena kernel (`dsig-catena` builds it from the upstream
/// catena-lang compiler's graph): 18 word inputs `row n0 n1 tid x0 x1 w0_0 w0_1 w1_0 w1_1 s0 s1
/// k0 k1 q0 q1 decay rate`, 4 word outputs `next_s0 next_s1 h thread_tag`.
pub fn agentic_pipeline(w0: &[Fp], eta: Fp, catena: &Region) -> Result<AgenticPipeline, WeldError> {
    use crate::reverse_ad_grad::training_step;

    if catena.inputs != [Ty::Word; 18] || catena.output_tys() != [Ty::Word; 4] {
        return Err(WeldError::Unsupported(
            "the Catena stage must be a region of 18 word inputs and 4 word outputs".into(),
        ));
    }

    let src = format!("{PREPROCESS_PACKET_PAN}\n{POST_GUARDRAIL_PAN}");
    let pancake = parse_pancake(&src)?;
    let pre = pan_to_region(&pancake, "preprocess_packet")?;
    let post = pan_to_region(&pancake, "post_guardrail")?;
    let step = training_step(&lora_forward(w0)?, LORA_PARAMS, eta)?;

    use layout::*;
    let mut tys = vec![Ty::Word; LEN];
    tys[PARAMS..BUDGET].iter_mut().for_each(|t| *t = Ty::Field);
    let mut b = RegionBuilder::new(tys);
    let ins = b.inputs();
    let pre_out = b.call(&pre, &ins[PKT..MODEL])?;
    let m = &ins[MODEL..PARAMS];
    // [row, n0, n1, tid, x0, x1, w0_0, w0_1, w1_0, w1_1, s0, s1, k0, k1, q0, q1, decay, rate]
    let cat_in: Vec<Port> = [&m[..3], &[pre_out[1], pre_out[2], pre_out[3]], &m[3..]].concat();
    let cat_out = b.call(catena, &cat_in)?;
    let xs: Vec<Port> = pre_out[2..6]
        .iter()
        .map(|p| b.push1(Node::Embed(*p)))
        .collect();
    let step_args: Vec<Port> = [&ins[PARAMS..TARGET], &xs, &ins[TARGET..BUDGET]].concat();
    let step_out = b.push(Node::Box {
        label: "lora_sgd_step".into(),
        hg: Box::new(step.hg.clone()),
        args: step_args,
    });
    let loss = step_out[LORA_D_OUT];
    // `2 L` as a word: `L < 2^39` narrowed, then doubled (a 40-bit word).
    let lossw = b.push1(Node::Narrow {
        bits: 39,
        arg: loss,
    });
    let loss2w = b.word(WOp::Bin(PBin::Add), lossw, lossw);
    let post_out = b.call(
        &post,
        &[pre_out[0], cat_out[2], loss2w, ins[BUDGET], ins[PRICE]],
    )?;
    let w_next = &step_out[LORA_D_OUT + 1 + LORA_PARAMS + LORA_D_IN..];
    let outs: Vec<Port> = [
        &post_out[..],
        &[cat_out[0], cat_out[1], cat_out[3], pre_out[6]],
        &step_out[..=LORA_D_OUT],
        w_next,
    ]
    .concat();
    let region = b.finish(outs);
    region.check()?;
    let mut input_bits = vec![0u32; LEN];
    input_bits[PKT..KEY].iter_mut().for_each(|b| *b = 8);
    input_bits[KEY] = 16;
    input_bits[MODEL..PARAMS].iter_mut().for_each(|b| *b = 16);
    input_bits[BUDGET] = 32;
    input_bits[PRICE] = 16;
    Ok(AgenticPipeline {
        region,
        spec: ProofSpec { input_bits },
        pancake,
    })
}

/// The keyed tag [`PREPROCESS_PACKET_PAN`] expects for `pkt` (for building honest packets).
pub fn packet_tag(pkt: &[u64; 16], key: u64) -> u64 {
    let mut h = key;
    for _ in 0..4 {
        h = ((h * 33) + (h >> 5) + pkt[8]) & 0xFFFF;
    }
    h ^= (pkt[8] << 8) | pkt[9];
    h ^ ((pkt[10] << 8) | pkt[11])
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    /// The pinned region `name` (`WeldHandRegions.lean`, or a Pancake region of
    /// `tests/weld_regions.rs`) and the widths it is pinned at.
    fn pinned(name: &str) -> (Region, ProofSpec) {
        let (_, r, spec) = pinned_regions()
            .unwrap()
            .into_iter()
            .find(|(n, _, _)| n == name)
            .unwrap_or_else(|| panic!("{name} is not pinned"));
        (r, spec)
    }

    fn fp_mul_ref(a: u64, b: u64) -> u64 {
        (Fp::new(a) * Fp::new(b)).value()
    }

    fn helpers_prog() -> PanProgram {
        parse_pancake(&pancake_helpers()).unwrap()
    }

    #[test]
    fn modulus_matches_field() {
        assert_eq!(Fp::new(FP_MODULUS), Fp::ZERO);
        assert_eq!(Fp::new(FP_MODULUS - 1) + Fp::ONE, Fp::ZERO);
    }

    /// The emitted `fp_red`/`fp_add`/`fp_mul`/`udivrem` agree with `F_p` and `u64` division.
    #[test]
    fn pancake_helpers_are_exact() {
        let prog = helpers_prog();
        let mut rng = SplitMix64::new(7);
        let edge = [
            0,
            1,
            2,
            FP_MODULUS - 1,
            FP_MODULUS - 2,
            1 << 60,
            (1 << 61) - 1,
            u64::MAX,
            1 << 63,
        ];
        let mut xs: Vec<u64> = edge.to_vec();
        xs.extend((0..200).map(|_| rng.next_u64()));
        for &x in &xs {
            let mut m = PanMachine::new(&prog);
            assert_eq!(
                m.run("fp_red", &[x]).unwrap(),
                PVal::W(Fp::new(x).value()),
                "fp_red {x}"
            );
        }
        let canon: Vec<u64> = xs.iter().map(|x| Fp::new(*x).value()).collect();
        for (i, &a) in canon.iter().enumerate() {
            let b = canon[(i * 7 + 3) % canon.len()];
            let mut m = PanMachine::new(&prog);
            assert_eq!(
                m.run("fp_add", &[a, b]).unwrap(),
                PVal::W((Fp::new(a) + Fp::new(b)).value())
            );
            assert_eq!(
                m.run("fp_mul", &[a, b]).unwrap(),
                PVal::W(fp_mul_ref(a, b)),
                "fp_mul {a} {b}"
            );
        }
        for (i, &a) in xs.iter().enumerate() {
            let d = match i % 4 {
                0 => 0,
                1 => xs[(i + 5) % xs.len()],
                2 => 1 + (xs[(i + 1) % xs.len()] >> 40),
                _ => u64::MAX - (i as u64),
            };
            let (q, r) = udivrem(a, d);
            let mut m = PanMachine::new(&prog);
            assert_eq!(
                m.run("udivrem", &[a, d]).unwrap(),
                PVal::S(vec![PVal::W(q), PVal::W(r)]),
                "udivrem {a} {d}"
            );
        }
    }

    #[test]
    fn parser_follows_panlang_precedence() {
        let src = "fun 3 f(1 a, 1 b) {
            var x = a + b << 2 & 255;
            var y = a < b;
            var z = b >=+ a;
            var 2 s = < a, < b, x > .1 >;
            return < x, y + z, s.1 >;
        }";
        let p = parse_pancake(src).unwrap();
        let mut m = PanMachine::new(&p);
        let (a, b) = (5u64, 9u64);
        let x = ((a + b) << 2) & 255;
        assert_eq!(
            m.run("f", &[a, b]).unwrap(),
            PVal::S(vec![PVal::W(x), PVal::W(2), PVal::W(x)])
        );
        // `<<` inside a struct literal lexes as a shift: Pancake needs `< <`.
        assert!(parse_pancake("fun f() { var 2 s = <<1, 2>, 3>; return 0; }").is_err());
        assert!(parse_pancake("fun f() { return a && b; }").is_err());
    }

    fn honest_packet(key: u64) -> [u64; 16] {
        let mut pkt = [0u64; 16];
        pkt[..6].copy_from_slice(&[0xCA, 0xFE, 1, 0, 8, 69]);
        pkt[8..].copy_from_slice(&[210, 190, 77, 31, 0xA5, 0x3C, 9, 4]);
        let tag = packet_tag(&pkt, key);
        pkt[6] = tag >> 8;
        pkt[7] = tag & 0xFF;
        pkt
    }

    /// `pan_to_region` agrees with the Pancake interpreter on the front and back stages.
    #[test]
    fn pan_to_region_matches_pan_semantics() {
        let src = format!("{PREPROCESS_PACKET_PAN}\n{POST_GUARDRAIL_PAN}");
        let prog = parse_pancake(&src).unwrap();
        let pre = pan_to_region(&prog, "preprocess_packet").unwrap();
        let post = pan_to_region(&prog, "post_guardrail").unwrap();
        let mut rng = SplitMix64::new(3);
        for trial in 0..40 {
            let key = rng.next_u64() & 0xFFFF;
            let mut pkt = honest_packet(key);
            if trial % 3 == 1 {
                pkt[(rng.next_u64() % 16) as usize] ^= 1 << (rng.next_u64() % 8);
            }
            let flat: Vec<u64> = pkt.iter().copied().chain([key]).collect();
            let mut out = Vec::new();
            PanMachine::new(&prog)
                .run("preprocess_packet", &flat)
                .unwrap()
                .flatten(&mut out);
            let vals: Vec<Val> = flat.iter().map(|w| Val::W(*w)).collect();
            let got: Vec<u64> = pre
                .eval(&vals)
                .unwrap()
                .iter()
                .map(|v| v.as_word())
                .collect();
            assert_eq!(got, out);
            if trial % 3 == 0 {
                assert_eq!(out[0], 1, "honest packet accepted");
            }
            let args = [
                out[0],
                rng.next_u64() % 5000,
                rng.next_u64() % 2_000_000,
                rng.next_u64() & 0xFFFF_FFFF,
                rng.next_u64() % 1000,
            ];
            let mut o2 = Vec::new();
            PanMachine::new(&prog)
                .run("post_guardrail", &args)
                .unwrap()
                .flatten(&mut o2);
            let v2: Vec<Val> = args.iter().map(|w| Val::W(*w)).collect();
            assert_eq!(
                post.eval(&v2)
                    .unwrap()
                    .iter()
                    .map(|v| v.as_word())
                    .collect::<Vec<_>>(),
                o2
            );
        }
    }

    /// Region laws hold semantically: `seq` associativity, `par` interchange, theta additivity.
    #[test]
    fn region_composition_laws() {
        let prog = parse_pancake(
            "fun f(1 a) { return (a * 3) + 1; }
             fun g(1 a) { return a ^ 21; }
             fun h(1 a) { var i = 0; while i < 3 { a = a + i; i = i + 1; } return a; }",
        )
        .unwrap();
        let [f, g, h] = ["f", "g", "h"].map(|n| pan_to_region(&prog, n).unwrap());
        let mut rng = SplitMix64::new(11);
        for _ in 0..50 {
            let x = Val::W(rng.next_u64());
            let y = Val::W(rng.next_u64());
            let l = f.seq(&g).unwrap().seq(&h).unwrap();
            let r = f.seq(&g.seq(&h).unwrap()).unwrap();
            assert_eq!(l.eval(&[x]).unwrap(), r.eval(&[x]).unwrap());
            let lhs = f.seq(&g).unwrap().par(&h.seq(&f).unwrap()).unwrap();
            let rhs = f.par(&h).unwrap().seq(&g.par(&f).unwrap()).unwrap();
            assert_eq!(lhs.eval(&[x, y]).unwrap(), rhs.eval(&[x, y]).unwrap());
        }
    }

    /// Falsifiers: port-type, boundary and loop-carry mismatches are rejected by `check`.
    #[test]
    fn tooth_port_and_carry_mismatches_rejected() {
        // Loop carry: a body mapping (Word, Word) -> (Word) is not a carry map.
        let body = Region {
            inputs: vec![Ty::Word; 2],
            nodes: vec![],
            outputs: vec![Port::In(0)],
        };
        let mut b = RegionBuilder::new(vec![Ty::Word; 2]);
        let ins = b.inputs();
        let o = b.push(Node::Theta {
            trip: 2,
            args: ins,
            body: Box::new(body),
        });
        assert!(matches!(b.finish(o).check(), Err(WeldError::LoopCarry(_))));
        // Carry type swap: (Word, Field) -> (Field, Word).
        let body = Region {
            inputs: vec![Ty::Word, Ty::Field],
            nodes: vec![],
            outputs: vec![Port::In(1), Port::In(0)],
        };
        let mut b = RegionBuilder::new(vec![Ty::Word, Ty::Field]);
        let ins = b.inputs();
        let o = b.push(Node::Theta {
            trip: 1,
            args: ins,
            body: Box::new(body),
        });
        assert!(matches!(b.finish(o).check(), Err(WeldError::LoopCarry(_))));
        // Boundary: a word fed to a field box port.
        let w0: Vec<Fp> = [1u64, 2, 0, 1, 0, 1, 3, 2].map(Fp::new).to_vec();
        let hg = lora_forward(&w0).unwrap();
        assert!(matches!(lora_forward(&[Fp::ONE; LORA_D_OUT * LORA_D_IN]), Err(LoadError::Unpinned)));
        let mut b = RegionBuilder::new(vec![Ty::Word; LORA_PARAMS + LORA_D_IN]);
        let ins = b.inputs();
        let o = b.push(Node::Box {
            label: "lora".into(),
            hg: Box::new(hg.clone()),
            args: ins,
        });
        assert!(matches!(b.finish(o).check(), Err(WeldError::Port(_))));
        // Shape: one argument short.
        let mut b = RegionBuilder::new(vec![Ty::Field; LORA_PARAMS + LORA_D_IN - 1]);
        let ins = b.inputs();
        let o = b.push(Node::Box {
            label: "lora".into(),
            hg: Box::new(hg),
            args: ins,
        });
        assert!(matches!(b.finish(o).check(), Err(WeldError::Port(_))));
        // Gamma arms that disagree on their outputs.
        let arm0 = Region {
            inputs: vec![Ty::Word],
            nodes: vec![Node::Embed(Port::In(0))],
            outputs: vec![Port::Out(0, 0)],
        };
        let arm1 = Region {
            inputs: vec![Ty::Word],
            nodes: vec![],
            outputs: vec![Port::In(0)],
        };
        let mut b = RegionBuilder::new(vec![Ty::Word; 2]);
        let o = b.push(Node::Gamma {
            pred: Port::In(0),
            args: vec![Port::In(1)],
            arms: Box::new([arm0, arm1]),
        });
        assert!(matches!(b.finish(o).check(), Err(WeldError::Port(_))));
        // Seq across a mismatched boundary.
        let two = Region {
            inputs: vec![Ty::Word],
            nodes: vec![],
            outputs: vec![Port::In(0), Port::In(0)],
        };
        assert!(matches!(two.seq(&two), Err(WeldError::Port(_))));
    }

    /// Arrow 2 on a standalone LUT box (`lut16`, `WeldHandRegions.lean`): the bounds-checked
    /// table load equals `Op::Lookup`.
    #[test]
    fn emitted_lookup_box_matches_hypergraph() {
        let (r, _) = pinned("lut16");
        let Node::Box { hg, .. } = &r.nodes[0] else { panic!("lut16 is a box") };
        let table: Vec<Fp> = (0..16u64).map(|i| Fp::new((i * i * 37 + 5) % 1009)).collect();
        assert_eq!(hg.payload(0), &table[..]);
        let em = emit_pancake_source(&r, "lut_entry").unwrap();
        for k in 0..16u64 {
            let ins = [Val::W(k), Val::F(Fp::new(FP_MODULUS - 3 - k))];
            let want: Vec<u64> = r.eval(&ins).unwrap().iter().map(|v| v.as_word()).collect();
            assert_eq!(run_emitted(&em, &ins).unwrap(), want);
        }
        assert!(matches!(
            run_emitted(&em, &[Val::W(16), Val::F(Fp::ONE)]),
            Err(WeldError::Pan(_))
        ));
    }

    /// Bitwise operations with constant (including zero-width) operands, and a loop whose body
    /// shadows its counter (not a counted loop).
    #[test]
    fn bitwise_constants_and_shadowed_counter() {
        let prog = parse_pancake(
            "fun f(1 a) { var x = (a | 0) ^ 0; x = x & 6; x = x | (a ^ 255); return x; }
             fun g(1 a) { var i = 0; while i < 3 { var i = 7; a = a + i; i = i + 1; } return a; }",
        )
        .unwrap();
        let f = pan_to_region(&prog, "f").unwrap();
        let spec = ProofSpec {
            input_bits: vec![8],
        };
        for a in [0u64, 1, 6, 200, 255] {
            let ins = [Val::W(a)];
            let (circ, outs, proof) = prove_region(
                &f,
                &spec,
                &ins,
                &mut Transcript::new(b"b"),
                &mut XofRng::from_seed([2; 32]),
            )
            .unwrap();
            assert_eq!(outs, vec![Val::W((a & 6) | (a ^ 255))]);
            verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"b")).unwrap();
        }
        assert!(matches!(
            pan_to_region(&prog, "g"),
            Err(WeldError::Unsupported(_))
        ));
    }

    /// 60-bit words are refused: at that width `x - y - d` can equal `-p`, so a forged `<`, an
    /// underflowing subtraction, or a constant-divisor quotient would verify.
    #[test]
    fn sixty_bit_words_are_refused() {
        let prog = parse_pancake(
            "fun lt(1 a, 1 b) { return a <+ b; }
             fun sub(1 a, 1 b) { return a - b; }
             fun div(1 a) { var 2 x = <a, 0>; return 0; }",
        )
        .unwrap();
        for f in ["lt", "sub"] {
            let r = pan_to_region(&prog, f).unwrap();
            let e = lower_region_to_circuit(
                &r,
                &ProofSpec {
                    input_bits: vec![60, 60],
                },
            );
            assert!(matches!(e, Err(WeldError::Width(_))), "{f}");
            lower_region_to_circuit(
                &r,
                &ProofSpec {
                    input_bits: vec![59, 59],
                },
            )
            .unwrap();
        }
        // Constant divisor: a 50-bit dividend by 65535 is fine, a 59-bit one overflows q d. The
        // Lean lowering refuses it (`tooth_weld_width_refusals`), so it has no pinned circuit.
        let (r, spec) = pinned("const_div");
        assert_eq!(spec.input_bits, vec![50]);
        lower_region_to_circuit(&r, &spec).unwrap();
        assert!(matches!(
            lower_region_to_circuit(
                &r,
                &ProofSpec {
                    input_bits: vec![59]
                }
            ),
            Err(WeldError::Load(LoadError::Unpinned))
        ));
        let _ = prog;
    }

    /// Both arms narrow the same field wire to different widths: the merged width must be the
    /// max, or `16 >>> 4` lowers to the constant `0` (the narrower tag came from a gated arm).
    #[test]
    fn gamma_same_wire_width_is_max_of_arms() {
        let (r, spec) = pinned("gamma_width");
        assert!(matches!(&r.nodes[..], [Node::Gamma { .. }, Node::Shift(PShift::Lsr, Port::Out(0, 0), 4)]));
        let ins = [Val::W(0), Val::F(Fp::new(16))];
        assert_eq!(r.eval(&ins).unwrap(), vec![Val::W(1)]);
        let (circ, outs, proof) = prove_region(
            &r,
            &spec,
            &ins,
            &mut Transcript::new(b"m"),
            &mut XofRng::from_seed([4; 32]),
        )
        .unwrap();
        assert_eq!(outs, vec![Val::W(1)]);
        assert_eq!(circ.output_bits, vec![Some(4)]);
        verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"m")).unwrap();
        assert!(
            verify_region(
                &circ,
                &ins,
                &[Val::W(0)],
                &proof,
                &mut Transcript::new(b"m")
            )
            .is_err()
        );
    }

    /// Shifts by `>= 64` are `Error` in `panSem`.
    #[test]
    fn wide_shift_is_an_error() {
        let prog = parse_pancake("fun f(1 a) { return a >>> 64; }").unwrap();
        assert!(matches!(
            PanMachine::new(&prog).run("f", &[1]),
            Err(WeldError::Pan(_))
        ));
        assert!(matches!(pan_to_region(&prog, "f"), Err(WeldError::Port(_))));
    }

    /// Gated gamma arms: the untaken arm's underflow does not block the honest prover, and the
    /// taken arm's does.
    #[test]
    fn untaken_arm_constraints_are_gated() {
        let prog = parse_pancake(
            "fun f(1 a, 1 b) { var r = 0; if a <+ b { r = b - a; } else { r = a - b; } return r; }
             fun g(1 a, 1 b) { var r = a - b; return r; }",
        )
        .unwrap();
        let f = pan_to_region(&prog, "f").unwrap();
        let spec = ProofSpec {
            input_bits: vec![16, 16],
        };
        for (a, b) in [(3u64, 10u64), (10, 3), (7, 7)] {
            let ins = [Val::W(a), Val::W(b)];
            let (circ, outs, proof) = prove_region(
                &f,
                &spec,
                &ins,
                &mut Transcript::new(b"g"),
                &mut XofRng::from_seed([1; 32]),
            )
            .unwrap();
            assert_eq!(outs, vec![Val::W(a.abs_diff(b))]);
            verify_region(&circ, &ins, &outs, &proof, &mut Transcript::new(b"g")).unwrap();
        }
        let g = pan_to_region(&prog, "g").unwrap();
        let r = prove_region(
            &g,
            &spec,
            &[Val::W(3), Val::W(10)],
            &mut Transcript::new(b"g"),
            &mut XofRng::from_seed([1; 32]),
        );
        assert!(matches!(r, Err(WeldError::Witness(_))));
    }
}
