//! A HOL theorem as a declaration of the CIC book's environment.
//!
//! [`translate`] writes a HOL sequent as a Lean proposition (`PanZk.ZkHol.HolToLean.trSeq`): `bool` is
//! `Prop`, `a → b` is a `Π`, primitive equality is `Eq`, the constants of HOL4's `bool` are Lean's connectives
//! (`PanZk.ZkHol.HolBase.baseDefs`), hypotheses are premises, and every other name is a constant that
//! [`LeanNames`] gives. [`admit_hol_theorem`] is the receiver: it checks a certificate of the HOL book against a
//! statement it holds itself, over a theory whose axioms are among HOL4's twenty, and returns the
//! environment entry that declares the translated statement. The environment it goes into has the entries of
//! [`base_env`]; certificates of the CIC book over it are ordinary closed ones.
//!
//! `PanZk.ZkHol.HolToLeanBridge.hol4Run_admits` is the statement about an accepted run: `trSeq` of its sequent has a proof
//! term in the environment before the declaration. The twenty axioms are theorems there, over equality
//! and a choice function (`HolBaseSound`), so the HOL theory adds no assumption. Three things are assumed of this receiver:
//! that a certificate it accepts is of such a run (the proof system); that [`translate`], which is not the Lean function,
//! computes `trSeq` (the test compares the two on `PanZk.ZkHol.HolToLeanCases`, and no theorem says it of every sequent); and
//! that each constant that [`LeanNames`] gives is declared in the environment at the translated type (`Carriers.Ok`), which is
//! for whoever writes the names to see to.

use std::collections::HashMap;
use std::sync::OnceLock;

use dsig_binfield::{BinTarget, BinZkProfile};

use super::{
    HolTheory, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry, ZoleanError,
    ZoleanExprKind, ZoleanLevelKind, ZoleanWitness, digest48_to_words, hol_sequent_hash48,
};
use crate::zkhol::{Builder, Dag, NAME_ARROW, NAME_BOOL, NAME_EQ, View, Witness};

/// HOL4's base as `PanZk.ZkHol.HolBaseEmit` prints it.
const HOL_BASE: &str = include_str!("../../artifacts/zolean/hol_base.txt");

/// The constants that the names of a statement stand for. Constants and free variables are told apart by
/// their type, a row of the statement's arena.
#[derive(Clone, Debug, Default)]
pub struct LeanNames {
    pub ty_vars: HashMap<String, u64>,
    /// An element of a type variable, and a function giving one of an operator at any arguments: only `@` asks.
    pub ty_var_elems: HashMap<String, u64>,
    pub ty_op_elems: HashMap<(Vec<String>, usize), u64>,
    /// By name and number of arguments.
    pub ty_ops: HashMap<(Vec<String>, usize), u64>,
    pub consts: HashMap<(Vec<String>, u32), u64>,
    pub fvars: HashMap<(Vec<String>, u32), u64>,
}

/// A constant of the base: its number, whether it takes the type `A` of its generic type and an element of it, and
/// that generic type in the notation of [`HOL_BASE`].
struct BaseConst {
    id: u64,
    takes_type: bool,
    takes_elem: bool,
    ty: Vec<&'static str>,
}

struct Base {
    decls: Vec<Vec<&'static str>>,
    consts: HashMap<Vec<String>, BaseConst>,
    axioms: Vec<Vec<&'static str>>,
}

fn base() -> &'static Base {
    static BASE: OnceLock<Base> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut base = Base { decls: Vec::new(), consts: HashMap::new(), axioms: Vec::new() };
        for line in HOL_BASE.lines() {
            let words: Vec<&'static str> = line.split(' ').collect();
            match words[0] {
                "decl" => base.decls.push(words[1..].to_vec()),
                "axiom" => base.axioms.push(words[1..].to_vec()),
                "const" => {
                    // name, `c` id, number of types, number of elements, generic type
                    let id = words[3].parse().expect("hol_base.txt: a constant's number");
                    let entry = BaseConst { id, takes_type: words[4] == "1", takes_elem: words[5] == "1", ty: words[6..].to_vec() };
                    base.consts.insert(name_of(words[1]), entry);
                }
                other => panic!("hol_base.txt: line {other}"),
            }
        }
        base
    })
}

/// The number of axioms of HOL4's base.
pub fn base_axiom_count() -> usize {
    base().axioms.len()
}

fn name_of(dotted: &str) -> Vec<String> {
    dotted.split('.').map(str::to_owned).collect()
}

fn word<'a>(ws: &mut std::slice::Iter<'a, &'static str>) -> &'static str {
    ws.next().expect("hol_base.txt: a line ends early")
}

/// Adds the HOL type at `ws` to `b`.
fn base_type(b: &mut Builder, ws: &mut std::slice::Iter<'_, &'static str>) -> u32 {
    match word(ws) {
        "v" => b.ty_var(word(ws)),
        "o" => {
            let comps = name_of(word(ws));
            let name = b.name(&comps.iter().map(String::as_str).collect::<Vec<_>>());
            match word(ws) {
                "0" => b.ty_op0(name),
                "1" => {
                    let x = base_type(b, ws);
                    b.ty_op1(name, x)
                }
                "2" => {
                    let (x, y) = (base_type(b, ws), base_type(b, ws));
                    b.ty_op2(name, x, y)
                }
                n => panic!("hol_base.txt: type operator with {n} arguments"),
            }
        }
        w => panic!("hol_base.txt: type {w}"),
    }
}

/// Adds the HOL term at `ws` to `b`.
fn base_term(b: &mut Builder, ws: &mut std::slice::Iter<'_, &'static str>) -> u32 {
    match word(ws) {
        "b" => {
            let i = word(ws).parse().expect("hol_base.txt: an index");
            let ty = base_type(b, ws);
            b.bvar(i, ty)
        }
        "c" => {
            let comps = name_of(word(ws));
            let name = b.name(&comps.iter().map(String::as_str).collect::<Vec<_>>());
            let ty = base_type(b, ws);
            b.konst(name, ty)
        }
        "f" => {
            let comps = name_of(word(ws));
            let name = b.name(&comps.iter().map(String::as_str).collect::<Vec<_>>());
            let ty = base_type(b, ws);
            b.fvar(name, ty)
        }
        "@" => {
            let (f, x) = (base_term(b, ws), base_term(b, ws));
            b.app(f, x)
        }
        "\\" => {
            let (ty, body) = (base_type(b, ws), base_term(b, ws));
            b.abs(ty, body)
        }
        w => panic!("hol_base.txt: term {w}"),
    }
}

/// The rows of a translated sequent; `root` is the proposition.
#[derive(Clone, Debug)]
pub struct Translated {
    pub levels: Vec<ZoleanLevelKind>,
    pub exprs: Vec<ZoleanExprKind>,
    pub root: u32,
}

const NIL: u32 = 0;
const ZERO: u32 = 1;
const ONE: u32 = 2;

fn levels() -> Vec<ZoleanLevelKind> {
    vec![ZoleanLevelKind::ListNil, ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(ZERO)]
}

/// The numbers of `Eq` in `HolToLean.eqEnv`.
const EQ: u64 = 1;

/// Rows of expressions, each once.
#[derive(Default)]
struct Rows {
    exprs: Vec<ZoleanExprKind>,
    ids: HashMap<ZoleanExprKind, u32>,
}

impl Rows {
    fn push(&mut self, k: ZoleanExprKind) -> u32 {
        let next = self.exprs.len() as u32;
        *self.ids.entry(k).or_insert_with(|| {
            self.exprs.push(k);
            next
        })
    }

    fn konst(&mut self, id: u64) -> u32 {
        self.push(ZoleanExprKind::Const { const_id: id, ulst: NIL, is_ctor_nf: false, ctor_env_idx: None })
    }

    /// The expression at `ws`.
    fn base_expr(&mut self, ws: &mut std::slice::Iter<'_, &'static str>) -> u32 {
        let k = match word(ws) {
            "P" => ZoleanExprKind::Sort(ZERO),
            "T" => ZoleanExprKind::Sort(ONE),
            "b" => ZoleanExprKind::Bvar(word(ws).parse().expect("hol_base.txt: an index")),
            "c" => return self.konst(word(ws).parse().expect("hol_base.txt: a number")),
            "@" => ZoleanExprKind::App(self.base_expr(ws), self.base_expr(ws)),
            "\\" => ZoleanExprKind::Lam(self.base_expr(ws), self.base_expr(ws)),
            "!" => ZoleanExprKind::ForallE(self.base_expr(ws), self.base_expr(ws)),
            w => panic!("hol_base.txt: expression {w}"),
        };
        self.push(k)
    }
}

/// The entries of `PanZk.ZkHol.HolBaseEnv.baseEnv`: equality and choice, the connectives of HOL4's `bool` with what they
/// unfold to, and the twenty axioms. Lean's kernel has checked the proofs of the theorems among them.
pub fn base_env() -> Result<Vec<ZoleanEnvEntry>, ZoleanError> {
    let mut out = Vec::new();
    for decl in &base().decls {
        let const_id = decl[0].parse().map_err(|_| ZoleanError::InvalidWitness("hol_base.txt: a number".into()))?;
        let mut ws = decl[2..].iter();
        let hash = |ws: &mut std::slice::Iter<'_, &'static str>| {
            let mut rows = Rows::default();
            let root = rows.base_expr(ws);
            Translated { levels: levels(), exprs: rows.exprs, root }.expr_hash()
        };
        let raw_hash = hash(&mut ws)?;
        if decl[1] == "defn" {
            out.push(ZoleanEnvEntry::DeclTyping { const_id, num_us: 0, decl_kind: ZoleanDeclKind::Defn, raw_hash });
            out.push(ZoleanEnvEntry::DeclDelta { const_id, num_us: 0, raw_hash: hash(&mut ws)? });
        } else {
            out.push(ZoleanEnvEntry::DeclTyping { const_id, num_us: 0, decl_kind: ZoleanDeclKind::Axiom, raw_hash });
        }
    }
    Ok(out)
}

struct Tr<'a> {
    w: &'a Witness,
    names: &'a LeanNames,
    out: Rows,
    rows: HashMap<u32, u32>,
}

fn missing(what: &str, name: &[String]) -> ZoleanError {
    ZoleanError::InvalidWitness(format!("no Lean constant for the HOL {what} {}", name.join(".")))
}

impl Tr<'_> {
    fn push(&mut self, k: ZoleanExprKind) -> u32 {
        self.out.push(k)
    }

    fn konst(&mut self, id: u64) -> u32 {
        self.out.konst(id)
    }

    /// Whether row `h` is an instance of the generic type at `ws`; `at` is what `A` stands for.
    fn matches(&self, h: u32, ws: &mut std::slice::Iter<'_, &'static str>, at: &mut Option<u32>) -> bool {
        if word(ws) == "v" {
            word(ws);
            return *at.get_or_insert(h) == h;
        }
        let (name, arity) = (word(ws), word(ws));
        let (n, args): (u32, Vec<u32>) = match self.w.view_at(h) {
            View::TyOp0(n) => (n, vec![]),
            View::TyOp1(n, x) => (n, vec![x]),
            View::TyOp2(n, x, y) => (n, vec![x, y]),
            _ => return false,
        };
        arity == args.len().to_string()
            && self.name(n).is_ok_and(|have| have == name_of(name))
            && args.into_iter().all(|x| self.matches(x, ws, at))
    }

    /// An element of the type of row `ty` (`HolToLean.Carriers.wit`).
    fn elem(&mut self, ty: u32) -> Result<u32, ZoleanError> {
        let (n, args) = match self.w.view_at(ty) {
            View::TyVar(s) => {
                let s = &self.w.tb.strs[s as usize];
                let id = *self.names.ty_var_elems.get(s).ok_or_else(|| missing("element of", std::slice::from_ref(s)))?;
                return Ok(self.konst(id));
            }
            View::TyOp0(NAME_BOOL) => {
                let (prop, p) = (self.push(ZoleanExprKind::Sort(ZERO)), self.push(ZoleanExprKind::Bvar(0)));
                return Ok(self.push(ZoleanExprKind::ForallE(prop, p)));
            }
            View::TyOp2(NAME_ARROW, x, y) => {
                let (x, y) = (self.row(x)?, self.elem(y)?);
                return Ok(self.push(ZoleanExprKind::Lam(x, y)));
            }
            View::TyOp0(n) => (n, vec![]),
            View::TyOp1(n, x) => (n, vec![x]),
            View::TyOp2(n, x, y) => (n, vec![x, y]),
            _ => return Err(ZoleanError::InvalidWitness("expected a HOL type row".into())),
        };
        let name = self.name(n)?;
        let id = *self.names.ty_op_elems.get(&(name.to_vec(), args.len())).ok_or_else(|| missing("element of", name))?;
        let mut e = self.konst(id);
        for a in args {
            let a = self.row(a)?;
            e = self.push(ZoleanExprKind::App(e, a));
        }
        Ok(e)
    }

    /// A constant of the base at this type (`HolBase.baseDefs`).
    fn base_const(&mut self, n: u32, ty: u32) -> Result<Option<u32>, ZoleanError> {
        let Some(c) = base().consts.get(self.name(n)?) else { return Ok(None) };
        let mut at = None;
        if !self.matches(ty, &mut c.ty.iter(), &mut at) {
            return Ok(None);
        }
        let mut e = self.konst(c.id);
        if let Some(a) = at.filter(|_| c.takes_type) {
            let x = self.row(a)?;
            e = self.push(ZoleanExprKind::App(e, x));
            if c.takes_elem {
                let x = self.elem(a)?;
                e = self.push(ZoleanExprKind::App(e, x));
            }
        }
        Ok(Some(e))
    }

    fn name(&self, n: u32) -> Result<&[String], ZoleanError> {
        self.w.tb.names.get(n as usize).map(Vec::as_slice)
            .ok_or_else(|| ZoleanError::InvalidWitness("name handle out of range".into()))
    }

    fn ty_op(&mut self, n: u32, args: &[u32]) -> Result<u32, ZoleanError> {
        let name = self.name(n)?;
        let id = *self.names.ty_ops.get(&(name.to_vec(), args.len())).ok_or_else(|| missing("type operator", name))?;
        let mut e = self.konst(id);
        for &a in args {
            let a = self.row(a)?;
            e = self.push(ZoleanExprKind::App(e, a));
        }
        Ok(e)
    }

    /// `α` when row `ty` is `α → α → bool`.
    fn eq_dom(&self, ty: u32) -> Option<u32> {
        let View::TyOp2(NAME_ARROW, a, rest) = self.w.view_at(ty) else { return None };
        let View::TyOp2(NAME_ARROW, a2, b) = self.w.view_at(rest) else { return None };
        (a == a2 && self.w.view_at(b) == View::TyOp0(NAME_BOOL)).then_some(a)
    }

    /// The expression of a type or term row. Indices are kept, so a row has one translation at every depth.
    fn row(&mut self, h: u32) -> Result<u32, ZoleanError> {
        if let Some(&e) = self.rows.get(&h) {
            return Ok(e);
        }
        let older = |x: u32| {
            if x < h { Ok(x) } else { Err(ZoleanError::InvalidWitness("HOL row refers to a later row".into())) }
        };
        let e = match self.w.view_at(h) {
            View::TyVar(s) => {
                let s = self.w.tb.strs.get(s as usize)
                    .ok_or_else(|| ZoleanError::InvalidWitness("string handle out of range".into()))?;
                let id = *self.names.ty_vars.get(s).ok_or_else(|| missing("type variable", std::slice::from_ref(s)))?;
                self.konst(id)
            }
            View::TyOp0(NAME_BOOL) => self.push(ZoleanExprKind::Sort(ZERO)),
            View::TyOp0(n) => self.ty_op(n, &[])?,
            View::TyOp1(n, x) => self.ty_op(n, &[older(x)?])?,
            View::TyOp2(NAME_ARROW, x, y) => {
                let (x, y) = (self.row(older(x)?)?, self.row(older(y)?)?);
                self.push(ZoleanExprKind::ForallE(x, y))
            }
            View::TyOp2(n, x, y) => self.ty_op(n, &[older(x)?, older(y)?])?,
            View::Const(n, ty) => match self.eq_dom(older(ty)?) {
                Some(a) if n == NAME_EQ => {
                    let (eq, a) = (self.konst(EQ), self.row(a)?);
                    self.push(ZoleanExprKind::App(eq, a))
                }
                _ if let Some(e) = self.base_const(n, ty)? => e,
                _ => {
                    let name = self.name(n)?;
                    let id = *self.names.consts.get(&(name.to_vec(), ty)).ok_or_else(|| missing("constant", name))?;
                    self.konst(id)
                }
            },
            View::Fvar(n, ty) => {
                let name = self.name(n)?;
                let id = *self.names.fvars.get(&(name.to_vec(), ty)).ok_or_else(|| missing("variable", name))?;
                self.konst(id)
            }
            View::Bvar(i, _) => self.push(ZoleanExprKind::Bvar(u64::from(i))),
            View::App(f, x, _) => {
                let (f, x) = (self.row(older(f)?)?, self.row(older(x)?)?);
                self.push(ZoleanExprKind::App(f, x))
            }
            View::Abs(ty, body, _) => {
                let (ty, body) = (self.row(older(ty)?)?, self.row(older(body)?)?);
                self.push(ZoleanExprKind::Lam(ty, body))
            }
            View::HNil | View::HCons(..) | View::Bad => {
                return Err(ZoleanError::InvalidWitness("expected a HOL type or term row".into()));
            }
        };
        self.rows.insert(h, e);
        Ok(e)
    }

    fn sequent(&mut self, hyps: u32, concl: u32) -> Result<u32, ZoleanError> {
        let mut hs = Vec::new();
        let mut l = hyps;
        while let View::HCons(h, rest) = self.w.view_at(l) {
            if rest >= l {
                return Err(ZoleanError::InvalidWitness("HOL row refers to a later row".into()));
            }
            hs.push(h);
            l = rest;
        }
        if self.w.view_at(l) != View::HNil {
            return Err(ZoleanError::InvalidWitness("expected a HOL hypothesis list".into()));
        }
        let mut e = self.row(concl)?;
        for h in hs.into_iter().rev() {
            let h = self.row(h)?;
            e = self.push(ZoleanExprKind::ForallE(h, e));
        }
        Ok(e)
    }
}

/// `h₁ → … → hₙ → c` for the sequent `(hyps, concl)` of the arena `w`.
pub fn translate(w: &Witness, hyps: u32, concl: u32, names: &LeanNames) -> Result<Translated, ZoleanError> {
    let mut t = Tr { w, names, out: Rows::default(), rows: HashMap::new() };
    let root = t.sequent(hyps, concl)?;
    Ok(Translated { levels: levels(), exprs: t.out.exprs, root })
}

impl Translated {
    /// The hash under which the CIC book knows the proposition.
    pub fn expr_hash(&self) -> Result<[u64; 4], ZoleanError> {
        let wit = ZoleanWitness {
            levels: self.levels.clone(),
            exprs: self.exprs.clone(),
            facts: Vec::new(),
            goal_fact_idx: 0,
            goal_expr_idx: self.root,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let w = digest48_to_words(&wit.compute_goal_hash()?);
        Ok([w[0], w[1], w[2], w[3]])
    }
}

/// The theory with the names of `stmt` and, in this order, these axioms of HOL4's base (numbers below
/// [`base_axiom_count`], one for each slot; a number may repeat).
pub fn base_theory(stmt: &Witness, axioms: &[u8]) -> Result<HolTheory, ZoleanError> {
    let mut b = Builder::new();
    for name in &stmt.tb.names {
        b.name(&name.iter().map(String::as_str).collect::<Vec<_>>());
    }
    for s in &stmt.tb.strs {
        b.str_handle(s);
    }
    let none = b.hlist(&[]);
    let mut axs = Vec::with_capacity(axioms.len());
    for &i in axioms {
        let term = base().axioms.get(usize::from(i))
            .ok_or_else(|| ZoleanError::InvalidWitness(format!("HOL4's base has no axiom {i}")))?;
        axs.push((none, base_term(&mut b, &mut term.iter())));
    }
    let w = b.peek();
    if w.tb != stmt.tb {
        return Err(ZoleanError::InvalidWitness("an axiom has a name that the statement's tables do not".into()));
    }
    Ok(HolTheory::from_dag(&Dag { w, axs, steps: Vec::new() }))
}

/// The axioms of HOL4's base at the slots of `theory`, whose names `stmt` has; `None` when some axiom is another sequent.
/// What a prover sends with its certificate: [`base_theory`] of the result is `theory`.
pub fn base_axioms_of(theory: &HolTheory, stmt: &Witness) -> Option<Vec<u8>> {
    let known: HashMap<[u64; 4], u8> = (0..base_axiom_count() as u8)
        .filter_map(|i| Some((*base_theory(stmt, &[i]).ok()?.axiom_seq_hashes.first()?, i)))
        .collect();
    theory.axiom_seq_hashes.iter().map(|h| known.get(h).copied()).collect()
}

/// Check that `cert` proves the sequent `(hyps, concl)` of `stmt` from `axioms` of HOL4's base ([`base_theory`]), and declare
/// its translation as the constant `thm`.
///
/// `stmt` is the receiver's own statement: an arena holding the sequent, over the theory's name tables. `thm`
/// must be new in the environment that the entry is added to, which has the entries of [`base_env`].
#[allow(clippy::too_many_arguments)]
pub fn admit_hol_theorem(
    cert: &ZoleanCert,
    stmt: &Witness,
    hyps: u32,
    concl: u32,
    axioms: &[u8],
    names: &LeanNames,
    thm: u64,
    profile: BinZkProfile,
    target: BinTarget,
) -> Result<ZoleanEnvEntry, ZoleanError> {
    if cert.domain != ZoleanDomain::ZkHol || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem) {
        return Err(ZoleanError::StatementMismatch("expected a theorem certificate of the HOL book"));
    }
    let raw_hash = translate(stmt, hyps, concl, names)?.expr_hash()?;
    let theory = base_theory(stmt, axioms)?;
    cert.verify_closed(&theory.theory_root, &hol_sequent_hash48(&stmt.ar, hyps, concl), profile, target)?;
    Ok(ZoleanEnvEntry::DeclTyping { const_id: thm, num_us: 0, decl_kind: ZoleanDeclKind::Axiom, raw_hash })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::zkhol::{Builder, check_dag};
    use crate::zolean::{EMPTY_CTX_SENTINEL, HolographicEnv, ZoleanFactRule, ZoleanFactStep};

    const PROFILE: BinZkProfile = BinZkProfile::Standard128;
    const TARGET: BinTarget = BinTarget::Qrom128;

    /// `⊢ (λp. (λy. y) p) = (λp. p)` over `bool`.
    fn beta_abs(b: &mut Builder) -> u32 {
        let bo = b.bool_ty();
        let p = b.name(&["p"]);
        let p = b.fvar(p, bo);
        let y = b.bvar(0, bo);
        let id = b.abs(bo, y);
        let redex = b.app(id, p);
        let step = b.beta(redex);
        b.abs_thm(step, p)
    }

    /// [`translate`] is `trSeq` on every case that `HolToLeanCases.lean` writes: each clause of the translation, at a dozen types,
    /// the base's constants at other types than their own, and hypotheses in their order.
    #[test]
    fn hol_to_lean_agrees_with_the_lean_translation() {
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/zolean/hol_to_lean_cases.txt");
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/zolean)"));
        let text: &'static str = Box::leak(text.into_boxed_str());
        let (mut b, mut names, mut cases) = (Builder::new(), LeanNames::default(), 0);
        for line in text.lines() {
            let words: Vec<&'static str> = line.split(' ').collect();
            let id = |i: usize| words[i].parse::<u64>().unwrap();
            match words[..2] {
                ["name", "v"] => {
                    names.ty_vars.insert(words[2].into(), id(3));
                    names.ty_var_elems.insert(words[2].into(), id(4));
                }
                ["name", "o"] => {
                    let op = (name_of(words[2]), id(3) as usize);
                    names.ty_ops.insert(op.clone(), id(4));
                    names.ty_op_elems.insert(op, id(5));
                }
                ["name", kind] => {
                    let ty = base_type(&mut b, &mut words[4..].iter());
                    let of = if kind == "c" { &mut names.consts } else { &mut names.fvars };
                    assert!(of.insert((name_of(words[3]), ty), id(2)).is_none(), "two constants for one name: {line}");
                }
                ["case", _] => {
                    let mut ws = words[1..].iter();
                    let mut hyps = Vec::new();
                    while ws.as_slice()[0] != "|-" {
                        hyps.push(base_term(&mut b, &mut ws));
                    }
                    ws.next();
                    let concl = base_term(&mut b, &mut ws);
                    assert_eq!(ws.next(), Some(&"=>"));
                    let hyps = b.hlist(&hyps);
                    let ours = translate(&b.peek(), hyps, concl, &names).unwrap_or_else(|e| panic!("{e:?}: {line}"));
                    let mut rows = Rows::default();
                    let root = rows.base_expr(&mut ws);
                    assert_eq!(ws.next(), None, "{line}");
                    let lean = Translated { levels: levels(), exprs: rows.exprs, root };
                    assert_eq!(ours.expr_hash().unwrap(), lean.expr_hash().unwrap(), "{line}");
                    cases += 1;
                }
                _ => panic!("not a case: {line}"),
            }
        }
        assert!(cases >= 100, "{cases} cases");
        // A name that nobody gave a constant is refused.
        let (bo, q) = (b.bool_ty(), b.name(&["nobody"]));
        let (q, none) = (b.konst(q, bo), b.hlist(&[]));
        assert!(translate(&b.peek(), none, q, &names).is_err());
    }

    #[test]
    fn hol_to_lean_theorem_is_cited_by_a_closed_lean_certificate() {
        const THM: u64 = 77;
        let mut b = Builder::new();
        let step = beta_abs(&mut b) as usize;
        let dag = b.finish();
        check_dag(&dag).unwrap();
        let (hyps, concl) = (dag.steps[step].hyps, dag.steps[step].concl);
        let names = LeanNames::default();
        let hol = ZoleanCert::prove_zkhol_zk(&dag, &HolTheory::from_dag(&dag), step, PROFILE, [0x31; 32]).unwrap();

        let entry = admit_hol_theorem(&hol, &dag.w, hyps, concl, &[], &names, THM, PROFILE, TARGET).expect("admits");
        let ZoleanEnvEntry::DeclTyping { decl_kind, raw_hash, .. } = entry else { unreachable!() };
        let env = HolographicEnv::build(vec![entry.clone()]);

        // `thm : (fun p => (fun y => y) p) = fun p => p`, by citing the declaration.
        let t = translate(&dag.w, hyps, concl, &names).unwrap();
        let mut exprs = t.exprs.clone();
        let thm = exprs.len() as u32;
        exprs.push(ZoleanExprKind::Const { const_id: THM, ulst: NIL, is_ctor_nf: false, ctor_env_idx: None });
        let fact = |rank, cls, rule| ZoleanFactStep {
            rank,
            cls,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: thm,
            b_expr: t.root,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule,
        };
        let wit = ZoleanWitness {
            levels: t.levels.clone(),
            exprs,
            facts: vec![
                fact(1, 8, ZoleanFactRule::CiteEnv { sub: 0, decl_kind, env_idx: 0, raw_hash, poly_prem: None }),
                fact(2, 1, ZoleanFactRule::EqStruct { sub: 6, p1: Some(0), p2: None }),
            ],
            goal_fact_idx: 1,
            goal_expr_idx: t.root,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        };
        let goal = wit.compute_goal_hash().unwrap();
        let lean = ZoleanCert::prove_zklean_zk(&env, &wit, PROFILE, [0x32; 32]).expect("proves");
        lean.verify_closed(&env.env_root, &goal, PROFILE, TARGET).expect("verifies");

        // The certificate is for this sequent: the hypothesis list and the conclusion both count.
        let mut other = Builder::new();
        let step2 = beta_abs(&mut other);
        let (id, bo) = (other.name(&["p"]), other.bool_ty());
        let p = other.fvar(id, bo);
        let (hyps2, concl2) = (other.hlist(&[p]), other.eq(p, p));
        let mut names2 = names.clone();
        names2.fvars.insert((vec!["p".into()], bo), 5);
        let same = other.seq(step2).concl;
        for (h, c) in [(hyps2, same), (hyps, concl2)] {
            assert!(admit_hol_theorem(&hol, &other.peek(), h, c, &[], &names2, THM, PROFILE, TARGET).is_err());
        }
    }
}
