//! A HOL theorem as a declaration of the CIC book's environment.
//!
//! [`translate`] writes a HOL sequent as a Lean proposition (`PanZk.ZkHol.HolToLean.trSeq`): `bool` is
//! `Prop`, `a → b` is a `Π`, primitive equality is `Eq`, the types and constants of HOL4's first theories are those of
//! `PanZk.ZkHol.HolBase.base` (Lean's connectives, `num`, products, sums, options), hypotheses are premises, a constant that HOL defines by `c = t` is the
//! translation of `t` at the instance where it stands, and every other name is a constant that
//! [`LeanNames`] gives. [`admit_hol_theorem`] is the receiver: it checks a certificate of the HOL book against a
//! statement it holds itself, over a theory whose axioms are definitions or among the base's, and returns the
//! environment entry that declares the translated statement. The environment it goes into has the entries of
//! [`base_env`]; certificates of the CIC book over it are ordinary closed ones.
//!
//! `PanZk.ZkHol.HolToLeanBridge.hol4Run_admits` is the statement about an accepted run: `trSeq` of its sequent has a proof
//! term in the environment before the declaration. The base's axioms are theorems there, over equality,
//! a choice function, subtypes and the natural numbers (`HolBaseSound`), and a definition holds because it is unfolded, so the HOL theory adds no assumption. Three
//! things are assumed of this receiver:
//! that a certificate it accepts is of such a run (the proof system); that [`translate`], which is not the Lean function,
//! computes `trSeq` (the test compares the two on `PanZk.ZkHol.HolToLeanCases`, and no theorem says it of every sequent), and refuses definitions that are not
//! `DefsOk` in some order; and
//! that each constant that [`LeanNames`] gives is declared in the environment at the translated type (`Carriers.Ok`), which is
//! for whoever writes the names to see to.

use std::collections::{HashMap, HashSet};
use std::sync::OnceLock;

use dsig_binfield::{BinTarget, BinZkProfile};

use super::{
    HolTheory, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry, ZoleanError,
    ZoleanExprKind, ZoleanLevelKind, ZoleanWitness, digest48_to_words, hol_sequent_hash48,
};
use crate::zkhol::article::Slice;
use crate::zkhol::{Builder, Dag, NAME_ARROW, NAME_BOOL, NAME_EQ, Tables, View, Witness};

/// HOL4's base as `PanZk.ZkHol.HolBaseEmit` prints it.
const HOL_BASE: &str = include_str!("../../../panzk-zkvm/artifacts/zolean/hol_base.txt");

/// The constants that the names of a statement stand for, for those that are neither the base's nor defined. Constants and free variables are told apart by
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

/// A constant of the base: its number, the variables of its generic type whose types it takes and then those of which it takes an
/// element, and that type in the notation of [`HOL_BASE`].
struct BaseConst {
    id: u64,
    types: Vec<&'static str>,
    elems: Vec<&'static str>,
    ty: Vec<&'static str>,
}

struct Base {
    decls: Vec<Vec<&'static str>>,
    /// By name and number of arguments: the constant of the type operator, and one that gives an element.
    ops: HashMap<(Vec<String>, usize), (u64, u64)>,
    consts: HashMap<Vec<String>, BaseConst>,
    axioms: Vec<Vec<&'static str>>,
}

fn base() -> &'static Base {
    static BASE: OnceLock<Base> = OnceLock::new();
    BASE.get_or_init(|| {
        let mut base = Base { decls: Vec::new(), ops: HashMap::new(), consts: HashMap::new(), axioms: Vec::new() };
        let number = |w: &str| w.parse().expect("hol_base.txt: a constant's number");
        let vars = |w: &'static str| if w == "-" { Vec::new() } else { w.split(',').collect() };
        for line in HOL_BASE.lines() {
            let words: Vec<&'static str> = line.split(' ').collect();
            match words[0] {
                "decl" => base.decls.push(words[1..].to_vec()),
                "axiom" => base.axioms.push(words[1..].to_vec()),
                // name, arguments, `c` id, `c` element
                "op" => {
                    let arity = words[2].parse().expect("hol_base.txt: a number of arguments");
                    base.ops.insert((name_of(words[1]), arity), (number(words[4]), number(words[6])));
                }
                // name, `c` id, types, elements, generic type
                "const" => {
                    let entry = BaseConst { id: number(words[3]), types: vars(words[4]), elems: vars(words[5]), ty: words[6..].to_vec() };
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

/// The entries of `PanZk.ZkHol.HolBaseEnv.baseEnv`: equality, choice, subtypes and numbers, the connectives of HOL4's `bool` with what they
/// unfold to, the first data types, and the axioms. Lean's kernel has checked the proofs of the theorems among them.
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

/// Types and terms, each once. What a definition stands for at an instance is a term that the statement's arena need not have.
#[derive(Default)]
struct Terms {
    views: Vec<View>,
    ids: HashMap<View, u32>,
}

/// `v` with other rows for its children.
fn with_children(v: View, f: &mut impl FnMut(u32) -> Result<u32, ZoleanError>) -> Result<View, ZoleanError> {
    Ok(match v {
        View::TyVar(_) | View::TyOp0(_) | View::HNil | View::Bad => v,
        View::TyOp1(n, x) => View::TyOp1(n, f(x)?),
        View::TyOp2(n, x, y) => View::TyOp2(n, f(x)?, f(y)?),
        View::Const(n, ty) => View::Const(n, f(ty)?),
        View::Fvar(n, ty) => View::Fvar(n, f(ty)?),
        View::Bvar(i, ty) => View::Bvar(i, f(ty)?),
        View::App(g, x, ty) => View::App(f(g)?, f(x)?, f(ty)?),
        View::Abs(a, x, ty) => View::Abs(f(a)?, f(x)?, f(ty)?),
        View::HCons(x, l) => View::HCons(f(x)?, f(l)?),
    })
}

fn children(v: View) -> Vec<u32> {
    let mut out = Vec::new();
    with_children(v, &mut |x| {
        out.push(x);
        Ok(x)
    })
    .expect("no child is refused");
    out
}

impl Terms {
    fn push(&mut self, v: View) -> u32 {
        let next = self.views.len() as u32;
        *self.ids.entry(v).or_insert_with(|| {
            self.views.push(v);
            next
        })
    }

    fn view(&self, h: u32) -> View {
        self.views[h as usize]
    }

    /// Row `h` of `w`, which has to be well formed with all that it is made of.
    fn import(&mut self, w: &Witness, h: u32, done: &mut HashMap<u32, u32>) -> Result<u32, ZoleanError> {
        if let Some(&x) = done.get(&h) {
            return Ok(x);
        }
        if !w.row_ok(h) {
            return Err(ZoleanError::InvalidWitness("a HOL row is not well formed".into()));
        }
        let v = with_children(w.view_at(h), &mut |x| self.import(w, x, done))?;
        if let View::Abs(ty, body, _) = v
            && !self.leaves(body, 0, &mut HashSet::new(), &|leaf, depth| !matches!(leaf, View::Bvar(i, of) if i == depth && of != ty))
        {
            return Err(ZoleanError::InvalidWitness("a bound variable has another type than its binder".into()));
        }
        let x = self.push(v);
        done.insert(h, x);
        Ok(x)
    }

    /// Whether `ok` holds of every variable of the term `h`, given how many binders of `h` it is under.
    fn leaves(&self, h: u32, depth: u32, seen: &mut HashSet<(u32, u32)>, ok: &impl Fn(View, u32) -> bool) -> bool {
        if !seen.insert((h, depth)) {
            return true;
        }
        match self.view(h) {
            View::App(f, x, _) => self.leaves(f, depth, seen, ok) && self.leaves(x, depth, seen, ok),
            View::Abs(_, x, _) => self.leaves(x, depth + 1, seen, ok),
            v @ (View::Bvar(..) | View::Fvar(..)) => ok(v, depth),
            _ => true,
        }
    }

    /// Row `h` with the types `at` for its type variables (`tmTySubst`).
    fn instantiate(&mut self, h: u32, at: &HashMap<u32, u32>, done: &mut HashMap<u32, u32>) -> u32 {
        if let Some(&x) = done.get(&h) {
            return x;
        }
        let x = match self.view(h) {
            View::TyVar(s) => at.get(&s).copied().unwrap_or(h),
            v => {
                let v = with_children(v, &mut |x| Ok(self.instantiate(x, at, done))).expect("an instance is never refused");
                self.push(v)
            }
        };
        done.insert(h, x);
        x
    }

    /// Whether `ty` is an instance of `pat`, with what the type variables of `pat` stand for in `at`.
    fn instance_of(&self, pat: u32, ty: u32, at: &mut HashMap<u32, u32>, seen: &mut HashSet<(u32, u32)>) -> bool {
        if !seen.insert((pat, ty)) {
            return true;
        }
        match (self.view(pat), self.view(ty)) {
            (View::TyVar(s), _) => *at.entry(s).or_insert(ty) == ty,
            (View::TyOp0(m), View::TyOp0(n)) => m == n,
            (View::TyOp1(m, x), View::TyOp1(n, a)) => m == n && self.instance_of(x, a, at, seen),
            (View::TyOp2(m, x, y), View::TyOp2(n, a, b)) => m == n && self.instance_of(x, a, at, seen) && self.instance_of(y, b, at, seen),
            _ => false,
        }
    }

    /// Everything that `h` is made of.
    fn parts(&self, h: u32) -> HashSet<u32> {
        let (mut seen, mut stack) = (HashSet::new(), vec![h]);
        while let Some(h) = stack.pop() {
            if seen.insert(h) {
                stack.extend(children(self.view(h)));
            }
        }
        seen
    }

    fn ty_vars(&self, h: u32) -> HashSet<u32> {
        self.parts(h).into_iter().filter(|&x| matches!(self.view(x), View::TyVar(_))).collect()
    }

    /// `c`'s name, its type and `t`, when `h` is `c = t`.
    fn defining(&self, h: u32) -> Option<(u32, u32, u32)> {
        let View::App(l, body, _) = self.view(h) else { return None };
        let View::App(eq, c, _) = self.view(l) else { return None };
        let (View::Const(NAME_EQ, eq_ty), View::Const(name, ty)) = (self.view(eq), self.view(c)) else { return None };
        (self.eq_dom(eq_ty) == Some(ty)).then_some((name, ty, body))
    }

    /// `α` when row `ty` is `α → α → bool`.
    fn eq_dom(&self, ty: u32) -> Option<u32> {
        let View::TyOp2(NAME_ARROW, a, rest) = self.view(ty) else { return None };
        let View::TyOp2(NAME_ARROW, a2, b) = self.view(rest) else { return None };
        (a == a2 && self.view(b) == View::TyOp0(NAME_BOOL)).then_some(a)
    }
}

struct Tr<'a> {
    tb: &'a Tables,
    names: &'a LeanNames,
    /// [`LeanNames::consts`] and [`LeanNames::fvars`], with the types as rows of `terms`.
    consts: HashMap<(&'a [String], u32), u64>,
    fvars: HashMap<(&'a [String], u32), u64>,
    terms: Terms,
    /// The definitions, by the name of the constant: its generic type and its body.
    defs: HashMap<u32, (u32, u32)>,
    out: Rows,
    rows: HashMap<u32, u32>,
}

fn refused(why: impl Into<String>) -> ZoleanError {
    ZoleanError::InvalidWitness(why.into())
}

fn missing(what: &str, name: &[String]) -> ZoleanError {
    refused(format!("no Lean constant for the HOL {what} {}", name.join(".")))
}

impl<'a> Tr<'a> {
    /// The translation of what `w` has, with the definitions at the rows `definitions`. These may come in any order; `HolToLean.DefsOk` has to hold in some.
    fn new(w: &'a Witness, definitions: &[u32], names: &'a LeanNames, done: &mut HashMap<u32, u32>) -> Result<Self, ZoleanError> {
        let mut terms = Terms::default();
        let mut typed = |of: &'a HashMap<(Vec<String>, u32), u64>| {
            of.iter().map(|((n, ty), id)| Ok(((n.as_slice(), terms.import(w, *ty, done)?), *id))).collect::<Result<_, ZoleanError>>()
        };
        let (consts, fvars) = (typed(&names.consts)?, typed(&names.fvars)?);
        let mut t = Tr { tb: &w.tb, names, consts, fvars, terms, defs: HashMap::new(), out: Rows::default(), rows: HashMap::new() };
        for &d in definitions {
            let row = t.terms.import(w, d, done)?;
            t.define(row)?;
        }
        t.in_some_order()?;
        Ok(t)
    }

    /// Takes the definition at row `h`, or refuses it: it has to be `c = t` for a constant `c` that is not the base's, `t` closed, and no type variable in `t` that `c`'s
    /// type does not have.
    fn define(&mut self, h: u32) -> Result<(), ZoleanError> {
        let (name, ty, body) = self.terms.defining(h).ok_or_else(|| refused("not a definition of a constant"))?;
        let dotted = self.name(name)?.join(".");
        if name == NAME_EQ || base().consts.contains_key(self.name(name)?) {
            return Err(refused(format!("{dotted} has a meaning already")));
        }
        if !self.terms.leaves(body, 0, &mut HashSet::new(), &|leaf, depth| matches!(leaf, View::Bvar(i, _) if i < depth)) {
            return Err(refused(format!("the definition of {dotted} has a free variable")));
        }
        if !self.terms.ty_vars(body).is_subset(&self.terms.ty_vars(ty)) {
            return Err(refused(format!("the definition of {dotted} has a type variable that its type does not have")));
        }
        match self.defs.insert(name, (ty, body)) {
            Some(before) if before != (ty, body) => Err(refused(format!("two definitions of {dotted}"))),
            _ => Ok(()),
        }
    }

    /// Whether the definitions can be made one after the other: none speaks of itself, by itself or through others.
    fn in_some_order(&self) -> Result<(), ZoleanError> {
        let uses: HashMap<u32, HashSet<u32>> = self.defs.iter()
            .map(|(&c, &(_, body))| {
                let of = self.terms.parts(body).into_iter().filter_map(|x| match self.terms.view(x) {
                    View::Const(n, _) if self.defs.contains_key(&n) => Some(n),
                    _ => None,
                });
                (c, of.collect())
            })
            .collect();
        if super::definitions_acyclic(uses) {
            Ok(())
        } else {
            Err(refused("a definition speaks of itself"))
        }
    }

    fn push(&mut self, k: ZoleanExprKind) -> u32 {
        self.out.push(k)
    }

    fn konst(&mut self, id: u64) -> u32 {
        self.out.konst(id)
    }

    /// Whether row `h` is an instance of the generic type at `ws`; `at` is what the variables stand for.
    fn matches(&self, h: u32, ws: &mut std::slice::Iter<'_, &'static str>, at: &mut HashMap<&'static str, u32>) -> bool {
        if word(ws) == "v" {
            return *at.entry(word(ws)).or_insert(h) == h;
        }
        let (name, arity) = (word(ws), word(ws));
        let (n, args): (u32, Vec<u32>) = match self.terms.view(h) {
            View::TyOp0(n) => (n, vec![]),
            View::TyOp1(n, x) => (n, vec![x]),
            View::TyOp2(n, x, y) => (n, vec![x, y]),
            _ => return false,
        };
        arity == args.len().to_string()
            && self.name(n).is_ok_and(|have| have == name_of(name))
            && args.into_iter().all(|x| self.matches(x, ws, at))
    }

    /// The constant `id` applied to `args`.
    fn apply(&mut self, id: u64, args: &[u32]) -> u32 {
        let head = self.konst(id);
        args.iter().fold(head, |f, &a| self.push(ZoleanExprKind::App(f, a)))
    }

    /// An element of the type of row `ty` (`HolToLean.Carriers.wit`).
    fn elem(&mut self, ty: u32) -> Result<u32, ZoleanError> {
        let (n, args) = match self.terms.view(ty) {
            View::TyVar(s) => {
                let s = &self.tb.strs[s as usize];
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
            _ => return Err(refused("expected a HOL type row")),
        };
        let op = (self.name(n)?.to_vec(), args.len());
        let id = base().ops.get(&op).map(|o| o.1).or_else(|| self.names.ty_op_elems.get(&op).copied()).ok_or_else(|| missing("element of", &op.0))?;
        let args = args.into_iter().map(|a| self.row(a)).collect::<Result<Vec<_>, _>>()?;
        Ok(self.apply(id, &args))
    }

    /// A constant of the base at this type (`HolBase.baseCn`).
    fn base_const(&mut self, n: u32, ty: u32) -> Result<Option<u32>, ZoleanError> {
        let Some(c) = base().consts.get(self.name(n)?) else { return Ok(None) };
        let mut at = HashMap::new();
        if !self.matches(ty, &mut c.ty.iter(), &mut at) {
            return Ok(None);
        }
        let mut args = Vec::with_capacity(c.types.len() + c.elems.len());
        for v in &c.types {
            args.push(self.row(at[v])?);
        }
        for v in &c.elems {
            args.push(self.elem(at[v])?);
        }
        Ok(Some(self.apply(c.id, &args)))
    }

    /// A defined constant at this type: its body at the instance (`HolToLean.withDef`).
    fn defined(&mut self, n: u32, ty: u32) -> Result<Option<u32>, ZoleanError> {
        let Some(&(gty, body)) = self.defs.get(&n) else { return Ok(None) };
        let mut at = HashMap::new();
        if !self.terms.instance_of(gty, ty, &mut at, &mut HashSet::new()) {
            return Ok(None);
        }
        let body = self.terms.instantiate(body, &at, &mut HashMap::new());
        self.row(body).map(Some)
    }

    fn name(&self, n: u32) -> Result<&'a [String], ZoleanError> {
        self.tb.names.get(n as usize).map(Vec::as_slice).ok_or_else(|| refused("name handle out of range"))
    }

    fn ty_op(&mut self, n: u32, args: &[u32]) -> Result<u32, ZoleanError> {
        let op = (self.name(n)?.to_vec(), args.len());
        let id = base().ops.get(&op).map(|o| o.0).or_else(|| self.names.ty_ops.get(&op).copied()).ok_or_else(|| missing("type operator", &op.0))?;
        let args = args.iter().map(|&a| self.row(a)).collect::<Result<Vec<_>, _>>()?;
        Ok(self.apply(id, &args))
    }

    /// The expression of a type or term row. Indices are kept, so a row has one translation at every depth.
    fn row(&mut self, h: u32) -> Result<u32, ZoleanError> {
        if let Some(&e) = self.rows.get(&h) {
            return Ok(e);
        }
        let e = match self.terms.view(h) {
            View::TyVar(s) => {
                let s = self.tb.strs.get(s as usize).ok_or_else(|| refused("string handle out of range"))?;
                let id = *self.names.ty_vars.get(s).ok_or_else(|| missing("type variable", std::slice::from_ref(s)))?;
                self.konst(id)
            }
            View::TyOp0(NAME_BOOL) => self.push(ZoleanExprKind::Sort(ZERO)),
            View::TyOp0(n) => self.ty_op(n, &[])?,
            View::TyOp1(n, x) => self.ty_op(n, &[x])?,
            View::TyOp2(NAME_ARROW, x, y) => {
                let (x, y) = (self.row(x)?, self.row(y)?);
                self.push(ZoleanExprKind::ForallE(x, y))
            }
            View::TyOp2(n, x, y) => self.ty_op(n, &[x, y])?,
            View::Const(n, ty) => match self.terms.eq_dom(ty) {
                Some(a) if n == NAME_EQ => {
                    let a = self.row(a)?;
                    self.apply(EQ, &[a])
                }
                _ => {
                    if let Some(e) = self.base_const(n, ty)? {
                        e
                    } else if let Some(e) = self.defined(n, ty)? {
                        e
                    } else {
                        let name = self.name(n)?;
                        let id = *self.consts.get(&(name, ty)).ok_or_else(|| missing("constant", name))?;
                        self.konst(id)
                    }
                }
            },
            View::Fvar(n, ty) => {
                let name = self.name(n)?;
                let id = *self.fvars.get(&(name, ty)).ok_or_else(|| missing("variable", name))?;
                self.konst(id)
            }
            View::Bvar(i, _) => self.push(ZoleanExprKind::Bvar(u64::from(i))),
            View::App(f, x, _) => {
                let (f, x) = (self.row(f)?, self.row(x)?);
                self.push(ZoleanExprKind::App(f, x))
            }
            View::Abs(ty, body, _) => {
                let (ty, body) = (self.row(ty)?, self.row(body)?);
                self.push(ZoleanExprKind::Lam(ty, body))
            }
            View::HNil | View::HCons(..) | View::Bad => return Err(refused("expected a HOL type or term row")),
        };
        self.rows.insert(h, e);
        Ok(e)
    }

    fn sequent(&mut self, hyps: u32, concl: u32) -> Result<u32, ZoleanError> {
        let mut hs = Vec::new();
        let mut l = hyps;
        while let View::HCons(h, rest) = self.terms.view(l) {
            hs.push(h);
            l = rest;
        }
        if self.terms.view(l) != View::HNil {
            return Err(refused("expected a HOL hypothesis list"));
        }
        let mut e = self.row(concl)?;
        for h in hs.into_iter().rev() {
            let h = self.row(h)?;
            e = self.push(ZoleanExprKind::ForallE(h, e));
        }
        Ok(e)
    }
}

/// `h₁ → … → hₙ → c` for the sequent `(hyps, concl)` of the arena `w`, with the constants unfolded whose defining equations are the rows
/// `definitions` of `w`.
pub fn translate(w: &Witness, definitions: &[u32], hyps: u32, concl: u32, names: &LeanNames) -> Result<Translated, ZoleanError> {
    let mut done = HashMap::new();
    let mut t = Tr::new(w, definitions, names, &mut done)?;
    let (hyps, concl) = (t.terms.import(w, hyps, &mut done)?, t.terms.import(w, concl, &mut done)?);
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

/// An axiom of a theory that [`admit_hol_theorem`] takes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HolAxiom {
    /// One of HOL4's base, by its number below [`base_axiom_count`].
    Base(u8),
    /// The definition whose equation `c = t` is this row of the statement's arena.
    Definition(u32),
}

/// The theory with the names of `stmt` and, in this order, these axioms, one for each slot; an axiom may repeat.
pub fn theory_of(stmt: &Witness, axioms: &[HolAxiom]) -> Result<HolTheory, ZoleanError> {
    let (mut terms, mut done) = (Terms::default(), HashMap::new());
    for row in definitions_of(axioms) {
        terms.import(stmt, row, &mut done)?;
    }
    let source = Dag { w: stmt.clone(), axs: Vec::new(), steps: Vec::new() };
    let mut s = Slice::new(&source);
    let none = s.b.hlist(&[]);
    let mut axs = Vec::with_capacity(axioms.len());
    for axiom in axioms {
        let concl = match *axiom {
            HolAxiom::Base(i) => {
                let words = base().axioms.get(usize::from(i)).ok_or_else(|| refused(format!("HOL4's base has no axiom {i}")))?;
                base_term(&mut s.b, &mut words.iter())
            }
            HolAxiom::Definition(row) => s.term(row),
        };
        axs.push((none, concl));
    }
    let w = s.b.peek();
    if w.tb != stmt.tb {
        return Err(refused("an axiom has a name that the statement's tables do not"));
    }
    Ok(HolTheory::from_dag(&Dag { w, axs, steps: Vec::new() }))
}

/// The axioms of `dag` as [`admit_hol_theorem`] takes them, with the definitions added to `b`, the builder of the statement, which has the name tables of `dag`. What a
/// prover sends with its certificate. `None` when an axiom is neither the base's nor a definition of a constant.
pub fn axioms_of(dag: &Dag, b: &mut Builder) -> Option<Vec<HolAxiom>> {
    let w = b.peek();
    if w.tb != dag.w.tb {
        return None;
    }
    let known: HashMap<[u64; 4], u8> = (0..base_axiom_count() as u8)
        .filter_map(|i| Some((*theory_of(&w, &[HolAxiom::Base(i)]).ok()?.axiom_seq_hashes.first()?, i)))
        .collect();
    let hashes = HolTheory::from_dag(dag).axiom_seq_hashes;
    let mut s = Slice { cut: None, d: dag, b: std::mem::take(b), terms: HashMap::new(), steps: HashMap::new() };
    let axioms = hashes.iter().zip(&dag.axs).map(|(hash, &(hyps, concl))| {
        if let Some(&i) = known.get(hash) {
            return Some(HolAxiom::Base(i));
        }
        let (l, _, _) = Dag::eq_parts(&dag.w, concl)?;
        let defines = dag.w.view_at(hyps) == View::HNil && matches!(dag.w.view_at(l), View::Const(..));
        defines.then(|| HolAxiom::Definition(s.term(concl)))
    });
    let axioms = axioms.collect();
    *b = s.b;
    axioms
}

/// Check that `cert` proves the sequent `(hyps, concl)` of `stmt` from `axioms` ([`theory_of`]), and declare
/// its translation as the constant `thm`.
///
/// `stmt` is the receiver's own statement: an arena holding the sequent, over the theory's name tables. The definitions among `axioms` are the prover's, rows that
/// it added to that arena: the declared proposition has them unfolded, so it says what they say and rests on none. `thm`
/// must be new in the environment that the entry is added to, which has the entries of [`base_env`].
#[allow(clippy::too_many_arguments)]
pub fn admit_hol_theorem(
    cert: &ZoleanCert,
    stmt: &Witness,
    hyps: u32,
    concl: u32,
    axioms: &[HolAxiom],
    names: &LeanNames,
    thm: u64,
    profile: BinZkProfile,
    target: BinTarget,
) -> Result<ZoleanEnvEntry, ZoleanError> {
    if cert.domain != ZoleanDomain::ZkHol || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem) {
        return Err(ZoleanError::StatementMismatch("expected a theorem certificate of the HOL book"));
    }
    let raw_hash = translate(stmt, &definitions_of(axioms), hyps, concl, names)?.expr_hash()?;
    let theory = theory_of(stmt, axioms)?;
    cert.verify_closed(&theory.theory_root, &hol_sequent_hash48(&stmt.ar, hyps, concl), profile, target)?;
    Ok(ZoleanEnvEntry::DeclTyping { const_id: thm, num_us: 0, decl_kind: ZoleanDeclKind::Axiom, raw_hash })
}

/// The rows of the definitions among `axioms`, for [`translate`].
pub fn definitions_of(axioms: &[HolAxiom]) -> Vec<u32> {
    axioms.iter().filter_map(|a| if let HolAxiom::Definition(row) = *a { Some(row) } else { None }).collect()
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
        let path = concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm", "/artifacts/zolean/hol_to_lean_cases.txt");
        let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/zolean)"));
        let text: &'static str = Box::leak(text.into_boxed_str());
        let (mut b, mut names, mut defs, mut cases) = (Builder::new(), LeanNames::default(), Vec::new(), 0);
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
                ["def", _] => defs.push(base_term(&mut b, &mut words[1..].iter())),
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
                    let ours = translate(&b.peek(), &defs, hyps, concl, &names).unwrap_or_else(|e| panic!("{e:?}: {line}"));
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
        assert!(cases >= 200 && defs.len() >= 5, "{cases} cases, {} definitions", defs.len());
        // A name that nobody gave a constant is refused.
        let (bo, q) = (b.bool_ty(), b.name(&["nobody"]));
        let (q, none) = (b.konst(q, bo), b.hlist(&[]));
        assert!(translate(&b.peek(), &defs, none, q, &names).is_err());
    }

    #[test]
    fn definition_chain_and_diamond() {
        let mut graph = HashMap::from([(0, HashSet::new()), (1, HashSet::from([0])),
            (2, HashSet::from([0])), (3, HashSet::from([1, 2]))]);
        for i in 4..1024 {
            graph.insert(i, HashSet::from([i - 1]));
        }
        assert!(super::super::definitions_acyclic(graph.clone()));
        graph.get_mut(&0).unwrap().insert(1023);
        assert!(!super::super::definitions_acyclic(graph));
    }

    /// What HOL's kernel would not define is no definition here.
    #[test]
    fn hol_to_lean_refuses_what_defines_nothing() {
        let mut b = Builder::new();
        let (bo, a) = (b.bool_ty(), b.ty_var("A"));
        let p = b.arrow(a, bo);
        let names = [&["t"][..], &["u"], &["v"], &["HOL4", "bool", "T"], &["HOL4", "bool", "!"], &["x"]].map(|n| b.name(n));
        let [t, u, v, tru, all, x] = names;
        let (t, u, tru) = (b.konst(t, bo), b.konst(u, bo), b.konst(tru, bo));
        let none = b.hlist(&[]);
        let empty = LeanNames::default();
        let refused = |b: &Builder, defs: &[u32], concl: u32| translate(&b.peek(), defs, none, concl, &empty).is_err();

        let (t_is_true, u_is_t, t_is_u) = (b.eq(t, tru), b.eq(u, t), b.eq(t, u));
        assert!(!refused(&b, &[u_is_t, t_is_true], u), "one definition uses the other, in any order");
        assert!(refused(&b, &[u_is_t], u), "nothing says what t is");
        assert!(refused(&b, &[u_is_t, t_is_u], tru), "each defines the other");
        let itself = b.eq(t, t);
        assert!(refused(&b, &[itself], tru), "t = t");
        assert!(refused(&b, &[t_is_true, t_is_u], tru), "two definitions of t");
        let of_the_base = b.eq(tru, t);
        assert!(refused(&b, &[of_the_base], tru), "T has a meaning");
        assert!(refused(&b, &[tru], tru), "no equation");
        let free = b.fvar(x, bo);
        let free = b.eq(t, free);
        assert!(refused(&b, &[free], tru), "a free variable");
        // `v = ∀x:A. x = x` is `v : bool`, which does not say what `A` is: at two types it could be two things.
        let quant_ty = b.arrow(p, bo);
        let (quant, x, v) = (b.konst(all, quant_ty), b.bvar(0, a), b.konst(v, bo));
        let same = b.eq(x, x);
        let same = b.abs(a, same);
        let always = b.app(quant, same);
        let hidden = b.eq(v, always);
        assert!(refused(&b, &[hidden], tru), "a type variable that v does not have");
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
        let t = translate(&dag.w, &[], hyps, concl, &names).unwrap();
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
