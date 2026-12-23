//! A HOL theorem as a declaration of the CIC book's environment.
//!
//! [`translate`] writes a HOL sequent as a Lean proposition (`PanZk.ZkHol.HolToLean.trSeq`): `bool` is
//! `Prop`, `a → b` is a `Π`, primitive equality is `Eq`, hypotheses are premises, and every other name is a
//! constant that [`LeanNames`] gives. [`admit_hol_theorem`] is the receiver: it checks a certificate of the
//! HOL book against a statement it holds itself, over a theory without axioms, and returns the environment
//! entry that declares the translated statement. Certificates of the CIC book over an environment
//! with that entry are ordinary closed ones.
//!
//! `PanZk.ZkHol.HolToLeanBridge.zkHolRun_admits` is the statement about the run: the declared proposition has
//! a proof term in the environment before the declaration, given the facts about `Eq` in
//! `HolToLean.Kit` and constants of the translated types.

use std::collections::HashMap;

use dsig_binfield::{BinTarget, BinZkProfile};

use super::{
    HolTheory, ZoleanCert, ZoleanDeclKind, ZoleanDomain, ZoleanEntryMode, ZoleanEnvEntry, ZoleanError,
    ZoleanExprKind, ZoleanLevelKind, ZoleanWitness, digest48_to_words, hol_sequent_hash48,
};
use crate::zkhol::{Dag, NAME_ARROW, NAME_BOOL, NAME_EQ, View, Witness};

/// The constants that the names of a statement stand for. Constants and free variables are told apart by
/// their type, a row of the statement's arena.
#[derive(Clone, Debug, Default)]
pub struct LeanNames {
    /// `Eq` at `Type`.
    pub eq: u64,
    pub ty_vars: HashMap<String, u64>,
    /// By name and number of arguments.
    pub ty_ops: HashMap<(Vec<String>, usize), u64>,
    pub consts: HashMap<(Vec<String>, u32), u64>,
    pub fvars: HashMap<(Vec<String>, u32), u64>,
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

struct Tr<'a> {
    w: &'a Witness,
    names: &'a LeanNames,
    exprs: Vec<ZoleanExprKind>,
    ids: HashMap<ZoleanExprKind, u32>,
    rows: HashMap<u32, u32>,
}

fn missing(what: &str, name: &[String]) -> ZoleanError {
    ZoleanError::InvalidWitness(format!("no Lean constant for the HOL {what} {}", name.join(".")))
}

impl Tr<'_> {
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
                    let (eq, a) = (self.konst(self.names.eq), self.row(a)?);
                    self.push(ZoleanExprKind::App(eq, a))
                }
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
    let mut t = Tr { w, names, exprs: Vec::new(), ids: HashMap::new(), rows: HashMap::new() };
    let root = t.sequent(hyps, concl)?;
    Ok(Translated { levels: vec![ZoleanLevelKind::ListNil, ZoleanLevelKind::Zero], exprs: t.exprs, root })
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

/// Check that `cert` proves the sequent `(hyps, concl)` of `stmt` with no HOL axioms, and declare its translation
/// as the constant `thm`.
///
/// `stmt` is the receiver's own statement: an arena holding the sequent, over the theory's name tables. `thm`
/// must be new in the environment that the entry is added to.
#[allow(clippy::too_many_arguments)]
pub fn admit_hol_theorem(
    cert: &ZoleanCert,
    stmt: &Witness,
    hyps: u32,
    concl: u32,
    names: &LeanNames,
    thm: u64,
    profile: BinZkProfile,
    target: BinTarget,
) -> Result<ZoleanEnvEntry, ZoleanError> {
    if cert.domain != ZoleanDomain::ZkHol || !matches!(cert.entry_mode, ZoleanEntryMode::Theorem) {
        return Err(ZoleanError::StatementMismatch("expected a theorem certificate of the HOL book"));
    }
    let raw_hash = translate(stmt, hyps, concl, names)?.expr_hash()?;
    let theory = HolTheory::from_dag(&Dag { w: stmt.clone(), axs: Vec::new(), steps: Vec::new() });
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
    const LEAN: &str = include_str!("../../../../lean/PanZk/ZkHol/HolToLeanPins.lean");

    fn sexp(t: &Translated, e: u32) -> String {
        match t.exprs[e as usize] {
            ZoleanExprKind::Bvar(i) => format!("b{i}"),
            ZoleanExprKind::Const { const_id, .. } => format!("c{const_id}"),
            ZoleanExprKind::Sort(ZERO) => "Prop".into(),
            ZoleanExprKind::App(f, a) => format!("({} {})", sexp(t, f), sexp(t, a)),
            ZoleanExprKind::Lam(a, b) => format!("(fun {} {})", sexp(t, a), sexp(t, b)),
            ZoleanExprKind::ForallE(a, b) => format!("(pi {} {})", sexp(t, a), sexp(t, b)),
            k => panic!("unexpected {k:?}"),
        }
    }

    /// The literal that `HolToLeanPins.lean` checks against `trSeq`.
    fn pin(name: &str) -> &'static str {
        let rest = LEAN.split_once(&format!("def {name} : String := \"")).expect("the pin").1;
        rest.split_once('"').unwrap().0
    }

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

    #[test]
    fn hol_to_lean_agrees_with_the_lean_translation() {
        let mut b = Builder::new();
        let step = beta_abs(&mut b);
        let dag = b.finish();
        let s = &dag.steps[step as usize];
        let t = translate(&dag.w, s.hyps, s.concl, &LeanNames { eq: 1, ..Default::default() }).unwrap();
        assert_eq!(sexp(&t, t.root), pin("betaAbsSexp"));

        // `q ⊢ (c : A → num) = c`
        let mut b = Builder::new();
        let (bo, a) = (b.bool_ty(), b.ty_var("A"));
        let (num, q, c) = (b.name(&["num"]), b.name(&["q"]), b.name(&["c"]));
        let num_ty = b.ty_op0(num);
        let fun = b.arrow(a, num_ty);
        let (q, c) = (b.konst(q, bo), b.konst(c, fun));
        let (hyps, concl) = (b.hlist(&[q]), b.eq(c, c));
        let mut names = LeanNames { eq: 1, ..Default::default() };
        names.ty_vars.insert("A".into(), 10);
        names.ty_ops.insert((vec!["num".into()], 0), 11);
        names.consts.insert((vec!["q".into()], bo), 12);
        assert!(translate(&b.peek(), hyps, concl, &names).is_err(), "c has no constant yet");
        names.consts.insert((vec!["c".into()], fun), 13);
        let t = translate(&b.peek(), hyps, concl, &names).unwrap();
        assert_eq!(sexp(&t, t.root), pin("hypSexp"));
    }

    #[test]
    fn hol_to_lean_theorem_is_cited_by_a_closed_lean_certificate() {
        const THM: u64 = 77;
        let mut b = Builder::new();
        let step = beta_abs(&mut b) as usize;
        let dag = b.finish();
        check_dag(&dag).unwrap();
        let (hyps, concl) = (dag.steps[step].hyps, dag.steps[step].concl);
        let names = LeanNames { eq: 1, ..Default::default() };
        let hol = ZoleanCert::prove_zkhol_zk(&dag, &HolTheory::from_dag(&dag), step, PROFILE, [0x31; 32]).unwrap();

        let entry = admit_hol_theorem(&hol, &dag.w, hyps, concl, &names, THM, PROFILE, TARGET).expect("admits");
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
            assert!(admit_hol_theorem(&hol, &other.peek(), h, c, &names2, THM, PROFILE, TARGET).is_err());
        }
    }
}
