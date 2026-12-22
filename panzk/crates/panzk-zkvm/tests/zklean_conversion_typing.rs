//! A conversion of `zklean_semvm.sembook` is a typed equation `Γ ⊢ a ≡ b : A`: no row relates a term
//! that has no typing row. The environment is a proposition of two constructors:
//!
//! ```lean
//! inductive TwoProp : Prop | a | b
//! ```
//!
//! `TwoProp.rec` eliminates into `Prop` only. Untyped conversion derived `False` from it: with `M`,
//! `x`, `y` the terms `Prop`, `Type`, `False`,
//!
//! 1. `TwoProp.a ≡ TwoProp.b` by proof irrelevance (`R_11` sub 5);
//! 2. `TwoProp.rec M x y a ≡ TwoProp.rec M x y b` by congruence (`R_10` sub 0), though neither side
//!    has a type;
//! 3. the two sides reduce to `x` and `y` by ι (`R_11` sub 10..12) and β (`R_11` sub 0), so
//!    `Type ≡ False`, and `Prop : Type` converts to `Prop : False`.
//!
//! The control runs the same steps where they are typed. In the context
//! `M : TwoProp → Prop, x : M a, y : M b` they prove `x ≡ y : M a`, which holds because `M a` is a
//! proposition, and with it the theorem
//!
//! ```lean
//! fun M x y (P : M a → Prop) (h : P x) => h : ∀ M x y (P : M a → Prop), P x → P y
//! ```
//!
//! The refusals are run one row at a time. A table of sound rows, which the book accepts, gets one
//! more row that types or relates the ill-typed application, for every type index and every premise
//! of the table that row could name.

use std::collections::HashMap;

use dsig_binfield::BinDigest;
use panzk_zkvm::sem_vm::SemOutcome;
use panzk_zkvm::zolean::{
    BusPortDir, EMPTY_CTX_SENTINEL, HolographicEnv, IMPORT_FVAR_BASE, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusWitness,
    ZoleanDeclKind, ZoleanEnvEntry, ZoleanError, ZoleanExprKind, ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind,
    ZoleanWitness, digest48_to_words, zklean_semvm_program,
};
use panzk_zkvm::zolean_export::{HolographicExportEnv, LeanExportFile};

/// `inductive False : Prop` and `inductive TwoProp : Prop | a | b` with their recursors, in
/// `lean4export`'s text format. `TwoProp.rec` has no universe parameter: a proposition with two
/// constructors eliminates into `Prop` only.
const TWO_PROP_EXPORT: &str = "\
1 #NS 0 False
2 #NS 0 TwoProp
3 #NS 2 a
4 #NS 2 b
5 #NS 2 rec
6 #NS 1 rec
7 #NS 0 u
1 #UP 7
0 #ES 0
1 #EC 1
2 #EC 2
3 #EC 3
4 #EC 4
5 #EP #BD 0 2 0
6 #EV 0
7 #EA 6 3
8 #EV 1
9 #EA 8 4
10 #EV 3
11 #EA 10 6
12 #EP #BD 0 2 11
13 #EP #BD 0 9 12
14 #EP #BD 0 7 13
15 #EP #BD 0 5 14
16 #EL #BD 0 9 8
17 #EL #BD 0 7 16
18 #EL #BD 0 5 17
19 #EL #BD 0 9 6
20 #EL #BD 0 7 19
21 #EL #BD 0 5 20
22 #ES 1
23 #EP #BD 0 1 22
24 #EA 8 6
25 #EP #BD 0 1 24
26 #EP #BD 0 23 25
0 #RR 3 0 18
1 #RR 4 0 21
#IND 1 0 0 0 1 1 0 0 0 0 0
#REC 6 26 1 1 0 0 1 0 0 0 7
#IND 2 0 0 0 1 2 2 3 4 0 0 0 0
#CTOR 3 2 2 0 0 0
#CTOR 4 2 2 1 0 0
#REC 5 15 1 2 0 0 1 2 2 0 1 0
";

fn load_env() -> HolographicExportEnv {
    let file = LeanExportFile::parse(TWO_PROP_EXPORT).expect("parse the .export");
    let env = HolographicExportEnv::from_trusted_lean_export(&file).expect("trusted loader");
    let checked = HolographicExportEnv::from_untrusted_export_checked(&file).expect("checking loader");
    assert_eq!(env.env_root(), checked.env_root(), "both loaders commit to the same environment");
    env
}

type E = u32;
type F = usize;

/// A typing fact `e : ty`.
#[derive(Clone, Copy, Debug)]
struct Typed {
    fact: F,
    e: E,
    ty: E,
}

/// A conversion fact `lhs ≡ rhs : ty`.
#[derive(Clone, Copy, Debug)]
struct Conv {
    fact: F,
    lhs: E,
    rhs: E,
    ty: E,
}

/// Which rows the conversion steps write.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Layout {
    /// With their type and the typing premises.
    Typed,
    /// Without: no type (index 0), no typing premise.
    Untyped,
}

const ZERO: u32 = 0;
const ONE: u32 = 1;
const NIL: u32 = 2;

/// Rows of the fact table in the order they are derived: a premise always precedes its user, and
/// a fact's rank is its index plus one.
struct Rows<'a> {
    env: &'a HolographicEnv,
    layout: Layout,
    levels: Vec<ZoleanLevelKind>,
    exprs: Vec<ZoleanExprKind>,
    /// Loose bound variable range of each expression, and one more than its largest free variable.
    range: Vec<u16>,
    fvars: Vec<u32>,
    index: HashMap<String, E>,
    facts: Vec<ZoleanFactStep>,
    /// The declared type of each constant.
    types: HashMap<u64, E>,
    /// The context: the fact of each prefix, and the type of each variable `0, 1, …`.
    ctx: Vec<F>,
    decls: Vec<E>,
    known: HashMap<(F, E), Typed>,
}

impl<'a> Rows<'a> {
    fn new(env: &'a HolographicEnv, layout: Layout) -> Self {
        let mut w = Self {
            env,
            layout,
            levels: vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(ZERO), ZoleanLevelKind::ListNil],
            exprs: Vec::new(),
            range: Vec::new(),
            fvars: Vec::new(),
            index: HashMap::new(),
            facts: Vec::new(),
            types: HashMap::new(),
            ctx: Vec::new(),
            decls: Vec::new(),
            known: HashMap::new(),
        };
        let nil = w.push(2, 0, 0, 0, ZoleanFactRule::CtxNil);
        w.ctx.push(nil);
        w
    }

    // ---- expressions ----

    fn level(&mut self, kind: ZoleanLevelKind) -> u32 {
        self.levels.iter().position(|&l| l == kind).unwrap_or_else(|| {
            self.levels.push(kind);
            self.levels.len() - 1
        }) as u32
    }

    fn expr(&mut self, kind: ZoleanExprKind) -> E {
        let key = format!("{kind:?}");
        if let Some(&e) = self.index.get(&key) {
            return e;
        }
        let r = |e: E| self.range[e as usize];
        let v = |e: E| self.fvars[e as usize];
        let (range, fvars) = match kind {
            ZoleanExprKind::Bvar(i) => (i as u16 + 1, 0),
            ZoleanExprKind::Fvar(x) => (0, x as u32 + 1),
            ZoleanExprKind::App(f, a) => (r(f).max(r(a)), v(f).max(v(a))),
            ZoleanExprKind::Lam(t, b) | ZoleanExprKind::ForallE(t, b) => {
                (r(t).max(r(b).saturating_sub(1)), v(t).max(v(b)))
            }
            ZoleanExprKind::Sort(_) | ZoleanExprKind::Const { .. } => (0, 0),
            other => panic!("expression not used here: {other:?}"),
        };
        let e = self.exprs.len() as E;
        self.exprs.push(kind);
        self.range.push(range);
        self.fvars.push(fvars);
        self.index.insert(key, e);
        e
    }

    fn kind(&self, e: E) -> ZoleanExprKind {
        self.exprs[e as usize]
    }

    fn constant(&mut self, const_id: u64) -> E {
        self.expr(ZoleanExprKind::Const { const_id, ulst: NIL, is_ctor_nf: false, ctor_env_idx: None })
    }

    fn sort(&mut self, u: u32) -> E {
        self.expr(ZoleanExprKind::Sort(u))
    }

    fn app(&mut self, f: E, a: E) -> E {
        self.expr(ZoleanExprKind::App(f, a))
    }

    fn apps(&mut self, f: E, args: &[E]) -> E {
        args.iter().fold(f, |f, &a| self.app(f, a))
    }

    fn pi(&mut self, dom: E, cod: E) -> E {
        self.expr(ZoleanExprKind::ForallE(dom, cod))
    }

    /// The four words of an expression's hash, as the book computes it.
    fn hash(&self, e: E) -> [u64; 4] {
        let w = digest48_to_words(&self.goal_hash(e));
        [w[0], w[1], w[2], w[3]]
    }

    fn goal_hash(&self, e: E) -> BinDigest {
        self.witness_of(0, e).compute_goal_hash().expect("expression hash")
    }

    // ---- rows ----

    /// A row of class 0 or 1 is in the current context.
    fn push(&mut self, cls: u8, a: E, b: E, c: E, rule: ZoleanFactRule) -> F {
        let rank = self.facts.len() as u32 + 1;
        self.facts.push(ZoleanFactStep {
            rank,
            cls,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: if cls <= 1 { self.gamma() as u32 } else { EMPTY_CTX_SENTINEL },
            c_field: c,
            a_expr: a,
            b_expr: b,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule,
        });
        self.facts.len() - 1
    }

    fn gamma(&self) -> F {
        *self.ctx.last().expect("a context")
    }

    fn typing(&mut self, e: E, ty: E, rule: ZoleanFactRule) -> Typed {
        let t = Typed { fact: self.push(1, e, ty, 0, rule), e, ty };
        self.known.entry((self.gamma(), e)).or_insert(t);
        t
    }

    fn conv(&mut self, lhs: E, rhs: E, ty: E, rule: ZoleanFactRule) -> Conv {
        let c = Conv { fact: self.push(0, lhs, rhs, ty, rule), lhs, rhs, ty };
        if self.layout == Layout::Typed && !self.known.contains_key(&(self.gamma(), rhs)) {
            self.right_typing(c);
        }
        c
    }

    fn eq_rule(sub: u8, p1: Option<F>, p2: Option<F>) -> ZoleanFactRule {
        ZoleanFactRule::EqStruct { sub, p1, p2 }
    }

    /// `R_10`; the two level flags mark a row that opens universe levels.
    fn cong_rule(sub: u8, prems: [Option<F>; 3], e1: E, e2: Option<E>, lvls: [Option<u32>; 2]) -> ZoleanFactRule {
        ZoleanFactRule::CongSubstApp {
            sub,
            lift_on_inst_eq: false,
            p1: prems[0],
            p2: prems[1],
            p3: prems[2],
            e1,
            e2,
            e3: None,
            l1: lvls[0],
            l2: lvls[1],
        }
    }

    fn bind_rule<const N: usize>(
        sub: u8,
        prems: [Option<F>; N],
        step_arg_expr: Option<E>,
        es: [Option<E>; 3],
    ) -> ZoleanFactRule {
        let mut all = [None; 7];
        all[..N].copy_from_slice(&prems);
        ZoleanFactRule::BindIota {
            sub,
            prems: all,
            step_arg_expr,
            e1: es[0],
            e2: es[1],
            e3: es[2],
            l_or_e4: None,
            imax_lvl: None,
        }
    }

    /// The substitution facts (class 4): `op = 0` puts `arg` for bound variable `cut`, `op = 1`
    /// lifts by `k` above `cut`, `op = 2` abstracts the free variable `k` as bound variable `cut`.
    /// Returns the fact and the result.
    fn subst(&mut self, op: u8, k: u32, arg: E, cut: u16, src: E) -> (F, E) {
        let keep = if op == 2 { self.fvars[src as usize] <= k } else { self.range[src as usize] <= cut };
        let (sub, prems, dst, lift) = if keep {
            (7, [None; 3], src, false)
        } else {
            match self.kind(src) {
                ZoleanExprKind::Fvar(x) if op == 2 && x == u64::from(k) => {
                    (8, [None; 3], self.expr(ZoleanExprKind::Bvar(u64::from(cut))), false)
                }
                ZoleanExprKind::Bvar(_) | ZoleanExprKind::Fvar(_) if op == 2 => (8, [None; 3], src, false),
                ZoleanExprKind::Bvar(i) if op == 0 && i == u64::from(cut) && cut == 0 => (8, [None; 3], arg, false),
                ZoleanExprKind::Bvar(i) if op == 0 && i == u64::from(cut) => {
                    let (p, lifted) = self.subst(1, u32::from(cut), 0, 0, arg);
                    (8, [Some(p), None, None], lifted, true)
                }
                ZoleanExprKind::Bvar(i) if op == 0 => (8, [None; 3], self.expr(ZoleanExprKind::Bvar(i - 1)), false),
                ZoleanExprKind::Bvar(i) => {
                    (8, [None; 3], self.expr(ZoleanExprKind::Bvar(i + u64::from(k))), false)
                }
                ZoleanExprKind::App(f, a) => {
                    let (p1, f2) = self.subst(op, k, arg, cut, f);
                    let (p2, a2) = self.subst(op, k, arg, cut, a);
                    (9, [Some(p1), Some(p2), None], self.app(f2, a2), false)
                }
                ZoleanExprKind::Lam(t, b) => {
                    let (p1, t2) = self.subst(op, k, arg, cut, t);
                    let (p2, b2) = self.subst(op, k, arg, cut + 1, b);
                    (9, [Some(p1), Some(p2), None], self.expr(ZoleanExprKind::Lam(t2, b2)), false)
                }
                ZoleanExprKind::ForallE(t, b) => {
                    let (p1, t2) = self.subst(op, k, arg, cut, t);
                    let (p2, b2) = self.subst(op, k, arg, cut + 1, b);
                    (9, [Some(p1), Some(p2), None], self.pi(t2, b2), false)
                }
                other => panic!("open expression not used here: {other:?}"),
            }
        };
        let mut rule = Self::cong_rule(sub, prems, src, (sub != 7).then_some(dst), [None; 2]);
        if let ZoleanFactRule::CongSubstApp { lift_on_inst_eq, .. } = &mut rule {
            *lift_on_inst_eq = lift;
        }
        let f = self.push(4, src, dst, arg, rule);
        let row = &mut self.facts[f];
        row.n3_or_cut = cut;
        row.op_tag = op;
        row.f3_lo = k;
        (f, dst)
    }

    /// The codomain of the `Π` type `pi` at `x`, with the instantiation fact when it is open.
    fn codomain(&mut self, pi: E, x: E) -> (Option<F>, E) {
        let ZoleanExprKind::ForallE(_, cod) = self.kind(pi) else { panic!("not a function type") };
        if self.range[cod as usize] == 0 {
            return (None, cod);
        }
        let (f, ty) = self.subst(0, 0, x, 0, cod);
        (Some(f), ty)
    }

    // ---- contexts ----

    /// Extend the context by a variable of type `ty` and return it.
    fn open(&mut self, ty: E) -> E {
        let (parent, x) = (self.gamma(), self.decls.len() as u32);
        let f = self.push(2, ty, 0, 0, ZoleanFactRule::CtxDecl { parent_fact: parent });
        let row = &mut self.facts[f];
        (row.n3_or_cut, row.g_ctx, row.f3_lo, row.f3_hi) = (1, parent as u32, x, x + 1);
        self.ctx.push(f);
        self.decls.push(ty);
        self.expr(ZoleanExprKind::Fvar(u64::from(x)))
    }

    /// Abstract the newest variable: `fun x => t : Π x, ty` from `t : ty` (`R_11` sub 7).
    fn close_lam(&mut self, body: Typed) -> Typed {
        let (g, dom) = (self.ctx.pop().expect("open"), self.decls.pop().expect("open"));
        let x = self.decls.len() as u32;
        let dom_sort = self.infer(dom);
        let (abs_b, b) = self.subst(2, x, 0, 0, body.e);
        let (abs_t, t) = self.subst(2, x, 0, 0, body.ty);
        let (lam, pi) = (self.expr(ZoleanExprKind::Lam(dom, b)), self.pi(dom, t));
        let prems = [Some(dom_sort.fact), Some(g), Some(body.fact), Some(abs_b), Some(abs_t)];
        self.typing(lam, pi, Self::bind_rule(7, prems, None, [Some(lam), Some(dom_sort.ty), Some(pi)]))
    }

    fn close_pi(&mut self, body: Typed) -> Typed {
        let (g, dom) = (self.ctx.pop().expect("open"), self.decls.pop().expect("open"));
        let x = self.decls.len() as u32;
        let dom_sort = self.infer(dom);
        let (abs_b, b) = self.subst(2, x, 0, 0, body.e);
        let pi = self.pi(dom, b);
        let (ZoleanExprKind::Sort(u), ZoleanExprKind::Sort(v)) = (self.kind(dom_sort.ty), self.kind(body.ty)) else {
            panic!("not types")
        };
        let imax = self.level(ZoleanLevelKind::Imax(u, v));
        let sort = self.sort(imax);
        let prems = [Some(dom_sort.fact), Some(g), Some(body.fact), Some(abs_b)];
        self.typing(pi, sort, Self::bind_rule(8, prems, None, [Some(pi), Some(dom_sort.ty), Some(sort)]))
    }

    /// `x : A` for a variable of the context (`R_8` sub 6, 7, then `R_10` sub 4).
    fn variable(&mut self, e: E, x: usize) -> Typed {
        let ty = self.decls[x];
        let mut mem = None;
        for g in x + 1..self.ctx.len() {
            let ctx_fact = self.ctx[g];
            let rule = match mem {
                None => ZoleanFactRule::MemHere { ctx_fact },
                Some(prev_mem) => ZoleanFactRule::MemThere { ctx_fact, prev_mem },
            };
            let f = self.push(3, ty, 0, 0, rule);
            let row = &mut self.facts[f];
            (row.g_ctx, row.f3_lo, row.f3_hi) = (ctx_fact as u32, x as u32, 1);
            mem = Some(f);
        }
        self.typing(e, ty, Self::cong_rule(4, [mem, None, None], e, None, [None; 2]))
    }

    // ---- typings ----

    /// The type of a term all of whose applications match their domains without conversion.
    fn infer(&mut self, e: E) -> Typed {
        if let Some(&t) = self.known.get(&(self.gamma(), e)) {
            return t;
        }
        let g = self.gamma();
        match self.kind(e) {
            ZoleanExprKind::Sort(u) => {
                let su = self.level(ZoleanLevelKind::Succ(u));
                let ty = self.sort(su);
                self.typing(e, ty, Self::cong_rule(3, [Some(g), None, None], e, Some(ty), [Some(u), Some(su)]))
            }
            ZoleanExprKind::Const { const_id, .. } => self.constant_typing(e, const_id),
            ZoleanExprKind::Fvar(x) => self.variable(e, x as usize),
            ZoleanExprKind::App(f, a) => {
                let (f, a) = (self.infer(f), self.infer(a));
                assert!(
                    matches!(self.kind(f.ty), ZoleanExprKind::ForallE(d, _) if d == a.ty),
                    "the argument is in the function's domain"
                );
                let (inst, ty) = self.codomain(f.ty, a.e);
                self.typing(e, ty, Self::cong_rule(6, [Some(f.fact), Some(a.fact), inst], e, None, [None; 2]))
            }
            ZoleanExprKind::Lam(dom, body) | ZoleanExprKind::ForallE(dom, body) => {
                self.infer(dom);
                let x = self.open(dom);
                let (_, body) = self.subst(0, 0, x, 0, body);
                let body = self.infer(body);
                if matches!(self.kind(e), ZoleanExprKind::Lam(..)) { self.close_lam(body) } else { self.close_pi(body) }
            }
            other => panic!("no typing rule used here for {other:?}"),
        }
    }

    /// `c : ty` for a constant of the environment: `CiteTyping` (`R_8` sub 0), then its use
    /// (`R_9` sub 6).
    fn constant_typing(&mut self, c: E, id: u64) -> Typed {
        let ty = self.types[&id];
        let (env_idx, decl_kind, raw_hash) = self
            .env
            .entries
            .iter()
            .enumerate()
            .find_map(|(i, e)| match *e {
                ZoleanEnvEntry::DeclTyping { const_id, num_us: 0, decl_kind, raw_hash } if const_id == id => {
                    Some((i, decl_kind, raw_hash))
                }
                _ => None,
            })
            .expect("typing leaf");
        assert_eq!(raw_hash, self.hash(ty), "the leaf commits to the type written here");
        let cite =
            self.push(8, c, ty, 0, ZoleanFactRule::CiteEnv { sub: 0, decl_kind, env_idx, raw_hash, poly_prem: None });
        self.typing(c, ty, Self::eq_rule(6, Some(cite), Some(self.gamma())))
    }

    /// `b : A` from `a ≡ b : A` (`R_9` sub 8).
    fn right_typing(&mut self, c: Conv) -> Typed {
        self.typing(c.rhs, c.ty, Self::eq_rule(8, Some(c.fact), None))
    }

    /// `e : B` from `e : A` and `A ≡ B` at a sort (`R_9` sub 3).
    fn ty_conv(&mut self, t: Typed, c: Conv) -> Typed {
        assert_eq!(t.ty, c.lhs, "the conversion starts at the type");
        self.typing(t.e, c.rhs, Self::eq_rule(3, Some(t.fact), Some(c.fact)))
    }

    // ---- conversions ----

    /// The typing premise and the type of a step that computes on `e`.
    fn subject(&mut self, e: E) -> (Option<F>, E) {
        match self.layout {
            Layout::Typed => {
                let t = self.infer(e);
                (Some(t.fact), t.ty)
            }
            Layout::Untyped => (None, 0),
        }
    }

    fn refl(&mut self, e: E) -> Conv {
        let (p, ty) = self.subject(e);
        self.conv(e, e, ty, Self::eq_rule(0, p, None))
    }

    fn symm(&mut self, c: Conv) -> Conv {
        self.conv(c.rhs, c.lhs, c.ty, Self::eq_rule(1, Some(c.fact), None))
    }

    fn trans(&mut self, c: Conv, d: Conv) -> Conv {
        assert_eq!((c.rhs, c.ty), (d.lhs, d.ty), "transitivity meets in the middle, at one type");
        self.conv(c.lhs, d.rhs, c.ty, Self::eq_rule(2, Some(c.fact), Some(d.fact)))
    }

    /// `a ≡ b : B` from `a ≡ b : A` and `A ≡ B` at a sort (`R_9` sub 7).
    fn conv_type(&mut self, c: Conv, tys: Conv) -> Conv {
        assert_eq!(c.ty, tys.lhs, "the conversion starts at the type");
        self.conv(c.lhs, c.rhs, tys.rhs, Self::eq_rule(7, Some(c.fact), Some(tys.fact)))
    }

    fn cong_app(&mut self, f: Conv, a: Conv) -> Conv {
        let (lhs, rhs) = (self.app(f.lhs, a.lhs), self.app(f.rhs, a.rhs));
        let (inst, ty) = match self.layout {
            Layout::Typed => self.codomain(f.ty, a.lhs),
            Layout::Untyped => (None, 0),
        };
        self.conv(lhs, rhs, ty, Self::cong_rule(0, [Some(f.fact), Some(a.fact), inst], lhs, Some(rhs), [None; 2]))
    }

    /// `p ≡ q : P` from `P : Prop`, `p : P` and `q : P` (`R_11` sub 5).
    fn proof_irrel(&mut self, prop: Typed, p: Typed, q: Typed) -> Conv {
        let prems = [Some(prop.fact), Some(p.fact), Some(q.fact)];
        let ty = if self.layout == Layout::Typed { prop.e } else { 0 };
        self.conv(p.e, q.e, ty, Self::bind_rule(5, prems, None, [None, Some(prop.ty), None]))
    }

    /// `(fun _ => body) a ≡ body[a]` (`R_11` sub 0).
    fn beta(&mut self, redex: E) -> Conv {
        let ZoleanExprKind::App(f, a) = self.kind(redex) else { panic!("not an application") };
        let ZoleanExprKind::Lam(_, body) = self.kind(f) else { panic!("not a redex") };
        let (p, rhs) = self.subst(0, 0, a, 0, body);
        let (prems, ty) = match self.layout {
            Layout::Typed => {
                let (f, a) = (self.infer(f), self.infer(a));
                let (inst, ty) = self.codomain(f.ty, a.e);
                ([Some(p), Some(f.fact), Some(a.fact), inst], ty)
            }
            Layout::Untyped => ([Some(p), None, None, None], 0),
        };
        self.conv(redex, rhs, ty, Self::bind_rule(0, prems, None, [Some(redex), Some(f), None]))
    }

    /// `f a₁ … aₙ ≡ …` by one β step per argument, `f` a nest of `n` lambdas.
    fn beta_spine(&mut self, f: E, args: &[E]) -> Conv {
        let mut cur: Option<Conv> = None;
        let mut head = f;
        for &a in args {
            let redex = self.app(head, a);
            let step = self.beta(redex);
            cur = Some(match cur {
                None => step,
                Some(c) => {
                    let r = self.refl(a);
                    let c = self.cong_app(c, r);
                    self.trans(c, step)
                }
            });
            head = step.rhs;
        }
        cur.expect("at least one argument")
    }

    /// `rec pre ctor ≡ rhs pre` for a constructor without arguments, and a recursor without
    /// parameters or indices: the schema citation (`R_8` sub 2) and the walk (`R_11` sub 10..12).
    fn iota(&mut self, rec: E, pre: &[E], ctor: E, rhs: E) -> Conv {
        let (walk, sigma, lhs, rr) = self.iota_walk(rec, pre, ctor, rhs);
        let (p, ty) = self.subject(lhs);
        let rule = Self::bind_rule(12, [Some(walk), Some(sigma), p], None, [Some(lhs), None, None]);
        self.conv(lhs, rr, ty, rule)
    }

    /// The completed walk, its schema, and the two sides of the ι step.
    fn iota_walk(&mut self, rec: E, pre: &[E], ctor: E, rhs: E) -> (F, F, E, E) {
        let id = |w: &Self, e: E| match w.kind(e) {
            ZoleanExprKind::Const { const_id, .. } => const_id,
            _ => panic!("not a constant"),
        };
        let (r, k) = (id(self, rec), id(self, ctor));
        let (env_idx, raw_hash) = self
            .env
            .entries
            .iter()
            .enumerate()
            .find_map(|(i, e)| match *e {
                ZoleanEnvEntry::RecRuleSchema {
                    rec_id,
                    ctor_id,
                    num_us: 0,
                    n_before_major,
                    n_ctor_args: 0,
                    n_keep_pre,
                    n_drop_params: 0,
                    raw_rhs_hash,
                } if rec_id == r && ctor_id == k => {
                    assert_eq!((n_before_major as usize, n_keep_pre as usize), (pre.len(), pre.len()));
                    Some((i, raw_rhs_hash))
                }
                _ => None,
            })
            .expect("recursor rule leaf");
        assert_eq!(raw_hash, self.hash(rhs), "the leaf commits to the rule written here");
        let n = pre.len() as u32;
        let cite =
            ZoleanFactRule::CiteEnv { sub: 2, decl_kind: ZoleanDeclKind::Rec, env_idx, raw_hash, poly_prem: None };
        let sigma = self.push(6, rec, rhs, ctor, cite);
        let row = &mut self.facts[sigma];
        (row.n3_or_cut, row.f3_lo, row.f3_hi) = (n as u16, n, n);

        let (mut l, mut rr) = (rec, rhs);
        let mut walk = self.push(5, l, rr, ctor, Self::bind_rule(10, [Some(sigma)], None, [None; 3]));
        self.facts[walk].g_ctx = sigma as u32;
        for (j, &a) in pre.iter().enumerate() {
            l = self.app(l, a);
            rr = self.app(rr, a);
            let rule = Self::bind_rule(11, [Some(sigma), Some(walk)], Some(a), [Some(l), None, Some(rr)]);
            walk = self.push(5, l, rr, ctor, rule);
            self.facts[walk].g_ctx = sigma as u32;
            self.facts[walk].f3_lo = j as u32 + 1;
        }
        (walk, sigma, self.app(l, ctor), rr)
    }

    // ---- witnesses ----

    /// `e : ty` with the empty context closed (`R_9` sub 4), the form the root takes.
    fn root(&mut self, t: Typed) -> F {
        assert_eq!(self.ctx.len(), 1, "every variable is abstracted");
        let f = self.push(1, t.e, t.ty, 0, Self::eq_rule(4, Some(t.fact), Some(self.ctx[0])));
        self.facts[f].g_ctx = EMPTY_CTX_SENTINEL;
        f
    }

    fn witness_of(&self, goal_fact_idx: F, goal_expr_idx: E) -> ZoleanWitness {
        ZoleanWitness {
            levels: self.levels.clone(),
            exprs: self.exprs.clone(),
            facts: self.facts.clone(),
            goal_fact_idx,
            goal_expr_idx,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        }
    }

    /// The witness with every row in the certified fact table, used or not.
    fn whole_table(&self, goal_fact_idx: F, goal_expr_idx: E) -> ZoleanWitness {
        let mut wit = self.witness_of(goal_fact_idx, goal_expr_idx);
        wit.facts.iter_mut().for_each(|f| f.force_cut = true);
        wit
    }
}

/// The terms every derivation here is about.
struct Terms {
    prop: E,
    false_: E,
    two: E,
    a: E,
    b: E,
    rec: E,
    motive_ty: E,
    /// `fun (m : TwoProp → Prop) (ma : m a) (mb : m b) => ma`, and `… => mb`.
    rule_a: E,
    rule_b: E,
}

fn terms(w: &mut Rows<'_>, env: &HolographicExportEnv) -> Terms {
    let id = |name: &str| env.const_id(name).unwrap_or_else(|| panic!("{name} is not in the environment"));
    let prop = w.sort(ZERO);
    let [false_, two, a, b, rec] =
        ["False", "TwoProp", "TwoProp.a", "TwoProp.b", "TwoProp.rec"].map(|name| w.constant(id(name)));
    let motive_ty = w.pi(two, prop);
    let [v0, v1, v3] = [0, 1, 3].map(|i| w.expr(ZoleanExprKind::Bvar(i)));
    let (m_a, m_b, m_t) = (w.app(v0, a), w.app(v1, b), w.app(v3, v0));
    let mut rule = |body: E| {
        let l3 = w.expr(ZoleanExprKind::Lam(m_b, body));
        let l2 = w.expr(ZoleanExprKind::Lam(m_a, l3));
        w.expr(ZoleanExprKind::Lam(motive_ty, l2))
    };
    let (rule_a, rule_b) = (rule(v1), rule(v0));
    let rec_ty = [two, m_b, m_a, motive_ty].iter().fold(m_t, |cod, &dom| w.pi(dom, cod));
    for (name, ty) in
        [("False", prop), ("TwoProp", prop), ("TwoProp.a", two), ("TwoProp.b", two), ("TwoProp.rec", rec_ty)]
    {
        w.types.insert(id(name), ty);
    }
    Terms { prop, false_, two, a, b, rec, motive_ty, rule_a, rule_b }
}

/// `TwoProp.a ≡ TwoProp.b : TwoProp`.
fn irrelevance(w: &mut Rows<'_>, t: &Terms) -> Conv {
    let (two, a, b) = (w.infer(t.two), w.infer(t.a), w.infer(t.b));
    w.proof_irrel(two, a, b)
}

/// `rec M x y a ≡ x` and `rec M x y b ≡ y`.
fn branches(w: &mut Rows<'_>, t: &Terms, pre: [E; 3]) -> [Conv; 2] {
    [(t.a, t.rule_a, pre[1]), (t.b, t.rule_b, pre[2])].map(|(ctor, rule, result)| {
        let iota = w.iota(t.rec, &pre, ctor, rule);
        let beta = w.beta_spine(rule, &pre);
        let c = w.trans(iota, beta);
        assert_eq!(c.rhs, result, "the reduct is the chosen branch");
        c
    })
}

/// The theorem of the module header: the table, the fact that types `h` at `P y`, and the root.
fn typed_derivation<'a>(env: &'a HolographicExportEnv) -> (Rows<'a>, Terms, Typed, F, E) {
    let mut w = Rows::new(&env.holo, Layout::Typed);
    let t = terms(&mut w, env);
    let m = w.open(t.motive_ty);
    let (ma, mb) = (w.app(m, t.a), w.app(m, t.b));
    let x = w.open(ma);
    let y = w.open(mb);
    let pred_ty = w.pi(ma, t.prop);
    let p = w.open(pred_ty);
    let px = w.app(p, x);
    let h = w.open(px);

    // `x ≡ rec M x y a ≡ rec M x y b ≡ y`, at `M a`.
    let irr = irrelevance(&mut w, &t);
    let [to_x, to_y] = branches(&mut w, &t, [m, x, y]);
    let head = w.apps(t.rec, &[m, x, y]);
    let head = w.refl(head);
    let cong = w.cong_app(head, irr);
    let m_refl = w.refl(m);
    let types = w.cong_app(m_refl, irr);
    let types = w.symm(types);
    // `M b ≡ M a` was derived at the type of `M a`, as `rec M x y b ≡ y` was at `M b`.
    let to_y = w.conv_type(to_y, types);
    let left = w.symm(to_x);
    let tail = w.trans(cong, to_y);
    let x_y = w.trans(left, tail);

    let p_refl = w.refl(p);
    let goal_conv = w.cong_app(p_refl, x_y);
    let h_px = w.infer(h);
    let h_py = w.ty_conv(h_px, goal_conv);
    let mut closed = h_py;
    for _ in 0..5 {
        closed = w.close_lam(closed);
    }
    let root = w.root(closed);
    (w, t, h_py, root, closed.ty)
}

/// The derivation of `False` in the layout without types.
fn untyped_derivation(env: &HolographicExportEnv) -> (ZoleanWitness, F, E) {
    let mut w = Rows::new(&env.holo, Layout::Untyped);
    let t = terms(&mut w, env);
    let ty = w.sort(ONE);
    let irr = irrelevance(&mut w, &t);
    let pre = [t.prop, ty, t.false_];
    let [to_x, to_y] = branches(&mut w, &t, pre);
    let head = w.apps(t.rec, &pre);
    let head = w.refl(head);
    let cong = w.cong_app(head, irr);
    let left = w.symm(to_x);
    let tail = w.trans(cong, to_y);
    let conv = w.trans(left, tail);
    let typed = w.infer(t.prop);
    let end = w.ty_conv(typed, conv);
    let root = w.root(end);
    (w.witness_of(root, t.false_), conv.fact, t.false_)
}

fn outcome(env: &HolographicExportEnv, wit: &ZoleanWitness) -> SemOutcome {
    let (exec, _) = wit
        .execute_on(zklean_semvm_program(), &env.holo)
        .unwrap_or_else(|e| panic!("the witness could not be run at all: {e:?}"));
    exec.statement.outcome
}

/// Every one of `n` witnesses is refused. `case(i)` names and builds the `i`th.
fn all_refused(env: &HolographicExportEnv, n: usize, case: impl Fn(usize) -> (String, ZoleanWitness) + Sync) {
    let next = std::sync::atomic::AtomicUsize::new(0);
    let work = || loop {
        let i = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        if i >= n {
            break;
        }
        let (name, wit) = case(i);
        assert_eq!(outcome(env, &wit), SemOutcome::Trap, "{name}");
    };
    std::thread::scope(|s| {
        for _ in 0..std::thread::available_parallelism().map_or(4, |p| p.get().min(8)) {
            s.spawn(work);
        }
    });
}

/// Run the witness on the embedded book, print what happened, and return the outcome.
fn run(label: &str, env: &HolographicExportEnv, wit: &ZoleanWitness) -> SemOutcome {
    let o = outcome(env, wit);
    println!(
        "{label}: outcome {o:?}; {} levels, {} expressions, {} facts",
        wit.levels.len(),
        wit.exprs.len(),
        wit.facts.len()
    );
    o
}

#[test]
fn typed_rows_are_accepted() {
    let env = load_env();
    let (w, _, _, root, goal) = typed_derivation(&env);
    // Every rule of the derivation is in the table once more than the goal needs it.
    for sub in [0, 1, 2, 3, 6, 7, 8] {
        assert!(
            w.facts.iter().any(|f| matches!(f.rule, ZoleanFactRule::EqStruct { sub: s, .. } if s == sub)),
            "R_9 sub {sub} is exercised"
        );
    }
    assert_eq!(run("goal ∀ M x y P, P x → P y, every row certified", &env, &w.whole_table(root, goal)), SemOutcome::Ok);
    let (_, hash) = w.witness_of(root, goal).execute(&env.holo).expect("accepted");
    assert_eq!(hash, w.goal_hash(goal));
}

/// The book compares the ends of the conversion with the typing row that uses it.
#[test]
fn conversion_to_another_type_than_its_end_is_refused() {
    let env = load_env();
    let (w, t, h_py, root, goal) = typed_derivation(&env);
    for other in [t.false_, t.two, t.prop] {
        let mut wit = w.whole_table(root, goal);
        wit.facts[h_py.fact].b_expr = other;
        assert_eq!(outcome(&env, &wit), SemOutcome::Trap);
    }
}

/// The type of a conversion is part of its statement: for one row of each rule, no other index is
/// accepted in its place.
#[test]
fn conversion_rows_at_another_type_are_refused() {
    let env = load_env();
    let (w, _, _, root, goal) = typed_derivation(&env);
    let table = w.whole_table(root, goal);
    let mut by_rule: HashMap<(u8, u8), F> = HashMap::new();
    for (i, f) in table.facts.iter().enumerate().filter(|(_, f)| f.cls == 0) {
        let rule = match f.rule {
            ZoleanFactRule::EqStruct { sub, .. } => (9, sub),
            ZoleanFactRule::CongSubstApp { sub, .. } => (10, sub),
            ZoleanFactRule::BindIota { sub, .. } => (11, sub),
            _ => unreachable!("a conversion rule"),
        };
        by_rule.entry(rule).or_insert(i);
    }
    assert_eq!(by_rule.len(), 8, "Refl, Symm, Trans, ConvType; CongApp; Beta, ProofIrrel, Iota");
    let cases: Vec<(F, E)> = by_rule
        .values()
        .flat_map(|&f| (0..table.exprs.len() as E).map(move |ty| (f, ty)))
        .filter(|&(f, ty)| ty != table.facts[f].c_field)
        .collect();
    all_refused(&env, cases.len(), |i| {
        let (f, ty) = cases[i];
        let mut wit = table.clone();
        wit.facts[f].c_field = ty;
        (format!("fact {f} {:?} at E[{ty}]", table.facts[f].rule), wit)
    });
}

#[test]
fn untyped_derivation_of_false_is_refused() {
    let env = load_env();
    let (wit, conv, false_) = untyped_derivation(&env);
    assert_eq!(wit.goal_expr_idx, false_);
    assert_eq!(run("goal False, rows without types", &env, &wit), SemOutcome::Trap);
    assert!(matches!(wit.execute(&env.holo), Err(ZoleanError::ExecutionTrapped(_))));
    // The same rows with each index in the place of the type.
    for ty in 0..wit.exprs.len() as E {
        let mut wit = wit.clone();
        wit.facts.iter_mut().filter(|f| f.cls == 0).for_each(|f| f.c_field = ty);
        assert_eq!(outcome(&env, &wit), SemOutcome::Trap, "conversion fact {conv} at E[{ty}]");
    }
}

/// Each row the derivation of `False` needs, over `rec Prop Type False`, which has no type: refused
/// at every type index, with every fact of the table for the premise that would type it.
#[test]
fn rows_over_the_ill_typed_recursor_application_are_refused() {
    let env = load_env();
    let mut w = Rows::new(&env.holo, Layout::Typed);
    let t = terms(&mut w, &env);
    let ty = w.sort(ONE);
    let pre = [t.prop, ty, t.false_];

    // The sound table: typings of every constant and rule involved, the conversions between them
    // that hold, the two walks, and the substitutions the β rows need.
    let prop_ty = w.infer(t.prop);
    let irr = irrelevance(&mut w, &t);
    for e in [ty, t.false_, t.rec, t.rule_a, t.rule_b, t.motive_ty] {
        w.infer(e);
    }
    for e in [t.prop, ty, t.false_, t.a, t.rec, t.rule_a] {
        w.refl(e);
    }
    let rec_prop = w.app(t.rec, t.prop);
    let head = w.apps(t.rec, &pre);
    let (lhs, rhs) = (w.app(head, t.a), w.app(head, t.b));
    let (walk, sigma, iota_lhs, iota_rhs) = w.iota_walk(t.rec, &pre, t.a, t.rule_a);
    assert_eq!(iota_lhs, lhs);
    let redex = w.app(t.rule_a, t.prop);
    let ZoleanExprKind::Lam(_, body) = w.kind(t.rule_a) else { unreachable!() };
    let (body_inst, reduct) = w.subst(0, 0, t.prop, 0, body);
    let mut insts = vec![None];
    for f in [t.rec, t.rule_a] {
        let pi = w.infer(f).ty;
        let ZoleanExprKind::ForallE(_, cod) = w.kind(pi) else { unreachable!() };
        insts.push(Some(w.subst(0, 0, t.prop, 0, cod).0));
    }
    let root = w.root(prop_ty);
    let table = w.whole_table(root, ty);
    assert_eq!(run("the sound table alone", &env, &table), SemOutcome::Ok);

    let all: Vec<F> = (0..w.facts.len()).collect();
    let of_class = |cls: u8| all.iter().copied().filter(|&f| w.facts[f].cls == cls).collect::<Vec<F>>();
    let (typings, convs) = (of_class(1), of_class(0));
    let rec_ty = w.known[&(w.ctx[0], t.rec)].fact;
    let rule_ty = w.known[&(w.ctx[0], t.rule_a)].fact;

    // (row, class, left side, right side, rule); a typing row is tried at every right side, a
    // conversion row at every type. A premise of the wrong class is tried at one index.
    type Attempt = (&'static str, u8, E, E, ZoleanFactRule);
    let mut attempts: Vec<Attempt> = Vec::new();
    for &p in &all {
        attempts.push(("Refl of the head", 0, head, head, Rows::eq_rule(0, Some(p), None)));
        attempts.push(("Iota", 0, lhs, iota_rhs, Rows::bind_rule(12, [Some(walk), Some(sigma), Some(p)], None, [Some(lhs), None, None])));
        attempts.push(("typing of the head by TyOfConv", 1, head, 0, Rows::eq_rule(8, Some(p), None)));
        attempts.push(("typing of the application by TyOfConv", 1, lhs, 0, Rows::eq_rule(8, Some(p), None)));
        attempts.push(("Prop : False", 1, t.prop, t.false_, Rows::eq_rule(3, Some(prop_ty.fact), Some(p))));
    }
    for &p in &typings {
        for &inst in &insts {
            attempts.push(("typing of rec Prop", 1, rec_prop, 0, Rows::cong_rule(6, [Some(rec_ty), Some(p), inst], rec_prop, None, [None; 2])));
            attempts.push(("Beta, any argument typing", 0, redex, reduct, Rows::bind_rule(0, [Some(body_inst), Some(rule_ty), Some(p), inst], None, [Some(redex), Some(t.rule_a), None])));
            attempts.push(("Beta, any function typing", 0, redex, reduct, Rows::bind_rule(0, [Some(body_inst), Some(p), Some(prop_ty.fact), inst], None, [Some(redex), Some(t.rule_a), None])));
        }
    }
    for &p in &convs {
        for &inst in &insts {
            attempts.push(("CongApp, any function equation", 0, lhs, rhs, Rows::cong_rule(0, [Some(p), Some(irr.fact), inst], lhs, Some(rhs), [None; 2])));
        }
    }
    let mut cases: Vec<(usize, E)> = Vec::new();
    for (i, (name, _, _, _, rule)) in attempts.iter().enumerate() {
        let typing = match rule {
            ZoleanFactRule::EqStruct { sub: 0, p1, .. } => p1.map(|p| (p, 1)),
            ZoleanFactRule::EqStruct { sub: 8, p1, .. } => p1.map(|p| (p, 0)),
            ZoleanFactRule::BindIota { sub: 12, prems, .. } => prems[2].map(|p| (p, 1)),
            _ => None,
        };
        // `Prop : False` is one statement.
        let one = *name == "Prop : False" || typing.is_some_and(|(p, cls)| w.facts[p].cls != cls);
        cases.extend((0..if one { 1 } else { w.exprs.len() as E }).map(|ty| (i, ty)));
    }
    let runs = cases.len();
    all_refused(&env, runs, |i| {
        let (attempt, ty) = cases[i];
        let (name, cls, a, b, ref rule) = attempts[attempt];
        let (b, c) = match cls {
            0 => (b, ty),
            _ if name == "Prop : False" => (b, 0),
            _ => (ty, 0),
        };
        let mut wit = table.clone();
        wit.facts.push(ZoleanFactStep {
            rank: wit.facts.len() as u32 + 1,
            a_expr: a,
            b_expr: b,
            c_field: c,
            cls,
            force_cut: true,
            rule: rule.clone(),
            ..wit.facts[prop_ty.fact].clone()
        });
        (format!("{name}: {rule:?} at E[{ty}]"), wit)
    });
    println!("{runs} rows refused over a table of {} facts", table.facts.len());
}

/// An imported hypothesis is a fact `t : P` for a proposition `P` some other certificate proved.
/// `R_8` sub 3 checks `P` against the port, and `t` is the port's own variable: a term the prover
/// chose would let one import `TwoProp` type the propositions `TwoProp` and `False` themselves at
/// `TwoProp`, which proof irrelevance then makes convertible.
///
/// `verify_closed` refuses any certificate with an import; this is about the receivers that
/// discharge imports.
#[test]
fn import_types_only_its_own_variable() {
    let env = load_env();
    let base = Rows::new(&env.holo, Layout::Typed);
    let import = |w: &mut Rows<'_>, term: E, ty: E| {
        let rule = ZoleanFactRule::BusImportHyp { port_idx: 0, schema: ZOLEAN_PROP_BUS_SCHEMA };
        let fact = w.push(1, term, ty, 0, rule);
        w.facts[fact].g_ctx = EMPTY_CTX_SENTINEL;
        Typed { fact, e: term, ty }
    };
    let with_port = |w: &Rows<'_>, t: &Terms, goal: Typed| {
        let mut wit = w.witness_of(goal.fact, goal.ty);
        wit.bus_ports.push(ZoleanBusWitness {
            direction: BusPortDir::ImportHyp,
            schema: ZOLEAN_PROP_BUS_SCHEMA,
            payload_words: w.hash(t.two),
            salt: [1, 2, 3, 4],
        });
        wit
    };

    // The port's variable, and nothing else, has the imported type.
    let own = u64::from(IMPORT_FVAR_BASE);
    for (label, chosen, expected) in [
        ("the port's variable", Some(own), SemOutcome::Ok),
        ("another port's variable", Some(own + 1), SemOutcome::Trap),
        ("a local variable", Some(0), SemOutcome::Trap),
        ("TwoProp", None, SemOutcome::Trap),
    ] {
        let mut w = Rows::new(&env.holo, Layout::Typed);
        let t = terms(&mut w, &env);
        let term = chosen.map_or(t.two, |x| w.expr(ZoleanExprKind::Fvar(x)));
        let goal = import(&mut w, term, t.two);
        assert_eq!(run(label, &env, &with_port(&w, &t, goal)), expected);
    }

    // The derivation of `False` from the import, every row in the empty context.
    let mut w = base;
    let t = terms(&mut w, &env);
    let two_two = import(&mut w, t.two, t.two);
    let false_two = import(&mut w, t.false_, t.two);
    let closed = |w: &mut Rows<'_>, t: Typed| Typed { fact: w.root(t), ..t };
    let (two_prop, a_two) = (w.infer(t.two), w.infer(t.a));
    let (two_prop, a_two) = (closed(&mut w, two_prop), closed(&mut w, a_two));
    let rule = Rows::bind_rule(5, [Some(two_prop.fact), Some(two_two.fact), Some(false_two.fact)], None, [None; 3]);
    let conv = w.push(0, t.two, t.false_, t.two, rule);
    w.facts[conv].g_ctx = EMPTY_CTX_SENTINEL;
    let goal = w.push(1, t.a, t.false_, 0, Rows::eq_rule(3, Some(a_two.fact), Some(conv)));
    w.facts[goal].g_ctx = EMPTY_CTX_SENTINEL;
    let goal = Typed { fact: goal, e: t.a, ty: t.false_ };
    assert_eq!(run("goal False from the import TwoProp", &env, &with_port(&w, &t, goal)), SemOutcome::Trap);
}
