//! Which conversions `zklean_semvm.sembook` accepts when a term between the two ends of a
//! conversion is not typed.
//!
//! The Lean kernel compares terms it has already typed. The book's conversion facts (class 0)
//! carry no typing fact about their sides, so a derivation may pass through a term that has no
//! type. The witness here does that with a proposition of two constructors:
//!
//! ```lean
//! inductive TwoProp : Prop | a | b
//! ```
//!
//! 1. `TwoProp.a ≡ TwoProp.b` by proof irrelevance (`R_11` sub 5), with its three typing premises;
//! 2. `TwoProp.rec M x y a ≡ TwoProp.rec M x y b` by congruence (`R_10` sub 0). `TwoProp.rec`
//!    eliminates into `Prop` only, and `M`, `x`, `y` are `Prop`, `Type`, `False`: neither side is
//!    typed;
//! 3. the left side reduces to `x` and the right side to `y` by ι (`R_11` sub 10..12) and β
//!    (`R_11` sub 0), so `x ≡ y` by symmetry and transitivity (`R_9` sub 1, 2);
//! 4. `Prop : Type` (`R_10` sub 3) converts to `Prop : False` (`R_9` sub 3), the root's goal.
//!
//! The same derivation in the declarative judgment is a Lean theorem over a fixture environment:
//! `PanZk.ZkLean.HasType ⟨Teeth.E, []⟩ [] (.sort .zero) (.const 20 [])`.
//!
//! The control runs the same rows with one premise changed: the congruence takes reflexivity of
//! `TwoProp.a` where the derivation above takes `TwoProp.a ≡ TwoProp.b`, and the goal is `Type`.
//! The proof-irrelevance row and the whole reduction of the other side stay in the certified fact
//! table, so the control also shows that each of those rows is well formed.
//!
//! The two tests that state what the book must refuse are `#[ignore]`d with the reason: they do
//! not hold yet. Run them with the others:
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test zklean_conversion_typing -- --include-ignored --nocapture
//! ```

use std::collections::HashMap;
use std::time::Instant;

use dsig_binfield::{BinDigest, BinTarget, BinZkProfile};
use panzk_zkvm::sem_vm::SemOutcome;
use panzk_zkvm::zolean::{
    BusPortDir, EMPTY_CTX_SENTINEL, HolographicEnv, ZOLEAN_PROP_BUS_SCHEMA, ZoleanBusWitness, ZoleanCert, ZoleanDeclKind, ZoleanEnvEntry, ZoleanError, ZoleanExprKind,
    ZoleanFactRule, ZoleanFactStep, ZoleanLevelKind, ZoleanWitness, digest48_to_words, zklean_semvm_program,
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

/// A conversion fact and its two sides.
#[derive(Clone, Copy)]
struct Conv {
    fact: F,
    lhs: E,
    rhs: E,
}

/// Rows of the fact table in the order they are derived: a premise always precedes its user, and
/// a fact's rank is its index plus one. Every judgment is in the empty context.
struct Rows<'a> {
    env: &'a HolographicEnv,
    exprs: Vec<ZoleanExprKind>,
    /// Loose bound variable range of each expression.
    range: Vec<u16>,
    index: HashMap<String, E>,
    facts: Vec<ZoleanFactStep>,
}

const ZERO: u32 = 0;
const ONE: u32 = 1;
const NIL: u32 = 2;

fn levels() -> Vec<ZoleanLevelKind> {
    vec![ZoleanLevelKind::Zero, ZoleanLevelKind::Succ(ZERO), ZoleanLevelKind::ListNil]
}

impl<'a> Rows<'a> {
    fn new(env: &'a HolographicEnv) -> Self {
        Self { env, exprs: Vec::new(), range: Vec::new(), index: HashMap::new(), facts: Vec::new() }
    }

    // ---- expressions ----

    fn expr(&mut self, kind: ZoleanExprKind) -> E {
        let key = format!("{kind:?}");
        if let Some(&e) = self.index.get(&key) {
            return e;
        }
        let r = |e: E| self.range[e as usize];
        let range = match kind {
            ZoleanExprKind::Bvar(i) => i as u16 + 1,
            ZoleanExprKind::App(f, a) => r(f).max(r(a)),
            ZoleanExprKind::Lam(t, b) | ZoleanExprKind::ForallE(t, b) => r(t).max(r(b).saturating_sub(1)),
            ZoleanExprKind::Sort(_) | ZoleanExprKind::Const { .. } => 0,
            other => panic!("expression not used here: {other:?}"),
        };
        let e = self.exprs.len() as E;
        self.exprs.push(kind);
        self.range.push(range);
        self.index.insert(key, e);
        e
    }

    fn constant(&mut self, const_id: u64) -> E {
        self.expr(ZoleanExprKind::Const { const_id, ulst: NIL, is_ctor_nf: false, ctor_env_idx: None })
    }

    fn app(&mut self, f: E, a: E) -> E {
        self.expr(ZoleanExprKind::App(f, a))
    }

    /// The four words of an expression's hash, as the book computes it.
    fn hash(&self, e: E) -> [u64; 4] {
        let w = digest48_to_words(&self.goal_hash(e));
        [w[0], w[1], w[2], w[3]]
    }

    fn goal_hash(&self, e: E) -> BinDigest {
        self.witness_of(0, e).compute_goal_hash().expect("expression hash")
    }

    // ---- facts ----

    fn push(&mut self, cls: u8, a: E, b: E, rule: ZoleanFactRule) -> F {
        let rank = self.facts.len() as u32 + 1;
        self.facts.push(ZoleanFactStep {
            rank,
            cls,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: EMPTY_CTX_SENTINEL,
            c_field: 0,
            a_expr: a,
            b_expr: b,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule,
        });
        self.facts.len() - 1
    }

    fn eq_struct(&mut self, sub: u8, cls: u8, a: E, b: E, p1: Option<F>, p2: Option<F>) -> F {
        self.push(cls, a, b, ZoleanFactRule::EqStruct { sub, p1, p2 })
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

    fn bind_rule(sub: u8, prems: [Option<F>; 3], step_arg_expr: Option<E>, es: [Option<E>; 3]) -> ZoleanFactRule {
        ZoleanFactRule::BindIota {
            sub,
            prems: [prems[0], prems[1], prems[2], None, None, None, None],
            step_arg_expr,
            e1: es[0],
            e2: es[1],
            e3: es[2],
            l_or_e4: None,
            imax_lvl: None,
        }
    }

    /// `c : ty` for a constant of the environment: `CiteTyping` (`R_8` sub 0), then its use
    /// (`R_9` sub 6).
    fn const_typing(&mut self, c: E, ty: E) -> F {
        let ZoleanExprKind::Const { const_id: id, .. } = self.exprs[c as usize] else { panic!("not a constant") };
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
            self.push(8, c, ty, ZoleanFactRule::CiteEnv { sub: 0, decl_kind, env_idx, raw_hash, poly_prem: None });
        self.eq_struct(6, 1, c, ty, Some(cite), None)
    }

    fn refl(&mut self, e: E) -> Conv {
        Conv { fact: self.eq_struct(0, 0, e, e, None, None), lhs: e, rhs: e }
    }

    fn symm(&mut self, c: Conv) -> Conv {
        Conv { fact: self.eq_struct(1, 0, c.rhs, c.lhs, Some(c.fact), None), lhs: c.rhs, rhs: c.lhs }
    }

    fn trans(&mut self, c: Conv, d: Conv) -> Conv {
        assert_eq!(c.rhs, d.lhs, "transitivity meets in the middle");
        Conv { fact: self.eq_struct(2, 0, c.lhs, d.rhs, Some(c.fact), Some(d.fact)), lhs: c.lhs, rhs: d.rhs }
    }

    fn cong_app(&mut self, f: Conv, a: Conv) -> Conv {
        let (lhs, rhs) = (self.app(f.lhs, a.lhs), self.app(f.rhs, a.rhs));
        let rule = Self::cong_rule(0, [Some(f.fact), Some(a.fact), None], lhs, Some(rhs), [None; 2]);
        Conv { fact: self.push(0, lhs, rhs, rule), lhs, rhs }
    }

    /// `p ≡ q` from `P : Prop`, `p : P` and `q : P` (`R_11` sub 5).
    fn proof_irrel(&mut self, prop: F, p: F, q: F) -> Conv {
        let (lhs, rhs, sort) = (self.facts[p].a_expr, self.facts[q].a_expr, self.facts[prop].b_expr);
        let mut rule = Self::bind_rule(5, [Some(prop), Some(p), Some(q)], None, [None, Some(sort), None]);
        if let ZoleanFactRule::BindIota { l_or_e4, .. } = &mut rule {
            *l_or_e4 = Some((ZERO, true));
        }
        Conv { fact: self.push(0, lhs, rhs, rule), lhs, rhs }
    }

    /// The substitution facts (class 4): `op = 0` puts `arg` for bound variable `cut`, `op = 1`
    /// lifts by `k` above `cut`. Returns the fact and the result.
    fn subst(&mut self, op: u8, k: u32, arg: E, cut: u16, src: E) -> (F, E) {
        let (sub, prems, dst, lift) = if self.range[src as usize] <= cut {
            (7, [None; 3], src, false)
        } else {
            match self.exprs[src as usize] {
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
                    (9, [Some(p1), Some(p2), None], self.expr(ZoleanExprKind::ForallE(t2, b2)), false)
                }
                other => panic!("open expression not used here: {other:?}"),
            }
        };
        let mut rule = Self::cong_rule(sub, prems, src, (sub != 7).then_some(dst), [None; 2]);
        if let ZoleanFactRule::CongSubstApp { lift_on_inst_eq, .. } = &mut rule {
            *lift_on_inst_eq = lift;
        }
        let f = self.push(4, src, dst, rule);
        let row = &mut self.facts[f];
        row.n3_or_cut = cut;
        row.op_tag = op;
        row.c_field = arg;
        row.f3_lo = k;
        (f, dst)
    }

    /// `(fun _ => body) a ≡ body[a]` (`R_11` sub 0).
    fn beta(&mut self, redex: E) -> Conv {
        let ZoleanExprKind::App(f, a) = self.exprs[redex as usize] else { panic!("not an application") };
        let ZoleanExprKind::Lam(_, body) = self.exprs[f as usize] else { panic!("not a redex") };
        let (p, rhs) = self.subst(0, 0, a, 0, body);
        let rule = Self::bind_rule(0, [Some(p), None, None], None, [Some(redex), Some(f), None]);
        Conv { fact: self.push(0, redex, rhs, rule), lhs: redex, rhs }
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
        let id = |w: &Self, e: E| match w.exprs[e as usize] {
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
        let sigma = self.push(
            6,
            rec,
            rhs,
            ZoleanFactRule::CiteEnv { sub: 2, decl_kind: ZoleanDeclKind::Rec, env_idx, raw_hash, poly_prem: None },
        );
        let row = &mut self.facts[sigma];
        row.n3_or_cut = n as u16;
        row.c_field = ctor;
        row.f3_lo = n;
        row.f3_hi = n;

        let (mut l, mut rr) = (rec, rhs);
        let mut walk = self.push(5, l, rr, Self::bind_rule(10, [Some(sigma), None, None], None, [None; 3]));
        self.facts[walk].g_ctx = sigma as u32;
        self.facts[walk].c_field = ctor;
        for (j, &a) in pre.iter().enumerate() {
            l = self.app(l, a);
            rr = self.app(rr, a);
            let rule = Self::bind_rule(11, [Some(sigma), Some(walk), None], Some(a), [Some(l), None, Some(rr)]);
            walk = self.push(5, l, rr, rule);
            self.facts[walk].g_ctx = sigma as u32;
            self.facts[walk].c_field = ctor;
            self.facts[walk].f3_lo = j as u32 + 1;
        }
        let lhs = self.app(l, ctor);
        let rule = Self::bind_rule(12, [Some(walk), Some(sigma), None], None, [Some(lhs), None, None]);
        Conv { fact: self.push(0, lhs, rr, rule), lhs, rhs: rr }
    }

    fn witness_of(&self, goal_fact_idx: F, goal_expr_idx: E) -> ZoleanWitness {
        ZoleanWitness {
            levels: levels(),
            exprs: self.exprs.clone(),
            facts: self.facts.clone(),
            goal_fact_idx,
            goal_expr_idx,
            bus_ports: Vec::new(),
            nat_env_idx: None,
            reflect: None,
        }
    }
}

/// What the congruence over the recursor application takes for its argument.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Argument {
    /// `TwoProp.a ≡ TwoProp.b` by proof irrelevance: the goal is `False`.
    ProofIrrelevance,
    /// `TwoProp.a ≡ TwoProp.a`: the goal is `Type`, the type of `Prop`.
    Reflexivity,
}

/// The witness of the module header, and the hash of its goal.
fn derivation(env: &HolographicExportEnv, argument: Argument) -> (ZoleanWitness, BinDigest) {
    let id = |name: &str| env.const_id(name).unwrap_or_else(|| panic!("{name} is not in the environment"));
    let mut w = Rows::new(&env.holo);
    let prop = w.expr(ZoleanExprKind::Sort(ZERO));
    let ty = w.expr(ZoleanExprKind::Sort(ONE));
    let false_ = w.constant(id("False"));
    let two = w.constant(id("TwoProp"));
    let a = w.constant(id("TwoProp.a"));
    let b = w.constant(id("TwoProp.b"));
    let rec = w.constant(id("TwoProp.rec"));

    // The two rules' right-hand sides: `fun (m : TwoProp → Prop) (ma : m a) (mb : m b) => ma | mb`.
    let motive_ty = w.expr(ZoleanExprKind::ForallE(two, prop));
    let v0 = w.expr(ZoleanExprKind::Bvar(0));
    let v1 = w.expr(ZoleanExprKind::Bvar(1));
    let (m_a, m_b) = (w.app(v0, a), w.app(v1, b));
    let mut rule = |body: E| {
        let l3 = w.expr(ZoleanExprKind::Lam(m_b, body));
        let l2 = w.expr(ZoleanExprKind::Lam(m_a, l3));
        w.expr(ZoleanExprKind::Lam(motive_ty, l2))
    };
    let (rule_a, rule_b) = (rule(v1), rule(v0));

    // 1. `a ≡ b`.
    let two_prop = w.const_typing(two, prop);
    let a_two = w.const_typing(a, two);
    let b_two = w.const_typing(b, two);
    let irr = w.proof_irrel(two_prop, a_two, b_two);

    // 3. `rec Prop Type False a ≡ Type` and `rec Prop Type False b ≡ False`.
    let pre = [prop, ty, false_];
    let mut side = |ctor: E, rhs: E, result: E| {
        let iota = w.iota(rec, &pre, ctor, rhs);
        let beta = w.beta_spine(rhs, &pre);
        let c = w.trans(iota, beta);
        assert_eq!(c.rhs, result, "the reduct is the chosen branch");
        c
    };
    let to_x = side(a, rule_a, ty);
    let to_y = side(b, rule_b, false_);

    // 2. The congruence, then the two ends joined.
    let head = [prop, ty, false_].iter().fold(rec, |f, &x| w.app(f, x));
    let head = w.refl(head);
    let (arg, right, goal) = match argument {
        Argument::ProofIrrelevance => (irr, to_y, false_),
        Argument::Reflexivity => {
            // Keep the rows this variant does not use among the certified facts.
            w.facts[irr.fact].force_cut = true;
            w.facts[to_y.fact].force_cut = true;
            (w.refl(a), to_x, ty)
        }
    };
    let cong = w.cong_app(head, arg);
    let left = w.symm(to_x);
    let tail = w.trans(cong, right);
    let conv = w.trans(left, tail);

    // 4. `Prop : Type`, converted along `Type ≡ goal`.
    let sort_rule = Rows::cong_rule(3, [None; 3], prop, Some(ty), [Some(ZERO), Some(ONE)]);
    let typed = w.push(1, prop, ty, sort_rule);
    let root = w.eq_struct(3, 1, prop, goal, Some(typed), Some(conv.fact));
    (w.witness_of(root, goal), w.goal_hash(goal))
}

/// Run the witness on the embedded book, print what happened, and return the outcome.
fn run(label: &str, env: &HolographicExportEnv, wit: &ZoleanWitness) -> SemOutcome {
    let (exec, _) = wit
        .execute_on(zklean_semvm_program(), &env.holo)
        .unwrap_or_else(|e| panic!("{label}: the witness could not be run at all: {e:?}"));
    println!(
        "{label}: outcome {:?}; {} levels, {} expressions, {} facts",
        exec.statement.outcome,
        wit.levels.len(),
        wit.exprs.len(),
        wit.facts.len()
    );
    for (region, count) in zklean_semvm_program().regions().iter().zip(&exec.activation_counts) {
        if *count > 0 {
            println!("  {:<24} {count}", region.name);
        }
    }
    exec.statement.outcome
}

#[test]
#[ignore = "holds once conversion is a typed judgment (a ≡ b : A): on 2026-12-21 the book ran this derivation to Ok and verify_closed took its certificate"]
fn conversion_through_untyped_recursor_application_is_refused() {
    let env = load_env();
    let (wit, goal_false) = derivation(&env, Argument::ProofIrrelevance);
    let outcome = run("goal False", &env, &wit);
    let executed = wit.execute(&env.holo);
    println!("execute: {:?}", executed.as_ref().map(|(_, goal)| *goal == goal_false));

    if outcome == SemOutcome::Ok {
        // The interpreter accepts the rows. Report what a receiver would say of a proof of them.
        let profile = BinZkProfile::Everyday80;
        let t = Instant::now();
        let cert = ZoleanCert::prove_zklean_zk(&env.holo, &wit, profile, [0x5A; 32]).expect("prove");
        let prove = t.elapsed();
        let bytes = cert.to_bytes();
        let received = ZoleanCert::from_bytes(&bytes).expect("decode");
        let t = Instant::now();
        let verdict = received.verify_closed(&env.env_root(), &goal_false, profile, BinTarget::Qrom128);
        println!(
            "verify_closed(env root, hash of False): {verdict:?}; {} bytes, prove {prove:?}, verify {:?}",
            bytes.len(),
            t.elapsed()
        );
    }
    assert!(
        matches!(executed, Err(ZoleanError::ExecutionTrapped(_))),
        "the book accepted a derivation of False over an environment without axioms"
    );
}

/// The same rows with the congruence at reflexivity: every rule used above is run, on a goal that
/// holds.
#[test]
fn same_rows_at_reflexivity_are_accepted() {
    let env = load_env();
    let (wit, goal_type) = derivation(&env, Argument::Reflexivity);
    assert_eq!(run("goal Type", &env, &wit), SemOutcome::Ok);
    let (_, goal) = wit.execute(&env.holo).expect("accepted");
    assert_eq!(goal, goal_type);
}

/// The control's conversion proves `Type ≡ Type`; claiming `False` from it is refused, so the
/// book does compare the ends of the conversion with the typing row that uses it.
#[test]
fn conversion_to_another_type_than_its_end_is_refused() {
    let env = load_env();
    let (mut wit, _) = derivation(&env, Argument::Reflexivity);
    let false_id = env.const_id("False").expect("False");
    let false_ = wit
        .exprs
        .iter()
        .position(|e| matches!(e, ZoleanExprKind::Const { const_id, .. } if *const_id == false_id))
        .expect("False is in the table") as E;
    let root = wit.goal_fact_idx;
    wit.facts[root].b_expr = false_;
    wit.goal_expr_idx = false_;
    assert_eq!(run("goal False from Type ≡ Type", &env, &wit), SemOutcome::Trap);
}

/// An imported hypothesis is a fact `t : P` for a proposition `P` some other certificate proved.
/// `R_8` sub 3 checks `P` against the port and leaves `t` to the prover. Here the one import is
/// `TwoProp`, which holds, and it is used twice, with `t` the propositions `TwoProp` and `False`
/// themselves. Proof irrelevance then makes them convertible, and `TwoProp.a : TwoProp` becomes a
/// term of type `False`. Every side of every conversion below has a typing row in the table.
///
/// `verify_closed` refuses any certificate with an import; this is about the receivers that
/// discharge imports.
#[test]
#[ignore = "holds once R_8 sub 3 ties an imported hypothesis to its own port variable: on 2026-12-21 the book ran this to Ok"]
fn import_with_a_chosen_term_is_refused() {
    let env = load_env();
    let id = |name: &str| env.const_id(name).unwrap_or_else(|| panic!("{name} is not in the environment"));
    let mut w = Rows::new(&env.holo);
    let prop = w.expr(ZoleanExprKind::Sort(ZERO));
    let false_ = w.constant(id("False"));
    let two = w.constant(id("TwoProp"));
    let a = w.constant(id("TwoProp.a"));
    let import = |w: &mut Rows, term: E| {
        w.push(1, term, two, ZoleanFactRule::BusImportHyp { port_idx: 0, schema: ZOLEAN_PROP_BUS_SCHEMA })
    };
    let two_two = import(&mut w, two);
    let false_two = import(&mut w, false_);
    let two_prop = w.const_typing(two, prop);
    let conv = w.proof_irrel(two_prop, two_two, false_two);
    let a_two = w.const_typing(a, two);
    let root = w.eq_struct(3, 1, a, false_, Some(a_two), Some(conv.fact));
    let mut wit = w.witness_of(root, false_);
    wit.bus_ports.push(ZoleanBusWitness {
        direction: BusPortDir::ImportHyp,
        schema: ZOLEAN_PROP_BUS_SCHEMA,
        payload_words: w.hash(two),
        salt: [1, 2, 3, 4],
    });
    assert_eq!(run("goal False from the import TwoProp", &env, &wit), SemOutcome::Trap);
}
