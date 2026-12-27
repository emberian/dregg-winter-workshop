//! OpenTheory version 6 proof articles as HOL proof DAGs.
//!
//! [`Article`] replays the commands of one or more articles on a [`Builder`]: every primitive
//! inference becomes a step, every `thm` command an export, and every `axiom` command either a
//! reference to an earlier export with the same sequent or a new axiom of the DAG. [`slice`]
//! then rebuilds one export's own derivation: the steps it depends on, the terms they mention and
//! the axioms they use, with the article's whole name table.
//!
//! The reader is a translator, and nothing rests on it: the DAG it produces is checked by
//! [`check_dag`] and, when proved, by the `zkhol_semvm` book. It expects well-formed local files
//! and panics on anything else.
//!
//! Definitions are not inference rules of the DAG checker. `defineConst`, `defineConstList` and
//! `defineTypeOp` therefore add their defining theorems to the DAG as axioms
//! ([`Article::definitions`]), so a theorem that uses a defined constant is proved relative to
//! that constant's defining sequent, and the theory root commits to it. The side conditions that
//! make a definition conservative (a fresh name, a closed definiens, no type variable of the
//! definiens missing from the constant's type, an inhabited representing predicate) are not
//! checked here.
//!
//! Type operators take at most two arguments, the limit of the arena's type rows.

use super::*;

#[derive(Clone, Debug)]
enum Obj {
    Name(String),
    /// A number, or a handle: a name (constants and type operators), an arena row (types, terms
    /// and variables) or a step (theorems).
    Int(u32),
    List(Vec<Obj>),
}

impl Obj {
    fn int(&self) -> u32 {
        let Obj::Int(i) = self else { panic!("expected a number or handle, found {self:?}") };
        *i
    }
    fn name(&self) -> &str {
        let Obj::Name(x) = self else { panic!("expected a name, found {self:?}") };
        x
    }
    fn list(self) -> Vec<Obj> {
        let Obj::List(v) = self else { panic!("expected a list, found {self:?}") };
        v
    }
}

/// The components of an OpenTheory name: `.` separates namespaces, `\` escapes.
fn name_handle(b: &mut Builder, x: &Obj) -> u32 {
    let mut cs = vec![String::new()];
    let mut chars = x.name().chars();
    while let Some(c) = chars.next() {
        match c {
            '.' => cs.push(String::new()),
            '\\' => cs.last_mut().unwrap().push(match chars.next().unwrap() {
                'n' => '\n',
                't' => '\t',
                c => c,
            }),
            _ => cs.last_mut().unwrap().push(c),
        }
    }
    b.name(&cs.iter().map(String::as_str).collect::<Vec<_>>())
}

/// The replay of one or more articles on one builder.
pub struct Article {
    pub b: Builder,
    /// The step of each `thm` command, in article order.
    pub exports: Vec<u32>,
    /// The number of steps after each article.
    pub ends: Vec<usize>,
    /// `axiom` commands answered by an earlier export with the same sequent.
    pub reused: usize,
    /// The axioms that definition commands introduced.
    pub definitions: Vec<u32>,
    seen: HashMap<(Vec<u32>, u32), u32>,
}

impl Default for Article {
    fn default() -> Self {
        Self::new()
    }
}

impl Article {
    pub fn new() -> Self {
        Article {
            b: Builder::new(),
            exports: Vec::new(),
            ends: Vec::new(),
            reused: 0,
            definitions: Vec::new(),
            seen: HashMap::new(),
        }
    }

    fn define(&mut self, concl: u32) -> u32 {
        let a = self.b.axiom(&[], concl);
        self.definitions.push(a);
        self.b.use_axiom(a)
    }

    fn ty_app(&mut self, op: u32, args: &[u32]) -> u32 {
        match *args {
            [] => self.b.ty_op0(op),
            [a] => self.b.ty_op1(op, a),
            [a, z] => self.b.ty_op2(op, a, z),
            _ => panic!("a type operator with more than two arguments"),
        }
    }

    /// Replay `text`. Exports of earlier articles answer its `axiom` commands.
    pub fn read(&mut self, text: &str) {
        let mut dict = HashMap::new();
        let mut stack = Vec::<Obj>::new();
        macro_rules! pop {
            () => {
                stack.pop().expect("empty stack")
            };
        }
        macro_rules! int {
            () => {
                pop!().int()
            };
        }
        for line in text.lines() {
            let c = line.trim();
            let b = &mut self.b;
            let y = match c {
                "" => continue,
                "version" => {
                    assert_eq!(int!(), 6, "article version");
                    continue;
                }
                "def" => {
                    let k = int!();
                    dict.insert(k, stack.last().expect("empty stack").clone());
                    continue;
                }
                "ref" => {
                    let k = int!();
                    stack.push(dict[&k].clone());
                    continue;
                }
                "remove" => {
                    let k = int!();
                    stack.push(dict.remove(&k).expect("unknown dictionary key"));
                    continue;
                }
                "nil" => {
                    stack.push(Obj::List(vec![]));
                    continue;
                }
                "cons" => {
                    let mut l = pop!().list();
                    l.insert(0, pop!());
                    stack.push(Obj::List(l));
                    continue;
                }
                "hdTl" => {
                    let mut l = pop!().list();
                    let h = l.remove(0);
                    stack.push(h);
                    stack.push(Obj::List(l));
                    continue;
                }
                "const" | "typeOp" => name_handle(b, &pop!()),
                "opType" => {
                    let args: Vec<u32> = pop!().list().iter().map(Obj::int).collect();
                    let op = int!();
                    self.ty_app(op, &args)
                }
                "varType" => b.ty_var(pop!().name()),
                "var" => {
                    let t = int!();
                    let n = name_handle(b, &pop!());
                    b.fvar(n, t)
                }
                "varTerm" => continue,
                "constTerm" => {
                    let t = int!();
                    b.konst(int!(), t)
                }
                "absTerm" => {
                    let t = int!();
                    let v = int!();
                    let (_, a) = b.close(t, v, 0);
                    b.abs(b.ty_of(v), a)
                }
                "appTerm" => {
                    let t = int!();
                    b.app(int!(), t)
                }
                "axiom" | "thm" => {
                    let t = int!();
                    let mut hs = pop!().list().iter().map(Obj::int).collect::<Vec<_>>();
                    hs.sort_unstable();
                    if c == "thm" {
                        let p = int!();
                        let mut actual = b.seq(p).hyps.clone();
                        actual.sort_unstable();
                        assert_eq!((actual, b.seq(p).concl), (hs.clone(), t), "export differs from its theorem");
                        self.seen.insert((hs, t), p);
                        self.exports.push(p);
                        continue;
                    }
                    if let Some(&p) = self.seen.get(&(hs.clone(), t)) {
                        self.reused += 1;
                        p
                    } else {
                        let a = b.axiom(&hs, t);
                        b.use_axiom(a)
                    }
                }
                "defineConst" => {
                    let t = int!();
                    let n = name_handle(b, &pop!());
                    let k = b.konst(n, b.ty_of(t));
                    let eq = b.eq(k, t);
                    stack.push(Obj::Int(n));
                    self.define(eq)
                }
                "defineConstList" => {
                    // From `v₁ = t₁, …, vₙ = tₙ ⊢ φ`, the constants `cᵢ` and `⊢ φ[cᵢ/vᵢ]`.
                    let p = int!();
                    let mut theta = Vec::new();
                    let mut consts = Vec::new();
                    for nv in pop!().list() {
                        let nv = nv.list();
                        let (n, v) = (name_handle(b, &nv[0]), nv[1].int());
                        theta.push((v, b.konst(n, b.ty_of(v))));
                        consts.push(Obj::Int(n));
                    }
                    let s = b.seq(p).clone();
                    assert_eq!(s.hyps.len(), theta.len(), "one defining equation for each constant");
                    for &h in &s.hyps {
                        let (v, _, _) = b.eq_parts(h).expect("a defining hypothesis is an equation");
                        assert!(theta.iter().any(|&(x, _)| x == v), "a defining equation for another variable");
                    }
                    let env = b.fv_envs.intern(&theta);
                    let (_, concl) = b.fsub(s.concl, env);
                    stack.push(Obj::List(consts));
                    self.define(concl)
                }
                "defineTypeOp" => {
                    // From `⊢ P t`: the type, `abs`, `rep`, `⊢ (λa. abs (rep a)) = (λa. a)` and
                    // `⊢ (λr. rep (abs r) = r) = (λr. P r)`.
                    let p = int!();
                    let vars: Vec<u32> = pop!().list().iter().map(|v| b.ty_var(v.name())).collect();
                    let rep = name_handle(b, &pop!());
                    let abs = name_handle(b, &pop!());
                    let op = name_handle(b, &pop!());
                    let s = b.seq(p).clone();
                    assert!(s.hyps.is_empty(), "the representing predicate holds without hypotheses");
                    let View::App(pred, witness, _) = b.view(s.concl) else { panic!("defineTypeOp: not an application") };
                    let rty = b.ty_of(witness);
                    let aty = self.ty_app(op, &vars);
                    let b = &mut self.b;
                    let (abs_ty, rep_ty) = (b.arrow(rty, aty), b.arrow(aty, rty));
                    let (abs_c, rep_c) = (b.konst(abs, abs_ty), b.konst(rep, rep_ty));
                    let a = b.bvar(0, aty);
                    let rep_a = b.app(rep_c, a);
                    let abs_rep_a = b.app(abs_c, rep_a);
                    let (l, r) = (b.abs(aty, abs_rep_a), b.abs(aty, a));
                    let abs_rep = b.eq(l, r);
                    let x = b.bvar(0, rty);
                    let abs_x = b.app(abs_c, x);
                    let rep_abs_x = b.app(rep_c, abs_x);
                    let fixed = b.eq(rep_abs_x, x);
                    let holds = b.app(pred, x);
                    let (l, r) = (b.abs(rty, fixed), b.abs(rty, holds));
                    let rep_abs = b.eq(l, r);
                    stack.extend([Obj::Int(op), Obj::Int(abs), Obj::Int(rep)]);
                    let first = self.define(abs_rep);
                    stack.push(Obj::Int(first));
                    self.define(rep_abs)
                }
                "assume" => b.assume(int!()),
                "refl" => b.refl(int!()),
                "betaConv" => b.beta(int!()),
                "absThm" => {
                    let p = int!();
                    b.abs_thm(p, int!())
                }
                "appThm" | "trans" | "deductAntisym" | "eqMp" | "proveHyp" => {
                    let q = int!();
                    let p = int!();
                    match c {
                        "appThm" => b.app_thm(p, q),
                        "trans" => b.trans(p, q),
                        "deductAntisym" => b.deduct(p, q),
                        "eqMp" => b.eq_mp(p, q),
                        _ => {
                            let r = b.deduct(p, q);
                            b.eq_mp(r, p)
                        }
                    }
                }
                "sym" => {
                    let p = int!();
                    let View::App(f, _, _) = b.view(b.seq(p).concl) else { panic!("sym: not an equation") };
                    let View::App(e, x, _) = b.view(f) else { panic!("sym: not an equation") };
                    let re = b.refl(e);
                    let rx = b.refl(x);
                    let r = b.app_thm(re, p);
                    let rr = b.app_thm(r, rx);
                    b.eq_mp(rr, rx)
                }
                "subst" => {
                    let mut p = int!();
                    let mut ls = pop!().list();
                    let ts = ls.pop().expect("subst: a term substitution").list();
                    let tys = ls.pop().expect("subst: a type substitution").list().into_iter().map(Obj::list).collect::<Vec<_>>();
                    if !tys.is_empty() {
                        p = b.inst_type(p, &tys.iter().map(|v| (v[0].name(), v[1].int())).collect::<Vec<_>>())
                    }
                    if !ts.is_empty() {
                        p = b.subst(p, &ts.into_iter().map(Obj::list).map(|v| (v[0].int(), v[1].int())).collect::<Vec<_>>())
                    }
                    p
                }
                "pop" | "pragma" => {
                    pop!();
                    continue;
                }
                _ if c.starts_with('"') => {
                    stack.push(Obj::Name(c[1..c.len() - 1].to_string()));
                    continue;
                }
                _ if c.starts_with('#') => continue,
                _ => c.parse().unwrap_or_else(|_| panic!("unknown command {c}")),
            };
            stack.push(Obj::Int(y))
        }
        assert!(stack.is_empty(), "objects left on the stack");
        self.ends.push(self.b.sequents().len());
    }
}

/// A term or sequent part as text: constants and variables by the last component of their
/// names, bound variables by index, types omitted.
pub fn pp(w: &Witness, t: u32) -> String {
    match w.view_at(t) {
        View::App(f, x, _) => format!("({} {})", pp(w, f), pp(w, x)),
        View::Abs(_, x, _) => format!("λ.{}", pp(w, x)),
        View::Const(n, _) | View::Fvar(n, _) => w.tb.names[n as usize].last().unwrap().to_owned(),
        View::Bvar(i, _) => format!("#{i}"),
        v => panic!("not a term: {v:?}"),
    }
}

/// Rebuilds chosen steps of `d`, with the terms and axioms they depend on, in a fresh builder
/// that starts from all of `d`'s names and strings.
pub struct Slice<'a> {
    /// A step to replace by an axiom with its conclusion and no hypotheses.
    pub cut: Option<u32>,
    pub d: &'a Dag,
    pub b: Builder,
    /// Arena rows of `d` to rows of `b`.
    pub terms: HashMap<u32, u32>,
    /// Steps of `d` to steps of `b`.
    pub steps: HashMap<u32, u32>,
}

impl<'a> Slice<'a> {
    pub fn new(d: &'a Dag) -> Self {
        let mut b = Builder::new();
        for n in &d.w.tb.names {
            b.name(&n.iter().map(String::as_str).collect::<Vec<_>>());
        }
        for s in &d.w.tb.strs {
            b.str_handle(s);
        }
        Slice { cut: None, d, b, terms: HashMap::new(), steps: HashMap::new() }
    }

    pub fn term(&mut self, t: u32) -> u32 {
        if let Some(&z) = self.terms.get(&t) {
            return z;
        }
        let z = match self.d.w.view_at(t) {
            View::TyVar(i) => self.b.ty_var(&self.d.w.tb.strs[i as usize]),
            View::TyOp0(n) => self.b.ty_op0(n),
            View::TyOp1(n, a) => {
                let x = self.term(a);
                self.b.ty_op1(n, x)
            }
            View::TyOp2(n, a, b) => {
                let x = self.term(a);
                let y = self.term(b);
                self.b.ty_op2(n, x, y)
            }
            View::Const(n, a) => {
                let x = self.term(a);
                self.b.konst(n, x)
            }
            View::Fvar(n, a) => {
                let x = self.term(a);
                self.b.fvar(n, x)
            }
            View::Bvar(i, a) => {
                let x = self.term(a);
                self.b.bvar(i, x)
            }
            View::App(f, x, _) => {
                let a = self.term(f);
                let b = self.term(x);
                self.b.app(a, b)
            }
            View::Abs(t, x, _) => {
                let a = self.term(t);
                let b = self.term(x);
                self.b.abs(a, b)
            }
            v => panic!("not a type or term: {v:?}"),
        };
        self.terms.insert(t, z);
        z
    }

    pub fn hyps(&mut self, mut h: u32) -> Vec<u32> {
        let mut hs = vec![];
        while let View::HCons(t, l) = self.d.w.view_at(h) {
            hs.push(self.term(t));
            h = l
        }
        assert_eq!(self.d.w.view_at(h), View::HNil);
        hs
    }

    fn premises(&self, k: u32) -> ([u32; 2], usize) {
        let s = self.d.steps[k as usize];
        let n = if self.cut == Some(k) {
            0
        } else {
            match s.rule {
                R_TRANS | R_APP | R_EQMP | R_DEDUCT => 2,
                R_ABS | R_SUBST | R_INST => 1,
                _ => 0,
            }
        };
        ([s.p0, s.p1], n)
    }

    /// Step `k` of the source in the new builder, building first whatever it depends on: the
    /// first premise's derivation, then the second's, then the step.
    pub fn step(&mut self, k: u32) -> u32 {
        let mut pending = vec![(k, false)];
        while let Some((k, premises_done)) = pending.pop() {
            if self.steps.contains_key(&k) {
                continue;
            }
            let (ps, n) = self.premises(k);
            if !premises_done && ps[..n].iter().any(|p| !self.steps.contains_key(p)) {
                pending.push((k, true));
                pending.extend(ps[..n].iter().rev().map(|&p| (p, false)));
                continue;
            }
            let z = self.rebuild(k);
            self.steps.insert(k, z);
        }
        self.steps[&k]
    }

    fn rebuild(&mut self, k: u32) -> u32 {
        let d = self.d;
        let s = d.steps[k as usize];
        if self.cut == Some(k) {
            let t = self.term(s.concl);
            let i = self.b.axiom(&[], t);
            return self.b.use_axiom(i);
        }
        match s.rule {
            R_REFL | R_BETA => {
                let (l, _, _) = Dag::eq_parts(&d.w, s.concl).unwrap();
                let x = self.term(l);
                if s.rule == R_REFL { self.b.refl(x) } else { self.b.beta(x) }
            }
            R_ASSUME => {
                let t = self.term(s.concl);
                self.b.assume(t)
            }
            R_AXIOM => {
                let (h, t) = d.axs[s.aux as usize];
                let hs = self.hyps(h);
                let t = self.term(t);
                let i = self.b.axiom(&hs, t);
                self.b.use_axiom(i)
            }
            R_ABS => {
                let p = self.steps[&s.p0];
                let v = self.term(s.aux);
                self.b.abs_thm(p, v)
            }
            R_SUBST => {
                let p = self.steps[&s.p0];
                let env = d.w.fv_envs[s.aux as usize].iter().map(|&(v, x)| (self.term(v), self.term(x))).collect::<Vec<_>>();
                self.b.subst(p, &env)
            }
            R_INST => {
                let p = self.steps[&s.p0];
                let env = d.w.ty_envs[s.aux as usize]
                    .iter()
                    .map(|&(n, x)| (d.w.tb.strs[n as usize].as_str(), self.term(x)))
                    .collect::<Vec<_>>();
                self.b.inst_type(p, &env)
            }
            R_TRANS | R_APP | R_DEDUCT | R_EQMP => {
                let (p, q) = (self.steps[&s.p0], self.steps[&s.p1]);
                match s.rule {
                    R_TRANS => self.b.trans(p, q),
                    R_APP => self.b.app_thm(p, q),
                    R_DEDUCT => self.b.deduct(p, q),
                    _ => self.b.eq_mp(p, q),
                }
            }
            r => panic!("unknown rule {r}"),
        }
    }
}

/// The derivation of step `k` of `d` alone, as a checked DAG whose last step is `k`'s sequent.
/// With `cut`, that step becomes an axiom and its own derivation is left out. `finish` chooses
/// the packing ([`Builder::finish`], [`Builder::finish_shared`], [`Builder::finish_compact`]).
pub fn slice_with(d: &Dag, k: u32, cut: Option<u32>, finish: fn(Builder) -> Dag) -> Dag {
    let mut sl = Slice::new(d);
    sl.cut = cut;
    let p = sl.step(k);
    let s = d.steps[k as usize];
    let t = sl.term(s.concl);
    let hs = sl.hyps(s.hyps);
    assert_eq!(sl.b.seq(p), &Seq { concl: t, hyps: hs });
    let small = finish(sl.b);
    check_dag(&small).unwrap();
    small
}

/// [`slice_with`] no cut and the compact packing.
pub fn slice(d: &Dag, k: u32) -> Dag {
    slice_with(d, k, None, Builder::finish_compact)
}
