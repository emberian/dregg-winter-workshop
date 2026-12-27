//! Typing of the derivation compiler's facts.
//!
//! The search in [`ZoleanDerivationCompiler`] compares terms the way Lean's kernel does and records
//! the steps it took without their types: its class 0 facts say `a ≡ b` and leave `c_field` at 0.
//! The book checks `a ≡ b : A`. [`Elaborator`] walks the facts a goal depends on and writes them
//! again with types into a second table, which is the one that leaves the compiler. A class 1 fact
//! keeps its statement and its rule; a class 0 fact keeps its two sides and its rule and receives a
//! type and the typing premises of the rule.
//!
//! After `a ≡ b : A` the elaborator knows `b : A` (`R_9` sub 8), so the next step of a reduction
//! finds the type of its left side without inferring the reduct. A type that differs from the
//! wanted one only by conversion is compared by the same search, and the comparison is typed in turn.
//!
//! The next step of a reduction is mostly on a part of the last reduct, `t[a]` for a subterm `t` of the
//! body of `(λ x. b) a`. Typing that part again would type its binders again, each in a new context,
//! once per step. Instead `t` is typed once under `x`, and `(λ x. t) a ≡ t[a] : T[a]` gives the part
//! its type ([`Elaborator::by_substitution`]).
//!
//! `PanZk.ZkLean.Prover.elabT` is the same algorithm over certificate trees, without the last step.

use super::*;
use crate::proof_compiler::remap_fact_premise_refs;

/// Index of a fact in the typed table.
type Typed = usize;

/// Class, `n3_or_cut`, `op_tag`, context, `c`, `a`, `b` and the two halves of the fourth word.
type Statement = (u8, u16, u8, u32, u32, u32, u32, u32, u32);

/// Where the typing `e : A` comes from.
#[derive(Clone, Copy)]
enum Source {
    Fact(Typed),
    /// `e` is the right side of this conversion at `A`; its row is written when it is first used.
    RightOf(Typed),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    New,
    Open,
    Done(Typed),
}

/// A term is `part[arg]`, where `part` is a subterm of the body of `lam`.
#[derive(Clone, Copy)]
struct Instance {
    lam: ExprId,
    arg: ExprId,
    part: ExprId,
}

/// A part of a reduct whose own typing takes about this many rows or fewer is typed outright. An
/// instance costs a few rows and the substitutions in its type, but leaves the type unreduced, and
/// later steps pay to compare it. Over 668 theorems and definitions of Lean's library the fact
/// counts were smallest at 200 (tried: 24, 48, 96, 200, 400, 800).
const DIRECT_ROWS: usize = 200;

pub(super) struct Elaborator<'c, 'a> {
    c: &'c mut ZoleanDerivationCompiler<'a>,
    typed: Vec<ZoleanFactStep>,
    /// By index of the untyped fact.
    state: Vec<State>,
    ctx_of_fact: HashMap<FactIdx, CtxId>,
    ctxs_seen: usize,
    typings: HashMap<(CtxId, ExprId), Vec<(Source, ExprId)>>,
    convs: HashMap<(CtxId, ExprId, ExprId), Typed>,
    /// Reflexivity by its typing premise.
    refls: HashMap<Typed, Typed>,
    /// A conversion moved to another type.
    moved: HashMap<(Typed, ExprId), Typed>,
    /// Copied facts of class 3 to 8: the search walks the same ι step once per occurrence.
    copied: HashMap<Statement, Typed>,
    /// The parts of the reducts of β steps.
    instances: HashMap<(CtxId, ExprId), Instance>,
    /// Parts being typed by substitution. Instances noted at different β steps could lead back to
    /// one of them; it is then typed outright.
    substituting: HashSet<(CtxId, ExprId)>,
}

fn fail<T>(what: impl Into<String>) -> Result<T, ZoleanError> {
    Err(ZoleanError::InvalidWitness(what.into()))
}

fn eq_struct(sub: u8, p1: Typed, p2: Option<Typed>) -> ZoleanFactRule {
    ZoleanFactRule::EqStruct { sub, p1: Some(p1), p2 }
}

impl<'c, 'a> Elaborator<'c, 'a> {
    pub(super) fn new(c: &'c mut ZoleanDerivationCompiler<'a>) -> Self {
        Self {
            c,
            typed: Vec::new(),
            state: Vec::new(),
            ctx_of_fact: HashMap::new(),
            ctxs_seen: 0,
            typings: HashMap::new(),
            convs: HashMap::new(),
            refls: HashMap::new(),
            moved: HashMap::new(),
            copied: HashMap::new(),
            instances: HashMap::new(),
            substituting: HashSet::new(),
        }
    }

    /// The typed table, and the typed fact of each untyped fact that was asked for.
    pub(super) fn finish(self) -> (Vec<ZoleanFactStep>, Vec<Option<usize>>) {
        let done = self
            .state
            .into_iter()
            .map(|s| if let State::Done(t) = s { Some(t) } else { None })
            .collect();
        (self.typed, done)
    }

    /// The typed fact for the untyped fact `f`: the same statement in class 1 to 8, the same two
    /// sides in class 0.
    pub(super) fn fact(&mut self, f: FactIdx) -> Result<Typed, ZoleanError> {
        match self.state(f) {
            State::Done(t) => return Ok(t),
            State::Open => return fail("the typing of a conversion depends on the conversion"),
            State::New => {}
        }
        self.set(f, State::Open);
        let res = match self.c.facts[f].cls {
            0 => self.conv(f),
            1 => self.typing(f),
            _ => self.copy(f),
        };
        self.set(f, res.as_ref().map_or(State::New, |&t| State::Done(t)));
        res
    }

    // ---- tables ----

    fn state(&self, f: FactIdx) -> State {
        self.state.get(f).copied().unwrap_or(State::New)
    }

    fn set(&mut self, f: FactIdx, s: State) {
        if f >= self.state.len() {
            self.state.resize(self.c.facts.len().max(f + 1), State::New);
        }
        self.state[f] = s;
    }

    fn kind(&self, e: ExprId) -> ZoleanExprKind {
        self.c.arena.exprs[e as usize].kind
    }

    fn is_sort(&self, e: ExprId) -> bool {
        matches!(self.kind(e), ZoleanExprKind::Sort(_))
    }

    /// The type of a typed conversion.
    fn ty(&self, q: Typed) -> ExprId {
        self.typed[q].c_field
    }

    /// The context of an untyped fact; `None` for the closed facts of the root.
    fn ctx_of(&mut self, f: FactIdx) -> Option<CtxId> {
        let g = self.c.facts[f].g_ctx;
        if g == EMPTY_CTX_SENTINEL {
            return None;
        }
        while self.ctxs_seen < self.c.ctxs.len() {
            self.ctx_of_fact.insert(self.c.ctxs[self.ctxs_seen].fact_idx, self.ctxs_seen);
            self.ctxs_seen += 1;
        }
        self.ctx_of_fact.get(&(g as usize)).copied()
    }

    fn conv_ctx(&mut self, f: FactIdx) -> Result<CtxId, ZoleanError> {
        self.ctx_of(f)
            .ok_or_else(|| ZoleanError::InvalidWitness("a conversion outside every context".into()))
    }

    // ---- rows ----

    fn push(&mut self, mut step: ZoleanFactStep) -> Typed {
        let t = self.typed.len();
        step.rank = (t + 1) as u32;
        self.typed.push(step);
        t
    }

    fn row(
        &mut self,
        ctx: CtxId,
        cls: u8,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        rule: ZoleanFactRule,
    ) -> Result<Typed, ZoleanError> {
        let g = self.fact(self.c.ctxs[ctx].fact_idx)?;
        Ok(self.push(ZoleanFactStep {
            rank: 0,
            cls,
            n3_or_cut: 0,
            op_tag: 0,
            g_ctx: g as u32,
            c_field: c,
            a_expr: a,
            b_expr: b,
            f3_lo: 0,
            f3_hi: 0,
            force_cut: false,
            rule,
        }))
    }

    /// Write `ctx ⊢ a ≡ b : c`, and remember `b : c` unless `b` has a type already.
    fn conv_row(
        &mut self,
        ctx: CtxId,
        a: ExprId,
        b: ExprId,
        c: ExprId,
        rule: ZoleanFactRule,
    ) -> Result<Typed, ZoleanError> {
        let q = self.row(ctx, 0, a, b, c, rule)?;
        self.convs.entry((ctx, a, b)).or_insert(q);
        self.typings.entry((ctx, b)).or_insert_with(|| vec![(Source::RightOf(q), c)]);
        Ok(q)
    }

    /// Write `ctx ⊢ e : ty`.
    fn typing_row(
        &mut self,
        ctx: CtxId,
        e: ExprId,
        ty: ExprId,
        rule: ZoleanFactRule,
    ) -> Result<Typed, ZoleanError> {
        let t = self.row(ctx, 1, e, ty, 0, rule)?;
        self.know(ctx, e, ty, t);
        Ok(t)
    }

    /// The untyped fact with its premises replaced by their typed facts.
    fn copy(&mut self, f: FactIdx) -> Result<Typed, ZoleanError> {
        let mut step = self.c.facts[f].clone();
        if step.g_ctx != EMPTY_CTX_SENTINEL {
            self.fact(step.g_ctx as usize)?;
        }
        for p in step.referenced_premises() {
            self.fact(p)?;
        }
        remap_fact_premise_refs(&mut step, |p| match self.state(p) {
            State::Done(t) => t,
            _ => usize::MAX,
        });
        if step.cls <= 2 {
            return Ok(self.push(step));
        }
        let statement = (
            step.cls, step.n3_or_cut, step.op_tag, step.g_ctx, step.c_field, step.a_expr, step.b_expr, step.f3_lo,
            step.f3_hi,
        );
        if let Some(&t) = self.copied.get(&statement) {
            return Ok(t);
        }
        let t = self.push(step);
        self.copied.insert(statement, t);
        Ok(t)
    }

    // ---- typings ----

    fn know(&mut self, ctx: CtxId, e: ExprId, ty: ExprId, t: Typed) {
        let known = self.typings.entry((ctx, e)).or_default();
        if known.iter().all(|&(_, k)| k != ty) {
            known.push((Source::Fact(t), ty));
        }
    }

    /// The first known typing of `e` whose type satisfies `want`.
    fn known(
        &mut self,
        ctx: CtxId,
        e: ExprId,
        want: impl Fn(&Self, ExprId) -> bool,
    ) -> Result<Option<(Typed, ExprId)>, ZoleanError> {
        let Some(entry) = self.typings.get(&(ctx, e)) else { return Ok(None) };
        let Some(i) = entry.iter().position(|&(_, ty)| want(self, ty)) else { return Ok(None) };
        let (source, ty) = entry[i];
        let t = match source {
            Source::Fact(t) => t,
            Source::RightOf(q) => {
                let t = self.row(ctx, 1, e, ty, 0, eq_struct(8, q, None))?;
                self.typings.get_mut(&(ctx, e)).expect("present")[i].0 = Source::Fact(t);
                t
            }
        };
        Ok(Some((t, ty)))
    }

    /// A typed copy of a class 1 fact.
    fn typing(&mut self, f: FactIdx) -> Result<Typed, ZoleanError> {
        let (e, ty) = (self.c.facts[f].a_expr, self.c.facts[f].b_expr);
        let Some(ctx) = self.ctx_of(f) else { return self.copy(f) };
        if let Some((t, _)) = self.known(ctx, e, |_, k| k == ty)? {
            return Ok(t);
        }
        if let ZoleanFactRule::EqStruct { sub: 3, p1: Some(p1), p2: Some(p2) } = self.c.facts[f].rule {
            let t = self.fact(p1)?;
            return self.retype(ctx, t, p2);
        }
        let t = self.copy(f)?;
        self.know(ctx, e, ty, t);
        Ok(t)
    }

    /// Some type of `e`.
    fn infer(&mut self, ctx: CtxId, e: ExprId) -> Result<(Typed, ExprId), ZoleanError> {
        if let Some(r) = self.known(ctx, e, |_, _| true)? {
            return Ok(r);
        }
        if let Some(r) = self.by_substitution(ctx, e)? {
            return Ok(r);
        }
        let ZoleanExprKind::App(f, x) = self.kind(e) else {
            let (skel, ty) = self.c.infer_type(ctx, e)?;
            return Ok((self.fact(skel)?, ty));
        };
        let (ft, pi) = self.infer_fn(ctx, f)?;
        let ZoleanExprKind::ForallE(dom, cod) = self.kind(pi) else { unreachable!("infer_fn returns a Π") };
        let xt = self.check(ctx, x, dom)?;
        let (inst, ty) = self.codomain(x, cod)?;
        let rule = ZoleanFactRule::CongSubstApp {
            sub: 6,
            lift_on_inst_eq: false,
            p1: Some(ft),
            p2: Some(xt),
            p3: inst,
            e1: e,
            e2: Some(cod),
            e3: Some(pi),
            l1: None,
            l2: None,
        };
        Ok((self.typing_row(ctx, e, ty, rule)?, ty))
    }

    /// `f` at a `Π`.
    fn infer_fn(&mut self, ctx: CtxId, f: ExprId) -> Result<(Typed, ExprId), ZoleanError> {
        let is_pi = |s: &Self, ty: ExprId| matches!(s.kind(ty), ZoleanExprKind::ForallE(..));
        if let Some(r) = self.known(ctx, f, is_pi)? {
            return Ok(r);
        }
        let (t, ty) = self.infer(ctx, f)?;
        if is_pi(self, ty) {
            return Ok((t, ty));
        }
        let (skel, pi) = self.c.whnf(ctx, ty)?;
        if !is_pi(self, pi) {
            return fail("application head does not have a function (Pi) type");
        }
        Ok((self.retype(ctx, t, skel)?, pi))
    }

    /// `fun (_ : dom) => _` at a `Π` over `dom` itself.
    fn infer_lam(&mut self, ctx: CtxId, lam: ExprId, dom: ExprId) -> Result<(Typed, ExprId), ZoleanError> {
        let over_dom = |s: &Self, ty: ExprId| matches!(s.kind(ty), ZoleanExprKind::ForallE(d, _) if d == dom);
        if let Some(r) = self.known(ctx, lam, over_dom)? {
            return Ok(r);
        }
        if self.typings.contains_key(&(ctx, lam)) {
            // Typed, but not at a `Π` as it stands: a definition may hide it.
            let r = self.infer_fn(ctx, lam)?;
            if over_dom(self, r.1) {
                return Ok(r);
            }
        }
        if let Some(r) = self.by_substitution(ctx, lam)? {
            if over_dom(self, r.1) {
                return Ok(r);
            }
        }
        let (skel, pi) = self.c.infer_type(ctx, lam)?;
        Ok((self.fact(skel)?, pi))
    }

    // ---- parts of reducts ----

    /// Remember what the applications in the reduct of `lam arg` are instances of, down to their
    /// binders and leaves. The part `arg` itself is not an instance of anything.
    fn note_instances(&mut self, ctx: CtxId, lam: ExprId, arg: ExprId, body: ExprId, reduct: ExprId) {
        let mut stack = vec![(body, reduct)];
        while let Some((part, e)) = stack.pop() {
            if !matches!(
                self.kind(part),
                ZoleanExprKind::App(..) | ZoleanExprKind::Lam(..) | ZoleanExprKind::ForallE(..)
            ) || self.instances.contains_key(&(ctx, e))
            {
                continue;
            }
            self.instances.insert((ctx, e), Instance { lam, arg, part });
            if let (ZoleanExprKind::App(f, x), ZoleanExprKind::App(f2, x2)) = (self.kind(part), self.kind(e)) {
                stack.extend([(x, x2), (f, f2)]);
            }
        }
    }

    /// Whether typing `e` rule by rule takes more than [`DIRECT_ROWS`] rows, as far as its size and
    /// the typings known in `ctx` tell.
    fn is_heavy(&self, ctx: CtxId, e: ExprId) -> bool {
        let mut rows = 0;
        let mut stack = vec![(e, true)];
        while let Some((e, in_ctx)) = stack.pop() {
            if in_ctx && self.typings.contains_key(&(ctx, e)) {
                continue;
            }
            rows += 1;
            match self.kind(e) {
                ZoleanExprKind::App(f, x) => stack.extend([(f, in_ctx), (x, in_ctx)]),
                ZoleanExprKind::Lam(t, b) | ZoleanExprKind::ForallE(t, b) => {
                    rows += 4;
                    stack.extend([(t, in_ctx), (b, false)]);
                }
                ZoleanExprKind::LetE(t, v, b) => {
                    rows += 6;
                    stack.extend([(t, in_ctx), (v, in_ctx), (b, false)]);
                }
                _ => {}
            }
            if rows > DIRECT_ROWS {
                return true;
            }
        }
        false
    }

    /// The subterm of `general` at the place where `instance`, an instance of it, has `part`.
    fn generalize(&self, general: ExprId, instance: ExprId, part: ExprId) -> Option<ExprId> {
        let mut seen = HashSet::new();
        let mut stack = vec![(general, instance)];
        while let Some((g, i)) = stack.pop() {
            if i == part {
                return Some(g);
            }
            if let (ZoleanExprKind::App(f, x), ZoleanExprKind::App(f2, x2)) = (self.kind(g), self.kind(i)) {
                if seen.insert((g, i)) {
                    stack.extend([(x, x2), (f, f2)]);
                }
            }
        }
        None
    }

    /// `t[a] : T[a]` for a part of a reduct, from `λ x. t : Π x, T` by β and `R_9` sub 8. `None` when
    /// `e` is not a part of a reduct, or is cheap to type outright.
    fn by_substitution(&mut self, ctx: CtxId, e: ExprId) -> Result<Option<(Typed, ExprId)>, ZoleanError> {
        let Some(&Instance { lam, arg, part }) = self.instances.get(&(ctx, e)) else { return Ok(None) };
        if !self.is_heavy(ctx, e) || !self.substituting.insert((ctx, e)) {
            return Ok(None);
        }
        let res = self.instance_typing(ctx, e, lam, arg, part);
        self.substituting.remove(&(ctx, e));
        res?;
        self.known(ctx, e, |_, _| true)
    }

    fn instance_typing(
        &mut self,
        ctx: CtxId,
        e: ExprId,
        lam: ExprId,
        arg: ExprId,
        part: ExprId,
    ) -> Result<Typed, ZoleanError> {
        let ZoleanExprKind::Lam(dom, body) = self.kind(lam) else { unreachable!("β is on a λ") };
        let part_lam = self.c.arena.intern_expr(ZoleanExprKind::Lam(dom, part));
        // When `lam` is a part of an earlier reduct, so is `λ x. part`, of the same β step.
        if !self.instances.contains_key(&(ctx, part_lam)) {
            if let Some(&outer) = self.instances.get(&(ctx, lam)) {
                if let ZoleanExprKind::Lam(d, b) = self.kind(outer.part) {
                    if let Some(t) = self.generalize(b, body, part) {
                        let part = self.c.arena.intern_expr(ZoleanExprKind::Lam(d, t));
                        self.instances.insert((ctx, part_lam), Instance { part, ..outer });
                    }
                }
            }
        }
        let redex = self.c.arena.mk_app(part_lam, arg);
        let (inst, reduct) = self.c.emit_inst(arg, part);
        debug_assert_eq!(reduct, e, "the part is the instance it was noted as");
        let inst = self.fact(inst)?;
        let rule = ZoleanFactRule::BindIota {
            sub: 0,
            prems: [Some(inst), None, None, None, None, None, None],
            step_arg_expr: None,
            e1: Some(redex),
            e2: Some(part_lam),
            e3: None,
            l_or_e4: None,
            imax_lvl: None,
        };
        self.beta(ctx, redex, e, inst, rule)
    }

    /// `e : want`.
    fn check(&mut self, ctx: CtxId, e: ExprId, want: ExprId) -> Result<Typed, ZoleanError> {
        if let Some((t, _)) = self.known(ctx, e, |_, k| k == want)? {
            return Ok(t);
        }
        let (t, ty) = self.infer(ctx, e)?;
        if ty == want {
            return Ok(t);
        }
        let skel = self.c.is_def_eq(ctx, ty, want)?;
        self.retype(ctx, t, skel)
    }

    /// Move the typing `t` along the untyped conversion `skel` of its type (`R_9` sub 3).
    fn retype(&mut self, ctx: CtxId, t: Typed, skel: FactIdx) -> Result<Typed, ZoleanError> {
        let (e, ty) = (self.typed[t].a_expr, self.c.facts[skel].b_expr);
        if self.typed[t].b_expr == ty {
            return Ok(t);
        }
        if let Some((t, _)) = self.known(ctx, e, |_, k| k == ty)? {
            return Ok(t);
        }
        let q = self.sort_conv(ctx, skel)?;
        self.typing_row(ctx, e, ty, eq_struct(3, t, Some(q)))
    }

    /// The codomain `cod` at the argument `x`, with its instantiation fact when `x` occurs.
    fn codomain(&mut self, x: ExprId, cod: ExprId) -> Result<(Option<Typed>, ExprId), ZoleanError> {
        if self.c.arena.exprs[cod as usize].bvar_range == 0 {
            return Ok((None, cod));
        }
        let (skel, ty) = self.c.emit_inst(x, cod);
        Ok((Some(self.fact(skel)?), ty))
    }

    // ---- conversions ----

    /// `e ≡ e` at the type of its typing `t`.
    fn refl(&mut self, ctx: CtxId, t: Typed) -> Result<Typed, ZoleanError> {
        if let Some(&q) = self.refls.get(&t) {
            return Ok(q);
        }
        let (e, ty) = (self.typed[t].a_expr, self.typed[t].b_expr);
        let q = self.conv_row(ctx, e, e, ty, eq_struct(0, t, None))?;
        self.refls.insert(t, q);
        Ok(q)
    }

    /// Move `q` along the untyped conversion `skel` of its type (`R_9` sub 7).
    fn move_along(&mut self, ctx: CtxId, q: Typed, skel: FactIdx) -> Result<Typed, ZoleanError> {
        let ty = self.c.facts[skel].b_expr;
        if self.ty(q) == ty {
            return Ok(q);
        }
        if let Some(&m) = self.moved.get(&(q, ty)) {
            return Ok(m);
        }
        let s = self.sort_conv(ctx, skel)?;
        let (a, b) = (self.typed[q].a_expr, self.typed[q].b_expr);
        let m = self.conv_row(ctx, a, b, ty, eq_struct(7, q, Some(s)))?;
        self.moved.insert((q, ty), m);
        Ok(m)
    }

    /// Bring a typed conversion to the type `want`.
    fn move_to(&mut self, ctx: CtxId, q: Typed, want: ExprId) -> Result<Typed, ZoleanError> {
        let ty = self.ty(q);
        if ty == want {
            return Ok(q);
        }
        if self.typed[q].a_expr == self.typed[q].b_expr {
            let t = self.check(ctx, self.typed[q].a_expr, want)?;
            return self.refl(ctx, t);
        }
        if let Some(&m) = self.moved.get(&(q, want)) {
            return Ok(m);
        }
        let skel = self.c.is_def_eq(ctx, ty, want)?;
        self.move_along(ctx, q, skel)
    }

    /// The conversion `skel` at the type `want`.
    fn conv_at(&mut self, ctx: CtxId, skel: FactIdx, want: ExprId) -> Result<Typed, ZoleanError> {
        let (a, b) = (self.c.facts[skel].a_expr, self.c.facts[skel].b_expr);
        if a == b {
            let t = self.check(ctx, a, want)?;
            return self.refl(ctx, t);
        }
        let q = self.fact(skel)?;
        self.move_to(ctx, q, want)
    }

    /// The conversion `skel` of two types, at a sort.
    fn sort_conv(&mut self, ctx: CtxId, skel: FactIdx) -> Result<Typed, ZoleanError> {
        let q = self.fact(skel)?;
        if self.is_sort(self.ty(q)) {
            return Ok(q);
        }
        let (to_sort, sort) = self.c.whnf(ctx, self.ty(q))?;
        if !self.is_sort(sort) {
            return fail("a conversion of types is not at a sort");
        }
        self.move_along(ctx, q, to_sort)
    }

    /// The conversion `skel` of two functions, at a `Π`.
    fn fn_conv(&mut self, ctx: CtxId, skel: FactIdx) -> Result<Typed, ZoleanError> {
        let (a, b) = (self.c.facts[skel].a_expr, self.c.facts[skel].b_expr);
        if a == b {
            let (t, _) = self.infer_fn(ctx, a)?;
            return self.refl(ctx, t);
        }
        let q = self.fact(skel)?;
        if matches!(self.kind(self.ty(q)), ZoleanExprKind::ForallE(..)) {
            return Ok(q);
        }
        let (to_pi, pi) = self.c.whnf(ctx, self.ty(q))?;
        if !matches!(self.kind(pi), ZoleanExprKind::ForallE(..)) {
            return fail("a conversion of application heads is not at a function (Pi) type");
        }
        self.move_along(ctx, q, to_pi)
    }

    /// The typed fact of a class 0 fact. Chains of `Trans` are nested to the left, one level per
    /// reduction step, and are walked without recursion.
    fn conv(&mut self, f: FactIdx) -> Result<Typed, ZoleanError> {
        let ctx = self.conv_ctx(f)?;
        let mut pending = Vec::new();
        let mut cur = f;
        let mut acc = loop {
            // `f` itself is open; a premise may have been typed before.
            if let State::Done(t) = self.state(cur) {
                break t;
            }
            let (a, b) = (self.c.facts[cur].a_expr, self.c.facts[cur].b_expr);
            if let Some(&q) = self.convs.get(&(ctx, a, b)) {
                break q;
            }
            match self.c.facts[cur].rule {
                ZoleanFactRule::EqStruct { sub: 2, p1: Some(p1), p2: Some(p2) } if a != b => {
                    pending.push((cur, p2));
                    cur = p1;
                }
                _ => break self.conv_step(ctx, cur)?,
            }
        };
        while let Some((node, p2)) = pending.pop() {
            let right = self.fact(p2)?;
            acc = self.trans(ctx, acc, right)?;
            if node != f {
                self.set(node, State::Done(acc));
            }
        }
        Ok(acc)
    }

    fn trans(&mut self, ctx: CtxId, q1: Typed, q2: Typed) -> Result<Typed, ZoleanError> {
        if self.typed[q1].a_expr == self.typed[q1].b_expr {
            return Ok(q2);
        }
        if self.typed[q2].a_expr == self.typed[q2].b_expr {
            return Ok(q1);
        }
        let ty = self.ty(q1);
        let q2 = self.move_to(ctx, q2, ty)?;
        let (a, b) = (self.typed[q1].a_expr, self.typed[q2].b_expr);
        self.conv_row(ctx, a, b, ty, eq_struct(2, q1, Some(q2)))
    }

    /// One conversion step other than transitivity.
    fn conv_step(&mut self, ctx: CtxId, f: FactIdx) -> Result<Typed, ZoleanError> {
        let (a, b) = (self.c.facts[f].a_expr, self.c.facts[f].b_expr);
        if a == b {
            let (t, _) = self.infer(ctx, a)?;
            return self.refl(ctx, t);
        }
        let mut rule = self.c.facts[f].rule.clone();
        let ty = match &mut rule {
            // `Symm`
            ZoleanFactRule::EqStruct { sub: 1, p1: Some(p1), .. } => {
                *p1 = self.fact(*p1)?;
                self.ty(*p1)
            }
            // `Delta`
            ZoleanFactRule::EqStruct { sub: 5, p1: Some(p1), p2 } => {
                *p1 = self.fact(*p1)?;
                let (t, ty) = self.infer(ctx, a)?;
                *p2 = Some(t);
                ty
            }
            ZoleanFactRule::CongSubstApp { sub: 0, p1: Some(p1), p2: Some(p2), p3, .. } => {
                *p1 = self.fn_conv(ctx, *p1)?;
                let ZoleanExprKind::ForallE(dom, cod) = self.kind(self.ty(*p1)) else {
                    unreachable!("fn_conv is at a Π")
                };
                *p2 = self.conv_at(ctx, *p2, dom)?;
                let (inst, ty) = self.codomain(self.typed[*p2].a_expr, cod)?;
                *p3 = inst;
                ty
            }
            ZoleanFactRule::CongSubstApp { sub: 1, .. } => {
                return fail("no row types a projection: a conversion between projections cannot be proved");
            }
            // `SortEq` / `ConstLevels`
            ZoleanFactRule::CongSubstApp { sub: 2, p1, .. } => {
                let (t, ty) = self.infer(ctx, a)?;
                *p1 = Some(t);
                ty
            }
            ZoleanFactRule::CongSubstApp { sub: 10, .. } => return self.hash_equiv(ctx, a, b, rule),
            ZoleanFactRule::BindIota { sub: 0, prems, .. } => {
                let inst = self.premise(prems[0])?;
                let q = self.beta(ctx, a, b, inst, rule)?;
                if let ZoleanExprKind::App(lam, x) = self.kind(a) {
                    if let ZoleanExprKind::Lam(_, body) = self.kind(lam) {
                        self.note_instances(ctx, lam, x, body, b);
                    }
                }
                return Ok(q);
            }
            // `ZetaLet`
            ZoleanFactRule::BindIota { sub: 1, prems, .. } => {
                let body = self.premise(prems[0])?;
                let (t, ty) = self.infer(ctx, a)?;
                *prems = [Some(body), Some(t), None, None, None, None, None];
                ty
            }
            // `ZetaFVar`: the declared type
            ZoleanFactRule::BindIota { sub: 2, prems, .. } => {
                let mem = self.premise(prems[0])?;
                prems[0] = Some(mem);
                self.typed[mem].a_expr
            }
            ZoleanFactRule::BindIota { sub: 3, prems, .. } => self.cong_binder(ctx, a, prems)?,
            // `EtaLam`: the function's `Π`
            ZoleanFactRule::BindIota { sub: 4, prems, .. } => {
                let (t, lift) = (self.premise(prems[0])?, self.premise(prems[1])?);
                (prems[0], prems[1]) = (Some(t), Some(lift));
                self.typed[t].b_expr
            }
            // `ProofIrrel`: the proposition
            ZoleanFactRule::BindIota { sub: 5, prems, .. } => {
                for p in &mut prems[..3] {
                    *p = Some(self.premise(*p)?);
                }
                self.typed[prems[0].expect("set")].a_expr
            }
            // `NatLit`
            ZoleanFactRule::BindIota { sub: 6, prems, .. } => {
                let (t, ty) = self.infer(ctx, a)?;
                prems[0] = Some(t);
                ty
            }
            ZoleanFactRule::BindIota { sub: 12, prems, .. } => {
                let (walk, schema) = (self.premise(prems[0])?, self.premise(prems[1])?);
                let (t, ty) = self.infer(ctx, a)?;
                *prems = [Some(walk), Some(schema), Some(t), None, None, None, None];
                ty
            }
            ZoleanFactRule::NatArith { lhs_ty, .. } => {
                let (t, ty) = self.infer(ctx, a)?;
                *lhs_ty = Some(t);
                ty
            }
            other => return fail(format!("not a conversion rule: {other:?}")),
        };
        self.conv_row(ctx, a, b, ty, rule)
    }

    /// `(λ D. body) x ≡ body[x] : B[x]`; `inst` is the substitution, and `rule` carries the handles.
    fn beta(
        &mut self,
        ctx: CtxId,
        redex: ExprId,
        reduct: ExprId,
        inst: Typed,
        mut rule: ZoleanFactRule,
    ) -> Result<Typed, ZoleanError> {
        let ZoleanExprKind::App(lam, x) = self.kind(redex) else { return fail("beta on a non-application") };
        let ZoleanExprKind::Lam(dom, _) = self.kind(lam) else { return fail("beta on a non-lambda") };
        let (lt, pi) = self.infer_lam(ctx, lam, dom)?;
        let ZoleanExprKind::ForallE(_, cod) = self.kind(pi) else { unreachable!("a lambda has a Π type") };
        let xt = self.check(ctx, x, dom)?;
        let (cod_inst, ty) = self.codomain(x, cod)?;
        if let ZoleanFactRule::BindIota { prems, .. } = &mut rule {
            *prems = [Some(inst), Some(lt), Some(xt), cod_inst, None, None, None];
        }
        self.conv_row(ctx, redex, reduct, ty, rule)
    }

    fn premise(&mut self, p: Option<FactIdx>) -> Result<Typed, ZoleanError> {
        match p {
            Some(p) => self.fact(p),
            None => fail("a conversion step lacks a premise"),
        }
    }

    /// Two terms of one hash: either may be the opaque one, which has no type of its own.
    fn hash_equiv(
        &mut self,
        ctx: CtxId,
        a: ExprId,
        b: ExprId,
        mut rule: ZoleanFactRule,
    ) -> Result<Typed, ZoleanError> {
        let (typable, flip) = match self.infer(ctx, a) {
            Ok(r) => (r, false),
            Err(_) => (self.infer(ctx, b)?, true),
        };
        let (t, ty) = typable;
        let (l, r) = if flip { (b, a) } else { (a, b) };
        if let ZoleanFactRule::CongSubstApp { p1, e1, e2, .. } = &mut rule {
            (*p1, *e1, *e2) = (Some(t), l, Some(r));
        }
        let q = self.conv_row(ctx, l, r, ty, rule)?;
        if flip { self.conv_row(ctx, a, b, ty, eq_struct(1, q, None)) } else { Ok(q) }
    }

    /// `CongLam` / `CongPi`: types the premises and returns the type of the equation.
    fn cong_binder(
        &mut self,
        ctx: CtxId,
        lhs: ExprId,
        prems: &mut [Option<usize>; 7],
    ) -> Result<ExprId, ZoleanError> {
        let [Some(dom), Some(ctx2_f), Some(body), Some(abs1), Some(abs2), ..] = *prems else {
            return fail("a binder congruence lacks a premise");
        };
        let x = self.c.facts[ctx2_f].f3_lo;
        let ctx2 = self.conv_ctx(body)?;
        let dom_q = self.sort_conv(ctx, dom)?;
        let ctx2_t = self.fact(ctx2_f)?;
        let (body_q, abs_ty, ty) = match self.kind(lhs) {
            ZoleanExprKind::Lam(d, _) => {
                let q = self.fact(body)?;
                let (skel, cod) = self.c.emit_abstract(x, self.ty(q));
                (q, Some(self.fact(skel)?), self.c.arena.intern_expr(ZoleanExprKind::ForallE(d, cod)))
            }
            ZoleanExprKind::ForallE(..) => {
                let q = self.sort_conv(ctx2, body)?;
                let (ZoleanExprKind::Sort(u), ZoleanExprKind::Sort(v)) =
                    (self.kind(self.ty(dom_q)), self.kind(self.ty(q)))
                else {
                    unreachable!("sort_conv is at a sort")
                };
                let imax = self.c.arena.intern_lvl(ZoleanLevelKind::Imax(u, v));
                (q, None, self.c.arena.intern_expr(ZoleanExprKind::Sort(imax)))
            }
            _ => return fail("a binder congruence on a term that is not a binder"),
        };
        let (abs1, abs2) = (self.fact(abs1)?, self.fact(abs2)?);
        *prems = [Some(dom_q), Some(ctx2_t), Some(body_q), Some(abs1), Some(abs2), abs_ty, None];
        Ok(ty)
    }
}
